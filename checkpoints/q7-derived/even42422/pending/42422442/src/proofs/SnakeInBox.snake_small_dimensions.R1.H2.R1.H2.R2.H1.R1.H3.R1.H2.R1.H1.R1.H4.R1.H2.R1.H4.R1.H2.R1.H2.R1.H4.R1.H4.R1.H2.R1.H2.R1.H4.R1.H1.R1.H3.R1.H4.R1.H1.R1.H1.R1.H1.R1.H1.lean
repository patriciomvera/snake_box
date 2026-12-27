import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s37477 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391835) (lf 118756383178760) (lf 57349)) (node (lf 8486322021408760414342) (lf 1144052852273938499) (lf 134154915053648) (lf 8486322021408760414342)) (node (lf 1646665) (lf 9371729710346070769708) (lf 1646665) (lf 1646665)) (node (lf 132507057873101) (lf 1130494775062216712) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 4899282953) (lf 810737553593761820) (lf 140751985033230) (lf 4899282953)) (node (lf 1062952877763625100) (lf 9371765730346996776988) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 12396716473473078755400) (lf 8855256906177794457646) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 140753663541484) (lf 882790749048438804) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 12013707411) (lf 11275624488) (lf 1153052356557783062) (lf 12013707411)) (node (lf 1098977826827436180) (lf 8264925058224903012382) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 6376054815) (lf 8265105214304626065460) (lf 6376054815) (lf 6376054815)) (node (lf 14093884496544902529118) (lf 10402447408) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10551816850382935736334) (lf 900827140743299136) (lf 14496088112) (lf 10551816850382935736334)) (node (lf 12953559221) (lf 7084333443002902364200) (lf 12953559221) (lf 12953559221)) (node (lf 16443613413) (lf 9372081002112122585152) (lf 16443613413) (lf 16443613413)) (node (lf 3473695) (lf 138004280311912) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1204363) (lf 3211625) (lf 972855594232954892) (lf 1204363)) (node (lf 2751766537) (lf 6420223628153316507676) (lf 140753864687732) (lf 2751766537)) (node (lf 127557845983428) (lf 8855256905078282829868) (lf 127557845983428) (lf 127557845983428)) (node (lf 9298240007368016167084) (lf 1071941932593037320) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 24740957888523) (lf 1080971123422527516) (lf 882786896194338836) (lf 24740957888523)) (node (lf 131403384971431) (lf 9298077833243826683932) (lf 131403384971431) (lf 131403384971431)) (node (lf 12618104422856248672278) (lf 963865983540953134) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 13724904574675183108148) (lf 85222217875478) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 99516339626117) (lf 1008900880973791267) (lf 140748494602276) (lf 99516339626117)) (node (lf 1107989974220161174) (lf 819741999237611550) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 193520556818512) (lf 7896071254737473241142) (lf 193520556818512) (lf 193520556818512)) (node (lf 141304358904001) (lf 107756837699611) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 123158188507292) (lf 918844280247222307) (lf 1071984262045827120) (lf 123158188507292)) (node (lf 4228309023) (lf 7896026211044618059816) (lf 4228309023) (lf 4228309023)) (node (lf 6912794663) (lf 9298122895628379537484) (lf 6912794663) (lf 6912794663)) (node (lf 3457325) (lf 1108015261108060268) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4630814725) (lf 3277173) (lf 882782498147827724) (lf 4630814725)) (node (lf 127554691563656) (lf 7527046286976412385308) (lf 127554691563656) (lf 127554691563656)) (node (lf 59928820162629) (lf 918828887621337132) (lf 59928820162629) (lf 59928820162629)) (node (lf 132507192058031) (lf 882790748511567884) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 11611119757) (lf 900827138461597726) (lf 1098997066267262996) (lf 11611119757)) (node (lf 62125695672361) (lf 139648446742556) (lf 62125695672361) (lf 62125695672361)) (node (lf 15034163400) (lf 139649654702126) (lf 15034163400) (lf 15034163400)) (node (lf 140204310421719) (lf 882795697320525860) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 118209782145171) (lf 900827139535339566) (lf 1062968270321975332) (lf 118209782145171)) (node (lf 499739) (lf 8265060166213724373022) (lf 499739) (lf 499739)) (node (lf 106994141370981130044981282) (lf 9298122883533751631926) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3318163) (lf 1130538759554515012) (lf 3318163) (lf 3318163))) (node (node (lf 99517413531813) (lf 1144026468625399884) (lf 1062957271447371844) (lf 99517413531813)) (node (lf 1581121) (lf 918826688598081576) (lf 1581121) (lf 1581121)) (node (lf 132506789404841) (lf 15033172052) (lf 132506789404841) (lf 132506789404841)) (node (lf 3375425) (lf 1153002877594271752) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4764803079) (lf 3539325) (lf 738668407435853838) (lf 4764803079)) (node (lf 59926403915789) (lf 9371729701549977747484) (lf 59926403915789) (lf 59926403915789)) (node (lf 16040845455) (lf 131952938975276) (lf 16040845455) (lf 16040845455)) (node (lf 62129856913489) (lf 738675560569667598) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 11745222791) (lf 774711505823563816) (lf 882787995034877974) (lf 11745222791)) (node (lf 16308920467) (lf 6715389548831227346974) (lf 16308920467) (lf 16308920467)) (node (lf 1728667) (lf 7527172400960118521908) (lf 1728667) (lf 1728667)) (node (lf 2089211) (lf 91269867552806) (lf 2089211) (lf 2089211))) (node (node (lf 237595) (lf 1008913530995081268) (lf 140748629000230) (lf 237595)) (node (lf 1466523) (lf 9298167906335885885470) (lf 1466523) (lf 1466523)) (node (lf 8929278100447367282850) (lf 9371864829330008408128) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3195149) (lf 135250333057094) (lf 3195149) (lf 3195149))) (node (node (lf 88858040197222780681601030) (lf 1080987066810892384) (lf 129749620490310) (lf 88858040197222780681601030)) (node (lf 97926681079912863791333380) (lf 8855446054063609479208) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040943819) (lf 131956428636256) (lf 16040943819) (lf 16040943819)) (node (lf 3457353) (lf 747672310303211528) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 548871) (lf 3375457) (lf 1107960283043250184) (lf 548871)) (node (lf 2751782949) (lf 6420178592157042720796) (lf 1071984262045827152) (lf 2751782949)) (node (lf 57729796874311) (lf 7527082324569524437036) (lf 57729796874311) (lf 57729796874311)) (node (lf 130307900154029) (lf 1130511267736879112) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 11342520453) (lf 878307490923020316) (lf 675621313334919188) (lf 11342520453)) (node (lf 61026184060967) (lf 8265006121918684200988) (lf 61026184060967) (lf 61026184060967)) (node (lf 14430134419) (lf 7527136368864564609070) (lf 14430134419) (lf 14430134419)) (node (lf 7986913395) (lf 85222083919892) (lf 7986913395) (lf 7986913395))) (node (node (lf 7748434236364146507923) (lf 1144021519011135528) (lf 747687703466000420) (lf 7748434236364146507923)) (node (lf 3691307031) (lf 9371729702649489375262) (lf 3691307031) (lf 3691307031)) (node (lf 17114603743) (lf 9371909858729212428340) (lf 17114603743) (lf 17114603743)) (node (lf 141304358953199) (lf 14496784432) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 10671546511) (lf 963875879145439267) (lf 14496170032) (lf 10671546511)) (node (lf 12685058221) (lf 8264925063722461151272) (lf 12685058221) (lf 12685058221)) (node (lf 16443547813) (lf 117661166649416) (lf 16443547813) (lf 16443547813)) (node (lf 3195173) (lf 17181638811) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1597587) (lf 3178861) (lf 1153002877862707212) (lf 1597587)) (node (lf 7046832169) (lf 7527028272577902870556) (lf 9076897092324469669996) (lf 7046832169)) (node (lf 127557845983368) (lf 7527136367765052981292) (lf 127557845983368) (lf 127557845983368)) (node (lf 9298240007367613317292) (lf 140747891343368) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 42334217674757) (lf 1134992876326379548) (lf 9002893894868871446548) (lf 42334217674757)) (node (lf 1071961176664260774) (lf 10469670940) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 135804250415255) (lf 1144009971320127534) (lf 135804250415255) (lf 135804250415255)) (node (lf 1135041812513980596) (lf 137998776188950) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 98966046916740) (lf 1080971124496269356) (lf 90165322760228) (lf 98966046916740)) (node (lf 4362526773) (lf 9297978755151535980574) (lf 4362526773) (lf 4362526773)) (node (lf 141302345474265) (lf 9298023804341949300790) (lf 141302345474265) (lf 141302345474265)) (node (lf 141303419248833) (lf 107762542051396) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 417827) (lf 1080973874818842696) (lf 140753326932016) (lf 417827)) (node (lf 8523341855) (lf 7896071247040891846696) (lf 8523341855) (lf 8523341855)) (node (lf 16577847527) (lf 9298167931624653324364) (lf 16577847527) (lf 16577847527)) (node (lf 3178801) (lf 1130538762373087342) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13221568645) (lf 3252619) (lf 1044912086343794700) (lf 13221568645)) (node (lf 11611234443) (lf 9371720694350722990108) (lf 11611234443) (lf 11611234443)) (node (lf 12249124497688531386436) (lf 9371864818334892130348) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 17114718443) (lf 85221547048972) (lf 17114718443) (lf 17114718443))) (node (node (lf 112710479093893) (lf 963857187447791646) (lf 1153051256911921172) (lf 112710479093893)) (node (lf 11216124826914795126824) (lf 6641584558137745408030) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 12765696389844098957338) (lf 8855256909476329340980) (lf 12765696389844098957338) (lf 12765696389844098957338)) (node (lf 140204310323383) (lf 137999715794980) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 118209782145159) (lf 1080971124630487086) (lf 9076861023945032040484) (lf 118209782145159)) (node (lf 1007679) (lf 963857187447930910) (lf 1007679) (lf 1007679)) (node (lf 1876163) (lf 9298167919530025418806) (lf 1876163) (lf 1876163)) (node (lf 3449251) (lf 16844980294) (lf 3449251) (lf 3449251))) (node (node (lf 125906229469349) (lf 131954482479188) (lf 1044953873959944260) (lf 125906229469349)) (node (lf 140750441922748) (lf 9298077839840896450600) (lf 140750441922748) (lf 140750441922748)) (node (lf 128108474212521) (lf 16912449620) (lf 128108474212521) (lf 128108474212521)) (node (lf 3522881) (lf 972859992011096072) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2617434119) (lf 3473791) (lf 78070694674446) (lf 2617434119)) (node (lf 90673421238059478307651596) (lf 7527082315773431414812) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 130856783528078) (lf 9372080991117006307372) (lf 130856783528078) (lf 130856783528078)) (node (lf 62129722695729) (lf 85221681184782) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1433743) (lf 810740302842593320) (lf 82468741365782) (lf 1433743)) (node (lf 3557072917) (lf 8264916051025648255006) (lf 3557072917) (lf 3557072917)) (node (lf 15101305037) (lf 9298059832039456702516) (lf 15101305037) (lf 15101305037)) (node (lf 1711436586065756268) (lf 118758397141030) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1269907) (lf 1135006070465912884) (lf 1071975469710950438) (lf 1269907)) (node (lf 9224227824150015983770) (lf 138549069316126) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 7047258181) (lf 1144019866924777536) (lf 7047258181) (lf 7047258181)) (node (lf 3244303) (lf 17181925446) (lf 3244303) (lf 3244303))) (node (node (lf 100617059377319) (lf 15033983072) (lf 17181638726) (lf 100617059377319)) (node (lf 112713432342661) (lf 131952670539816) (lf 112713432342661) (lf 112713432342661)) (node (lf 68727060930667) (lf 139653010145376) (lf 68727060930667) (lf 68727060930667)) (node (lf 3178833) (lf 74771488702472) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1138821) (lf 3490145) (lf 140746615816200) (lf 1138821)) (node (lf 26940786663433) (lf 7526983236581629083676) (lf 140753326932048) (lf 26940786663433)) (node (lf 44535120437257) (lf 8855247897879028072492) (lf 44535120437257) (lf 44535120437257)) (node (lf 139104396091597) (lf 85221278613512) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 900812293645844612) (lf 89620667334684) (lf 738671708118220820) (lf 900812293645844612)) (node (lf 34637770711055) (lf 7527172387765978988572) (lf 34637770711055) (lf 34637770711055)) (node (lf 64327135043605) (lf 105564793733166) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880275) (lf 1130531059751780372) (lf 16577880275) (lf 16577880275))) (node (node (lf 46731190509587) (lf 864785697394393132) (lf 882795691481890852) (lf 46731190509587)) (node (lf 100617327796375) (lf 810734799982854174) (lf 100617327796375) (lf 100617327796375)) (node (lf 14967038111) (lf 9371954894725486215220) (lf 14967038111) (lf 14967038111)) (node (lf 9445881521099734106302) (lf 138004547862576) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1302685) (lf 12885426211) (lf 17180524592) (lf 1302685)) (node (lf 16980091053) (lf 7379508369780556333096) (lf 16980091053) (lf 16980091053)) (node (lf 7986815079) (lf 138551887888456) (lf 7986815079) (lf 7986815079)) (node (lf 3326245) (lf 1071984265065775208) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1409359877) (lf 3285391) (lf 738667310071709708) (lf 1409359877)) (node (lf 128104447402149) (lf 8855193845887406506012) (lf 128104447402149) (lf 128104447402149)) (node (lf 13758980235) (lf 105564659515436) (lf 13758980235) (lf 13758980235)) (node (lf 69826438291503) (lf 1130484879725854732) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 9887797121270128132100) (lf 878294296917508126) (lf 1044916484390305812) (lf 9887797121270128132100)) (node (lf 8781505959233624260750) (lf 117658213859356) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1108004270019068054) (lf 9298122879135705120814) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 2023543) (lf 1130533258909286422) (lf 2023543) (lf 2023543))) (node (node (lf 5838659603) (lf 1135014320024813612) (lf 140748494782500) (lf 5838659603)) (node (lf 450601) (lf 8265006123018195828766) (lf 450601) (lf 450601)) (node (lf 1153045214564942040) (lf 112162400469046) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 1157564758318907584) (lf 1044942876092203076) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 1466531) (lf 112155823800387) (lf 107757508804676) (lf 1466531)) (node (lf 17114341567) (lf 7527172394363048755240) (lf 17114341567) (lf 17114341567)) (node (lf 1908841) (lf 138552156323916) (lf 1908841) (lf 1908841)) (node (lf 3162419) (lf 7231754255613330292744) (lf 3162419) (lf 3162419)))) (node (node (node (lf 11074183301) (lf 3187075) (lf 1062926485121794060) (lf 11074183301)) (node (lf 8633859947400709554314) (lf 7379481341585722294300) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 130305886822541) (lf 8855401020266358947884) (lf 130305886822541) (lf 130305886822541)) (node (lf 140203773452463) (lf 1130531059214909452) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1171471) (lf 10603487262) (lf 1153011674626949142) (lf 1171471)) (node (lf 3557187603) (lf 7895963155152276619294) (lf 3557187603) (lf 3557187603)) (node (lf 2056413) (lf 7527136372163099492404) (lf 2056413) (lf 2056413)) (node (lf 1144050111280365750) (lf 1071946881670430756) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 963870385950048390) (lf 1144009971319816227) (lf 1107976775717486630) (lf 963870385950048390)) (node (lf 1548459) (lf 1144001175227105310) (lf 1548459) (lf 1548459)) (node (lf 1892547) (lf 139650191573046) (lf 1892547) (lf 1892547)) (node (lf 3358983) (lf 127553751547974) (lf 3358983) (lf 3358983))) (node (node (lf 125905692565637) (lf 138551552344148) (lf 8707908145663846449220) (lf 125905692565637)) (node (lf 680003) (lf 1080956277062533160) (lf 680003) (lf 680003)) (node (lf 8855486620552901755048) (lf 123159664394326) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3227973) (lf 738665110377365512) (lf 3227973) (lf 3227973)))) (node (node (node (lf 9597689991) (lf 878294296783290396) (lf 1153029266276384782) (lf 9597689991)) (node (lf 130303739125901) (lf 98966515908636) (lf 130303739125901) (lf 130303739125901)) (node (lf 62127843418185) (lf 8264952088618760306734) (lf 62127843418185) (lf 62127843418185)) (node (lf 13577312605488510795824) (lf 1062934733740933134) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 9597722761) (lf 900812295390167080) (lf 1044917583902015510) (lf 9597722761)) (node (lf 99517816152213) (lf 9371720695450234617886) (lf 99517816152213) (lf 99517816152213)) (node (lf 14832738461) (lf 112162266251316) (lf 14832738461) (lf 14832738461)) (node (lf 141304224719085) (lf 1062940781927301158) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1279055281468424212) (lf 878307492667850806) (lf 9076861025044543668262) (lf 1279055281468424212)) (node (lf 4362575901) (lf 7379472340983537303592) (lf 4362575901) (lf 4362575901)) (node (lf 7315693605) (lf 9298122889031309770816) (lf 7315693605) (lf 7315693605)) (node (lf 3391773) (lf 138004279394384) (lf 3391773) (lf 3391773))) (node (node (lf 127005875314855) (lf 1135039060579942512) (lf 140753058463814) (lf 127005875314855)) (node (lf 1026930679425286276) (lf 9372080988917983051816) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 68727060930605) (lf 139654889193596) (lf 68727060930605) (lf 68727060930605)) (node (lf 3391829) (lf 140746615554056) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1138823) (lf 3195235) (lf 140751984984072) (lf 1138823)) (node (lf 57727112241161) (lf 8855148809891132719132) (lf 140753059381352) (lf 57727112241161)) (node (lf 128107668906181) (lf 7084369473998944649260) (lf 128107668906181) (lf 128107668906181)) (node (lf 139104127590573) (lf 1044920334828765192) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 11476787339) (lf 963877533110681628) (lf 1062930883168043028) (lf 11476787339)) (node (lf 91277957880799342247591950) (lf 918820091528314908) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1531287650685190164) (lf 109962840309806) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 68727329415253) (lf 1130537656821645332) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 5704687637) (lf 918841537910636588) (lf 1044925280483147812) (lf 5704687637)) (node (lf 135802505322663) (lf 98966650126366) (lf 135802505322663) (lf 135802505322663)) (node (lf 1843297) (lf 138550545711156) (lf 1843297) (lf 1843297)) (node (lf 141304359002353) (lf 135250333057072) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 15101075615) (lf 1135012670153392192) (lf 134154915053616) (lf 15101075615)) (node (lf 4362592303) (lf 8855247895680004816936) (lf 4362592303) (lf 4362592303)) (node (lf 7449927751) (lf 13690896460) (lf 7449927751) (lf 7449927751)) (node (lf 3309863) (lf 140754334580840) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2483134469) (lf 3457393) (lf 76971183046668) (lf 2483134469)) (node (lf 127554691580068) (lf 6641602571436743295004) (lf 127554691580068) (lf 127554691580068)) (node (lf 44535388921925) (lf 7896107278036934131756) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175194347) (lf 747682759690207244) (lf 16175194347) (lf 16175194347))) (node (node (lf 112710479093899) (lf 810734798842003486) (lf 1044916484390387732) (lf 112710479093899)) (node (lf 35737416622121) (lf 123155772080156) (lf 35737416622121) (lf 35737416622121)) (node (lf 123159866687688) (lf 9298167915131978907694) (lf 123159866687688) (lf 123159866687688)) (node (lf 69826975162455) (lf 140747891458070) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 47832447049751) (lf 819750800632234030) (lf 1071946878650286116) (lf 47832447049751)) (node (lf 532521) (lf 9371810767442782191646) (lf 532521) (lf 532521)) (node (lf 876647) (lf 1144014369366638646) (lf 876647) (lf 876647)) (node (lf 3195139) (lf 1071964473856475204) (lf 3195139) (lf 3195139))) (node (node (lf 88253503491431971867082756) (lf 1080976073842098252) (lf 1071964470836248644) (lf 88253503491431971867082756)) (node (lf 12819226783) (lf 8855337967672552390696) (lf 12819226783) (lf 12819226783)) (node (lf 13282128667113555558440) (lf 14362001492) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3391803) (lf 666607516339306504) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1105927) (lf 3416479) (lf 1153049057351761932) (lf 1105927)) (node (lf 26941055082509) (lf 8264925057125391384604) (lf 26941055082509) (lf 26941055082509)) (node (lf 1062970472097464460) (lf 8855446056262632734764) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1974385) (lf 1130534357749841932) (lf 1974385) (lf 1974385))) (node (node (lf 1215997189164187654) (lf 1134993975838007326) (lf 118757322522646) (lf 1215997189164187654)) (node (lf 12148170899) (lf 9297915704756752678942) (lf 12148170899) (lf 12148170899)) (node (lf 2056415) (lf 8855301945472603127860) (lf 2056415) (lf 2056415)) (node (lf 9372058511608756486326) (lf 91269867372582) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 188425) (lf 918841538447507508) (lf 972885282792177702) (lf 188425)) (node (lf 1564843) (lf 9298122870339612098590) (lf 1564843) (lf 1564843)) (node (lf 1925283) (lf 918839882737614912) (lf 1925283) (lf 1925283)) (node (lf 3227913) (lf 130852286480454) (lf 3227913) (lf 3227913))) (node (node (lf 8412526040113556504708) (lf 14362894422) (lf 1153052359644790852) (lf 8412526040113556504708)) (node (lf 1613893) (lf 8265105207707556298792) (lf 1613893) (lf 1613893)) (node (lf 7449976939) (lf 9372026971011221946454) (lf 7449976939) (lf 7449976939)) (node (lf 3211591) (lf 1153011673687425032) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11208351879) (lf 783712100156727324) (lf 118756785913870) (lf 11208351879)) (node (lf 1062952877763674276) (lf 7896026204447548293148) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1513262256791060552) (lf 9371756733043346669614) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 141303419363561) (lf 738675560972320788) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 9530605704) (lf 107213658685480) (lf 140751985098774) (lf 9530605704)) (node (lf 134702322458773) (lf 7379481342685233922078) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510338135) (lf 1080962874132299828) (lf 6510338135) (lf 6510338135)) (node (lf 9445872513900345000124) (lf 1130538757541249062) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 14832345237) (lf 13087719478) (lf 118760409694256) (lf 14832345237)) (node (lf 8389107765) (lf 8264916056523206393896) (lf 8389107765) (lf 8389107765)) (node (lf 15906709733) (lf 9298239982621621616704) (lf 15906709733) (lf 15906709733)) (node (lf 3522845) (lf 134150821412944) (lf 3522845) (lf 3522845))) (node (node (lf 127005875298439) (lf 16913031292) (lf 140753998102598) (lf 127005875298439)) (node (lf 12027664485213765386246) (lf 7527055302971760164908) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 68726792233005) (lf 698136016694919176) (lf 68726792233005) (lf 68726792233005)) (node (lf 3408215) (lf 8560172030501967134728) (lf 3408215) (lf 3408215)))))) (node (node (node (node (node (lf 90117) (lf 3440987) (lf 1044909887320539144) (lf 90117)) (node (lf 8486322024707295297670) (lf 1144052856904466556) (lf 135254426697808) (lf 8486322024707295297670)) (node (lf 44535120453701) (lf 6715425585324827770924) (lf 44535120453701) (lf 44535120453701)) (node (lf 132507057873069) (lf 85221278351368) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 9740205152082650513412) (lf 819740898585133084) (lf 1153049057485979662) (lf 9740205152082650513412)) (node (lf 1433647) (lf 7527136358968959959068) (lf 1433647) (lf 1433647)) (node (lf 5839167571) (lf 100067235512366) (lf 5839167571) (lf 5839167571)) (node (lf 140753663541480) (lf 1130511268542185492) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 14161191059) (lf 13087604776) (lf 1153055655092715542) (lf 14161191059)) (node (lf 9002857884217955877012) (lf 8855220868584682405918) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8523603999) (lf 8855401024664405458996) (lf 8523603999) (lf 8523603999)) (node (lf 14093884496544902398014) (lf 16844898352) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10551960965571011592206) (lf 918841539252813888) (lf 127550328717360) (lf 10551960965571011592206)) (node (lf 12953559213) (lf 7379481348182792060968) (lf 12953559213) (lf 12953559213)) (node (lf 15906676933) (lf 8855355999663247949896) (lf 15906676933) (lf 15906676933)) (node (lf 3490079) (lf 138004548747372) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1335435) (lf 3228009) (lf 1152999579327774732) (lf 1335435)) (node (lf 7046766629) (lf 6641584557038233780252) (lf 8781713156148537688168) (lf 7046766629)) (node (lf 118760746287240) (lf 100067101294636) (lf 118760746287240) (lf 118760746287240)) (node (lf 8855504637150434525356) (lf 1130534357481406472) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 42333143932939) (lf 10940022812) (lf 972885281584218132) (lf 42333143932939)) (node (lf 131403384971407) (lf 963856087936303132) (lf 131403384971407) (lf 131403384971407)) (node (lf 119311441748119) (lf 1008901980485746734) (lf 119311441748119) (lf 119311441748119)) (node (lf 139104664576181) (lf 137998776008726) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 810733704834072708) (lf 1008900885470511148) (lf 882795692287361060) (lf 810733704834072708)) (node (lf 1107986125593821334) (lf 8264961087021922041886) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 23623114832) (lf 8265006136212335362102) (lf 23623114832) (lf 23623114832)) (node (lf 141304224686305) (lf 107762541969476) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 303139) (lf 918844288233209928) (lf 140753058463792) (lf 303139)) (node (lf 8523341879) (lf 8264961092519480180776) (lf 8523341879) (lf 8523341879)) (node (lf 16040927463) (lf 9371909871923351961676) (lf 16040927463) (lf 16040927463)) (node (lf 3359023) (lf 1108015258960576620) (lf 3359023) (lf 3359023)))) (node (node (node (lf 9463472261) (lf 3309941) (lf 972885281047347212) (lf 9463472261)) (node (lf 1400875) (lf 7895981168451274506268) (lf 1400875) (lf 1400875)) (node (lf 44535388872717) (lf 8265060173910305767468) (lf 44535388872717) (lf 44535388872717)) (node (lf 17114734831) (lf 1130511268005314572) (lf 17114734831) (lf 17114734831))) (node (node (lf 13758603405) (lf 918841536971112478) (lf 140751985082388) (lf 13758603405)) (node (lf 62126769446957) (lf 9372080982320913285148) (lf 62126769446957) (lf 62126769446957)) (node (lf 778323) (lf 9372080992216517935150) (lf 778323) (lf 778323)) (node (lf 140204310421687) (lf 90170355925028) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 100615985488007) (lf 918841538044854318) (lf 1098997067341004836) (lf 100615985488007)) (node (lf 1007677) (lf 112160789856286) (lf 1007677) (lf 1007677)) (node (lf 1892581) (lf 9371909859828724056118) (lf 1892581) (lf 1892581)) (node (lf 3326211) (lf 140750642962500) (lf 3326211) (lf 3326211))) (node (node (lf 95119098552453) (lf 117660831105108) (lf 1071964470836330564) (lf 95119098552453)) (node (lf 1441187619047702576) (lf 8265060171711282511912) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 128108608430249) (lf 1135030259721961556) (lf 128108608430249) (lf 128108608430249)) (node (lf 3408193) (lf 6124994647185017716744) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1543626759) (lf 3359103) (lf 738668409583337486) (lf 1543626759)) (node (lf 90671650296583557193433100) (lf 6715425576528734748700) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 15973728458) (lf 9372026947921477763116) (lf 15973728458) (lf 15973728458)) (node (lf 62129856913457) (lf 747682759824424974) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1171591) (lf 878296496611885096) (lf 882787995705966614) (lf 1171591)) (node (lf 1482805) (lf 7084324430306089467934) (lf 1482805) (lf 1482805)) (node (lf 2056395) (lf 900818887158333492) (lf 2056395) (lf 2056395)) (node (lf 2056435) (lf 137999849930790) (lf 2056435) (lf 2056435))) (node (node (lf 253979) (lf 12080021539) (lf 118758396526630) (lf 253979)) (node (lf 2056371) (lf 9371954882630858309662) (lf 2056371) (lf 2056371)) (node (lf 1876069) (lf 963875879145603136) (lf 1876069) (lf 1876069)) (node (lf 3244301) (lf 138005219033158) (lf 3244301) (lf 3244301))) (node (node (lf 88859811120685952419553314) (lf 1080987068958376032) (lf 17180524614) (lf 88859811120685952419553314)) (node (lf 97926681115941660810297348) (lf 123156577386536) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040943787) (lf 9298240000213807661152) (lf 16040943787) (lf 16040943787)) (node (lf 3391821) (lf 972868788104249352) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 548883) (lf 3408225) (lf 140746615734280) (lf 548883)) (node (lf 22542605918217) (lf 6641539521041959993372) (lf 140753058463824) (lf 22542605918217)) (node (lf 44535120453641) (lf 810742496564248620) (lf 44535120453641) (lf 44535120453641)) (node (lf 139104396091621) (lf 74771488530440) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 13490004101) (lf 900827138327379996) (lf 972859992816402452) (lf 13490004101)) (node (lf 61026184060943) (lf 105563585773596) (lf 61026184060943) (lf 61026184060943)) (node (lf 16309182611) (lf 864786791604420654) (lf 16309182611) (lf 16309182611)) (node (lf 16577896691) (lf 137998642053140) (lf 16577896691) (lf 16577896691))) (node (node (lf 1220629) (lf 810742494416699427) (lf 972868789983297572) (lf 1220629)) (node (lf 7986405415) (lf 6715425577628246376478) (lf 7986405415) (lf 7986405415)) (node (lf 15101321375) (lf 8855446060660679245876) (lf 15101321375) (lf 15101321375)) (node (lf 141304358953183) (lf 127553751547952) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 12819095703) (lf 963877535526600768) (lf 127550328799280) (lf 12819095703)) (node (lf 12685058205) (lf 95668786282536) (lf 12685058205) (lf 12685058205)) (node (lf 15369543845) (lf 9371909869724328706120) (lf 15369543845) (lf 15369543845)) (node (lf 3227941) (lf 17181925592) (lf 3227941) (lf 3227941)))) (node (node (node (lf 7158066364012550996100) (lf 3195245) (lf 1153003977374351372) (lf 7158066364012550996100)) (node (lf 57727649128457) (lf 756690504942682140) (lf 1153055660864077932) (lf 57727649128457)) (node (lf 1663051) (lf 7896071249239915102252) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 140754333794312) (lf 1957999) (lf 1957999))) (node (node (lf 42334217805837) (lf 1135014318951071772) (lf 1153029266679037972) (lf 42334217805837)) (node (lf 1071952929991475342) (lf 1144000075715477532) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 135804116164759) (lf 8265105211006091182126) (lf 135804116164759) (lf 135804116164759)) (node (lf 138554908754100) (lf 138003206029334) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 98966516703364) (lf 11544059948) (lf 118758262226980) (lf 98966516703364)) (node (lf 450613) (lf 9371765731446508404766) (lf 450613) (lf 450613)) (node (lf 15101305049) (lf 9371810780636921724982) (lf 15101305049) (lf 15101305049)) (node (lf 1157564759124345056) (lf 138001863278660) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 1351843) (lf 13423108168) (lf 140753461166128) (lf 1351843)) (node (lf 12953575607) (lf 8265006128515753967656) (lf 12953575607) (lf 12953575607)) (node (lf 16040911015) (lf 9371954907919625748556) (lf 16040911015) (lf 16040911015)) (node (lf 3211569) (lf 140754334629998) (lf 3211569) (lf 3211569)))) (node (node (node (lf 10000375941) (lf 3277175) (lf 1062926485121712140) (lf 10000375941)) (node (lf 15772000427) (lf 6641611578635998052380) (lf 15772000427) (lf 15772000427)) (node (lf 12249124497688531386380) (lf 963864884029325356) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 140203773485231) (lf 137998105182220) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 112711552835717) (lf 963877533244899358) (lf 738672805482364950) (lf 112711552835717)) (node (lf 11216124835161333661736) (lf 6715371534432717832222) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1827037) (lf 100067638165556) (lf 1827037) (lf 1827037)) (node (lf 140204310192311) (lf 1044925283906158628) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 819742003734659206) (lf 11678277678) (lf 91264834207782) (lf 819742003734659206)) (node (lf 94905178124558540946620442) (lf 1080950779504394270) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1876131) (lf 9371954895824997842998) (lf 1876131) (lf 1876131)) (node (lf 3482023) (lf 14496088091) (lf 3482023) (lf 3482023))) (node (node (lf 125905424130181) (lf 1335380) (lf 1062968272469459012) (lf 125905424130181)) (node (lf 565315) (lf 9371864816135868874792) (lf 565315) (lf 565315)) (node (lf 132506789159081) (lf 17046683732) (lf 132506789159081) (lf 132506789159081)) (node (lf 3547567) (lf 1153003977105915912) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4764917767) (lf 3506559) (lf 118756785651726) (lf 4764917767)) (node (lf 90673421238057828838834188) (lf 7896017197248293535772) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 15973728398) (lf 7527082325669036064814) (lf 15973728398) (lf 15973728398)) (node (lf 62129722499121) (lf 137998239318030) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 11745222795) (lf 864783498371137576) (lf 1044917583901933590) (lf 11745222795)) (node (lf 7852171301) (lf 8855211861385427648542) (lf 7852171301) (lf 7852171301)) (node (lf 16980386013) (lf 918833285667848244) (lf 16980386013) (lf 16980386013)) (node (lf 1711436586065756220) (lf 138003206160422) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 1269899) (lf 1144021519816441908) (lf 1098997067475222566) (lf 1269899)) (node (lf 1548349) (lf 139648580960286) (lf 1548349) (lf 1548349)) (node (lf 7047258149) (lf 8265105220901695832128) (lf 7047258149) (lf 7047258149)) (node (lf 3326231) (lf 14496784464) (lf 3326231) (lf 3326231))) (node (node (lf 96218610196615) (lf 1135030259721961507) (lf 1062977062656868422) (lf 96218610196615)) (node (lf 1026932878649893058) (lf 9298239969427482083368) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 68726792478797) (lf 9372081019704308629600) (lf 68726792478797) (lf 68726792478797)) (node (lf 3211601) (lf 74772159791112) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1204357) (lf 3514795) (lf 1044953869933412360) (lf 1204357)) (node (lf 57727649128487) (lf 711654508668895260) (lf 140753461166160) (lf 57727649128487)) (node (lf 57729259970569) (lf 98967589650476) (lf 57729259970569) (lf 57729259970569)) (node (lf 139104396091565) (lf 137997836746760) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1006739467) (lf 85767544659996) (lf 972867689397911572) (lf 1006739467)) (node (lf 61026049777679) (lf 900805693018800156) (lf 61026049777679) (lf 61026049777679)) (node (lf 1531287650685304900) (lf 9298023799943902789678) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 16577880243) (lf 1062934734143586324) (lf 16577880243) (lf 16577880243))) (node (node (lf 1946329093) (lf 878307491996762156) (lf 90164651491364) (lf 1946329093)) (node (lf 135801968418983) (lf 7896017198347805163550) (lf 135801968418983) (lf 135801968418983)) (node (lf 2089183) (lf 131953475846196) (lf 2089183) (lf 2089183)) (node (lf 9445881521099733975230) (lf 130852286480432) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 15100797085) (lf 12886237248) (lf 127557845188656) (lf 15100797085)) (node (lf 16980091037) (lf 7527082322370501181480) (lf 16980091037) (lf 16980091037)) (node (lf 7047274567) (lf 139651399532616) (lf 7047274567) (lf 7047274567)) (node (lf 3162407) (lf 1130534363923857512) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2483101701) (lf 3342703) (lf 972867688861040652) (lf 2483101701)) (node (lf 128104447402121) (lf 92369446043676) (lf 128104447402121) (lf 128104447402121)) (node (lf 1925323) (lf 9371810775139363586092) (lf 1925323) (lf 1925323)) (node (lf 110621361578709332567834670) (lf 698140415009931276) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 10537246859) (lf 878296495940796446) (lf 1098959680724058132) (lf 10537246859)) (node (lf 26941189365801) (lf 9298122869240100470812) (lf 26941189365801) (lf 26941189365801)) (node (lf 1108007568621101206) (lf 9371909855430677545006) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 69826975260759) (lf 1071941933532561430) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 3691241495) (lf 1144021519279570988) (lf 118758262308900) (lf 3691241495)) (node (lf 4362510377) (lf 8855301933377975222302) (lf 4362510377) (lf 4362510377)) (node (lf 843877) (lf 1008906378532257846) (lf 843877) (lf 843877)) (node (lf 1157563658807279808) (lf 1130531062973005892) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 1351717) (lf 112163272949836) (lf 118760409710660) (lf 1351717)) (node (lf 12819292335) (lf 900812290088566824) (lf 12819292335) (lf 12819292335)) (node (lf 13282160193960349040712) (lf 139651667968076) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3277107) (lf 630578719320277000) (lf 3277107) (lf 3277107)))) (node (node (node (lf 13221666949) (lf 3219847) (lf 140746884251660) (lf 13221666949)) (node (lf 1417261) (lf 7527055294175667142684) (lf 1417261) (lf 1417261)) (node (lf 1062970472097464516) (lf 117659287601196) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16040911023) (lf 1062934733606715404) (lf 16040911023) (lf 16040911023))) (node (node (lf 25840603750411) (lf 10940039198) (lf 747680004737122326) (lf 25840603750411)) (node (lf 7717953587) (lf 8264898036627138740254) (lf 7717953587) (lf 7717953587)) (node (lf 1810587) (lf 864790090139303988) (lf 1810587) (lf 1810587)) (node (lf 1144050111280234678) (lf 1130537657895387172) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 963870386419851398) (lf 1144021519413788718) (lf 140748628820006) (lf 963870386419851398)) (node (lf 1548443) (lf 8265105202209998159902) (lf 1548443) (lf 1548443)) (node (lf 1892515) (lf 9372080996614564446262) (lf 1892515) (lf 1892515)) (node (lf 3383707) (lf 138004279394374) (lf 3383707) (lf 3383707))) (node (node (lf 8412526040113757855906) (lf 139646433132611) (lf 1153049061109858372) (lf 8412526040113757855906)) (node (lf 1614019) (lf 11274977320) (lf 1614019) (lf 1614019)) (node (lf 1049465172316979368) (lf 9371954913417183887446) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3293509) (lf 738665111048454152) (lf 3293509) (lf 3293509)))) (node (node (node (lf 10134560903) (lf 774708756574732316) (lf 118756785831950) (lf 10134560903)) (node (lf 130304812884133) (lf 9297969746852769595420) (lf 130304812884133) (lf 130304812884133)) (node (lf 62128917192781) (lf 8855247898978539700270) (lf 62128917192781) (lf 62128917192781)) (node (lf 13577312605488242360368) (lf 1071941932995690510) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1171597) (lf 900827139132686376) (lf 140747555340310) (lf 1171597)) (node (lf 134702322573477) (lf 6641611579735509680158) (lf 134702322573477) (lf 134702322573477)) (node (lf 16980353181) (lf 9298077846437966217268) (lf 16980353181) (lf 16980353181)) (node (lf 139104664527069) (lf 1130533259983028262) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1279055281468424204) (lf 900827140072210486) (lf 1153052357631524902) (lf 1279055281468424204)) (node (lf 8389140541) (lf 7527046293573482151976) (lf 8389140541) (lf 8389140541)) (node (lf 7852564549) (lf 9371909865326282195008) (lf 7852564549) (lf 7852564549)) (node (lf 3440925) (lf 129752774836304) (lf 3440925) (lf 3440925))) (node (node (lf 127004935774343) (lf 1144046259834699888) (lf 1108015258624950342) (lf 127004935774343)) (node (lf 1026932878448541828) (lf 6641611587432091074604) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 62129722466349) (lf 10402881584) (lf 62129722466349) (lf 62129722466349)) (node (lf 3424597) (lf 882780298453483528) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1204359) (lf 3260771) (lf 1153049057083326472) (lf 1204359)) (node (lf 3288670245) (lf 86871887822876) (lf 1108015265201700972) (lf 3288670245)) (node (lf 119310502109321) (lf 819749695819005996) (lf 119310502109321) (lf 119310502109321)) (node (lf 130307497500845) (lf 1130531058946473992) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 13624270987) (lf 1008892084880957468) (lf 1098959680723877908) (lf 13624270987)) (node (lf 91277957943850287122169870) (lf 7896125283639350624284) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1761367) (lf 8265060175009817395246) (lf 1761367) (lf 1761367)) (node (lf 68727329300565) (lf 140747891441684) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 29139004465157) (lf 94568939421740) (lf 1062939679261065252) (lf 29139004465157)) (node (lf 135801968320663) (lf 9297969747952281223198) (lf 135801968320663) (lf 135801968320663)) (node (lf 193520556818512) (lf 139650057355316) (lf 193520556818512) (lf 193520556818512)) (node (lf 141304359002337) (lf 138005219033136) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 1581213) (lf 1135012667535679552) (lf 135254426697776) (lf 1581213)) (node (lf 4362592287) (lf 98967321215016) (lf 4362592287) (lf 4362592287)) (node (lf 7449927719) (lf 1135019264605585484) (lf 7449927719) (lf 7449927719)) (node (lf 3326247) (lf 1130534364192292972) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630618117) (lf 3482023) (lf 118756651433996) (lf 4630618117)) (node (lf 1044928033423917192) (lf 6715389547731715719196) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 44535388921869) (lf 8855337969871575646252) (lf 44535388921869) (lf 44535388921869)) (node (lf 132507192090799) (lf 1130494775330652172) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10537246853) (lf 819741998096760862) (lf 1098959680724140052) (lf 10537246853)) (node (lf 62125695688745) (lf 9371954881531346681884) (lf 62125695688745) (lf 62125695688745)) (node (lf 15034163414) (lf 9371954891426951331886) (lf 15034163414) (lf 15034163414)) (node (lf 69826975162423) (lf 140754333909014) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 84023517546408279781031942) (lf 864786796906020910) (lf 1098968476817162276) (lf 84023517546408279781031942)) (node (lf 1405158271735988264) (lf 109961766567966) (lf 1405158271735988264) (lf 1405158271735988264)) (node (lf 843843) (lf 8265105215404137693238) (lf 843843) (lf 843843)) (node (lf 3219847) (lf 1130534361507938372) (lf 3219847) (lf 3219847))) (node (node (lf 88255274378863047984037892) (lf 13690830883) (lf 140750642266180) (lf 88255274378863047984037892)) (node (lf 17114325167) (lf 109962437656616) (lf 17114325167) (lf 17114325167)) (node (lf 13282160193960348811304) (lf 1135024762163740756) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3473723) (lf 666607517010395144) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1006706695) (lf 3441021) (lf 9076861010750892507148) (lf 1006706695)) (node (lf 59926672416805) (lf 8855220867485170778140) (lf 59926672416805) (lf 59926672416805)) (node (lf 8707854107422429315212) (lf 123156845821996) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129856946281) (lf 1130537656284774412) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10671480971) (lf 1135014319085289502) (lf 1062931982679670806) (lf 10671480971)) (node (lf 16308936883) (lf 9371702681051725103134) (lf 16308936883) (lf 16308936883)) (node (lf 1826971) (lf 105565196386356) (lf 1826971) (lf 1826971)) (node (lf 1024123) (lf 137999849750566) (lf 1024123) (lf 1024123))) (node (node (lf 172041) (lf 98966985932852) (lf 1153029267886997542) (lf 172041)) (node (lf 1564827) (lf 9371909846634584522782) (lf 1564827) (lf 1564827)) (node (lf 1990851) (lf 7896125303430559924288) (lf 1990851) (lf 1990851)) (node (lf 3293449) (lf 138004682096710) (lf 3293449) (lf 3293449))) (node (node (lf 1368103) (lf 1135024762163740739) (lf 1153056757691367492) (lf 1368103)) (node (lf 46734412161093) (lf 8855401018067335692328) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040960235) (lf 138552827412566) (lf 16040960235) (lf 16040960235)) (node (lf 3227975) (lf 747672308155727880) (lf 3227975) (lf 3227975)))) (node (node (node (lf 11208417415) (lf 783712101566103580) (lf 1071934784022380558) (lf 11208417415)) (node (lf 1062944631225090188) (lf 8264961085922410414108) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1513271052884082760) (lf 7084369475098456277038) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 141303419347177) (lf 1130493676355878932) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1204243) (lf 1008898681950502947) (lf 1153049058022850582) (lf 1204243)) (node (lf 846776247694688404) (lf 7527055295275178770462) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 8523620447) (lf 12080283700) (lf 8523620447) (lf 8523620447)) (node (lf 9445872513899808129212) (lf 140754334040102) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 121506572181645) (lf 1135007169977540662) (lf 1044942872669356080) (lf 121506572181645)) (node (lf 4094009373) (lf 8855211866882985787432) (lf 4094009373) (lf 4094009373)) (node (lf 16443580645) (lf 9372026958916594040896) (lf 16443580645) (lf 16443580645)) (node (lf 3359007) (lf 138005084799056) (lf 3359007) (lf 3359007))) (node (node (lf 6715398561535624495238) (lf 17046986878) (lf 127557845188688) (lf 6715398561535624495238)) (node (lf 12027736542807803314182) (lf 7895990184446622285868) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 110016824881924623630630988) (lf 1130484879457419272) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3424599) (lf 8707745983091911983112) (lf 3424599) (lf 3424599)))))) (node (node (node (node (node (lf 548869) (lf 3539291) (lf 1062924286098456584) (lf 548869)) (node (lf 1384489) (lf 6198817663272125448220) (lf 17181638736) (lf 1384489)) (node (lf 57729259987013) (lf 7084360466799689891884) (lf 57729259987013) (lf 57729259987013)) (node (lf 139104127639757) (lf 137997836484616) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 11342520455) (lf 864780749122306076) (lf 9076861011850404134926) (lf 11342520455)) (node (lf 26941189349391) (lf 864776895999770652) (lf 26941189349391) (lf 26941189349391)) (node (lf 7718232147) (lf 9297978763947629002798) (lf 7718232147) (lf 7718232147)) (node (lf 140753663525096) (lf 85222083837972) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 12013723795) (lf 1135014319756378152) (lf 1153056754604359702) (lf 12013723795)) (node (lf 1098981675319459988) (lf 95668115193886) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 15101321431) (lf 117659824472116) (lf 15101321431) (lf 15101321431)) (node (lf 14093884496544365527102) (lf 10402529328) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10551960982613777399830) (lf 105558753960000) (lf 129749620408368) (lf 10551960982613777399830)) (node (lf 12953559197) (lf 783718699776720936) (lf 12953559197) (lf 12953559197)) (node (lf 15906676901) (lf 112163608428616) (lf 15906676901) (lf 15906676901)) (node (lf 3522847) (lf 138005219836022) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1597579) (lf 3309929) (lf 7231790286609372577804) (lf 1597579)) (node (lf 57727112224777) (lf 6715371533333206204444) (lf 9076861061328427384936) (lf 57727112224777)) (node (lf 127556839309448) (lf 9297978762848117375020) (lf 127556839309448) (lf 127556839309448)) (node (lf 9298240007368015970476) (lf 1098963530357309448) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 24740957888517) (lf 10469531676) (lf 8560172037099036901396) (lf 24740957888517)) (node (lf 131403384938639) (lf 1008892084881096732) (lf 131403384938639) (lf 131403384938639)) (node (lf 135804653084887) (lf 11677630510) (lf 135804653084887) (lf 135804653084887)) (node (lf 139104664461493) (lf 1130511268676403222) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 85771907383428) (lf 1008913530458210348) (lf 972885282657959972) (lf 85771907383428)) (node (lf 1107989974220062870) (lf 8855256897381701435422) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 15101321433) (lf 8855301946572114755638) (lf 15101321433) (lf 15101321433)) (node (lf 141304224686273) (lf 138001863196740) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 319523) (lf 109964249694280) (lf 1071986461069115440) (lf 319523)) (node (lf 4228243487) (lf 100066832859176) (lf 4228243487) (lf 4228243487)) (node (lf 16577798375) (lf 8855446073854818779212) (lf 16577798375) (lf 16577798375)) (node (lf 3408175) (lf 1130538762238869612) (lf 3408175) (lf 3408175)))) (node (node (node (lf 10000343173) (lf 3162487) (lf 1153029266142167052) (lf 10000343173)) (node (lf 3154485291) (lf 94568469331996) (lf 3154485291) (lf 3154485291)) (node (lf 59928820162573) (lf 8855355984270085161004) (lf 59928820162573) (lf 59928820162573)) (node (lf 140203907735727) (lf 85221546967052) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 13758734477) (lf 86867056287774) (lf 9003056024455457079316) (lf 13758734477)) (node (lf 62126769446953) (lf 6346436652957855711262) (lf 62126769446953) (lf 62126769446953)) (node (lf 778315) (lf 7084369478396991160372) (lf 778315) (lf 778315)) (node (lf 135805995245751) (lf 137999715713060) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 118208171532423) (lf 963877534318641198) (lf 140751985213476) (lf 118208171532423)) (node (lf 516139) (lf 9298077834343338311710) (lf 516139) (lf 516139)) (node (lf 1925349) (lf 8855446061760190873654) (lf 1925349) (lf 1925349)) (node (lf 3350935) (lf 140754334285892) (lf 3350935) (lf 3350935))) (node (node (lf 125905692598437) (lf 123158389325908) (lf 1098986069003206724) (lf 125905692598437)) (node (lf 17248559295) (lf 8855355982071061905448) (lf 17248559295) (lf 17248559295)) (node (lf 132506789388489) (lf 1144037459110920276) (lf 132506789388489) (lf 132506789388489)) (node (lf 3473729) (lf 675614715594063880) (lf 3473729) (lf 3473729)))) (node (node (node (lf 2617368583) (lf 3383707) (lf 747675608838094862) (lf 2617368583)) (node (lf 90673421238059478307651620) (lf 7084360458003596869660) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14899822734) (lf 138550008840236) (lf 14899822734) (lf 14899822734)) (node (lf 62129856716849) (lf 137998239137806) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 11745353871) (lf 783718705078321192) (lf 8560172038198548529174) (lf 11745353871)) (node (lf 3557187621) (lf 7527046288075924013086) (lf 3557187621) (lf 3557187621)) (node (lf 1663131) (lf 7896107282434980642868) (lf 1663131) (lf 1663131)) (node (lf 2056427) (lf 91269867634726) (lf 2056427) (lf 2056427))) (node (node (lf 1286299) (lf 12080930868) (lf 1071947978161913894) (lf 1286299)) (node (lf 1400987) (lf 131951999451166) (lf 1400987) (lf 1400987)) (node (lf 7315726437) (lf 1008911876090396736) (lf 7315726437) (lf 7315726437)) (node (lf 3293453) (lf 17181139014) (lf 3293453) (lf 3293453))) (node (node (lf 88859811084653856798556166) (lf 15033172003) (lf 127557845188678) (lf 88859811084653856798556166)) (node (lf 97926681115943859833552900) (lf 9298167911833444024360) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 9224444023324234301610) (lf 9372026976508780085344) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3457357) (lf 8560036922513145774088) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440993) (lf 118756383260680) (lf 77978150488493595035746308)) (node (lf 57727112241189) (lf 6715326497336932417564) (lf 1071986461069115472) (lf 57727112241189)) (node (lf 57729259986953) (lf 7896017206044386557996) (lf 57729259986953) (lf 57729259986953)) (node (lf 132507057823949) (lf 85221278531592) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 110512261111941) (lf 918820090991370268) (lf 1153003977911222292) (lf 110512261111941)) (node (lf 25841409253391) (lf 9298023790048298139676) (lf 25841409253391) (lf 25841409253391)) (node (lf 1089988771729391762) (lf 7896071250339426730030) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16443662547) (lf 118757658886164) (lf 16443662547) (lf 16443662547))) (node (node (lf 1946329107) (lf 810742501865848876) (lf 8560036937906308562980) (lf 1946329107)) (node (lf 7986405399) (lf 7084360459103108497438) (lf 7986405399) (lf 7986405399)) (node (lf 1827031) (lf 123157382692916) (lf 1827031) (lf 1827031)) (node (lf 141304358887647) (lf 138004279394352) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 12819095695) (lf 1080969474624847936) (lf 129749620490288) (lf 12819095695)) (node (lf 16980091061) (lf 9297942731852075089960) (lf 16980091061) (lf 16980091061)) (node (lf 1892455) (lf 123158724870216) (lf 1892455) (lf 1892455)) (node (lf 3260709) (lf 1062977065811017832) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1089541) (lf 3244397) (lf 738667307924226060) (lf 1089541)) (node (lf 7046766601) (lf 7895963154052764991516) (lf 7046766601) (lf 7046766601)) (node (lf 1679563) (lf 8265006130714777223212) (lf 1679563) (lf 1679563)) (node (lf 69826572574767) (lf 1130481581190922252) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 9887652997285959254020) (lf 1144000075715338268) (lf 81369229738004) (lf 9887652997285959254020)) (node (lf 1071961176664260750) (lf 8265105201110486532124) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1108007568621101266) (lf 8855401021365870575662) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 134706416615604) (lf 1130531059885998102) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 1237015) (lf 13087637548) (lf 1044925280483328036) (lf 1237015)) (node (lf 4362526761) (lf 864777995511398430) (lf 4362526761) (lf 4362526761)) (node (lf 17248821469) (lf 109963377180726) (lf 17248821469) (lf 17248821469)) (node (lf 1157564759124345024) (lf 118760410406980) (lf 1157564759124345024) (lf 1157564759124345024))) (node (node (lf 1368227) (lf 13423370312) (lf 140753863868464) (lf 1368227)) (node (lf 12953575599) (lf 8855301938875533361192) (lf 12953575599) (lf 12953575599)) (node (lf 16577781927) (lf 131955086458956) (lf 16577781927) (lf 16577781927)) (node (lf 3244337) (lf 140754334679156) (lf 3244337) (lf 3244337)))) (node (node (node (lf 11074117765) (lf 3342711) (lf 140746884169740) (lf 11074117765)) (node (lf 11745452171) (lf 6715398554930970476572) (lf 11745452171) (lf 11745452171)) (node (lf 130305886871749) (lf 11543412780) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040943791) (lf 118757658820620) (lf 16040943791) (lf 16040943791))) (node (node (lf 112711552966797) (lf 1008893184392585246) (lf 738672807629848598) (lf 112711552966797)) (node (lf 1466419) (lf 7379454321087469649950) (lf 1466419) (lf 1466419)) (node (lf 1810643) (lf 9297978767246163886132) (lf 1810643) (lf 1810643)) (node (lf 135805189939383) (lf 1130531060825522212) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 963857191810515078) (lf 13087653934) (lf 118758396264486) (lf 963857191810515078)) (node (lf 1564861) (lf 10603888670) (lf 1564861) (lf 1564861)) (node (lf 1925351) (lf 131953610063926) (lf 1925351) (lf 1925351)) (node (lf 3514795) (lf 14496784454) (lf 3514795) (lf 3514795))) (node (node (lf 99517413499013) (lf 688195) (lf 1071975471724216388) (lf 99517413499013)) (node (lf 581699) (lf 963862685006069800) (lf 581699) (lf 581699)) (node (lf 1080992019110461640) (lf 1144052852273938516) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3178821) (lf 6125057697579801018376) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4765048839) (lf 711654507528044572) (lf 140747018207246) (lf 4765048839)) (node (lf 90673421238059478307602444) (lf 8264952078723155656732) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 130856783528078) (lf 810743596075876398) (lf 130856783528078) (lf 130856783528078)) (node (lf 62129454063665) (lf 137998239399950) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 11745222791) (lf 878307491728326696) (lf 140747555258390) (lf 11745222791)) (node (lf 7852171285) (lf 94568603549726) (lf 7852171285) (lf 7852171285)) (node (lf 15101304989) (lf 8265060178308352278580) (lf 15101304989) (lf 15101304989)) (node (lf 1711436586065690684) (lf 1044926383417786406) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 1286173) (lf 864791188308672547) (lf 140751985229862) (lf 1286173)) (node (lf 4362575925) (lf 9372080983420424912926) (lf 4362575925) (lf 4362575925)) (node (lf 7852630117) (lf 8855401031261475225664) (lf 7852630117) (lf 7852630117)) (node (lf 3424537) (lf 16846094416) (lf 3424537) (lf 3424537))) (node (node (lf 127005338443943) (lf 1135030264486920288) (lf 1071984262045827142) (lf 127005338443943)) (node (lf 918844288368394372) (lf 138549740404776) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 68726792478765) (lf 138554572243056) (lf 68726792478765) (lf 68726792478765)) (node (lf 3244369) (lf 118756382998536) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1335429) (lf 3539297) (lf 1062968268442927112) (lf 1335429)) (node (lf 2751782921) (lf 7895918118056491204636) (lf 140753863868496) (lf 2751782921)) (node (lf 57729796874249) (lf 9297969755648862617644) (lf 57729796874249) (lf 57729796874249)) (node (lf 132507057627309) (lf 118757658787848) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 9597722763) (lf 107212853379100) (lf 9002749779680795328532) (lf 9597722763)) (node (lf 91276186993368266130636814) (lf 7896107269240841109532) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1531270608053633044) (lf 9371810776238875213870) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 9224480056519836713138) (lf 1130533258775068692) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3557007381) (lf 900814494413422636) (lf 90165322580004) (lf 3557007381)) (node (lf 135801968418967) (lf 8264952079822667284510) (lf 135801968418967) (lf 135801968418967)) (node (lf 1826975) (lf 9298239976024551850036) (lf 1826975) (lf 1826975)) (node (lf 9445881521099197104318) (lf 138004682096688) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1581215) (lf 12885450816) (lf 129756868476976) (lf 1581215)) (node (lf 1564735) (lf 810740297540993064) (lf 1564735) (lf 1564735)) (node (lf 7047274535) (lf 963882476215369804) (lf 7047274535) (lf 7047274535)) (node (lf 3211559) (lf 1130537662458789992) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4630585349) (lf 3375473) (lf 1153011673955860492) (lf 4630585349)) (node (lf 128104447385737) (lf 9371702679952213475356) (lf 128104447385737) (lf 128104447385737)) (node (lf 1663115) (lf 7527172396562072010796) (lf 1663115) (lf 1663115)) (node (lf 13503521126143666995246) (lf 1130485979237498892) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 11610988683) (lf 878297595452440606) (lf 140747421040660) (lf 11610988683)) (node (lf 35737416622125) (lf 9371909845535072895004) (lf 35737416622125) (lf 35737416622125)) (node (lf 1108007568553951382) (lf 8855446057362144362542) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 69826975260727) (lf 1130534358420930582) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 5838725143) (lf 810743593928343587) (lf 1044925280483409956) (lf 5838725143)) (node (lf 532533) (lf 105563719991326) (lf 532533) (lf 532533)) (node (lf 827459) (lf 12214501430) (lf 827459) (lf 827459)) (node (lf 3162371) (lf 1062957274601717828) (lf 3162371) (lf 3162371))) (node (node (lf 29140078370853) (lf 1008918477656555596) (lf 1044942872669372484) (lf 29140078370853)) (node (lf 12819292319) (lf 7896107275837910876200) (lf 12819292319) (lf 12819292319)) (node (lf 13282160193960349040680) (lf 1008923970718318676) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3277113) (lf 639585918575034376) (lf 3277113) (lf 3277113)))) (node (node (node (lf 13221798021) (lf 3375485) (lf 1062968268711362572) (lf 13221798021)) (node (lf 24741897609229) (lf 783712102706954268) (lf 24741897609229) (lf 24741897609229)) (node (lf 990904631520952460) (lf 9298122878036193493036) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 17114718383) (lf 1130533258238197772) (lf 17114718383) (lf 17114718383))) (node (node (lf 25840603750407) (lf 10603749406) (lf 747680006213517334) (lf 25840603750407)) (node (lf 92487031301390908245950482) (lf 8855193846986918133790) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1827027) (lf 7896071253637961613364) (lf 1827027) (lf 1827027)) (node (lf 1112522164304265398) (lf 140748495478820) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1543675913) (lf 819754099167117364) (lf 882796791127900198) (lf 1543675913)) (node (lf 2056381) (lf 8855401012569777553438) (lf 2056381) (lf 2056381)) (node (lf 1990891) (lf 8265042170506912530496) (lf 1990891) (lf 1990891)) (node (lf 3178761) (lf 129752774836294) (lf 3178761) (lf 3178761))) (node (node (lf 8412490009117514285188) (lf 1080981571400237142) (lf 9076861041537218084932) (lf 8412490009117514285188)) (node (lf 1663171) (lf 1134999473396285480) (lf 1663171) (lf 1663171)) (node (lf 1080992019110232232) (lf 131955757547606) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3342661) (lf 972867688592605192) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11208302727) (lf 774704902311346204) (lf 1044913185855422478) (lf 11208302727)) (node (lf 130303739076749) (lf 9371756723147742019612) (lf 130303739076749) (lf 130303739076749)) (node (lf 62128917192777) (lf 98967723868206) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192107241) (lf 1130534357884059662) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1171593) (lf 918826688060915747) (lf 1062968269382451222) (lf 1171593)) (node (lf 134702322573461) (lf 6715398556030482104350) (lf 134702322573461) (lf 134702322573461)) (node (lf 1135030266232406172) (lf 963869282075836468) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 9445872513900345131228) (lf 1071947981182058534) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10478020865789331144716) (lf 1008906378532012067) (lf 107756837699632) (lf 10478020865789331144716)) (node (lf 4094074925) (lf 774711500521963560) (lf 4094074925) (lf 4094074925)) (node (lf 7852564517) (lf 123158187999296) (lf 7852564517) (lf 7852564517)) (node (lf 3473693) (lf 138004547862608) (lf 3473693) (lf 3473693))) (node (node (lf 100617059360903) (lf 16912769148) (lf 140753326932038) (lf 100617059360903)) (node (lf 56630687883271) (lf 6715398563727063498796) (lf 56630687883271) (lf 56630687883271)) (node (lf 68726792429645) (lf 698134917183275016) (lf 68726792429645) (lf 68726792429645)) (node (lf 3539285) (lf 882780299124572168) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1335431) (lf 3309923) (lf 9076861008551869251592) (lf 1335431)) (node (lf 26940786647049) (lf 9297870667660967264284) (lf 140753327816812) (lf 26940786647049)) (node (lf 128106595131529) (lf 7896026213243641315372) (lf 128106595131529) (lf 128106595131529)) (node (lf 139104127393965) (lf 1062934733338279944) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 7453250302387237781643) (lf 1008913529384468508) (lf 140747420860436) (lf 7453250302387237781643)) (node (lf 91277957943850287122137102) (lf 8855355975473992138780) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 65426780905495) (lf 112161863598126) (lf 65426780905495) (lf 65426780905495)) (node (lf 68727329169461) (lf 140754333892628) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 46732801187861) (lf 94563637682220) (lf 1071946878650023972) (lf 46732801187861)) (node (lf 855784546461073558) (lf 9371756724247253647390) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 193520556818512) (lf 9372080995515052818484) (lf 193520556818512) (lf 193520556818512)) (node (lf 141304359002305) (lf 17181138992) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 1843357) (lf 1135014321366990912) (lf 17181638704) (lf 1843357)) (node (lf 8523358271) (lf 9371756729744811786280) (lf 8523358271) (lf 8523358271)) (node (lf 7986798663) (lf 8265105227498765598796) (lf 7986798663) (lf 7986798663)) (node (lf 3375405) (lf 1130537662727225452) (lf 3375405) (lf 3375405)))) (node (node (node (lf 2483200005) (lf 3178869) (lf 140746883989516) (lf 2483200005)) (node (lf 1044928033423917192) (lf 7084324429206577840156) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 42336231399437) (lf 109962706092076) (lf 42336231399437) (lf 42336231399437)) (node (lf 140203907735783) (lf 85221546786828) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 11610988677) (lf 864777994370547742) (lf 140747421122580) (lf 11610988677)) (node (lf 62126769446959) (lf 131951865233436) (lf 62126769446959) (lf 62126769446959)) (node (lf 14564376776) (lf 131953073193006) (lf 14564376776) (lf 14564376776)) (node (lf 69826975031351) (lf 747687708499165220) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 100615985488019) (lf 878307492130979886) (lf 1107975676206120996) (lf 100615985488019)) (node (lf 516157) (lf 9371846796239801221150) (lf 516157) (lf 516157)) (node (lf 843811) (lf 8855401025763917086774) (lf 843811) (lf 843811)) (node (lf 3227907) (lf 1098986071620747332) (lf 3227907) (lf 3227907))) (node (node (lf 88255274414891845003001860) (lf 13691805772) (lf 118760409792580) (lf 88255274414891845003001860)) (node (lf 17114325151) (lf 9298059825442386935848) (lf 17114325151) (lf 17114325151)) (node (lf 13282160193960214593576) (lf 1144031961552699476) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3506491) (lf 972858892499451912) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1543577607) (lf 3473789) (lf 1153051256375050252) (lf 1543577607)) (node (lf 59926672416781) (lf 95667980976156) (lf 59926672416781) (lf 59926672416781)) (node (lf 1062970472097415308) (lf 9298167914032467279916) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 62129856946257) (lf 1107970729880502284) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 11745222795) (lf 1144003926154002462) (lf 1107967979624464406) (lf 11745222795)) (node (lf 12282388627) (lf 6420241643651337650206) (lf 12282388627) (lf 12282388627)) (node (lf 1728715) (lf 9298023803242437673012) (lf 1728715) (lf 1728715)) (node (lf 1040507) (lf 882796796832153638) (lf 1040507) (lf 1040507))) (node (node (lf 153933104447496) (lf 107214463991860) (lf 118758396444710) (lf 153933104447496)) (node (lf 2056383) (lf 8855446048566051340318) (lf 2056383) (lf 2056383)) (node (lf 1990819) (lf 8265060184905422045248) (lf 1990819) (lf 1990819)) (node (lf 3326217) (lf 134150821412934) (lf 3326217) (lf 3326217))) (node (node (lf 30239724216359) (lf 1135024766928781398) (lf 14496170054) (lf 30239724216359)) (node (lf 46734412128261) (lf 117659019165736) (lf 46734412128261) (lf 46734412128261)) (node (lf 15906726091) (lf 139652339056726) (lf 15906726091) (lf 15906726091)) (node (lf 3293511) (lf 7231871349203642138632) (lf 3293511) (lf 3293511)))) (node (node (node (lf 747680011046158471) (lf 878297595318222876) (lf 140747018469390) (lf 747680011046158471)) (node (lf 1062952877763674252) (lf 100066027552796) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1513271053890756684) (lf 7896026214343152943150) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 1153054011731837160) (lf 747682760227078164) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1543675923) (lf 1008913530189774888) (lf 9076861016248450646038) (lf 1543675923)) (node (lf 1098981675319574692) (lf 783713202218582046) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 6510338079) (lf 1135006070466052148) (lf 6510338079) (lf 6510338079)) (node (lf 9335178535360133824700) (lf 107762541953072) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 8117414155484147122316) (lf 1135014320695902262) (lf 140750642249776) (lf 8117414155484147122316)) (node (lf 8389107757) (lf 94569274638376) (lf 8389107757) (lf 8389107757)) (node (lf 15638241477) (lf 138551351017536) (lf 15638241477) (lf 15638241477)) (node (lf 3408159) (lf 17181139024) (lf 3408159) (lf 3408159))) (node (node (lf 8486322024707362447522) (lf 17046683715) (lf 129756868477008) (lf 8486322024707362447522)) (node (lf 98531217821732469624815622) (lf 8264925065921484406828) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 110016382146554406048989228) (lf 738675560167014408) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3539287) (lf 1153029265873731592) (lf 3539287) (lf 3539287)))))) (node (node (node (node (node (lf 90119) (lf 3318163) (lf 1071931485487415304) (lf 90119)) (node (lf 26940786663461) (lf 6346391615862070296604) (lf 1062977062656868432) (lf 26940786663461)) (node (lf 40136939708425) (lf 7379508371979579588652) (lf 40136939708425) (lf 40136939708425)) (node (lf 139104127639725) (lf 882790748243132424) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 13490004103) (lf 864776894858919964) (lf 1153052356020912142) (lf 13490004103)) (node (lf 26941189316623) (lf 7896071240443822080028) (lf 26941189316623) (lf 26941189316623)) (node (lf 16309215443) (lf 9371765740242601426990) (lf 16309215443) (lf 16309215443)) (node (lf 1990771) (lf 137998641971220) (lf 1990771) (lf 1990771))) (node (node (lf 14161207443) (lf 1144006675268616232) (lf 747687701318516772) (lf 14161207443)) (node (lf 1499191) (lf 9297942726354516951070) (lf 1499191) (lf 1499191)) (node (lf 1843423) (lf 9298122882434240004148) (lf 1843423) (lf 1843423)) (node (lf 115457101795695841518534718) (lf 16844980272) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10551960982613777399822) (lf 107215269298240) (lf 17180442672) (lf 10551960982613777399822)) (node (lf 16980123837) (lf 7895990182247599030312) (lf 16980123837) (lf 16980123837)) (node (lf 16443547845) (lf 13422461000) (lf 16443547845) (lf 16443547845)) (node (lf 3178789) (lf 17181638683) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1335443) (lf 3342697) (lf 972858892767887372) (lf 1335443)) (node (lf 3288670217) (lf 7084306414808068325404) (lf 9076870070726705397868) (lf 3288670217)) (node (lf 1044953874296242312) (lf 9371765739143089799212) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 9298226494919463764140) (lf 1130538755527983112) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 42333143932933) (lf 13087506460) (lf 8707745989688981749780) (lf 42333143932933)) (node (lf 855780147877691534) (lf 1080949679992766492) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 122610110881943) (lf 1135002771931168814) (lf 122610110881943) (lf 122610110881943)) (node (lf 138554908754148) (lf 85222218055702) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 98966516703378) (lf 1080958479508570156) (lf 1153029267752779812) (lf 98966516703378)) (node (lf 9076653868811560468630) (lf 100066161770526) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 17248821471) (lf 105565330604086) (lf 17248821471) (lf 17248821471)) (node (lf 141304224555201) (lf 107757508788251) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 352291) (lf 963880284506996808) (lf 1108015258624950320) (lf 352291)) (node (lf 8523341871) (lf 9371765736944066543656) (lf 8523341871) (lf 8523341871)) (node (lf 15638257831) (lf 123158993305676) (lf 15638257831) (lf 15638257831)) (node (lf 3457327) (lf 140754334613612) (lf 3457327) (lf 3457327)))) (node (node (node (lf 11074084997) (lf 3211639) (lf 118756651614220) (lf 11074084997)) (node (lf 11745468587) (lf 9297933718055750565916) (lf 11745468587) (lf 11745468587)) (node (lf 59928551661581) (lf 112161729380396) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175194287) (lf 137998105100300) (lf 16175194287) (lf 16175194287))) (node (node (lf 95118293049477) (lf 107212987596830) (lf 9076861015148939018260) (lf 95118293049477)) (node (lf 11215908654132681343016) (lf 6420223629252828135454) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 680011) (lf 8264961099116549947444) (lf 680011) (lf 680011)) (node (lf 140204310323415) (lf 90170356006948) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 118209782210711) (lf 1080959579020197934) (lf 1153049058962374692) (lf 118209782210711)) (node (lf 516123) (lf 9371864810638310735902) (lf 516123) (lf 516123)) (node (lf 1990885) (lf 123157516910646) (lf 1990885) (lf 1990885)) (node (lf 3416479) (lf 10402529350) (lf 3416479) (lf 3416479))) (node (node (lf 99517145063557) (lf 131948912214083) (lf 140750642348100) (lf 99517145063557)) (node (lf 17248559293) (lf 112161460944936) (lf 17248559293) (lf 17248559293)) (node (lf 132506789388457) (lf 16107044948) (lf 132506789388457) (lf 132506789388457)) (node (lf 3506497) (lf 675614716265152520) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4764852231) (lf 3408255) (lf 1153012773601722382) (lf 4764852231)) (node (lf 90673421184014633310388236) (lf 7379508363183486566428) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 15973564558) (lf 139649520484396) (lf 15973564558) (lf 15973564558)) (node (lf 62129722695761) (lf 1130511268139532302) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1302671) (lf 878297596123529256) (lf 1153029266813255702) (lf 1302671)) (node (lf 64324987412517) (lf 7895981169550786134046) (lf 64324987412517) (lf 64324987412517)) (node (lf 9224371956932425629850) (lf 109963242962996) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2072701) (lf 137999850012710) (lf 2072701) (lf 2072701))) (node (node (lf 1302683) (lf 1135006073083625524) (lf 140748629082150) (lf 1302683)) (node (lf 2056363) (lf 9298239963929923944478) (lf 2056363) (lf 2056363)) (node (lf 7852597349) (lf 12885590080) (lf 7852597349) (lf 7852597349)) (node (lf 3162383) (lf 17180876870) (lf 3162383) (lf 3162383))) (node (node (lf 88859811120682653817520134) (lf 15033172035) (lf 129756868476998) (lf 88859811120682653817520134)) (node (lf 125907840344261) (lf 9371954888128416448552) (lf 125907840344261) (lf 125907840344261)) (node (lf 1941613) (lf 138553498501216) (lf 1941613) (lf 1941613)) (node (lf 3490125) (lf 1153012773199069192) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1106053) (lf 3473761) (lf 1044909887320621064) (lf 1106053)) (node (lf 3288670247) (lf 7084261378811794538524) (lf 1108015258624950352) (lf 3288670247)) (node (lf 57729796874309) (lf 8264952087519248678956) (lf 57729796874309) (lf 57729796874309)) (node (lf 132507057823917) (lf 137997836664840) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 13490266249) (lf 918841536836894748) (lf 738671705970737172) (lf 13490266249)) (node (lf 61026049810447) (lf 9371810766343270563868) (lf 61026049810447) (lf 61026049810447)) (node (lf 64327135158293) (lf 8265006131814288850990) (lf 64327135158293) (lf 64327135158293)) (node (lf 16443662515) (lf 1044920335634071572) (lf 16443662515) (lf 16443662515))) (node (node (lf 29139004465171) (lf 819749693805658147) (lf 1153012775078117412) (lf 29139004465171)) (node (lf 65424633159703) (lf 7527082316872943042590) (lf 65424633159703) (lf 65424633159703)) (node (lf 17114587351) (lf 9298167918430513791028) (lf 17114587351) (lf 17114587351)) (node (lf 9445881521099734106334) (lf 129752774836272) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 8191210140077751713934) (lf 1080971125838446656) (lf 130849266335792) (lf 8191210140077751713934)) (node (lf 12684992669) (lf 9371729708147047514152) (lf 12684992669) (lf 12684992669)) (node (lf 7449944167) (lf 131954818023496) (lf 7449944167) (lf 7449944167)) (node (lf 3309861) (lf 1130533264412213352) (lf 3309861) (lf 3309861)))) (node (node (node (lf 872488965) (lf 3309933) (lf 738667309400621068) (lf 872488965)) (node (lf 92919941079177) (lf 8264898035527627112476) (lf 92919941079177) (lf 92919941079177)) (node (lf 15772262603) (lf 8855301941074556616748) (lf 15772262603) (lf 15772262603)) (node (lf 69826438324271) (lf 698139315498287116) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 9887797112474035109892) (lf 1144021518205829148) (lf 118757188485140) (lf 9887797112474035109892)) (node (lf 1071961176664227982) (lf 8855401011470265925660) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 999917878962176150) (lf 117659421818926) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 138554908639412) (lf 1062934734277804054) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 2080563219) (lf 1135001675037114412) (lf 1062939679261245476) (lf 2080563219)) (node (lf 532535) (lf 7896071241543333707806) (lf 532535) (lf 532535)) (node (lf 17248821465) (lf 8265060179407863906358) (lf 17248821465) (lf 17248821465)) (node (lf 1157564759124213952) (lf 138003206406212) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 1400995) (lf 1144024269602144328) (lf 140753998102576) (lf 1400995)) (node (lf 12953575583) (lf 105564391079976) (lf 12953575583) (lf 12953575583)) (node (lf 1108016365787996326) (lf 9298239989218691383372) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3309873) (lf 140754334695542) (lf 3309873) (lf 3309873)))) (node (node (node (lf 13221601413) (lf 3449251) (lf 118756651696140) (lf 13221601413)) (node (lf 15772016811) (lf 7084333436405832597532) (lf 15772016811) (lf 15772016811)) (node (lf 130306960629957) (lf 1144008871808499756) (lf 130306960629957) (lf 130306960629957)) (node (lf 17114718439) (lf 1044920335097200652) (lf 17114718439) (lf 17114718439))) (node (node (lf 7527046286980775231620) (lf 1080971123556745246) (lf 8707601875600417259542) (lf 7527046286980775231620)) (node (lf 3691421747) (lf 756691604454309918) (lf 3691421747) (lf 3691421747)) (node (lf 1810635) (lf 9371765743541136310324) (lf 1810635) (lf 1810635)) (node (lf 1144050111280365782) (lf 1062939682415673380) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 963870386419851410) (lf 1135014320159031342) (lf 1044926379994775590) (lf 963870386419851410)) (node (lf 1548467) (lf 1134993975838146590) (lf 1548467) (lf 1548467)) (node (lf 1990887) (lf 138550679928886) (lf 1990887) (lf 1990887)) (node (lf 3547567) (lf 16846094406) (lf 3547567) (lf 3547567))) (node (node (lf 125906229502117) (lf 1597524) (lf 140751985475652) (lf 125906229502117)) (node (lf 614467) (lf 1008898681950863400) (lf 614467) (lf 614467)) (node (lf 1080992019110461608) (lf 8855446079352376918102) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3195205) (lf 738665108900970504) (lf 3195205) (lf 3195205)))) (node (node (node (lf 79187223900077411688054791) (lf 878288799225069596) (lf 972885281181564942) (lf 79187223900077411688054791)) (node (lf 130303739125925) (lf 8855247889082935050268) (lf 130303739125925) (lf 130303739125925)) (node (lf 53331750395977) (lf 7896017207143898185774) (lf 53331750395977) (lf 53331750395977)) (node (lf 13577312605488510992464) (lf 1130531059349127182) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 11745353871) (lf 900812289282998307) (lf 118757322784790) (lf 11745353871)) (node (lf 64324987297813) (lf 9297933719155262193694) (lf 64324987297813) (lf 64324987297813)) (node (lf 16980353229) (lf 8855355988668131672116) (lf 16980353229) (lf 16980353229)) (node (lf 14020088513050675347516) (lf 1130531060959739942) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1279038238836817932) (lf 864791194952532022) (lf 1153049059096592422) (lf 1279038238836817932)) (node (lf 4362575917) (lf 6641602578033813061672) (lf 4362575917) (lf 4362575917)) (node (lf 7315693637) (lf 117660629778496) (lf 7315693637) (lf 7315693637)) (node (lf 3375389) (lf 127553751547984) (lf 3375389) (lf 3375389))) (node (node (lf 100616656707719) (lf 16107724912) (lf 1108013059601662022) (lf 100616656707719)) (node (lf 8412634141899923931268) (lf 139649252048936) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 68727060930637) (lf 139654083887216) (lf 68727060930637) (lf 68727060930637)) (node (lf 3342673) (lf 1044909887320358920) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1597573) (lf 3162467) (lf 1108004264716713992) (lf 1597573)) (node (lf 7046766631) (lf 8264852999531353325596) (lf 1062977069904658536) (lf 7046766631)) (node (lf 12101532530700077006856) (lf 9371756731943835041836) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 139104127590605) (lf 138003205914632) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 11476770955) (lf 963856087936163868) (lf 118757188304916) (lf 11476770955)) (node (lf 91277957943850287122169894) (lf 109961632350236) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1531287650685304852) (lf 900815588623450158) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 2007157) (lf 1130534358286712852) (lf 2007157) (lf 2007157))) (node (node (lf 5704491029) (lf 918828892922937388) (lf 118758262046756) (lf 5704491029)) (node (lf 105015642742935) (lf 8855247890182446678046) (lf 105015642742935) (lf 105015642742935)) (node (lf 17114587295) (lf 9372026952319524274228) (lf 17114587295) (lf 17114587295)) (node (lf 9408965512754617893054) (lf 134150821412912) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1843359) (lf 13087801408) (lf 130856380121136) (lf 1843359)) (node (lf 4362592311) (lf 8264952085320225423400) (lf 4362592311) (lf 4362592311)) (node (lf 7986864231) (lf 1008918473160163404) (lf 7986864231) (lf 7986864231)) (node (lf 3227943) (lf 1130538761970434152) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1409392645) (lf 3408241) (lf 76970511958028) (lf 1409392645)) (node (lf 92919873962120) (lf 6420241642551826022428) (lf 92919873962120) (lf 92919873962120)) (node (lf 1679437) (lf 900814489111822380) (lf 1679437) (lf 1679437)) (node (lf 140203907735787) (lf 738675560435449868) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 13758472331) (lf 810737553727979550) (lf 118757188567060) (lf 13758472331)) (node (lf 62125695688749) (lf 8855446047466539712540) (lf 62125695688749) (lf 62125695688749)) (node (lf 123709622509769) (lf 123156980039726) (lf 123709622509769) (lf 123709622509769)) (node (lf 65428660084791) (lf 1130538756467507222) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 5838921751) (lf 819750793317302307) (lf 1062939679261327396) (lf 5838921751)) (node (lf 434217) (lf 9298023791147809767454) (lf 434217) (lf 434217)) (node (lf 827427) (lf 1135007169977679926) (lf 827427) (lf 827427)) (node (lf 3187075) (lf 1130533261996294212) (lf 3187075) (lf 3187075))) (node (node (lf 29140078338053) (lf 1008918479804039244) (lf 1062957271447289924) (lf 29140078338053)) (node (lf 17114325175) (lf 8265042157312772997160) (lf 17114325175) (lf 17114325175)) (node (lf 108807456308923179341512744) (lf 1080981565829988436) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3359035) (lf 7231790284410349322248) (lf 3359035) (lf 3359035)))) (node (node (node (lf 7231862348606289805445) (lf 3391869) (lf 140751985016844) (lf 7231862348606289805445)) (node (lf 59926403964941) (lf 7895990175650529263644) (lf 59926403964941) (lf 59926403964941)) (node (lf 1062962225558880396) (lf 9371909854331165917228) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 9372026984762366017710) (lf 1071941932861472780) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 9961448981879698046982) (lf 13087522846) (lf 8707610882799672016918) (lf 9961448981879698046982)) (node (lf 12282405043) (lf 92369580261406) (lf 12282405043) (lf 12282405043)) (node (lf 1827019) (lf 8265006135112823734324) (lf 1827019) (lf 1827019)) (node (lf 1144050110474928310) (lf 140754334023716) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 188437) (lf 864790095440904244) (lf 882796791798988838) (lf 188437)) (node (lf 1564851) (lf 117658348077086) (lf 1564851) (lf 1564851)) (node (lf 1925315) (lf 109964048269376) (lf 1925315) (lf 1925315)) (node (lf 3211529) (lf 138004547862598) (lf 3211529) (lf 3211529))) (node (node (lf 8412526037914533249156) (lf 14362001475) (lf 1153051260133146692) (lf 8412526037914533249156)) (node (lf 1728707) (lf 1144006672785244200) (lf 1728707) (lf 1728707)) (node (lf 1080992018976014504) (lf 9298239994716249522262) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3162439) (lf 8560027915313891016712) (lf 3162439) (lf 3162439)))) (node (node (node (lf 10134610055) (lf 878296495806578716) (lf 140747018387470) (lf 10134610055)) (node (lf 846771849111306380) (lf 7084369465202851627036) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 12396716473473078755400) (lf 9297969756748374245422) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 141303419363565) (lf 140754333843470) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1155209) (lf 918841537642201128) (lf 1071975468637208598) (lf 1155209)) (node (lf 134702859460757) (lf 7084333437505344225310) (lf 134702859460757) (lf 134702859460757)) (node (lf 1826911) (lf 1008905279020630068) (lf 1826911) (lf 1826911)) (node (lf 9445872513900345131196) (lf 1130534359494672422) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10537312397) (lf 12215148598) (lf 107757508788272) (lf 10537312397)) (node (lf 4094074909) (lf 7895981175048344272936) (lf 4094074909) (lf 4094074909)) (node (lf 6778560549) (lf 131954281152576) (lf 6778560549) (lf 6778560549)) (node (lf 3490077) (lf 138004682096720) (lf 3490077) (lf 3490077))) (node (node (lf 127005875364007) (lf 16912449603) (lf 140753461166150) (lf 127005875364007)) (node (lf 12027736550504451858498) (lf 7379481350381815316524) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 59930162339885) (lf 1130480481410842632) (lf 59930162339885) (lf 59930162339885)) (node (lf 3359063) (lf 972885280778911752) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1597575) (lf 3178857) (lf 1153051256106614792) (lf 1597575)) (node (lf 57727649128485) (lf 9371657643955939688476) (lf 140753462034542) (lf 57727649128485)) (node (lf 128107668906121) (lf 8264961094718503436332) (lf 128107668906121) (lf 128107668906121)) (node (lf 9298240007368016167116) (lf 1130533257969762312) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1155085) (lf 1080949679992627228) (lf 882786895523250196) (lf 1155085)) (node (lf 96218744414351) (lf 112160655638556) (lf 96218744414351) (lf 96218744414351)) (node (lf 12617996332616565440534) (lf 9298077843139431333934) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 13724936101522781798452) (lf 1130494776001740822) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 99516339626131) (lf 107213927120940) (lf 1107975676205858852) (lf 99516339626131)) (node (lf 1107989974220161190) (lf 7084369466302363254814) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 23623114846) (lf 864791189650931766) (lf 23623114846) (lf 23623114846)) (node (lf 141304358904033) (lf 17181925424) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 1843393) (lf 1144021520621748288) (lf 1062977062656868400) (lf 1843393)) (node (lf 4228309039) (lf 7379517376979811090472) (lf 4228309039) (lf 4228309039)) (node (lf 7986798631) (lf 117661435084876) (lf 7986798631) (lf 7986798631)) (node (lf 3391789) (lf 1108015258624950299) (lf 3391789) (lf 3391789)))) (node (node (node (lf 4630683653) (lf 3195253) (lf 882782497476739084) (lf 4630683653)) (node (lf 127554691580040) (lf 7379472334386467536924) (lf 127554691580040) (lf 127554691580040)) (node (lf 59928551710733) (lf 9371846803936382615596) (lf 59928551710733) (lf 59928551710733)) (node (lf 16175194343) (lf 137998104920076) (lf 16175194343) (lf 16175194343))) (node (node (lf 13758472325) (lf 878307491057238046) (lf 1044953870738718740) (lf 13758472325)) (node (lf 35737416605737) (lf 138548935098396) (lf 35737416605737) (lf 35737416605737)) (node (lf 123159866687688) (lf 138550143057966) (lf 123159866687688) (lf 123159866687688)) (node (lf 13798700558169410289718) (lf 90170355744804) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 118208171532435) (lf 900815587817930787) (lf 140748494864420) (lf 118208171532435)) (node (lf 499755) (lf 7896125284738862252062) (lf 499755) (lf 499755)) (node (lf 942147) (lf 117659958689846) (lf 942147) (lf 942147)) (node (lf 3293443) (lf 1130537660042870852) (lf 3293443) (lf 3293443))) (node (node (lf 88255274414894044026257412) (lf 1135019269370642508) (lf 1044942872669454404) (lf 88255274414894044026257412)) (node (lf 9371810785588483047582) (lf 9371846801737359360040) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 132506789404873) (lf 1080987063388209236) (lf 132506789404873) (lf 132506789404873)) (node (lf 3350935) (lf 9002677715489687502856) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2617319431) (lf 3506557) (lf 1153003977508569102) (lf 2617319431)) (node (lf 33538124849165) (lf 9297942725255005323292) (lf 33538124849165) (lf 33538124849165)) (node (lf 16040681615) (lf 9371954890327439704108) (lf 16040681615) (lf 16040681615)) (node (lf 62129856946225) (lf 1130538755796418572) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1171595) (lf 1144021518340046878) (lf 140747555078166) (lf 1171595)) (node (lf 16308953267) (lf 6641602572536254922782) (lf 16308953267) (lf 16308953267)) (node (lf 2056403) (lf 9371810779537410097204) (lf 2056403) (lf 2056403)) (node (lf 2072827) (lf 1130511269750145062) (lf 2072827) (lf 2072827))) (node (node (lf 1269787) (lf 1008905283517022260) (lf 1044926379994955814) (lf 1269787)) (node (lf 1466539) (lf 123155906297886) (lf 1466539) (lf 1466539)) (node (lf 1597603) (lf 112163071557696) (lf 1597603) (lf 1597603)) (node (lf 3178765) (lf 138005084799046) (lf 3178765) (lf 3178765))) (node (node (lf 56628003266567) (lf 1144031966183538774) (lf 127550328799302) (lf 56628003266567)) (node (lf 97926090784102505085681668) (lf 9298122875837170237480) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15906726059) (lf 9372081014206750490710) (lf 15906726059) (lf 15906726059)) (node (lf 3342663) (lf 747672309632122888) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1122313) (lf 810733698323603484) (lf 1062968268845580302) (lf 1122313)) (node (lf 8707709974640019669132) (lf 9297978754052024352796) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1513271053890756680) (lf 8264961095818015064110) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 132507124990184) (lf 85222083657748) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 10134659219) (lf 1080956280485314600) (lf 1153051257046138902) (lf 10134659219)) (node (lf 1098981675319574676) (lf 7895990176750040891422) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 8523604055) (lf 1144013269855010868) (lf 8523604055) (lf 8523604055)) (node (lf 2089087) (lf 138001863180336) (lf 2089087) (lf 2089087))) (node (node (lf 1302559) (lf 1144021519950659638) (lf 5369282608) (lf 1302559)) (node (lf 8389107741) (lf 9297933724652820332584) (lf 8389107741) (lf 8389107741)) (node (lf 15638241445) (lf 139650862661696) (lf 15638241445) (lf 15638241445)) (node (lf 3440927) (lf 17181925456) (lf 3440927) (lf 3440927))) (node (node (lf 8486285992611741450374) (lf 17047249022) (lf 130856380121168) (lf 8486285992611741450374)) (node (lf 12027736550504384708614) (lf 95669054717996) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 139104396091627) (lf 747682759421771784) (lf 139104396091627) (lf 139104396091627)) (node (lf 3359067) (lf 74772159971336) (lf 3359067) (lf 3359067)))))))
set_option maxRecDepth 524288 in
private def p37477 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4eae2d092fea7534d9c30f4e75895239d29d3c31b27014e9634586f10d4d4e8e33d913ea7431dc43be539f849e0da2984d3090f9d4e760d2859f061e079a319d137225244cc3199134a72b014c9ca539b834a16840f34633a72e18cc9ccd13d271f167497f4633a71e4424030939701061d743df88330c664e0289cd39725fd18ce2d381ad063612a410186d305061bfc88a913f0e1244e42ec865f0b3218ca9c7c061272e4e3c0415397805a00d489183d30afa4e5620c83f0a7270a1c0f25391879a1b54992849b227216641fe538f8eba1efc3ef9318a71b05dc02592daa49b003c00f924ca717003c00d8124a71344cc9c3d13f270b14bc2605383a4f21f629c0c15921994dfe4038798a6fb135c229537b8a5e44fa9bcc5a90e124c949bbc5550cad4d769ae8082894f129c25184e6a6eb4dbc2dc53738b724dc61fd936fa5d6207a9aec031212203fc9ae802d26db05dc092536b851207929b4c62126cf155435353658eba1efc3ef83fa87f30f341fc44b38da2192c2b044b18962135425953638d16161c2b053618b0e4bda9afc3d324990c161878304a6bb00cc0179030a6b7167424e83fca6b3201c3ad432580e60242191c32306ae0c929abc57b0ba54b760d192dca6ab1a9c16d8628860b06941825353834a0c2c10b81e7260a16ea06bc1a5050e079406b93518f2e1da64248768a69f004c007814aa69b003c0a643058b2a01a40f34301860a0d3c180534b8a1a12b29a4c5130c861c3a944c3bb25114d1e9a38cdd06fa30129a3c37306da0dbc60a415389a2132c1db8712829f054c00d814e86670ccc3575345873613f496746af8672336a355c42d08c918a635785470d55189631485450c494d0e274845ca68321743d0c83b0f414cfe2c985b8a67b091414d533b8bb6195a99cc3b306394cde07f814ca66b150c2a28656a4930a6c36e9248904f1efc41353338b0649aa998c8510fae0fea0ddc1a3007209840dd532f81fe04a236bc6e10dbe1cba369c6d30a9e1b5a32dd18d231e196c8c548578696215c42a532d835a4cae2d68202a6530eb4949532787a613a41f953258b521c24368532387a6162c1f95321835e0924015531f8e12195a97fc06125fd4c7618581e6a63700742b053198b420fee1e683faa62f0f3403683fc908320c4420531585ae0da2989c05302494c460d685ab0ac14c3e3e48754a61b141c232530b81061e263c4930990a61d5a983c8230f5b21243d653058f92207a981c8510f514c0697587e8a5ff0f341fd80830fae21443aa52fd882a102470752fb848e0a9a97cc2e91d31213e249885b0fe7213c3f948378db620da97bc3d3083601241f852f588321732979c5a30b9d215e43287b68e8f215c3a392f19016147a977c3cb07c14bb61e683f6a5d721443eb52e989a6139422a52e786162e7a972c1a303751ba636d86e8a5bf1b8c96f52e3879615a420783e0a5c34a143c552df8d1a139a96ec2e90ad600f40de52db81fe049296cc517077a1c52967d2cf0a3d4b5e370850f0d961c4a96ac163074204cc0c252b587324ad2969c37d0bf21bb2968c521259f0f0c40888130f8d4b361d88714894312843a4877e8df713bc37d412b8dbe1be437d868b0b021582093c127002604aa965c05307d91cee006873b0e714b262908705258f48f4404476d909e1db2962c3bb0e2d4b0e2be83eaa58315fc11885d0a57f198c2c785baa57b15ac0dd4711876e1c4295dc57b0b9d4ae616f8368a56f0b5c18f52b586e60f0a959c05302511fee0b287fa9ceb03fc0a847178dc21c5a3dac8310f69210e1e981ab00aa00aa3a0c741108539ce73a8e7309cd4ac69558820a55f162c02a83eea55b201c3e952ab90a61e22954c10106d14a9e07f92a580a21e4617c81288e8b1d143c8409d82d602723fdc4e706aa05f23bdc7fb0ef54a8e27492a1885a115294fc1c300554a3e947877aa53b18ac15647538ef61d4c4048520a5371b8410185ab0b5a1c5a94cc5ad04014a5e0d68202820b04140a5529581fe052a949c24705594a4607782aca51f2194404528d8aaa1aa2945d2750a414a2637085130caa1c52943c7d1250b21243b152838e3a36c2416c84910594a0634586a6a4ff13a422a527d89d60e3493dc6df0df549e642987ce8fef21943fb52778ee2202a3cfc8590f3d49d6922880a8ff7219442a47498e921fea939c7d3100e1e3a938c4ef08b549be1c192608e231b84388526d8f9e214c410526b8bb6188241ac8350ce149a612382a8a4cf16942e645d78a861b422eac5d50a86175a431c74d10bd20e604f85e724c120d6431886510691d2e3a58838a4ab0dec92a5265a47a2152158c32706be0ac2931c1af03620da2930c24704f9497e21884e68dd71b6c375525d8f861dc642c8770a4b707041c48276a4b30f541eb84e6a4af120c25052558be21bb2929c2d724a3091c1c4836882e305840b8524fa48a1f0a926c58707e1205e3c387c990a21e4a3a7c74f0f911cde39b88170a8149269248704a4970a6c924c8690f4f20ec3d347a390ca1e8a923c0ff005520de33886ed106e491642c8856a4871f04920c8650ef548fe435878390261e0a91ec86510c548ee04f827ca4730e2413c52378a82207c4288816a46b0f0c919c86310ca1f023a6c74d0eed48c60b0837102e148be0b184fd07360612916c43308c5) (ReplayFast.packedGroup 6 0xf2c1ef43e587960f920c2c1630309060e0b1818283c306940f043fd879a0ff20f2c1a503c9078e0d281e28e0f1b7438347038dba1c0a380c6dd0e011f2e36d925487ff0f341ff46ed8db61bb2382c6dd0e091e163e587848ef31f2c3bc47e7902620423dfc8130fcd1d0e3df87428ebb1efc3ae473f900e1cfa3eec8070fb91d9640387648fcb20ec3f247e190761f823d9c8590f651d4642c87508fc721643f147b990ca1ee2037c86500dd1cf6418873c8fff20c442547ed90921fb23b0c8530ec10b5642882d48e6b214439a4541903a15023dec81b0a81132640284c88f77200c26447b98ffe13223d9c80109910d2e3de834a8f631eec1a547518f720d2a16ac7b105a91cf63d982d480df1d44037400d8e7a003239ac73500191cfe39f800c8e871d0c00653698de216049b447af80ce1eba9c0c06d273506ee2b881baa6931b849a4531980da4c6237dc6df0df54b7611192dca5970f4c96552cd8dc24b32961c3d325854b062d392c0821305a408446958dc61a52128c1af04a11c3e370870e8e271b8438947158dc21c520ffc1ad03fd07f60d681fc82fb05940be41d9835607620ebc1ab03ad074e0d581d283ab06ac0ea41fb835a07ea1f6c3d307d90fce1e983f28bcb1b942f246f98dbe1be237bc6df0ded1bd636f86f4891b0f5c246418f82ce063a37ec6df0df94b661bf86ea87df0f4c1f743eb87a60faa94cc07b25314b5e2899380a55f0edc96b51298dc24b623ecc3d3255d12961af8359063d035e252912901ae019c3ec5375805615440ff433b860e0cea1fbc593079a4dd41fb537b8d121a8206dc0db0055494e17a836885030b8c0b6812684f709ec1a88280a277133c23451338bb6187a88ac58322751f5e1d9925281af035c20093888eef1ddc1a588130f79158e171812881af4454899856301ae08a49bd80d72252164c1e6933f103e21443eb83fd093612ea3cdc7bf0f354b2611492c8a78303fc96d802b018613c4818c43108b1158e25280d70ac615a481853bf885a11629dec50d0d554d762d4935ca777012420d8324a773176c9165299835a0c6c94c536fa6de16da7e9c4dd0969129606b8fd3045a12929dbc42d08c512967e980d7094a103489453b589264ece40587f190b21fc29d8c10309cd0f8e1e583e283cf06940f353af871a0da2252c4a522514eb62c99364a6bb1c2436744a59fa6018425293ad0f7e1d749ae532b80f606b418d932aa74b16049d253ad8fbe035c9d5c59307f54e9e075802aa6d706949b54b9f8b2a2e7a9cbc5690b1e198c2db53938b264dc29c3d26d267d209e3ae88270b6d4e0632a92c4a59319a42db43f1842a017c2cf83f0a27b13ec964482b90a620aa89ac42d09cd11ae119809088cf119c26b846a8ecf21443b3512384ba15bc22393948f271e4c16440d781ae44ca884c0450121433631a88338f361efc419509183120532831c51324b1035e06b8401270d1ede43287b70695129686681591fa5035e06b84a5226940c697b9122973f069410893928ed7141c29847638d161b3a252c4a5226601d4039841f010a442486683090ec512968948fd3094a44ca3adc7bf0ed5129602c800f270201ec884815b2122168410a81a5272e020c252875b227a201c254879927364b6c25d83070326053a40cc5790bb619d431147398a660fea1f8c6330d121afc40c879a84070e0c13b40d784063f4c06b913487c30f4c1f840d7a252035c1f0841f22650f860488045008642448188157219a03d488a906307c24424107873887c3169c1f085630ba5035e1199109222a081406b90cd01ee2e7c81840d78b4201b41e6830927361e6c07b80f50f7e40c483187df0126035c09a83fca60703643b487daa26f16942e74ec789ba135c2564b9f8fb21ce62d0806d034a0f34143809303ca035c3ca879b02fe214c3df87390fbe0ff424d9337029a424407d803700191d8e88480f5222a418c1078287173e2e0c99c83b306be0a9a1f0cec7224600ec2d383cd0ba615e489b844707c21f444248763222a097405880930fb303d483147cf8f9e214c03687d88f274c0c3c953a386a20a9a763c5a704661074763513b87a6013c89d5399885a11a2319c1a50c654e562ec85fca72315442a9802aa6b70f34187935b27364dfe9bf87dca63b14bc211513f8b3a0fea89dc45107dd3b2628684e68f5f16641fd4203a26a080c3d78ec8894b017c18581e70f2621443aa84a501050c6603083fa86270c4c18c8368a27314cc97f4ec9a25244cc299913884071ebc10148198f7e21323e9c85310321502100c1ad04011d063a087d2908b1afc41e885110893b1e2be85d28fb31f6498c4e758afa4e5241fc021019d1ebe11391148d0f069402f86338b3e4c72259c3cb006a0f8a101d1350406442489493ab094b4e5c8994203a26644d42d381ad0c6644a403083cd0af24e5c04187570eba1d6c42987bf100e1f3c41f87df0f5e39d41838203222a4e8c97a912307c210dc9cc8283060e3b2476384a5227612cc9c8913e8967155434386230c3e094c37382c706521a7a252c68b09661b5435383d707aa129437984e69ceb44a4030939701061d5c42987cf079a4e649cb85a7035a15e476493a7040625e4696841922460f8c259913b092242440ac8e75219912ce34593a50daa1b4425984a507761c529cac3d32729)) (q (ReplayFast.packedGroup 6 0x486a3d7c563203a489c02d947128fa1d5497591f328aa1ebaa46c2eb291952462bd85cca8fb158c80e808323e6158c80e840728f9523e2bb92eea91b15d40de548b880e0fea9e3c577278d52262cc802f25fd521e16b8104a90b10bc2f2548385ae0c82a40d0c70ac6056c80e547f82b6431aa3ec15b28f7475490d8e75218d51e602792bca8ef4c3c0f254758b324bfaa39c411241d51c62b1901d044e469aa37c7dd07f551b60ac90fca8d701eca2454598ac6056480e54558ac64074a26c40b241d4f6e33684090b6d4d5e39a875f016116d603293da8ac716d48b885630b4247ca2b1d3570ac54fc601c825925c94d5e90d9357229215d42bb944ca6af4d5c91291a70b6a45c4107921b046a519487e832306122e922b1d357244a469c2da9171041e158c87e83230612513c3ca92ab27e2452411a8ba4a7e34d5c91291a70b6a45c4107921b27e247549b08e752452431c1769454a7e316d48b891a7041e0104a3381bd25ca431c171825927e2416a2b1d357244a469c2da9171041e486c8f9806d01ea42149ef8795255651648ea94652292519c02090c7037a011407f8562a8cf00fc17481bca8cb107c0238235064951669ab9225234e16d48b8820f24364d8473a93bb2452431c11a82ed2292515601e81bca89f01a418481e6a6af4d5c8f9544da3aa4d849145357a8da486c9ab91d526c248a42b385b522e216548d3820f28aa16e29abc5b522e201b42ca91a7041e15a420293728b6b486c8d39357244a08a42da841b23e647542b494648b6b516411791490b6a486c175922926c247548d39357244a08a4a25920f081e16ec41092792646513a2dad357244a516411791490ad616d4a2690c68b6b51641179149234e4d5c91282290ad64b749558821241e19b42da859323e55166a3380752212431ca2c82ed05d248a48a4804728d316240eb545980ea469c9ab922504520244024804723aa51ac8a45357a8ce01d490d91a71f4a3e8420f823328b2169c884914926ae431c10d922905de2e6aa33d21b28d2519c912841f0466169c9ab5467a43651a49b091d505c601d48d382290ad251ac8a48047045e519aa35c569234e01040de92ab289620842dd840f241d51a6171922928d245241808575289b47cc03a9149234e086ca358233244a5134a36c409241d51362c9933f1042207c95592eb289950fea1f8820a8d7486c884841f23e651949125469a45201d48d38fa51f42011c1179459244a08a42b39467a3e60244a32c5932436100420d933f241e475440f938725d6416c078908500ce0feaa31c2d707660c82983c2c9260e16eaa30c0470121517e1c49260a8bb031422b5455903e1f249c49454a4ab49548d3545b80ea0242a2cc235008e01d4a2454578afe0752a2ac0f52109514e95588210b6d514641285baa89f03dc82d544d837a00041fd53d58b464f52a25c66d241d51262d3857f288f08040ff81d70fae0752a22c35904f9510e2c581d4a88314349cc543fa55606f2982c595260911762ca821903c9115e22b84cf08b950f62d0806d0512441aa1dc6150cfd4e1e2b49387264550e6950842d0996118aa1bc2a5286b16ac94b40db81fe036c99b5433854a21929e2d3c5264550c61da8320a85f0b8c093542d82fe0682a15c8090a3d50a613885df012d509e21b861ea84b0eac1e454238076110c39c54218a3e1ecc405473988f61fac3f4927925d61ce2a0fc583283b11441f9530380ce1ebc1459302a8370b5c17d54198b5a07faa0bc67708cd50561278560a7db4fb41fd541389b613942324635851618d2a08c5930ad24dcaa07c54d0c3d503628a818ea817178c04bc09704a1502607b902ca80f10dc1f952878ade024c01d825d01624a1c97754058a320682a01c5a30af219d42e7540188824b8a9ffc5bd08f54ff62168452a7f70edc1b453f989d61bd29fbc84b0ed54fd63b89230a7e7160c1f95305a71219b498253f182ee049a9b7c3fb0cc24dba9f7c4e908a54fb6980847aa7d7159c2dc532380764c8a9f4c68b26b94f9e2b983e2a7cb079c9bf83fca7c714549f0c3b5031d4f7e14381e4801b003406c53dd809215f41f753db81264f661439122a7af0c249a953d58cf217329e9c5a50ec54f4616e81088ed314cc977400d8ed200329e7c03b0b264c8c9c183fc8b7b1fb43e845bb8b7a14cc2dd53cd8b064efa9e5c517031d4f26218809c9d8b3b0c76284e685630ecc15853c788864bba39cc73925dd4f169369362a60b4c149b153c3a6c615a401f882124f20f8a9cdc43508d14e2603282870b2a07929b1c5690b6d4d6e2c9866d07f64c0423f5353a6324d469bf9380a647110c97152f5865e331a92ac06724a9441e8839318a5a7160c1f752c989aa137423252bd8afa0f8294dc0b30055495698c85a1050e441a891c0d926a20792883c7df0f3607925cfcb9f2232083c8864b9f842e08a488348658b5607fa42cd12b08064492425c4cb1095214e28386aa90a31764866484b899e1192424c59526a520ee2b292c890630154991481d835a4a6a40dc05b173d0fc618583f09027197c891481187a64d8a403c06d26b50cce1e08332900b068c95e48038db64b4a400c57d25e906060b18180830f058c0c346ef8db61bba0dfc1a3037d06e60d181b8837b068c0de417382c205ca0bac16102e905be0b0816e87bf) (q (ReplayFast.packedGroup 6 0xca667383291a5953460f494cf894a0aa2a66c57f03b1532e1dd8714a97713aca5d54c98b5a07f2a63c489021153161c3927aa93701e40fd485ba936216aa61c62d29830ea42818704a97f10d404e54bd8b0a075290dc10b243552ee393927aa6ef153c9bb529d81a24a72a5cc5132599074e0e994b78b12161437e54b5848a0adc13454b3872649eaa50c64701d211a2a4dc7f3092d524e21a80df013952060fa9338a8ff1b0c36486038c1e180c2b0547d873a1c0aa3dc3790d3a1baa9ebc4eb0722142438d83b724f61c4c38a860727ad47ce1c891f2a89b02f4a265473848e03a432a83bb055951c60e082faa8b3169c2e654558c5a1c12a26c0b5005550de0e08236a8670b5c17f542f89ae1162a03c58307c14fb6358812d0645493e92786ec8f7f1efc22451f389d647ca9f3c5ab03f94f9632283bb055201e415653d78b5204aa9d7d23d0e091fd63bc87f4a3e71c8c8f9534186fe179c376524783824894914c6f104f148960e082fca4371a5c17f520f80f200aa8f9c61324f547560749328906b20d438251a78be21f2c9a08264a2e30ea43819149a47e061a86ac11502e1431e1af8278a0b70d6413c444b898a112a173c6bd0e0509ae173826a8f7f1efc42f501d84ee092c30f4fc380a64b4a7d2c12d0d620c827d0c1e9054d1ebe2bf81d280d31ebc034806d00d63f0a034c7af1fbe01a47e247af80ba017c03090d48f3b15dc9f845b98afe011c0ea456384364fc2146c57b103505ee03b9246815f486c2dc8563203a02bc0168033006a45248ea857f07c102be05791f30ac64074907840b0f3a51c404140af8f5e02bc90d91f30ac64074907840b08be11843ce85b9051a51c47d28fa10eae1d5493c92ab25d64c641fd91710a6606b403c8231234e45249f88033291a4b940de905b2452094c1748095218e012c9af91d525de10dc067817b24b2139c081802aa43716e4912841924354d962d081e4a4ab1ab435382d7275d48962b1901d23aa00d42dc828d0b9210043ce9471015e1ebc7d0846108be483c8f9808325fe1d5c29985a124f24aac9779171086e110c118905b2292025497281bd291a519c12982e32452431c356804b25be05ec0674fa3a6164fc23cec563294240722dcc563203a52848f992250b26158c80e840d1f4600b401a91d50062431c017905b07f6158c80e9225081a164c3ee88250f3a45242c5922528e24fac2dc4fa38ac64074912840d0b264d947d150fda94e0da2842c079286d3e8ea3894549f3f15ac01987570eaa4aac3e48805037a11741ba824503cd1e762b1901d244a47cc20685930f391ec6019930b295d079e2ca805f08ba079c167839f05361e9c3d8481b8b4619e42e7479d80661e72146c563203a0a34a2691f2851b47cc2b1901d051a431c01887af015e0a048b885a10f3b51c497f429189224f9a146c7af051a02bc1409171052203fc2d08563203a017ca3880af0312424494a879189360c1c9f242918f5e02bc140917121fa51c49eb428d815e01dca2c428180f250ca057d40705220a342b1901d210a016c14091d5006a020c3ab8761290205b40bb905b012602bc221920e85230a342b1901d210a016c14091d5006a020c3ab92ab29020a4402891490aee50bc0de42918ac64074a40815925b643f2146c28123aa158ca39901c850352049f691710ac64074842805b1f3e3e8c1409407243639d49129255229200cc3c8856b0066165402d87570eaa4aac3e48805037a206c22e81e7059e0dd414682910f6e1e741345255a7da45c4a408053280e42142c583e123e6100492a5407a7da45c42b18215203916e6a039228850351ec912948100a616e49af92290ace4fb48b88563203a08648428093005e016c1f083ed0b1610dc8a482810eae1e46a4d80828503158c80e802f0ec24aac0578281037916e69f691710ac64074a3d92250b2a421410c840129461d543e4805b03ce4d6441293ed22e216542b1901d04325204029830921fa16e407f856b0ace45243c89228a8f7524ca40546d809a07529f6c563203a51b42b1901d234e089ca3d914900664fb4912908500b651f43ab92ab02b6486c8638e7523aa4e342bb93f120b551ee2b1901d27da48947d28fa104625164a35805128fd512e028858905f2075a9f6d1f30ac640748d3822b210a51ec8ea944b27d951ee2c98563203a10348d3822b28f54fb62b1901d00b6209c8a48593081a20c421b93ed241d52c62c383f2a95f15ac9f854ad8c8e07faa55c7ad0591209e2c9840d006615ac41354a984a20da2a53c5e304a15166a2c90fca94b15542a286aca8a715ac2c7866328a64fc2a51c02f00b6020aa50c06123e5527e2c5805507c152760178082a44f20949ac8082904f209c04147af8f5e48942b1901d244e526e20a920ea93310dc97754558ac6020c80e5227a44e47caa03c2f907e603140ec5227a44e1ebc912858f28e2158c80e806107f64bfc3ed802d006600d43f6914923aa162c9078661280e11ea9b7c58f26dd1ebe8f994550f5d525617481b88f5f489c8f991a728e21ebca1e91708f5f52548ea922723e616642b1901d0f5e51c47d28fa100f252648a4803325fd526602a9448a92f014c9af5495a44e47cc2cc8563203a51c4a3dc03525fd51261189448a6d7166c9b547afa10a158c80e87af006a00c4a3d54939cea) (ReplayFast.packedGroup 6 0x45c52052b180923cb2744ce791036385273ec093016139e61a9836504fa3bc4a84881b1892097401684e509a639e422c8e110cd611146228e7d2a4a381c7448c351c1a102470c86791c513a262b884191c32383410f859327b64ac40dd4e7d84ba1114335856f1cfa10045724e7d986a100c7064e7998921394269804908b639e402480451d0209747c68e609cf3134c272804908b60114023825d088e3de473c8e890cd631140448b73040e39f42d594ac9ef305945208117188139860b28a41008a011c1a9836105f6544a624c4e509a637d4024804708b651bc7c68c4695cb4ffc977481b9036391440d8ef1044e2b942058e4895cb00b403080830eae49e49558c491c6e15c45724c49805a05a40b588431c8215bc7c692ee95cb51bc9728e3690372b94a8e8ae509ca134c22c881b1de20d4c1b2827d1e8e097403f8e61186a31242124e61882a3d42624c05302ca29046208bf9822e3a12572c4e509a6116440d825d00fe5424778835306ca09f40b38e6115ca03e40688f790cd6102c6228c350d0a10a42978c4309fa53941d283a917f219146244f7980c201fc0b4816b1ede19a41158827081a035c61a88430849398603084451f1a3dbc02a86690456209c06b481b84ba5424778802d06a60d9413e84e502ca134c1b0881b0366068c2b8821d27e21e1c73084592a1e0f340308fa3080e102c7948f7900a60c0c74482ef14723024051810d0e69543e2d1950f0cf23d92a8ec4451e8d543e1a9825d06ca09f47a684e509a6200422d8f23088e311a730c21d0ae24fc43c5928504ba00b473080b1000e3e8c200857b27aa3df42058f649cc308742b8802d088a3e3473084011f4601847a34e61886e4b0a40dc25d1de20d4c1b2827d09ca05a4269816b1cc2206ca8e884300a2116c62384472a1d547603f82369dab4c24041481b9cc2097403f950906a60d9413e881b1eaa3b5433c8b7b0cd6035a40dd50906a60d9413e84e502d2134c0b588430afe116c12e82271035398612e95091de20d4c1b2827d09ca05a4269816b044e547473088430afe116c40dcb731036111c7a14e6185023982a8ecef10462089ca8e87590fda035c761866b088a102c23d4e619cc2024c113825d005a54743ab87610162111ca905287888e4a1a417c82f255a4bbaa93d2ab0f555496a928055009237f2a92ce07008e3b02a91c15b1d095486760805302b639e2a8fc4fd29c9547601684e509b6134c270951d01060184762551d82b639e40298ec1080e3b0aa89c115181154462d381feaa1f056c740550989ca136c231546fa8de543c729546f84b209747674e739ce60a2c1438ef49ce7139426d84d309c2398c1448e729de30d4c1b2827d09ca134c7788f0f1c7a51bc22c8ebf04c2245c2228f04a8df38f4787835306ca09f4272816909a605ac0d58843266200ac22d8efd040a111c2b7803b1e0251bc4d192ef011e1f54701875d2a2551be20284071e1608d4701533182d205aca374ef19de20d4c1b2827d2a221394269845926620814a848e39040e084c71b94571c9d54260b4816b04ba245c7c6844510863b9410380d6a66305a40b5950904ba245c7c6844507a6210c7728f470056035c2d0806d0a9606ec1f7878708024cc2a84c16902d63924335951d1c6e096c48b8f8d07a600ac2ae854b0aa61564470892707de023ca84551d9c8a39240b4816b0356210c0158e411f1a100c47b89b91346545e04785cb084954569878082a8df07540d585490055245e0b4816b122e24640154f8d9f1a11142208e409f1b39242238f289eab3d54103821d1bfd3d5675e82111bf93bc61a9836504fa54440b4816b1de23e3401581ab1d9e081ca378f351eaa168472981ab1d9e096447080390a9654541f7840125fe023c70e551589ca134c22c546f86a60d9413e81ab1d9e394c12c84e509a60f6422d9515122d3e361a9836504fa544472984e509a60f4c22d8f351f1a545c7674f8d9de23d542d083d31e6a00ec2a481d5040a51bc7c682351c3a546620392fea8df08147788f5500da16841e98f35080a15a4a3785a1104a4f6c7b9551189ca05a4269816b035a00ac1e9854908b654447298f351eaa00eca8c8ecf03aa081411782311c3a3e34209951b8b264bfaa8cc3d31e6a545e12c89192a2b110c7b9551380c2020aa88c4d309ca0f4c22d951109a613941e9845b04b62464a898e4108823922a89c3d32a2554462a483d32a22097448c9513888e1114794551182d2059471b81d5045e37d40ad81251c5d543e12d8e36aa1b04d40c1550b815605caa84c5cb047606ac01581cb0ac1541e300860d0ac154161eb84aeaa071b942f084e6aa0306bc0d682a6a9ff04fc0a2802aa9fb13ec36e81610f6553ee26084b0898f0be426354f9849a0ab2a7bc3d307aa114aa7ac60b0bfe1582a79c6a30d4a1582a78c4f909f635caa77c54f0a861ab2a76d2770a3d53ae93b8520a9d305f4a4b8456a9cf03240be54e5830e09b6947851e84cf09b419f8266a9c748f492083a92982061c31580d108d953862868fd308d9537e27d84fd16710ebe1d783bd0e61403e8df900f080e477aa6ec1e90555536e0718466a9b30e4c37c54d78906125aa59c4f32965131e2c481d88873131c21c8494855f1954155c2af06b20aaaa6ac0e90c8e0ab2a69c61108a5532e38f86452995)))) (q (q (ReplayFast.packedGroup 6 0x4cc402895229343023401783de8e7713940b4816509a605ac7278e191ede3d44017840b079a0184a298ce104b23b2c0d5884308aa10947988a911342268c050802b00a23a3c088875707bf089c0414111a4f21cec08883de99c3393c70c8f6f1ea2514c20584e502d20594269816b27fe3b2c0d5884308aa10945488c35134600ac02881cd1d1e045467053ff80c2102c01793fea8a70184205802f02d205ac2218f3110863b2c9ffc21d25bb44e47d14f0f88224b7478753918462173a987c1591c6545c62819170a607020c987936aa5bb49cc9e352b182b63a3a731ce391dea3b847678e62a51b00bc01a8e409f3f4a343104f73a5c202c279ac033005e38da787c21d0f3939e602884c69c4310047108407124e3d42710c4011e62249e2d185cc8f631ec44938e1108123832493c9270f6131266248413082a3ca2624ce11081e381a493c415081a3d1a3d8c08d124e08ac3d88e490cda31223d8c08d124e08ac2d8816902d600bc3d888431cf210943368f6b1e8e3df42c980610a5e020c3aa92eb04aa126c25f47b1811a249c710822b0b62139426d84d309c23b143d8945300be016c7ac8ee11cd209041404f099e46209c7604e79805e08ac2d884e502d2134c0b5884308aa109473c8ef1aa363c8a73cc02f1de23d1c2c980611cf13bc60d5816902ca05ac22193c513462ec454885930056071c0288ce1022a3a12624c16902d63914624859300c2210c72080351cf3489c9b14e21805e39e2624ce371c8a209e0308826924f3124710858f011a198c4938e071bea384411493c49d9f024c9814c49988238a433b89271c0e37d42d8808d09ca134c70884550cda110c2128d829877087ca5749279bea0234620836502d20d4c0b5884304ee37f412c821f28a638842ed89270cee38a2493c58307a605a40b586231c2219b461d892707fb0fa4015425f8cee188212ac06107f908362ed931082bf3d847b293a51eb902366248f0b02be02341168e03008e0832046cc491e16057c04682551c061054782425580923bf42078f04811b3124785815f1be600b471e84e502ca134c12a8049008e011477e8ebf1cfe3c1422a932308861f543a281bd022a28a40468a9084ab3124785815f005a38f4701825504be020a6f9c5690ad63bf402a8ebe91e3073413b425f8eae4aac93c825f1dfa4c8c782425f80aa014c75f92dd1cfd09560308f00841b088c75f415f82be3c220f3c16902ca04920afcc491e1637cc71e8c4106ca05a40af835302d63b3c01581ab035a152c2ac82771d7e3b6401c856b0b2a083477888f11e1e16dc410881f104a4aac3e4935925ca06f412f825525ee380c78094892946079a787c54b1e1d23c66208c491e1605ac0b48ecf0056152c2ac835306ca06ac13b81ad1db2165475f820d1de223c4787c40107c123c67828f0b0cc206ac75f81ad1db2083471e80391be6057c4788e0300be020c07c80d11f3d23c678581ab1d7e06b476c820d083608e44784ef19e0a38f427284d31dfa115420793c50cb2188a767cf051c7a139426983d31dfa115422189bc9d134c8c3e887ed0886103c23d4c499c7a3104272816909a605ac2bc8e891d9e312401583d31dfa3c0478284550886100c4d18f09083e380c03080f901a23c3c2e58ef09e1f38f41e98efd0886155c2bc836506a6188c13b8f1d1e12059c46183d31dfa3c04201852f0b9e26dc102823109fa539476c83a126a53126784835306ca06ac13b85591d1231042bc84e509a63c3c22a8c490c453c3e20c83e09d9f05a40b593909d133a241028c411d9e15e462485ce9de3508c32c85ce9d9f139426d85a308c53a4e2a686269d133c247448efd005a38f4749858d1e025464701841f1e0a4ba4221840301122ec2749ce891dfa310471e836506a63a4c02280511c0609dc7678ef11e253b3e2bc84e509a619d42ed84550c453a4e7448efd005a31042bc8e3d02ca39fc76786750bb63a4c200841f1e023c149748e0300ae01842218623010607340e18757172628a493c811d07bd3b3e7448efd1c7a3c4c76780471c063bc6782841129123c02767ce89188215e402b841f0b9a31246204e89988215e402a804900a63afc70182211e1210647448c490b993a4e2bc86750b993a2673f8e0302ce16342d38ed91e02017c0aa8ea11d12126c9a7830727023a363cc87dd07fd3a260b481670299312633d8f1c98833bc440d8c411dfa01540248ebf1c0608846244e618b4e174a624cef110363c3c71e8c411dfa3c2402a8ebf04c20124701802d03761e2c3c7928526b231247858f05088a105405880070105312620c84e509a611649614c41903638f47878ef1188209846248ebe9883206c7788c411893011c0288e0302b639fa620c4d309ca0f6422d881b1c7a3c3c223856f1de200b41a9836504fa31047018ebf088e15bc11081bb0f1e4ab497784111e09310675f8165148200b40228e7f022a05940df878f255a4ffc1f2481b90363bc46208e1d008e0d4c1b2827d18923cd4729946f008a3a4c7b984d309ca116c2218e609cf308aca8d4c4190363bc46248f35005a394c73c8ecf00a2310273cc21d0f3a1e3c9568e79278e3dca73cc4111ee5312602480531c3a31060ad8e9290373bc41a9836504fa206c73c8e8909a6012402284e508b6312412e92b1088e3104746816527ff) (q (ReplayFast.packedGroup 6 0x33c1298275100a39247624e4fa83e2fe270ecdfd1de10f8e5fc85db017a02fc026804b009e37f41f1875701060184a9143e39bfa2fe495583e31d023c2476086590ad606f431182ef0b023cf21f1d2ab24f237f42b483e31c923a147618119037937ce6fe8bf902ca05ac78080610b26201c041875726b249e495588251c9e3974067804f009637cc77e8e7f0b6e0a4432c8f1726d2387272ec43708a23c149718efc9c9f37f45fc825304ea201475f480782ca05ac4034e499bfa546a71cc4511e511176272816509b6134c270816b1d8a11747914807805a00d40198efd1d7e11762288275019d079e6fe808d282601e40f38e7108ba38e477094891de911766fe808d282601e40f38e71100e01dc7688595011a01646fe80830eaa1f2422e8e4905124bfc7804e49811a01dc719c1591d65201e04680591e16393c7768f91005e4c0a0f3c08d282601e473881e71e163d447278eed060b00bc1fe41e79ce2023402c800f1bfa0c143cc9359010600bc01881e71c5d0c166fe94131d1e39c47198bf90bb6023403b807900b2007400f835309a60c142c992ff07f64a3401787db0b0638f472488070fda19b42d48eaf0256509c23d43059bfa504c7198bf9011a01dc03c8ee11d4e0c147b085a91d5e3d92719c0e10119201e7278e331c72397420688069d1f0234a0980771d1e3b46017930e9d1f0234a09807917f219dc7b28ed11e163a3c1fe8eec9db3136c1ad836109c21a5437887129da3164c2068dfd25fd3af62b492ee9d5f176c38486770cad39c6738840d1d1f102c7b74e719ea210547a34e41a5161bb26fecbf9040a37f47018111186e390411381591d41390608882051bfa380c61b808d00f63902731ce631db1390610a82271db1380e0268e409bfb04447388e03043637f2738c221044e3afa105cf551db23afc1058e029caf53cc17f4e538b4e173a720c58504ea075270ec35309a6189431185810df1386607b808c99c301140924c418aee010498592e497f3139426d846517f203cc7294bf99c3238745fc8e71013e310403b8ce09c332fe4738809f1c3138de06884649c4b0a4c2cd91229c43140c0c34e1980e2310270ac5bd25dd381e02893308b6716cc93693229bff0dfc3764df988124d6a6fac40b291133860ac8eae986f02345fc80e31bf11e4e144879326d52fe60689412952310f43dc4a3f8af2174248ac0410aee24543ce49a18b2a16d2493c06527b1245e5b883db16e9245693992ee8f6330eca55878a8e7705a40b583d3009200aa046c08d0223139426d80a181ea1192046c0a11c223d1c0308917011a39243d8873b09ca136c231846502220ff47728281122a081496e80d6822302343d8873b188210040af40a1988202343d8873b0af213941b2816906a6136c0b580a1086e044448b846308ca19d440c82771086388448a892708863c8c1fe8edc924f391471c83fd8b420ff248bc16902d63cd4421928c87fb089c97f4111814210dc04687b10e763104272836502d20d4c26d816b1bea110c703884304ee0442050cc41011a1ec439d857909ca05a426d84d302d602846fa8e0d07fa37f442184551c0e00ec20195090bb619d430f84651c521bc4712857325de1f3497593191bfe245611882808ed303a407c43fd8142139426d846306a60d940d98277011a31043d8873b0af219d42d1881925d233841fe84191c290ff611b85d082bf15e41fe40a1988202343d8873b0af20284200840b02be3d641fec675124d057e27284db0c56118a050c08d0f621cec0508e45044e01840b4816b02be38dc421928d1c820f7e041875724f244e4977415f80c231042bc808d06ca0d4c0d9803304ee020c3ab87550eb249e497587ed291e390429b8e570cea206467093191c71028604687b10e763104272836506a6134c017815f03660874787827701421154791881929123ce2050c0a1011a057c10e835306ca06cc13b83df0ed2245c0298f7907fa3a123b4c3d306a60d940d98277011a31043d8873b0af205a40b58769005606b42ac89150b9618841fe821d005e3b847b2805f0de23e8c2ba8f5c8ed30d4c1b281b304ee02340b2805307d228fc61b8bf907fb0874017806125b90f7e0b4816b11c22dcc4718b7107fa4ba20afc08d0f621cec62084e506ca0d4c26d84d309c2057c13b8ec5044e018401785792912020c76887550cea20649758e1882bf0284017808d18821ec439d84e502d2134c0b5884308aa0f7c7918769040a08c4770805f01061d5c3aa92790f924bbc319857302bd1da60b58169035605941138b73145223dc0158051039a3a1408a8b9287bf00bc04680610ed21f7c3ae83de8ed301840b58169108600bc04687b10e76089c041875724f226841188768934303e427284db26320fec299846325de0a0476e4769a6320fec3b48edc8a6f199423d40a193421d5497587c90eae023412c8253005e31043d8873b0af2089c54880a1291214dc7688675103238669748ce126323af2670c3d30b4605a40b581ad00560fa42e6453784a613940b484db09a605ac42184550223206423140a1a4f2096412984e502d20594269816b1d86210c22a8f2310320f2c9778f590a6e15cc9b58f5d1dc239e41188e85145202840884a91811a1ec4548873a9343023412c82530f621cec4d08a9180c2017c7708ec30462) (ReplayFast.packedGroup 6 0x184437d552381a24e62762c35706be3b12a90cef52a3b48fc0c24fa59dea3e940c2546b873651aaa8cc7c30785544e0d8941eaa1f07dc934529da9824a74710542f899650baa13c655284d54361ab82faaa131b941258368a9d318ac0689440a9cf18ac33f54d98be209141325415819a5052a5dd46b02e152be2898714a95b07042f386971c894e9e16687b681db03b49d354ab82d20b6492854a386fe52540b854998242539aa4ac86325b1523e3d08774a91701ec0ff54898d4e0bfaa3fc11f024200aaa37c32f1a8d51ae92e83c2a8cf0e6c740924307850bc61c4835f05e209daa2ac48d09cd4cae995881d00f237caa29d085103a01ec0c7544386be0d4417e54319a7604d459149e385b61a52492c2fd05fe01440ea47c58e961f12491c923124a15824f0c9e113c61582621c5f11885509e1dd80ef2525508e21985e4a83f0b64015541d8712494493182db0ac15056278817ca8231a5c18153718d924dc29ffc4dd08c54fce217843104a14f8e1dd86e10d921b0c931941506d14f7e3218513076e51fc38b53dd85b60da29edc5470a861b529ecd2e906054f3e416878aa79b0da4931824b0ac14f2e1ea8462a78f01ec40e53c5839e09ea9d4c6910ac14e7604c8250a71f073413d53898a2e0ef438b53878ca215829b8c6c30ac14dbea24827aa6d30e6c0c353659dda33da9adc64b29094ce61da8368a663070472682faa63704e42808184a61f1374229530b8bde1bb2982c1c904814c0e3158296a5d30d7c13f47d38d321f4a96ec5df06d14ac631c863f0ac14a3616b9430a517070412052738a1a11a2912c389039e091c13c463b8c7619042b0521b89e253a27d1c21d1f45469e1bf91a6a41f100c9c9513d8806508a89cc6dd2279201e20488069c4b0194712512388124e1a883c59327b54356118946aa18f103c9e25091881e4c127d0c409279d3e4620294109ef30e9ca2a4ecb885a3b2a7b7c06129153d86280950c9ebb0ddc86a4f598712489201ec03d2929209e11288269eab01dc8484f5180724f1a7a6c06527bd0b560d482d48e7b06a439e4f4786f6542a77ac5031de90b9e1d182e69e7b141c9cc4f398a0e3a3a79ac37f02e53cc627493be9e5b0104a474f1d80da4d92148c03f05213c6603993369e2f084c9c44ed98a2a3b62789c58718913c3e02a94429e170e1ca5d4f0989e653622dcc2350b713c1620e93dc9e0311cc2904efd8a0621544309241247a1d3c0c394c105164ad277ac3a90e053bc61bf8771248a05c490d92d89ddb045c774c37f02e13b960f4933885cf13fc1734ee18a120edc3894edd8a06490491e8185061a1c0a76cc3b901de063a768c4fb0a3d3b2e9e684549d8b0b647244ec38e424b32760c0e708cd3afe39992889d6704cc9174eaf89f2147a753c14727c53a3e2748530894312840c24e8586b20d3413c4e818a0204d40c24e7589fa1b74290913d101218ac920932901a2061a739c42d09de187422c4e718a3e39a696387029cc70ecc7d04835873a18b415e88349cbb145c1de87129c9f190c8944e4d86be0d3c0e082789c930aa41568095241d39161c490c705f938f61c481c1218e489271cc1730ef221843764e3380a6501a717c753030d37ce1de93ca889f113422784e69893014c1f94c41826a04dc59343df82d205ac1ef4c378b024ea2403c06d26dd1d6693c8ebc8eaf3d3479684031ed50446062861e805b04440168e39186d1386007804301190f8e03683e287fb03dc11b415f808215dc972402d97f200b41fe840102bd0ff671c8dfd09c20ff40468f470eb2016400e801f17f200b42bc8e45005e020c3aa87c9282601e4770936b1eb2176c33a85a30c3e1d5c2b04759886e023402c83fd09c200b46fe8bf91c8a00bc04187550eb21f243f688070b46504c03c80771dc23a9c7b28c41273a3d82403c5371eb10ff601683fd005e00c471c928d1c5e39d472643fd9c720ff2228c01f26350ff65fc802d0af2023400f801d08a2176c33a85a30ac20ff43abc7570bb60d4c2698ed90e1204aa1fec08d17f200b46248451282601e42bc85db0cea138430f83fd25d21064774445180c237f404187550f9202342708451100e01ec97f85991c6531260168bf902bf057ca8448079cc639cc9b24451811a01e41fe84508eaf139426d87570cad13860168dfd17f23c0427088071c7a3c4c71c808d189237ca71ecbf9100e3c042708dfd28e9201e01788071c7938e627284db1c3b03cc2324df3a71e3c62624c5a31e3a310627284db1d5e1d5e076846489c3102c78244c781e6023222ec0e9054d1146a3a8ef487c7168488341e78aee519a016c07f17f2079c0168401222a312401681e717f2100488a8f3108223dba1efc1ab009a00aa016c02d03ce0f8c79880351bfa2fe40b2816b1ea201842288ecb04ea0134067843707bd1146030845100964ac2228c3e31e6215dc01a8dfd02ca05ac0418c410eae094c93c9499019d0f8e5fc805b8b06013ca0e402d83ce37f45fc95090bb637cc02d8001005a00d4019803108ba164c270866d07c611447848e8104ea131c79e8805a6e24faa1f1c16502d60f8a270cbf902ca05ac71c83e3819e09d49f98ec080b7016c7248f4680b70f8c6fe84e10eae020c030805b01e639a2270cdfd17f213940b284db09a613840b592792556393c70e92e3086e))) (q (ReplayFast.packedGroup 6 0x378e922930a9b4b0ecc0f483a90a063b94a90831e98b349ac2ed967085cb09141be86db0f3e1d4417294d89887310c6d48c5d0be6378a621cc590bde310a62ccda518b15a267ae8a7aad0f0e441b4558b8b8e562ab42c5850c3d5a0e1db85132cfa192438b55b5877a1b840b3926324f6181cada56818ee23d72b3fc5e704f559f6289856126e2193c38b4aa5875a0e0c552567b85be0c7a89dc4cb227559e60f483b324d15406245869481df0ee40779500acef490491e929caceb593c431947aace706ac0d682388197070c065827aace3150c32b566f8b961a12b36c3351ae954fe1db953eacd713bc30893beaa17120c24a54b58e32393aa47d4b5291e542aae9d5d318fe0e8c65d566983d20ac2a67c3b303d259a43c1886b1dea5304358862b299d59a61d485031c420614068812d2c97398c1af8ee4a9bb191ca6e42a386fe592a04cc2a30131599e1958d469f3f16047cf565d84ee1614b2e566583ea0a9ab31c2dd06d1598613c804d2cbf15fc0eb565d808e075ab2dd241247a3e941af929c954b091c41c88670efa4a7214ec11915490a6614e8345053159662bd85cf0a9e1aa2b2bc57f04f5595632e86ecaca7179c22b4295874a0a52b28c3371a19593e1bb811d02e120e61bf8771248a20e294ec3a925394c6e1d0931a90733cd441c86ecac9b1dc40b8564b8ee249140b882ed25b159261d683c8ac8f006412856458af61aa2b21c85f0e9a3d72377c37f0dde3cd2b20c27d04f20134a34563f809a012c17d5387aa9e3792132c36f04c9192e3259386ac7b15ac0de563b871a249437e5639a5b65842b1bc38d002e53ccb1ac2ff00a20bf2b19c045046d58c60bb946cac5f1c74944562d8a060ea40c24e2187523882b15c5bf084958a60248456ac4f51bc6ba5625ab5e2f8a5d1cba31a460cc45d556238c8e4e62b0cd619124936962fc8da4ac4310b432a84688173093405c93c8ac3f15fc2bd8300aa8b1434aa2561d826e04cc5a9561b8aaa153436a56198b021882a5fc24d297d585e0d781ad055158560fa948100ee0aaab09c50f0e2d4526a6083a90a064522b08c2fb2bea0752b07c1ed05554e7e372939eac1b19343298560ac1703fc17f56098af2173cb03c54d0c4158160a1813d0055529e03d82a6a7bb1b8c9ee4201855a0a9c2d5820081330264a53549989e20e2ca4c56038b961a0a2ebc68b0bae1a9ab00c48909cd54be1c581212a5d48ce91995ff86de0f0a14ad2410f46060414a812d03b60c72981c1db260557f60d581b105f957ee34b810b29ad26d64da89b7005551b6afa946d05f557e69f98458abef2c0465d954f18fd3e9628183a9248248f47d255f585f6162417f55f38d6212d2ae2c42d08d218e4ae2533985ae4ce2af8d2411ec1128628084a0924b0bf42c28924abdf08e41208075252d57b69f98368abd70bf417f80512bd3040c09255e789de184437e55e580420492af1d48f04d157860a39598abbf0e741e155dd80ee052aaedc511031d576636e86db1bd5492e31683a724963de2796c4411e59575e3b9876d02b957563659482aba70e7c1d38d4aaba31c74ad494b8ab9f1d3443555cd87621c841e44263a91e098aae5c223229d1bbe3bc86eeab930e941d38b62ab870ec4ae154a989c6026c21994a8ab8f3f341118fe4ab8b11a431f85612a0e161c22955c38e4254aaae0c7750f42099aadfc51724b156162d19584ab531924ad455bd86e256ee08b8170ab730d7c1798278ab6f0e2413d82f902f956d636f8e5d2252145c2d49530aa7754ec6ba55b387120be413a817ca0b7416c1e4556787120734ab355b1802e00a409255af8662351aad6c5ab0cad56ae28987150e2619249b855a98c9e53caad3c3890d4a186437b55a58a060ea416b831f2b325486358812d2a413f761078fdcab4718aca6055a18b4e0902acfc6032847508c2b044a189061282a8ec3a90a065474a60559d880a3ffaab0c3a92ac1566e7f38ff10426406aaccc2d7063950461bf9410ab2f4904aa74e3986fe38e2a4ad4951e691bbe43086eeab2b48f41735593ab1e08a470d55918cf2119aabec3892af9563e702822d1e195636039814aab1717042b055899db608547025587a5e6173cac2c5a50e2d560e2868462ab030becabfc35f04ed54d62869534aafb073c2bd82fcaaf7049417d55798c56119aabbc5a50da104e628083a905ce04e4a8e55758fea535aab9c85f0e9a3bb2ab8cfe70442443aab7c189013955b687c8159203155aeaa1807302a155a62d493770da1559e0218276aacb1ac4383556390d61e0caa75561848e0a9c93480d10c56556eaad8e20aabf073c722555da47e3de2996c075265950d603a9434aab748fca60465187761942aacc3d90929555e27f8f78aaab0ee492852258c1e4892aa9c0cd2839554628683b70d9654f2aa7c50325a9553622286ecaa9701eca705549819a551e27893beaa8b4b24257541182e24b64085941097470ce41978ba2a657145c1de932aaa870b6407f82faaa830dcc375553f8d961c5aa9ec6430e2d54ee19c8be2aa4718aca9155398c561c1a974c38925d20beaa0ec1c104f51946328864b283954de30a827aaa6b4ffc2575533886619242f25531a4b204aaa97c1c705f554b62f386f104ca06cc17e54538d624b5a995d32b28a64e22a95c643295d54a62899398aa4b) (q (ReplayFast.packedGroup 6 0xe2413e835f1de148ee7788f3506be48eab86c7530ba55b8628684aea51f4a3c29053678b0620c41f993672dc1508e0d89422ae0f4f74958542386be0b6ca1156f387125bd472282ff039e5c1ab57d6af07d9567e2b0824b2b3d5bc6b788ff72de6404ab85c37b02e15c261c686fc9cd339a429053afa75e20221abc357069a0bf2b83c2db25615c1602f8848ae0713ec1ce92d0adeb06acb7a56cdad9a1cbab6ac4f30df95b36b6684f307ae5b52b80c8310849564e1ce9138ab1f564cac756ff9932576459d56fd89b2138c23156fb835606bc13b56ef9faa5bba99cc1672671564e1139592a29f0f5c2ad85510da212b27f2cfe5229d5be6b44916304224032b7bc37102e55bc6b7891c9080e4792b7ac1af04f15bce2029000ade3103420991b2addf3fb41109116abbf0dccaef56ed8b0a189ab75d49f08ad29265248a9f10062afab64c80314bd4ffea4d9419290529265038e21149141469ff84b4a02f096c12c9050a02b12c480a8fc9202e400424e96c8a5971f641f592cb0b0e0c02b74c17924b251fab73cfeb042a452a9b3c58126ce189ab72c57b0afe0bf2b71c12d095d5b860298300adbf490caff56dd86e20dbc52256af80aa5aba738c4fb1ce2147c1d383a3101632147788a4c971f2e3caec8adaadb713f4a7283a1074a321aadcc3892b715b6600a80172daf0e34b6ad4f30df957de26595f6ada713ec7384fe58452089c1078fe4ada313bc22956cf824a5842885c2d922155156305861107e5442e1b182db28a93f8e1c5951305fe0bf40d5947e9fab442c7f182071fa9442e10e821122154d569aa8300abe313f4a8f851f07520e8440495f11a855b360b2872f0dae13cc27356cb874a5aca11ec1ab035a08f2b5fc35706051d4e0d596be830713f43a98182ad932b9c5ac85f9167d5b1e05f802a9d27150c749426d89fa09b40c156c587360f0a9e6c38927995b0e6af8c311e8e2a2ab55cd27263635bab0ed61d2d555b0607381a0ad7f06b411b56bd8ee23d1a644c3a519115aee8ee91fb081a40327c6cf8d17f15ae678982fca83f0e2413781cd283d5ade2c183ea865b0cb459a56b5876e1b0cb3d561d81ce1464b0e87210341291e1b8836f06e6291a947d28f03095ace27e826d0309571e9b88716a7f71b8416b93faa21b443411682172b8d443688682090442571a886d10d042a3f5ab58c5870d4d5abe1c4804f00a64f628a7d6af229e08b47ed56af842a085c7f756ad80ee01e4acc561dac3a5aae3218466ad53490496a56a7a4c6507ea0f8368a2d30a2c1439168a32f0a4c8cb56a38a9e150c35355498c2a5522196c32d065e2b2ab44d1891fda10448bc561dad120e5406881910c86144c07980e301be4f2c1c5951f2c3a234ca3f56a1a076098488b569589fa0e6c717568b95da200c5b4432d865a2c9ab44c6430a260e2c370816524c603cc07180df279651fc3218513071658760be95f7899e118aaecc3a52a3d574e46188b31006236aae0c2d729112b1e321851300e24f2c0154ac5ab822b1c15a8ac4ab830ae415f8adcaac713f41cd94e4a91f3fb40ad9096a9130bfc3459364a70f43647f68155212d4d96afa9488a53b48f4920824707664a727cfcf4724ba57fa6f2c55b0a921ab26dfc0ab0be657047a34d45873a0e6c5b14d0f815617cca474ab7874a3a023d2c1b50582423a167c2cf2c390dae0fb865305550b3e1679289032a066c68683b107920e0c1c3836b2cce4abc65b968b074a1e9455c436b956e2d7465a832b074a0dac6a24d0b86fe1dc49228f350dda027cb3f47a59eba1dbc3bbd2411d0237421b5d2af1b9e0b961728e80859f37941678d0d270e0e1c1e483ad032a066c68587a50a060dac7bc88670ee20cacb44436babee2964172d6810ef90b3e0ca819b1a160b3c6888a6d162a343c663954f0efa1dc49b242cf833606546df834d06d60d441c182cf01d20ab431593872d165304281967710d61dbc7cf42cfabb25a5cae982e5157632ec6a58c5f022a0b3c122877702e136fe1e483ad1b7e4e1e1958d4a9b7f4e1c6a48b611972140c6df53878f4a140c9c38f792bee2964151877ca70f219c43587711f3f1e0c96a96888f4b0cac59142e5ad2e5a2c2818f9f05ca35243d28cb89f3f140c5fe8c1f1b7f558c7bc42e59b7e3de415b82e510cd36fe1958c7e9a172adc5ae8d0b1a8a4e1c3be87712c9e36fa3d2c62d0a06058c16783a30dba0adca90824510ce1df43d24de5a84a0eac1a78351070e0e141c181951bca11747cf8d1114da2c546879695181d3e7e6f2968b1f3e5a84b518c5a9f3f32dc6f38c5b0be209147cf82eb234e2ae222ec1e908b95a9693286ecad470adc65d8a592d2b3e94b4a56a199720adc62e568b942e2ba4b458b609bcb379455b8b5d1a163d747d2876ead17590c3e547a58f4a1c1cb458296aca30594b50561daca22f8aa18d61d28615a862799530a1fb008416e90fcad3f12ec8ce569d8a1e1c529d4d2592752139ab4dc2eb05d2426ab4cc34d0df15a5e0b08163142d5a5642a87caa82b0e3ca0a56938432454ab2dc07b02090a7608a829ca35b0eccb2d4f9fa35a3e7c8d45691a9de1be2a6cc04529b15a3e1499152acdb59b4686410382064acab46c05104ed5a2e18781849db3051c76c567186e61bb2a90c24506ea1d42a6cc01b025149ae2a185852bdd) (ReplayFast.packedGroup 6 0x3f9456d8905146a147c95b880910161ac491e970f0e022fc2473c01b0cf24a2c31f86470712522c9f388e72a8a0494b8b48e785ae0e24b8c4871832a18ac94581ff1fca2b6c05a80bd013e0e241e2851f10161dc4438944d2a26241495b959911ce050436748e3832a4a2c5d380f8872f04841cb80c111c619ec47684f32b6e5c22476c39703363f52471c121072e066cb0e85190cfe184c397439782420e5c28c87252e5603cc3004397ac3a14641cb872e8c035b0407c43978242119c1cb867b0c0203cca0e460188ce03cc09083970cf60e2413e835f078a09ec23380e301d2544406881952c3a238c30083d50052560c0a695992be2235a300c3970b7e04840e683890cf65bd411e846701be038c07480d1032a5874015959f0c02239e95b95990d16582a300c48b071218044f186b11ce25b6c5b5460189160be4084812d04da286c3008b6a91c7544411e85d30b4a0c7c11e85d3171e238c13695f1025a5c82471ca1b0c020cc4595460189f6147c405970f16d10e5e23380f3024219fc2f3802d28764a2c06f80e301d203441c496fb078a0e5c30081211fca4a2cb0e8195171d18061c481ff26ea4ffcb7e8551283e550a1cbc121251606541c4961d0a32073413b835f28865c64b5181ff202908f62bd955e8243587428c81210c5619dc33c86470c7e18e456686df071a1c945df816509e65c24b6c823d08be1184b6681ad0ea6498c7f2839522d2241a11ec6a5071a146407c81910166030c1f98397047a0904a7982f32e321094749439782ee1a943518451071a58c472b82d72a263f9447688e711c62b6c1cb82b50c012efe56687250a325b045668725024218e431f86770a322efc07c4b81970245a25dfc84b2db22efa566c1210cf2587428c8acd047e4c1496e93670132039c28c81a1210a038c07380d10c72191c315961d07020eac079808d27ba4c449ccd39912a6576446f5399a2d20ea41d388b4a5bb587428c92dd26cf066c3974efd87323bf296ec12101f22b3433c8241038e4c1411e961d0a321cbc323940b0cee0e041e292dd019e212c35594f709b65c1a96ec02502d65c1a566c5192c3a2b343974b81873a0e9c5c0516989f64ebc28f4bbf83421454355972f08c92b360ca81210c8e19e4b0e8ba7159a066c09086790a3203e42148425009e2efcb8d80ce977f10d4232850d09752b360ca81210c8e19e4b0e8acd174f03441409168920b2b6c56b89050a3e2e9cb548808959b048432380f928160f140ca83810cee212c56680b7017e1aaca7b84d909b614341b496a705ae4f9c0a7807c959b048432380f90336065431f86790c56587428c801903fe3f9456d851f101248f426092cb2de22b34a608bbea32f57940674601a59e0dbc5be4397873a0e641cb8c8687df145407393988243119c06f80e301ce57dc1f793670a3203cc0d0838b02fa04848cb86010cf61bc4a2a84291fc63a4eb7889ac8c035ca423380e301be57dc1c580f302fa3a4c04680e901ce0344b7e961d0cfe5c242bd82f91e26108c30082370ba5465e1f78fd58a3258743974e938aa2154ca3f46018242047c1c581ad0b4e5444b74802b0a1a3f541ca972287df5bf41f785e7005a19ec23380df01c603a40ca87250702587407983c524c63a4c3009439273a0f4c9ee96a72a0e014c02a96a306013a4eb7e80d11d2608fc8b4cfe5171d3a4e74985e7005a07fc94b930505ae4b743135015adde2e3a1f7c4672bee0fbc7eec0f3277d292617e949705f50fbe33f838126ce0fbc2e585bf0b8a108c1e98f0f28465ae21f7c46701e6119c07180e9032a0e049b3808d078a0fbc286953508c6521ca5443ef8e4a066cb7e83c50702119c071808d0cfe037c07480d1032a4d9cb0e971d0a3e202c92283ef0b82171c7ea8237038e29242ad95d30d9e4adcaf84a49ae3a147c40592450ee2202492080d128465a9c9ce855526ca1b3c08584a52be22924b858aec9fab08c494b82d706d20bf417d93d32e210fbe06883812a2240547ee8b8f0afa3c3c1f780531faa4e1a80acf5501fe004c16c96109fbb56645c786d32dfe57c4b7c9689202a10447ee514da2d2465c8a654e586fa1baa9b3d3672e4a119c06f80e301ce587428c96fd0bce00b433d872f071a184437895fd098212ec0d0971f0a1a5ba29b3d7250cf614643929366971f2b6c5c78ad7075253929b3c4c109761094ac1842d26cd5c9623380e901ce0344b0e85190cfe5c94397838d2bee130425d97090b7e171428695830d464f2c91684e528461584a5483952a3e234ab92c46701e60e0433f846701c603a428c808d078a130425d85bf0b8a1434ac193cb2e495cbe21a80ceade70dec0b94fd78452089c10d8fd6ab4b0e34b7a86390c7e569256dc4fb09fa2b6a482cad70a3e4b1ca604871803e07fc7f289051e6a21c272bc38d035a4f9c0ff82d7003e395aad2d4f32de528d651a95a5140928f64018a3c8033006400780cea6eb06b49ba572d9e8e3062b95d5910c2619fab94c61109de4efcb93c0f308cd5c96a1194a8ae475c74a7288d6ae4314342d29050ae3f19fc378970106013f761138fdcae3b13ec27e84f916b53fae8bb8feb080e45fab8dd3bd09755c66260842510625ae6b5c82faae2f0b5c19093e905fd5c564318802ae270e6c740571186b21294a41807b266d5c3e3b88f35013e))))) (q (q (q (ReplayFast.packedGroup 6 0x10947ad89a90cee3da22fdc0af02b23e0c7aa8eb08b77066429b866d1e0514de0cc806904623d4a299c5330cd6199c78645339e4a14cc01a844115c90f8e0cc80a11c1d0c6641587d30bf50666050819907c638247098069046202840cc8e1b0ad20c642c98e05040a19b488390c71042207c6fb927925d6515429b85851c3d14de2c986e50dbe4eaca2a80011c3e3af413a880487c701a437284e30dc613641e9858b2622118a18cc069046202840cc8e1b08021e620ccc069046202842dd819900d208c42dd8f0d0dca1b8c1f183d30b164c447c983190fb61fb47b88831086e14da18cc3e32ae2163418c43e380d208c42dd80611e6600d477c806904620f8a77cc0610eaa4bac77c913f1f2d3be60308ef909360fe2402c4370c4d16ee03482050dca1b8c206880507a6162c98893930b763ea478392bf1eed3ea633686611e29201603082051f2220127aac4a91df120164028f3f02b6056474192a71d492016102840d0b2601844024ef98dc61b842d686ce9dd719b47094eb784ea189a4b9c75525d620bc24d86d28f27197c3c9479189523d52256c6e30dc21b3c368849b060e4d421f1c0a1040a020c0ccc40112e501a603480a1047d01a603480a106aa13641ae836309be0f8c2e085a50b860c7c3c88199095a3adc1e48e179a5a0cbc6ab419983321b846968d931b121af47d741998dbe1b84395872d0332053a3c8d49f0f2125e675b8f6c8f23385c75b8eab1ed10f8e0d5857f0f2201a405086e50dc655c42b083e31e4a00d44bc8e9f88223d224bcc2050dc61b844bc86cf09523d3a4bccee300be3d8ca8a868687c73a7c2038eeb07c60d8c1ae831f2bca25e42e589ac92f31b844bc89ff09b2137c35e8ef913b125e61b1835d12f13be62568eb71df50f8e1028f1b1df226b42e583e3287a3ea2775ce9f080e081437186e10d9e1b4424d84a9060e3bac9a8d351105d3a7e10286e30dc23b7c2d08e9f1e821b3c368849b09520c1c70b938126fe095274fcedf06ba0d8c358830b12f30c7c4bc4791abe201a40508e1b1d3e55c43c88e089d3f3804702836706ba0d8c2d285a3063e389c1548e9f1c451e461ec8e0f1c021b8c37095fd1c4e1e4470b960b89521b3a3c8c5a100da081437186e10d9e1e4436855fd9c1e3804102830b26a6383c2018e12abe302842d8823ea72710340309392aba71624a42c6e30dbe1a9a1f1c6e50dc2195c14183e29f0b111c9774eb582b23ab2751c40d08263c924b9d49f2a011e66202949f1c1101a61b1835d063a028410284d909be08fcabb89730b1a17042d184b500d23e1475b8fae80d301a41ae8363063a1e641b3835d05523c0c7718f5b1d3f0c2cae9479986ce0d7415486e10f323a7c77b830d093a320c6a1862d1a791e66319830b0f321f74a428eb519060a247514eab9e8a101c715497383560d8c1ae831d014208fc2bf95770dca1b8cab88561047e3aac1b1835d063a57c44b995fd2bca389c7b184071e8157f67008ee3080e3b7aaf8c36306ba0c742e58eb71df63ebcaf2c30b12f13ade36f86e10a5e1caa755c36306ba0c747758eab061225e24b9c4d909be12d41b1835d063a1b844b989a7135e1af477c83091d6d385e70b8f4f080e3cbaabbc6e30dc255daae9c2891905571e1978d76ab6f318465e82b51aed5696ad28409081e3c92ad2cf49080a3caa050c4e309b20282ab8c6e50dc606ac1e9858b0ac1557e41d93eb1f39541e2c985951dc554067a98f33080e386a70ac5690ace3cfa240c4410ade3854240415f8b42081c7a6881702bd538e12d92e4a067096c81954bfaa4e0b2aa54c4730bde3902a43c569080a4cfaa42c06b093a0ffaa2ac403088215bc1fd800125dd0a6e1cc82bd07860cfc14d543b8c5a44e2a11c39b09fa4b42328c6e10ca1507e1d995c6a7ff045c77493afa4ee3aba96ec07322113f6607b90528ecb19943c945638072096473e87970eca14cc3c785628f2f3d3473e92850f2d20ceab882151fb118d696e91e883cb0a2c107859b03ca20cc31a53758186115a9b3c20922a54d6e18387c927014c5e02f8211010520be2d093169027111c01d882f10254b7696e91ce837f01040df530586e652ea96ec40324094b1e27e8521258e3bd27ecc2091fb1135626a853086af0e041ab83c8a48f03dc22b4e6989f639a2848c0d705d6485282dc38320b540560cd812496ff17cc5bf4fd5870e1bda762c13307425aca749c51b24ea4b6273ac80b0ee2491479a8dff013e594a738cee92742061272bc2c32bfd392616d960d1d8937e61b982c30be2493caff4bbf8ce21d2c4074ba78c221c6437a4b8f870e1c94a924b818c0a521256dc71d255d216ea3d869d10b52b3603c9510946b0e9cb694847908e1afa483c0671bf12416109909091db093c9ad48e781d652fa170c2e12a010d961b2802d0bce0d4c13e48e3875239d2438d6171c911ce628684648e03140ca7146018712491a230c4030e71036e03b80da872f0e8c63d4121ac3a14640908389072e19dc31f86392dea1804060819b01f2117c23096cc8c030e5c33b81210a321c043928601017a21c400f801b024a5692438c121072e19e4323928b0c7e07fc7f287010e4a18acb0e8b8117dd1c06b0e85190e5e04841cb867925160e2433b96f50c7e191c315961d0a32065447180c5017a21c407183c511ce) (ReplayFast.packedGroup 6 0x19c9d5456581663bfc04f85e900d202cc0d28e83289601441f1856504a60974a5e8f368bd302cc22986e50dbe15fc34c85ad9e6e17a430f45659e7e3cac1b383551e66164c33693eb10461eb416583c11e8a15945dc96fd16e219dc13e4565884214bc36b41a58166114c37286df034a3cdc2c2861f2dfa19dc7a241a581663cac22983e300d21b9437186df0dc206ac2f386991e66164c2b286670b6e207c2d688f3177a2ec45dc85f916e219fc3e987db26223d040d28ede8fa70f8c03486df0b12073c3e98f3e8b5b02cc34c83e3084216b42a188051e82201c2568ede900f3d540ab8ea4900b02cc34c8f330aca164c1f18f2b0cce16dc40f845300d2138c26c86df0dc20694b7e8edf0d6f0a0423245ad8d3202cc79985650b260f8c79586670b6e207c22980690dca1b8c36f86e10b5a3d04b7e81a51dbe240c98841a5a5d61f241e681a5270220bc35b86bd0e6e2fc42f58bca8b5b02cc34c8f330aca3cac37286e3035620142b085ad0b523b7c4038f3a900b01a4481469987c601a40d5857f0d321b9437188f30ac21ad62d196fc8d3315fc0598f2b00d21b9437181ab052219ac77f45e99e8a12ce33c96fc852323bc5f440b388a601a414880b308822f1a059c4b30afe0a44059845307c601a40d594850dca1b8c36f8f7b177612445e38bd511f217bc2b085bf17a112ce14880b3007e114c1f180690dbe12cc2c485e90b261a647bd849117aa2f042f793c28d33500493688048bd33dc47ca844109222f02259c2910ade02cc01f8453079a0f8c03486e50dc61b7c37081ab09661a647b88441179223dc47a8bcb25de2f142f485610f9a19742c687c91f261cdc98885a91dde3e5c35a93808d3312cc148845300d21a64220866717891a662c9829101660f8c37186df1e0e19a434c44b3852215bc059803f07c61b8c36f86591452164c2db93c31042124493c9401096528a632c82910ade02cc01f845307c601a437181ab1ee211045d888f725de10943e88047105a0754129939525623e4a148c0b308a60f8c37286e30dbe0a447ba85850c3e19645728f710b261a669e1849109671a9c7bd42918166114c1f180692ba60a4451486990ae612445d988f917063e3c5d084b2970701a437286e30dbe06ac70185851ca215842df861e9453042c034835509a2027c221817d1782045c51442918166574c1f19123290e0a4434c4979a6225bf2402c5930cce4d8a34cc0691f3a380c72d44b387c601a45c18e031c3e018401a8ed5096502ce402845307c602cc5c98e1300c200d434c8e4b12f23dc4913948692f301a44bc8f75088e2f1a4bcc57f0dca1b7c572861e8d3301a4a258f7b0ae6114c1f181ab1c063dd478386990afe2eec37286e31efe25e4477c5bf1206158234cc3cd0dbe3dc421285930cd22ecc4778bbd176216dc34c85eb246d2e4e05988051e0e114c5c98069289601441f1836706aa37ec7b8945701ee09f26fdcf751ef615cc2c9955f104249e46fd80f71c9537ee01d8f84972701a437286df1c06161430f8e4b1e0e2e4c7bb86771efd2e4e1f18ecf01ea39b2572c67b1efd02ce40284530dca1b7c5728441088602cc2bf8b931742187c33a96fc974315fc1f180690dca1b8c0d58f11174215842d385a31de637dea1e8f9a974323cc20f8f829727014403494570afe0f8c37286e303562e0c7018e1f006a51d47cd85a30ac200a40608124970715fc1f186e50dbe37dc72a80350c3e19d4a3a8e588167110c22080b317062e4c7288df700c2483ca434b9380d2380c70f8159271a3ac25c1c06925ba2e4a059c441088601442128b8301664b6c5c9c0f71c6a01ac7c88e508167110c034944b00a202cc2a481d5018203d47288e2d00ce3e425c1c05100d2075c2c280f71ca902ce1b384e3010e3f8c05980f501392b960348453178d20162298e8b100a1b8c36f86a71d160f8c03486e50dc60d5436f836303563a6417f87d303ae005c023804d0ac237ec2128e311bea168c74b480580d20d5436f83630b0a1624afa8e951d3211045e08bc90d3a2e4a3edd2eb0dca1b8c47985610b5a4c6476f47d3977a2ecc34e8b908f331ac426c835d06c6137c75684b5064212741868ba08d0f085434345fb9df6084478f45bb85122e0a1f1c40107c616ec3ec85fb0f32102c2038f2a8f33384c2018e088bf70f8c20085bb0fb2383c74f8f248b771004a4f845380d2138c26884551c06114a2c8cea31c1e1014704458fa5fa384c2068f4887c70f8c038853789b2138c23245339ea63ccc2018f7087c71004034946083973cbc7a784031ed906662088f7080d3072c0cc8069046202847078f53082a3d220e5c1cb03323d22148d26d0521072e1f1819903960564754815b254e3a1a0e5c1cb0bce14cc1f1819900d208c41028f531e06557c410927902b23aa40ad8e870a6e3c9401a94008a6f138c2688831271a11620e5c3e3033201a41b384e303960f4c02a957103e207cc0ac8ea902b63a1c96d80ff252a4e34959956f1fc5072e29b853307c608142c785850396072479b8f111f3a557c41092790522056474a932f1d61163e29b853307c6066410286e50dbe3c0c7af8f250cda4fac01a90c71042391c93c92e3086e3adc7ab4533833201a41188f5300d208c40cc83e30b1a55c405081ab0a6616ec37286e30b22163c2fd85850ac2)) (q (ReplayFast.packedGroup 6 0x108c2a885490f27023c2e7476789f213f427b83d50b66232a3b2c3d5137a11cc289869913dd1d861bf86d78ee24914aa68f348d6f110c2208e388d6b218c6ff46998c86118a343c771248a3ba424892d88bfb1a5c2fdc10b294517a6370850924b116ce07384648b5f56ec4d2456787aa0f4ca7b84550bce159604f8e3887cb12441f2449da336127486c453981ee413c06b8259231114de2ed85df055911ee2a1854d0c4511867a685390bf90f8e185828903c50c16200857924cd0b2e08c8115145506965ca8117144506263a988ea81670df42f886ec815f096401c844503764b8473e40ad88862452034c25d0f25017e111821b2315001e20187cf1e59000e0038f6d0006001c02f8f708007000c20c949e80bf001cae98f7b0ace16c400380032ae216342c583e31e924bdc709958f00c24dca017c2290d6d001e05080af1c1e02bc059806900063c3c12995710b160f4c1f186e50dc6017c2d393112b1e3d5c7a98f031eb63ea47018e47257e4c1c01788211046209414587610f5a4d6473582cb010605641e080071d523da47a780ad0a5e062406cc16d0341017e057806900063c3c129957101b23d4c7818ee30b46089c02f87651eb5036605780b3000655c42c683e300d23d5c7018e471e063b8c017866d034a017c42482891ec616a47ad40af8dca000c1e986e30b1625e40019571015e03647028eeb0cca386c2d18e2281b302bc05983e300d20364336866508f63e6c77b84611c060c142b2447b800655c41f180690b463e3c7778e03060a394206cc0b3000655c42c6806907c63c447018e3f005e11ec06c92fe88f7168c29b40af8166000cab88069015e16bc23d8f111e1a380c2d18e3f0a6f3c54ac48df488f70f8c0019571015e16bc059858d00d214dc2d185a91f1e3bbc701821108f64bfa29bc5b3044e14da2d9c0b30006162c0348f0f07c61b9437181ab042250f47cd8f9305221f6430a8bb88b5f1ad470d40af87c602bc2d78e051c02388c109943c8b5f16c400195710b5e02cc03483e30dc2018406c85370b66020c01785651c0637dc78845b38eaa4d6c4b945659c7e50f472c4537816601a47798ef71c0637d471d40af8b6202cc001957100d20f8c2d4853700c203640578ef31c0611ec041935928a102be00180612ae216a405983e3015e15944248f1a8acb01841f18565262d02be2d883e300d211ec7018849015d15961f193ac88f70f8c017847a8a6f000cab885a907c63804713806d109111ee7288e3b2e0a397a230cf1504223bda229c05f04221e4a06cc07f2b1d02ce03480031e1e20c427184d10bce031422c4003816601fc06c845300060f8c0348f2508c23d4c212847b1eae380c7238f03088608ac5d8447b80063c942308f5301b202cc03f842508a60f8c0348441045a2ec2230c0b300063c9401a80d908a60f8c03481ab0afe11ec7ab856f08824bbc3e8882d08c2094c2b28f5b0a6e196497945658cba4e52230c0031e4a036423d8f57088202cc01a83e30ade4bbc3e687c90afe01a437286e30356515c00b85610b4a169c7b186871dc502ce06c8453000606ac059857f1e4a118423d8f5708825bf429bc6e50dc6168c2b089b90cf23da223dc00308a6159433d8f6888c3000c78180d908a6196433585651ead02ce0018e0f01b2000c7928f5301663d5c1f180691e061184723847b1dc624140788e6a88f75bf403485ac88c3199c2b48813250e11847ad82811cd502ce0018f2501b2114c1f180691c0615940598e471e061964129803b08864c8c3e89279250a208473e8e6b08c20a047ad8229272d118677195070426431a10cc65d088a09749ca41a58422017ca3b931681b3000c7a440b38dca1b7cb7640038166000c06c8f7104523c1a06cd6fd0006036433c8f7e81b31b942d184e309b21b842304003834a02cc22983e300d21b9427186e309b21b840d596fd01b215fc2d18561002e515c10c800308c3195c159c0e908c9000e1b383550cb219e413e82b308823c7c0018e77050217ec0788e2a85673c4429b82811de608440788e1e84331b9436f86750c3d03660d2806901b2110422182191f1e380c7284219adfa069406c84430dad0366b7e81a50166114c1f1806901b2159410c8f8f0a6e3c343358d83084a03c42d98e508433114c06c85652dfa06941f180690a6e0a0410c93230f9a1f4497587ed263211ec3338ef281b35bf403485e901b2380c7288699043238b206cc5e90cb25bf40d280b307c601a43e98f8f1e1a39440018e6f05023bbc10880f11c35000e2b7806708f611843f587e9000620ac93c92eb0ece515406c8539056617f23e9d6fd0bd21b5e27184d908ca0866059806905021b5c10c8edb045603c470042198166086410980f11c091b5e71f82131c751a6627184d91c6d17a6b7e81a501661a6432c85e900d23c3473282810d6f085c76d4699834a1964b7e80b307c601a42d9c5e90b6639bc140820f1ddd16ce2c985690b6517a6033913c8b5b138c26c86b68acb1b9436f9684834b114c37286df034a3ccc2bf85ad2dfa14dc2f381a51e6615fc03486e506ce1b8c1aa81ab0b46158400b81d504fa01a41408edf01663bfc10880f11c11069605982291dfd02ce1f1806901663cac0d28e83289617a479985931c2a15947218e031e6e199c2db881f25d61a640798e668d33) (q (ReplayFast.packedGroup 6 0x100c207845303c2402c80185cd27aa196433d90071fd240142b780651fa2010412d92e5279e4e52032c56f0bb2104420784032006383c70682050052007c00b94491fbe166c0328fb503ca20a43e4944f07c63f143c8900883cb08640798fb280cb01940f241e1881e100c10285570a9203dc07a8813098a08d41179075209247c48af80931c4a00ec8f681e104a6097412f91ea83c30a1c03285510ab61e5c73e859f0ebe47bc3e4870903c20c1c36844c58806103c40980f501ee08143e780410aee131411985b4898b100c20787cf102613143f04813a30e208c8c147e1a2c2208c8af47cfa25a208c89844c5880613122dad0752092024c12c8f7327e1131607a80f7040a08e441190770ac64132229c069028e06ec20784030d6e1044040820507a640048f28235046621648ae9181082f03dc07a90470ac641ca0ddc069010206ec4f44413882656721f2d5731bfd06ee102814707a6148c4058771248a1f3c7748f3525b237fc01b809f0ae6179c22b83e50faa1d140dd80d71eba25640e0891904ba45fc7f58405046a462a034c3d308a6471c8d88147080215442a4806901ee03cc7fa840d102646fa034c3d308a63ca479591c7236202041028147080215442a4801f002e410420b8ff500c210348df85cd27aa19ec8e19177238201a412e9157289209ec496441787a6114c8e380f5082e505c22989e90a46202c3b8924525b21a5c1e9904122ee470412e808106fe3d74add891f1c7a257220bc3d308a645dc03f81470aae15442a4855b0b6a470426287750ee21f844058416898b0f4c22985b5238245dc820825d08ae02041bf95bb1eba13142ab85510a92156c491941d12c1105e20b85230cd227822dac37f0bce37fc42f874d0fce148cadd89c488a7051c1e985b52366114c8da8415105e3fca229c5b507a6051c8dd88231fe6152420085510b9a19ec9ea91b908a603cc416445387a646dc8ba8f231e4a007c00b903f08ae111412e845312324dbc8aa482d8b6a0f4c8dd8549028e10042a88813ab2217322dac081040a051c1e9840b0812204c7fe91d301ee08cc07a904522b645f483885a10b69204e0a380811026102420583d3105a3fe4417c0f5028e10041ea8739097d20b60a3840b080215442a485cd27aa19ec411972707a63fec014801f002e009422b8fb1088a26d407c88258b6603a406888c32bb2250a411c549080215442e680f52b21204e204840b040a10042a8854907a618d47fb91c9046645648bc806d0b4217349ea86590cf647348e5828910a24daa040c1470802007c00b8091028e020420085510a920f4c4118ff51ffe10144094823880215442a488230806103c2e99002904710042a8854907a63fcc20485d31ff102060a384010aa215241e988250102202c2918411081610542e991b48103051c1e98771248a208c79a8dff013e179c22b808111ed20960a3808111f9208e0a384010aa215241e987610f9e46c420688138ba6403a35ac6b51dd1201e16b838928e12016b8a8f46898b26cc26289c88ea3069c0d487508fb7202c3b88eec87ef0af495a414787ee27a40a387db0fdb14bc292852b1efa3dfc92c47db828e1fb47b68f6b0fb648123f6c1470a5a48123edc52724b11f661c087bf85ae3bc21fbc1470a460fdc4de83d31ce90fde1fb87bf10161f3e3b892451e6a111c6ff47bf828e148a3c9c4230f2610823d6c3d50d31159e0688f6087ef051c2b389e907ee3cd43b3c7710e53202c29143f7828e0f4c8d891c70ace27a41bf86e7013e1ca43b389bd08ae50e44e785e70c5619dc34d8dff0e5627bc42e86551c8220dc3a5894d09f20aec1fb866e8ecf051c2b389e9135a152400b80ab098a24b44f786870b66235c27e8521101649146858dff03ae179cb87472987a6051c37385490ab61a9c8e2468787a6545a262c37f29524c2c2f784c50f7d159e1e991c71e563ca43e942918a5e471a0a3c9ad0ace051c14886870ece27120a3c7610d0e051c3948767138a270c3d6819f130d1eb63be9713032e231a2d9c3d50a2a16ca3b3c1470d0e1ca41bf89d9090656ec08b87658ee61fcc24a4729896e27a2343c687086e1d84405851f09f61d944ff46878e520f4c3b892450f59159e1e986b70d0e159c4e2876710161dc49228f351bfe027c2f3845713651d9e1ea851f09ee13f42d988c68acf159c4d946878d6e1a1c394c80b05220f544f4851f09ee13f42d988d68abf1d9c28f42918ace26f20a3c14707a6108c14880f527ed0a461e984210f9e051c2e586590e52157c2ab85490ab60a4419c8996828f051c4f447cf828e0f4c21187d90f9e159e27485668f9f05b40148017024a1b9c2ab854907a6187c3e789b913921adc08b90a701ee111481247cf82da00a400b812506fe1f3c3bc88611bfe4c2c33589b3022e425a3e7cf35013e3bb44d986b70f9d1f6637385570aa21524014801f002e156c1e9802513c21f6430f89b50d6e17bc8e547d98aae15442a4855b07a62714776877910c237fc3e585e728ba248a3e7c50707a63e343ec844523ae3cdc3e747d987a6411472187ce8fa7149c3e7c52d24b1051e1e981470a3e202c3b892450ec21eb679a8dff013e179c22b8eed1365051e1e9842309ee13f427d87670f5a051c2af8029002e0f540128ac708c9051ea82914f028e237a3d6c3d30842) (ReplayFast.packedGroup 6 0x203c3a58809248203441e985b10cde179ca2e86731186246438e80f3106d19ce1d884fd030e0e943c98ae485370f5423280d113d2148c404880f24821d2c14d80f5172616c433989ed09fa061c1cd89f8853703442a885490b9a2b1c14d8980978b027c9384029805248525e0c4eb0bd126d65df89e90566144c32a894907aa11942d980d1136a233a5dfc2b300d214241ea8465003e03cc295808d0bd12ef65df85229773000c13c4627875245a2177c2ef0c4d2ece8e391e3080a482a159c2b30a0e143425d8068856715442ab865707aa0aca2c8c5912a012ec61bd825d02e5280e1bd8d0e8fa71f4c50149ad89f613f446f49a98e1a12443994793870e1c741e4429b902a1d3c40487a313520a6c4a040698aa215241e9879300d226b25d0c3d507a613c40668454972b13bc3104b9387a610925c1c15b21152b964a185ef129d2b1e07a89a694570dcc9854849909248c2514c373259d27e61d2893c93db233c45a82bd117d278615e90de93b30e041e449d186e2508a4e7cde30f85271616b96109387051c450490589fa1d1c2ab85490dce187c1b993450dda4c2c15e875712860e3c48249b790fa051c4a749b589fa0e9471749a787a6269c8078405136710347fa49a787a646c420991de934b0f040d04979826a5aca4b9c513124523e620088f8918f0eec4634961857e57fa4aec02d20c52566b0e952a929b5af4405490382ce240a499d2772b75246648c886e92530d44ae6451d8a3a49dc7ae492382ca13c492c4919828e236a34cc3d50a261a6248ad50d079124260019446920b030493049038dc256fa47ec3910c261bda409c4ef10251fd6b2787f5092d23e6260806891ef04a40be48f587aa0f4c27880c308a923ce289849091df1c7416748eb8e4a184ca6248c78c8a0ab2453c245056e469a44ec4f1018605f244cc39302f921761c0943290a30f541e9861d018a49c2248c6df02ca13cc92c4179a3ae12440bc90c8906f471c22390528c4f223c45585570a92005c1e98025019e189c43b88030bf2217c8eb905d0fce110c291472985ae0eac18e42ef828e26fc2ab8549002e0f4c01280cf0c4e24c40558f47208a41743b884410e5100a617788370052005c092885110ba225685e83d3215613bc27583d5104a110c70e9028904b26dc412884a90bb0bbc275885d09de21641e987ad238e12444e7485d822e271242cc11713651eb61ea8473022e1eb44e4485185de20dc27784eb0052005c09283d507a6225444e888f10a212448e3847311421eb642595f70b6652843d680d10c564e62428c88f07a642ac4289029088642f2428c3d51c3920de41b82ee9093051c08b89d0906f229c1ea81470a5627b42d9846501d2236c06895d9129d20b61d3916885df00a400b83d305de49640b283531e861be4092882d1d3520be44c813510dd20b624889d1028e2252177c3d31e8a000c1aa83630052005c17784911d3a0bf40944829873a5b4a177c00306aa0d8c17782fd12b90bbe0018ed70052005c17182ef02523a72285c19d0a15204e1ea83d329a50f5e1ea83d3115e24240a38a0309d647cc1eb893311be0afc1cd8f9f29a62702285c5af09d6142a2d7c8a7028e27e2285c50b0b5e141c0f286790a61075e11a81d68fa7051c457450b8b5e15442a483d30b9a173c047842287af13ac36f83d507ae142a3e7c4eb0a121c6c29844ed82ca13b42f445af87a6108403485af033e26022d7c06907aa141c0f284650c5603442d7816509da064c2f488c1135e0e6caad45af80d20f54283846511160dc4068850700d20f5c0cb88c1073616bc3b792412e260604b7189a68b5f01a42d747978e021f02285c1670a151d5e3ab89b90bf224a23abc5ef0be2246224ec49d23011ade28284ae8c6b46148898261206d13164448417828e2672163c259058e1e720ddc3ad25f502062b894e280d313141e98813040a105c3ab82330fa606ec8ac80690c6a19643ab86790cf61adc04091ca860b13ac282853080d3105c1e980690ead06ee1e98417102613143ab82350f2e08cc10284010aa2100c020916300da20a48fe87cf060a524490181bb24011f3e20b8403105247f41e987cf0ead20a620b84c510260f4c3ab82330806458c11a87970fa6208c07a90788103176404041bb837618ca411c25b02bd142e28584e6810316640404417898a0f4c8d98813082e45741198822882f0f4c8d988292256204c10284c523ba460407b84170886411a163d527058d20a61e991b31026131411a8823a3ca103c8ee4813898a100400f801701211f8620291788fa7462420191788f9f19ec31a479787a6216406b479181ee09ea3afc25920a91d5e3ab91bd080a47ea3abc4090806472235bd1ff080647322dad3b30929167e28784e68b370e04ae6456f85f209ea262c3d3098a3fdc8008403201913161e984c5081610448d944c587a646f420391dc88a713f41d0928e84bf02cc43b421989d253da0f2c5072795051e0a38065039707941ea83d703961fb429785250a56100c7b28f6909cd072e1e981cb0eae08620e5c3d3039508661e987d30c6907961ea83d307ae078431a852d0a4e072c3ab84e683c30f4c29785250a563d147a192588377205ca46408180da0a24866936a80d310042a885490b9901960408205028e100437385510a9201a40dd84110d6e)))) (q (q (ReplayFast.packedGroup 6 0x1e4ca15475786e64d12339d563268a0a2c8b445af8a1a1c02276c3b70e290c4e0a388cf26d2263a0bac37f02e9072e7108187074a254a0c1c8df1ef222d20a3c19b09da08644f481950ce626b42908809247a16bc0e587570306051c3e988db1ef2238c4db418389da08644f481950ce626b42908809247a16bc0e580170dbe060c46f8f7923aa22d20c1c4ed043227a40ca8673135a1484404923d248216bc00b83d503061e4c1d28f79030a061c09a80d124e6277a0c1c4ed043227a40ca8673135a14844058771101249040e58383002e0eb49948247105e238c0688183030e4b547ae812d067a25fc4b5817129060c4c0aa80f51c211e4e92083d512a60ea43808e810a1a25123abc4ed043227a40ca8673135a1484404923d0b5e072c457886f1ef2238c43e467383361d5c00b94b88b5f16bc42889f30762066c3c9867290a316bc0ca88cf075208644f484fd09da005c2908809248248f40c381851dea034409686b129c23a044ea44ed8b5e27bc0cd821913d211cc00b846701d203441ea84630a2613dc0ca85af0396228442884ed138222544a148a192321f4c4db8895aaba3882447c5170fd9222e1d5948290ef13ec7bc4859874e50ea424c3b10f2520de836968f235520be1d69268904b005c233481b818209da409c13308a516be0cd85af0396005c30987250d011fb638e92cc8f5b0decadd462187523a022add11904423fba2abcb9f04360824ae543d381d20aaa0e5c1cb002e0f4ca1c80172e4d154607484668a9303c4233452984c209648c644ed918611cc46741cb802e119c06883d508c6145428984f72b0608644f4819b0a3e202440592410ee2072c71088c310de3d1c45944c58e8e1bb21d1c3671771097e20484151fe5086600b81e48397237c7b089de803f120c08c885a802f097c4f4819d002e072c12f89e90432185440983a307a60f5427484550bce00b42f484c5013e18ac00f43a38746005c0e5825f13d2086430a84e90bce00b42f484c5102618ac44488ab115e21bc523839d0a065a9438241cb83960e8e12f819f13d1072e00b86430396131445f899f04be27a400b8889074620dc8f984168747097c4f4876f2482388406884ec8397072c1d144ed87aa4c32262c25f032e27a20e5c4c503950f5e1aa81e186ce000c13b41cb84be27a40cb80170a1618ac0e581e109da12dc34383d7073a14a4433886b0ee21e0c2a4844310b2223a2a4c39d11ae140c0c296f7105d14a6a60870509fe232a276c9af1346222c460844306e25304ae78172898b190c00b445b8906045c21c87b88747097c4f487ed0a150bbe0b0834a84bf16cc46b825f0c56189a159c50d13bd0a6e8e391e3080e404212fc0170d3227fa0bcc381284901a612d903480cb0e8c89c40298ece3d72012d6a52981007e0b689190fa653040a3886712621dc4b79401787aa0f4c15986e1002e007c27796d10bce257200fc01705662efc4f4801f02da051c28986550d5616cc4a780d12bb2246200fc5b3002e23d40148918802f0acc5df89e9002e0f54289865508ca16cc068801f02f201a4032819b0049007e4f4851307aa119406885b30922007c012c88f08e6009200fc9e90a261b8400f83d508ca03cc046849124b203442d980690e3a56c441287ad112905e64df847313e101a60348473119e558c4c740699186558c4c1402985662efc4f486e10a261954355892301a2576443e4025919e57644a440178a520bbc14d82b300d2005c1ea83d3004a00a4276817908b64fbc067417989d62f041a9927a805318841778029053618ac4f48179125a148c40a874f1016491412f84c50ee20f541e985492da2155a2a4c3d507a6222441b837b178a05ca262c4c50ce6246449882f38736395a0bcc029056614a4177829b0dc218ac4b994b302ca27a4370855120c652cc2a4855b07a61a9c91581791392261c179891e8c4314a4177802905360acc370862b0a2e065c4f48621124612442a892108c43148c40592450ee2240c31084ef04be22ac424899c84bf270c0a3825e8a530bbc014829b056601a4315870d103614a44f489a90e6613bc310c52310161dc441b88770c423d1c42cc859246121de43b95bd123d155e291880b0ee218847a389b90586155a310c8a10c420bca41bc88912263d1c4c1481b8dc2007c00b8025120649640b28bf929ee033c2a8881b0e3627a429188150e9e20dc4c789130be6260a41bc557106e233c2f988b2906f0e6c4e895ff10ed155e44789d111850bce1618bbc85df0acc14d89410bce1b844ae402985661b84034819f00520bbc2f384bb0a1e00b492c42ef8052066c0cf8837053627a4a7b82ee805320dc0cd80690a92156c26582f30d4e00a2179c2b3053625040cd95b1106e134c1c38fd51bca195415983b10dc2155c012825106d20bcc48a49418aae15245ca86228c4322842f9888e88b71b84284852b0aae152431083d507a6496422d855117f120de159819b0eaf1c742d746739142051c4f845518eae27c449885f3137d0bbe2ab85490c465314177429b8536066c159829b09da26a41e991c71742155c2a485130922030430f90532422111c4de429b8b660acc32a82b3177e27a44da862b0aa215241ea851308ca034414d85cd01ea269c4a095d911810a6e4f485130536148c28983d508ca19cc07a8b928ce7) (q (ReplayFast.packedGroup 6 0x17e42f88cee808333cc60a85f31a2900f601e80a10081068e00b87532b15010636f80410dc2068c0de85c70e5a067c39541a3802e000c37286e3034615842d381b9046e17520dcc5c10379068e2a9970c833315e430f40ad800602b476982ed1cf502b617592f880b301d41199108807b0104001835506c6066402c8239015a068c17d80f71d22000c7668f0d04360d9c271835509b2134436f86e109be394413b87fb04b200f460a8c1714721e340ab811710823e04756852f1eaa303c7cb84fb0a3e202c92292d90aea4dea0d1c0ad0332000c02c823900ea59cc7668f0d0436005c02280031d9a068c1b384e301ea03dc737809d1ca23dc40578093005600e412c8f8f01f603fc0dc8ead0f0e1e2c03192850e6a39f41e584371f863cca056c19900063b34786821b0b223ccc29980031d9a03dc72880ad1ee101660cc80031d9a3c3410d82551e6612b402c8b9105d23a4402294d90121016612a8f33095a0664001835506c60bec022809100ea01647a9425580063b34786821b06aa0d8c2c88a4904a916460018ecd05d60ba47ca94971d2112b61ec85328333000c7668f0d04360d541b18e1b048212b417e8f9505d62e440cc82559e1a000c766825516de096c12c85ba895b000c7668e1b00660904786821b1ea6164403080590c663ccc2bb815b1f463a4472884ad1f2e4e343cc44ada5323ad202cc0031d9a3c3410d836706ba3bbc3c98f97095a16a402c8f928b2316dc2c8419983323cca319c0030dc60d5436f8363292e161c17d86a88baf3d44984949c8b77394488a8f8e8b6f1b8c36f96b08ad7065c59d4533ab4a14ca259cf0d1e0e102478143079cda102473542799dde3b8c2048ee684ab000c1b3835504ee44541d141bd8966175202cc2a90b7501060de8f9900b2010471580031dae3da42b582210066103499f8d2d065650fa0dec059037a55dc7d741bd802e1f4c02c804100061b94371835506c61ec417e8ce7199625941858efb0b4e15847b4857d1d5501667b48017060e06b402080031dae1b941b386e306aa0d8c02c8f990b4e15842bd857d0af25b947d68eab1f4e3c7c13c82eb04b6301a02cc0411c5620942c980031dae15ac0208e2b081a01641108033267e056c410881f1f163a7495592eb01fe06f412a82e30936053425c8193024d0c1e18380031dae0104715822100660d7437083631df60c7c18e8f6927021e54955948d1f5a3e2c2db84a9037a4f4c2b58f9880b3000c76b80411c560884019835d0dc20d8c02c83070bae18cc77d831d02923da49c08795255652347d693d30b6e58f47cc463380b2000c76b80411c56088401986e50dc607bc0fc8f6908a218cc7cc840d2a3518ce0018ed7008238ac110835506c615ec2be96e51f5a3aac1758b908baf0d741b1831f00f60c8202cc0411c56016403d882480b33da477d85a100b23ebc0018ed7008238ac11080330dc61b847c585d71f5a52343c387c91e3a513c75d8077095239dc36c82930b523eaa2ebc6df0dc2175a02ccefb00b2000c76b80411c560884019830b0c661e54955948d1f5a3da43c79352904b056475d478fa49a3aaa020cf8b00821f4c3c780031dae3c7c10d835506c61ec417e882504662e6a412c6e306ba1b841b1831f063a1694b0547b18dc61b7c3d847d380063b5c37186df05c60bacb228fac8f1f01040018ed71e3e086c37186df0f1e1ec62bd86a68f1f55dc7d7800306aa0d8c17e8b9b04663bec1858cca808301042dbc0031dae1b7c17182eb0c523eb2020cf991f163da42c980031dae15ac78f821b0dbe1ec49b08f45008210140de878f25564ab441092ef0b6e20ec21b8659186e3e9a3d8cf991ed2000c1aa836305fa339c2048f7e8f270d741b186b1063e4b9a34cc11702dd1a1e00b827d04f2025494f45e9848e398c1d983691dca00b403b85e707be09e22d9c0170766091c16b87d7295605ac1b2963f00565ab4b3245af8762584a2afc35f06a20bea10fc21f04b21ec2133c1b504cd149600b80b72d8d02ee00b80bb25350b2e5cd8335175d069616581a48a170afc1628c448923005c2c2820c87bf005c1ef808c882f004c9a643d58d1659ea189c31307aa413c220904287ab111422391bc862747f482a844323950ace08592308433091c18941e585ae3e920e5d2412e25060e1ce84fb1451051e9fa880a802f051c0c1821913d21a6415988250b66005c06880e9135a157c4049241039622fc0f2868711810ace10c88f8802f005c1ea958283cb0ce44584183802e060c0f2850b0a5e14ac29285e906b61c520f2c183028e005c4f481e50e6644a40d0899713de23d400b912911ae0e6c76289052d6625f409a92af13b907960c1814703ca23cc0c141e58342145c2d74183802e07940a389e9082e060c4c3899f131e13ec28f88091016490491e87711ef224f415989130f5a22240c88491117e0ea4740850d13150ace0a38017048e0acc45f831387724a42159c4fb0a3e20240a38ec5253a25c20c1c417028e27a42d981a10922060c46f839b2d6604d415941838b6627a44d6851f101248f492085b313d226b400b846701a203a47108183062516be00b83d501ce11b220bc5b313d227fc4f78417073a45a43168793002e154220bc14707aa267c20b84fb1112147c0c88809117e49041d48e810b5e262a3c9c9ad116a) (ReplayFast.packedGroup 6 0x24424a7ce2105165302088c5590a9606bc0d5827702225bd24a4c0391ee64b924a2c5530a9659cc3a9808f0b99250e30996f4928313eca75493986e252ea187c1ad22a6437c8d78837061e24e249ec6f524f60e3435649318c5a5472496c92d003a0ce4480492f876a57823fdc9f50ff6228a496c9f51257228c3fd89f511460e2449547fb925a1feca5147f589061fd2495c1b10356248e17e85fd05f5246e0cb814c91bb142446e49158a12532a489c3c1285924361c4891291bb1c7c74748d389fa4b5242bc16710ad228680c90f902aa430a448c83b0f8122062778ba685270a4c145914a87c30f8422b48578dc20ef493147fb9102224200ec01d0ea6023c4d5401d804624ac3a980f501ee59cc0d681af03621fec4c9801d032e062c1538857063e243242bc5530a9610042e681ad0356252c15a8027222e40ec8358261229a19d48ca4027895212fa00ec12d0ea6007407a81ad035e009c0d8814d0296398c450831f0d621b2c46e88d310ae27ea450c3b711a6228415a894a914327ec1ca88a090af140cb16878310d654e423347fb8ff6215c4c9489989e6226242bc1ad064624323fdc75301ea06b40d781b10d622454731831d0ff61b2c1ca83b5132627ec4698857129524564c9890d865e25da450d6df2c59215e15a92331de920be48a8955066a25ba354c4fd06130df4a54406986122282011c6a900460d340344747835a06ac9b391208d53008c1d58977065625921c2c62b106e0a2c14490668417091442b40adab2e1dba011c0230416009c00a819b0246152c2ae86df0d5202b44b2420b80460d54034c015004e06c40d5901505f5008e00a81af003a06c40118069070e20bc1b484d3005a02342f380cf0dfa2e3c1c28747035a06ac105823b12010e162a9854b0b9e5244047875280d3248c3a38069070921ce382865d0a410e16497838510e60e044869675123501a649180690e8f06bc00e81b11c320da2034c3c712461d1c07b81ab126201a481e89318356098412e91209247248c3a98901070224c2491c3c9035e06c41e38369035606b41058922925b24b44b24747805a1d1c9314931866e2592496c69d13951d1e1c28381114627d43a388b7ac8637fa3a3c967032a067c45b895f09fa1d1c6ff4923835a06ac11b8900923f1f0c437c771248a21ba46ec39b073a2372448c891022a256a440c1170232220248cc919123e42b4208909e923f101c20590a092333ee47db84031f752456195832f12ad244e00a8027036206acabd482f82ca1b7c1c992628ff7154c0d6855d03620c7419183b70d9d1c46398927a8bcb1b2c96b455b869a0c72267c5ff099e1c5426584d724f60d442f244cf869a0d6493d84cf0bc913962b0871089b31b1c45942f1838608da106c6450e2d03ae0f492b680f301e426d84e51c3a0d9203cc4d9075a091c1c0926324a201e410680ea855b0ab47e3815b21110ab60ab81591f7508361d6838105e201e413a8301048e4f742c080f3055a083415340eba472073c02687fa80f313643eb83ad24a2091c1c0925b04ee073403c878f01d6080203cc381048e09dc1d684d928be16149ee92630c764ca403c882e85e3091c26c8381075a156c178836506d1156e1d684d9009652ac9b6422d9fae156c111822d1f9d13661d683810792067c27184d90dbe1b84a50872a920b0b5ca40451d89fa1472481c6db0f6523e61cc82b51f3d23d63b895bc849f093c5c048f3810a03e246fc62b2271236e2fc88be91af5514233812d0c565472467c57b2501232e09587128f63008400d87b091871b1c36080a09183195423348bf86e6493c1e140cd89e6187406693be9157535c4558e80892f4ecc24b4491848e124245ac247252612461539261092209da459c50f0e1d22c61c686f8915f1424275871302561c523fac11d0fe9128609a84a091571fcc3bf45d78c9e192405042738822175a137c26f04e60da2349c5a50d260282184c30d06124542450d0dd0616434a44ad2c926952226204847726024eaa058c25d016104ae2d4927b0bb604aa43ec373058a5b1241dc503107521c63b7885510dd03261f480c908a921be79a8dff013e21462f38f3090770ea4920923d1c421c14068862b1e79209624184f9093d208628984330c9211a21f1c597041e0f8a36ac6d527f61b3a40fc04f00b60fcc0bdc5870df9005e00b817a8ff7005c72447d3802e507a3d8c0171fc51e6600b93cc8f2b005cacf4793802e5b5a3c7c0172a251e2e00b96a68f0f005ca3f46d9802e5812328c0172cf9192e00b96828c77005cb064633802e192a301c0172b5116ee00b95c48b6f005c95845ad802e57422c8c0172b5503b600b80ec8b1f005c3284561802e4dc2299c01727c5137e00b93de89a3005c438420d802e0832262c0170c0512ce00b863a895b005ca7f43ed802e53d21b3c01729e50d7600b944c860f005c9eb40db802e036a13cc0172781075e00b93208257005c09540a1802e1582015c017005500f602381d6805f00bc1f6803d01ea163a017c3ed014200f42d8800306ce0d7411c82a7005e09e42d884b3050e0c1a017c03d014200bc5c543ed814200f42d88003047200f4050802f17750ba627d84c484ab03dc0be40a1807a16c400180a1048216b4b7e41bd80920fb20dcd419064207ea020c041037230242f78c108373))) (q (ReplayFast.packedGroup 6 0x22943dd88cd0322226a0aac9a307960f344d38f211346269c24d88a5079a055425c8f4a82ab268c4d384ff079a26ac28f83cb07a20f34404880b0fee1fc424f8155092926ae7a5841b1c1522f60c888bc9353145407393e0934f13fc36e83d1079e50824d1c7bb114a0f441e6899d113622b443684f91d5e20243fb849f025a267e0738df2933b064446a4945914a279a3ddc3d1079e058c2808135128a1ff43a48785030a0d243dd49998e364a22452c19f114a26523fcc3d1079a1fe2438c83b10e1265e44882f293270af41e148a5833a2292427c3cb07a251ec34e884e931f1dbcadd48a58eca2292441c38b286521ce19788828ecb27341e583d1022e1d94ade47f990e61fe424f48d791ae03440c391710f061ac443595a312cb3b1cac1495d8bce49ba4abc5ef1bfd2556047928a928b0f441e68135093d24461c09314921b05dcb4681289203144ca9e42a9876607a4154835f1b490cce19982ca9197255c50548c3a48248f44a748b7857a274245ad3b1256522be3098719296521ce1e783d10f65216e1bf8e4090af181405044c3a8f6216c42f84c30fce147a408c32b065e336a3fdc4eb0df914a680b85288fdb34346e0869d1bcd1f4e024841d25791e761d994d08f2b030c2798611285e3f4c22c47678ece3bb2328c3b1070e13bc32842159fe208548a947938f8e1f9c3e0923d073a13ec43988be8f230eec934478781ca0aaa3a3c5ef117d1cee28393b68db31b6408a811915251b66533811719c51b46117895c803b007445a4687803a2552328c01d0fd9192e00e88ae8c77007445b4633803a232a272c01d09c9175e00e85d68c070074461412b803a04aa2f4c01d0bd116ce00e85b28b77007434340bb803a02ea292c01d0a49005e00e80168b6f00743e945ad803a1e522c8c01d0f25158600e93a88abb00743c34559803a24322abc01d0db1154e00e86508a97007432544df803a18ea26dc01d0c65131600e8602896700742dd44ad803a16da1fec01d0b590fb600e859081db007407643af803a15821b3c01d12210d7600e84de861f00742624307803a12ca13cc01d0e75080e00e84ac837700741f641b1803a0d9a0d7c01d06b906b600e830681b7007406d41ab803a09e20c6c01d1021028600e80a080570074015418b84de0752077c79d04b252fa011c5e729cd00762a9854b035a00740d58557040a03bc2e7867b003a06bc0d58339066e264c4b29239004503be00e81ad035603bc107821b221d0446107821b1f9903be3a3801d8406251426d8111120200742ac8553035e15740d881a102ce03bc1d783fd03760e444178857076a062c0c686570da20c3a1fec945131e1fea1d7c4db128a06841d783fd0e650ebe0b384db120200740d781b103760ebc41743fd920200740d681ab047208dc33d8790840724040d681ab07fa080a4a2c901003a06bc0d5881a89b7240400e84db0376251226dc19f09b6264a4c7c901035e007492d81ad03560ff2088c901003a094c088498d874e4922496d61d1c9d080e0d781ab0406008a26dc19d12590d6e1ad84db0e29252604989489317030caa34987841245ba4c1c6432a5125f691e92410a0625f40c2498187124fea4bfc12d2be525f69f68ef492ef4f9ca64870e92e701d4023858912110c5e18b831106d100360318093001925c616e94c692df102c97f496b8d2e52524b3c3932da91bd62bd85790de9257e009800f02a12576023945a92b70e6c6fc4957943a51ec509495582d20d741b24953a75e3d7202fc05f01ad22d61d98247054e07d436f8391116a0d740b49662916b0e4436f83b3048e0d9495c88b492970dc496745298a5240e24a3c61126e909be001826e819313c4064494382ce5552209c40f082511761d9845c9277000c86a44cf8e32133a349c1b10d2508361dd820c8f63004c3d8492b87564ada02cc41f00b106fe2bb81be807b15fc01e43a386aa0e8a488c6df2a61243636f965091ff05a487e48e9ad6e5aba3cac5b70f290d861b0910a8ca30edc32848e58af249aa00ac0152c6d00e601c8fa2847b15e411e48e1872256d22c8c3b70b21232e28788c30e2522de28788af870e0ec43f648a385be1a523f6c71d11961fb2442c50d2c451d4e38c95248bd31c6c45741bb8722250a0c4c0c52a6d044647085590aa606b40d781b1035606ec08883832dea09dc2f3802d0bd20624309882f0cae0f144a580f3070b0e14843828722e506261c181af035609dc06081888bd306bc0d886e107620da20c4c9f5035e06ac1c18277013e5bd42f38e391145044647081af03560444b7a923907220e3c3fd4111837623840d781ab031204441a682770bd203dc44282bd05721d4c47f4885928e0b143a988e48bd306bc0d58277013e179c30981af0356206c4518e3913e904462f3802d035e06c441785e9022120be36f9686822306ac0d7881b02220e243fd45e98c2606ac0d7881b13ea184c49541898bce06ec47085e9013e06244cc8e39018222120c4c93b0c26263415d80f7031117a62f388e1035e06ac13b8391071e0e244cc8885116e255a0ddc5e911c206b40d781ab13260e0c48881ba8bd323840d581af103617a419c88e88bd306ac0d7881b078206c43a9808f005e243441785e907221fea474c335121a23a2488c0f304ed206e1c7881a91c3007447080230672) (q (ReplayFast.packedGroup 6 0x3fd243dc50f10f5002e279838f098a193c4b389a300160d9a236c50f29c211b436086c70866268c2c849e98b1e1342408c9e91022349a4f9c9b7169927c64ed922093d320444f449ef8292050401549ed838248e24f4c3351995279e1978d4e93bf0cbc64149dd850227524edccdb1afa1a746b349d7873a3b7440449d585ae0c9a228c6cd0d8a11424e9c24704ed274622a8e3308b127362e184209367403c20989b323610e5e1d383968407051410181d70139272e24484b491ef133424488f693930cbc19a8cce8987046426149c7a592271a13fc24b04fd1a562438694938f12d435888289387121c9a549c1866a346a417c2dd105d26fe6d88d9107b637224dec335163126e678489670c261cc24dbc69d163126d67ae8d049363157c9148300935f070492d827b0de2510a094c01b001e04a24d6cfa5101126ae1d481f112f904060b28247121a040441749a7a4ba5bda348c36f259d123634881070919268e30c8607014126761bb8172933722441e14985930a34124cacaaf0166290a4c2c69d1b711cfe39f854092f70eec4ac49698a4249d440149658ee248ea4a6c7ad1b75251619a8d04908315b43ffc6a110821ef235fc6e32571003635f87ff0f790016002800c8633001418c4743800a1d0a39ac0050e69150600285408f7b00143de4737800a1cda39fc0050e7d248e1978d3e923b0cbc69e48d59e62501c95148cd822a045c67a48c9874204cc462c1171ce122f61db871f2a5522ee8fe96b723790546a5587d702a122e662988051b3d1b569ee86d4915b0de4a5448a99a063d7455748a5955e227e978877111273bb46db48878fce148a441c0d113051246930827709220b7c13746e9a886157c34b81772cfe1ba243ac12d0d62222c6374873826634fa436d1ad1011216e1c885e8909f18749df484d8712070416b8922908b17f417e47fd873a0af491a8f7880470ba401191688ff30af41cc92d08cfb23f430995a70d4612b42d685bf0cf91f8e1bf885b2e06197cac9479780c6034c3b89245006f00141bf8ee902e64c2c07e803726ad1e4e16b8da48ecb1dbc42a8bb11bfd1d763c995de8eb71ac44454703929a3c022eec3591f490f463be88671dea58b41a4c6b1025a222a0f2c3ab03c9001600283490eca26521e7c76f1012215479a954d0a410f361db86cb06810d260ca88d5000a251427e83cd079e21b428f86db0692202440596b324821dc409683d1133604d47ae92d513b625a44bd85b58d96222a29fc57d0bad0f3e1e6894509fa0f3c0028161112628021e6c945079a0d0c43643cd928a13f428f880b0ee20f340bf83cf000a05b445281a10e3a14fa1e6c945079a3d9c436453fab76274a1e8c17f000a05b445289a4879f251427d800507a20f3c36e8161284114ee32486328a6b027cb3544cf8e325a64a954367890e278a1adc6e10e2a0d6c1a6836709ce177493d44b987221b1c30181b10c32073c9ec44938c6e133a224c6cb04190f2e15e88be868f10b4ac143418a2621ca064c4f102ca10b428693bd0192139c06f80e3091200aa0aac38f018205f209dc5110406063a066c7050e0618ac358896480171c24095400582aa12e443a8945000a066c00586dd10da22f41e883cb09f6147c40587f109261a5c36e85b50216213c436832f032222e444188ba801726141e883cf0dba13eca1083410a3e202c92286eb068e5b4c29f853b0a6a0cd419788450d41001643a89450dba0554002888710da2322002c4b903360012004c69710b9001643a89450972001427d86dd0ffa1fe2002c875128a13ec25c8155113e042c45480050b6a064446280c3073a1434066842d2cd624744e387971cad001608584fb0dba0f2c1e883cf000a002428d880910161ee43f184490bce259c7898f26800b042c27d8005001316d44d8400588de13ec36e87fd0a7e002c00480050a76147c414880d065e0ce43b686bf109a1d743ad808302760572454c89f021621d44a284fb0b6a261244fc4b9113e21d44a284b909f61b741e583d1079a0f3c3dd8f212841227e1c9889c8b6b0f2c1e885b50a3d21d643a894490f71b2c25a4875897221d443d89f713fa13cc31d8995139a064446a839b09fa0f2c1e896b30a3e202c3f881570929226e1db95d4912f18f426c488d8d960edc16b812d0641221e0c884b890f705544eb4875928a21ec4ce48738e261c5c321873290db0f441e7816309fa508225cc8a5113621cc27d86dd07a20f3c43684b9032a221a436c8a5113621cc27d89a3134e21b225cc4b910d921ce452889b07a20f341e788ad135621b40b184fd10e6221c43a88a90e3a3d9ca104875914a226c4d5887b10d921ce452889b115a26ac4368155112e21d444f887b11521c64957887290f713f44664875915a229444d888d0a4620543a789ab10da229444d82f310ea0e6c27e947310f60af41e183430ff922364d5886d02aa225c452889b08e622349de80d12ac526ae0ca8887134f055444b80e71d4e21ca4d1c6dd0ff923664068522919b058c449c3cf07a21b6ca1047fd87a20f3c25cc163284105560aa88930322055425c813511891fe60c888d8897312e40aa88930ff2064446247f9879a0f4427c849f0ffa1e140b1818506921fe240fc5130ca1192e289864a8f770e4c279881f1132014c78983f30b06259a0aac1550973) (ReplayFast.packedGroup 6 0x2c2908809248206140968eb3066a320c44d8c748017293c288800b09fa148440492411d6622dcb4a864308d922de29088150e9e146439992af1a9a0fdc6a7446d81a2119a005ca4f0a2213f4290880924823acc005846d0e324abc641446d8016293c288839b09fa148440492411d660614096969501a211b4641400b8406146426c8a4f0a2213f429088150e9e39941cd8335101249047598185025a002c61186cb076e520c609400b8a22293cb4a839b09fa148419a880924823acc0c2812d01a2002c236cdfb255d002e6a688b714fa332c005846c8a23080c5a182030a222c12443d30b110e217a288ca4f040614447418aed0ce22da2741c33916d22b5c46d85229c6f172c047842891b70dcc40592452ce21baca5689bc8ce30e6446d4511949e080c28886710f8b146426cc64309261c6428788b309b25a72338c50f1cf654fc3158b6515da39943e28e368a23293c28782030a320e442888e7b2a7e148c407874b06720cd43388ad5162e0b5c0e084c505f919c619c862b057a19c44de8ad70bce07042628e449cf70cbc5934e779012490496a8d269ceb080c59a4a4f949e3242720c4fd0a42202c3b8880924821a64add80a7067a27dc0c2812f0009293e1018a4f166a0e94aa892af13ee5acc2acc0d1025a37ea26cc4d9069a15640d04a4f84062cd44098d2688db13cc2364511915e0682178cac118ce20146d942038a22039c10182f101ce0d067538e4a8407080c0738df3077a14641a084a9055a1ccc7204511840614446498191149e1d9c6454e6fa0fa459c14391908a23039c2888d7f074e39b6abc91389c83390484042ad8c863b02101c0e71d4e080c15682f11c970cbc6a842f1aaf2564a101c20301ce3a9c4ef82ac84070ab4a5a80e703223a9c10182f089730cbc61142f185e2291473288870f8d0bc673681171b3223e4626420381ce3a9c6f98191077a52d472582031cde042c25c82f106720692737ce6d06720bc45194e6d873224e415e8e50855b0ab46484e4989ba560a71fc6df0e6252cc78485810c4615542ef9254855b06441568e6b0a450ab60738ea7102214440738ea703220e445458e490c26148c405880d0ee21db4156812d028a38c471f42ad81ce50341ac827d013e03dc156810b02dd30167a38f5d1809144629181910a2239ae40587712d852366b968a768a230ef428880e71be63a9c9e3881101ce37cc0968ea7032239ac3b688d88973392c1de80e70406073441092e9060212e43788e5c9cd72a2c71fce3f1a4d0bc604482f091b70ad446d4e67871225925cac3711eba2e52732c3991cbf0ad4aff4e5bab7a313a72cd2772b793956ade8f5d18d939461978d4c9c9f56f46524a3d947a2a32725c3bd017a02d4079813a9c9335dc42c8d7e9c8f0e3435286f69c87045c6694e419cba03446f984a9240938fe6b3811702ba0cc403f9437175d38de2f98e369c7706bc13e4e37856e19c271ac3a518f538ce2ae8898809b0764028804d113138c694b863f08cd2596922896488a30e0c16b89112a12075c0a48451290538be02380450abe559a5fcc37f2951085610a822717f138b6ab484b492cb4d044b24e2b8c5a20b2671c5a919c5389e26092049c13143c704823e93fb1434a9f96b50bad08aea09822a906f02844d189fc84571434233884b2592338a108c22b042245ba31bc6370c650e161c288369c4b346c0148ac09c4705648084e1f8bb6168c33a86569c3b2e6c7ae8a328c670ec4319453b876214ea70dd4ef0ded3866365892a8b3f1b842cf4e1597da28cc7768bd28407503409f813b086a080a709c5792cad3846265937c9c1f143ca9f4e0d8afa4bca6fdd41310f637ea701c67b0b82380c13e4e0b84920272704d58515c90bc600882f1269d38164658f35133a2c6a701c35f04960c8436280a093871434a9f86cb1386175a451c48711450bc6178813a9c035c0412042f1a6560bc243dc50d1096119c96484b510f61b346714dfb8a1a119c9649379096937de32f91fe92e305044b84df5a52e2b926f1c50d08ce119476384331bc5228e36288a295cb08fc57282369bcb353c7628b689bc716a498f44b18962121c9924987acc209f2107d6e7044e083a111c5811b05085e4c382170446443a4c3c987228d36de3bd8dfe8cc7150ca07465b8cc6196a29bc3ad048e0e0c9378bd50a6e187a331c669240e198c90646698cbe19a49044da582d24aa26c1d01d04f52f2e0e0944324b507eea4d93e703f65324aa54afd97962bf2687d4072541083e1078fe099c7540c32b4c458b46119a5fcc20f1fcd2fc60ad90bc97ab09f42c2827697a3138cac14bcb960e130c5794bc78282075c18b4bc598ea329408e8a5c9783193c26c46c1a252397436085d6977f11cc42c47db8fb6147a076ca0101d9163e28786070c32163c30192c4977b13349874bb98a1a190c9db4bb187124cc2474c5a50851161e1f5858711d12e9e30188b2974313bc2c84b9f8d960c8a5cad5bb19fd11262878448972704545794b819a36372cb278ac095cb15fc2e64ac78b8e19fa549cb0d165a130c59b4a47a48248f47109523298128a602492d2940305a4b0049ff8852108c2be83f293fb092c13e453fab06108c29f84288b770d7c2dd49fb84fa09ec02881d693f3190cafb49f789fa38ba4fad2c909690fc68e2915707e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1dc41e0893f05da161c0e091bd01ae46241ed82c714aa3cd465342ed95fa297443c851d1c8231b204bc00b0a32130404d872b005e189404b8629024e18948fe9201216e0bb4020409789824b2c1d8850f1ed60c4c07980f700322084704881d012e2442156c0291e8e2fca04dc00b1096026c156893508de32646c98725070e14641d391690c561a0c260919d190e0a2c14494250b8242048b680e3252d2b3628c8e26926b002c425809b0a322b3243cc879005224d2566c7251c4d24fe57c8c9714a224fc72041d1835e268c13e827b0496075c0e880a09067287c0148b1c8cfb2a047a38c2686934cd49ea42038a46202491e924114b62c0c1e680292c5a3bd41a48c72819b16fc341409b80160ab4425809b0cfa066c10184fb0a3e202440587010ee203341d38c78819b13ec28f880b0ee2202491e87250a1a45a4066862b08ce57dc91686832c0616fc566841f138e1ebc4198e1c8407330439282028cfb1c941c388fd0c2619f434285cb2c820d641e44e838e02202263ccadd1e8e282246fc3a711be31e24bfcaf11e8e287a380d23d24821434380962d1dea13744bf484b8016212c74184fb032a14844048e4512a22c12741c47309f6065428f88091c8a2d92731caeb1e8e28624a8c85916c9212e00582ad12a238d40cd819515f60654101c38716d60e94101951f01a2212a4a8c2ad12a238d62398dee92a3002c0cd800b032a0ab471a8b0912a229847208ca89c6b0ab4005819516d60e942ac49e38362278a643d19d05160a248408acd22d931e6909919105120a2c341916720fa172c5664afb93f229840bc802918f12b1e8ff9189051641e24fccc871d8a2c2231fd18f22ca0a1c83d43cd96063b1464042ad9092002a04dc1950017002c1568db30c7e026c00589f916850ab604d800b055a14641e68510828f055c0a3418b8b0a062a005c437001518de39086368cd319ac33449738c1e2b1a29dc53b29710cce1e0833292230eac488422f845e25ca188c3112cb5272e1238e6281d70ecc07543198ada0c622d9c3890b65225620594748ac7081c2b144d98c5a45a2156c00b0c7e146415684d9168632744fa8db2855b18fc005809b13960e4c2798895055a2d0a4e5c63f280922561cc839b15f518fe04d800b01ce3a9c288c32f1a610ab62ac82028457119c11585a91129002e005846f013614641568e350a222cec64c8e830c7e36441b9832f1a5a0f343398d928c7f2cec28c84d913ea364a288ce35055a026c2888e8313963a1c4fc8df1198219c46338339066a2fbc31f8d1a9d0f3a0c4e58b6b160a2da43388aed1da222de19c88b69d070e641cd8b049397190c23380d12a3e554473d451181360ab428c8e3509b2144427e89f919823a0c560851f1d8a20546a8874f139639946334e83866a23e468d8c67067219f45f7882d811e0482288c51909b22dac582882d14363b4440a874f1cca26f42888aec905b2dac4168b4c9ceb0e641ce839b1611272e28685190c2626e428880c104f62264952858900a21ab499786c5139538d6156800b08e6026c71a8b651cb227e46f74e599d8a35342ac92ae9c6b0e641cd8b02868303cc71942ad813638d4156834092ab0cbc696434181ce25541a04e35801611cc04d80e71d4e3942549c33519f127e61ce8dfa92ab0e7407384670c5645a2416ce591da118fe2e589548c171c64249838d138e06c426686f70c1606ec30189e2872f0dcc011417d89fa4bc204dce831cea3a0c4168397001614641e6863f0c8627e42339583013603441cb8e351526536c1c5855d01e605f2741c191105b357c28c882d034139161d48e449c6b3b1471a951e905b002c46d82ad01ce119c3158d7f105a3242736c1151ce11b5e1bf86d7101527d61d38dfa8f8b14344fa4397872e39b43e28d7e8407547cb5980d1025a080a73acd7f1cdb2cd4724c3a91bf539162869241247a061c0c280d1025a119c964862b2aca12d26fdd51f149f15bc8b449c7871a06c437c43978f8a039c75384670c5635fc1cb91689383034443d48db88e635da3e2c9c10f8a236a2acd6b30ab2547a4e0d4b511b7002c31fcd7708e6357a101c50d08ce4b2409584b48017080c31f96950016564c2b7c62b08d9144628c80c11372184c2b7400b8a22002c66042038a22080c582489ba5b21a2479a8dff014e028c2f585f50e7d18fe64885118c7e080c28884fb0a42202440a92410e9e399419c889b11b65a54b1680d1025a14344e348db89f614845768b69116f236c56b489b8c7e144427d8521102a1d3c19c8e652b2618ac101889b116e11b4b4a48b7840613ec290880b0ee226f45768ad70c2650745a680c12b7a286a44dc4fb0a422024920885916ca5a54b1692d501a204b443d8d4c8a2318fc1cc800b04061464288872f16d613f429088092482061419c815917de4814808808f09811446101800b0c7e0e6444d8b6b09fa1484404881524821d3c96a81851cca0ce40968d511382319c2888bee91370e645b584fd2d2a1484404924125aa061409680d110f6354231fce75074a002c4fb80d11cda35fa31cc9b9018215be2b78898817713cc05d863f0c7216440d886771e1121eea09887a8177536c27981650dbe143472484e7086a38cc2ae89710175144630982d713da07041ac824b1c8a0c8436681b08017293c28884fd0736) (ReplayFast.packedGroup 6 0x570c6f841bf832a0e9c6fd8b6882ff05fc0ca819b037e1d84405851f09fa570c5b541bfab862b020bfc19b09f6147c4058761032a13ec28f88091c8a286a04bccbf10062ffa014cb6d10062bc2011c00b0336025c01480230136002c0ca8b03160e28241bf8886812f002c0cd80970052008c04d800b032a148c40592451bca05fc4ab8a1a82ff28643b38b4a812f00a4011800b032a05fc0cd800b032a00a401180970136148c40592450346203c3a5880b0ee2383c31586cb032a0e0444581bf029205040478e01044616c473182ed0cdd068e19d84f526162d920bfc95116d5018e6398f5d14b500a601484fd0a42202c92288092482008c04d800b00c6066c077c78d09fa05fc96a83cd12ae2932031c02909fa148440592450046025c04d800b00c6143c70792af01de04b40a4814104da0344a098465086a00ac04580f903360f1c0d7940b27f60b1a077c6cb1116066c16340638a321cac660819b02f2080a014c00b012e008c03180290a1e13f4290880924820e940c2812d13ee034441084672592156432784b50c6639bc0fe85c9265a5c04af7406389fa14844049241074a061409689c113ed00a627e8521101249041d28185025a27dc068887b0a1a119c9648e2c8047025c04d800b004600a42dd40238016066c005809b012e00a4011806307020654ae68b6a80c700a4291880b248a0654419846d0a39008e2918809247a002c04d8097005213ec1d388df0e0a18ac107819b032a13ec2918809247a0e9c382862b1cd21ac446f802900c605240a087b509f6148c404923d0e0a18ac734880b248a1dc424d851d067618a44658e0508ce342c27a8dff01be03d44218023088e58ac2e5948b07e1018e2869050805303bc0148cc103361c849578062805303bc42584fd0a42202491e8ef50d624904b16812d1c4203441d480ef1016222c0cd877114ba00a41bf8f35055a342c011809f007a03e2077c3a513ee0344077850f0e423b0c31b8e6f255e17144bb88e50d0903be14981a3062203ba0d1c19b09fa14844049241074a06140968e2502f220b40d1420389fa1484405924502fe080c31f802914bd18fe4ab88ad1495018e31f8381032a1e3403195cd15f518fe363863f0b751b1e0cd8a5d08da0ab231fc17f0d8e27e2307c60f2789147619d880315d911b61c195cc81df0e944fb80d12d9611b473794351c45025e56680ef0016025c04d88790a3a16ee0ca8b048a3b002c0cd800b0136025c077851d10f216ec0ca83810a46202c3b88721103916ee3908e248a3b21e41d391690c56083e28e819b041d147609094db01ea38c431f420f841e065419d420f874e45a43158a350d62148c40592450ee2200c0ca83c70a3a13d4576869705d2008ca6d85e7041e25cc2e085ad252e0b8434a85bb0c7d083e70e81fb0c7e03d410748798e4205fc18889f90622212e3c6819b00c7148c40492412c5a388403183a922d25b4c2cb880b248a1dc4762812f126e226c52646c783361b1a3c6cec519091b1e2918809248258b47108063075245a4b698597101649143b88a5d10f204bc44d80288623148c40587210622066c1e38e250d8e3b146a946c78d8e1dc44b28ec50cf91b1e7628a8086230e9452789f681df002c0cd878d0a46202c3b8800b032a025c390809b01de0c443638381103a1ed61d391690c56048407a84668d8f148c4059245032a1c8419d880315da2dac0ca84f5070628d41d391690d6218aca6d80230cf6261ca8884a489eb0dfc27a431181de1e3400580970e425b2c09681a31c4a0a4e741852283470eac16b9599037201d409040ef8f1a148c4059245001606541d580970e42026c07787b50676200c28e869715da0e0c5b5802f146a0e9c8b486b10d8e05240a08687035e0a4c1888bc70d2a542404481c303460902149c4a504fa19ec14980f5047d1b1e190832306be0b7416f81f103de1b1a3dac771032a1c841c087b5103b25fc50f896516d91ed61d58a35074e45a4358862b1256520c0f781410a1a048404480f5273600aa077c00b012e1e34b65812d01de1c84712800b078e026c04b878d2d9604b407783a513ee148c4048163247a1f9c40583ab0dba53047d2897d0c560a3c16682dd05be07c40f7834b0f6a25cc18781af1c0619fa3dad2450ee21ed455f880306f228e23dacf4706fe0ddc60a40ef840a0eac32c83c10a320e0416b959902421b4407b80d705f60bf42609497209e462407791bc8f1b002c0ca80970e4233045828523101248f400583ab0a320ea477a8fa512fa1ac418894fa805300a463b46c7861e38ea156c52310161dc415640978a32130404b92048c7f18fc149c29320d20a2483240978016066c04b41bf876206fa2cfc5ab2915161e56c8a0512ae2b5228ed2d90dd613d61bc8a0a844707040d7941d04462f2a19dcb1b00522872176c5ef0be62bba163ca5d005231dc4ab8c72812f026c0058195012e175428c84c10a46202c3b891fb231208a470a41c587621b2c70781bf9c32520c327948a812f025c00585190982026c27a872b07620f041638f6b05da1c243278ec70b3e121c2eb81bf038a18a406b920105d63464538876719f506fe129820505c6161c0e091bd01ae06fc3c687b5047a0cecaf742ed8a1e383c38b94db158e1b1c07a8df4858f025c00582050a32130404d85231016)) (q (ReplayFast.packedGroup 6 0xc2643d88871d5e202440592410ee218847ae8b3506122c62443c51916ae32bc6b7872502f226d43b788c32d3d002600580090e5f22b436bca5d156221e450d400980160024443872f09f61b5c2908809247a236c17381951a4d236e0ca8d6e910f5c74443887b90f62daa443c88711733abc4049241247a0b9c3108b26910f34fc5ab8ddb25aa490417840098016002445c88ad110d232e6ef880518ad22e64198eaf10161dc47a383cf2d861f6463248339172376a004c833001222b60ca8a8a80130024397c1951afd002627d86d70a421cbc405833d074e1dc49228171197e32447ae92d90216002463a46d7832a35f436b851e8e5f13ec1da81670a32148489c880b0c561dc47ae81950e5e35f466d8d0b05ae09bc3404833801620cc443c887156a298443c8a1e910f286c1d48979156120ce005971d1066221c5b5489b92ca202a443c00b2e3a20cc43dccc11bba21e61d28978908f25946ef48339066211c7578b56908f202c3b88f5d16d2399c58c4833875225e497887658ee226d47338dda86331f043b295fe84031a2418c88468017002c0c88832828f13f41cd851f028e5aca005c00b040221e443d80e51d4e14462888d5e90f7501443cc19510670804419800b0aa236ca419c2011c922d0a416ca111eba2c3a1a2ca9f1eba33c2011c0231481083e2f982c306890806100820f0016080e07288c08403080c107800b07720394aed8145027e06440ca8ea7105a080441984731ca10806005820f0772039475381952bb604fc0a28200905b080446d882c8403091c0d7820124b62042425cc1b2b7a28ea421c08f01f120ce25c8e4b09f6148440587711e8e0cbc53e482d9afe2504b61434586de3e7c1a2817e8c831904b07480f87664c52066c6410199124658b8e5715bd083e407820f092239ea40ec2471035083e1078491001620b423985e5103920b600581fd16c9207629086c789f62daa268c0eb15b10c3e1d98165071e091c060926117aa1afc18783072a1d083e407880b248a1244363820f0016146440e878d09a226f2410c39d16d52076b45838f018249842f3967116d1203e1078491166913461c984f30766059416b8369273e13442c881bb090e1b144f144d185ae0ecc366831e892313f428f82030d8e124427e880924824b546a688150e9e083c40782f31846202c92284fd1012490496a8d4d1456002c28c838f048e030440d92610006353c279881109a256cc4dc480f892213f4404924125aa083c69347b583d60aaa382c4fd1ced124624883cc8ddf0afc5cc44918a32002c10786c704061c143c684fd07362024920818701a2124440592450a321ccc95791ad0ddd12461d98165071e091c060849125251c163638705041e080c3da40a984ce02a400247b5801614643c6c3b302ca03a42f2801d1c7d1d2e27994b308f6271a080c3930dbe0ecc0b280c10fae040444c47058406083c28c8733255e0f3440487011afd0da636f816507260ecc16b8369049a4e7c0fb81f503621574a1946ef9be2200c63346c7841e5012357ca3b100629fa2c7cf4718c1154632a855089a30e441dd82472956163c269802d06ca179c05e92390dfa13440e786a309b5163e1dd82470b1e517c91c80bd039e27a2354c80b0ee22bb47a38a1a8cdf0dbc503463f9e8e396c619463781d25372319c2cb0b8b0cdc357420f8336083a2accf5d1e8e305228ec809101649043b892d50cf90f3e7ae8f471825083e107800b04060f3c50d851d16d258bc5b5451d89f6156428e85bb96ca2c9c23980650c5647522acc4fb0a6f0fc428ecb650e062bb2236cb670e062bba1f8c43516d10f3e101820f079e0fc42368abf15b62b02236cabd14fa11cc40943f1879e13f400583cd1012490496a91ad14f90f3e101820f00160f3c1f8846d0a3a3d1c7628c2288db13f42368adb18ce1c0c6f7446d89fa31943818dec87e3002c1f8846d0a6e04cc2298473109237ba29bc8491aa1147627e876f0ee2490440592d51e023532236c00b28e637c21f8c3f1086b03a400e43f18bca37c21e7c4fd075a0a0c1e688091016490491e96770ee24b54b168ef5048e3d747a3812d0d620f3c4458c21121e11cc7208c1a879f304448584731c82302a1e6c4fd0a3d0e86392964886233d747a38ade86131c940bc42f186fe0f3a176cf5d1e8e305a156c133074239b2149c809101649043b892d51eba333a136c4c31425083e0058203041e51cc1368abd14361aa4522426d900a09ac27e8aec841f080c005820f05e213ec1358abd06122912135c80506fe52a4630420f8dce03a429b809f041e2b0455e8a1b08e6238a107ce390bde2d945528dee8407002c0fec0e90c8e119a0dfc3ad048e53520bfcf470156578a01bc37d0bf21b6c7a380ab0ede1dd437787b70f4209aa011cf5d1811002e0118c9d001606540118b43004606fc6d68ec5006e002c011817f1b664a0c9578d30806f13f428f880b2d96576406a80d3248a1dc4059800b004626ec01b819b153d06fe0118c9d0016570c0118db302ff002c011819513ea2d0a04dcc6b1eba294a011c00b02fe008c04d8195160a32fc0be8761033629720bfc17f0046002c0df819508e638d45b283a508e639620dfc17f004611cc04d800b032a066c6f683a709f611cc28f880b0ec237ec50c417f8046026c005817f037e) (q (ReplayFast.packedGroup 6 0xace27d8101065e3502080c3732952394203dc0a900120c3c005810108720acc060807b072d0ace2dd8ed1101649143b8839d22d218ac21c82d7071217d419c8587038259e417d82b314bd161e2c38219171917d67688809247a21dc6f645bb9da2202c92284fb06e652a417495410672179c34b970f1c7a28c2080c101018201ec6eb847310b20ce46588bdf0667091c22e407b9da2202c92288290d6201ea080c33902010c3e054800900160c3c19988290d7a10e42dd8ed11016491419c8d4f0182550434b8bcb03222b2a2ddc3391da2202c41486bd0ace29fc1f88d368acf49141b995410dda1a5c2f38e3d2e1e2892199c30f1da2202c92288290d6210e419980c100f60e5a248c191160d0e5e0c88b6880f70e241b995410dda1a5c2f394330f6209f44fd8359094a01eca4143339da2202c3b8833906660e2455f8bed06e248c40b981c10216027cac0433385ae3b44405924510521ac41c4839d06e6550437686970bce3d64b1a82fd2e1e28140b383b5251a0e5c49d92b6861f248c1998339061e0406080880b1da10c3e1878cae86670ce4768880b248a040406083330382496c3748dda86670e745ef8373032219cc5684101a48a1dc416b83890202070417e82fb0d2e042caa09231156504061c48bdf12ca28b2054c0090016159c19a89451da220543a788290d7a10e41ce80a9020212440c8833306de0dc451c43339da2202c3b8839d22d218ac41486b109f64b3c19c833305863d1c53743339822300c5b7847310b21e745f9410190521af421c833303222c5c585847310b204045794333873a45a431588290d7a0ce41998a6314de288cb3c847310b2292a199c39d067220a435e91690c563b44405877108720fc4918833304322a4c5df8e5486672c5c5858ac908e62164b3c8b92815320a435e84391da2202c3b88ccb163202a41e7819114e102a658c83b51da2202c3b888290d620e4430985bb14e20dc40b98333013e02a22b3c0090016251419a84390ace16ee0c88b1885df069c0d482ef10fd159e7688335101620a435c86b309f629c468c896306e20fc43b08e9305d217ac2fa87fe8a6f0cd4681451d8d6203aa28dc49506862a4221ec88b1256105c03d93372c210fc63f887710906045c34c94fd074310f424a40a984fa09ec1af82490386155c190406597f63d1c52b400980ca00240cd8d7e80130194004800b074202a40c884fb07e211cc27a84390a362c7caca880889eb2cbc4098d2081530e840328009001606441f880290151099e1608266815311cc27d8b2f13120ea49638f0110b227dc89c86b11012202c64680d10c5649043cf929d2c5a30ac096812f0be659a45d482c128c602a466a43f1966610e46b643a183360192149c803196101960048065052635ec239800b0a321cc4173c4bb24090a4e0058ac1032a5c7428f880b0ee20b9c1d0829300f214744bf429390161dc47ae829316390e860ca887a85cf5c74173851f10161dc47ae8f47248a0e84141853712ae13d41f8897f12f20cf4add8c4e87e3147c4049241003a159c1f845379a2e01e463143a1ae3a0b9c28f880b0ee20e845848979067a56ec65443a190f22daa173d71d1bb22ad478087031016315c3b88f5d1a1201e443d40658012002c28c84fb074206840b380650a3e2024405923d0ee24914173853711b229dc6928f5d08e621644ab8cc518f634a41dc80e5048e503436f81508a6f2a2c27d851f101649143b88f471eba14dc07285bb12ae5b0c00e8d7c8b7733646178389003a20e46bc45379aee11cc42c8c9080cb13ec6b68a8708e63c0442c8703101632346159245077203944ab92931ae218ac00e80651a410e8627d8195074210e428f8809101648f43b882e70a6e1cbc5928f4708e6216457085bb15e914de21c8a1b09f6147c405924508722d944ab853708722d94239885916090e860ca84fb07422abc50a84731e0221644048a5724824b548d68a788743065427d88ad032a13ec43a88b91e021c0c405886d15ce1dc403c83a09173065427d8b55110f21b428f487589f6221c2398f0110b220244058aff24821dc4963962d1eba21d2443cb55195a13ec28f96cb146a202c09686b10ee2222c4544151a94e054227acd1d198601e4634445389ea4c2a178c88702664b54229924108e6375c1788aae915b2d5c28f8809247a0ea4762951f298234f453c80d10c5611cc42c870318fa4ca460e48879a8234f45fc8a788fb3375c557880518a10e867ae8b1286830b9c593431181c60bb604380f8801300240c8800b0012066c6b780291afd06fe4078369049a0aac0708340805310e459a40098012002c0148a8b032a2b04b8e81bf156210e428f8a071016491440183a1143900a6004800b00520bb4a78851f10161dc47ae80e50772059cb6182472526336c912838927ba0c1a176c1950053002428c81a100165c744438eaf06220e8440587711e8e49140df802905da31a43ec851c86233abc40587711e8e202491e843905ce06fc570831105ae0e040bc8ef10e4a2bba443c00b110e0e861c383a0910f06fc419472f88720b9c5064439875225e2004c00b00121cba184c725070e5092004c00b00120c240ca94f10a3e202c3f885191ade32446bf83a722d212ec6b3862b01ce2b1c2418117087253f2184c30910f622e469f8ec516ad) (ReplayFast.packedGroup 6 0x52d41cbcd6d08e63c0419dc5f3089503be28c80ef03410ace15984f90a3e202c3b89245180a28f2159ca87185620146b840ef80c60024ae182b30e3a4a24004800b01de0cec36b434b843a451219dc4f90a3e202c3f8877110123d1c16a8f5d18150ace00580092b8603bc27c851f101649143b882b312f20cf419d8abd29522afa19dc5591eba01046ff40ef81de1c7409382930a320d2a149c8cd14d6046455140ef872e1f6427e8f0110161dc492280ef12ae26520a8ca0710062872077c5591565018e149806301de05440c8800b00120cec21d84f90a3e1c1459a433b867613d41fa8ec516690546149806301de0024a0283bd02ce1b840058523048e03940a88df28a47002c004940507124cac2ab81c10a46267a2abcd2706622eba291d56b046d146e38c88fd0926397489485a9036113d637083bb2956091c1c488c727ca037434381af11e21e2a21dc4f508e635b2077c19b032a0024a398009109210ec27c851f1016491422980ef1bca286c4ab8b6488a7570c004443b832a002400595c310920bc61788b55142a2d64239876716910fd663d8879163d0cee6908ec5165d0ace27c851f101649143b882b308e6114c19d40ef89f2147c40592451012490443c80ee872f2d5450a8b132c860e5a178c4fd05e10e5e2298b5885270024370851900c60b5c14980790fae250c0b281a08527018c00582930a4635bc27c851f10161fc40b282d7071200241db80c10322146c1cb88990216535c34b896704de0bf21cbc1910182146c1fa8397090613e4005851909761ccc7c39057120610ec9024397872e0022291c293001635bc27c851f10161fc43b888091ace0b5454543f185ae0edc1f8451b965a21e46454491a48a1dc4a08446f83821b841c4933904920edc16b81672a12073c0e683af0aae4e244ee8df287eb324c43c8b3687e33d640d886c903e24ada1cbc3b712b10a4e0cd80630526002400588490b3606541cb86d709f2147c40587f10ee220241c4896505aa2d3a1cbc4f90a3e202c4bc8879067a0e5c52f94a914b50e5e1c48965197d0a4e004800b033621240ca82930016202c3b28ab0843332b452b89571961018e03194730011018e0058063033608640c8830f99220b1e43c8b348433066c6b740638432018c27c851f10161dc40d188090fe20c3a0d1cf5d1515018e0ca84f90a3e202c92287710012002c4248397070657340318879034611cc58b406380c611cc16343979eba1b5a10cc0090016236c10c434b8976430a187ca6519a60b560b084832b761a6408b851a856728647ae8b1684330864149c51f09fa2d5a10cc80b0ee202a410c8b131eba285210cc4fd1092570c4548219050b2acc7ae8d0684332fe455840a9950e3d7466a406586de0db460b400981520194004800b1bba13e428f880924825c4c0c88b6a83bf0b5c0e082fb2bf63d620c7c0c10382496c2af82490aba02140f7943681530194004800b03be02a410c8eaf10161dc4197867c815301940548ac0802b1904b2580150aad02a603280090016077c05484f90a3e202c3b883c10c7d01be27c851f10164914aa086db102a1d3c3f3880907324ad40ad815700dd02a655a8c57028e232c47c8f4716b61b7c659877102ce0ed4072880b01520b5c1c69339273e093414284f7031e155c291846f08e6362c6ec808b0c8e04841b5913b138d0a16a768f4683bf077c7254219865e350a0efc1df1bba13e419c8ac10a3e202c3b882d7071248c408582fb03822fba0efc0a909f2147c4058771066a2e5453a406f8d4220f439b82d50e6a0d2c1fa81df050a01ba054c3351a1101ee0758ad680cb002403288290d7a10e403d80a904320a4c0c88b26852702a4004807b00ca086476888150e9e202c92288290d6210e41ce82931cca57fc40182bf05660c3c1d98369256d0c3e0c88b0485671244075819115b10a4e054800900f6019410c843903222bb210cced110161dc441486bd04320a4c7a38a7c85273b4440587711095086676888150e9e202c3b8839d10521ac410c8e652bfe3d1c15f8a3301d6297210cced1101629141f88c4c837f1cf43de406580f6002400589230152002400582b300ca08641c58165073a45a431582930dbe06fc65742939da2202c92288290d620e7414980eb072e57fc40182bf17bd0a4e1498bfa80cb0c3c159839d10523b44358880b0ee2019407585871486258451645879e8e0e5e19c8b76861f0864159c7c70fce3b4210cce6518a5040662a87db189501ee05480090016146403d8101124610e44148ed10d7a202491e82190566353419c8877071206440608af5159607044e942b389760aca10cc92310521af4768880b14fa0fc469a410180f61b7c05480090016086421c8ed1101248f4080830f02ca1f5c0c88b6510ee2c12187c2191da2202c404923d07820c3c43b86df0a321cc425d8f890fae29741f88ca4861f3b444058abd07e2371a080c00b0a3212ec08082b38f76184c06083128203184c768880b10521ac4080833914660fc45e9421984321b7c1ce8ed122d22024315923d05660ce41879679195d0c3e2d98b86856721dc6ea42198782146430988290d6218e4080833917b904060e0941d17623a1405e92db290501ee004800b061e01ec1ce84fb056610e441491690d7a18ac6a6810108e6216459482191909)))) (q (q (ReplayFast.packedGroup 6 0x8e0ca800b001209ac1658eaf1016491401182d700de0bbc5508a11016621e4520807914a50bbe16b83811d5e202c3b880091de22d144bc833d2b76366a037c3811d5e202c0378ef1153a2844390964910f2294a037cdaf168a1c84b248879193d008e005800904d60b2c757880b248a1dc44049241105a25e443c8f61067a026c068806f05de0bc47ae817319e6027c05986ed12ba008a178c009153d0bbe54f8f5d19dd0b2e6d08a9b0596065459f42cb89fa0b2a142c4fb0ede1dc43bc923d10162184a6096550a4109ae005800904d6368c1428eaf101249041778d612e2606445a342ef83360a12135c285001209ac21c819116850b9e2418eaf10161fc424a880d0eda20243fb8a350d621ae4a418541025a1f744128f6f02b90a160048a9f001600241428d9f1d5e202c3b882d5ab7a3662165c7db1b290a160048285032a357a142c26b001236cc21c8b4284d7002c0048d9e8407012c8cb41a3a5b60c0a031c76f00c61dca0a8c32b1a4104de09b8135163d031e24988eb0c2623f40a980c7075d01be49488c680c71fcc0b0845a801301bc0c8806f00c6002400581a302a2080c27c851f10122054920874f2e262bb47328339160a39ec0778ad68407080c6298b571baa0dbc23982c32845080e1c984f30e32190c267927b26921a2c0dd85a50d0505460b288af02a213e428f880924825c4c19c8ad7137a39ec1db822282a351cc5ab8dd5195e13f423987f9065e0db469f833902a1068e031820309f2147c404880b24824914b8981a32d15080e037806307820024005851904d60a1439992890406314a142c00b0012018c037826b18a6080c1dd8959128909ae0608ddb16ae0dcc27e832f295234fc6ea83b706ba2404321867f0d921b0c70985ac84332c0c1618adc8407376c3388cae834713e428f880924825c4c1658b6882a32f740c78d0480df054403780630012002c5228ab109f2147c404881524821d3cb898e651436080c52e415180c6054403780090016068c757880b0ee256f47a38c4c8347068ca5a8c531e8e02ac3ba87e51baa11cc19d87028347051c5ab415180de018c1e08009001614640a881a3156213e428f880b102a49143a7832f0d5e09ac14282191d7d09ae7328a44834705441de883309f23abc40587711e8e31941358959079d05460d18ab109f2147c404880b24824914b8981508347051c0d186a91d5d068e0a381a3100a2b9a142d6c9146d086628b820d0c8a03943c3831b1be501be0318009001601bc14284f9043211cc1738167077a509c16a8a5d284e13e428f880b0ee2393a16ac3390ff20cd4197837114fa29c41118a3284330a1427c851f10124904b8983c104322d940b383bd066a0ce41978be91a26088c6a64285a8e60a146578399057a2ac449c81171b710a161e082191ba9088e1c882d72a120fc210cc5190e3223f430984930722068428d8e5d1c361a2c05080c78af61a12037c0630012002c03780c7043213e428f880b0fe21dc440483c10a321ccc944822314be0b5465342239bda11cc3fc8371157d08666eb8ab328e632c41cc82bd1272045c6dd40c780160024031806f06e6031c27c94a90a3e202492097130432147c40592452ce2179caa08697065e0ce42b38e3d07ea2b5210cc4f90a3e202c40487f10ee20dcca54833514de0b5467c40c780160024031806f28e6031c10c8cad14ae11cc3b38ca08433039c6f994730432088c3e18771248a28ac4498aae84470e2419c83f7123a2f6c0a1813d0445031e03794730432146406382f105ae0e241e0873307da073c14287c3248a12445158aae850b0fdc6ea4219850a1f0c177821918de217c3a68f5d14ad0bbe1fb853680df01bc17784f90a3e20249209713061e24b44ac83b7065e2ca2187c30f066a29ca177c1a3125a029e19a8d0680df112c1e08519087651cc03780a3866a29c2037c4f90a3e202c92296710bd61fc43b888090db6058416a92312dee3d7405380a3021a10fc3d9848518ea13e428f880b248a59c4aa0856d065e1f9c1b986db07320bbc037444b878214644a2843b925a06821fac167130211bca214397865e3332187c4f90a3e202c3f8877110120b546e442e787825012165c4f90a3e20249209713116d0a163b89245115228ac14241a396b2051c55940c795fe051c52b40a98022003c0638e32812f034414c406380c6002400580a9012e068c165819109f239ac28f42cb877a30ac0c88a871e8e02ac3ba87710fca202c4ac83968347002404b81a3166a13e428f88090fee04d416592d70d62495c6b342cb90f232420d1c00b1ade025e0ca80090152018c00581a3012e066c38e84f90a3e202c3b885190b360b2c731847305cd0b2e28c81350e3a0acc25d90f885670e04a12814e812f066c004845309f2147c4059245101249041598f6101a2230443c84f90a3e202c922809685670544135846c834702a403180092b8600240d1871d07020ec4005851909763e2428983fd295e1c4c37b864f0c921b54311835f055f161417e41a38012002c0cd95c316ae1f6423984fd18a625a43818ab2815302a40c880090152066c0d1830f0b8a204407782ca834702a40cd800b1add03be07481e9055d02a60318009001603bc0ca80a909f2147c4058771180a068c53240a9856602a45438c2b0eea1dc405587e51016) (q (ReplayFast.packedGroup 6 0x1156a6791ad0ede0cdc5e18f47145d0a5e23984ef002216b41338de9052e049c4b884c519ee29b408b8454898b0a7422ac42d277a034406f80e301e603d4710802b08aa1e0c1f4886b0982530485b8665291d11ce00885ad059e13140938472898b33b46388a0314d911ce6d3829d08e60adc65b44738be64264378969b1b7e2ae214bc3a90dba0eac0b18cb7056e091431694c32a3a219c434812d026a1e9c68082972a42076c166831c802300446ba43fd826a5472165c0d1277909a6064889c84cf316c13382cb04d211cc38e850f0ca2066c1c683fd251214ec37b88e5098a12162428da6898b29ec1988a2e88e70b2c40f82cb04d2099c1d8871d071a144ca5c83fd0e26192437b93db0c450b2eb138269909209a2157c01b001e5b3a134c26900222cc413385370aae0abc6478d6b15120e94740877d0ee21eb46b24269802235742f98011055e2a24239837b1e8e280c3ba8c8f0f4203bc1348baa855f144c008826705ae0edc1c6816509e60abc32a80ef273e16dc352963a855f35941c6816527f60b5c36f8c8f056e0b2c70784c5099e0abc4b342cb9662323c1d282430a260edc6b58e8109421e0435887a70e2e0b2c32488ff2c8e05322e2c4ef0dbe1712133c26711de0362133c8ef0022099c27786df151217160b2839301862274289842d116a1152133c01104ce23bc6164267802217142f1826711de1772133c01104ce178e4778cd684cf23bc0b68d5d0be611cc7a38a030eea323c3d080ef04ce2eaa2eec32b1a45171655c85ad8022066c6ba4011802237822a0c0e70a81099607285ac802300441328da70b77039c2d6c5150d55167e07494410c5653046e24011802226922c3c38d0e21156628a85588acf37a4aab8cb68ab3059c21680e72592139a1b3c6a306cd155e1c6850f09de1b7c21685411402037c071852500564efc22a8ecb00a6181402a84cf0c0622cc38b86f12d7d150628786aa8a6f144c07496208677093c05043278ee21f0c72b42b19a8e4c6c6e842518c0a185c1d7401198b60044128819116be13cc1c981911a8a395c3e09241113a1b7c74082b1019250c4b168dd2856313cc1c9889d0dbe03241c981911a8a395c3e092411d0248f4061889d06de374c19d8ef5298258b471086b10c5604b406888e7056259a40fa8bd90aba0cdc680425184ca09440c88b4084a300441328dab073a0dbc1e0850305e60cbc3fe87c11a5e326c9208e810f1a3672008c01128dd0326061842d01922742008c3270a8217941c985370a821b2c28780c309e6059436f801127f64fcc273848704a100462a086cb1c1e143c1c9853701860edc27981650dbe004435f82519d96152a008c16527e6178c2738251002223da2a0c39b05e61ddc3e0453784ca369a291c6171741124e7cf8ab884cb378462d8265041e2ae4193c19116bd09961e096271bc2316c132832707821cc419a839b086e083c72b87c124823a04249878d1571124e1d98d01155a0e3416b8492864f0f043988335073610dc1938c5b06de083c72b87c124823a0419d850d0e022aeca5993b90e950cee19d8caa864f31c46078d1106de0c9a249c165273e1d2a132cde11226316c1c98165066a0e6c2f982c31cae1f043e192410f3e3a0468693fb048609940d98dd11c1e1314a21404d872613cca5b804c8677374c1938dce82a71c6444b860a8137124c38c809b02a61b2419d446f81c600aa134cdfd05821b7c133846f04d1148637889248a3718b415e91aa8a2f0d7c2ee4511849654ca27ac5d70e2d136e1db92b72906167c38b43bb848e0eec1c8801d01e60384263926117aa1afc4d184db03ee1e42272c1cf108a57d2267c649098a175c248c60306cd09261249492890b280c65b4473985a02ac54441a98736264a0d3c1a703521eda237ccd704860e3440740258c5a0092236c38d0bd1116e0e0925b179617f42af4453873a1dbc3b888c32a31112e1d78ee088771a8c0dd42638156098c7a343f5849606c21f8c3af0e2d0f3e25b842286db56e4b20435d872218642bd86fc868b0dc4193c5030ff90c3e12383b3105d0b560e081f1286e08e407b85a5094a496a037d17d207a110c8c84023862a14ca004c023001214440ca8009004634c47628b42804701bc0c8802280df0b54135800900162d0c6cf806f026a13f428f897910120e6c3fb8d5928a6495a037c06f24822024757409b8e32124c4e3854301350b560cd802285970edc38b9303064d01beb898c891d01008e13580090016008c03782cb153e367c757880b0ee20b541878d5e86771b0c1d781bb1c8d0c3e370838d26721c744478e5d0bc61b241d781b11c8e1614a2142cb80460024005830f059625146ad430f84d6002400585190e3a12ec09390c305e30bc4534811915310bc608a811719d501be011851900de0684135871d02f101be011826b0012002c0378a9b142229a419a8a830e3a21e49448a52813718f4272406f8012002c04d82f11d5e202440592410ee23d7403742f19ab6051c59f409b804609ac004800b0e3a367c757880b0ee220b443c928901350bbeae1826a8047002454f800b001209ac6cf8eaf00460bbc1878db110160bc44059245188e1f2c6d6430f85de008c496826a85e30b5c237838909210bbe00580091b3e0b2e757880b0ee20d12011c023280901be66897131059) (ReplayFast.packedGroup 6 0x324473a809916090c861619344813313f408f94990186147c27e8809102a490491e874f245e5c4c4698187025a0b4c06880990d621b3477a8cb28133520c191835903f2026216acc9105aa2c12187cb0505cf051c52e42d5873613f428f8979102a0b9c3a782d485cf202440a92410e9e234c917888d05a50b5665682f317f50b4e64082f317e90b461c695248573056c0ac908c85173f2c0ab8fc084c724cc28f42398a3213048ce4223874e45a43178a350d661a5c34d943302160b9a0f9c4832ab1075e27195ec83a31eb463441b78c560fba0d1c7191cba13bc44086110d161ab437a86848313031430a96eb0311059e15e82b917d1054e2dd8008824b1854aa940d38a061b741d2824506ea3d1c3b79241247a1edcb168e21059a0b4c168812d06421ac438386310c5e0a2c06940ffa74e3e92073c4f104d1036627880c8818f022c043802a815303fc989401181520654008953a815b02f49c74011815a031c00880a901b2589c0e0816707221b7c16b83b5267254247ac81b103e224bc25293d304710366ad381c103220e440a983bd11c244a407383ed0d821bcc2eb895f05b6068a063c011015202b4b13819102ce0ed411180c70e6102a600880ad015204940db80d92c4906de1c881c107920d5c82d83590d46496c0db89a2824b004405480d9015a58940cd8391038226bc4d880bd03a20b6409241d1935e07047ac86010d461a9412580a1036f03dcad09436815303640548ba282a7569c0e0839124f61bdc7268e850996134c35195090e2a1c4c2d480a0815300440568153034207040608899015252cc784811f1036181c0d881d7010a06da0a9c153034106de0f9943682a7004405680c1135d00e62ba803881b303644248b5f015a00441c88153033605e40db82d703a21a94378872504ce1b7c55c8263039a512c16a8be3196e0aec6f042d5875637846f48dc10a76045c6e88e7f12e21142131c3ab002209ec13180f70ede08b47d28be684c7004413d809f01ee1a641168bce83a30b5c42e963525b60494394888b003650620dbc2d705aa18041fa8f5882a71b7c00e87d701c21a1a06cc0d90341031e30980c713d903660568011031e54ea063c24b06b2184ca0e81c1017a2ec4a2192db036207c4acc40adacda06546869667002259b405683bb075a091c00e80e10d0e0e441878de90d7e07440fb956116bd02b623980112cda0e441d580ad0e4a0f22056d66d032a3434063966d033632dc5af8de11bd22ae405694c2818f0044b36871d018e0b3a05dc0e909be0aaa056d68110cd02ae0628e72802b0314427401198b6004400a8b8f2c4e004400a8b8f1aea0044056838d002a579c34b84ef0c221b7c05d819101562ae46e081531ba102ee0088015171e03640db80ad002202ec55c41b7836e0e7400880ad071a0054af3869704c62d7c6e08dd10563045c455426380220054308898b157106de00880ad071a00543a98de882a71eb408b957481574ce475380f301ca57e204dd2410a2e25f471081ef01a2149404cd3c90055018e5c781a0802b316c0568011002a065439281790336018c2b38b5e80c702b4008806302a637a2031c0ad002a0044392819b02f206545af8ab9090a4e8415840159aea589c0db8015013602b41c680110dbe064499c8da715723d1c05580631d4e03949ce80990bfe1a02031c7730fe61dbc0568dc1022e058436e838d0022374425d84ff0906535c03187b90d2e10ac37b8515294250a482741b7836e589a00ad6270136098c008819102ce02b41c686df05ae0ed499c8369196e03949cf824d002a54ea1b4c39d056a124c6d3426380221c646f4409b813635d20ddc8670efa253a04dd6270342026c0568011196e0da432383d28137026c0d08011015a3c24a5986a3037654ec12ac4f3071a07c42e08239047e39e412a409b802202b404d8d451cbe1f0c3b88557002202b404d8d451cbe1f0c3cf953b0f760ad412280ad05ae0dbc00882632a2e13048bc9189232a11046d34263871a54b20dbc011015a026c6f4417f81ba53e206ac34f0ab5034e122837502fe098c71085f7036e0354069873e861314345008524815b0c240568c0f0656307a056c01108aa2e3c0ca859f099e21242d68a6d162a344405684848b6f4e84b1645ad8656167e1848d46899f066c22ac30908aa0cd418485dc88ab4bd466b430980220c24b3640e781ce5032008c0111bc10a5e21696d084cf0b5cb7285cf1ca6169449541399976352c0ee8be6802304e40ca80108273316c5af8011099e099c14b84550b5a066c6a38ab92a9e1df43c1877110d61eb409c859f1ba116b60cd85679a8e553c3be87710aaf121455c44cf852e11546a3954f0f0621aca618cb688e7351c1958d0c852f004414b819b08aa46b43b78ab90f5a370222ac2671bd10a5e008829704ce11540cd847307a21dc429d84cf056e29643d68ca28a77188491f8566899f14ec3d685031946133c6da453b8a06296455684cf848a131631682cb131911ce008819b08e512163d68f471b2d11ce2428ab888ab004414b82d70756099c65d82b7048a57240cd8abb140636ac22a876f0f5a371222accbb24820a5474080d1277a374a14bc01104ce16b414b8de908aa29b42398cf688ab37a4a67838708aa13bc0e994cf024e0a743d28a2f179e11ce3d691ad0edd))) (q (ReplayFast.packedGroup 6 0x1b4c17380bb0a9e155416d40bb8176137c0f6833a85cf0b9c23382a109be504c9ee434b85ae0e04b1d86a306961b3c0fb8729082e58e21a5c2d7070210f216dc1b105b657ac4f1434185c60bd400a430f8a4a023217ac0e927790bbe2a185450a450b9e15582a70ca619341af82e681db143421680ec83d70b5c407800305f901f604281eb00f90ae61ce91688423593440541458816479209fc2ef233904eeacd82112d26468a090c0e50772576c0a2813f02761494090428b85720a2a177c34b20310b9e290859085ab170c2e480a0858f071cb19855e85330e04b24424f871a1844af386a50d460c1c12782ab0cfe169c0d8426980120b8c132801484ab091c1c488f0844700240f9c6df09de1562090c24d279104065c18fc8802b0054080809902a60482092c6e10a2644d2090c87900120e040908b8f1d5e202c922812503e60eac16b8b691de2286c4688b4d16d6088ca72954915d90496ae18121824a04845b241f39d5e202491e834116d50496092819b169a4ffc50d41258012207c5b441018202005404c81530249077e1c5889c824b21e413482c7001213e4757880b102a1dc43f8874f06720a6409281df169e095450941df871256f4502832f03be2832092c615024a5054567810b03e6517214cc2c71cca2bb2134c87900120b1c1cc849b04d1040600a809902a6040414c82c710f20e24757880b102a1fc43a7833905aa2d2c56a832f03be353216ac33907120fdc1978b4f15b2077c594429985320402168cb331c562ce214bcae3165a1eb4507410182a6005404c8101002a21e404c4101856613e459a8aed07321a4204aca471011005604c8153012a0054080829705a20944ae182d500120e9427e851f1012202c3b8924505ce3cd46ff809f0bce3774a178a4685cf5acc0968ddf1d8a5b4c3ad8d4085ab005414b8ab085a328541288b590b365c743ed8b48852f066c04a41018132054c04a801502020a645ab84fd052e375c0cd88a4852f0a645ab84fd070200240cd829705a2147c715884710150b467158ab4852f0e9414b951f2d66034409684fd0a3e202c1d8838112ca0f24762842d0a263504234870911150a6605580088203054c04c8095002a2d5c27e8009052e0a6408084fd05a2227c6eb42d189fa147c4058771248a02cc4a6429989de13f414c851f1d8a202469e83ab05ae192c7d28ddc853313bc3258e2b1bb90a5e0cd8ab083bb49140be401583ba00520e8cdcd03a22b0a0eec00b0131061e16581868017002c0e2c3a50596547a06fc4fd0a3e202c3b88ec51a6e30943d68a7e812f0a140b84015812a02640a9800b002a2e3c0cd95c316d62da450d84fb0fb62d3200acb65002a037c090800b085a0a5c5b48aed169a0314776845b0ede071456b87a32b062c9c15d81dd277a18ac04b42978336286a06fc01516ca037c090ce2b16d5037e0cd8a1b056e002c06f80b310aa217c3d1874d1dda4ef41a380d10c564cf414c839f03b6386459040df856e2d3c3d6876f0f464ef41a380d10c564cf414c839f03b638645944015801613bc06f8121002a2baa090c0df001613bc31d86df0a1a10b49de8a0101c614949df861d1c562bc206fc00b09de18ec0cd8b65048a002c27786df0a320adc286842d277a280406880e301be149401592a100a60fa4260812109f6492a090ca1f16a22cf408b8475216d025604a800881831f0c0dd92b4812b025414b80c101320b540908ddb06e60e94a8f867301a2260c6ee4121871a0b44af386a50d4659ac09084ad0a910b5604a8d6e81cf13c44c580c31a1d0256060815301cd01c6216850d0dbe0e34168861109de59acb6895e70242280402786a3096601c404a802a852f03040a980e716ad09a61c682d10c2259ac14b87532bce04844c580c5017e5c749af808f158a09a2169c38d0ea5039ea0280e713161b8c5e8860d095909a6967894b0cdd039e1c580e6804b17c41be802483c3031413d40c981be1192060c1530132501428c82690182002405587331ade375415e969e818303041c5800b09e222740f080c884d30b541348d6f074a13f41738c51056a0b4a173c3a509fa0af4169d2cf06de314a134c26905a50b565ab826905aa2cd415e8b6485ab1464399838b001622742788f1f01910b4e1c5800b113a13c4064898b0dc231645e8426987161b7c279826900150ace15982bd056a2baa159cb33056e2b8a12ac3891136147a128cb8f05dd026604c8c74840313c436f839304d107e62f6820083af179c4c5409b8752026a04cc15303ae02620f2c62729d2547a0ebcb0503ae330427e8ec50a3e320c0f2880883af00240cd8a5d160a13f41c085191d8a147c0eb8c8310161efc65f41d7870213bc38e863b0df60acc25d90f9026a04cc63e8251111506e60dc87288133054c0048c9101320c3c1c580c3113a13c458284fd197e147cab1880b067203449228b8b01f259c404285e72062157204cc099192202ac187838d0ea6579c30884ef02ca030c44e921b08b2047c17a8e79086210bc0eb8e33018e2e841df82550b7e07e48868b8a813302646488b0505ce0ce44ef818f1715026604c85190e66324458282d3197a33045ff8cbf0586060a169c39b09fa147c7628979102a1d3c16992af195d026600484ef002a14640d0851909de0b542c38605071a1cc437c81b1113a) (q (ReplayFast.packedGroup 6 0x1f6a134c34b04d2066c1adc4c315510d2e13481952cea0de408a820d169909a613481951eba1dc440583cd16d10d062d38322867b1dc44ce433b80e60532184c4ef0dbe59ac21680e306110cb6074888485ef0cac69441d19c86068e08a8119150902e6332875c80f7031430e839124c1007e27c801f02a601c405c81a305ee147c405924500f6066c0e88b0d12f20cf44ed86ea83a3007c0a984f905ee147c40592451012490403883732e260744588407b80f6007c0a984f905ee147c40592450172068c038832d12f221e419e80990dd61bb432285e70d021c844ed432dab862c3217bc0b90346007c0388d1885df1f6c67f42e794160b6e3ed8b108173007c0388d1b003e054c0388439163101ee00f815300e229c40a38b18803f002400f80c300f60de427c851f1016491437685e7101249041738191033610dc19a8b3510f202e4648401f85ce01ec1bc84f912a6147c40592450dda179c16d801f0e421a043228a1b10f22972173c07b06f2002427c851f1016491437685e7131613e428f88092482254c16d8a1b0c422b02169c95305a6254c21c8a1a85b7065400fc07b12a6007c19a8a8483db18a425d89f0834700245c781a303d90b4e19a8a8e80f7254c03d825104d3066c55f407b84d201ec14b42c7866a360214bc3351af901ee0048611128e259c1ec869700f60a5a154c3351ad10a5e19a8d6684d3254c19a8a8a83db002428c81ed0341099e920923d1c4215bca604257816a11ba12ac38104cd03861af836c80fb038403e424f808658a20d1c2d3034509262a38490834f0e6c0d34245817a0952071c0e3277900561718014816b02d41244239921a049a114c35b0e1d086629480d6823b0ddc08e820c84230844b50825d206508468a0875f2329083627e82110a3d07e63e082f2830f49040c341ed87261d4a0e8c9b70dd5069e1d483a5192903f6a60862b0551029640492412c5a202c3b8837b2e165bcc05280fd2482058c002c6dd0752069c00241bf837e30441628b6e837f0b0c37741838566086201bc24502c200da0b7cd692a1635ca097c3af2905037e27e851f10da0dbc27e851f268a275c1618d4c817319146af88ed285e19fc22b820d0afa0ebc30196aa800b58b40028e20816f4904b16409d85ee494a03dceaf09064ed2038c07105c6005400480c506ca0e2412382770006203c03c807b013a496c7628339174902767628d2680f70024171801504d201c403c8389048e03141b2925b04ee000c407832c80e3002405b82e3002a01ec0b184fd00e2051c1cd809d0db60dcc28f8ec52ac625e4b59880b0672034409692450ea259c4aa0800d01be077c05c855d120a35445d286450f6900362b6882922d2165c34485d90019037e53e80df0f2628ca04ec07b00e2051c05b82e3002a02740b781df028e05bc762956301a202e42ae839b2d6604b4ab180d1120a04ba0b7cabf05a62b0206fca7d15821124558409d85c6005405b807b00e2037c0ef839b1d8a20a4ab196b30d62034409680b90aba0274097c24f1a9d037e1cd81471d8a20a4b5986b1025a518c53e407181be02dc171801500e225ec6bf407180f613f4038851f1016491440492411d8a058c06f8437016e19641718015075210e48b496d32c5a38843588597025a04bc068816f03be02e42ae809d183225b468f837d29ca07e4174416f8d620b8ca31816e80e3037c05b80711afe0b4c6be407180f63b14038416fa48a1dc460c8a77037e3cd412b8dfe80e301ec06f80b702de077c08f949907521bfc17180152d66547cb69812d01a21ac405c802b013a07b40388d28813b0ecc0fa89d480f702dc171801512f609a45b5809d01be09a41718015166a2bb40c18829065e0afc358807b164d05be06f816e813b08a413480b705c6005404e897b16d902760e881df016e0b8c04e8014845313ec13480df03a2077c08580b705c6005428f8229166e2bbc1ce882906de4b3c358832f057e1344594422990161fc41c595e7169a1a5c24c83d9128d027604e824f01c215720e8c1d104d22dac05b82e312f600520e8c0df04d213ec28f880b0ee20a5c50d95bd1699037e0cd81d101be02dc1718229002906fe2cb924525b21a2492286db06fe37fc96c87510f6e15b42ec81be845313f428f880b10120e0411482d70b3646b47788ac0845313f476282290fb634d2114cec514f9074606f80b705c600541d6826912b2286c5a686c70fb5037e0cd80b70b3608a405b8b8f05c6005406f84fd0a3e202440591ad0ee2074206fc229016e2e3c06f4229816e2e3c1348b68812f0dfc04b41ed9d8a348421c8d2a82df09a4a0240dda4860bca05bc0b7001102eea76816e816f02ec1718015013a09a428c80b701ba06841c580c3113a15740fa80e10a320bb4260823920ae42048b681ed03ea038415580eb010a16a457241ed8126175490c85950426249a06ec3b313b102de05d80dd0a3209a41718015013a02dc0d0838b113a157407080c305da5a7c0f680e111e507b628c84c10baa486419682291d8a2e9206ec2e3002a027428c8269016e06841c5889d0aba03849de40b781760b8c14c8014813b093406e8431016e027205dc2e3002a14dc1a0826905c6005428c87310e560e041d6819b09de03a405d834b06d611740f480eb2b321d8c16392db286502ee07482ef09de) (ReplayFast.packedGroup 6 0x2ee0069404813300345584065809a019421c8095832a003450d40658012002c132800d02060b4a026c04d00160ddc0818f5d022a1dc4106880b0a3e019476c8b6a80cb002408182652e390136081800d158100a608182c6802b0254006c0bb03360054038804d00524d1c032801f032202641ce8ed110160cbc92280df05d255044b1800c81bf02ec0388015009a00a40c88099065e13ec58d81511999026603880150176002c0818c171a3a2c743ab839b2ac65acc15f80df01a204b4b258b9c80cb066c0388015009a00a49a380bb0016019427d839d105245a496786b10c560cbc0df879d180633246fc8ccc80cb00a405d801500e20644032402980e20134081826b018613c40058191013200a41d985e701be02ec00a80711da2202c922967116363b1466640df817601c408189c8809b040c13580c3002a01c4005851900f6013406f801f0c2204a425d82111819037e081826b0322002c03d80bb002a01c4032815301760dbc1ce84fb002a01c400580df259e0b0c58b4153820609ac0c8800b00f600540388adf08720804606406582062c7468b8c1700ca0c8205dc19b002a01c40a98cdd0206337c135800b02aa4d1c05d41558336040c13584f10322026458683b304d1054e038819b002a040c1358191161a337c21c820119a90546443800a823b10b476440a782060da200ac335033600541bc80a705d2179c081898b04d500a61c79260802b00a408e82f7020609ac03883932bce0054081826b0252054208ec11d0016040c1358029003e0cb46b840158d2e00546b3411d8052029c00f8191020609ac308839300e24dd4094889d25662cbc16e811c8053054c014810304d6054410082f682a70644014810304d6054c59b8201165d054e038810304d6146439880a70752054c0f281ec82a7029c08185190e6209ac0388f0929665294a77861701420b7c08ec00b076613ec4d6851e8053064401480a78336029c26181031ad1029e081826b09e2066c0618d811132064408594df04024a841ec851f276605ba04cc81d0006055204ac80b0ee23d7419a823880c7046408a8aaa802b046414b400b82a6040c005801501322c2427d806301b22822031c00b002a02640cd833515ed005603184fb0016005404a80a705ce130c5a640a78012066c0538b0d06e602ee0eb82e8814f066c26183351659025603184fb001600540048095014e047458d8b11022e38ac05d8535162d047627d80d9a9da3d72053ca0b066a38ac507825114310256031800b002a00240cd809516362c347158b170252029a04ac009033602541008335166d025604a8335165d0256081801f066a0b42031c00b02062daa005c00b00c6002404c84c306f205f43b892451eba1bb40eb8a5480c7002c04c81c50016018c1d48979001202540f28a56812b0264004819b012a080419a8c92812b026419a8c8c80c7002c04c810306be002c0818099001202ac600837500c60d2c5304063820602640cd83351929002e00a800b00c613f43ed8cfb06fe0d2a031c0630016005408e843909fa002406c835b012a29aa06cc0090dce066c4c595490bce03649a382e881b30de406c411d8016018c00a8187023a38ac537411d833604741b98e2b19b1061e261837915520476004898b0bce03660ee86ec80c7002c03184fd0fb6040c6e5406381b2002c1d28015020606340048103033655244c585e700c6337c60b82b5117d0366005801501b2002427e87db10f20e94081811d19fe3d740c3876e81b3002c1d28015020603640c6ca7509862aaa06cc0090336262c2f380630206337c1e58d1680c7040c26182a8801703640c6800b0356005400f800909fa018c0e280951a0d07161bb834a835721e40048015038a0a4c1be83770419002e0c6801510f2002c08ec1031a1204746de418d81b2063416581aa80c7002428c80628597002400f84fd0596025455942cb8012007c1848ab08357063406c83a50872002c26c8aae831b036408183a5001221e4a8f82cb156904a60618611128e0e4c44c95e70252014ca7794a5035606343ca40d981b20cfc00a836d014e002418495490a1a291c3e08e65066a3052053c01f0012030c00a966b014d0db600f80090186066c1b6839f89fa0254004436dacd635c219fc4fd002a002421c836d073e0cd419f82011a290cfe00482bd0ffa0cfc262439f866a0df67158d0286db066c21c800906da08047158d7886db38ac6b640d9802a21e400480c302060db419a8d0901b234721b6c0090186066c0818d811ae6036636f80d9113109461288a1c86d32db42618b50812b147c286809486bf330c2618ca886970454106410380e2040a134cec51989040e134834b003e040c1978d052aa2332a134c10304d2336a1a5c34b020600540a98b19020602641af801506d209a428c87331a26051c004839902060af41978a71018613c44c58ecb0bce0fb445f8ccc86d30d7c00a81470012040c2e28a7086bf040c134801519b508e654684c3150905561c78155048e369411c42979d5e120c24b4103866a040c004826915160ddc4a981151ade09a410685411669040e14b800909de05941c980c3113a002417192a10206049214bc35f04d20a5a1afc3350986359c134c269069714dc004426984d2207c0044269802a066c134815314e2346458c8cfb09fa))))) (q (q (q (ReplayFast.packedGroup 6 0xe44303827e85575c4c3bf87490eda1df43f881350a02120c92b8495093e057435c83db07ba0ce497f42959a26046455341dd89d622c2094c129058a0b040ee40e581ca077415e832c81cb0adc16180e4849f0aec15b81b68323065c0c882438782008a0dac195004506460ca824e831f07346c14165833a29420a4c01103d9050e25b80948283075c0da8200827b160417e411f8a86581a04dc4e927f9009e03f829b081610448dd400386c6000c17d402386da0de411c83350402050411c833504020db4013837903ae008c31b80df03ae004411c8e650f861dc41de40238472004417a82d702ca54bc1c5819104c6026c9fd82430046047c06f402385ae19140f48ee501d6112401182ab01b657d208fc3b71cca19c415a87c105d2220c14a409b85ae54bc00882f50472029c3c980df1cca19c43e082e90136047c0ef402781b208e419a820106da0de400882f50e6604f40a081d7004e256c131414180220bd416b8f59071207040c78697283617ec0b7402781b20cd410082c31352050406f80eb1fe2467404780268283004417a83991bf104f611c8335040200441bc82d706da056c0ac813d1dca0eec06f413d80220bd406c813d04c6256c1e581d704da05040a483cc827b004417a80d9028604f41e681d70be21ad40c8816e879b004417a81af031e116c0b743cb80220bd4280839b12b639c40eb818f02dd0efe2e5823e831b00443994129831a06dc1618128877b0bd40b78eed05090486b78823f1fca04821ddc2390e66278406c43b98cd2196c332866d24450ed605f826904a2255c1334103820617bc08643a7a5e6119a1cfc34f2afd0e760628457293e07821c7c411071d0a76280813511890016002829c8273001409c4011800a00421cbc0050fd90e4e0028888871f00142404387800a50c2167c005059d0df6002969686f700146214379800a589a1bac0052b5d0db6002953a86d30014ae4435f800a241a1adc0051a750d2e0028974867f0014490433d800a27aa196c00517f90c860028cb88613001423c42f7800a279217ac0051bcd0bbe0028da885d300146d342e7800a11fa16fc00518fd0b6e0028a7a85a7001466342d1800a34ba165c0051a450b1e0028d46857300146a442a9800a352a14bc0051a650a160028dc0850700146e1426d800a3742135c0051ba509a60028a1684cf00145a04265800a2c8a131c00516bd09460028b5c849f00146aa4239800a35d2111c00519ed08360028cd68403001468641f3800a307a0f6c00518b907960028ae883bb001461641d7800a316a0e9c00511f507160028b96837f00145c441b7800a2de20d5c00515a506360028baa830f00145f2417d800a29b20b7c005157105560028be682a700145e74151800a28ba0a3c005178504a60028be0824300145db411b800a2f8a089c00508f9043e0028476821b001464d4103800a32d2072c005191d037e0028cb681b300146f040bf800a2d8205dc00516c502e60028daa816700146f540a7800a37a2052c005197502660028c5e812f00146c640958a06235a03dd0a12172101485640718dc61b9405040658afe4e42026c34d288900a62bf82350ba1007e3a187ee802b00145a98b632aae2c02006c2670f81002e4f98b688013141c273400580e2002c0048005065a0054006804d09f600a43ed8005003e33d2026c00b0012001400f801502060cb46844029801600240028029171e007c00a832d1a0d00a6004800b001a02ec072802906fe01340328121017e03e412785e705d10196006804d09f600a43ed8005003e005467a404d801602ec002801f002a040c684806519bd00a6002800b001202ec07280150052048476c80bf01f2093c308839719b900a600f8d04800b00140ca800d009a13ec014837f04c60014004801507de18ac15c8cd2809b00140ca8015001a00a400580050206337c0268d0900cb3b644e4404d82064ffc67f4029800a06540148005001200540268cdd036e0ae2026c223000900a60028009002a040c0f98d1c800b003400a804d09f6001401482db163500a60028095001a0054005800900f62b7c1bd8b131d5e202c3b895bb1621001602684fb0052003400a800b00ca1f6c5528cf9001a13ec3ed837f02c200540058283012e0a14089810d1e6a001442a80b318150196032809580120bd40054065801a013421c84fb0012005400582831a0e01ec60680a50a3d0136006801502062c7427e82ef001a040c00a800b0012347403d8c1706f6083408b8cfe8053003400a802909f601940268b17161a1f8c05c82b880cb0054006802909f60024005804d162e2c3458d839d00f62b7c161894a809b003400480150016051c21c82f519a900a60818cdf028e2c72006c015001a29c200ac01509f603640324015809a005404a8029032a029a014c02909860cac0818d38812b013400a800902061b7c277832b0ab22caa026c04d00ca13f40b1800b05060ddc106851f0236043c404880b000a0cf2032c015001a0cac53e404d802a0714006810306562a0200ac04d09f6036400a4005a482001200ac065002a02540ca800d04da287204ac04d001613ec443401580ca013427d80150a3d019604c80950132002c0048b8f070e0194006812709de01ec02694cf03a60e7c5218293155e1e94516409980ca002c05d8ed90131) (q (ReplayFast.packedGroup 6 0x2a5a0b8c19d012d059604b819f1aae059407ec0fd1b2105961e0809702ca30f40d68e1682cb0f0404b81651b1e22f470b4165812e05c40b28d85140609420b2c097045a067454b84bd01fa1f3c6c840fd812e03f40b2856a81fb30f407e8d8f037220146c241b9812e08b425e88dc81fb025c0c88b3b01fa08ba0b2c097033e355c1268d8f037208b46c48165073a4c6c2f38db6849b025c0cf89150e3e326412687711dda361a126c77d156e09346c441b99aae0e6c6c28805187a1b9c0b685ef065a1d1c0dc8bbb057a027c64c845b06660ca2128d289193108b604b822d045f067c6ab422d8782025c0c88b3b045a30f40fa8d93045e364438d824da55e385a117c1f51b260e6c6fc8bb91b1d08b66c38097033a0e7454b85e70c3a045c11641f58736025c1b781f517760afc4cd41f5812e10dc0fa4223822e575cadd41f58782361419a8e1719ce1e4c64c88911cc906ee26684d480f706ec03d41c9832e0042002c005044605f20ddc1bb2162100c85241bb881206ea0e3c1f521e2438c20290e88377103c84f4171833a2a5a0b2cd2d0322059207ec39b06e605c407e83c282e3256c3e18771248a3cd45158dff013e214461a40fd92b60b145b882bd17ee05c4433832f1a5a059407e85e5187d05c64ad83730ee2491415181711e6a28ac6ff92d9180e042c04f8c350bce1a5c18081c703920f820b2cb3b005e06ec11783f705e60cd40b28c3d033a16cc533422f8f824904b89819d152906ee1cd8df9066a06ec3be87c32e2621f461c8ce5109a2ed20ddc3730ee205c419c810b07360cd46fc8c3d1cce2e443b886e7100e05b436c8ee919d106e66c88e39152d064e16b83ab0371040e0818320830f0e04a0d41738d12176435d8840804b00941fa40ed8fe21dc4add811709060d0c1d087b281971c8c182400b872e067c0058397019605cc0c98a708017032c1cb800b01da08ba065c0cb033e0e5a065c397033a032c5384173872e03b40cb800a81db276c67d83972b7a1dbc40880ed030e24548d68d1a81db346467d89db06e60e5c07681970016032c48a8d1b253a263a076cd1913b60e5c63a80ed1a260af41cc83f70e8e0932076c9db19f60e5c0cb800b18ea3464076816106e622f468d845303763bf428188711dd205cc6ff8cf1091e10fc481424d923e33c20c3c397030e08be0ce8a70830f31d44ed8c13056a33ec076cc750732346408b9304819733ec4ed95bd0ef221843b887c30ede490408b8d19072e344c19c83f712ae1f2c35a832f030e31d46788c130bce332c4e580cb074603b44c29713032e2c62076c39709d203b20a2d6bb028a0fb4800422d8d6a36420fbc24128b208da0c3c18717d907d61dd840f0812438204ec19f013907ae0eb85f101b103be33c872a813b0274077817f82fe0cdc08d40ef832a098c07794cf014d07568cf865d234106de2758010830f2f4c34e8b9a82ff071419b820082a31a54170814c801313a42168008828f051c0a88b7f179105462f885ef16e5051e6d68b7b0bf22faa090c187036e05444028146813b01e41c0819b02f2067c008817f02160484495888b01d6027415081d50d2e512c1468427045a011496d409d824224ac0fb809d111504860cf817900f2048418d825103ad07560f481f505ae0bf470381ea824305fc0cf8011032a05e416b838100f20eccacc822f04da1c2409093e91e32105c17e872b0e1219e4367823f0a8e0752090c7090766566400882d70d8a12a439583070cf2048407a8045054e09344f74121885204842c58a4884db0b5c0ca817f013a08be2d486cd2c2a4cda0bfc38102fe067c00895c082ff0e04a0d80031256222c0fa81f707be2444150809d833e004416b9615070201e404e800328360bfcae083df12561e74488822f28da0a7c07c409d833e004416b9615032a066c1c083b302fe042c99b89ef2c7e58d4028804500a6023434b826d12561e74213822d2dca03e4038829f0139109e0c394a302a109b618d84a9119e0486213812084a311240fe82d71dca222c0cf8011032a066c1c0826d0356094413485f11bfa1ad408595f50a661caa136c2d71dca067c008807907661cac2da826d00220e0409a80d902360b042f88ea121b64e7cb0c4449833e0b2e00882f485070f443b887ad05050746b278282834707440d18a64852b344c08a8294853742bc16590be82f70facb5b817a804f009c14d8ffd0806402a21ed1930fc24602165c40521450836106832b0595088e08b822285a70cd419782d288731b7436d80b28863185c42b436d84720674545436386c62cb466982e51ac5003656b8431001a0db40d68bee801b0dc400683c288630e5442d8e74885f2844b898a9a868b289c51083451409104e19c8a0e87df0fbc19c8be887df0fbc5d643f58c5a530ca8e91490f2e219a1f8c33915ad0d1619c8a33068a2fba1eec3dd1abd0fbe19c8d7687cf186c1f343ed8812404a1f3c3e72685051620a814487cb0ebc18f43dd8bde0f92196c3730659039ea4c80e687a70db45d743cd876e0fc215bc4170649097e15b89b30826097a1e5c8310606160c62443bd897a0244a6d94132592338c3e243bba1e243ac20190e4871755f489b437986720cc4693436d86720cbc5d2436399160e94596432d939e21f215bc9b3056e10442019002856f3fe420591b484ff) (ReplayFast.packedGroup 6 0x1e62006c07d002e03e4031808f016a031c0088197033a47cc0db83910a5e12dc93d86f92592119c303812b001a268c4e3868f024e51a40848277029e091c0d695ad094900361c881b7002201f400b852f00c603e423385ab0256023c0cf819d001a4b6c1918188801b00448f9819f00fa005c07c8063011e0fbc05a807d002e03e40318087072206dc008852f0df253bc3c7836524f60bec13783952592031c084812d23e606740cf8197011e12dc20f84670c56194c2d5864f00f61a5c03f80e9175e0dc40068223057a2e12074c3391ace35bc1588b3480f72af41a2821708260be4084812d2a3a2b02031c017002247cc0db839100c608ec15386f880c700440ce807d002e06bc96d80b501f205c4042802b02ce141c03d87cf036e14c400e80ab032e067c8f98391135e03a440886fd086a25c42f38abd053e018c17881a3052613fc2388335106a292a0d7c0b500fa005c07c8171010a00ac0088507036e01ec298819f033a26bc093881125924f420b8c01100f6007403e801701f209b40ce8091064a4e2c0e381570535059e008807b003a01f400b80f904da067c0ce91f302ce4e2c042843d0536045c6e38bd3058a359a0b3c0110a0e01f40db801701f201ec0b38531135e02420b3c017259201ec008807d002e067409387cf015603e403f8197033e02d43198811010a10d401593d112e204b40b38377066a088c1b1416799f6341458c8cdb19e205c468d40e98de209ec02685890da21ab41ea881080f70044297801d04da02ac0ce91f301d2049c03d40e980fa06dc00b8011097a1ce426e83910a5e1be493d86190c0e03e428380b5033a47cc4e386a31782119c26f812b035e12d404281c125b61e3c17d407b80f60bc414a84711765005e07a826d018203d4136801104ae14bc00b83cf004d005e00882570a5e141c11485a504ea1c3c2d3854d0a9e005c07a80e9032e067c0ce91f3097a0b5410a8345175e00340b38b8a84af095c008850701ea01f413691f3036e14c421189af0ba9095e0088229002e02ac07a826d033a06dc1c882570846007409394ef05c21bf417885e708e2477480684071175095e1148011036e0e442979690804f009c00e422980fa384c00b8275002203d412b80e9032e09b4283819f033a47cc0db8391106e17342aa848b079e108c29789c704520a3415080630346146c19a8a4a854300440cf80ab033a0a7e54f8aa915620db450d82ab15810a361c881b70df21a5c008819f051a0d8c6e5851b19490a3614687f5066a35ba146cc7519b6146c68d427581ea095c03e836504da004428381b707221b7c22f80c109ce384c2d1848b106d09766e381171579005e00b801101ea067c0db839124f61864303801123e60bfc68989c707de070494585c303ed005e00880f500fa09b4297801704b909c60ab81591f790976008819d23e6030421185d505c226bc14a4017802214bc07a807d04da067c05a91f3002e03042118e1324ce17542e689af0b4e0c8c408423b836e0d7414641af864a0ef2031c06314e901f600881b7072201f493d826d01e603dc1828011036e00740d7835d057d01f607b807d00221864136830501e606be15a801c80fb01f4303826d002206740db80f701e60a84093407d84ea09c4136829f01ee03cc03e8391036e1be40d7839129de0b6417d41af8022065c1c881b70df2141c298860723e6268c4e381af096e0c320d7c68d0d1e04242f3802d0022067c1c886df097a053c151823a80fb06dc00880f301ee0e4437c80b523e606bc12e8607072206dc37c83170022065c30c91f329de119c06085cf00fa4cec0d6814f051501f64e5814f00f90c5e0db82a18542271a14fc26d053d0afe29796f0853f004430c82bf062e007425e80f701e60a7a18bc011060b03dc98e42bf860a0afa12ec25d061b0a9c060430785fe344a182c0f7079d0bfe19a8d7685c3246400e42bf803a03dc07982b58a5e0a7a153cc45292108ee18b823b0c650a8e30c8607002247cc1d392c908ce0b543478109029e06b421a8e1e8543119c2d180c0853f5bc4146d3d508cd09b6055826d0c320fca136c391002202aca5887fa84bf003c009891a84bb031c1e7425189ba1224705802a849b17c42f78c46845f160c97b422d82f20b3a000c10f07261fac000875883eb18d40fa902f04b6412a0fac25904ba44ba0a0c141023506e6163832b0401065626081918c52049c1cb8005218106261bc83d282cb0e343919524828b10a40a2801c81fb06540cb80228183109412f801c812f0f6c00ec0c11b0a025c00e8c3d03222cec07e8d9302ca355c0ce832f152e34b419a88f90672339c64c8793177505c608b82aa8183007461e8191167603f46c9816503ea355a00ec0fd1b26064459d850302ca355c04b819d152e0dc400e8c990ffa363c8f98d910182025c0ce8a9701fa364c0c88b3b0a0605946ab8371003a32643fe8d8f23e636440c48d850ee249140dc8f35087e59c200ec1651aae05c40748d91003a25520b8c0fd1b26064459d8097033a2a5c1168839071205c2116c8670efa530477a8e212c5a18ac068830d25260ecc69641b9812e067454b91f31b2203f46c981911676140c0b181651aae1b743b892450f6648c4aa0848f1b0d05c61518ce682cb067c04b40fd812e05c454b81650e3603f20b2c17102ca))) (q (ReplayFast.packedGroup 6 0x26c0be920105d646f44df800b047a09320bec5790552005c14b857b0b9203843fd872706a2204422e817d05a50b6619a8cfa85a737dc8c442a98b8e0044395429b888e09861308c46852f171c06c85790af60a5c68980e1033e1cb214bc5c70af615fc00b829701ae0bac90042978a5e0362143c1eb05e907b614d964883c317242604197a37a40340d891dc812f1c6c9fc40178b8e172400b81971b5a078404b8dc683c3005c2e385c9032e36b42be81ed050e078407b82a883c303dc0f042878afe15e4709821118c1078606c81e1050d07b62e4857d002e171c06c81ed046614bc15941ed802e171c0cb8dad01b215fc2be8579046e03dc297829703d90b4607b8312850f036429782871b8d07b68eb852f239507860e382b30a5e46ca0cbc5790afa171c00b809b01b1005e2bf857d0af2171c0f6801708ae4dd40f0809f032e05bc0f58e38832f15e400b857d0135005e0f685c9002e0ba416885f10cd6311c0ce8e13153e027c0cb837f16860b4c6af946b2ded0b4e2e48017033e0ba2168c5c9002e0ba40f6857905a2311c0ce8e130aca2a7a168c01705d2067c00b82e91abe0b0c8d4852f232907b622485c9002e15fc2be857905a200440da8d7d05de02fc22b937503c20e6c04f816f03da269c72b42d18b92005c2bf857d0af215ec169809b1b6200349fc8c470a5e0b4410842d38af215f404d85c9002e357c1618c47001a36c2168c52f01ee09a2164cb2f0266348215fc33519e90ae641d8dbc856b0dc4b6242b3856606b40e38ffc8567402c00e91ba8563153c2a1847b12790ab61e187c30ee256f46268df91b910aae29791fc8553473c902801d20310a9e1a692b6852f1114822426fac3e506c2e9834d04664ada134d179231200747f6426582f206820f2c1e501b107ce1c484e483cb0dec31280e52351059607e81a0809b06d413480110546013413281b9169a045ca5186b50d2e179c2f881e51c7a09ba026c1b504d204cc0268117052d013609981b504d20044151838703721ad42f881f30bce17bc16880c5009a0784a51869706960e24a2f81cf04fa0b7c12580250552143c0b2860309e90a8e05f813305710a862b2845a84d30b6c0998268853f18a4002812721810a6e1a693a2841b0b4c10641718cd605c2077c5990cca03ba149d59127ed0a1e04b8ff681ff10ec07f4229902e079a077c0ef042d07de033828d03ed02a605491168073168401c420b83761ada077d301045102a61439113097602a407780c10936444406b9119041641840338fa12811082e149849b01de44642c980f1205a4c8c3e692eb041502a6149841b1f9e05640ad90cb211e02a414ac19b00450a4e077911901ae070c88940efa22603bc7e7841f01ae06b43e9911081df035c0779120848f117c96f40ef8a5e448488981c7048e081420c9111006a018404188950eaa447400892eb01de447c2ce8216851b4c0411d4247848e0a1e2979120848f091c890817f00221ccc12a827786ea046a123d113038e10648888659038e01840b8822922361fa433a92eb223a166410b424585ae0e241b28247048a517c1d9818b04ed09fe0a78417266e271213ac26504df0cc40d5426d8cee0d1a065c4b70195018e03186c5086109ae453833f01320fd40f240bb84d602ec55b80a484af003439642498afa4f52064c507019109068a1916b040e4662041c401010508ee200830884531004173422388024bba10bc40107f5082e20092ec83ef10041fc410f8802043a00ec41100390776207801c83ab103400e41c7881600720e1c409003906c6203801c835f101400e41ad880600720d1c41500390006204800083070edc1f2417d8cf20d22077c70901dd05ee1c082fa82e300d41c74167811e0efa032c5a700c905962aa8248825706dc4e34123836e1642084c4ab091904060b2801080070d5400140ff83ba0042074c46d002103860db970881a7058c07f40c782c2034a05ec0710ac102ae5ab8dd51ade314c6ee89971562314c1078d9e812303d429f408586fe1b6c10587ca80ff0acc0c18af680fb01f413180a70a060b1c156820080fb0b6c195817c80db096c2b8828705921eac3d4882b0f92118202ec3b90cb601740ea406386ce10c202ec65b0cc2199c8d2405784e2040201cc06d1d19008604480850055006e01081228027004c00d8090801b06dc00680bd0072018c04480110a0e070c13d86f10a62186413f819d23e607dc02b84190481015e02b80c1024e170c0d840398022003405e8063072206dc37c852f00fa014c04480ab032e070c13d827f13a609dc1ac885b02f6017420b938708020e7c1e5819f033a47cc01c829503460af45e2405d88520b5470f88a3269e54d201ccfbd204e4304845909300ba00e203ec011001a02f40318391038609dc044819d00ae510c093407ba1b243bc33290f680c7018c008800d017a067c1c8807b00aa014c13b855f0c65018e008819f0c660034007839100c6544400880bd033e47cc0e68277073e06241c584a480f703040068011033e38bc3194063817a091493082472cba1da200bc4710039003600891f304da01f400b80f900c6023c006807b0a8601fa03dc0110a0e00340db853100fa005c07c8063011e09b48f9839100f61bf430c807f874e108203dc36507221b7c378827b009a03842c494690d46) (q (ReplayFast.packedGroup 6 0x6cc0bd40078016001c020400b813a0834003c02300f6066c003816f0596116c03e809f12d5001e0cd816f000e042c0544007800e01ec118800b00224d540bd40a9806e004417a82870d690276003807b0462004404e82d70046066c1c0818702de0bf4085869729460bd204ec02300830b2c0cd809d006e001c2d3880100f608c411982050022049c00283970c523efc85990bb2152010484a806104e50276008819080f709dc01b802304aa05fa034c5d500161732020c17502dd001e00380bf01ee384c07a8041006e0e9a020c0bf011e002c01b85cd0b4602a40058037017e023c2e685a30a9a08f40da8069097e01040a480d30305010601b80d9036a0e1c0a7807a800f02fc01b80d9036a004404e80070016023c2e6823d0a9a168c08f8041015201a41c3814f097e43d432f90f6815300dc008872b004603d40f6838501bd010601b80d900220104034872b235246ac32e919080d300dc5d385af031901060da814f097e01a2003c09d017e16e401b81b500221754099841d010e01040a78105252a04640548023000e1cac1d8850f2b0e15ec0dc83810605046601b80d902360b040eb4041817e00dc2ea841d026602742dc8119248e00dc008837b0082050486b90cf040e066c0904141806e050406c4119817e00dc2ea841f083a04cc04e80d90022008c08c837b21b605060cd804c823306d47088bbd095e0e1c86c4007a2fa454c8d49191000e461a04ec0bf0b7200dc008811902921754099841d013a0634020816523524dd41bd409d806e036404e872901be093c0a080a8829300dc005808f0499046605f8037036a00440a4872b031a0edc08c800b011e4f5411e85af02a5046601b8149031a027400880bf0b7203642ea82550116107c06f9659049e0e5c120811882930524011406980d212741ad4153863e034e16e833a817f034c01140b3806e03640da8011016602fa0a4c037045904460da8369030a0604b1684f701a21aac05c4025806e03640da81ab03a606fc012815481ab00dc06c81b5002202fc15180b3816624c419040d3833600dc06983ad07620f141658153046e06cc06a9437059d03560b7803701b206d413580de81a7034c0cd81b50236002c08881492d6a035470c892b04ca4d740b683ae82bb179c2ef802d27f5035608880d302360524b5a800b01aa0e0c0ae854b0aa6144418a85e7005a54220aec0d507060f2408880d302360524b5a800b02e5035608880d3023608dc0a496b5001606d4a6680d5079205740b9c31d06462e7c349935d02db1c2c916415d836a27f420b40d5878e03549578416829300dc008872b045904460dc801105ea066c069811b046e07040b7803703d61ad408b828481a700dc0088205042a034c1e2872b0afe561c89b850f06ea00dc0da82550646105cb2f40d38222034c0544111844e0442081c0370022040a099c03700225822069c20904423f6a063c07510c900de0ca80a7036a00dc131407d9c7a179c1504037804605742818037059606d40b6807d05c60bdc163954f026623243be87832a3a491443592d91bfe05cc77a40998c6218bc3ff4037836a00440698195004600dc0cd816f013202fc0598283029102660118037033605bc1c082d7036a3bc404c83d104c502660ca80a6806f06540da80110046027406f83690756034c14a816f0402064c04c8037017e0cf40a480c705dd00de174803703ad02660da8369002202cc04c80370171064e0ca80a7036a098c14a801103c2080414a80110a1a0e5c0b78011148e00143b794a303a1034e0ca80d3002208e4011819b02de064c42682f48327066c008823f27161a1c1d582d70712064c0e2938d2c6a183c35396a303fe0f5211fc3ab05ae0e2411f42398486027411c423f90ba4d94a4488072d460f54a45888a838b4b6c1d582d7071221740c39365100e57d4b51890907a9034e01181b50022027406f83690872029c0cd81b504c6027406f816f04020eac1bb8f5d0ede490491e8e2129820a3c069417582ea4b620a9c215023504660e28153265e046484b4051846e08fc02894cc84d30a3410b425b82d200aa0bac86302e9093611e83410b9908f62ea800b24cd087621880e081bb0e6c06e8184836313a420e841f0a6203dc26b927e82c308cc730415d833605ba02dc0f90182016c04b40ed822e120c27f8161026a0ea431082e5094222ac3be877f0d661dc43f8876d0e921a6424a815d093e03b42b9803b0362088c3a0869e84330ea414e41e1872e12ec14f4195ab86008a0bec91716e504a68fe91cb035a479a04bc67f00ba0362041c033043a020a020c12901b1005e00b804123d606b4903404183ba06bc8f04017a3a246dc0e191c08017171c2bd85790afe005c005809702fa15f404d804127f2035c908909104b6086471e83071a3217bc6784041a7f20d5c82d9211212201020bec57f001615ec2e3802306ae0b3a04bc00b002e4642005c17d0a5e002c0be857b0af2025c00b857f0afa171c2e480d7013606540f091fd04d2096c10ccc4718c217bc63241e18136078407b821883c30b446234195832a03dc7094195802e15f42e4819682fb171c0c6819b0022078400b85790b9205f411e819482fb47f4008828680170aa40cf800b002e15e42e382ab0e61002e2e493850afe005c06b857b0b9215f414b82a90af2) (ReplayFast.packedGroup 6 0x1e4008817d056e004cac6832525ba011c07a801502aa017c0d292af0166138402184672a0602b40fe824506d604ac3128147002d02b6233804701ae04e402180c702f64ddc32b9335009a24f400b80ad028d05ee32c817b241505fe02d832500864a820bec011031e06b40ee91f0821b04340be920a82ab05540bf4129832604a40c881c72035064e90591e303aa40420c8c1c30251063e0868185a376070c8e94139827206140d681dd2305060e222826082fb06bc8f1417ba0a639bc10f416b80b21b442d3826e82b706dc05286f4810712f4040c16b02fa05ec0128307002202047f8866b2021020600a8127002202043358bf081030054093801102b64272019c03301021e24041417b804a05ea0bec17d002a049a0bec01102d6407c0ad90c882f70044b37863282d7023c012863282bb19b4744415582aa070c0ee909e82ab42c40d690a482a7106c02441398306462a094d1f10346402a082cd7f0c422cd2057cab114360ff45604007815e001c024c049037a03dc08240af800e05142be83eb000e05140118249018500a63b48e1e800f00a409c817301ee03d4810906b20de41e4221800b1b5a19ac840800720fd00a6057818f015e00a40c88139032601ec950800702d604a2057c139015e01a2094c3131b5902be0688c44805303440a98c4502a646248de813902e602bc01480d7025247720a9c0af231205cc0ed80d123f6084c0bd41298a72057a057c13902aa05cc0ae815302fa456496085a7046601d489285d1147e00940218e1308ae04a41898211032a30a428580ae82fb054c0b9815d02aa04e40d6915d2582169c11980750ba228fc01280431c26115c18981f502f9054e0b9815d02aa04e48de91632582169c119807502a6174451f8025008614a47098457062605f60be850b185106568279043035a411a03ac07508d504e60aa813902e5064e07b81728323464c0ee9178831f48648e781dd240906362d180688317105c02b4187a1ce06b48794185a2ee45ec0e1917482ff05fc85c4183a2fe06bc8bb417fa15a06bc8504007800e15e433d805d2772188c006861e82f703dc82791fb231241e44d0916282f335f46188a8b100a357a0bac3010c65001e00881551452001a09cc0f5027105ce0cb81731fee06b48004173832e071c00e91b282df12c4b70416d83ce205c1f1416b8cda19ac90b411d816605ac12d811c82d7016c0b5925e82cb286c35a8b6882bb46048c481ad22f105560aa91bd2366070c8e4415582aa47740d791fa82ab06b40ee91e482a7035c0d6912a800b06c4002409b813600120a4d27d0009050e9fc800482830ae4002413d84160012065c0cb00090326064800482730a4c00240ab81560012099c44b000904be9fb8004825b097c002412183760012004c0090009047e0a1800482370f9c0024119917a001208ac3cf000904464cc8004821b0a44002410591aa0012081c86f0009039e3fd800481cb214c00240df8ed6001206cc83b000903563e7800481a73a3c00240c39e72001205fcf31000902ee7858004817347cc00240b5a64e0012059c505000902a625b8004814f141c00240a58e46001204ec71f0009025e2848004810b1c6c002407d8a62001203dc52d000901e6295800480bb149c002405b89d20012026c47b001a198a020c00509da176c2254037ac361c3a012c19f0009008e39d8004804316641344015833a0012008c52f0009002e9518004800f00142978144800b008c0cd800b000e00dc06c8011024e18a41cb8005218a426c33690ba8017008c02d80370022002c39581788017066c0b7805b008200dc06c804d01aa008403c800b1bfe499400a402182de0174020803701b206d4008877d0f0649144358957076a0434a6180b88017016c02080d5033605bc005803701b2013403c82a1004a00840fd807b2c5a029409c808480f30174020803701b206d408185ef0222099a010c05b0082002c0968021033602cc0b78e6710ce1df400a807d00ba01e40058389006e004416b89ef03e658fc0c74015806e03640da80152c5a02ea03ec00b025a01040598e670efa01ecb1680a6804301e40058389000e07049459543004101ee0da827480b701ec13b805b00f60ec40da8041000e05e403e8e0f082e025c16b805d00160e2401b80110bce0574016861f031604f203ec70d0e12136a02dc07b0762001c03e80f301ee09dc0bc94830e12016a042c2bb21a501f6005836500f60ec403e81cd010a062c16b8276810b002c03e81cf00f60ec41c4827d049604bc13b407d80ba002c1c48037002209ec1cf813d1b0501ee02e800b000e00dc008928b01ee2f2c61b941c80bb01e4020800b0712001c00880c500ba496c0e0941d06b201ec94583c900422f2caa193a511165a8caf7405d80ba01ee00580c500f205940ef80e70622157202ec277001603141b280410712001c01b80d9002205e416b83ab0e56542428984db0e120ebc30d805c80f302d40054041801601e4011400b808200dc008872b001606d414a81a105320b3a020c00b000e00dc00886550a6e189404b400b81be06d403d837d02de01040eb801105ea098c054810b022a002c100407b8336010601b80d9002203940c6816503ca030c2788007006e468c06c801113164a848c893330cc246aa005c03701b20e9404288a7059a)))) (q (q (ReplayFast.packedGroup 6 0x3d483b4017802e004a01cc1ad00265194898820725b605b485a4035835a461c1ec817b002601a42ea818d0b1a169c102808923ee458496d82890616078c11490b4801700cc00581530309002e0098073005e00d413c800b1e0900d60098033006a03d48dd917d20e2019c01c81130fd24bac028849b09520ffc2ce91da80731964332818d23b100d60099465086e3c148dd917d224e12f424d84a923b6086c00b807522b60c2c01c40338066054c8e340338026478c8c88033035e482ca3280d701ee414c01891e3035e482c1ec8259088e057c01e91670af20582019c01323c606bc905946501ae15dc7ec9191043609644a4803181ea41f2010c14500fe15f40039019240a47a48ce806101de487c018921d006601540104033a33a40640198006806319d406f81b700b644ca010c0b501bd0076ae38d4c80270144010801d00020054018817b230e478c8dd800701ee03d482690770886055c85a805919c245840098563046a44c2018c0070042007408680f701ea00c4233867508ae00f401f82330da205f401a9053238e0a6c06b403f8d02168c01f857f046a174a01fc03d08ae09ec01a907d22ce035c8c88823238d00d60d6804b224d00c600e80f50042001c086823d031a5382010c049003b00742d88128803b007480d802120224b0c1594021803a406c0038e29202200bc159800b8afa002a00ec1590001002e0118009031a015c2564001a1e60004873800b003a000487380210062051487690fb01ea437c1af905e804300840058001003a439a005c00121ce002c01a857d21da071c87c92f71f9500d60058021a1f6070c876400b8002439c01880c2800b019c134400180020f6409c40018002016c21b800b07b23ae475d80051f9600d487680212202168c053809b085a00242bc93b9014202f43469105220616742b98f6f2706088a010c061000210dc010400580020014005c0010016010c01f400b87b2002a021c12321f500fe000807d008643ec2b481551d723aec21b810f0fd649e4111803f211a039c004407d82aa43ec7e5807d006a10dc97185bd021d000603e8001010703d4097407d800255b200ec001014e01f4782857d020602d2000c00101063f2c0d1801d21f64b0c8734083800243b409c81c31e0a43ea000c03121ce020c20f90fb21da048c00084432056437c1af80f120bd048e33690de810700c486f80c11f9643b403090e702e203bc87f91012806172c00c80828207014c45040318062106c20c84371f9643b403081228063106c7e58103211a00c4876841921f6164c879883121a208944b74103a1e643b420c90fb00a6040c21b90ed00c21064091d0fb0b2609a4879410390620fcc8688583104e199c87f40b9966a04d40914045804a01440228683039202e40c4863305ae005407f838d0b5216ac157827f0645034e005800901c605a42924047816602a406940458b9616fc07f8632802f011c02280250112005c0c4863302d60a9ca0d403980724e02080c0cd013a0142066cb6b16ae13fc09b83f102062da405280b915da0cd458c810101fe2d0c25e80cd11f22c12081c18716d60cd41978b19164e21345768319247a51f428e880516862c140818e64826f009459a8007067238dc56b4123ad8635fc2db8b3481cf05dcaf440e1826e0b2205dc205004602ec04d940301c102ee05d801101ca03d401180bb040a051433c8e0c8177081406180bb0046039c08a940301c208bca4f910c822b039402d8fdc81cf039406180bb00b6039c9df809b01e2106409d40e78186008c05d82052806038420d813a81c3039402d92a101e20302067c169061d02ee10280e50502008a041c0a727720664060407f884605ca032cdb1153e36646d98b430432367a02bc4870979014625e80068097060c82281ad209900f690891f5035a475a00cc03d001a20640db80190cf2168c07f808301bd00f60068819036e006433c927b069a0d3c0a185a301fe056c05d80c70ba624f434592c3004e08cc18f88108037163c6d640198b4601a400688190176006404792bb01c218ca00cc5a300d200f4054801b0096006200dc5a300d24bcc2be8114803301442d18069007a02a407e80d5002a003440c80bb0c5608dc00c80f901a20a940938271291e01fc0d3951d03021df43b88b80803302a400a80f30036015c00c81e90455006600c934f107e052a028c1b70b4601a401e80a901fa02cc00a800d10321b7c0708123071a4aec2f082371402014407c80190406506c0a5805680a34214a0d8f13022900f62d18069001a20640db803d01c2048c1c68149257617840478051002201741b082fb1e26108a028c1490022012e4188422807b168c034800d1032020407e804b007a15fc03287af03b201440c5404b801a20642d180e700d1006e025801b019d039e04080fd01aa02ec3198811011e08dc0f495ad03de029c00a81b7024e529402b80e7029a0d4c0839502823357a49a54033827e00cc8a2409dab86027432181192c0606220c7cc4110e62d5a0c3c39b104105fe1b88373157d040e08187c282fb169c70985d281ff03fc0a4417ba3c647c40ee91ba821b05f40864155a1e6077487d414788660282086c011021904e60c390ec818f02cc054807c815b029c231405f889a5ada00bc017277600440944017818203f40bf82b70946) (q (ReplayFast.packedGroup 6 0x2141588017029e00640a4812b0bb600da00cc005002a049c1454017810a001400380d5012e000c27683b7003203a404080410b060302008c003002e48c408583351a260094008801c802f002c19a8d13002e1dbc3b892410f865c4c15a8dd5004a001c0548def003a0fbc06a802a802f001c01a80a900160e6c04a40118036201c1f7400b8016007c00880fd000e04dc05481008017002c00b401f81fa009459a400b81fa009459a80fd169a004400195bd0ef221841b8801f0022000c07e8b6916860034005401fa6162d0a008c01501fa286a005c20f15d9000e0018025001635f400f81150bce37fc42f874d1dda359a005c007001602a406a80288017003400f8003004a002c06a80111856358c3d6876f000600946b980fd01b22cba008c003004a03f459a800b000600946b380d50dce007c00180250021002e373801f0006009407e800b1ace35bc59a801181da35fa005c011022a181430b8003004a03f4099814f01c2002a017c0251515008e1d4811e803f00540128a8b0007045400186110046179c00a802f0066007c021967110aa072c558402f800e000c08a826d008d000e0118003004f005455e40238006008c01381150c2203f40178b64804f04543088617004a025c04280410039008e00181150bce00540038023013a37b412e86b4804704542f380fd0046009c066802d0d6a37fc08b815710aa02dc6e5402d9bb65c4c3be88f51b91009e01180030069008e0118007008e00943968007008e02a408a867b0289008e07a93bc803f005455f4003803e00ec00181150bce03f40c3803f018a008c1eb8026804700ec07e8007003e016c01286590e5a031c00a80af0c56008a00fc007065e0ce401d8003022a179c016805b002a03f4370809700860e6c01f80c50c12046c01380a3146629f45e582d710860edc1e683af0d4e5ab400f9482804f010c1cd803f002a05fc1978335022e56f435a8771004e1f0c0d44043802a03f40b28117143500fe00a817f007e29146fc8abe807f045c15686b50586319201dc007022a185c01d832f007e025c06a8085008202a469f403f865e0cd419c8659000600ec00680152dba045401280fd0156061c01e83c30f821f0c3b895bb014628cc50d8ac114fa26ac031403d81fa0b0c15e8aed16fa319c6098c230f262ffa01dc1150c2e000c00a800d0dce00ec01e800f148a03b4633403d802a03f4576818714360c9c3d6403b893603f404b80850082053c62080008007000c01d800d01fa2d340078c4c804f009c6a7403b800604542f380fd169a5c4c3be92451b9237fc01940038076000c6e4403b808600ec01f8085022a1bc401e801100ba0e6c04a81150c0a1b7c2f3802d000e0124227848701762f5c04782d50289012636f8049090e034a024c007017608744e68bd6808700fc042800d0076312c0a081f8807f001c02d80c71b7100f600182bf000e02a401e80d5066a33f201ec007005302a408a842d277a560c07a80f300520512001c00305b100ee07e8b4c800703f45a680330736001c08a85e700b638e435a8dff12b622fc04f810b10aa0b140ab800324820604068884301f20bb45ba8bcd0116094408e40399bb60dc4add877910c20cbc3e58bdd1a7e2134629403586e203f45b28dc72b761dbc92097131ba900ce00a8aa8806300941b6402f866a344c1b880251bde0fbc00e8dc70f2656f42298cbc805737b442686cb01d656da013ccbf0b66346200bc0fd16c9004e5f783391afd003e280813501b90026007800900ee0392004c00f01ca002407e814d020e003c067814500b603cc092802300524efa004c07f000e003c1f4800926963b1c08380e3019200aa007c07f000e00c407e8007004e001c004934b004a01fc24381211d8e03f40178017028a15f400785cb0026270c00c872c801f051403f8831001e0064056400fad6205d2004c00900f60082004c0090066003c25580b300ee051403f857d000e23a403880fd098e139c4ff934f0d8a051a007c00f000d00ce004800700fe00c607c804f13fd0026072814500fe15f400388e900e2042403b8008805f053caee81072695009e20b89fe803f029c1238150802f014c06d80150231004e0038023015a3b1c007c12d13fd002e0088000800f001c0088005004e002c0038011000a04a2004c0cf0011002ea3c92c3017e51e495e800f011a001c03c8011097a017c01784a70025001604180050062005c033800b083e001490585930836471c7be808b010e023c07b803d20a5001607b8039002e002c20d80a9083e021c07e80f5029a00cc07d8067006a474c82c803b0886024c002801f047500e607a8017000201ac005841b083e022c043808f01ee023401c920b238e41f48298593007b00f421b8447242200fc3ef8216807f482c8c8879b0e8a3c5c61d916701ae161448485ab0d06013201ec093007615a48c882230fa21f5494287451cfa02c461d8253242252f406b403980d600cc01a91d320b200ec221809303ee001411d8131003f14f400f40358b260d7c03780048067420c836902302ba41c200bc00b0836107c8f19187237647c40ae80f72099002e25e801300160f6401981ad02f612a400b803500ea458201ac0130952005c019800b035a0f640bd9465226200548fc80350cb2461c103803923ee19d401e844100da) (ReplayFast.packedGroup 4 0x3c00886e70e5a0012008c001002a0024005801105e629140068abe8023000400a800f00220064560401180161f04920971300020054558400f800200540078017157e003c00480010006005407e80110f821f0c9209245145610ba008c001002a002400582f307ee2914a398a5c801f154400740098002009a002c005000e02a4004813c8003004400080251aed003e00380a9001e00746f180f5001205bca9a401d800a008200cc00b0046001a008c0010016000c012801501fa357c008817918625b0c501876f1922490408881051afe1c04055401180060094000800d1afa0f746b340018016000c01280070736004400080a9003202540098db3011e083c010825718cd006600380010152035400c800f13cd00660008011001e002c1cd80031bf20cbc19a80251a62332c25c81890bde0a82007c0070aa202a495786cb1386378c763854701210006000801900220dc4012872d001a002c19c8335065e007c01e94668003004407e800f0052000400e818e805303f400e814e801f0064008800b001a007c00797130efa1dc4ade8c4c803f0034012801501fa02aa00cc011002e006400ec00b07360ce419a802d1bf2006c14e80391289006e5e98cfb109a313200cc01700160e6c016832f1a6a0a7469f4017812e000c07e81b7001a))) (q (ReplayFast.packedGroup 3 0x14005802d100a0cbc19c8c53128a2f744268d3e8013003c00280070002002c00680cb014a00243b792412e260cbc4a280451a7e059c0f880fe801f001c000809d002a2b04554800f00322ac2007c00b0a061b7400281632e2604d424187852a3a1324315842b0159002600280032b7a31347a38d98800b00140188007000202740058003004a005407e89911afe35bc1d4813505ca188405c951d19b61df43c1800d07121dc4922886b1afa20e477692d91bfe3bd4648856d0d120262002c0070002027401280191afd000600a8005000200ba002c0090002002c00180150022001454f8ab114561decb894005804a) (q (ReplayFast.packedGroup 1 0xe0028003065e0cd419c8009001e002c1cd80070002027400a80fd005a0194402800d053a006c69a400d801e002407e80150006001c000809d00ca) (ReplayFast.packedGroup 0 0xe000404e8025000602a40028019002500160008e37000d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37477 : (runProg 6 (evenMask 217) (s37477,get4 s37477 0) p37477).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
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
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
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
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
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
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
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
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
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
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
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
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h12 h28 h44 h46 h60 h64 h72 h76 h80 h88 h99 h103 h104 h106 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u92 := (R u28 Z1413 28)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s37477 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3735,(R (R Z6849 u44 44) u99 99),(R u1 Z3 1)⟩,⟨Z986,Z4731,(R (R Z7800 u44 44) u104 104),Z986⟩,⟨Z1818,Z5430,Z1818,Z1818⟩,⟨Z2763,Z5980,Z2763,Z2763⟩⟩,⟨⟨(R u12 Z161 12),Z4138,(R (R Z7157 u44 44) u64 64),(R u12 Z161 12)⟩,⟨(R Z1147 u88 88),Z5137,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z2056 u8 8),Z5528,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨(R (R Z2890 u88 88) u104 104),Z6194,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4302 u60 60) u124 124),(R Z7394 u64 64),(R u65 Z440 65)⟩,⟨(R Z1357 u92 92),Z5230,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u45 Z2395 45),Z5638,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R Z3232 u64 64),(R (R Z6458 u88 88) u99 99),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z745 u16 16),Z4516,(R (R (R Z7653 u44 44) u88 88) u99 99),(R Z745 u16 16)⟩,⟨(R u93 Z1527 93),Z5329,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2553 113),Z5752,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3464,(R Z6632 u44 44),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3794,(R Z6894 u44 44),(R u65 Z28 65)⟩,⟨(R u28 Z1003 28),Z5074,(R (R Z7831 u44 44) u64 64),(R u28 Z1003 28)⟩,⟨(R (R Z1865 u99 99) u104 104),Z5450,(R (R Z1865 u99 99) u104 104),(R (R Z1865 u99 99) u104 104)⟩,⟨Z2782,Z6014,Z2782,Z2782⟩⟩,⟨⟨Z255,Z4176,(R Z7249 u104 104),Z255⟩,⟨Z1187,Z5163,Z1187,Z1187⟩,⟨(R Z2212 u44 44),(R Z5566 u106 106),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z2970 u60 60),(R Z6246 u88 88),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z502,Z4349,(R (R Z7511 u64 64) u88 88),Z502⟩,⟨(R Z1409 u92 92),(R Z5251 u106 106),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),Z5657,(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨Z3299,(R Z6533 u99 99),Z3299,Z3299⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z4553,(R Z7674 u88 88),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u29 Z1565 29),Z5357,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2591 49),Z5805,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3531,Z6682,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3847,(R Z6993 u104 104),(R u1 Z45 1)⟩,⟨(R (R Z1041 u88 88) u92 92),Z5093,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1936,(R Z5474 u106 106),Z1936,Z1936⟩,⟨Z2820,Z6062,Z2820,Z2820⟩⟩,⟨⟨(R u72 Z287 72),Z4216,(R Z7275 u44 44),(R u72 Z287 72)⟩,⟨Z1214,(R (R Z5191 u60 60) u124 124),Z1214,Z1214⟩,⟨(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R Z5585 u60 60) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124)⟩,⟨Z3037,Z6362,Z3037,Z3037⟩⟩,⟨⟨Z554,Z4384,(R Z7547 u44 44),Z554⟩,⟨(R u29 Z1471 29),Z5280,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u49 Z2505 49),Z5696,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3326,Z6564,Z3326,Z3326⟩⟩,⟨⟨Z920,Z4620,(R Z7743 u104 104),Z920⟩,⟨Z1606,(R Z5383 u106 106),Z1606,Z1606⟩,⟨Z2661,(R (R (R Z5844 u60 60) u106 106) u124 124),Z2661,Z2661⟩,⟨Z3614,(R Z6763 u64 64),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3879,(R Z7083 u88 88),(R u1 Z92 1)⟩,⟨Z1114,Z5114,Z1114,Z1114⟩,⟨(R u103 Z2023 103),(R (R Z5503 u60 60) u124 124),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2846,Z6114,Z2846,Z2846⟩⟩,⟨⟨(R u72 Z332 72),Z4254,(R Z7353 u99 99),(R u72 Z332 72)⟩,⟨(R u93 Z1299 93),Z5210,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2324 109),Z5608,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6414 u99 99),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4452,(R (R Z7604 u64 64) u99 99),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1494 93),Z5305,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2521 113),Z5724,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3373,(R Z6594 u99 99),Z3373,Z3373⟩⟩,⟨⟨Z957,Z4694,(R (R Z7771 u99 99) u104 104),Z957⟩,⟨Z1735,Z5408,Z1735,Z1735⟩,⟨(R u113 Z2719 113),(R (R Z5863 u60 60) u124 124),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3656,(R Z6810 u104 104),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3758,(R Z6854 u99 99),(R u1 Z11 1)⟩,⟨(R u28 Z991 28),Z5059,(R Z7804 u104 104),(R u28 Z991 28)⟩,⟨Z1824,Z5434,Z1824,Z1824⟩,⟨Z2770,Z5992,Z2770,Z2770⟩⟩,⟨⟨(R u72 Z179 72),Z4148,(R Z7180 u104 104),(R u72 Z179 72)⟩,⟨Z1155,Z5143,Z1155,Z1155⟩,⟨(R u109 Z2122 109),Z5533,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u49 Z2895 49),(R Z6202 u104 104),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z455,Z4312,(R Z7493 u104 104),Z455⟩,⟨(R u28 Z1368 28),Z5234,(R u28 Z1368 28),(R u28 Z1368 28)⟩,⟨(R u109 Z2411 109),Z5642,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3242,(R (R Z6466 u44 44) u88 88),Z3242,Z3242⟩⟩,⟨⟨(R u80 Z755 80),Z4529,(R (R (R Z7660 u44 44) u88 88) u104 104),(R u80 Z755 80)⟩,⟨(R u93 Z1531 93),Z5335,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2557 113),(R (R Z5776 u60 60) u124 124),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3489,(R (R Z6650 u44 44) u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3810,(R Z6916 u64 64),(R u65 Z32 65)⟩,⟨(R u28 Z1007 28),Z5079,Z7846,(R u28 Z1007 28)⟩,⟨(R (R Z1869 u99 99) u104 104),Z5455,(R (R Z1869 u99 99) u104 104),(R (R Z1869 u99 99) u104 104)⟩,⟨Z2786,(R Z6026 u64 64),Z2786,Z2786⟩⟩,⟨⟨Z266,Z4183,Z7254,Z266⟩,⟨(R Z1196 u88 88),(R (R (R Z5175 u60 60) u106 106) u124 124),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2225,(R Z5571 u106 106),Z2225,Z2225⟩,⟨(R Z2994 u124 124),(R Z6260 u99 99),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4356,(R (R Z7531 u99 99) u104 104),(R (R Z509 u76 76) u106 106)⟩,⟨(R u28 Z1414 28),Z5256,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨Z2473,Z5661,Z2473,Z2473⟩,⟨Z3310,(R Z6538 u104 104),Z3310,Z3310⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4576,(R (R Z7681 u64 64) u88 88),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1569 29),Z5367,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2612 113),Z5809,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3545,Z6696,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3854,(R Z7003 u99 99),(R u65 Z65 65)⟩,⟨(R u93 Z1076 93),Z5101,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1945 u46 46),Z5480,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u103 Z2827 103),(R Z6070 u104 104),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z291,Z4231,(R Z7286 u64 64),Z291⟩,⟨(R Z1224 u8 8),Z5195,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R (R u45 Z2312 45) u46 46),Z5594,(R (R u45 Z2312 45) u46 46),(R (R u45 Z2312 45) u46 46)⟩,⟨Z3043,(R Z6372 u104 104),Z3043,Z3043⟩⟩,⟨⟨Z558,Z4408,Z7559,Z558⟩,⟨(R u29 Z1476 29),(R Z5292 u106 106),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u113 Z2509 113),Z5700,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3333,(R (R Z6572 u99 99) u104 104),Z3333,Z3333⟩⟩,⟨⟨Z924,(R Z4660 u106 106),(R Z7748 u44 44),Z924⟩,⟨(R (R Z1654 u88 88) u92 92),Z5388,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨Z2670,(R (R (R Z5850 u60 60) u106 106) u124 124),Z2670,Z2670⟩,⟨Z3619,(R Z6772 u44 44),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3884,(R (R Z7110 u88 88) u104 104),(R u1 Z102 1)⟩,⟨Z1119,Z5118,Z1119,Z1119⟩,⟨(R (R u103 Z2027 103) u104 104),Z5508,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2853,(R Z6134 u99 99),Z2853,Z2853⟩⟩,⟨⟨(R u103 (R u72 Z336 72) 103),Z4262,(R (R Z7362 u99 99) u104 104),(R u103 (R u72 Z336 72) 103)⟩,⟨(R u28 Z1321 28),Z5217,(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨(R u109 Z2357 109),Z5615,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z6422 u44 44),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4463,(R Z7614 u44 44),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1499 93),(R (R Z5310 u60 60) u124 124),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2525 49),(R Z5737 u106 106),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3385,(R (R Z6600 u64 64) u99 99),Z3385,Z3385⟩⟩,⟨⟨Z967,(R (R Z4700 u60 60) u124 124),(R (R (R Z7781 u44 44) u64 64) u99 99),Z967⟩,⟨Z1751,(R (R Z5412 u60 60) u124 124),Z1751,Z1751⟩,⟨Z2736,(R (R Z5867 u60 60) u124 124),Z2736,Z2736⟩,⟨Z3689,(R (R Z6820 u88 88) u99 99),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3762,(R (R Z6862 u64 64) u104 104),(R u65 Z20 65)⟩,⟨Z995,Z5064,(R (R Z7811 u64 64) u104 104),Z995⟩,⟨Z1831,Z5439,Z1831,Z1831⟩,⟨Z2774,(R Z5998 u104 104),Z2774,Z2774⟩⟩,⟨⟨(R Z191 u76 76),(R Z4162 u106 106),(R Z7207 u104 104),(R Z191 u76 76)⟩,⟨Z1165,Z5148,Z1165,Z1165⟩,⟨Z2156,(R (R Z5539 u60 60) u124 124),Z2156,Z2156⟩,⟨(R u113 Z2933 113),Z6212,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z466,Z4326,(R Z7502 u88 88),Z466⟩,⟨Z1400,(R Z5240 u106 106),Z1400,Z1400⟩,⟨(R u109 Z2421 109),Z5646,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3259,(R Z6476 u88 88),Z3259,Z3259⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),(R (R Z4541 u60 60) u124 124),(R (R (R Z7666 u64 64) u88 88) u104 104),(R u80 (R u72 Z805 72) 80)⟩,⟨(R u93 Z1535 93),Z5342,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2577 49),(R (R Z5786 u60 60) u124 124),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3496,Z6658,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3823,(R Z6951 u104 104),(R u1 Z37 1)⟩,⟨Z1019,Z5084,Z1019,Z1019⟩,⟨(R u109 Z1906 109),(R (R Z5461 u60 60) u124 124),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2805,Z6036,Z2805,Z2805⟩⟩,⟨⟨(R Z270 u8 8),Z4192,(R Z7259 u99 99),(R Z270 u8 8)⟩,⟨Z1200,(R (R Z5180 u60 60) u124 124),Z1200,Z1200⟩,⟨(R Z2239 u99 99),Z5575,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z2999,Z6276,Z2999,Z2999⟩⟩,⟨⟨(R u12 Z516 12),Z4364,(R (R Z7538 u64 64) u99 99),(R u12 Z516 12)⟩,⟨(R u28 (R u12 Z1421 12) 28),Z5263,(R u28 (R u12 Z1421 12) 28),(R u28 (R u12 Z1421 12) 28)⟩,⟨(R Z2482 u104 104),(R (R Z5677 u60 60) u124 124),(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨(R Z3315 u124 124),Z6546,(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4595 u106 106),(R (R Z7733 u99 99) u104 104),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1583 93),Z5373,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2628,(R (R Z5814 u60 60) u124 124),Z2628,Z2628⟩,⟨Z3553,Z6721,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3866,(R Z7011 u104 104),(R u65 Z69 65)⟩,⟨Z1091,Z5105,Z1091,Z1091⟩,⟨Z1969,Z5495,Z1969,Z1969⟩,⟨Z2831,Z6080,Z2831,Z2831⟩⟩,⟨⟨Z300,(R (R Z4241 u60 60) u124 124),(R Z7319 u64 64),Z300⟩,⟨(R u29 Z1260 29),Z5202,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u109 Z2316 109),Z5599,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3047 u124 124),Z6386,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R Z562 u76 76),Z4417,(R Z7576 u88 88),(R Z562 u76 76)⟩,⟨(R u93 Z1486 93),(R Z5297 u106 106),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2513 113),(R (R Z5706 u60 60) u124 124),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3340,(R Z6578 u99 99),Z3340,Z3340⟩⟩,⟨⟨Z928,(R Z4668 u106 106),Z7754,Z928⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5399 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2677,(R (R Z5854 u60 60) u124 124),Z2677,Z2677⟩,⟨Z3635,(R Z6797 u99 99),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4128,(R Z7136 u64 64),(R u65 Z115 65)⟩,⟨Z1131,(R (R Z5124 u60 60) u124 124),Z1131,Z1131⟩,⟨Z2042,Z5516,Z2042,Z2042⟩,⟨(R Z2864 u64 64),Z6150,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u72 Z380 72),Z4274,(R Z7371 u104 104),(R u72 Z380 72)⟩,⟨Z1341,Z5221,Z1341,Z1341⟩,⟨(R u109 Z2364 109),(R (R Z5622 u60 60) u124 124),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3195,Z6430,Z3195,Z3195⟩⟩,⟨⟨(R (R Z694 u16 16) u46 46),Z4472,Z7625,(R (R Z694 u16 16) u46 46)⟩,⟨(R u29 Z1503 29),Z5317,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2529 49),Z5741,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3452,(R Z6608 u104 104),Z3452,Z3452⟩⟩,⟨⟨Z971,Z4716,(R (R Z7786 u64 64) u99 99),Z971⟩,⟨(R Z1762 u106 106),Z5417,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2749,(R (R Z5872 u60 60) u124 124),Z2749,Z2749⟩,⟨Z3708,(R (R Z6828 u64 64) u88 88),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3767,(R (R Z6868 u44 44) u64 64),(R u65 Z24 65)⟩,⟨Z999,Z5069,(R (R Z7822 u44 44) u64 64),Z999⟩,⟨Z1858,Z5443,Z1858,Z1858⟩,⟨Z2778,Z6006,Z2778,Z2778⟩⟩,⟨⟨(R u65 Z232 65),Z4168,(R Z7233 u88 88),(R u65 Z232 65)⟩,⟨Z1171,(R Z5158 u106 106),Z1171,Z1171⟩,⟨(R (R Z2162 u44 44) u46 46),(R (R Z5548 u60 60) u124 124),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨Z2952,Z6224,Z2952,Z2952⟩⟩,⟨⟨(R u12 Z475 12),Z4336,(R Z7506 u88 88),(R u12 Z475 12)⟩,⟨Z1404,(R (R Z5244 u60 60) u124 124),Z1404,Z1404⟩,⟨Z2435,(R (R Z5650 u60 60) u124 124),Z2435,Z2435⟩,⟨Z3292,(R Z6486 u88 88),Z3292,Z3292⟩⟩,⟨⟨(R u80 Z813 80),Z4546,(R (R Z7670 u44 44) u88 88),(R u80 Z813 80)⟩,⟨(R u29 Z1555 29),Z5348,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2587 49),(R (R (R Z5799 u60 60) u106 106) u124 124),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3505,(R Z6672 u64 64),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3829,(R (R Z6974 u88 88) u104 104),(R u1 Z41 1)⟩,⟨(R (R Z1037 u88 88) u92 92),Z5089,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1925,Z5467,Z1925,Z1925⟩,⟨(R u103 Z2816 103),Z6050,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z282,Z4203,(R Z7266 u104 104),Z282⟩,⟨Z1206,(R (R Z5184 u60 60) u124 124),Z1206,Z1206⟩,⟨(R (R Z2290 u76 76) u106 106),Z5579,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨Z3016,(R Z6290 u64 64),Z3016,Z3016⟩⟩,⟨⟨Z531,Z4374,(R Z7542 u104 104),Z531⟩,⟨(R u28 (R u12 Z1430 12) 28),Z5267,(R u28 (R u12 Z1430 12) 28),(R u28 (R u12 Z1430 12) 28)⟩,⟨(R u49 Z2495 49),(R Z5692 u106 106),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3319,Z6554,Z3319,Z3319⟩⟩,⟨⟨Z904,Z4608,(R Z7737 u99 99),Z904⟩,⟨(R u93 Z1593 93),Z5378,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R Z2652 u60 60),(R (R (R Z5840 u60 60) u106 106) u124 124),(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3591,(R Z6755 u99 99),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z88,Z3875,(R Z7026 u64 64),Z88⟩,⟨Z1107,Z5110,Z1107,Z1107⟩,⟨(R Z1974 u104 104),Z5499,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2840,Z6088,Z2840,Z2840⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z4247,(R (R Z7336 u44 44) u88 88),(R (R Z323 u8 8) u39 39)⟩,⟨(R u93 Z1286 93),Z5206,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2320 109),Z5604,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3051,(R Z6402 u88 88),Z3051,Z3051⟩⟩,⟨⟨(R u28 (R u12 Z573 12) 28),Z4436,(R Z7590 u44 44),(R u28 (R u12 Z573 12) 28)⟩,⟨(R u93 Z1490 93),Z5301,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2517 113),(R Z5718 u106 106),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3353,(R Z6586 u99 99),Z3353,Z3353⟩⟩,⟨⟨Z934,(R (R Z4684 u60 60) u124 124),(R Z7765 u64 64),Z934⟩,⟨Z1712,Z5403,Z1712,Z1712⟩,⟨(R u49 Z2682 49),Z5859,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3644,(R Z6805 u64 64),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4133,(R (R Z7145 u44 44) u104 104),(R u65 Z126 65)⟩,⟨(R Z1143 u88 88),Z5132,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R (R Z2052 u8 8) u39 39),Z5520,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨Z2871,Z6178,Z2871,Z2871⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),(R Z4288 u106 106),(R (R Z7382 u44 44) u64 64),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨Z1353,Z5225,Z1353,Z1353⟩,⟨(R u45 Z2383 45),(R Z5634 u106 106),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3207,Z6444,Z3207,Z3207⟩⟩,⟨⟨(R u80 Z710 80),(R (R Z4504 u60 60) u124 124),(R (R Z7645 u44 44) u88 88),(R u80 Z710 80)⟩,⟨(R u29 Z1507 29),Z5322,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2549 113),Z5748,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3458,(R Z6618 u104 104),Z3458,Z3458⟩⟩,⟨⟨Z982,(R (R Z4724 u60 60) u124 124),(R (R Z7796 u64 64) u99 99),Z982⟩,⟨(R Z1787 u39 39),Z5422,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2754,Z5958,Z2754,Z2754⟩,⟨Z3718,Z6842,Z3718,Z3718⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3737,(R Z6850 u99 99),(R u1 Z4 1)⟩,⟨Z988,Z4732,(R (R Z7801 u44 44) u104 104),Z988⟩,⟨Z1819,Z5431,Z1819,Z1819⟩,⟨Z2764,(R Z5982 u88 88),Z2764,Z2764⟩⟩,⟨⟨(R Z164 u8 8),Z4143,(R Z7162 u64 64),(R Z164 u8 8)⟩,⟨Z1148,Z5139,Z1148,Z1148⟩,⟨(R u45 Z2084 45),(R (R Z5529 u60 60) u124 124),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R Z2891 u88 88) u104 104),Z6196,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4304 u60 60) u124 124),(R Z7396 u64 64),(R u65 Z441 65)⟩,⟨Z1358,Z5231,Z1358,Z1358⟩,⟨(R u45 Z2398 45),Z5639,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R Z3234 u64 64),(R (R Z6460 u88 88) u99 99),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z746 u16 16),Z4520,(R (R Z7654 u88 88) u99 99),(R Z746 u16 16)⟩,⟨(R u93 Z1528 93),Z5330,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2554 113),Z5757,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3465,(R Z6636 u44 44),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3795,(R Z6900 u64 64),(R u65 Z29 65)⟩,⟨(R u28 Z1004 28),Z5075,Z7833,(R u28 Z1004 28)⟩,⟨(R (R Z1866 u99 99) u104 104),(R (R Z5451 u60 60) u124 124),(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨Z2783,Z6016,Z2783,Z2783⟩⟩,⟨⟨Z256,(R (R Z4178 u60 60) u124 124),(R Z7250 u44 44),Z256⟩,⟨Z1190,(R Z5172 u106 106),Z1190,Z1190⟩,⟨Z2219,(R Z5567 u106 106),Z2219,Z2219⟩,⟨Z2979,(R Z6248 u88 88),Z2979,Z2979⟩⟩,⟨⟨(R Z506 u76 76),Z4350,(R Z7523 u104 104),(R Z506 u76 76)⟩,⟨(R Z1410 u92 92),Z5253,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),Z5658,(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3304,(R Z6534 u99 99),Z3304,Z3304⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4556,(R (R Z7677 u64 64) u88 88),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1566 29),Z5358,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2602 113),Z5806,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3536,Z6683,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3848,(R Z6994 u44 44),(R u65 Z62 65)⟩,⟨Z1042,Z5096,Z1042,Z1042⟩,⟨Z1937,Z5476,Z1937,Z1937⟩,⟨(R u103 Z2821 103),Z6064,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u72 Z288 72),Z4220,(R (R Z7277 u44 44) u64 64),(R u72 Z288 72)⟩,⟨Z1216,Z5192,Z1216,Z1216⟩,⟨(R u45 Z2302 45),Z5586,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3038,(R Z6366 u99 99),Z3038,Z3038⟩⟩,⟨⟨Z555,Z4388,(R Z7549 u44 44),Z555⟩,⟨(R u29 Z1472 29),(R (R Z5282 u60 60) u124 124),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u113 Z2506 113),Z5697,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3327,(R Z6566 u64 64),Z3327,Z3327⟩⟩,⟨⟨Z921,(R Z4652 u106 106),(R Z7744 u104 104),Z921⟩,⟨(R (R Z1630 u16 16) u64 64),Z5385,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨Z2664,(R Z5845 u106 106),Z2664,Z2664⟩,⟨Z3615,Z6766,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3880,(R Z7087 u104 104),(R u1 Z99 1)⟩,⟨Z1116,Z5115,Z1116,Z1116⟩,⟨(R (R u103 (R Z2024 u99 99) 103) u104 104),Z5505,(R (R u103 (R Z2024 u99 99) 103) u104 104),(R (R u103 (R Z2024 u99 99) 103) u104 104)⟩,⟨Z2847,Z6118,Z2847,Z2847⟩⟩,⟨⟨(R u103 (R u72 Z333 72) 103),Z4256,(R Z7354 u104 104),(R u103 (R u72 Z333 72) 103)⟩,⟨Z1307,Z5211,Z1307,Z1307⟩,⟨(R u109 Z2325 109),(R Z5610 u106 106),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6416 u99 99),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4457 u60 60) u124 124),(R (R Z7605 u44 44) u104 104),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1495 93),Z5306,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2522,(R Z5732 u106 106),Z2522,Z2522⟩,⟨Z3375,(R Z6596 u99 99),Z3375,Z3375⟩⟩,⟨⟨Z958,Z4696,(R (R (R Z7775 u64 64) u99 99) u104 104),Z958⟩,⟨Z1736,(R (R Z5409 u60 60) u124 124),Z1736,Z1736⟩,⟨(R u113 Z2720 113),Z5864,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3672,(R Z6811 u44 44),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3759,(R (R Z6855 u64 64) u99 99),(R u1 Z16 1)⟩,⟨Z992,Z5060,(R (R Z7807 u64 64) u104 104),Z992⟩,⟨Z1825,(R Z5436 u106 106),Z1825,Z1825⟩,⟨Z2771,(R Z5993 u99 99),Z2771,Z2771⟩⟩,⟨⟨(R u72 Z180 72),Z4152,(R Z7181 u44 44),(R u72 Z180 72)⟩,⟨Z1158,(R (R Z5145 u60 60) u124 124),Z1158,Z1158⟩,⟨(R u109 Z2128 109),(R Z5535 u106 106),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u113 Z2921 113),(R Z6204 u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z459,Z4317,(R Z7494 u44 44),Z459⟩,⟨(R u28 Z1369 28),Z5235,(R u28 Z1369 28),(R u28 Z1369 28)⟩,⟨(R u109 Z2412 109),Z5643,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3243,(R Z6470 u88 88),Z3243,Z3243⟩⟩,⟨⟨(R u80 Z756 80),Z4532,(R (R Z7661 u88 88) u104 104),(R u80 Z756 80)⟩,⟨(R u93 Z1532 93),(R (R Z5337 u60 60) u124 124),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2558 113),Z5778,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3491,(R (R Z6652 u44 44) u64 64),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3811,(R Z6931 u64 64),(R u65 Z34 65)⟩,⟨Z1008,(R Z5081 u106 106),(R Z7847 u64 64),Z1008⟩,⟨Z1871,Z5458,Z1871,Z1871⟩,⟨Z2787,(R Z6028 u64 64),Z2787,Z2787⟩⟩,⟨⟨Z267,Z4184,(R Z7256 u64 64),Z267⟩,⟨(R Z1197 u88 88),(R Z5177 u106 106),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2231,Z5572,Z2231,Z2231⟩,⟨(R (R Z2995 u106 106) u124 124),(R Z6268 u44 44),(R (R Z2995 u106 106) u124 124),(R (R Z2995 u106 106) u124 124)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R Z4358 u60 60) u124 124),(R (R Z7532 u44 44) u99 99),(R (R Z511 u76 76) u106 106)⟩,⟨(R u28 (R u12 Z1416 12) 28),Z5257,(R u28 (R u12 Z1416 12) 28),(R u28 (R u12 Z1416 12) 28)⟩,⟨(R u80 Z2474 80),Z5662,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨(R Z3311 u124 124),(R Z6540 u104 104),(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4578 u60 60) u124 124),(R (R Z7684 u64 64) u88 88),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1580 93),Z5368,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2614 113),Z5810,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3546,(R Z6700 u64 64),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3855,(R Z7004 u99 99),(R u65 Z66 65)⟩,⟨(R u93 Z1077 93),Z5102,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1948 u46 46),(R Z5488 u106 106),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2828,(R Z6072 u104 104),Z2828,Z2828⟩⟩,⟨⟨Z292,Z4232,(R Z7308 u88 88),Z292⟩,⟨(R Z1227 u8 8),Z5196,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u109 Z2313 109),(R (R Z5595 u60 60) u124 124),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3044,Z6378,Z3044,Z3044⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z4410 u60 60) u124 124),(R (R Z7570 u88 88) u104 104),(R Z559 u76 76)⟩,⟨(R u29 Z1483 29),(R Z5294 u106 106),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u113 Z2510 113),Z5701,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3335,(R (R Z6573 u44 44) u99 99),Z3335,Z3335⟩⟩,⟨⟨Z925,(R (R (R Z4662 u60 60) u106 106) u124 124),(R Z7749 u44 44),Z925⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5389,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2673,(R (R (R Z5851 u60 60) u106 106) u124 124),Z2673,Z2673⟩,⟨Z3620,(R Z6778 u64 64),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3885,(R (R Z7111 u44 44) u88 88),(R u1 Z103 1)⟩,⟨Z1120,Z5121,Z1120,Z1120⟩,⟨(R (R u103 (R Z2028 u99 99) 103) u104 104),Z5512,(R (R u103 (R Z2028 u99 99) 103) u104 104),(R (R u103 (R Z2028 u99 99) 103) u104 104)⟩,⟨Z2856,(R Z6136 u99 99),Z2856,Z2856⟩⟩,⟨⟨(R u103 Z342 103),Z4270,(R Z7364 u99 99),(R u103 Z342 103)⟩,⟨(R u28 Z1322 28),Z5218,(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨(R u109 Z2358 109),(R Z5618 u106 106),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z6424 u44 44),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4468,(R Z7615 u44 44),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1500,(R (R Z5311 u60 60) u124 124),Z1500,Z1500⟩,⟨(R u49 Z2526 49),Z5738,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3430,(R (R Z6602 u44 44) u104 104),Z3430,Z3430⟩⟩,⟨⟨Z968,Z4701,(R Z7782 u99 99),Z968⟩,⟨(R Z1759 u106 106),Z5413,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2742,Z5868,Z2742,Z2742⟩,⟨Z3690,(R (R Z6821 u88 88) u104 104),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3763,(R Z6863 u44 44),(R u65 Z21 65)⟩,⟨Z996,(R Z5066 u106 106),(R (R Z7814 u64 64) u104 104),Z996⟩,⟨Z1834,(R (R Z5440 u60 60) u124 124),Z1834,Z1834⟩,⟨Z2775,(R Z6000 u104 104),Z2775,Z2775⟩⟩,⟨⟨(R u1 Z195 1),(R Z4163 u106 106),(R Z7208 u44 44),(R u1 Z195 1)⟩,⟨Z1167,(R Z5150 u106 106),Z1167,Z1167⟩,⟨(R (R Z2157 u44 44) u46 46),Z5540,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨(R u113 Z2934 113),Z6214,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u12 Z470 12),Z4328,(R (R Z7503 u88 88) u99 99),(R u12 Z470 12)⟩,⟨Z1401,Z5241,Z1401,Z1401⟩,⟨(R u109 (R u103 Z2422 103) 109),(R (R Z5647 u60 60) u124 124),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3260,(R Z6478 u88 88),Z3260,Z3260⟩⟩,⟨⟨(R u80 Z807 80),(R (R Z4542 u60 60) u124 124),(R (R Z7667 u44 44) u88 88),(R u80 Z807 80)⟩,⟨(R u93 Z1536 93),Z5343,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2578 49),(R (R Z5787 u60 60) u124 124),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3498,Z6660,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3825,(R Z6952 u44 44),(R u1 Z38 1)⟩,⟨Z1025,(R (R Z5085 u60 60) u124 124),Z1025,Z1025⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5463,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2809,Z6038,Z2809,Z2809⟩⟩,⟨⟨(R u72 Z275 72),Z4196,(R Z7262 u99 99),(R u72 Z275 72)⟩,⟨Z1202,Z5181,Z1202,Z1202⟩,⟨(R Z2240 u99 99),Z5576,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z3011,Z6278,Z3011,Z3011⟩⟩,⟨⟨(R u12 Z518 12),Z4368,(R (R Z7539 u44 44) u104 104),(R u12 Z518 12)⟩,⟨(R u28 Z1424 28),Z5264,(R u28 Z1424 28),(R u28 Z1424 28)⟩,⟨(R u49 Z2490 49),(R Z5688 u106 106),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3316 u124 124),Z6548,(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨Z883,(R Z4596 u106 106),(R (R Z7734 u44 44) u99 99),Z883⟩,⟨(R u93 Z1590 93),(R Z5375 u106 106),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2649 u60 60),(R (R Z5815 u60 60) u124 124),(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3559,(R Z6722 u99 99),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3868,(R (R Z7015 u64 64) u104 104),(R u65 Z70 65)⟩,⟨Z1095,Z5106,Z1095,Z1095⟩,⟨(R Z1971 u104 104),(R (R Z5496 u60 60) u124 124),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u103 Z2832 103),Z6082,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z314,(R (R Z4242 u60 60) u124 124),(R Z7320 u88 88),Z314⟩,⟨(R u29 Z1261 29),Z5203,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u109 Z2317 109),(R Z5601 u106 106),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3048 u124 124),Z6392,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R Z563 u76 76),Z4420,(R (R Z7577 u64 64) u88 88),(R Z563 u76 76)⟩,⟨(R u93 Z1487 93),Z5298,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2514 113),Z5707,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3341,(R Z6580 u99 99),Z3341,Z3341⟩⟩,⟨⟨Z931,(R Z4671 u106 106),(R Z7758 u64 64),Z931⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5400 u60 60) u106 106) u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2678 u124 124),Z5856,(R Z2678 u124 124),(R Z2678 u124 124)⟩,⟨Z3639,(R Z6798 u104 104),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4130,(R (R Z7138 u44 44) u99 99),(R u65 Z116 65)⟩,⟨Z1139,Z5125,Z1139,Z1139⟩,⟨Z2044,Z5517,Z2044,Z2044⟩,⟨(R Z2865 u64 64),Z6154,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4276,(R (R Z7376 u64 64) u104 104),(R u80 (R u72 Z381 72) 80)⟩,⟨Z1342,Z5222,Z1342,Z1342⟩,⟨(R u109 Z2365 109),Z5623,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3201,Z6432,Z3201,Z3201⟩⟩,⟨⟨(R (R Z695 u16 16) u46 46),Z4476,(R Z7629 u64 64),(R (R Z695 u16 16) u46 46)⟩,⟨(R u29 Z1504 29),Z5318,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2530 49),Z5742,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3454,(R Z6610 u104 104),Z3454,Z3454⟩⟩,⟨⟨Z972,Z4720,(R Z7789 u99 99),Z972⟩,⟨(R Z1763 u106 106),Z5418,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2750,(R Z5907 u88 88),Z2750,Z2750⟩,⟨Z3710,(R Z6839 u99 99),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3771,(R Z6873 u64 64),(R u65 Z25 65)⟩,⟨(R u28 Z1000 28),(R (R Z5070 u60 60) u124 124),(R Z7825 u44 44),(R u28 Z1000 28)⟩,⟨Z1859,(R Z5447 u106 106),Z1859,Z1859⟩,⟨Z2779,Z6008,Z2779,Z2779⟩⟩,⟨⟨(R u65 Z233 65),Z4171,(R Z7235 u88 88),(R u65 Z233 65)⟩,⟨Z1172,Z5159,Z1172,Z1172⟩,⟨Z2189,Z5554,Z2189,Z2189⟩,⟨Z2963,(R Z6230 u64 64),Z2963,Z2963⟩⟩,⟨⟨Z476,(R Z4342 u106 106),(R Z7507 u88 88),Z476⟩,⟨Z1406,Z5245,Z1406,Z1406⟩,⟨(R (R (R Z2456 u44 44) u46 46) u64 64),(R (R Z5651 u60 60) u124 124),(R (R (R Z2456 u44 44) u46 46) u64 64),(R (R (R Z2456 u44 44) u46 46) u64 64)⟩,⟨Z3293,(R Z6488 u88 88),Z3293,Z3293⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z4547,(R (R Z7671 u44 44) u88 88),(R u80 (R u72 Z817 72) 80)⟩,⟨(R u29 Z1556 29),(R (R Z5349 u60 60) u124 124),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2588 49),(R Z5800 u106 106),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3506,Z6676,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3830,(R (R Z6975 u44 44) u88 88),(R u1 Z42 1)⟩,⟨(R Z1038 u88 88),Z5090,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1928,Z5469,Z1928,Z1928⟩,⟨Z2817,Z6052,Z2817,Z2817⟩⟩,⟨⟨(R u72 Z284 72),Z4207,(R Z7269 u104 104),(R u72 Z284 72)⟩,⟨Z1208,Z5186,Z1208,Z1208⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),Z5580,(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,⟨Z3017,(R Z6292 u64 64),Z3017,Z3017⟩⟩,⟨⟨Z538,Z4378,(R Z7543 u104 104),Z538⟩,⟨(R (R u28 Z1435 28) u60 60),(R (R Z5274 u60 60) u124 124),(R (R u28 Z1435 28) u60 60),(R (R u28 Z1435 28) u60 60)⟩,⟨(R u49 Z2497 49),Z5693,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3320,Z6556,Z3320,Z3320⟩⟩,⟨⟨Z906,(R (R Z4609 u60 60) u124 124),(R (R Z7740 u64 64) u99 99),Z906⟩,⟨(R u93 Z1594 93),(R (R Z5379 u60 60) u124 124),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R Z2653 u60 60),(R Z5841 u106 106),(R Z2653 u60 60),(R Z2653 u60 60)⟩,⟨Z3594,(R Z6756 u104 104),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3876,Z7029,(R u1 Z89 1)⟩,⟨Z1108,Z5111,Z1108,Z1108⟩,⟨Z1975,(R (R Z5500 u60 60) u124 124),Z1975,Z1975⟩,⟨Z2841,Z6092,Z2841,Z2841⟩⟩,⟨⟨(R u72 Z328 72),Z4248,(R Z7338 u88 88),(R u72 Z328 72)⟩,⟨(R u93 Z1287 93),Z5207,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2321 109),(R (R Z5605 u60 60) u124 124),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6404 u88 88),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u28 (R u12 Z579 12) 28),(R Z4442 u106 106),(R Z7596 u64 64),(R u28 (R u12 Z579 12) 28)⟩,⟨(R u93 Z1491 93),Z5302,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2518 113),Z5719,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3357,(R Z6588 u99 99),Z3357,Z3357⟩⟩,⟨⟨Z936,Z4687,(R Z7768 u64 64),Z936⟩,⟨Z1723,Z5404,Z1723,Z1723⟩,⟨(R u113 Z2708 113),(R (R Z5860 u60 60) u124 124),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3645,(R Z6806 u88 88),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4135,(R Z7148 u104 104),(R u65 Z128 65)⟩,⟨(R Z1144 u88 88),Z5133,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R (R Z2053 u8 8) u39 39),Z5521,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨Z2877,Z6180,Z2877,Z2877⟩⟩,⟨⟨Z406,Z4293,(R Z7387 u64 64),Z406⟩,⟨(R Z1354 u92 92),Z5226,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u45 Z2385 45),(R (R (R Z5635 u60 60) u106 106) u124 124),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3208,(R Z6448 u64 64),Z3208,Z3208⟩⟩,⟨⟨Z715,Z4507,(R Z7646 u88 88),Z715⟩,⟨(R u29 Z1508 29),Z5323,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2550 113),Z5749,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3460,(R Z6620 u104 104),Z3460,Z3460⟩⟩,⟨⟨Z983,(R (R Z4726 u60 60) u124 124),(R (R Z7797 u44 44) u104 104),Z983⟩,⟨(R Z1788 u39 39),Z5425,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2755,Z5964,Z2755,Z2755⟩,⟨Z3719,Z6843,Z3719,Z3719⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3741,(R Z6851 u99 99),(R u1 Z7 1)⟩,⟨Z989,Z5057,(R (R (R Z7802 u44 44) u64 64) u104 104),Z989⟩,⟨Z1821,Z5432,Z1821,Z1821⟩,⟨Z2768,(R Z5984 u88 88),Z2768,Z2768⟩⟩,⟨⟨(R u72 Z173 72),Z4146,Z7165,(R u72 Z173 72)⟩,⟨Z1151,(R Z5141 u106 106),Z1151,Z1151⟩,⟨(R u45 Z2095 45),Z5530,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R (R Z2892 u88 88) u104 104),(R Z6198 u99 99),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z446 65),Z4308,(R Z7397 u64 64),(R u65 Z446 65)⟩,⟨(R Z1359 u92 92),(R (R Z5232 u60 60) u124 124),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u109 Z2409 109),(R (R Z5640 u60 60) u124 124),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R Z3235 u64 64),(R (R Z6462 u88 88) u104 104),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4527 u106 106),(R (R Z7655 u88 88) u99 99),(R Z747 u16 16)⟩,⟨(R u93 Z1529 93),(R Z5333 u106 106),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2555 113),(R (R Z5758 u60 60) u124 124),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3467,(R Z6648 u44 44),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3799,Z6907,(R u65 Z30 65)⟩,⟨Z1005,Z5076,Z7835,Z1005⟩,⟨(R (R Z1867 u99 99) u104 104),Z5452,(R (R Z1867 u99 99) u104 104),(R (R Z1867 u99 99) u104 104)⟩,⟨Z2784,Z6018,Z2784,Z2784⟩⟩,⟨⟨Z264,(R (R Z4179 u60 60) u124 124),Z7251,Z264⟩,⟨Z1193,(R Z5173 u106 106),Z1193,Z1193⟩,⟨Z2221,(R (R (R Z5569 u60 60) u106 106) u124 124),Z2221,Z2221⟩,⟨Z2990,Z6256,Z2990,Z2990⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4352,(R Z7524 u44 44),(R (R Z507 u76 76) u106 106)⟩,⟨(R Z1411 u92 92),Z5254,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u80 Z2468 80),Z5659,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3305,(R Z6536 u99 99),Z3305,Z3305⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4564 u106 106),(R Z7678 u88 88),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1567 29),(R (R Z5360 u60 60) u124 124),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2603 113),Z5807,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3538,Z6684,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3850,(R Z7000 u64 64),(R u65 Z63 65)⟩,⟨(R u29 Z1044 29),(R (R Z5099 u60 60) u124 124),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1940,Z5477,Z1940,Z1940⟩,⟨Z2822,(R Z6066 u99 99),Z2822,Z2822⟩⟩,⟨⟨(R u72 Z289 72),(R Z4227 u106 106),Z7280,(R u72 Z289 72)⟩,⟨Z1219,Z5193,Z1219,Z1219⟩,⟨(R u45 Z2303 45),Z5587,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3041,(R Z6368 u99 99),Z3041,Z3041⟩⟩,⟨⟨Z556,Z4400,(R (R Z7551 u44 44) u64 64),Z556⟩,⟨(R u29 Z1474 29),Z5283,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u113 Z2507 113),Z5698,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3328,(R Z6568 u64 64),Z3328,Z3328⟩⟩,⟨⟨Z922,(R Z4656 u106 106),(R Z7745 u104 104),Z922⟩,⟨(R u80 Z1642 80),Z5386,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2666,(R Z5846 u106 106),Z2666,Z2666⟩,⟨Z3617,(R Z6770 u99 99),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3881,(R Z7099 u104 104),(R u1 Z100 1)⟩,⟨Z1117,Z5116,Z1117,Z1117⟩,⟨(R (R u103 (R Z2025 u99 99) 103) u104 104),(R (R Z5506 u60 60) u124 124),(R (R u103 (R Z2025 u99 99) 103) u104 104),(R (R u103 (R Z2025 u99 99) 103) u104 104)⟩,⟨Z2850,(R Z6124 u88 88),Z2850,Z2850⟩⟩,⟨⟨(R u72 Z334 72),Z4258,Z7356,(R u72 Z334 72)⟩,⟨(R u28 Z1309 28),Z5213,(R u28 Z1309 28),(R u28 Z1309 28)⟩,⟨(R u109 Z2326 109),Z5611,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6418 u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4458 u60 60) u124 124),(R Z7608 u104 104),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1496 93),(R (R Z5307 u60 60) u124 124),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2523 49),(R Z5733 u106 106),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3378,(R (R Z6598 u64 64) u99 99),Z3378,Z3378⟩⟩,⟨⟨Z959,(R (R Z4697 u60 60) u124 124),(R (R Z7776 u44 44) u99 99),Z959⟩,⟨Z1737,Z5410,Z1737,Z1737⟩,⟨Z2731,Z5865,Z2731,Z2731⟩,⟨Z3675,Z6812,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3760,(R (R Z6856 u44 44) u104 104),(R u1 Z18 1)⟩,⟨Z993,Z5061,(R Z7808 u104 104),Z993⟩,⟨Z1828,Z5437,Z1828,Z1828⟩,⟨Z2772,(R Z5994 u99 99),Z2772,Z2772⟩⟩,⟨⟨Z183,Z4155,(R Z7187 u64 64),Z183⟩,⟨Z1160,Z5146,Z1160,Z1160⟩,⟨(R Z2133 u106 106),Z5536,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2927 113),(R Z6206 u44 44),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u12 Z460 12),Z4318,Z7495,(R u12 Z460 12)⟩,⟨(R u28 Z1370 28),Z5236,(R u28 Z1370 28),(R u28 Z1370 28)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z5644 u60 60) u124 124),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3245,(R Z6472 u88 88),Z3245,Z3245⟩⟩,⟨⟨(R u80 Z758 80),Z4538,(R (R Z7662 u88 88) u104 104),(R u80 Z758 80)⟩,⟨(R u93 Z1533 93),Z5338,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2575,(R (R Z5780 u60 60) u124 124),Z2575,Z2575⟩,⟨Z3493,Z6654,Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z35,Z3813,(R Z6947 u88 88),Z35⟩,⟨(R u28 Z1009 28),Z5082,(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5459,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2796,Z6032,Z2796,Z2796⟩⟩,⟨⟨(R Z268 u8 8),Z4187,(R (R Z7257 u99 99) u104 104),(R Z268 u8 8)⟩,⟨(R Z1198 u88 88),Z5178,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z2236 u99 99),Z5573,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R (R Z2996 u106 106) u124 124),Z6272,(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨Z512,(R (R Z4360 u60 60) u124 124),(R Z7533 u99 99),Z512⟩,⟨(R u28 Z1418 28),(R Z5261 u106 106),(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R u80 Z2477 80),(R (R Z5669 u60 60) u124 124),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨(R Z3312 u124 124),(R Z6542 u44 44),(R Z3312 u124 124),(R Z3312 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4580 u60 60) u124 124),(R (R Z7686 u64 64) u88 88),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1581 93),Z5369,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2616 113),(R (R Z5811 u60 60) u124 124),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3547,(R Z6708 u64 64),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3857,(R (R Z7008 u64 64) u99 99),(R u65 Z67 65)⟩,⟨(R u93 Z1082 93),Z5103,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1956,(R (R (R Z5491 u60 60) u106 106) u124 124),Z1956,Z1956⟩,⟨(R u103 Z2829 103),(R Z6074 u44 44),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z293,Z4235,(R Z7312 u104 104),Z293⟩,⟨Z1254,Z5198,Z1254,Z1254⟩,⟨(R u109 Z2314 109),Z5596,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3045,Z6380,Z3045,Z3045⟩⟩,⟨⟨(R Z560 u76 76),(R (R Z4412 u60 60) u124 124),(R (R Z7571 u44 44) u88 88),(R Z560 u76 76)⟩,⟨(R u93 Z1484 93),(R (R (R Z5295 u60 60) u106 106) u124 124),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2511 113),(R (R Z5702 u60 60) u124 124),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3337,(R (R Z6574 u44 44) u99 99),Z3337,Z3337⟩⟩,⟨⟨Z926,(R (R (R Z4663 u60 60) u106 106) u124 124),(R Z7750 u44 44),Z926⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5397 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2675 u124 124),(R Z5852 u106 106),(R Z2675 u124 124),(R Z2675 u124 124)⟩,⟨Z3632,Z6793,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4123,(R (R Z7117 u64 64) u88 88),(R u1 Z104 1)⟩,⟨Z1121,Z5122,Z1121,Z1121⟩,⟨(R u103 (R Z2029 u99 99) 103),(R Z5514 u106 106),(R u103 (R Z2029 u99 99) 103),(R u103 (R Z2029 u99 99) 103)⟩,⟨Z2859,(R Z6140 u104 104),Z2859,Z2859⟩⟩,⟨⟨(R u103 Z345 103),Z4272,(R (R Z7369 u64 64) u99 99),(R u103 Z345 103)⟩,⟨(R u28 Z1323 28),(R (R Z5219 u60 60) u124 124),(R u28 Z1323 28),(R u28 Z1323 28)⟩,⟨(R u109 Z2359 109),Z5620,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R (R Z3182 u46 46) u64 64),Z6426,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨Z671,Z4469,(R (R Z7617 u44 44) u64 64),Z671⟩,⟨(R u29 Z1501 29),Z5312,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2527 49),Z5739,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3434,(R (R Z6604 u44 44) u104 104),Z3434,Z3434⟩⟩,⟨⟨Z969,Z4704,(R Z7783 u99 99),Z969⟩,⟨(R Z1760 u106 106),(R (R Z5415 u60 60) u124 124),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2743,(R (R Z5869 u60 60) u124 124),Z2743,Z2743⟩,⟨Z3691,(R (R Z6822 u44 44) u88 88),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3764,(R Z6864 u44 44),(R u65 Z22 65)⟩,⟨(R u28 Z997 28),Z5067,(R (R Z7816 u64 64) u104 104),(R u28 Z997 28)⟩,⟨Z1837,Z5441,Z1837,Z1837⟩,⟨Z2776,(R Z6002 u44 44),Z2776,Z2776⟩⟩,⟨⟨(R u65 Z221 65),(R Z4164 u106 106),Z7212,(R u65 Z221 65)⟩,⟨Z1169,Z5151,Z1169,Z1169⟩,⟨(R (R Z2158 u44 44) u46 46),Z5541,(R (R Z2158 u44 44) u46 46),(R (R Z2158 u44 44) u46 46)⟩,⟨Z2942,Z6216,Z2942,Z2942⟩⟩,⟨⟨(R u12 Z471 12),Z4330,(R (R Z7504 u88 88) u104 104),(R u12 Z471 12)⟩,⟨Z1402,Z5242,Z1402,Z1402⟩,⟨(R u109 (R u103 Z2423 103) 109),Z5648,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3261,(R Z6480 u88 88),Z3261,Z3261⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R (R Z4543 u60 60) u124 124),(R (R Z7668 u44 44) u88 88),(R u80 (R u72 Z811 72) 80)⟩,⟨Z1553,(R Z5345 u106 106),Z1553,Z1553⟩,⟨(R u49 Z2579 49),(R Z5796 u106 106),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3500,Z6664,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3826,(R Z6958 u64 64),(R u1 Z39 1)⟩,⟨Z1031,Z5087,Z1031,Z1031⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5464,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R Z2810 u39 39),Z6040,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u72 Z276 72),Z4200,(R (R Z7264 u64 64) u99 99),(R u72 Z276 72)⟩,⟨Z1203,Z5182,Z1203,Z1203⟩,⟨(R Z2241 u99 99),Z5577,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3012,Z6280,Z3012,Z3012⟩⟩,⟨⟨(R u12 Z519 12),Z4369,(R Z7540 u104 104),(R u12 Z519 12)⟩,⟨(R u28 (R u12 Z1425 12) 28),(R (R Z5265 u60 60) u124 124),(R u28 (R u12 Z1425 12) 28),(R u28 (R u12 Z1425 12) 28)⟩,⟨(R u49 Z2493 49),(R (R (R Z5690 u60 60) u106 106) u124 124),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3317,Z6550,Z3317,Z3317⟩⟩,⟨⟨Z894,Z4602,(R Z7735 u99 99),Z894⟩,⟨(R u93 Z1591 93),Z5376,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2650 u60 60),(R Z5838 u106 106),(R Z2650 u60 60),(R Z2650 u60 60)⟩,⟨Z3585,(R Z6739 u99 99),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3873,(R Z7017 u44 44),(R u65 Z71 65)⟩,⟨Z1101,(R Z5108 u106 106),Z1101,Z1101⟩,⟨(R Z1972 u104 104),Z5497,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u103 Z2833 103),Z6084,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z317,(R (R Z4243 u60 60) u124 124),(R Z7323 u99 99),Z317⟩,⟨Z1278,Z5204,Z1278,Z1278⟩,⟨(R u109 Z2318 109),Z5602,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3049 u124 124),(R Z6398 u64 64),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u12 Z567 12),Z4422,(R Z7588 u99 99),(R u12 Z567 12)⟩,⟨(R u93 Z1488 93),Z5299,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2515 113),Z5712,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3351,(R Z6582 u99 99),Z3351,Z3351⟩⟩,⟨⟨Z932,Z4680,Z7761,Z932⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5401 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2679 u124 124),(R (R Z5857 u60 60) u124 124),(R Z2679 u124 124),(R Z2679 u124 124)⟩,⟨Z3641,(R Z6799 u44 44),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4131,(R Z7139 u99 99),(R u65 Z117 65)⟩,⟨Z1140,Z5126,Z1140,Z1140⟩,⟨Z2047,(R (R Z5518 u60 60) u124 124),Z2047,Z2047⟩,⟨Z2867,Z6156,Z2867,Z2867⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4277,(R Z7378 u44 44),(R u80 (R u72 Z384 72) 80)⟩,⟨Z1343,Z5223,Z1343,Z1343⟩,⟨(R Z2381 u106 106),(R Z5632 u106 106),(R Z2381 u106 106),(R Z2381 u106 106)⟩,⟨Z3205,Z6434,Z3205,Z3205⟩⟩,⟨⟨(R Z696 u46 46),Z4493,(R (R Z7643 u88 88) u99 99),(R Z696 u46 46)⟩,⟨(R u29 Z1505 29),(R Z5320 u106 106),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2531 49),(R (R Z5744 u60 60) u124 124),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3455,(R Z6612 u104 104),Z3455,Z3455⟩⟩,⟨⟨Z979,(R (R Z4722 u60 60) u124 124),(R (R Z7790 u64 64) u99 99),Z979⟩,⟨Z1785,Z5419,Z1785,Z1785⟩,⟨Z2751,Z5954,Z2751,Z2751⟩,⟨Z3715,(R Z6840 u104 104),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3773,Z6876,(R u65 Z26 65)⟩,⟨Z1001,Z5071,(R (R Z7826 u44 44) u64 64),Z1001⟩,⟨Z1860,Z5448,Z1860,Z1860⟩,⟨Z2780,Z6010,Z2780,Z2780⟩⟩,⟨⟨Z244,Z4172,(R (R Z7237 u64 64) u88 88),Z244⟩,⟨Z1173,Z5161,Z1173,Z1173⟩,⟨Z2209,(R (R Z5556 u60 60) u124 124),Z2209,Z2209⟩,⟨Z2965,(R Z6232 u64 64),Z2965,Z2965⟩⟩,⟨⟨Z478,(R Z4343 u106 106),(R Z7508 u88 88),Z478⟩,⟨(R Z1407 u92 92),Z5246,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R (R (R Z2457 u16 16) u44 44) u46 46),Z5652,(R (R (R Z2457 u16 16) u44 44) u46 46),(R (R (R Z2457 u16 16) u44 44) u46 46)⟩,⟨Z3294,(R (R Z6490 u64 64) u88 88),Z3294,Z3294⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z4548,(R (R (R Z7672 u44 44) u64 64) u88 88),(R u80 (R u72 Z818 72) 80)⟩,⟨(R u29 Z1557 29),Z5351,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2589 49),Z5802,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3527,Z6680,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3842,(R (R Z6981 u64 64) u88 88),(R u1 Z43 1)⟩,⟨(R Z1039 u92 92),Z5091,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1931,(R (R Z5470 u60 60) u124 124),Z1931,Z1931⟩,⟨Z2818,(R Z6054 u88 88),Z2818,Z2818⟩⟩,⟨⟨(R u72 Z285 72),Z4211,(R (R Z7271 u64 64) u104 104),(R u72 Z285 72)⟩,⟨Z1210,(R (R Z5187 u60 60) u124 124),Z1210,Z1210⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R Z5581 u60 60) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,⟨Z3018,Z6350,Z3018,Z3018⟩⟩,⟨⟨Z550,Z4380,(R Z7544 u104 104),Z550⟩,⟨(R u29 Z1468 29),Z5276,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u49 Z2498 49),Z5694,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3321,Z6558,Z3321,Z3321⟩⟩,⟨⟨Z907,(R (R Z4612 u60 60) u124 124),(R (R Z7741 u44 44) u104 104),Z907⟩,⟨(R u93 Z1595 93),Z5380,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R Z2654 u60 60),(R Z5842 u106 106),(R Z2654 u60 60),(R Z2654 u60 60)⟩,⟨Z3595,(R Z6757 u44 44),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3877,(R Z7030 u64 64),(R u1 Z90 1)⟩,⟨Z1111,(R (R Z5112 u60 60) u124 124),Z1111,Z1111⟩,⟨(R Z1976 u104 104),Z5501,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2843,Z6094,Z2843,Z2843⟩⟩,⟨⟨(R u72 Z329 72),Z4250,(R Z7341 u88 88),(R u72 Z329 72)⟩,⟨(R u93 Z1292 93),Z5208,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2322 109),Z5606,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6410,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),(R Z4444 u106 106),(R (R Z7598 u44 44) u99 99),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨(R u93 Z1492 93),Z5303,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2519 113),Z5720,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3359,(R Z6590 u99 99),Z3359,Z3359⟩⟩,⟨⟨Z941,Z4688,(R (R (R Z7769 u44 44) u99 99) u104 104),Z941⟩,⟨Z1730,(R (R Z5405 u60 60) u124 124),Z1730,Z1730⟩,⟨(R u113 Z2713 113),(R (R Z5861 u60 60) u124 124),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3649,Z6808,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z4136,(R (R Z7151 u64 64) u104 104),(R Z139 u99 99)⟩,⟨(R Z1145 u88 88),(R (R Z5135 u60 60) u124 124),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R (R Z2054 u8 8) u39 39),Z5526,(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,⟨(R Z2887 u104 104),Z6182,(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R u1 Z408 1),Z4296,Z7390,(R u1 Z408 1)⟩,⟨(R Z1355 u92 92),(R Z5228 u106 106),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u45 Z2386 45),(R Z5636 u106 106),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3209,(R Z6454 u88 88),Z3209,Z3209⟩⟩,⟨⟨Z722,Z4508,(R (R Z7651 u64 64) u88 88),Z722⟩,⟨(R u29 Z1509 29),(R (R Z5324 u60 60) u124 124),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2551 113),(R (R Z5750 u60 60) u124 124),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3462,(R (R Z6626 u64 64) u104 104),Z3462,Z3462⟩⟩,⟨⟨Z984,(R (R Z4727 u60 60) u124 124),(R (R Z7798 u44 44) u104 104),Z984⟩,⟨Z1789,Z5426,Z1789,Z1789⟩,⟨Z2757,Z5974,Z2757,Z2757⟩,⟨Z3724,(R Z6847 u64 64),Z3724,Z3724⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3756,(R Z6852 u99 99),(R u1 Z8 1)⟩,⟨Z990,Z5058,(R Z7803 u104 104),Z990⟩,⟨Z1822,Z5433,Z1822,Z1822⟩,⟨Z2769,Z5990,Z2769,Z2769⟩⟩,⟨⟨(R u72 Z174 72),Z4147,(R Z7169 u64 64),(R u72 Z174 72)⟩,⟨Z1154,Z5142,Z1154,Z1154⟩,⟨(R u109 Z2121 109),Z5531,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2893,(R Z6200 u99 99),Z2893,Z2893⟩⟩,⟨⟨(R u65 Z447 65),Z4310,(R Z7489 u88 88),(R u65 Z447 65)⟩,⟨Z1360,Z5233,Z1360,Z1360⟩,⟨(R u109 (R u103 Z2410 103) 109),Z5641,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3237,(R (R Z6464 u88 88) u104 104),Z3237,Z3237⟩⟩,⟨⟨(R Z748 u16 16),(R Z4528 u106 106),(R (R (R Z7659 u64 64) u88 88) u99 99),(R Z748 u16 16)⟩,⟨(R u93 Z1530 93),Z5334,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2556 113),(R (R (R Z5771 u60 60) u106 106) u124 124),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3488,(R (R Z6649 u44 44) u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3800,(R Z6910 u44 44),(R u65 Z31 65)⟩,⟨(R u28 Z1006 28),Z5077,Z7844,(R u28 Z1006 28)⟩,⟨(R Z1868 u99 99),Z5453,(R Z1868 u99 99),(R Z1868 u99 99)⟩,⟨Z2785,Z6024,Z2785,Z2785⟩⟩,⟨⟨Z265,(R (R Z4180 u60 60) u124 124),Z7252,Z265⟩,⟨(R Z1195 u88 88),(R Z5174 u106 106),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2222,(R Z5570 u106 106),Z2222,Z2222⟩,⟨(R (R Z2993 u106 106) u124 124),(R Z6258 u99 99),(R (R Z2993 u106 106) u124 124),(R (R Z2993 u106 106) u124 124)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4354,(R Z7530 u64 64),(R (R Z508 u76 76) u106 106)⟩,⟨Z1412,(R (R Z5255 u60 60) u124 124),Z1412,Z1412⟩,⟨(R u80 Z2471 80),(R (R Z5660 u60 60) u124 124),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3306,(R Z6537 u104 104),Z3306,Z3306⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4568,(R Z7680 u88 88),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1568 29),Z5362,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2605 113),(R (R Z5808 u60 60) u124 124),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3540,(R Z6688 u64 64),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3852,(R (R Z7002 u44 44) u99 99),(R u65 Z64 65)⟩,⟨(R u93 Z1070 93),Z5100,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1943,(R (R Z5478 u60 60) u124 124),Z1943,Z1943⟩,⟨(R u103 Z2823 103),(R Z6068 u99 99),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z290,(R Z4228 u106 106),Z7285,Z290⟩,⟨(R Z1222 u8 8),Z5194,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u45 Z2306 45),Z5593,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3042,(R Z6370 u104 104),Z3042,Z3042⟩⟩,⟨⟨Z557,Z4406,(R Z7556 u64 64),Z557⟩,⟨(R u29 Z1475 29),Z5284,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u113 Z2508 113),(R (R Z5699 u60 60) u124 124),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3331,(R (R Z6570 u99 99) u104 104),Z3331,Z3331⟩⟩,⟨⟨Z923,(R Z4659 u106 106),(R (R Z7747 u64 64) u104 104),Z923⟩,⟨(R u80 Z1648 80),(R (R Z5387 u60 60) u124 124),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨Z2667,(R (R (R Z5847 u60 60) u106 106) u124 124),Z2667,Z2667⟩,⟨Z3618,(R Z6771 u104 104),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3882,(R Z7106 u64 64),(R u1 Z101 1)⟩,⟨Z1118,Z5117,Z1118,Z1118⟩,⟨(R (R u103 (R Z2026 u99 99) 103) u104 104),(R (R Z5507 u60 60) u124 124),(R (R u103 (R Z2026 u99 99) 103) u104 104),(R (R u103 (R Z2026 u99 99) 103) u104 104)⟩,⟨Z2852,Z6132,Z2852,Z2852⟩⟩,⟨⟨(R u103 (R u72 Z335 72) 103),Z4260,(R Z7361 u64 64),(R u103 (R u72 Z335 72) 103)⟩,⟨Z1316,Z5216,Z1316,Z1316⟩,⟨(R u109 Z2328 109),(R (R Z5614 u60 60) u124 124),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3158,(R Z6420 u104 104),Z3158,Z3158⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4462,(R (R Z7611 u64 64) u104 104),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1497 93),Z5308,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2524 49),(R (R (R Z5735 u60 60) u106 106) u124 124),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3382,(R (R Z6599 u64 64) u99 99),Z3382,Z3382⟩⟩,⟨⟨Z960,(R (R Z4699 u60 60) u124 124),(R (R Z7777 u44 44) u99 99),Z960⟩,⟨Z1750,Z5411,Z1750,Z1750⟩,⟨Z2734,(R (R Z5866 u60 60) u124 124),Z2734,Z2734⟩,⟨Z3677,(R Z6817 u64 64),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3761,(R Z6857 u104 104),(R u65 Z19 65)⟩,⟨(R u28 Z994 28),Z5062,(R Z7810 u104 104),(R u28 Z994 28)⟩,⟨Z1830,Z5438,Z1830,Z1830⟩,⟨Z2773,(R Z5996 u99 99),Z2773,Z2773⟩⟩,⟨⟨(R u72 Z186 72),Z4156,(R Z7203 u88 88),(R u72 Z186 72)⟩,⟨Z1164,Z5147,Z1164,Z1164⟩,⟨Z2146,Z5537,Z2146,Z2146⟩,⟨(R u113 Z2928 113),Z6210,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z465,Z4321,(R Z7500 u64 64),Z465⟩,⟨Z1380,Z5238,Z1380,Z1380⟩,⟨(R u109 Z2420 109),Z5645,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3258,(R Z6474 u88 88),Z3258,Z3258⟩⟩,⟨⟨Z776,Z4540,(R (R Z7663 u88 88) u104 104),Z776⟩,⟨(R u93 Z1534 93),Z5339,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2576 49),(R (R Z5783 u60 60) u124 124),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3495,Z6656,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3816,(R Z6950 u99 99),(R u1 Z36 1)⟩,⟨Z1018,Z5083,Z1018,Z1018⟩,⟨(R u109 Z1905 109),Z5460,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2802,Z6034,Z2802,Z2802⟩⟩,⟨⟨(R Z269 u8 8),Z4188,(R (R Z7258 u44 44) u99 99),(R Z269 u8 8)⟩,⟨(R Z1199 u88 88),Z5179,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z2237 u99 99),(R (R Z5574 u60 60) u124 124),(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨(R (R Z2998 u106 106) u124 124),Z6274,(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R u12 Z513 12),Z4362,(R Z7534 u99 99),(R u12 Z513 12)⟩,⟨(R u28 (R u12 Z1419 12) 28),Z5262,(R u28 (R u12 Z1419 12) 28),(R u28 (R u12 Z1419 12) 28)⟩,⟨(R u80 Z2480 80),Z5675,(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨(R Z3313 u124 124),(R Z6544 u44 44),(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4588,(R (R Z7687 u64 64) u88 88),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1582 93),(R (R Z5370 u60 60) u124 124),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R Z2626 u99 99),Z5812,(R Z2626 u99 99),(R Z2626 u99 99)⟩,⟨Z3550,(R Z6712 u64 64),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3861,(R (R Z7009 u44 44) u104 104),(R u65 Z68 65)⟩,⟨(R u93 Z1083 93),Z5104,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1967,(R Z5493 u106 106),Z1967,Z1967⟩,⟨(R u103 Z2830 103),Z6078,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z298,Z4240,Z7315,Z298⟩,⟨(R u29 Z1255 29),(R Z5201 u106 106),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2315 109),Z5597,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3046 u124 124),Z6382,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R Z561 u76 76),Z4416,(R Z7572 u88 88),(R Z561 u76 76)⟩,⟨(R u93 Z1485 93),(R Z5296 u106 106),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2512 113),(R (R Z5705 u60 60) u124 124),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3339,(R (R Z6576 u44 44) u99 99),Z3339,Z3339⟩⟩,⟨⟨Z927,(R (R (R Z4664 u60 60) u106 106) u124 124),(R (R Z7753 u44 44) u64 64),Z927⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5398 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2676 u124 124),Z5853,(R Z2676 u124 124),(R Z2676 u124 124)⟩,⟨Z3633,(R Z6794 u88 88),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z113,Z4124,(R Z7130 u44 44),Z113⟩,⟨Z1128,Z5123,Z1128,Z1128⟩,⟨Z2041,Z5515,Z2041,Z2041⟩,⟨(R Z2861 u64 64),Z6148,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u103 Z346 103),Z4273,(R (R Z7370 u44 44) u104 104),(R u103 Z346 103)⟩,⟨Z1327,Z5220,Z1327,Z1327⟩,⟨(R u109 Z2363 109),Z5621,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3183 u46 46),Z6428,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R (R Z693 u16 16) u46 46),Z4470,(R Z7622 u64 64),(R (R Z693 u16 16) u46 46)⟩,⟨(R u29 Z1502 29),Z5314,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2528 49),(R (R Z5740 u60 60) u124 124),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3451,(R Z6606 u104 104),Z3451,Z3451⟩⟩,⟨⟨Z970,(R (R Z4712 u60 60) u124 124),(R Z7785 u99 99),Z970⟩,⟨Z1761,(R (R Z5416 u60 60) u124 124),Z1761,Z1761⟩,⟨Z2748,(R (R Z5870 u60 60) u124 124),Z2748,Z2748⟩,⟨Z3696,(R Z6823 u88 88),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3765,(R Z6867 u44 44),(R u65 Z23 65)⟩,⟨(R u28 Z998 28),Z5068,(R Z7818 u44 44),(R u28 Z998 28)⟩,⟨(R Z1844 u44 44),Z5442,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2777,(R Z6004 u44 44),Z2777,Z2777⟩⟩,⟨⟨(R u65 Z226 65),Z4167,(R (R Z7231 u44 44) u88 88),(R u65 Z226 65)⟩,⟨Z1170,(R (R Z5154 u60 60) u124 124),Z1170,Z1170⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z5544 u106 106),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z2946,Z6220,Z2946,Z2946⟩⟩,⟨⟨(R u12 Z472 12),Z4334,(R (R Z7505 u44 44) u88 88),(R u12 Z472 12)⟩,⟨Z1403,Z5243,Z1403,Z1403⟩,⟨(R u109 Z2424 109),Z5649,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3263,(R Z6482 u88 88),Z3263,Z3263⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R (R Z4544 u60 60) u124 124),(R (R Z7669 u44 44) u88 88),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u29 Z1554 29),Z5347,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2586 49),(R Z5797 u106 106),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3501,Z6668,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3827,(R (R Z6973 u88 88) u99 99),(R u1 Z40 1)⟩,⟨(R (R Z1036 u88 88) u92 92),Z5088,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1924,(R Z5466 u106 106),Z1924,Z1924⟩,⟨Z2815,Z6046,Z2815,Z2815⟩⟩,⟨⟨(R u72 Z277 72),Z4202,(R (R Z7265 u44 44) u104 104),(R u72 Z277 72)⟩,⟨Z1205,Z5183,Z1205,Z1205⟩,⟨Z2273,(R (R Z5578 u60 60) u124 124),Z2273,Z2273⟩,⟨Z3015,Z6288,Z3015,Z3015⟩⟩,⟨⟨(R u12 Z522 12),Z4373,(R Z7541 u104 104),(R u12 Z522 12)⟩,⟨(R u28 (R u12 Z1427 12) 28),Z5266,(R u28 (R u12 Z1427 12) 28),(R u28 (R u12 Z1427 12) 28)⟩,⟨(R u49 Z2494 49),(R Z5691 u106 106),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3318,Z6552,Z3318,Z3318⟩⟩,⟨⟨Z900,Z4604,(R Z7736 u99 99),Z900⟩,⟨(R u93 Z1592 93),Z5377,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2651,(R Z5839 u106 106),Z2651,Z2651⟩,⟨Z3589,Z6754,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z87,Z3874,(R (R Z7021 u44 44) u64 64),Z87⟩,⟨Z1105,Z5109,Z1105,Z1105⟩,⟨(R Z1973 u104 104),Z5498,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2835,Z6086,Z2835,Z2835⟩⟩,⟨⟨(R Z321 u8 8),(R (R Z4244 u60 60) u124 124),Z7327,(R Z321 u8 8)⟩,⟨(R u93 Z1281 93),(R (R Z5205 u60 60) u124 124),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2319 109),Z5603,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3050 u124 124),(R Z6400 u64 64),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u28 (R u12 Z568 12) 28),Z4426,(R Z7589 u104 104),(R u28 (R u12 Z568 12) 28)⟩,⟨(R u93 Z1489 93),(R (R Z5300 u60 60) u124 124),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2516 113),(R (R Z5714 u60 60) u124 124),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3352,(R Z6584 u99 99),Z3352,Z3352⟩⟩,⟨⟨Z933,(R (R Z4683 u60 60) u124 124),(R Z7762 u64 64),Z933⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5402 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2680 u124 124),Z5858,(R Z2680 u124 124),(R Z2680 u124 124)⟩,⟨Z3642,Z6800,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4132,(R (R Z7144 u64 64) u99 99),(R u65 Z125 65)⟩,⟨(R Z1142 u88 88),Z5127,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z2051 u39 39),Z5519,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2868,(R Z6168 u64 64),Z2868,Z2868⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4280,(R Z7379 u44 44),(R u80 (R u72 Z390 72) 80)⟩,⟨Z1352,Z5224,Z1352,Z1352⟩,⟨Z2382,(R Z5633 u106 106),Z2382,Z2382⟩,⟨Z3206,Z6436,Z3206,Z3206⟩⟩,⟨⟨(R u80 Z708 80),(R (R Z4502 u60 60) u124 124),(R (R Z7644 u88 88) u104 104),(R u80 Z708 80)⟩,⟨(R u29 Z1506 29),Z5321,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2532 49),(R (R Z5747 u60 60) u124 124),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3456,(R Z6616 u104 104),Z3456,Z3456⟩⟩,⟨⟨Z980,(R (R Z4723 u60 60) u124 124),(R (R Z7793 u64 64) u99 99),Z980⟩,⟨(R Z1786 u39 39),Z5421,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2753,Z5956,Z2753,Z2753⟩,⟨Z3716,(R Z6841 u44 44),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3793,(R Z6877 u64 64),(R u65 Z27 65)⟩,⟨Z1002,Z5072,(R (R Z7829 u44 44) u64 64),Z1002⟩,⟨Z1864,Z5449,Z1864,Z1864⟩,⟨Z2781,Z6012,Z2781,Z2781⟩⟩,⟨⟨Z247,Z4175,(R Z7248 u99 99),Z247⟩,⟨Z1186,(R (R Z5162 u60 60) u124 124),Z1186,Z1186⟩,⟨(R Z2211 u44 44),Z5557,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R Z2968 u60 60),Z6244,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z491,(R Z4344 u106 106),(R Z7510 u88 88),Z491⟩,⟨(R Z1408 u92 92),Z5247,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),(R Z5656 u106 106),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3298,(R (R Z6492 u64 64) u88 88),Z3298,Z3298⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z4552,(R Z7673 u88 88),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u29 Z1564 29),Z5353,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2590 49),(R (R Z5804 u60 60) u124 124),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3528,Z6681,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3843,(R Z6992 u99 99),(R u1 Z44 1)⟩,⟨(R (R Z1040 u88 88) u92 92),Z5092,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1934,Z5472,Z1934,Z1934⟩,⟨(R u103 Z2819 103),(R Z6056 u88 88),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u72 Z286 72),Z4212,(R Z7272 u44 44),(R u72 Z286 72)⟩,⟨Z1212,(R (R Z5190 u60 60) u124 124),Z1212,Z1212⟩,⟨(R (R Z2293 u76 76) u124 124),(R (R Z5584 u60 60) u124 124),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R Z3023 u60 60),(R Z6354 u88 88),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z551,Z4381,(R (R Z7545 u64 64) u104 104),Z551⟩,⟨(R u29 Z1470 29),Z5279,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u49 Z2502 49),(R (R Z5695 u60 60) u124 124),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3325,Z6560,Z3325,Z3325⟩⟩,⟨⟨Z908,Z4616,(R Z7742 u104 104),Z908⟩,⟨Z1604,Z5381,Z1604,Z1604⟩,⟨Z2660,(R Z5843 u106 106),Z2660,Z2660⟩,⟨Z3613,Z6761,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3878,(R Z7067 u64 64),(R u1 Z91 1)⟩,⟨Z1112,Z5113,Z1112,Z1112⟩,⟨(R u103 Z2019 103),Z5502,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2844,Z6096,Z2844,Z2844⟩⟩,⟨⟨(R u103 (R u72 Z330 72) 103),Z4252,(R (R Z7342 u64 64) u88 88),(R u103 (R u72 Z330 72) 103)⟩,⟨(R u93 Z1293 93),Z5209,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2323 109),Z5607,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6412,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z618,Z4450,(R Z7599 u99 99),Z618⟩,⟨(R u93 Z1493 93),(R (R Z5304 u60 60) u124 124),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2520 113),(R (R Z5722 u60 60) u124 124),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3372,(R Z6592 u99 99),Z3372,Z3372⟩⟩,⟨⟨Z955,Z4692,(R (R Z7770 u99 99) u104 104),Z955⟩,⟨Z1734,Z5406,Z1734,Z1734⟩,⟨(R u113 Z2714 113),Z5862,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3651,(R Z6809 u99 99),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z141,Z4137,(R Z7153 u44 44),Z141⟩,⟨Z1146,Z5136,Z1146,Z1146⟩,⟨(R (R Z2055 u8 8) u39 39),Z5527,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨(R (R Z2889 u88 88) u104 104),(R Z6186 u88 88),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z434 65),Z4298,(R Z7391 u64 64),(R u65 Z434 65)⟩,⟨(R Z1356 u92 92),Z5229,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u45 Z2394 45),(R Z5637 u106 106),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3211,(R Z6456 u88 88),Z3211,Z3211⟩⟩,⟨⟨Z724,Z4512,(R (R (R Z7652 u88 88) u99 99) u104 104),Z724⟩,⟨(R u29 Z1510 29),Z5325,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2552 113),(R (R Z5751 u60 60) u124 124),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3463,(R (R Z6628 u64 64) u104 104),Z3463,Z3463⟩⟩,⟨⟨Z985,(R (R Z4728 u60 60) u124 124),(R (R Z7799 u44 44) u104 104),Z985⟩,⟨(R Z1791 u39 39),(R (R Z5428 u60 60) u124 124),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2762,Z5978,Z2762,Z2762⟩,⟨Z3733,(R (R Z6848 u99 99) u104 104),Z3733,Z3733⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37477 ok37477)
