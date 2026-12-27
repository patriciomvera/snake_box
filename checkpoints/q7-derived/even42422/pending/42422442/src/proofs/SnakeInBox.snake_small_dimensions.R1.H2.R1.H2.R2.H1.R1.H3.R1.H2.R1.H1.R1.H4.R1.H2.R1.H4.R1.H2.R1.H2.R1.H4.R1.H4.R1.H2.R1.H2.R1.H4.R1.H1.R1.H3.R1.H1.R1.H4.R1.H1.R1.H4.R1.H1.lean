import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H4_R1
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
private def s31887 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539273) (lf 118759068319782) (lf 57349)) (node (lf 100617059360903) (lf 1008918477656555596) (lf 100617059360903) (lf 100617059360903)) (node (lf 15503909063) (lf 94563637657644) (lf 15503909063) (lf 15503909063)) (node (lf 16443547845) (lf 138001864065092) (lf 16443547845) (lf 16443547845))) (node (node (lf 13356032135) (lf 3187075) (lf 1099005866923688040) (lf 13356032135)) (node (lf 8707709976289488486540) (lf 94565516541968) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130306155323589) (lf 819754092523339828) (lf 130306155323589) (lf 130306155323589)) (node (lf 130307833036972) (lf 972855593964519432) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 1225023080250834952) (lf 1008895937198424092) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 65424767508519) (lf 7379472334386467536924) (lf 65424767508519) (lf 65424767508519)) (node (lf 12618104422856248573974) (lf 7516880960) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2023657) (lf 8707800028486463782924) (lf 2023657) (lf 2023657))) (node (node (lf 10478164980977407000588) (lf 98966985932852) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12685058221) (lf 783713202218582046) (lf 12685058221) (lf 12685058221)) (node (lf 8523603999) (lf 138000521592844) (lf 8523603999) (lf 8523603999)) (node (lf 3522835) (lf 8781388851895389683734) (lf 3522835) (lf 3522835)))) (node (node (node (lf 1335431) (lf 3424599) (lf 1044949474571255888) (lf 1335431)) (node (lf 12416491657) (lf 1008923977362178134) (lf 12416491657) (lf 12416491657)) (node (lf 119310502125765) (lf 94565516869676) (lf 119310502125765) (lf 119310502125765)) (node (lf 16577798375) (lf 1130534360702631992) (lf 16577798375) (lf 16577798375))) (node (node (lf 13624500363) (lf 89620666875920) (lf 13624500363) (lf 13624500363)) (node (lf 96218744414351) (lf 963869282075574288) (lf 96218744414351) (lf 96218744414351)) (node (lf 16040681671) (lf 9371846808334429126708) (lf 16040681671) (lf 16040681671)) (node (lf 1144045712696983726) (lf 7231952413996934955016) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 5704687637) (lf 918821190502998046) (lf 5704687637) (lf 5704687637)) (node (lf 9076653869361651925142) (lf 810733699129049116) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798002144061472918) (lf 963880278936961096) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7852630077) (lf 8781388847497343172622) (lf 7852630077) (lf 7852630077))) (node (node (lf 10671546511) (lf 107214598209590) (lf 10671546511) (lf 10671546511)) (node (lf 17114325175) (lf 9371765731446508404766) (lf 17114325175) (lf 17114325175)) (node (lf 193520556818512) (lf 1130511268542185492) (lf 193520556818512) (lf 193520556818512)) (node (lf 3522847) (lf 8707800033984021921814) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2483200005) (lf 3195235) (lf 8560181064089500958776) (lf 2483200005)) (node (lf 7181017131) (lf 774704900767711248) (lf 7181017131) (lf 7181017131)) (node (lf 8560226109437932765320) (lf 7379517380278345973806) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638257865) (lf 118760543928347) (lf 15638257865) (lf 15638257865))) (node (node (lf 112710479093893) (lf 5637693456) (lf 112710479093893) (lf 112710479093893)) (node (lf 12282405043) (lf 123151745286160) (lf 12282405043) (lf 12282405043)) (node (lf 53331750395921) (lf 100063074844726) (lf 53331750395921) (lf 53331750395921)) (node (lf 7852679253) (lf 9002947931467330224136) (lf 7852679253) (lf 7852679253))) (node (node (lf 47832447049751) (lf 918828892922937388) (lf 47832447049751) (lf 47832447049751)) (node (lf 499755) (lf 963856087936139292) (lf 499755) (lf 499755)) (node (lf 1810643) (lf 1144031961552699476) (lf 1810643) (lf 1810643)) (node (lf 9408965512754617893054) (lf 6789140490831622602772) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1351843) (lf 5637693504) (lf 1351843) (lf 1351843)) (node (lf 1630403) (lf 8265060166213724373022) (lf 1630403) (lf 1630403)) (node (lf 106994141370981130044981282) (lf 1130533258909286422) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3359023) (lf 1062946280089419812) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4764803079) (lf 3408241) (lf 1062968272469459012) (lf 4764803079)) (node (lf 11068532857727317475340) (lf 86865713807376) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 42336231399437) (lf 900815590502498350) (lf 42336231399437) (lf 42336231399437)) (node (lf 9224444023324234301610) (lf 127557845606504) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 96217938911371) (lf 810733699330375708) (lf 96217938911371) (lf 96217938911371)) (node (lf 101716973740181) (lf 7516880912) (lf 101716973740181) (lf 101716973740181)) (node (lf 16309215443) (lf 1008906379606097974) (lf 16309215443) (lf 16309215443)) (node (lf 16577880279) (lf 7305649320498383061004) (lf 16577880279) (lf 16577880279))) (node (node (lf 3825393673) (lf 918829986596020270) (lf 3825393673) (lf 3825393673)) (node (lf 2056371) (lf 85769423847452) (lf 2056371) (lf 2056371)) (node (lf 794717) (lf 1130504670667014152) (lf 794717) (lf 794717)) (node (lf 3211529) (lf 972891878654083092) (lf 3211529) (lf 3211529))) (node (node (lf 125906229502117) (lf 918844288233209928) (lf 125906229502117) (lf 125906229502117)) (node (lf 918844288368394372) (lf 8264925065921484406828) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1876069) (lf 1130534359360454692) (lf 1876069) (lf 1876069)) (node (lf 3473729) (lf 9076680879959936892964) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 548871) (lf 3457357) (lf 972886382303821862) (lf 548871)) (node (lf 12416508069) (lf 112163273179212) (lf 12416508069) (lf 12416508069)) (node (lf 44535120453701) (lf 1144008871808335916) (lf 44535120453701) (lf 44535120453701)) (node (lf 1892455) (lf 16846094512) (lf 1892455) (lf 1892455))) (node (node (lf 4899086345) (lf 3416479) (lf 4899086345) (lf 4899086345)) (node (lf 61026049810471) (lf 95661806960656) (lf 61026049810471) (lf 61026049810471)) (node (lf 130305886822541) (lf 819754095744565300) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129856929839) (lf 792716006916276232) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 10134659219) (lf 1144003926019784732) (lf 10134659219) (lf 10134659219)) (node (lf 65424633159703) (lf 8264916049926136627228) (lf 65424633159703) (lf 65424633159703)) (node (lf 122610110881943) (lf 1144031961552699456) (lf 122610110881943) (lf 122610110881943)) (node (lf 16577667257) (lf 6051198666989325418510) (lf 16577667257) (lf 16577667257))) (node (node (lf 12684861589) (lf 1008905279020490804) (lf 12684861589) (lf 12684861589)) (node (lf 4362592311) (lf 6715425577628246376478) (lf 4362592311) (lf 4362592311)) (node (lf 15101321375) (lf 1130537656284774412) (lf 15101321375) (lf 15101321375)) (node (lf 3490073) (lf 7305658333195195957270) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1597579) (lf 3391835) (lf 129756869034092) (lf 1597579)) (node (lf 15637881009) (lf 1144031964036055126) (lf 15637881009) (lf 15637881009)) (node (lf 114912455614601) (lf 1008900882047959084) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040911047) (lf 1130512371275055172) (lf 16040911047) (lf 16040911047))) (node (node (lf 42333143932939) (lf 95662008287248) (lf 42333143932939) (lf 42333143932939)) (node (lf 131404458746023) (lf 100059853537296) (lf 131404458746023) (lf 131404458746023)) (node (lf 16040648847) (lf 9371864822732938641460) (lf 16040648847) (lf 16040648847)) (node (lf 62129722695761) (lf 8560117987306438590472) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 99516339626117) (lf 89620801781790) (lf 99516339626117) (lf 99516339626117)) (node (lf 1515577) (lf 8264952078723155656732) (lf 1515577) (lf 1515577)) (node (lf 14564384969) (lf 1144024264971518024) (lf 14564384969) (lf 14564384969)) (node (lf 208914457788476) (lf 936845489046421518) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 105014031999119) (lf 100063074762787) (lf 105014031999119) (lf 105014031999119)) (node (lf 1441187619047702584) (lf 963857187447767070) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1843423) (lf 1130533258775068692) (lf 1843423) (lf 1843423)) (node (lf 3260709) (lf 6789149506826970382372) (lf 3260709) (lf 3260709)))) (node (node (node (lf 10000343173) (lf 3342691) (lf 8781587028970692018232) (lf 10000343173)) (node (lf 15772000427) (lf 85766202163216) (lf 15772000427) (lf 15772000427)) (node (lf 1663051) (lf 819750797209681966) (lf 1663051) (lf 1663051)) (node (lf 15638241481) (lf 1130533262130511942) (lf 15638241481) (lf 15638241481))) (node (node (lf 918820095354028164) (lf 117660831105040) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 16308953267) (lf 109956800512016) (lf 16308953267) (lf 16308953267)) (node (lf 62127843385361) (lf 900819988549009462) (lf 62127843385361) (lf 62127843385361)) (node (lf 13724904574675183108148) (lf 1108004264716713992) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 100615985488007) (lf 963864884029186092) (lf 100615985488007) (lf 100615985488007)) (node (lf 516123) (lf 7527172387765978988572) (lf 516123) (lf 516123)) (node (lf 1827019) (lf 1008923971792142422) (lf 1827019) (lf 1827019)) (node (lf 3195139) (lf 972867689397911572) (lf 3195139) (lf 3195139))) (node (node (lf 1351717) (lf 117653516083264) (lf 1351717) (lf 1351717)) (node (lf 46734412161093) (lf 1008893184392724510) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876163) (lf 1130494776941264932) (lf 1876163) (lf 1876163)) (node (lf 3359031) (lf 7231952429390097743908) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2617434119) (lf 3539313) (lf 8560226107782356140102) (lf 2617434119)) (node (lf 130304007577771) (lf 963857187447488528) (lf 130304007577771) (lf 130304007577771)) (node (lf 59928551661581) (lf 8265060175009817395246) (lf 59928551661581) (lf 59928551661581)) (node (lf 7315742797) (lf 138004682965102) (lf 7315742797) (lf 7315742797))) (node (node (lf 10671480967) (lf 85766403784732) (lf 10671480967) (lf 10671480967)) (node (lf 134702591025317) (lf 1144031961552699408) (lf 134702591025317) (lf 134702591025317)) (node (lf 64327135158341) (lf 109956800512064) (lf 64327135158341) (lf 64327135158341)) (node (lf 17114783927) (lf 8781388846397831544844) (lf 17114783927) (lf 17114783927))) (node (node (lf 153935386165268) (lf 963865983540813870) (lf 153935386165268) (lf 153935386165268)) (node (lf 9224227824150015983770) (lf 1008892085954936860) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6241820701) (lf 1130512367248523272) (lf 6241820701) (lf 6241820701)) (node (lf 3244301) (lf 1062968269248233492) (lf 3244301) (lf 3244301))) (node (node (lf 1368103) (lf 963880284506996808) (lf 1368103) (lf 1368103)) (node (lf 1630279) (lf 7379508371979579588652) (lf 1630279) (lf 1630279)) (node (lf 7047258149) (lf 1130504672680280102) (lf 7047258149) (lf 7047258149)) (node (lf 3178821) (lf 972891879727824932) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244369) (lf 118759605272632) (lf 77978150488493595035746308)) (node (lf 11879637129) (lf 123151745450051) (lf 11879637129) (lf 11879637129)) (node (lf 44535120453641) (lf 900814490990870572) (lf 44535120453641) (lf 44535120453641)) (node (lf 7047274535) (lf 138005085290612) (lf 7047274535) (lf 7047274535))) (node (node (lf 109960357789828) (lf 3539325) (lf 109960357789828) (lf 109960357789828)) (node (lf 11142328850567594852366) (lf 1008901980485435408) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8707854109071898132620) (lf 963869282075672628) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 110621361578709332567834670) (lf 792723703497785352) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 14161207443) (lf 810737553727979550) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730989123407757334) (lf 6715398554930970476572) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135804116164807) (lf 918844280784126024) (lf 135804116164807) (lf 135804116164807)) (node (lf 16443449529) (lf 6125057700878335901710) (lf 16443449529) (lf 16443449529))) (node (node (lf 14832607389) (lf 1144013272338382900) (lf 14832607389) (lf 14832607389)) (node (lf 4228309039) (lf 8264952079822667284510) (lf 4228309039) (lf 4228309039)) (node (lf 2089183) (lf 1130517865209397262) (lf 2089183) (lf 2089183)) (node (lf 3473693) (lf 118759068188694) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1089541) (lf 3375457) (lf 1071984266475061352) (lf 1089541)) (node (lf 1044936280432230564) (lf 123152819290179) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 114912455598217) (lf 810743594733699118) (lf 114912455598217) (lf 114912455598217)) (node (lf 15503777959) (lf 118760410406980) (lf 15503777959) (lf 15503777959))) (node (node (lf 42334217805837) (lf 4295254032) (lf 42334217805837) (lf 42334217805837)) (node (lf 8781442908838841073806) (lf 963870381587218448) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1071978771065159822) (lf 963869283820683316) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 1657386792527921232) (lf 8560172030501967134728) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 98966046916740) (lf 783720897659125804) (lf 98966046916740) (lf 98966046916740)) (node (lf 4362543157) (lf 7379517370382741323804) (lf 4362543157) (lf 4362543157)) (node (lf 761931) (lf 1144026463994544204) (lf 761931) (lf 761931)) (node (lf 1720444884563509310) (lf 1062968268845580302) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 15033680028) (lf 1144014371850010678) (lf 15033680028) (lf 15033680028)) (node (lf 175926223028280) (lf 7527172388865490616350) (lf 175926223028280) (lf 175926223028280)) (node (lf 1843417) (lf 1130493676490096662) (lf 1843417) (lf 1843417)) (node (lf 3211559) (lf 972868789983297572) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13221601413) (lf 3309929) (lf 8781713129760258621496) (lf 13221601413)) (node (lf 8633859947400709554314) (lf 963856087935844368) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1679563) (lf 95663149285422) (lf 1679563) (lf 1679563)) (node (lf 7449960523) (lf 118761215713360) (lf 7449960523) (lf 7449960523))) (node (node (lf 1171471) (lf 7516741648) (lf 1171471) (lf 1171471)) (node (lf 64324987412517) (lf 1144024264971190288) (lf 64324987412517) (lf 64324987412517)) (node (lf 14027432137) (lf 8265060179407863906358) (lf 14027432137) (lf 14027432137)) (node (lf 2023543) (lf 792714907673067532) (lf 2023543) (lf 2023543))) (node (node (lf 819742003734659206) (lf 107213927350316) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1548459) (lf 900805694897848348) (lf 1548459) (lf 1548459)) (node (lf 2056403) (lf 138004682096667) (lf 2056403) (lf 2056403)) (node (lf 3326211) (lf 1062946279015677972) (lf 3326211) (lf 3326211))) (node (node (lf 88255274414894044026257412) (lf 123158389325888) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 97926681079912863791333380) (lf 9371909846634584522782) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892547) (lf 1130504672546062372) (lf 1892547) (lf 1892547)) (node (lf 3359035) (lf 8560118002699601379364) (lf 3359035) (lf 3359035)))) (node (node (node (lf 10134560903) (lf 3162487) (lf 1098997069622706246) (lf 10134560903)) (node (lf 130304007577765) (lf 783720896249823248) (lf 130304007577765) (lf 130304007577765)) (node (lf 100344827939109294114947084) (lf 1008901980485746734) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7584194605) (lf 1108013062084804712) (lf 7584194605) (lf 7584194605))) (node (node (lf 9346855575561) (lf 900827138327379996) (lf 9346855575561) (lf 9346855575561)) (node (lf 9002857885867424759972) (lf 6346391615862070296604) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12544308438262509879316) (lf 1144024264971190336) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 140204310421719) (lf 936845488912203788) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 253979) (lf 819754099167117364) (lf 253979) (lf 253979)) (node (lf 4362575901) (lf 7379472335485979164702) (lf 4362575901) (lf 4362575901)) (node (lf 15101305037) (lf 138003205914632) (lf 15101305037) (lf 15101305037)) (node (lf 3244303) (lf 792723704437309462) (lf 3244303) (lf 3244303))) (node (node (lf 10847144907794593103878) (lf 109964249923656) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12027736542807803314182) (lf 810742498443296812) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7852564517) (lf 138003206160422) (lf 7852564517) (lf 7852564517)) (node (lf 3162439) (lf 9002947946860493013028) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1335429) (lf 3424597) (lf 118760410579012) (lf 1335429)) (node (lf 15637733513) (lf 13087146068) (lf 15637733513) (lf 15637733513)) (node (lf 57729259970569) (lf 8265060173910305767468) (lf 57729259970569) (lf 57729259970569)) (node (lf 7986798663) (lf 1130517868027969592) (lf 7986798663) (lf 7986798663))) (node (node (lf 11476770955) (lf 3441023) (lf 11476770955) (lf 11476770955)) (node (lf 131403519221927) (lf 98960341893136) (lf 131403519221927) (lf 131403519221927)) (node (lf 14966988999) (lf 7527172400960118521908) (lf 14966988999) (lf 14966988999)) (node (lf 17114718439) (lf 972868788104249352) (lf 17114718439) (lf 17114718439))) (node (node (lf 1946329107) (lf 86865915412510) (lf 1946329107) (lf 1946329107)) (node (lf 105015642742935) (lf 7895990175650529263644) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076798002144061571270) (lf 1008916274136907848) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1108019664322756792) (lf 7305649321597894688782) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 10551816850382935736334) (lf 900827140072210486) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 8523341871) (lf 7379517371482252951582) (lf 8523341871) (lf 8523341871)) (node (lf 1585320401457348688) (lf 1130493676355878932) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3408159) (lf 972885281718435862) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4630585349) (lf 3490145) (lf 7674728341350577111096) (lf 4630585349)) (node (lf 1044936280432214152) (lf 1144037463741677664) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 119311039013001) (lf 8264952088618760306734) (lf 119311039013001) (lf 119311039013001)) (node (lf 13282160193960349040712) (lf 1130534361507938372) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 95118293049483) (lf 109964249595920) (lf 95118293049483) (lf 95118293049483)) (node (lf 11879702701) (lf 109955995140112) (lf 11879702701) (lf 11879702701)) (node (lf 53331750395977) (lf 900819985864589366) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577880243) (lf 8560181037701221892104) (lf 16577880243) (lf 16577880243))) (node (node (lf 5838659603) (lf 94562496806956) (lf 5838659603) (lf 5838659603)) (node (lf 1515703) (lf 9371765730346996776988) (lf 1515703) (lf 1515703)) (node (lf 778267) (lf 1008918474234003532) (lf 778267) (lf 778267)) (node (lf 17114783967) (lf 972859992816402452) (lf 17114783967) (lf 17114783967))) (node (node (lf 303139) (lf 112161125400640) (lf 303139) (lf 303139)) (node (lf 581699) (lf 900806794409476126) (lf 581699) (lf 581699)) (node (lf 942181) (lf 1130511268676403222) (lf 942181) (lf 942181)) (node (lf 3326247) (lf 891809494249029668) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1105927) (lf 3211631) (lf 972891881875308612) (lf 1105927)) (node (lf 59926403964941) (lf 774706000279355408) (lf 59926403964941) (lf 59926403964941)) (node (lf 1663115) (lf 1144009971319963694) (lf 1663115) (lf 1663115)) (node (lf 15906726091) (lf 1130534362313244752) (lf 15906726091) (lf 15906726091))) (node (node (lf 25840603766799) (lf 711654507528044572) (lf 25840603766799) (lf 25840603766799)) (node (lf 64324987297813) (lf 112157702848528) (lf 64324987297813) (lf 64324987297813)) (node (lf 123159329734856) (lf 100063075008566) (lf 123159329734856) (lf 123159329734856)) (node (lf 13798732086116386390102) (lf 6125057699778824273932) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 963870386419851398) (lf 819750794189783086) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1564843) (lf 918820093407363100) (lf 1564843) (lf 1564843)) (node (lf 9224371956932425629850) (lf 1130485978969063432) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3482023) (lf 9002839851673342902292) (lf 3482023) (lf 3482023))) (node (node (lf 12148056197) (lf 139648916504640) (lf 12148056197) (lf 12148056197)) (node (lf 112713432342661) (lf 6715398563727063498796) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925283) (lf 1130517866685792292) (lf 1925283) (lf 1925283)) (node (lf 3350935) (lf 7674728330355460833316) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208351879) (lf 3277175) (lf 1071975472529522768) (lf 11208351879)) (node (lf 130303739076749) (lf 918828887084204048) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886871749) (lf 9371909855430677545006) (lf 130305886871749) (lf 130305886871749)) (node (lf 130307900154029) (lf 1130538762775740532) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1224988445433233416) (lf 85767544659996) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 9002857885867424645268) (lf 6420241642551826022428) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 65426780905495) (lf 112157702848576) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204310192311) (lf 972885281047347212) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1269907) (lf 900818886352863267) (lf 1269907) (lf 1269907)) (node (lf 499765) (lf 774706004842872862) (lf 499765) (lf 499765)) (node (lf 8523620447) (lf 1130537656016338952) (lf 8523620447) (lf 8523620447)) (node (lf 3440913) (lf 7674584207470803320854) (lf 3440913) (lf 3440913))) (node (node (lf 11745419399) (lf 112155823800387) (lf 11745419399) (lf 11745419399)) (node (lf 15503794375) (lf 8264961094718503436332) (lf 15503794375) (lf 15503794375)) (node (lf 15638241445) (lf 1130537658029604902) (lf 15638241445) (lf 15638241445)) (node (lf 3342663) (lf 1108004266595762212) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 155653) (lf 3293515) (lf 7674674288259443916838) (lf 155653)) (node (lf 127005875364007) (lf 1008918479804039244) (lf 127005875364007) (lf 127005875364007)) (node (lf 14430036103) (lf 963864884029161516) (lf 14430036103) (lf 14430036103)) (node (lf 16443547813) (lf 138001998282822) (lf 16443547813) (lf 16443547813))) (node (node (lf 1122313) (lf 3219847) (lf 1108013066178445416) (lf 1122313)) (node (lf 8707709974640019669132) (lf 1144008871808172048) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912724033677) (lf 7379517383576880857140) (lf 114912724033677) (lf 114912724033677)) (node (lf 1067481769849749676) (lf 7674512142180183867400) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1204243) (lf 89620667564060) (lf 1204243) (lf 1204243)) (node (lf 65424767508503) (lf 7527046286976412385308) (lf 65424767508503) (lf 65424767508503)) (node (lf 119311441748167) (lf 139646433132608) (lf 119311441748167) (lf 119311441748167)) (node (lf 2023641) (lf 1044953870201847820) (lf 2023641) (lf 2023641))) (node (node (lf 10478164998020038606868) (lf 98961684193332) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12685058205) (lf 7895990176750040891422) (lf 12685058205) (lf 12685058205)) (node (lf 15101321431) (lf 1130504670935449612) (lf 15101321431) (lf 15101321431)) (node (lf 3178773) (lf 9002749780780306956310) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1597575) (lf 3490135) (lf 1062963873080770640) (lf 1597575)) (node (lf 15637880997) (lf 117655261069347) (lf 15637880997) (lf 15637880997)) (node (lf 128106595147973) (lf 1144008871808499756) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257863) (lf 1130537659237564472) (lf 15638257863) (lf 15638257863))) (node (node (lf 7453250302387237781643) (lf 85766403489808) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131403384971431) (lf 1008905279020367888) (lf 131403384971431) (lf 131403384971431)) (node (lf 13624729743) (lf 918833285667848244) (lf 13624729743) (lf 13624729743)) (node (lf 62129856946281) (lf 7305739390291907379208) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 46732801187861) (lf 89620801552414) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076626847213796245654) (lf 7379508363183486566428) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798001593970114710) (lf 9371909869724328706120) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 208914994790492) (lf 9002749776382260445198) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 12819095703) (lf 963870386754863158) (lf 12819095703) (lf 12819095703)) (node (lf 12819226783) (lf 900806791725056030) (lf 12819226783) (lf 12819226783)) (node (lf 193520556802128) (lf 1130512368053829652) (lf 193520556802128) (lf 193520556802128)) (node (lf 3178789) (lf 1044953870872936470) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4630683653) (lf 3228003) (lf 972891881070002232) (lf 4630683653)) (node (lf 7181033515) (lf 783712100156669968) (lf 7181033515) (lf 7181033515)) (node (lf 8560262138234951729288) (lf 7527091332868290822190) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1908967) (lf 118760544624710) (lf 1908967) (lf 1908967))) (node (node (lf 112711552835717) (lf 13086916624) (lf 112711552835717) (lf 112711552835717)) (node (lf 12148170899) (lf 7516717072) (lf 12148170899) (lf 12148170899)) (node (lf 62127843418129) (lf 1144014369366474806) (lf 62127843418129) (lf 62127843418129)) (node (lf 7852679221) (lf 1044953869933412360) (lf 7852679221) (lf 7852679221))) (node (node (lf 100615985488019) (lf 918841537910636588) (lf 100615985488019) (lf 100615985488019)) (node (lf 499739) (lf 1008892084880932892) (lf 499739) (lf 499739)) (node (lf 1810635) (lf 123152819290196) (lf 1810635) (lf 1810635)) (node (lf 2089185) (lf 7231862348601457147924) (lf 2089185) (lf 2089185))) (node (node (lf 1368227) (lf 13086916672) (lf 1368227) (lf 1368227)) (node (lf 1663171) (lf 918821192918990878) (lf 1663171) (lf 1663171)) (node (lf 1892581) (lf 1130534358420930582) (lf 1892581) (lf 1892581)) (node (lf 3457327) (lf 1071953479344177188) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1543626759) (lf 3441009) (lf 1098997069488488516) (lf 1543626759)) (node (lf 11068532865973856059404) (lf 900806791724777488) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 59928820162629) (lf 9371846805035894243374) (lf 59928820162629) (lf 59928820162629)) (node (lf 1941613) (lf 138004280311912) (lf 1941613) (lf 1941613))) (node (node (lf 10671480971) (lf 819744752848519196) (lf 10671480971) (lf 10671480971)) (node (lf 99517816152213) (lf 139646433132560) (lf 99517816152213) (lf 99517816152213)) (node (lf 14430134419) (lf 9371954895824997842998) (lf 14430134419) (lf 14430134419)) (node (lf 16577880247) (lf 7674584201973245181964) (lf 16577880247) (lf 16577880247))) (node (node (lf 3825377289) (lf 918841538044854318) (lf 3825377289) (lf 3825377289)) (node (lf 1400987) (lf 1144000075715477532) (lf 1400987) (lf 1400987)) (node (lf 6510321693) (lf 882780298318929928) (lf 6510321693) (lf 6510321693)) (node (lf 3293449) (lf 8560226080294565445652) (lf 3293449) (lf 3293449))) (node (node (lf 125905692565637) (lf 109956800512067) (lf 125905692565637) (lf 125905692565637)) (node (lf 8412634141899923931268) (lf 783720900679024684) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315726437) (lf 1130537657895387172) (lf 7315726437) (lf 7315726437)) (node (lf 3506497) (lf 7674737337554715590692) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 155659) (lf 3490125) (lf 972891879862042662) (lf 155659)) (node (lf 11208532105) (lf 1144026463994478659) (lf 11208532105) (lf 11208532105)) (node (lf 57729259987013) (lf 7527172396562072010796) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449944167) (lf 138004279984232) (lf 7449944167) (lf 7449944167))) (node (node (lf 9740205138888510980100) (lf 3441021) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 61026049777679) (lf 918829986595848208) (lf 61026049777679) (lf 61026049777679)) (node (lf 8707854109071898132676) (lf 9371765743541136310324) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 62129856897071) (lf 7305586267904576503816) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 12013707411) (lf 1144000075715338268) (lf 12013707411) (lf 12013707411)) (node (lf 93694038668630720082395158) (lf 774704905331245084) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 135804250415303) (lf 123152819290176) (lf 135804250415303) (lf 135804250415303)) (node (lf 2007273) (lf 6051207674188580175886) (lf 2007273) (lf 2007273))) (node (node (lf 14832345237) (lf 1008913530995081268) (lf 14832345237) (lf 14832345237)) (node (lf 4362592303) (lf 810734798640676894) (lf 4362592303) (lf 4362592303)) (node (lf 1827031) (lf 1130494775464869902) (lf 1827031) (lf 1827031)) (node (lf 3375389) (lf 7674593214670058078230) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1335443) (lf 3440987) (lf 134154915545204) (lf 1335443)) (node (lf 15637815433) (lf 1144031961552699459) (lf 15637815433) (lf 15637815433)) (node (lf 119310502125705) (lf 9371954890327439704108) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040911015) (lf 936856485035114564) (lf 16040911015) (lf 16040911015))) (node (node (lf 24740957921293) (lf 98966985670672) (lf 24740957921293) (lf 24740957921293)) (node (lf 131403384938639) (lf 900819985864507408) (lf 131403384938639) (lf 131403384938639)) (node (lf 1071978771065159878) (lf 1008905279020630068) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 13577312605488510992464) (lf 7305793433487435923464) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 810733704834072708) (lf 86868935335966) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 35737953558581) (lf 810733702350274588) (lf 35737953558581) (lf 35737953558581)) (node (lf 15101272265) (lf 963882476215369804) (lf 15101272265) (lf 15101272265)) (node (lf 1711431637323710524) (lf 118759068123150) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 8191210140077751713934) (lf 100066497790006) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1441187619047702584) (lf 1008893184392560670) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15101305041) (lf 1130534358286712852) (lf 15101305041) (lf 15101305041)) (node (lf 3309861) (lf 7231871364596804927524) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11074084997) (lf 3178857) (lf 1108004267937939512) (lf 11074084997)) (node (lf 11745452171) (lf 900805692213133328) (lf 11745452171) (lf 11745452171)) (node (lf 7181279307) (lf 9371765740242601426990) (lf 7181279307) (lf 7181279307)) (node (lf 1908937) (lf 1130534361642156102) (lf 1908937) (lf 1908937))) (node (node (lf 918828891447050372) (lf 123156241842192) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 16308920467) (lf 963880277192015888) (lf 16308920467) (lf 16308920467)) (node (lf 62128917192721) (lf 9371846809433940754486) (lf 62128917192721) (lf 62128917192721)) (node (lf 16443662517) (lf 8707908112678497615880) (lf 16443662517) (lf 16443662517))) (node (node (lf 118208171532423) (lf 1008900885470511148) (lf 118208171532423) (lf 118208171532423)) (node (lf 11584834534455200006170) (lf 900805693018800156) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 2056415) (lf 1144031961552912470) (lf 2056415) (lf 2056415)) (node (lf 3219847) (lf 8560027921910960783380) (lf 3219847) (lf 3219847))) (node (node (lf 10773132750418740527108) (lf 117660831105088) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 55530505183301) (lf 86868935475230) (lf 55530505183301) (lf 55530505183301)) (node (lf 1876131) (lf 96768029392923) (lf 1876131) (lf 1876131)) (node (lf 3424567) (lf 7305739405685070168100) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4764917767) (lf 3195253) (lf 8707800060372300988486) (lf 4764917767)) (node (lf 130303739125925) (lf 1008893184392282128) (lf 130303739125925) (lf 130303739125925)) (node (lf 100344827939109294114947140) (lf 918829989012013102) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7315742765) (lf 138005085618292) (lf 7315742765) (lf 7315742765))) (node (node (lf 11745222791) (lf 107212853215260) (lf 11745222791) (lf 11745222791)) (node (lf 103915996881045) (lf 123152819290128) (lf 103915996881045) (lf 103915996881045)) (node (lf 64327135043605) (lf 963880277192015936) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577781975) (lf 9076536751577721241612) (lf 16577781975) (lf 16577781975))) (node (node (lf 153935386165256) (lf 1008913530592428078) (lf 153935386165256) (lf 153935386165256)) (node (lf 1548349) (lf 9371954881531346681884) (lf 1548349) (lf 1548349)) (node (lf 761933) (lf 1130517864806744072) (lf 761933) (lf 761933)) (node (lf 3326221) (lf 1098997066267262996) (lf 3326221) (lf 3326221))) (node (node (lf 30239724199943) (lf 1008916278633300040) (lf 30239724199943) (lf 30239724199943)) (node (lf 56630687899719) (lf 7527082324569524437036) (lf 56630687899719) (lf 56630687899719)) (node (lf 7852630117) (lf 1130511269750145062) (lf 7852630117) (lf 7852630117)) (node (lf 3195205) (lf 8560226089090658467876) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1106053) (lf 3293521) (lf 1044936280431722552) (lf 1106053)) (node (lf 15637815463) (lf 123158389325908) (lf 15637815463) (lf 15637815463)) (node (lf 57729259986953) (lf 9371846803936382615596) (lf 57729259986953) (lf 57729259986953)) (node (lf 7986864231) (lf 138005219508342) (lf 7986864231) (lf 7986864231))) (node (node (lf 1138699) (lf 3359103) (lf 1138699) (lf 1138699)) (node (lf 11142328850567594819598) (lf 95665028186128) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8707854107422429315212) (lf 1008905279020466228) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13503521126143666995246) (lf 7674584199774221926408) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 14161436819) (lf 819744752982736926) (lf 14161436819) (lf 14161436819)) (node (lf 105015777091735) (lf 783712101364776988) (lf 105015777091735) (lf 105015777091735)) (node (lf 118211661586583) (lf 8265060189303468556360) (lf 118211661586583) (lf 118211661586583)) (node (lf 1908953) (lf 792723703900438542) (lf 1908953) (lf 1908953))) (node (node (lf 121506572181645) (lf 1144013269854871604) (lf 121506572181645) (lf 121506572181645)) (node (lf 4228309023) (lf 810734801861902366) (lf 4228309023) (lf 4228309023)) (node (lf 1826975) (lf 138003205963790) (lf 1826975) (lf 1826975)) (node (lf 3490077) (lf 7674674279463350894614) (lf 3490077) (lf 3490077)))) (node (node (node (lf 872488965) (lf 3408225) (lf 1071986465498316908) (lf 872488965)) (node (lf 1044931881714614408) (lf 123158389456992) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 128107668906181) (lf 7527082325669036064814) (lf 128107668906181) (lf 128107668906181)) (node (lf 9076870068535266164902) (lf 138003206406212) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 80999653353768227677749252) (lf 10939269136) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8781505959783715651726) (lf 1008906378532012048) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1071978771065127054) (lf 9371909858729212428340) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 7986913395) (lf 8707745983091911983112) (lf 7986913395) (lf 7986913395))) (node (node (lf 810733704834072708) (lf 810742501865848876) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1405158271937331252) (lf 7527091322972686172188) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 761883) (lf 8265105227498765598796) (lf 761883) (lf 761883)) (node (lf 1720444884026638398) (lf 1098997065864609806) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 15033680028) (lf 1144014369366499382) (lf 15033680028) (lf 15033680028)) (node (lf 175926223011896) (lf 900806792530427934) (lf 175926223011896) (lf 175926223011896)) (node (lf 1843409) (lf 1130494776001740822) (lf 1843409) (lf 1843409)) (node (lf 3227943) (lf 8560036937906308562980) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11074183301) (lf 3342697) (lf 7674737355146901635140) (lf 11074183301)) (node (lf 1417261) (lf 1008892084880637968) (lf 1417261) (lf 1417261)) (node (lf 15772262603) (lf 963865983540789294) (lf 15772262603) (lf 15772262603)) (node (lf 7449960491) (lf 138003206504528) (lf 7449960491) (lf 7449960491))) (node (node (lf 17043571204107) (lf 13087146000) (lf 17043571204107) (lf 17043571204107)) (node (lf 31339638464533) (lf 112155823800336) (lf 31339638464533) (lf 31339638464533)) (node (lf 15101206733) (lf 918834387058524214) (lf 15101206733) (lf 15101206733)) (node (lf 69826975260727) (lf 7674512144379207122956) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 963857191810515078) (lf 1144008874291871788) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1548443) (lf 9371846795140289593372) (lf 1548443) (lf 1548443)) (node (lf 1728667) (lf 138005084799003) (lf 1728667) (lf 1728667)) (node (lf 3350935) (lf 1098975076034707476) (lf 3350935) (lf 3350935))) (node (node (lf 12148121765) (lf 10939662400) (lf 12148121765) (lf 12148121765)) (node (lf 97926681115941660810297348) (lf 9371954882630858309662) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892515) (lf 891802896575283236) (lf 1892515) (lf 1892515)) (node (lf 3391803) (lf 8707691955289546227748) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11208302727) (lf 3211639) (lf 1108004268877463622) (lf 11208302727)) (node (lf 103915728511117) (lf 810742494416699408) (lf 103915728511117) (lf 103915728511117)) (node (lf 100344827939109294114897932) (lf 95665028497454) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 62129722466349) (lf 1130538761970434152) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 44531361898509) (lf 918823944650850332) (lf 44531361898509) (lf 44531361898509)) (node (lf 9002857885867424759956) (lf 711654507326717980) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 102762974726246480931749908) (lf 112155823800384) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 140204310421687) (lf 118759068106764) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 221203) (lf 98960341893155) (lf 221203) (lf 221203)) (node (lf 532541) (lf 7527046288075924013086) (lf 532541) (lf 532541)) (node (lf 15101304989) (lf 1130531058946473992) (lf 15101304989) (lf 15101304989)) (node (lf 3326223) (lf 6789140491931134230550) (lf 3326223) (lf 3326223))) (node (node (lf 10847144912192639614982) (lf 1144024264971190339) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 98531217821732469624815622) (lf 819749694476828716) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6778560549) (lf 1130531060959739942) (lf 6778560549) (lf 6778560549)) (node (lf 3211591) (lf 9076734923155465437220) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1597573) (lf 3539285) (lf 118760544796742) (lf 1597573)) (node (lf 12416589989) (lf 139648916504660) (lf 12416589989) (lf 12416589989)) (node (lf 57729796874249) (lf 918828889500385324) (lf 57729796874249) (lf 57729796874249)) (node (lf 7986798631) (lf 138003206307896) (lf 7986798631) (lf 7986798631))) (node (node (lf 13624254603) (lf 3506559) (lf 13624254603) (lf 13624254603)) (node (lf 105015240155279) (lf 900818886352863248) (lf 105015240155279) (lf 105015240155279)) (node (lf 16040730823) (lf 900818887158333492) (lf 16040730823) (lf 16040730823)) (node (lf 140203773452463) (lf 828759097586679816) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 5704425491) (lf 900806791725080606) (lf 5704425491) (lf 5704425491)) (node (lf 135801968320663) (lf 8264925057125391384604) (lf 135801968320663) (lf 135801968320663)) (node (lf 8191327264458147414166) (lf 109958679658568) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2089211) (lf 7674584203072756809742) (lf 2089211) (lf 2089211))) (node (node (lf 10551960965571011592206) (lf 918834390481076278) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8523341855) (lf 7527091324072197799966) (lf 8523341855) (lf 8523341855)) (node (lf 1585320401457348688) (lf 1130494775867523092) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3440927) (lf 972886381230080022) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1409392645) (lf 3514795) (lf 972885284000137272) (lf 1409392645)) (node (lf 1400875) (lf 139648916504688) (lf 1400875) (lf 1400875)) (node (lf 128107668906121) (lf 810743597954924590) (lf 128107668906121) (lf 128107668906121)) (node (lf 1621353597059760200) (lf 1130537660042870852) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 112710479093899) (lf 112155286855696) (lf 112710479093899) (lf 112710479093899)) (node (lf 11879694508) (lf 112155286831120) (lf 11879694508) (lf 11879694508)) (node (lf 62127843418185) (lf 918834384642506806) (lf 62127843418185) (lf 62127843418185)) (node (lf 16309182643) (lf 972891877848776712) (lf 16309182643) (lf 16309182643))) (node (node (lf 3691241495) (lf 900814488306286627) (lf 3691241495) (lf 3691241495)) (node (lf 1515701) (lf 900805692213428252) (lf 1515701) (lf 1515701)) (node (lf 680011) (lf 1144026463994773580) (lf 680011) (lf 680011)) (node (lf 17114783935) (lf 9002686729286012026900) (lf 17114783935) (lf 17114783935))) (node (node (lf 319523) (lf 112155286855744) (lf 319523) (lf 319523)) (node (lf 614467) (lf 9371846796239801221150) (lf 614467) (lf 614467)) (node (lf 827459) (lf 1130512368188047382) (lf 827459) (lf 827459)) (node (lf 3375405) (lf 936845490522816548) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1006706695) (lf 3244399) (lf 8560226106682844512324) (lf 1006706695)) (node (lf 59926403915789) (lf 783713199668314128) (lf 59926403915789) (lf 59926403915789)) (node (lf 15772246155) (lf 7527172397661583638574) (lf 15772246155) (lf 15772246155)) (node (lf 15906726059) (lf 1130537660848177232) (lf 15906726059) (lf 15906726059))) (node (node (lf 9961376916589078724614) (lf 774708756574732316) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 93089501971846011145191444) (lf 1144026463994478608) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1728595) (lf 1144014369366638646) (lf 1728595) (lf 1728595)) (node (lf 13798732086116386390070) (lf 792723703766220812) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 7896026205551422750854) (lf 95668450885678) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 2056383) (lf 9371864809538799108124) (lf 2056383) (lf 2056383)) (node (lf 1810525) (lf 1130493675550572552) (lf 1810525) (lf 1810525)) (node (lf 3514795) (lf 7674728321559367811092) (lf 3514795) (lf 3514795))) (node (node (lf 15369412773) (lf 139646432993344) (lf 15369412773) (lf 15369412773)) (node (lf 125907571875973) (lf 783720897457799212) (lf 125907571875973) (lf 125907571875973)) (node (lf 1990851) (lf 138003206144036) (lf 1990851) (lf 1990851)) (node (lf 3375425) (lf 972885282657959972) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13355835527) (lf 3309943) (lf 1098997070293794896) (lf 13355835527)) (node (lf 6936768500368374268044) (lf 94563637493776) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 112713566560397) (lf 1008901981559586862) (lf 112713566560397) (lf 112713566560397)) (node (lf 130307497500845) (lf 792710509358055432) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10035389073414974177288) (lf 963856087935901724) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1499191) (lf 6641602571436743295004) (lf 1499191) (lf 1499191)) (node (lf 12618104422856248672326) (lf 1144026463994478656) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 9372058511608756486326) (lf 972886380558991372) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1269899) (lf 900818886352986164) (lf 1269899) (lf 1269899)) (node (lf 4094009373) (lf 783713200876404766) (lf 4094009373) (lf 4094009373)) (node (lf 6510338079) (lf 1107970729612066824) (lf 6510338079) (lf 6510338079)) (node (lf 3457297) (lf 972867689532129302) (lf 3457297) (lf 3457297))) (node (node (lf 15503581351) (lf 112163272949836) (lf 15503581351) (lf 15503581351)) (node (lf 13490512007) (lf 819749697698054188) (lf 13490512007) (lf 13490512007)) (node (lf 16443613413) (lf 1130538757541249062) (lf 16443613413) (lf 16443613413)) (node (lf 3375433) (lf 8781695104366632828964) (lf 3375433) (lf 3375433)))))) (node (node (node (node (node (lf 548869) (lf 3375437) (lf 972885282792177702) (lf 548869)) (node (lf 8486322024707295297670) (lf 112161125695564) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8486466154191170060422) (lf 1008900880973955116) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15369543845) (lf 138002669371472) (lf 15369543845) (lf 15369543845))) (node (node (lf 1140924423) (lf 3375485) (lf 1140924423) (lf 1140924423)) (node (lf 8707709976289488437388) (lf 810743593928343568) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130306960629957) (lf 7527091336166825705524) (lf 130306960629957) (lf 130306960629957)) (node (lf 130307430383788) (lf 972858892499451912) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 1543675923) (lf 85769423708188) (lf 1543675923) (lf 1543675923)) (node (lf 65424633258023) (lf 774704903452196892) (lf 65424633258023) (lf 65424633258023)) (node (lf 119311441748119) (lf 1008923970718318656) (lf 119311441748119) (lf 119311441748119)) (node (lf 2023609) (lf 1062968268711362572) (lf 2023609) (lf 2023609))) (node (node (lf 10478164998020038606860) (lf 963869287243235380) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12684992669) (lf 8264925058224903012382) (lf 12684992669) (lf 12684992669)) (node (lf 1843423) (lf 1130512367516958732) (lf 1843423) (lf 1843423)) (node (lf 3277077) (lf 9076536757075279380502) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1204363) (lf 3539287) (lf 1071971072335528016) (lf 1204363)) (node (lf 15637717129) (lf 117655261069379) (lf 15637717129) (lf 15637717129)) (node (lf 110514274869385) (lf 963864885774172204) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638257831) (lf 1130538758749208632) (lf 15638257831) (lf 15638257831))) (node (node (lf 1155085) (lf 86865915133968) (lf 1155085) (lf 1155085)) (node (lf 131403384971407) (lf 98963563118608) (lf 131403384971407) (lf 131403384971407)) (node (lf 16040681615) (lf 8265060178308352278580) (lf 16040681615) (lf 16040681615)) (node (lf 62129856946257) (lf 7674674271766769500168) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 83418980840616371454885892) (lf 86867056287774) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 9076653869361651826838) (lf 7527082315773431414812) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123709622509769) (lf 1008916275210747976) (lf 123709622509769) (lf 123709622509769)) (node (lf 208914994790460) (lf 9076536752677232869390) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 14966579351) (lf 1008906383028650038) (lf 14966579351) (lf 14966579351)) (node (lf 17114325167) (lf 918821190502973470) (lf 17114325167) (lf 17114325167)) (node (lf 15101321433) (lf 138003206012948) (lf 15101321433) (lf 15101321433)) (node (lf 3195173) (lf 8707908120375079010326) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630814725) (lf 3260771) (lf 8560226100085774745656) (lf 4630814725)) (node (lf 11745468587) (lf 810733698323546128) (lf 11745468587) (lf 11745468587)) (node (lf 8560262142083443769480) (lf 7896026214343152943150) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15638241481) (lf 138003206422598) (lf 15638241481) (lf 15638241481))) (node (node (lf 112711552966797) (lf 117653515821072) (lf 112711552966797) (lf 112711552966797)) (node (lf 16308936883) (lf 139646432968720) (lf 16308936883) (lf 16308936883)) (node (lf 62128917192777) (lf 7527172402059630149686) (lf 62128917192777) (lf 62128917192777)) (node (lf 7852564533) (lf 1062968268442927112) (lf 7852564533) (lf 7852564533))) (node (node (lf 118208171532435) (lf 94568939421740) (lf 118208171532435) (lf 118208171532435)) (node (lf 516147) (lf 85769423683612) (lf 516147) (lf 516147)) (node (lf 2056413) (lf 1144037459110920276) (lf 2056413) (lf 2056413)) (node (lf 2080992) (lf 7305649324896429572116) (lf 2080992) (lf 2080992))) (node (node (lf 1400995) (lf 117653516058659) (lf 1400995) (lf 1400995)) (node (lf 1728707) (lf 9371864810638310735902) (lf 1728707) (lf 1728707)) (node (lf 1925349) (lf 1130537656955863062) (lf 1925349) (lf 1925349)) (node (lf 3391797) (lf 1098975077108449316) (lf 3391797) (lf 3391797)))) (node (node (node (lf 2617368583) (lf 3457393) (lf 1108004268743245892) (lf 2617368583)) (node (lf 11068532865973856010252) (lf 918821190502694928) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 44535388872717) (lf 918829987132964910) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584194667) (lf 129756868476955) (lf 7584194667) (lf 7584194667))) (node (node (lf 11745222795) (lf 878301993364799516) (lf 11745222795) (lf 11745222795)) (node (lf 103916265447573) (lf 1008923970718318608) (lf 103916265447573) (lf 103916265447573)) (node (lf 16309182611) (lf 1144014369366868022) (lf 16309182611) (lf 16309182611)) (node (lf 17114783975) (lf 972867688861040652) (lf 17114783975) (lf 17114783975))) (node (node (lf 1261038683465875464) (lf 95668451049518) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 2056363) (lf 963856089681149980) (lf 2056363) (lf 2056363)) (node (lf 6241820749) (lf 1130511267736879112) (lf 6241820749) (lf 6241820749)) (node (lf 3326217) (lf 8707800032884510294036) (lf 3326217) (lf 3326217))) (node (node (lf 125906229436549) (lf 109964249694280) (lf 125906229436549) (lf 125906229436549)) (node (lf 1026930679425286276) (lf 9371729710346070769708) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7852597349) (lf 1130538757407031332) (lf 7852597349) (lf 7852597349)) (node (lf 3522881) (lf 972886382169604132) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 548875) (lf 3178833) (lf 891813893100847160) (lf 548875)) (node (lf 15637733541) (lf 117660831105108) (lf 15637733541) (lf 15637733541)) (node (lf 40136939708425) (lf 900814489111822380) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986815079) (lf 138004548419692) (lf 7986815079) (lf 7986815079))) (node (node (lf 13490004103) (lf 3473789) (lf 13490004103) (lf 13490004103)) (node (lf 11142328850567594852390) (lf 95663149137936) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 8117504253868195217548) (lf 900818886352961588) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 69826572574767) (lf 7674521149379438624776) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 14161191059) (lf 1144021518205829148) (lf 14161191059) (lf 14161191059)) (node (lf 93696104730989123407855638) (lf 9371720694350722990108) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441649815) (lf 1144037459110920256) (lf 119311441649815) (lf 119311441649815)) (node (lf 2007257) (lf 7674521152677973508110) (lf 2007257) (lf 2007257))) (node (node (lf 12684861581) (lf 98966986162228) (lf 12684861581) (lf 12684861581)) (node (lf 4362592287) (lf 7379508364282998194206) (lf 4362592287) (lf 4362592287)) (node (lf 17114587351) (lf 138000521609230) (lf 17114587351) (lf 17114587351)) (node (lf 3391773) (lf 828759098526203926) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1597587) (lf 3539291) (lf 135254427172982) (lf 1597587)) (node (lf 15637880969) (lf 1144031966183538774) (lf 15637880969) (lf 15637880969)) (node (lf 128106595147913) (lf 1144008871808729132) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577781959) (lf 1130517868833275972) (lf 16577781959) (lf 16577781959))) (node (node (lf 42333143965709) (lf 100066497314832) (lf 42333143965709) (lf 42333143965709)) (node (lf 7010555477762724118670) (lf 918834384642424848) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 999913480043151502) (lf 98963563380788) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 1657386792662171728) (lf 7674728314962298044424) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 85771907383428) (lf 1144003926154002462) (lf 85771907383428) (lf 85771907383428)) (node (lf 3825655861) (lf 9371756723147742019612) (lf 3825655861) (lf 3825655861)) (node (lf 123159866687688) (lf 1008918473160163404) (lf 123159866687688) (lf 123159866687688)) (node (lf 2089087) (lf 972886380693209102) (lf 2089087) (lf 2089087))) (node (node (lf 15100797085) (lf 100063074869302) (lf 15100797085) (lf 15100797085)) (node (lf 1441187619047702584) (lf 86868935311390) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1843421) (lf 1130537656821645332) (lf 1843421) (lf 1843421)) (node (lf 3326245) (lf 7305658340891777351716) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13221568645) (lf 3211625) (lf 8707908139066776682552) (lf 13221568645)) (node (lf 15772016811) (lf 918820090991050768) (lf 15772016811) (lf 15772016811)) (node (lf 5167996939) (lf 900815587818078254) (lf 5167996939) (lf 5167996939)) (node (lf 7449976939) (lf 1130538759688732742) (lf 7449976939) (lf 7449976939))) (node (node (lf 918828892453707914) (lf 123151745310736) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 8929043885775664726162) (lf 1008916274136809488) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12396716473473078755400) (lf 918834385179476022) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 16443547829) (lf 6051171644292049518604) (lf 16443547829) (lf 16443547829))) (node (node (lf 118209782210711) (lf 94568939651116) (lf 118209782210711) (lf 118209782210711)) (node (lf 1564861) (lf 7896107269240841109532) (lf 1564861) (lf 1564861)) (node (lf 1826971) (lf 137997836312584) (lf 1826971) (lf 1826971)) (node (lf 3293443) (lf 118759068172308) (lf 3293443) (lf 3293443))) (node (node (lf 10773348923200854310916) (lf 123156241842240) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 55531042086981) (lf 1144001175227105310) (lf 55531042086981) (lf 55531042086981)) (node (lf 1925351) (lf 96768030367780) (lf 1925351) (lf 1925351)) (node (lf 3506487) (lf 7674674287159932289060) (lf 3506487) (lf 3506487)))) (node (node (node (lf 4765048839) (lf 3277173) (lf 1044953874094161990) (lf 4765048839)) (node (lf 130303739125901) (lf 86868935032848) (lf 130303739125901) (lf 130303739125901)) (node (lf 100344237589254090412032012) (lf 9371864819434403758126) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7584194661) (lf 138005219836022) (lf 7584194661) (lf 7584194661))) (node (node (lf 11745353871) (lf 900805692213190684) (lf 11745353871) (lf 11745353871)) (node (lf 134702322458773) (lf 1144037459110920208) (lf 134702322458773) (lf 134702322458773)) (node (lf 12544308438262509879364) (lf 1008916274136809536) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16577781943) (lf 972868788372684812) (lf 16577781943) (lf 16577781943))) (node (node (lf 153935386148872) (lf 95665028358190) (lf 153935386148872) (lf 153935386148872)) (node (lf 4362575925) (lf 1144000075715706908) (lf 4362575925) (lf 4362575925)) (node (lf 6241755165) (lf 118756382826504) (lf 6241755165) (lf 6241755165)) (node (lf 3162383) (lf 8707908119275567382548) (lf 3162383) (lf 3162383))) (node (node (lf 56628540203047) (lf 1008916280780783688) (lf 56628540203047) (lf 56628540203047)) (node (lf 47833655336967) (lf 810742496564248620) (lf 47833655336967) (lf 47833655336967)) (node (lf 7315693605) (lf 1130512369261789222) (lf 7315693605) (lf 7315693605)) (node (lf 3227973) (lf 8707800041680603316260) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1138821) (lf 3375445) (lf 1062950678941237304) (lf 1138821)) (node (lf 12416508041) (lf 10939662420) (lf 12416508041) (lf 12416508041)) (node (lf 57729796874309) (lf 918828887621337132) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449927751) (lf 1130511270958104632) (lf 7449927751) (lf 7449927751))) (node (node (lf 1006739467) (lf 3383707) (lf 1006739467) (lf 1006739467)) (node (lf 97318524510375) (lf 1144009971319816208) (lf 97318524510375) (lf 97318524510375)) (node (lf 8707854109071898083468) (lf 98963563216948) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 17114718443) (lf 972867688592605192) (lf 17114718443) (lf 17114718443))) (node (node (lf 7748434236364146507923) (lf 86865713848350) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107859607) (lf 7379481341585722294300) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804653068487) (lf 918844282663174216) (lf 135804653068487) (lf 135804653068487)) (node (lf 1908921) (lf 6789140487533087719438) (lf 1908921) (lf 1908921))) (node (node (lf 8117414155484147122316) (lf 100066497396790) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8523341879) (lf 9371756724247253647390) (lf 8523341879) (lf 8523341879)) (node (lf 17114587295) (lf 1130531059349127182) (lf 17114587295) (lf 17114587295)) (node (lf 3522845) (lf 972878684648570902) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1409359877) (lf 3440993) (lf 1099008063262589036) (lf 1409359877)) (node (lf 1044936279761125512) (lf 1144037461594194016) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 119310502109321) (lf 810743596075876398) (lf 119310502109321) (lf 119310502109321)) (node (lf 1908841) (lf 1130531062973005892) (lf 1908841) (lf 1908841))) (node (node (lf 81000833945388945089052676) (lf 4496818192) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8781505959783715618958) (lf 100063074762768) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1071978770662473870) (lf 1008905280094470196) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 16443662547) (lf 7674737322161552801800) (lf 16443662547) (lf 16443662547))) (node (node (lf 98966516703364) (lf 819749701120606252) (lf 98966516703364) (lf 98966516703364)) (node (lf 12416639157) (lf 819740899725983772) (lf 12416639157) (lf 12416639157)) (node (lf 778323) (lf 963882477960216652) (lf 778323) (lf 778323)) (node (lf 14093884494345342271550) (lf 1108004265119367182) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 1835166) (lf 109955995164736) (lf 1835166) (lf 1835166)) (node (lf 1597507) (lf 7896107270340352737310) (lf 1597507) (lf 1597507)) (node (lf 843877) (lf 138000521674774) (lf 843877) (lf 843877)) (node (lf 3260711) (lf 828759099465728036) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13221666949) (lf 3359083) (lf 972886384317087812) (lf 13221666949)) (node (lf 24741897609229) (lf 85769423388688) (lf 24741897609229) (lf 24741897609229)) (node (lf 13758980235) (lf 1008901980485582894) (lf 13758980235) (lf 13758980235)) (node (lf 13355938164705535279146) (lf 1130531063778312272) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 25839664226315) (lf 139648916504592) (lf 25839664226315) (lf 25839664226315)) (node (lf 64325255864357) (lf 963882476215304208) (lf 64325255864357) (lf 64325255864357)) (node (lf 15101206729) (lf 9371864823832450269238) (lf 15101206729) (lf 15101206729)) (node (lf 69826975031351) (lf 6051207673089068548108) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 963870386419851410) (lf 1144008871808360492) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 2056381) (lf 918820091528314908) (lf 2056381) (lf 2056381)) (node (lf 2056395) (lf 1130480481410842632) (lf 2056395) (lf 2056395)) (node (lf 3416479) (lf 7674674278363839266836) (lf 3416479) (lf 3416479))) (node (node (lf 11611185285) (lf 7516741696) (lf 11611185285) (lf 11611185285)) (node (lf 97926681115943859833552900) (lf 1144001175227334686) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990891) (lf 1130512369127571492) (lf 1990891) (lf 1990891)) (node (lf 3473723) (lf 9076626836764408348708) (lf 3473723) (lf 3473723)))) (node (node (node (lf 13355786375) (lf 3228023) (lf 1044953874765250640) (lf 13355786375)) (node (lf 130304007577741) (lf 819749693805658128) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912724082885) (lf 1144009971320127534) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315693645) (lf 1130537662727225452) (lf 7315693645) (lf 7315693645))) (node (node (lf 44531361898505) (lf 918820090991370268) (lf 44531361898505) (lf 44531361898505)) (node (lf 9002839869819446395028) (lf 7379409283991684235292) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1761367) (lf 963882476215304256) (lf 1761367) (lf 1761367)) (node (lf 140204310323415) (lf 1062946278478807052) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1286299) (lf 98966985769012) (lf 1286299) (lf 1286299)) (node (lf 4094074925) (lf 774706002963824670) (lf 4094074925) (lf 4094074925)) (node (lf 14832738461) (lf 1130533257969762312) (lf 14832738461) (lf 14832738461)) (node (lf 3375377) (lf 7231862349700968775702) (lf 3375377) (lf 3375377))) (node (node (lf 88859811120685952352403462) (lf 1144024269602144328) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12027736550504384708614) (lf 7527091331768779194412) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15906709733) (lf 1130533259983028262) (lf 15906709733) (lf 15906709733)) (node (lf 3227975) (lf 1044953871812460580) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1138823) (lf 3359063) (lf 1062958375522631750) (lf 1138823)) (node (lf 11879620745) (lf 139646433132611) (lf 11879620745) (lf 11879620745)) (node (lf 12101424440460528091144) (lf 9371864818334892130348) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 6912794663) (lf 1130531062167699512) (lf 6912794663) (lf 6912794663))) (node (node (lf 11476787339) (lf 3539327) (lf 11476787339) (lf 11476787339)) (node (lf 131404458762415) (lf 918833285130780688) (lf 131404458762415) (lf 131404458762415)) (node (lf 14027382927) (lf 8265042163909842763828) (lf 14027382927) (lf 14027382927)) (node (lf 16040911023) (lf 936845488643768328) (lf 16040911023) (lf 16040911023))) (node (node (lf 3557007381) (lf 900827138461597726) (lf 3557007381) (lf 3557007381)) (node (lf 7010591510958326464662) (lf 783712104586002460) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798002144061571222) (lf 1144024264971288648) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056435) (lf 972867688995258382) (lf 2056435) (lf 2056435))) (node (node (lf 10551960982613777399830) (lf 100066497560630) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12819292335) (lf 819741999237611550) (lf 12819292335) (lf 12819292335)) (node (lf 193520556818524) (lf 138000521658388) (lf 193520556818524) (lf 193520556818524)) (node (lf 3473695) (lf 972891878788300822) (lf 3473695) (lf 3473695)))) (node (node (node (lf 2483134469) (lf 3539297) (lf 8560172056890246201400) (lf 2483134469)) (node (lf 3154485291) (lf 139646433361987) (lf 3154485291) (lf 3154485291)) (node (lf 8560262142083443769540) (lf 9371756733043346669614) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1621357445551800392) (lf 1130538759554515012) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 112711552835723) (lf 112163272884240) (lf 112711552835723) (lf 112711552835723)) (node (lf 1466419) (lf 5637668880) (lf 1466419) (lf 1466419)) (node (lf 44535388905489) (lf 100061195796534) (lf 44535388905489) (lf 44535388905489)) (node (lf 9224480056519836713138) (lf 8560226073697495678984) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5838725143) (lf 900814494413422636) (lf 5838725143) (lf 5838725143)) (node (lf 516157) (lf 918820090991345692) (lf 516157) (lf 516157)) (node (lf 12765570287955020955674) (lf 1008923970718318676) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 17114718431) (lf 6125057704176870785044) (lf 17114718431) (lf 17114718431))) (node (node (lf 352291) (lf 112163272884288) (lf 352291) (lf 352291)) (node (lf 680003) (lf 918821191039942686) (lf 680003) (lf 680003)) (node (lf 843843) (lf 138003206029334) (lf 843843) (lf 843843)) (node (lf 3391789) (lf 118759068303396) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1543577607) (lf 3285391) (lf 8707800059272789360708) (lf 1543577607)) (node (lf 11068316684945203691532) (lf 810734797835190288) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1679437) (lf 7896107279136445759534) (lf 1679437) (lf 1679437)) (node (lf 16040943819) (lf 1107999867945271376) (lf 16040943819) (lf 16040943819))) (node (node (lf 9961448974183116652550) (lf 774704902311346204) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 93091568025198314593337364) (lf 117653516222480) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5839167571) (lf 963870383332311094) (lf 5839167571) (lf 5839167571)) (node (lf 13798700558169410289718) (lf 6789140486433576091660) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 1543675913) (lf 95662008434734) (lf 1543675913) (lf 1543675913)) (node (lf 1466539) (lf 963856087936303132) (lf 1466539) (lf 1466539)) (node (lf 6510321749) (lf 1130494775062216712) (lf 6510321749) (lf 6510321749)) (node (lf 3547567) (lf 972885281584218132) (lf 3547567) (lf 3547567))) (node (node (lf 15369281669) (lf 139651063988288) (lf 15369281669) (lf 15369281669)) (node (lf 125907840311429) (lf 7527055302971760164908) (lf 125907840311429) (lf 125907840311429)) (node (lf 1990819) (lf 1044925283906158628) (lf 1990819) (lf 1990819)) (node (lf 3408193) (lf 8560172045895129923620) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11208417415) (lf 3342711) (lf 1108004269548552272) (lf 11208417415)) (node (lf 8707709976289488486564) (lf 963864884028997648) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130305886871693) (lf 9371954891426951331886) (lf 130305886871693) (lf 130305886871693)) (node (lf 130307833233612) (lf 972854494452875272) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 1225023080250851340) (lf 963856087936163868) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 31339772796951) (lf 6715389547731715719196) (lf 31339772796951) (lf 31339772796951)) (node (lf 12617996332616565440534) (lf 117653516222528) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 2023669) (lf 8560181039900245147660) (lf 2023669) (lf 2023669))) (node (node (lf 1286173) (lf 900827139937992756) (lf 1286173) (lf 1286173)) (node (lf 499757) (lf 7379481342685233922078) (lf 499757) (lf 499757)) (node (lf 8523604055) (lf 1130538755527983112) (lf 8523604055) (lf 8523604055)) (node (lf 3490065) (lf 8560027923010472411158) (lf 3490065) (lf 3490065))) (node (node (lf 12282290311) (lf 963882476215304259) (lf 12282290311) (lf 12282290311)) (node (lf 127008023060679) (lf 900814488306450476) (lf 127008023060679) (lf 127008023060679)) (node (lf 15906676933) (lf 101166881374235) (lf 15906676933) (lf 15906676933)) (node (lf 3424585) (lf 9076843009546522525732) (lf 3424585) (lf 3424585)))))) (node (node (node (node (node (lf 90119) (lf 3391821) (lf 7674737338654227218470) (lf 90119)) (node (lf 11879637157) (lf 112157702848579) (lf 11879637157) (lf 11879637157)) (node (lf 1646665) (lf 94565516705836) (lf 1646665) (lf 1646665)) (node (lf 9003074085041038983332) (lf 14496956571) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1140924421) (lf 3391869) (lf 1140924421) (lf 1140924421)) (node (lf 1433647) (lf 819750793317302288) (lf 1433647) (lf 1433647)) (node (lf 121509793800333) (lf 8264961099116549947444) (lf 121509793800333) (lf 121509793800333)) (node (lf 1957999) (lf 6124994647185017716744) (lf 1957999) (lf 1957999))) (node (node (lf 82814444134824463330082835) (lf 107212853608476) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 65425170161703) (lf 7895981168451274506268) (lf 65425170161703) (lf 65425170161703)) (node (lf 122610110881991) (lf 117655261069376) (lf 122610110881991) (lf 122610110881991)) (node (lf 16577798361) (lf 1108004264985149452) (lf 16577798361) (lf 16577798361))) (node (node (lf 10537312397) (lf 1008905283517022260) (lf 10537312397) (lf 10537312397)) (node (lf 1564735) (lf 9371729702649489375262) (lf 1564735) (lf 1564735)) (node (lf 17114603743) (lf 1130531059214909452) (lf 17114603743) (lf 17114603743)) (node (lf 3424537) (lf 6789149499130388987926) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1335435) (lf 3359067) (lf 127557845778536) (lf 1335435)) (node (lf 12416589961) (lf 117660831318102) (lf 12416589961) (lf 12416589961)) (node (lf 119311039013063) (lf 9371909854331165917228) (lf 119311039013063) (lf 119311039013063)) (node (lf 16577847527) (lf 891820483057057819) (lf 16577847527) (lf 16577847527))) (node (node (lf 42332338626571) (lf 94562496643088) (lf 42332338626571) (lf 42332338626571)) (node (lf 105015105872015) (lf 1144013269854748688) (lf 105015105872015) (lf 105015105872015)) (node (lf 14966907023) (lf 918833287546896436) (lf 14966907023) (lf 14966907023)) (node (lf 62129856913489) (lf 972878683709046792) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 99516339626131) (lf 963857187447791646) (lf 99516339626131) (lf 99516339626131)) (node (lf 9076653868811560468630) (lf 7896017197248293535772) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101272279) (lf 9371954905720602493000) (lf 15101272279) (lf 15101272279)) (node (lf 208914994659388) (lf 828759097989333006) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 12819095695) (lf 1008913531129298998) (lf 12819095695) (lf 12819095695)) (node (lf 17114325151) (lf 86867056263198) (lf 17114325151) (lf 17114325151)) (node (lf 15101321425) (lf 1130531059751780372) (lf 15101321425) (lf 15101321425)) (node (lf 3227941) (lf 792724804888477732) (lf 3227941) (lf 3227941)))) (node (node (node (lf 9463472261) (lf 3309923) (lf 8707800052675719594040) (lf 9463472261)) (node (lf 11611234443) (lf 819740897712504848) (lf 11611234443) (lf 11611234443)) (node (lf 8560262142083443753096) (lf 8264961095818015064110) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1908965) (lf 1130531063107223622) (lf 1908965) (lf 1908965))) (node (node (lf 774704907278172292) (lf 117653516083216) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12282388627) (lf 918844280247222288) (lf 12282388627) (lf 12282388627)) (node (lf 53331750363153) (lf 8265042165009354391606) (lf 53331750363153) (lf 53331750363153)) (node (lf 7852433461) (lf 1098997065461956616) (lf 7852433461) (lf 7852433461))) (node (node (lf 118209782145171) (lf 94563637682220) (lf 118209782145171) (lf 118209782145171)) (node (lf 516139) (lf 1144000075715313692) (lf 516139) (lf 516139)) (node (lf 1827027) (lf 139646433362004) (lf 1827027) (lf 1827027)) (node (lf 3162371) (lf 7674584206371291693076) (lf 3162371) (lf 3162371))) (node (node (lf 1466531) (lf 117658683621440) (lf 1466531) (lf 1466531)) (node (lf 1613893) (lf 963857187447930910) (lf 1613893) (lf 1613893)) (node (lf 1990885) (lf 1130538756467507222) (lf 1990885) (lf 1990885)) (node (lf 3424565) (lf 1107982276363206692) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4764852231) (lf 3482023) (lf 972891882009526342) (lf 4764852231)) (node (lf 97318390292621) (lf 86867055984656) (lf 97318390292621) (lf 97318390292621)) (node (lf 59928820162573) (lf 7896125293534955274286) (lf 59928820162573) (lf 59928820162573)) (node (lf 62129722712141) (lf 138004548747372) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 96217938911367) (lf 89620667170844) (lf 96217938911367) (lf 96217938911367)) (node (lf 101716973625493) (lf 117655261069328) (lf 101716973625493) (lf 101716973625493)) (node (lf 1089988771729391762) (lf 918844280247222336) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 17114783959) (lf 8560027917512914272268) (lf 17114783959) (lf 17114783959))) (node (node (lf 153933104447496) (lf 107214061338670) (lf 153933104447496) (lf 153933104447496)) (node (lf 2056347) (lf 9371909845535072895004) (lf 2056347) (lf 2056347)) (node (lf 761941) (lf 891787497707888648) (lf 761941) (lf 761941)) (node (lf 3178765) (lf 1044953870738718740) (lf 3178765) (lf 3178765))) (node (node (lf 8412526040113556504708) (lf 963880277192015939) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1026932878448541828) (lf 810742495222071340) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7047258181) (lf 138000521805862) (lf 7047258181) (lf 7047258181)) (node (lf 3547567) (lf 8560181053094384680996) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 548883) (lf 3211601) (lf 936849889374634040) (lf 548883)) (node (lf 12416589991) (lf 123156241842260) (lf 12416589991) (lf 12416589991)) (node (lf 57729796874311) (lf 8265042159511796252716) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047274567) (lf 138004682637422) (lf 7047274567) (lf 7047274567))) (node (node (lf 13490004101) (lf 3506557) (lf 13490004101) (lf 13490004101)) (node (lf 11142328842320922066958) (lf 963865983540641808) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 8707800064226900869260) (lf 918833285130879028) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 69826438324271) (lf 972859992011096072) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 12013723795) (lf 774706001822973982) (lf 12013723795) (lf 12013723795)) (node (lf 93696104703966975552176150) (lf 6641611578635998052380) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 135804250415255) (lf 139646433361984) (lf 135804250415255) (lf 135804250415255)) (node (lf 2007225) (lf 972859992413749262) (lf 2007225) (lf 2007225))) (node (node (lf 14832345229) (lf 107214464221236) (lf 14832345229) (lf 14832345229)) (node (lf 8523358271) (lf 7527082316872943042590) (lf 8523358271) (lf 8523358271)) (node (lf 14967038111) (lf 1130504671069667342) (lf 14967038111) (lf 14967038111)) (node (lf 3440925) (lf 936845489583292438) (lf 3440925) (lf 3440925)))) (node (node (node (lf 7158066364012550996100) (lf 3318163) (lf 1062977067220303976) (lf 7158066364012550996100)) (node (lf 828759099600830600) (lf 123156241973344) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 119311039013061) (lf 6715425586424339398702) (lf 119311039013061) (lf 119311039013061)) (node (lf 16577781927) (lf 118760409694235) (lf 16577781927) (lf 16577781927))) (node (node (lf 42334217707533) (lf 100060054863888) (lf 42334217707533) (lf 42334217707533)) (node (lf 8781505959783715651750) (lf 100061195714576) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1071971074081079438) (lf 8265105214304626065460) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 1657386792662138960) (lf 972885280778911752) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 98966516703378) (lf 1144001175226966046) (lf 98966516703378) (lf 98966516703378)) (node (lf 4362543159) (lf 819740898383806492) (lf 4362543159) (lf 4362543159)) (node (lf 778333) (lf 112157702914124) (lf 778333) (lf 778333)) (node (lf 1720444884563640382) (lf 972891878251429902) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1294492) (lf 107214598438966) (lf 1294492) (lf 1294492)) (node (lf 175926223028284) (lf 1144001175226941470) (lf 175926223028284) (lf 175926223028284)) (node (lf 15101272273) (lf 1130538756333289492) (lf 15101272273) (lf 15101272273)) (node (lf 3162407) (lf 7674593222366639472676) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10000375941) (lf 3260777) (lf 8781695115361749106744) (lf 10000375941)) (node (lf 15771984011) (lf 85767544340496) (lf 15771984011) (lf 15771984011)) (node (lf 12175328511995280900106) (lf 918829986595995694) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 7315742795) (lf 118761215098907) (lf 7315742795) (lf 7315742795))) (node (node (lf 918828892453707908) (lf 123158389325840) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1482805) (lf 109958679560208) (lf 1482805) (lf 1482805)) (node (lf 12396644407632368042000) (lf 7896125297933001785398) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 134706416615604) (lf 792711609138135052) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 118209782145159) (lf 94565516730412) (lf 118209782145159) (lf 118209782145159)) (node (lf 1548467) (lf 8265042150715703230492) (lf 1548467) (lf 1548467)) (node (lf 1728715) (lf 16846094363) (lf 1728715) (lf 1728715)) (node (lf 3318163) (lf 1044931880506163220) (lf 3318163) (lf 3318163))) (node (node (lf 10773348927598900822020) (lf 123151745310784) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 46734412128261) (lf 963857189192777758) (lf 46734412128261) (lf 46734412128261)) (node (lf 1990887) (lf 138000521789476) (lf 1990887) (lf 1990887)) (node (lf 3277113) (lf 972878685588095012) (lf 3277113) (lf 3277113)))) (node (node (node (lf 9597689991) (lf 3309941) (lf 1062968272603676742) (lf 9597689991)) (node (lf 97318390243469) (lf 1144001175226662928) (lf 97318390243469) (lf 97318390243469)) (node (lf 100344827885064449117683724) (lf 963865983540953134) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7584194637) (lf 1130533264412213352) (lf 7584194637) (lf 7584194637))) (node (node (lf 783713206178758790) (lf 900805692213452828) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 6936804533563976614036) (lf 139646433361936) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12544200348022960848916) (lf 109958679560256) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16577650871) (lf 828759097855115276) (lf 16577650871) (lf 16577650871))) (node (node (lf 237595) (lf 1144009971319988270) (lf 237595) (lf 237595)) (node (lf 4362575917) (lf 774706001621647390) (lf 4362575917) (lf 4362575917)) (node (lf 761885) (lf 118757658787848) (lf 761885) (lf 761885)) (node (lf 3211535) (lf 6125057705276382412822) (lf 3211535) (lf 3211535))) (node (node (lf 10847144912193109418018) (lf 109958679560259) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 12027736550504451858498) (lf 8264952087519248678956) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7852564549) (lf 1130517866820010022) (lf 7852564549) (lf 7852564549)) (node (lf 3293509) (lf 8781587017975575740452) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1204357) (lf 3391829) (lf 1107986675215024184) (lf 1204357)) (node (lf 15637880999) (lf 7516880963) (lf 15637880999) (lf 15637880999)) (node (lf 44535120437257) (lf 7896125292435443646508) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449927719) (lf 1130512370469748792) (lf 7449927719) (lf 7449927719))) (node (node (lf 9597722763) (lf 3408255) (lf 9597722763) (lf 9597722763)) (node (lf 97318524477583) (lf 819754091852234768) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027415751) (lf 1144013269854847028) (lf 14027415751) (lf 14027415751)) (node (lf 16040943791) (lf 7305658325498614562824) (lf 16040943791) (lf 16040943791))) (node (node (lf 1220629) (lf 89620801388574) (lf 1220629) (lf 1220629)) (node (lf 100617327796375) (lf 7527055294175667142684) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804116066455) (lf 9371864833728054919240) (lf 135804116066455) (lf 135804116066455)) (node (lf 1777849) (lf 7231862345302922264590) (lf 1777849) (lf 1777849))) (node (node (lf 1302559) (lf 100060054945846) (lf 1302559) (lf 1302559)) (node (lf 4228243487) (lf 819741997895434270) (lf 4228243487) (lf 4228243487)) (node (lf 1843297) (lf 1130485979774369812) (lf 1843297) (lf 1843297)) (node (lf 3359007) (lf 9076626829067826954262) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2483101701) (lf 3473761) (lf 7305793459875714990136) (lf 2483101701)) (node (lf 1044936280432230536) (lf 1144037459110920259) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 128106595131529) (lf 7896017207143898185774) (lf 128106595131529) (lf 128106595131529)) (node (lf 1621357445551800420) (lf 1130533261996294212) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 81000834017453136196747268) (lf 109955995164688) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 8781505959233624260750) (lf 1144014369366392848) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1712209) (lf 1144013269855240244) (lf 1712209) (lf 1712209)) (node (lf 16577880275) (lf 972886380290555912) (lf 16577880275) (lf 16577880275))) (node (node (lf 1237015) (lf 94568939257900) (lf 1237015) (lf 1237015)) (node (lf 12416639157) (lf 819740901605031964) (lf 12416639157) (lf 12416639157)) (node (lf 778315) (lf 9371909871923351961676) (lf 778315) (lf 778315)) (node (lf 17114783983) (lf 7674521155976508391444) (lf 17114783983) (lf 17114783983))) (node (node (lf 1835164) (lf 109964249595968) (lf 1835164) (lf 1835164)) (node (lf 565315) (lf 8265042151815214858270) (lf 565315) (lf 565315)) (node (lf 876645) (lf 1130504671606538262) (lf 876645) (lf 876645)) (node (lf 3309863) (lf 882802294994272292) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221798021) (lf 3162479) (lf 8560181070686570725444) (lf 13221798021)) (node (lf 59926403964965) (lf 1144000075715018768) (lf 59926403964965) (lf 59926403964965)) (node (lf 1925323) (lf 95665028333614) (lf 1925323) (lf 1925323)) (node (lf 16040960235) (lf 1130533262801600592) (lf 16040960235) (lf 16040960235))) (node (node (lf 17043571204103) (lf 139646432993296) (lf 17043571204103) (lf 17043571204103)) (node (lf 64325255864341) (lf 1008918473160097808) (lf 64325255864341) (lf 64325255864341)) (node (lf 123709085556937) (lf 1008906378532257846) (lf 123709085556937) (lf 123709085556937)) (node (lf 65427854778423) (lf 972859992279531532) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 963870385950048390) (lf 810743593928343587) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1564851) (lf 7896125283639350624284) (lf 1564851) (lf 1564851)) (node (lf 1663131) (lf 1130481580922486792) (lf 1663131) (lf 1663131)) (node (lf 3449251) (lf 972878684514353172) (lf 3449251) (lf 3449251))) (node (node (lf 15369347237) (lf 13087146048) (lf 15369347237) (lf 15369347237)) (node (lf 125907840344261) (lf 6641611587432091074604) (lf 125907840344261) (lf 125907840344261)) (node (lf 1925315) (lf 936838892849070116) (lf 1925315) (lf 1925315)) (node (lf 3522875) (lf 7305793448880598712356) (lf 3522875) (lf 3522875)))) (node (node (node (lf 10134610055) (lf 3252619) (lf 1062968273274765392) (lf 10134610055)) (node (lf 130304812884133) (lf 94562295316496) (lf 130304812884133) (lf 130304812884133)) (node (lf 130306155323595) (lf 963865985285799982) (lf 130306155323595) (lf 130306155323595)) (node (lf 7315497005) (lf 1130537662861443182) (lf 7315497005) (lf 7315497005))) (node (node (lf 44531361882121) (lf 89620667334684) (lf 44531361882121) (lf 44531361882121)) (node (lf 9002857884217955877012) (lf 711654508668895260) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 65427317907527) (lf 1008918473160097856) (lf 65427317907527) (lf 65427317907527)) (node (lf 140204310323383) (lf 1098975075497836556) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1302683) (lf 98960543318068) (lf 1302683) (lf 1302683)) (node (lf 4094074909) (lf 7895981169550786134046) (lf 4094074909) (lf 4094074909)) (node (lf 6510338135) (lf 1130534357481406472) (lf 6510338135) (lf 6510338135)) (node (lf 3408145) (lf 7305649325995941199894) (lf 3408145) (lf 3408145))) (node (node (lf 12282355879) (lf 112161125466188) (lf 12282355879) (lf 12282355879)) (node (lf 14430052551) (lf 7896026213243641315372) (lf 14430052551) (lf 14430052551)) (node (lf 15638241477) (lf 1130534359494672422) (lf 15638241477) (lf 15638241477)) (node (lf 3293511) (lf 1062968270321975332) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1204359) (lf 3408215) (lf 118761215885392) (lf 1204359)) (node (lf 15637815461) (lf 139651063988308) (lf 15637815461) (lf 15637815461)) (node (lf 114912455614661) (lf 1008900880974118956) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040927463) (lf 1130533261190987832) (lf 16040927463) (lf 16040927463))) (node (node (lf 13624270987) (lf 117660831105059) (lf 13624270987) (lf 13624270987)) (node (lf 131403519221903) (lf 98961684070416) (lf 131403519221903) (lf 131403519221903)) (node (lf 16040730767) (lf 900818889037381684) (lf 16040730767) (lf 16040730767)) (node (lf 17114718383) (lf 118759068073992) (lf 17114718383) (lf 17114718383))) (node (node (lf 5704491029) (lf 918823944785068062) (lf 5704491029) (lf 5704491029)) (node (lf 9076653869361651925158) (lf 9371729701549977747484) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076770979996205891734) (lf 8265105225299742343240) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2056427) (lf 8560027918612425900046) (lf 2056427) (lf 2056427))) (node (node (lf 10551960982613777399822) (lf 100061195821110) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12819292319) (lf 819742001116659742) (lf 12819292319) (lf 12819292319)) (node (lf 1585320401457348688) (lf 1130504671472320532) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3490079) (lf 8560226081394077073430) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4630618117) (lf 3162467) (lf 972886383511781432) (lf 4630618117)) (node (lf 3020251147) (lf 711654505045000208) (lf 3020251147) (lf 3020251147)) (node (lf 7969930299079227113608) (lf 819750793988456494) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1621357445551784008) (lf 1130517868967493702) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 95118293049477) (lf 10939432976) (lf 95118293049477) (lf 95118293049477)) (node (lf 3691421747) (lf 117653516058640) (lf 3691421747) (lf 3691421747)) (node (lf 62128917192781) (lf 1008906378532094006) (lf 62128917192781) (lf 62128917192781)) (node (lf 2007157) (lf 8707800026287440527368) (lf 2007157) (lf 2007157))) (node (node (lf 5838921751) (lf 900827139401121836) (lf 5838921751) (lf 5838921751)) (node (lf 499763) (lf 85767544635420) (lf 499763) (lf 499763)) (node (lf 1827037) (lf 117655261069396) (lf 1827037) (lf 1827037)) (node (lf 17114718399) (lf 792723704303091732) (lf 17114718399) (lf 17114718399))) (node (node (lf 417827) (lf 10939433024) (lf 417827) (lf 417827)) (node (lf 1614019) (lf 7896125284738862252062) (lf 1614019) (lf 1614019)) (node (lf 942147) (lf 1130531059885998102) (lf 942147) (lf 942147)) (node (lf 3457325) (lf 1044931881579905060) (lf 3457325) (lf 3457325)))) (node (node (node (lf 2617319431) (lf 3375473) (lf 1044953873959944260) (lf 2617319431)) (node (lf 11068532865973856059428) (lf 819741997224149008) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 59928820162635) (lf 8265042160611307880494) (lf 59928820162635) (lf 59928820162635)) (node (lf 16040943787) (lf 1130538760359821392) (lf 16040943787) (lf 16040943787))) (node (node (lf 9961448981879698046982) (lf 810737553593761820) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 101716973740197) (lf 123151745450000) (lf 101716973740197) (lf 101716973740197)) (node (lf 7718232147) (lf 9371909859828724056118) (lf 7718232147) (lf 7718232147)) (node (lf 17114783987) (lf 7231862344203410636812) (lf 17114783987) (lf 17114783987))) (node (node (lf 3825393685) (lf 900827139535339566) (lf 3825393685) (lf 3825393685)) (node (lf 1466523) (lf 1008892084881096732) (lf 1466523) (lf 1466523)) (node (lf 6510321741) (lf 138000521560072) (lf 6510321741) (lf 6510321741)) (node (lf 3178761) (lf 972886381095862292) (lf 3178761) (lf 3178761))) (node (node (lf 99517413499013) (lf 918844280247222339) (lf 99517413499013) (lf 99517413499013)) (node (lf 1026932878649893058) (lf 7895990184446622285868) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 8929278100447367282850) (lf 1130531060825522212) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3440961) (lf 9002893903664964468772) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13355901063) (lf 3449251) (lf 1062977069904658536) (lf 13355901063)) (node (lf 8707655931444491223180) (lf 1008900880973791248) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 121510062301381) (lf 1144009971320356910) (lf 121510062301381) (lf 121510062301381)) (node (lf 130307833233580) (lf 792711608869699592) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 1225023080250851336) (lf 963877533110681628) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 31339772698647) (lf 774704902110019612) (lf 31339772698647) (lf 31339772698647)) (node (lf 12618104422856248672278) (lf 123151745450048) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16577896665) (lf 972891878117212172) (lf 16577896665) (lf 16577896665))) (node (node (lf 10478020865789331144716) (lf 918833290969448500) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 499741) (lf 7527055295275178770462) (lf 499741) (lf 499741)) (node (lf 6376054815) (lf 1130485979237498892) (lf 6376054815) (lf 6376054815)) (node (lf 3522833) (lf 8707601875600417259542) (lf 3522833) (lf 3522833))) (node (node (lf 15503646887) (lf 963882483530252364) (lf 15503646887) (lf 15503646887)) (node (lf 118210990497927) (lf 918828887084367916) (lf 118210990497927) (lf 118210990497927)) (node (lf 15906676901) (lf 138001058758712) (lf 15906676901) (lf 15906676901)) (node (lf 3457353) (lf 828759099599945766) (lf 3457353) (lf 3457353)))))))
set_option maxRecDepth 524288 in
private def p31887 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10ce02a8432a3ff06ec30e81f2886710cc1f251fd83423c6a8fdc7f723da07c28fcc7d90ff246128fbc187009e033a803d0071f5e3de47f18fcd05fe0be43dc87d910fa1c0c7f984f90d661b728e9d1d30f7147d6009801f025909ce139826706d147ce0c381b6a3e3035400851ef82c23de28eec013003e47728f6c82f0f6d46868d087e8a3d7175435051e984ea122406551e78bc618ea284c5090a0a15628f2d1df0c75478e31d91e1a306477e8aa884aa3bb061c09651db8fb21fe48c14521878210948b1451f8a3e151c29051d98c024592856c3bf2159475e0278187231d475618482f8a3a71f644298636a3a3101c210863b0bce3f628e7c03700663b8a8e6c61909f20fca8e5c82f0ec50c96316807508090c8e1918357064947260239024a28f06e48a342f983760be28e3c157002e02428e2c1bb060207cc8b8863ca3871ecc8e0c8770ee1176e2ed85cf0a1a10128dfc017002605428dec01302a50be6308806903e50bd617c834f05e946ee2c583f70a3146e62e086d91082220c439415986e60df45f3415582b2007c0aa468588a212b2340c6850b8a1a028dbc56b015e44fc33b8263111a1efe43387be813f12cc255809f01dd46d6307863aa36708f414851b18c0a079a8d7c09f005d46b632b86a0a357025c0634205873e0e8c10251a9873a0c728d3c10902a541262e185c50d41411e82290490d46411a8d2d07920ea1a8c83b51a38bfa43728d0c8810fe2460a803c60f0c22401a0e6c1b9007a096c0e6519f821204c28cec09701dd409604b80caa043408c81286a32041466e0e191998c5e08128cbc3bf0ae20f9a3ebc89d06961f9c3eb519589c6163c28c5193861a22643e5c87f0f9546461df860507cd463e04b80c890d7220c435518d838a091c017518b8e6e1a828b7c06122dd462618081f2a30f00842ef51858c3a460e1dc83f0a3030a7439f86a0a2ff1ea4436c85d10d945f61608368a2f701540965179838618ac2ef5177a1521d7a8bac1110a0a139a8b9c58509591d864418760a2e342a44254813905e204a8b7c3b907e2022c3f888810ebd45b620d840f1ad145ae71182d31b5945a627691679116206643f8818a2cb0efc21a9163809a0f928b0c5df0e3a1adc2ac41d1837200f42f481d0a2bf0d2c3ed88950fa11eae0dc87ab03a1221e1c583aa8eab221c3aa88330b3945761b883aca2b70dcc39251598ac21c8a1e8c3b707a1455e1dc83eea2ab22043f85153837207328a8c0710121453e118823903f202428a6c3790e49452638e9148a2970edc2f3841507a1452635a8558a28f0b4c2f48041039d4516122809d01dd033e084812c819b033400a80ce8a6314c42ce514382e20e4c09d819ca2830e2c88f513f86fa19dc394513d86e615842bb913b8b3e14c61d78473907220ec3f1446f88de14c423951398aba166209ac56b0cde428a097c4ff0eae1e6a005c12f002e04d2001c00b0006119405a513780aa0f823a5c0110e961d2289ac59f22671ccc84a88308f0f21fc3c35131874a1d02897c5f707bd44b62f481cca2130f04884512b813a0a8407751298dba16e431d51278342054c08884a3094e1564892c1b50ae606ba891c2c906d14486160831ea237068488d80eea23f0dcc1d7511d80aa04c288dc02502a54466440884a904705d441151178212055a3a0c71b0e811f3e42e87ce90df0efc1f384d107c9215e44088568e9f1d3c4375115892e12642898558a2271e9442651118c0a015c1f1510f8aea06da886c18b0ab1442e0d08151004a03ba3d2c8830f494426286842708091eb6084805305da04c23a9c7530f59028e0bd80a2904715641aa81948f2f208c3cb51078ae21144269848ca20b127488250f9a1f21e5a882c49b0565440e38d82050c5618bc3a051018386081287fc3f7203543f60848150a1f7091415c82b2a1f3225441850f781da091415950f5a1ce167a879c1c30c620812878c1ad17851da643b87688f0b21743c250ef8ae21232876c8830fd543ae418881d912a2072874c78d10651ef644487bca1cf427c41950e5903a208e44a8884904320ec41147578eae20823d5c7ef105e1eaa871c64b088d438600480010bce0f4431d90df8fd6220c42650dd8cae19fa449c8930d591f1e3e3887f1115436e12282aea1b31e4c44748939126225442f486587362e623acc75910c942f61bd90bca1af425444250d5864e434e1ae82b6a1a307140e38368a19f091414050cd8eb21dec07e50cb8fba1e36444878ca19342cc1d5477d8fc603f43adc75b0ef9431e0e9838104f51f1644487c4a18b0f0c1e28558a187137427f50c18186077c14150a1a1421ac285fc67104c542f62b790bb8ce21ca285cc2c1216f09141c08368a16b05bc2b78182a167427c3ee50b18702074c14150af8ade1c9a856c60107c942ae3d190a991021eba3f2c89d07561d763ae87e48f87219c3e150a78522217c3e0c8950f814296084802ea1471ab439490a190c2427e4448886a13b05c41c683af033e426e3ed9099912a1e5a84bc89b0f3f20ec3cf5095912a224a849c0a5050142461c0827c907f17044258881107d423e1d7908d912622543ed508b871642261b8816f075e02ac3f181850f271d6c3c943b38f1a22243bb43b187660cf41d845a388a6122a2d0c5a30a5e1682843c32f07120ec2842c4570955) (ReplayFast.packedGroup 6 0x1fc61df91108ee3019c0368f108907120c1f143ef86ba0d6418f4035806a3f8c7ec806d0fe10f9630783b923ca0fba142c3bf22c500d601a83e50ee200d41428631078201c477184049e37062c06743e5806a0f943b8c42b1fd10f963b883e51f991dc67d783c1006a0a140388f47064a10147f986291fde1dc478d8091002e493a7a3c2851dc714347f44771806a0a140388065051646243d988770ee2024400b804702a63b8c0cb900683e718440dd876503e50a1601a8f79224e01cc8e78fcd02be3d1c91c8f791fd200d4203842b1fd601ac7f1427f84fe0d4414251cf806a0854893c3e51ef23ebc0349127080e3f3401a8faf00d2473c7ec51279fd23fae7bc91d1006a3f648e68ff3224e3fac8ed91e38c1a1d948ea51db806a08547d751d19fb23de47e680350856473e03a9232a39b10ac1e0850b0649446632b867ca173065c0da4fd99fb23fa23d7c60f0f5e44648da5007812a037a172c5fd05c93f6638b8fd89fe30e7485c4fd98fe207a47f180351fd63f348e6840708163f640268ff11e8e057c8a88f789fe300d48ec8ff11fd644c480351cd9fd6449c7f1860f23c53eee08491cc8fe33ebc7dd80348f731f643dc47af83760ee43d787f103e6481c1f951cd8636055a898c04922a144a622a84909f7708447dd5127806a3fac2f085e72489421622884909d2701bc0484dd9a2e218e26ebc6572109220e30791da902f163489847eba3121d968b8863a8ec7477c31c475f88a212aa01ac03507cb1c5c7f440359d263fac01a84191fb20efc7f484131fc6101c3af805507ca170c9248f790a1a496a3afd24d1d251d26444881687e30efc92943d3a1960ea201ac0351fd1046e22b867c80b345242ac811109cd00d67dd8e931fd60fc401a84f50a1614347f98f7900ba05847e680592252046a02cc309023500d67dd8e9300b200d402f811b841e3eba01ac05907e23eec7498feb1bb2375c8f78f7900fe1d8c8e78ff30c1a1d7c7a380350116449c78d87111fe2179431d884b11021ebc08d86310c523ebc7f781bb051607c208dc75f1e8e01fc1e08405041e3ebc0dd8feb084247447ec884d10960edc2f3888311021fac3a487af07a607c408d91f08ebf01fc7f5911705f60c547d781bb0ebe07ca3b1c3f123de3de403f83c11fd61d943b191cd0fb220bc7d788530f6e06ec30881f305f6055c00b863b23a217842f383e51fb147ee1db83d2a3df01647f591cd1f5e18448e78ff323aa1d7e3dc87d910a61d7c31d51cf8e1201628e6d1cd00b33a4c7e691cf00b2017402d8f7924163c6a8e7cfcd24960fc403f91cf24ce3a4a8e7c3f107823eec7498feb0eca473c3ec805900be017402d88531f5e3de478d8631052e10148cc8ff30c1a47428e7c3f107823eec7f587650ec61f6441788530f6e47bc03f91cf1fe618348c491d11f5e18c420251cf9fd618b492a91d10c1618447f791fb1f5d3fb60dd81f28b7306ec308922887e33a4c7f58fe30772183c03085b907e213d491d83f28ebf179490943f19fc63a4c030875f1ef2491c7d7926307e23a4c0308155243e1fdc41788511fda473c8fe521fa43e3a4a7f6cfeb236a179c7ec80511fd90fc67f5860f07720bec1f891fea4c749947f152479fc616e48e6c20f1f751d7e3af8ff31fc616e4749806107723fac8e6923b8fee20bc428925924271c447f851fb8532466243dc1bb24260a2c8fd475f9fc61c242dc43f18f721f641f845b99f9a3a4c0308feb0c1e0ee431a823524c613d41f987f70fe220bc440885110f61d7c9238f790a1e01f47f98163236a3d1c2dc86dd23ee0bec8e7923aa4c73fac31a82351f9a3a4c030924b00fa498c3ec876524cf058c7a391a703423c6c8fb91cf9dc6473c90dc0f101150fc63fc83f0a33301f40e1831b23313fb61df8feb0c1e46d48f385e124363fb2932ce9300c21d943ec92638ff23fac930c60f230544a630881bb03e61ee43ec885310fa44a22dbc5b70c71497e072802ea4bb122433e525b80fe10128f7d1ef1d2549662f291b4a4af183c8f052178d3e44c228ac515242d129e2538558a4ab0f0403f85170809210632686930b8221644418840a4a701541f2523780be186c91b51358af244d2259c4510ab112be2578549096549462f784eb0d911db6440876c90b721dc42d524da49a3f32927c1a102a549360b18f468fa322543e8834aa4973de4924cfcd248f05847495245a2ca3f62921c38105ed4906062812ca47f0e0c1b4523d85fe47fa91dd1fd21f948ce9198090a47301240485237a3121acc906c6dd241a1ee291ac6ef064548ce024815f1e8d47e603691f9231148c6377851ea45f0efc1f2522d8a9e152428c522b808e0242914c2ff03e5489e0d084ad0a9e146290dc48907cd0b961df805124350b8617282e106d1489622884b0a31306ec8c45223830e06ba910c50d234d487e0309184a43b0ee418491cd23fe47b68f687f6a43712241f15219890e11ec2ac52178a22156290ac58b0ab147e68fc87b8a42718548c15211830e013c06451dba3b61ee2907c6df0bbd482e0b18f470342469a7f5d20b1fd548363ec887c8fdf220c42085c08e9f1d3c3f74871910221c2905c7131fd110ce2fb8432a41306ec02f91898c364622903c4f5240b0bec0ab4433877e10ca901c24d06d11d863b087eaa40306ec30d830903e5)) (q (ReplayFast.packedGroup 6 0x479c2f38f7f05ca3dd231fc32f157110ce03a84050c1246140fa80dd006a10cc31f8075230a1014304843300c60c94191922b0122013453180f3239e3b9c76f8eeb217e3b72531cacb027e2aaa31fc22700ea02440238a9b0b6f2b2c09f813d1556298c2d2c593073e06aa219cf7d1ede3e04032828b0d4e07c43d990a910b6212c2db869283eb00d40fa84331e2201cc444821922c510ce06e81f51e1600d431f85a523e23b342198f09045a057c78a45a5a2c63c7c8978075064a461430891d91e4a3c8479183090d4e17948e982f883eb07d410c85a49e97057c7a245a583ea01cc444863f006a3f74026852d0b4a0f8279ec15f1e793d0e02685f707c507d60fa87130c7d07d60fa80351e963d0c11391369f0b184430e8fe69e973eb42078fb29e8700d40fa863f1fba476402680dd01223d2c7c28f428b4b16943424f85a2ea476c8ee8fba9e9745d48ed82ff01e6440c8fa8f850a5a06b47a58a5ea20745d47ddc15f1f753e1600f91f5026206247c1c2c105e13d2e09e8ab09e873b9c2078ee083eb00d406e863f00ea220420281f50b86089c8b2912a83eb0c9403a8881230a101430481f5064648ac04892390062013489691c301e602548e881051e9610547a141f59ee6481c7be8f6f1f023e148ec80650d4e0a2c0fa8f832152179442586368c7f00d431f9103243b08ac7de463f8c7e485e026807501213fe627c8ff8a4270bfc893520b85860452903cf7d082a3dd28ffc451091946863078067007e468488d50bf8bce1faa31fd0bf00ea22047ed84151fe918f631f85b50c7947f62fe9084a3e301d444051ef8b2a06aa8f6c4550145374e6e98dd50ab1476e7be840f1eed43561ce90d4a3a301948ed91d11ee60c247ea51db80ca47447c2c2ff06023e128e8c1bb115e3fb43a687b6a38f11941e840dd81ba0864115915100e2005c0ab82fb02a6471c4408047009a00d47dc91271e22473c7748ac70b261a128e3c07101ba22048a8804d006a1c4c85f4ecd9e32102478b4a9b81e63b6a06ed151008e0134018801700e200d40ab82fb01ba2a6c78f8f191d9a3c5c88d87e921523fcc78891c584223c4a54dc0dd006a01c48a8804d008e005c0a9819702ae0bec8e280491536449c8e785930d0a471a8e7c0f31db6084476c51c780e20bec8e2912700ce2b1c77482111f7e183c8c187f52382036c04a8eda9dd33b642328faa953700c47f38ee11fae3d14079809508ca446c3f68769016a047c56440dd806a01c48a8804d008e005c0a9819702ae0bec8e2839f006210147a38889230a164c30484b108a2037478f8ecd1e423c5c353911b21be464206ec07105f6471406e80f31dce3b647748edf00ca3fb435391712321037603882fb238a2b1c54d91c7044e03728e3cfc908ca3b7254dc329063e0b0454d83311571471689791c301e602548e28fdd9fba3f9c20a8fd6a38b10144448609225a01947f687b32382036a8e1cee7082a3b7a8dbd1910bce010c42690ed23f51d467d38751224e3cfc17d91168ea31dc41dc8f131f4e3b6c0dd8feb224e025401d87f905f61d440818156a36342640ce40dd9e263e9c7e18edb00ca03728c8c5e70c7146163148404a2eb3f442078fcaa2c73c7c2078f18a26f3ee42078fbea25f3c7c20a8f16a25b3ecc20a8faaa2573efc20a8fb6a24f3fac8f68ff2a23711948a54fdd881e10247ee50f3a1e63faa888c5fd07c5442e2a3854f095944262fb922e81bb025414580dd238607c2881cfe5081e3fd2879c7f90f7207c285fcfe508123f6a43fc53f10fd42be2c286849f773d2c2078f44912b216c34948898c621012440c623080921fe2a184ac90f7158c2ce4059a18a016243cc077238d21de30891c48fd718443f548678c2a21ea42ec37d236d215602b9190909301dc885484780ee446a422c1c32205210e1be90be89070efc241483b80fa3eea41cc301246d20be036921c905b01b491e47e7837244b20c1c16f030506660b88198833f05c40cf41cb8372072a0e7c1b9039d06160b7818482ff05bc0bf418182de06021eac3b707a906760b8819c833705c40cd41f5837607d21f9c3b907e507c60dd81f083df06ec0f743f587720fd2083c7e7020d1e863f387a08f2b1f9c3ca477f8fce1dfa405c83b10711f6641d880a8f1320ec3c447518fb21d423b9c7d90ee51dae3ec876a889f20bc227474d905e1d323fbc82f0fed202643388088fff219c3ff477b90ce1dea3fec87f0ff91e0644487808e8f22243a348079112201a32ac8950ca91f4e44a87d28f9322543e4482b90ba21e2408c8771021004644080108cab215432a45c190921702414c8470b81209e42285c09007210c2e0453d905a14f23eac82b0a791f4e413853c8f0320a429e444f9006113a1a5c7d506951d1e3e9834a820f1e0408340118e8e00423a6c74d00211d463a88010a00f175433f45db80fe176a7f9c06d23fd0c961e08324840b070c10245ed838246c20e6c5ed03993fbe1e291749fd701b48c24fe9877e44da7f1c3bf225d3f6603f91089f9b01e4895411582f2045235ec71d0d7909460e28250832b05d40ca41e78382079a1f0c3bf07c10f9e1df83e68cc31c7c330440587821012166c1c70599139e1e284e6835705dc0d54faf86fe42ba1f1c3bf07c50f7e1df83de9ef3164490b4f478c5a4952771c08121e5) (ReplayFast.packedGroup 6 0x10b48f84fbb80ee42927d8c10b05993b967d881e68f8701e47724133870a04ca1a5c61100be12547f682bf07220a443e1834a94c713ac53144838c0a10bc2414fb38fa21eec1314fb1818a002a7d6c05107c13eae210922e9f5318041f34f858cbe09427c0c03300b6486a7bec6051ef93dfe286842111113dee3028f7a9efb10bc7bdc057245d3dde14382ba8a0f141c28185589eeb0a2c24a47638c161d8a7b7c5af0a593d2e02a90ac8907014424144a78946129a7a4c18723553d0616a8f409e8b17cc1e84f418be2073a79ec40d23053c962f991c68c2b185401980f722dd3c8e22986609e430b041904f1f8342488a78ed17703e13c6e02182d3039d3c66022840b039e444c8da4f1785820e741904f1580960242788c04b04fd3b9e17f81f28d73162c28c4543862a1ae477144958c2207c2247c48f0a861252772c2ab0c56440276ccff91ef51ae60fb80ed02a903761cf832080cf1bec27286b90229000e03391c50005019e00182191db203742038ee71dca10d40338fbe9e1716743c0883280cf019c4088fb69e1312241f34eeb82124472774c6a71f853b9e06e8ee50856000c1088fb89dcb3b647de4ee1849a177a2a3c5470a9e12c276fcf1b00b13b763068fc69db308440014ed5862a05522a6c54d0aae12b26eec5cd0cf937562c981aa8133197c04c825098bb165c0da4acb88c6452a3fcc45109151fde1d083688feb0ebc3a8d08d0e6516e60be81b6887701a42dc42738bce478a001c0dd000610ec90e400380063efc06e8003046209cc20387f51f4e3ee441787508feb101c2128fa71f6e179c8f187518e0a3f1a139c0dd0006023420382731e263dc47d380650c223ee47f588670ea245547e1884b0c76479c2f085e71f823edc32b925c84e710ac7de400381ba101c113800304e63ecc7e892131fce10ac7fa4771830e002a139c003044e037420382731e223c5403482ff03e617942f38f231e2e476478e42738006037413987710c1e1fd47d64763a3061a9c3b147718ee23eac2f38063080e18ec42591550fea460c7d647f588563ec23b8c4351f6109ce1398771044e3f242f38611080e18ec42591551fd63f2c2158fce8ee3018c20385b905fe1edc3fb8feb0ee210ac2198fd68ee310cc7ed4273844e101c21284351f9e018c2dc87b70fee3fac7f2400381ba101c0018f111e3e18441398f190ee21fe43fa8f168ff310d478e47e990961ece8aa8fea84e710ac78e400381ba101c0018f7d1ede09cc7bb8feb22aa212c3d98f750bce46d23d9c4351ef509ce2158f7a82331adc2734003844e0374046808f080e000c08c87b3087a09cc6ef8ddd1fce3ecc7e880671fd6219c7c291270ff23fec17d83010f72055c0aa8ffd03e2009408781110c4e1fa2139c2731f5a3eac03388118c1e1fd68c185e723c909ce01a8f8504e63f2c7e48feb0bce449c3f9915505f643b442581572322009408486a91e823f4c0218275102109ce032827302ae0bec3fa8fec84e701940128179021e04243fa8fed23120bec0aa82731fd64554425863b0bca179c7f086ff1fbd09ce6ea8fd71e8a179c021863b109a068c876827310230f4422e80ca8feb1edc85487f710963fac7eb87ed8bce18ea3d9c1190006037421a87b31fe91fa6143887f0b261a142ac80cb0cba09cc1d386a08f6710d47d88435011a023c20380351f0a3f947f5912722aa0bec4258157004a47a47fb85b78bc61aa431c411980060374046808f080e10ac2128118899f0bec0f94119806a3fd47d880650c223f6c2f3843305f6055c31d80250212213408c8f4921da010c8a541f58ae2122a08cc45d08c6032c13a8ff6800703740468407006a000c26785b70f6604647d691a11f5504660dd811903ea0edc7eb47b39dc23b6476f8feb0bce455442591b483eb02540328f8502323f5c01f81f48b6f101c21a8fe51f62046477244cf9fce3ecc773811980ca02540798feb224e1fd417d91c102aa065c06d400381ba02342038035085610947ed80030212469c0ab819705f62b2c08c80f30b6e473a08cc1191f663b9c0328095007e036c3b791c121da1ecc1e885b51fd9046608c8c5d1db1046604a803f105a1fb43b48811016a05f40db8597099d000e1db8fb11e923b947fa81bb00ca00ec0798095105a1fa43f680110ed204640014ecd909a18ea62ec06508652b2e77484650b6f019477384338bce07ca0fac82d0fd242a40088fed0206481206ec433238a10cc10c803501ba07d421985b700c601cc44482111f723efc7de860f2456460c76d87f322aa43b4425882d1f6e47647e28a9b8bca18ea416c03f223516de1088f70886710cc2db882c94c717bc8fd482d8e263ef22dbc22b086710cc2db8f128c7f04fc1f945b788663c7c06e81f5006a3c2c78885b71e32089c9098f148b6f01a403a8325230a3c9479086a710ee089c78a4433886608c438b8fbc886710cc0fa80dd0c7e089c0fa80dd006a16dc54d8047012200742db8063095e298c766859303561a1425683a3074e032432e81870d422b2c304862723061fe43dc8c5d105a20bc7ea4ecd976a04fc0d781871596449c62ecf3d1f512b2e7a58fca94c7065c09e80d914c6317254dc0f3239e3b849098edc94c70ae40da90af019518fe11380351eee3df47b78f731fd6183c8939155109618fc0798ed5236a))) (q (q (ReplayFast.packedGroup 6 0x198c986531d8e0a3de298dc6870d594c3e6498373196a0ca41d887dd213e4c3c6498373196a0ca41d893178fba427c8ed8ca50f1a4c5c98ccb2925c232aa98bc575262b0314989c4d121094c461c280c505014c3e5f78671261b1ca42b38caaa6170364961530986e6470c42e8891068e4c1e3ae83aea60b0e7c1b4530386520ec2850c66f098642848edc66f23b54b6617a816d822e05b26a2c56f248d30ae1608bd383ee0c7a5b5c3d70c0d28d685e856f21b2491a376c373147228d436686cb0dda351444788910f261d748a083af18fa0e1c1c6838917a6338c0bb82c104061c7c32d8ff106d230ac1c192d916d5080e2ef86e304060c7a980c2c11fc14bfe1ae8282a5f30b8c14146ed8d7e4be439346e38dc61bb42ef52fd815e098a97dc7c10fb5037616080dca5f3159c6a252f783a608e297ac58b09614bce1fb851ea5e30cbc1d44fd787323f5a772c04f1dc94abe20792aea52b184494a525d86e649723b1c40f0ec53c662f98f189023102c408512d873244b28fec45123f94b8e2bb90c2a49f179493f4f3d80c23cf2922c3792489066e2bf819a8f8f0ddc3e34fe187023f828f4c077249d3dd602f8f749e4b00f4792417380a247a2083c173020d113e1dd844ea4cb0dec93252dd8b024b8a7e4c3951f914b2e2c292dca58f0dfc96552a38ae24b1a7a2c0451e89459631392a294c7159c8b240438086298a977c071234d3eae02a8faa9eff01fc7bf514da192453296bc59325ad4ace30092b2a5330f0494c4f43886e3d0a444c081111117b602b85eca5db0e6c84c90950b024b8c0ce86d1026e1472975c1951e96416a932c56d24c90b963f882e504f54ba62d984d8a5cf2244972c75d22814b8e1cd87309fbf0dfc2b7878d213e060c7ef8faea5c3159c08f837f03054b7e0fb91a89f9315f47e452dd88a2134c25852db86de0ea296cc569248d4aee2b692baa5af0e8c07681aaa5ab18b42888404a5a715e42ce51fda3fa12327edc2c31fb516960a685a4825f04bc0ce4539a12a1ccc3978539060a1f42968c19f1d0e03fa967c57f027a0672432c39510c93a2e1ce8e8aa59b0d741a781d304f93f6e15782b3012e3f6a965c56f03094b2667380af17f94b1e22884d309214b1626180fca58704ec0cc52c1830a4afe3ca88910e514ae695c84b0a57b015489352bb815a061295cd19d00f612aa907c6e5241d4ade1778127231947be1d391eea56b11442ac847f09614a0e23c84850ab10c462fd9282861f0c441a2830e892b017c24a52b380aa0f9a958c071222d4abe0368762a55b165c3a24dd99bb207c23b2c76503e1390e26886848903120433e415b80ee056a718ce431c62102472852ab86423b8a30ec06d0c39219e0368866a55301142f99152a30f008c8c350f389520ab230ec61d21e53c6e2f98f1aa54f048408f8a449e1317f40288f08a3c3478454d52a58bce0f42951c657231543d687a8728a54312043f8529f866e0552928c68709691d3e3a79250a53b05e40bd85d70bb200ba94dc04902594a660bc817b0386020401752978b02067a94ac5e30c714a4e2b7837f0e514a4684d83ac8c2b104430a528f8dce1462946c3c1095549160909244a51705d40bb81b29f9f16047e752899c861034718523b80a648ea943c0b114e14a1603083f2a507195c8bc5281877e0f04221527f8c1a18ea93dc17502ee06ba703d27b1c0d49f62fe842f09020f8a93dc17502ee16c40d952798b9a1a0a93bc6a30c6d49d6581811f182949ce234841907a149c616c8beca4df0f0425a526d82f605dc077526b871a0eb2934c425084608ca0cdc13d0335499e04681fd046d49960588184a4c70f141e0851aa4bb158485f525b87120c2c1d687cb0fbd197638f865d0ab149560a2814b005d48ee176923aa4a70efc1e1848aa1d315dc2bc8d088ac7158c92390e90b3949362d080fd24971dfc41e52498182065287cc54f0a921472132d0f90b390986132834104c1491e1bd80ab0309416e22884929d7b416c75e840d20d149162b386c70e56459c278c4dd09e148f62fd867f0baa1b3a91dc60303cd0ad62c5840309690ac615a8359056148de3738f78a27f157c87a913ea46707dc19152298da20c7a90fc3ab243b4234398521b847a2172903c4e3022945de8bb888aa40b1a348fac39b0b021cca8f8c2bf061547ae22c80a2a3cb029412e4fdf822e3f7a8f1c10b026147762e791eaa3b715ac39451d1821a04628e7c0af08e1471e1a8834d069e07dc1578737063d47167a384aea38715ac89f51c18d8e3fea8d0c6870e6545de40c84f0a2eb08048d4516f871e1cc28b2c3790d8e1c9a8b1c82109fd44de3468134a25f074c16182eea25b1a34399512b85820bca893c5fd245d446e36881370645440e0fe831ca17f0eac856d0b30e5142962a784909ffb1f642354ffb86f20b743934ff98f961e6a7fbd0950e65206e3ca881a9feb0dfc2b786630e513f860e982f09fbf1afc1794fdd822e0bd27edc079005d3f5e34688929fab19bc3914fd3898604d27e8c80b0b31224e44987329f9f0e6c3988fcba12e067a3e3c11d03050b763e382dc9f931b5439848219042226a3ecc7d9111d3e262fe827b049219f274bc1370da20c82745c1f705593a1e3bd879c80bb0174745806d00d63a1a745c05d1d2e01a4745405d80ba017c0308f88885b) (ReplayFast.packedGroup 6 0xb1436582f2a493078436682f4a3cb1afc7f050cd85de15d40e491e503291e76866879ca47f04dc8f7896b81d225aa907d09b033946de1cb819ea333427c394510f81d6497a80ac179058642da5afc56f06fe2d7c0c14edf8c8a1b3438c4a2f81ce28ba6a4c1d3046934ce094924896d707241774b6981b20e5c98f4b5fa1b23eba3c8c7bf0f2128ce05f802e90a7049c094802e902f426c0cc473fa1960eba39dd2cf0e73426c1d7466189d646da050c661267e214c3a280a1102e0aec9a186d10e761ce437386fd0e021ba4381873f06e64ccc1d787e10ef61f7484f86df0e3606d40bb8845146608c411b81db010602345af8b69221e431490784530ab206dc1c182f3024e139a5b4c37323b61a049ae8c190ce240525afc34f05860b8c0ab91ef01a206dc07c80a5032a15d4986483b89ce156240bc37326861ba499983af0fba427c36886e70dfa1c0c39f87db21320e049458fe103a60d7416182f50e761c6c86891db0dce1ce45af883b102e49041414b5f8e761c6c86886e90e021b9c39c8845046a023c04692b123de06dc0c590c512d7038c0174845a332211403c91ee902f1c6c331867b0cf2205a39fc37326660ebc3ed87c91a921cfc15d935920211cfe9998ce126b204fc18682bd1fc11cf629492f28143198499f88530e8a1c6c34387370e7e1cf405085c70c8a1b3438c852912d60aec5af8b1b07ae114426881b502ee443c2ac848b09ce17fc08682f496bf3b7c97d81e9224125ae36686450e3214a41b9838103c22da417882f50582045c99983af0fba1f7c84f878723b62dac69940a18e8a214c99f86610e7a1cfc39b86870e362d7c15d90dd12d64bec325837326660ebc3ee909f26be1c6c38c81b5163605dc519910f218a1f0c11b808f011a10d421c85a30916123c0508455005e0b0c91f80c68f871f0c422807d03554bee1b99333075e1f7484f87db0f8230a49aa8c7b1dbe4d8c11e829103d20344325823708a2134438c842b095925ae34382c1063e07a40e1862b0c963b7c4b58719163606dc2ba817507060bcc1b4818726764d4a58dc373261a22443ae914117c24c24634496b86e61b2c9af88910eba45045f0896b146a177c93d8b1b0cbe48fa76fcc2918f60e2c11e914125f60a325afc73d0e7e1cdc38d8edf0c960dcc343871b16d24ccc1d787dd213e2d7c8ed87df0f0e1f843ac83810e3214a40e98fe124de0bd41af82c50586045c2738d3324820a0c33192830e521ab42ad84b723fd34ce1b98d3319a24d7409f8168a53b19f4920c04f24814a0605292c696bf476c35f8b5f0e4a1c9c331855b0ace4c546964edf87020b04190831f00fa074c7f0864b05de1b2c386929d2502084476f529d8c56070c18885df04920da4141804f25393b7e084864b0472023c096817506d246341e283c30782146476f4b6987021a1c1b98c7b071645043ed87dd0f82427c5b49363269e4d963258718a69f0dcc63d91410fba427c9b18529269e045c9a553638d7e1c9c2b38d4296d30b0418f8fdf03d22da4146817504760da25b5c67b16d54d761978cd0a69f31ec6a48ce126b2450409f8788a697074c17a4661a6ba1d14429933f0cc23de241dd34b1781198633081b4902f1ca4907855b2189198637e8817074a198407692d703b60bd4937883b056d49be1ae835105e128be070802e8cc305dc37486df0dca1ce49a783a50e3628bc51980ed24de483c12684570cc212c42688680a4df0f0c9374a2f86e64d545178ce1049a114c1c48661075e198c3ee909f26c6350a9afc6bf26bd4d8e2b38728a6c30b1435e535f8e4a1c9c3388567183d4d7634f87448e9f1d3c021535b8ace428a3c4c1690f121f8a9acc32f19c128ce4a590d1146a0e0c4804a2f945e28cc2ef53578ce230629aacd39261230a29a9c493085e12425afc6bf0e4e3ebc2b38b5ea6a31dec06880fea69f1a7c0da934d874a03b487d534ba59e34ca40bc6e7102d34ce6a491db1a654d2622b8660a68f0b0c0175345870242dc86882c50bbd4afe1be856f257e35129a1d30f03694d062ba81948def1afc17b46f38dee1bca3adc75b0fc54cfe19d8852a67b153c255533b88a611541285339874e06d2770d0d11dc20da2050c09904a20284248533387164cca99bcd45266b432c1d853338712311a998c2c506d14cbe06c819ea65b4bfc17b532b86d2434412485dea51b0f0c94642df87020b7a994d0c523194c9e01281568d6f1adc2ef532580de47ba98cc6630e52159c2b58d2c85bf09f416f8368a61f16541d38740a177159c85d530da3b63064338872925fb159c69651e3830e0bda429c745261e214a379c6f30bbd214e649885325fa30e43318c9306e6478c8a052fd8cc60dcc7bc86e9190e0e241d791e38fba427c98651c78cee4bf2429cc93238e30e48a087dd213e478c6498cb5238e214c61c531784923c8a933c4d1091d214e1b9931722811dae31d876b10a5471e6498cb506e6471c99291e3996a2fbc3388c9306e64c328e3c373264e32948e387dd0f1a4c6412283a50e3605d42ba8385018a0da4141819500a6478a8e3c98713160ebc1c683891722321c37482450c960ae491992671d16471c867814301c2030c017532786e6476c992c8910eba0ebc1c48c8726471ba47bc53218712432298fc57f033d4c3e1948c9306e60ec43ee909f261e)) (q (ReplayFast.packedGroup 6 0x138c28d412f8afe04ba9a1c245057209f29a0c63504690ece1d98100a64b15a49925329834a05240a19328a67315a41b89325823e060a98cc075095d4c1e0788e9aa3c7047c27850b58c561a82519c6d1026e4da2188c0b901450b7e1bf92ba84cf1a1c8fa416d82da4ce43a241fd86fe42d20f0c4e10dc21b2c9b0416d836a4c9498c826702da27344e881fd048a0e040bb93410c560b7c98392d70b8e078403e81b704fa09ec519831123c54d060fe931921ed4c960b681fd04ce4c643a281b50e3627344e88177216e07e4519934316854c6615c81fc84cf06d40fe82670e8a1a7c8f9c705261d099e0b681fd04ce436c8f98bab0d3e4b0468651f383fa099c8f9530b873616049b391f49fab15ac7ea42df8e3e195c16f5307a61645e275ac40b1d694b061cd9318a56f12a428f51f3848a4d020fec33b03f9440e038932494670d741618a329e53130c238462586fe15bc96041fda20605b41c089d1139a4adc0e98625058207f417781b702523ca2312c1b522064adc0e991f30c494ade88181d3045e06d48f9d3ab02da27344e881b727263ca60e983811e51459e4b58dd49e534c1c863835d256d3b3e8b387228c4b08e431291f3220139fe73f8ecf01ee3ca28f9c07923e539ee73f8e7b01e63a729dac45109694d0e0e9838106fe4d0c7f082ef0d7e045c7d790d921694d0e2b7837f06ba4b34863866326854ece38582f4a76301c40a853af87ee4eb62c584aaa72701c49c953ab83a64e561c08049008e4e529d4d0950e5d4cf62c5933ca2070cec88153a7825a0bba9d2c79f11364b720a0c57f07363f240a09366a7470e5c8a753a185c60da20efc1df05e94ac6447879325c147ce03e8dd4a35f0e040ef812905dd440e0da826702da1d140bb89cd13a2440c9c350b185821ba418f4267836a05b44e689d102ee440c133816d1a1a05b40e990b10106022411a864b19d942c62ca816d13a227340db91af0e821a1c0bb81d3216247cc11a86470c861c2c7f082f5058a0b0c0c585df09ce19728f9c1b7139a27440e9838123e60d7412382ef0252049c9589325005d47ce0db871b02ee0e041b482c3273e4e848f750b18b2a1d040db871b02ee05b44e689d103a60e049d28369058a4e8c11a86470c861c2c2ef82f50cae47cc85853a384564e8a9d2c38106ba091c124926f05de4c54365870d0252177c92a86290a3d4e8e2ca87410d0e06dc38d817702da27344e881d307020da416193a123de052c98390b10cae4e8c048812924924a2c33e53a3811e14a492a871901461154366867ca743342c4e689d103a6034403793a101fe1dfc43486ad0cc642c4983c0bf260d4e864e689d1099233b4047896aa35f165438d817703a61b9c36f87010dfa08d47f082f5058604a40c592b109ce47bc2ac806f235d4e7e0388156a6bb1f2c187534181da0ab28a2c07722894c6612282ad21b603443439097a12e4a5a985c71d26894c1e1c0818701724d1c1774a33a18e02e451952fd9de63a7c0788f2aa5b3101c31d510385823f841c093150d96440a91fc11705ed453e34691c7212f425c8fa5103a65e177c37181ff063d344e0a4910298fb1b44343872e8ddb4c1c448416d84ce1bb40b6931d0e891bb616780a102da09140db81750702074c15c827d218e031405f914f0bea19f438f85d70bb2195c7ed90b71fc20e9437649eb878e13ba3e1c57d225905b60b682678e5a1d120b6c1b707020b3c05081d302da0b0419a8fe105de045c1b98267111622443c3875d22820ebc63e8c5f070e0224374934102cd099e35f87270e4a156c2b585670cc634b406292ea82db0b3c0508373036e0e04999816d26b20ebc3ee87df213e1e1c8ed935d065e4a2c4d389a519c6331c08b8129024e06d4044923f02cd05b6999837307521f7484f81b702da0cec0e983810e8a06d42ca83a70f8608c4385926f263105b619d933306e60ea43ef87870fba427c3ed909903a60b3c05081b702ea0e04133816d01061d14044871b1a4a27ac4f6930b23b616541d38d130f860da40628235058a42c432386430cf2177a133c38104ce09a493786bf26c61c9c8ed855b0ace4bac696416d83a605b496c86bf26c61c9c8ed92fc82db0e040b6928aa73b0e8c85b531984f609f40629318a73702fc13d53998dde4e5e0a68320a72b431c1ae82eea72701bc6ea53918b02450a9c7c56b08ce1ca29c6c0c50aea42129c5d10b0a354c2e6638c5f26162eda9bec2c1262a3fc438e937ca7130e2497846f7822e1bda8bfd17f0d914e1e2ca83a70f854e16161810905dd4e0e1b98726a7031be43a0537f8fb60ec29bec2c11fe20e7438f8202a6f7162c4444b6b96d6097297fc38125fe0bba9bcc341075d4dde36681db05e94d26228849326263dea126c24d26914cf699e851aa6eb0fdc21f473f8e7e4aea0ecc1d905dd4dce0e482f08d370e942ca90c50bbe28bc34d82b6a6e31b447bc4845814a0a0a3e1c8450f864c3a9b7c35905054db61b892baa6d70fdc2574fdb86ae0d747ed5369a5ba4d9e84b819c9d2f4b7474b819ca6bf15042a78492a69f1f741d7534d838e4d1a9a1c0a525814d0609b8320a67f1a7c9a6532f8e3e09241b453158702078436682f0a38f160499745398a720a323adc75b01fd43361c187bd0e8e471c15e90cd1a714bee338823d04bd4a2e0629340a4bf) (q (ReplayFast.packedGroup 6 0x198c9c64029a82e00a42ef5443867207dc1f78e8a82b750fc0ad5441a87e4f129bbc33b26ed4e6e0ea939aa31f011c8c7543f804a007c07746b7a18a1adc2ac4029a30e00a407747e58fca3f22443c3730656298c8598886a5170e1494543b3815a0ecc95d4735872a1cd2a1ec0d925a1471e1cc91c6a85f0124a1751938746464aa1dc05304f50b6e0e482daa34314bc8d0542d858e50b2a1cc14d25ad185e30b861b0e5d50de1b683ae8e570dcc39442dd85ba1caaa1ac6e109c21462a19c4e3022a0d842ac51618c5a4582671c3930736338aa18c23d06ea1d1aa17c01f02611cae1bc872aa85b0ce496f52978b164a5c97a542b802a0094098542982c613c2a13c0bf032928ce84f91da85a30e740fb839b0b024b7c519831e84bf1ef43a382d104bd50962998728a7f3437432b93f8a6af45243674087810e19bc9ab4087810e30a2a11c331266a1f1aa10c49f2109507e19c831ea83b04442ac541b83ae08c2a0cc27b0cae17fc33e5417804e008407747418dd21d02a0ac82b0db50c36196830c8de716442ef86f30d321d029d5c37f2755504e9e991930fb5504635d84e3059902861cd80a085930b2418f52c1857207dc1ce92c0a1b70ae40fb839d21b54f561c793d4885310a4048540f89ca1af2a06c2bf2819306660c822ea81b0cac92d540b804a005c0644ffb8d8e159c0908ffaa8130ae412280ed1d151cd62be8734a80f0fdc222473f86e21cfaa02c37923b5500e09190d914c5500619883d30f8d4ffe0e081c304614ff624f8dd4a7f70754061827ea7f3170c3504295827e0a529fbc2c706414fd61c4838f19c51f5e84c9095047e47d406887d68efb1df41d85341810607249a0425984b21f423ebc687056d095e12b87d6a7030e849c053f38c46177a86ac1f721a94fc634f82aea7df192c11b5199a28242743ee852f23314bc6978878ea5b70a7c15d4d3387124b6a152c2a51a654fb60f4828ca3271f243e8823b25ae03b409b82ad03d20c2a14ac3950daa464c7e44293852a0fba147c293068e0a3a9f5c56f0f8d048e1bb85690246060a8e0c56f024647029f1c78d0fba4f4e1c483aca77b298c60f53ab85be43648ed5355a77a0ea2986c4c3226d4c1e77793071e4d4a5e25a83f709b103c67978eff01e23aea421c2f300a60bc2412c01d0026032a3b7c5810736067211fc39b252d05b63ca882481bf11bc3ec91c281430eb484d9390810b021419b8843073a07dc8588744810f19dc69c4085859e4eac0428cbf011202846634085a756210c0da808506e60e241d787dd213e4fac1b9816d261a4d52042c843032e0a1c0b682cf180a342c043808501be4fac67b40df86fa476c850885d111a08fc3bd87bf27c64f4c06f85e9039e1e943b753ab908606d40b693ab197e2fe49848cd127d74ed43a253ab908606d43a293ab276b165407692d708a21a7c7bc84b1276a13447a353ab82da4eac1b9935507120ebc3ee909f26194eae6028d0b19ee0df405791db09864eac44653e987fa11129f3c24b017647b27eec6bf1fb94f961fb938b8b164e2a9edc5fb0cfd079609481e505e94f563f28732a6c7092c8f553598bfe38327fccff906153f2e8fa839b0b023f2a998c5ff0cfd1cd636a8734a5d70b0436686cb0405480e38f9202a2071a5c34e85dea19b173433f4f858292050c0174e7f85e60bc402980ce9cf71c749984d33813a3e12692c3a70b2a1d048f78517095d317e73d8e7f01e203d47784c0fa20602425f0c575070634ca421c33b10852dae271855883b30e0c09481d896370dbc1d748438e8a06d41d3859502da0aec5f0871b036e0e0c0ba8c0f047a21745b5884305821ba4501832106d21d0458d933b0132197c2ba805925d6317a421c745036a4e1c0db8be1181e05b415d8b6b0ce208f442e837d059e2c6c2ba88430e52159c67f8cd7014245041978d190fc23ffc26480890ef61d6407f828b0d59210e1be823d070622343df884325f602940e48195025208bc11891031833192c0484b1b963633da5b5cc0f02da08f442e837d07060b3c6858d39014245041c585750fba1ef484f936318324d641608b6b27b60bc260ccd2501120df46fe8e9b219a440c0948090981f05b41c182cf185230141b980a12282303c3ee87e10fbe1324044909f0ef61e1c08080ff23b602940688c1923de15d409b8195022e059a9adc79b25e31e1c0b452eb85e2076c33f4c5f8aea0e0c9a4931325d60bc25f0c16d17c231ec338837d0e8a0b3c0da8595074e31540508c5f09924f5497886e90e8231c4343935aa7ab05b45f0837d27aa1f729f1c0af25894e6635f811709e1280e1cf939894032804501802ea7c315f436a8fc909ba04fc8b153738d7e4dca74bc5810736426484a8e96a7bf0bbc30182f2a7bb0e7c18f53db86de08f40e4825f0cc64bec9a49354a7b301fc0ab4b6b870602940c38b6a9a270e7c689530585824c129ebc2f106d2072411d825ea7ab427c394856718e14f4e057867704c14f46118823900e64402743ce8701f14f3e086812ca79b1f749e353cb804a04b23c8c79104c54f262ff90dc8a730e643e08538a78f0e3c1d752f1a6664bc462353c580ee05429e1c05123554f063748320a77f0ebc8659324a77b42cc7d7539785824e5a9ddc4c902014ee63c793b78f0e059a9d5c77b02014da62ca90c4a6cf) (ReplayFast.packedGroup 6 0x370e6e18db29dcf10642098dc71bd9370e219860d00be4624854884b02c2370c6e091e70d5210642098dc71b7510ce38f84329b8f18a4a7494fc90ef39147198e690c5253a2139c21f044a35cc6ae8d5904e621dc6208d770c5235a4a7f882e90ef4754854884b00d2184411288770c6e101c2f394f498831c7c3518d75086709c49984273a3aa42a44258611044a1c7c38e81c129d235942f3827329be18dc20a8d691ad60f042ef85ff1aea1a8c24d8d7687e71c1c10f836106b60c74112871d0e360fcc2198d7d0c5a1bec2858d70886736cc219862d188110ce02f83c10e3e1c7438d81c129d2177c2f084330c66371c37d850b2a01371e7738dc6aa03017c7738dbc8c6705846df44338e3a1c6c2198e730df6142c73144338e3a1c6c20c8e3d1c66142c37d43f38e0e087c1b0835b063a089431994e907e6539421991df882610647144433844a53fc6b443f380ba0fcc8ef8d731aba359417f8432a3bf05841f9c71d0e3636fc6e38dbb1b72539c37d84f507e637168ef94de8c6708943198d5d1b6705846d94633844a18cc3138d7d188305846e346338c12089402e8707043e0d841ad831d0c66310417f8d591b7e36ec20992571b8953fe20382251ae6102ca7acf7b1ac931063048fed2152212c2e1821f044a1c7c9098dc518820ae433f81611ae635dc6ba92778bc649da909c7031c8931063048fed2152212c10f8225188237166ac8dbf08262a6c37e8dc498833104203921298833104a7a81611aed53d638d94ff29ea332aa7fc68d29ea3322620cc4129eb1c0c931ce63082635c2383c225046e190c0e0836106b60c7411282370bf21c1c38f871d29d2177c3899262a9db37a46db8e17105e3892931c3c11fd6192c2a585510782148c1b0835b063a1c6c4cc89e913ea1b547128dfb05fe371a7f5cd711c8a103471947078e3e1c742a5871b0c421bec2ef870724c5089610e8feb044a53d4a7654fb9c66105472954f59c12101c8e68f7b1c06102c70054eda9ea08947f584070a961544a76852329fe3deca7d84071edd53fe2038f7b29ed3eae3028faaa9fb126c71654f5a9ea3faaa7dd4fb081e105471454fb9c7e102c71654f9880e3deaa7bce45081638caa7ac40700964542112c225043a382aa76c0751fd6101c78a4feb843a089470594ed044208741058feaa9e718b428b86fa9b1f21246c754f18a521462a77c31f10913fae854835b06c2379c6ff843b1b6a3fac18f8e13060246247f980651c06363470488798856143443c4feb9c1245548e68feb1c0553b610e820b044a212c7058de70c222a6c708863b0bce38048ec8e08a9d71a9c70186291c1d53a638f871d03820efc30285dea9cf183c3088deca9cb391c71a840d1ae5538e2f385e51c75538625f866f21e92b66338867715b1537e2f3840b2369537630f862b04650b8e1718fb0a9b7184431d474f85ae1d3a6ecc6111bb1536623993d2a5e3047c9789324a26b1a3489a54d786fa19c487a487b8fc6202c43d54d58276450c196935a87ab17cc1ea415b8342056a90ec45309213f4601b808a9a2b0e3c2be921d290d2b3e3c681fc8f5715e47e8916e89731eac56784b915b11eae26384c11a290f563d583d4a9a713142658ac6a29b0db4338914ca9a315cc0ca532d8702074c99654cf857e0a527edc2c522063f6aa66c3730ce242b458d54cb8d5a1d6441b540fa8a21f8a8bbca630d8e45da858c33721614d8e072936285970b2ca07424d8d2e09323d7c06d0f5d43d62b090f4a69b0e0c429934d05ed532625c85a0a96f0dc4a5b54c78dde1462899c57922661672a62c50d2081530e1c7838b0712312aa60ceaf082a3b0aa5fc37d0e4d52f61bd8184a9770d3419054b98c5a1beaa5bc3d3030952d6a55922ea96743648e154b1871a4b3a849cfdf258e0d74849515d871a4572a57d1c314ed46de06c91b6a95b162c28d504180fe1012751c6310bbd3a86750840b1d4540f681e840d20815236a458eaf291a3b0aa55c5c308093f467e8889aa9530d5c1a682f0a94f3b8c2d28888a94b15e41c7836f2275528e2bc838f227552862d084730761032e0128017019552460e09490a93f1c5c704549d871e44d2a4dc08902d5526620c9058a60b05dc9825497818651ac247549580a248baa45d48b20be103483654939d763e740ae8f60a923071413e548fa9163abca46c40b1d6d522e209841920a952262af855d19e5521e1b993c6a90b3aec7ce81612085520e0b08f90a90305847ce547fa1362c6aa3ec38f0dd951ae02b946aa8f7164c0da483b85860d84162883aa8f30e0c9a682f305e20704429547786ae0bda93cc5c324f151d61c683ae802b005400980eea8e71304673532b87024caaa38d06720ea104c75d546f8bfa0f7a132c57b04ca06723fbc71b05821fdaa36c0691dcd51ae1c0805100aa4cb29bfd09926fd51a620285cf09cd519e28884a6a8cb165c0db5463815a2bfaa30c5612705517e1c18175268f43449a38368a8bb42cc1d846ed86e61bb49c1545ba13e470aa2cd0291de6096c7de5457898e130462d42518baa0942a2ad0111d3e058c7a654539f223a7c0ae8f4ca8a3202c2d0544f8112131c20e475b8eb60ec227dc57709f551361be8bdaa64f0074993544ba4ca51268658b1aa8270e8ca095447872e4b3a86bd0d70e5151162fa90dca82f))))) (q (q (q (ReplayFast.packedGroup 6 0x369a138c64304e109ce2d98e5284e307042fc81f1043e09c438f871d29d2177c701854b06b61c6c1b0855104e61034380831f1c26192c4fa89990daa27a4389851884e71c4c719427182b608946b9821f1abd07c638f871d07824fca0adc1f104e208941ad83610c6a08dc13984331aba359430885e70b6e35a434180651aae1bfc18f8d7d0602056c31b8c41095235da0adc2250c22212c85481ef050e056c2868d708dff0f04112871f0aaa0d9c2a5854503823d1c8b08407093a17fc8708d6b08c635d2341c2250b6e35a4308871d0e361a0c42590a923123fb46be82fb29e51a0e11285b71ad201fc2f386111ae214343418d7d0fd618dc2038c41230a35da341d2d91e8d16de2f38611044a01b420587eb1afa16dc54d86fd1af116de205806d24ad10ce13982250c6a08dc21980611022104c3078683099f104c0309256886709cc1128635046e07c413881c10b6e37ac714805f0c22133c90490a910961bfc20d8e2d093638e493b84328dff1844341d1e7086710cc71b44cf9c521c7438d8e3d0e0e145c3168f470bc21bec20384ce8b6f089431a82370bce10642db90ed109a18f431d94db0c16539c2198df71bea126c3548dee8b6f09c40f885b70dfe106434187b30fd237e40218d9a8fd310642f3871d0e36017c0f982fb02c618fc6d1850f29711a0e2f3803908320f4422e827103e216dc37f871f0382014c08487e900be07cc17d8131025a076c0e986830fda39240c383f31b091fb638f855506ce152c2a283c127b245842868e6c8fd30424029871f0aaa0d9c2a58545038237b46fd83c122c2076c09846ff8832179c1ad83610da2183418f863b109a212c87690a9241237b46fc807f008637c46cd850d222d16de20c85e70e3a180c37f860d0c76212c85492090d9e0bb42db46ff8c061c7c2aa871d06ce152c2a281c10dfe0f048b087b305da1b3a37fce4d0dfe39123d9c1631b5d1c1e38f855506ce152c2a28e3d1c5218561e091608b6f058c6cd427383e209cc2db86150e0e09c431f81091be21ecc3f485e51cd51fa620994db10a2472c3d78f8100ee364a3d9c2250c6a08dc3d994e90bc617946c48e7504de122493c47b384e616dc30a8df108261fa4a6d47078c0a1c7436782ed0c7f058c6d2461584e616dc20980610c2a18fc3868df88c7f53a430491e08c2b16dc13994e903e209c431f86270dfe53a4304861508261c1c0b18dac8c2b104ca7486090c0a015c08483e71ef610bc30a8e591cb6219c2f28d9100ee1eba30ac4130f66212c54d8e770d4e185494a8d89091239d231fc2730b6e104ca74860903e218fc3868e790e0f1fa454d463f882647e22dbc273044a07c46ae85b70e1a53a41128d790bca3dec0368407085e1fac6b58d7d255e189c6bb45b7844a35c2139c22504e635a46c18d7084e7089431a823704e616dc2198e488b6f09cc1128635046e360c2198e6684e707c41128635046e09cc31f8d8329d2152c30281c1077e151438f855506ce45842f186091cda16dc6f8463f8bc607c41128635046e09cca7486091bda16dc9098e4c8b6f474c9044273a9d210cc1398ded1c92017c2f186a31c96189c72694f90fd509cea748629078e09cc43b8fab02c636aa139c6a31cce3eac0b18da883e309c4112835b06c207046b08de900be16dc70a94e90c7e385c13986230c520c7c11b8e1d1c421fb4a7486291c42188c70e860900be07c43834d8388423dea383d4e90c463874a7c87068c7f360c31f8e1c9b0716dc70a94e9044a35846f4805f0c6a104c6c18236806700cc07b808a8e0f4a543834d838c1210cc70f925723cd16de6f485b71c2e18fc70e82251ac2017c408463f843e37fa2dbc71f0e3a07041e085b71c3a17e49f945b79bd2070413882251ac2017c1398e250c360d841ad831f078218d420c82370b6e18a4710863f23221fb635187078866387a31fc05f03e3212c85481f11eea0a1c6c745b78bce186c1128d61076e017c0dd871f0e3a1c6c0e085df0bfe180c70f8e231b821acc426884b0fde42a432681f11c420a1c350427387821c7c2aa871d06ce152c2a2871b1e8e145c3169161080e1bec2f0864705f607cc70e4271844a1c741ad871b06c20c74383821f04e635846f48e1d1b6e18441388e250b6e360c70a87ed0c7e385c31686fb0a16386a31fc61100be212c85491550c7e3fca6c1c2251ac2087c70e85b700be1c7c2aa83670a9615140e083bf0c0a458470b925729d2189c710854b03820efc2a2871f0aaa0d9c30291611c2e015c1128d61043e38742db8dc31b06388a6e1c6110bca4abc31c8e1b1c321a8c93e8e1e9b071bfc70d45b78832104c70a8e170c5a53a2138c22504e635846f48db70e0e087c70e91d52152212c13885b7080e10647bd8e148b6f493c711923b02ba367a138c707043e09cc70e8de91b6e4754854884b0c2208946b082711b06387c20d85b69b83179c6d9c4190c75360e383821f04e638746f48db723aa1ec487682251ac209c41378e1f1b060fcc70a94f90bc637a46db91d52152212c368861129da18e46e386a31c410fce01985e324e509ce383821f07e609cc319870707e609cc6e18db30866183413992092152212c93b8dc09b870fcc38382731b8610cc77385e31b8305846e04ee78c1a18dc42590a92662106c9048ee71bed4cc66d9805f0fd5) (ReplayFast.packedGroup 6 0xf244ff80070b2243142ba80d511fd001e54d84e9079216ac510855d144e227c1df83c1291e3b0c2f789ed096e3adc6b683b5145a15e438091391d9220c441b86190d661f4c3ac80070ca2193c35540078fde20a43f9844f000e0fd26b2c3bf0782523c76183c1078a162c38085189ac30f041e286b8988327fc3378a2695370efc75747e98b221fa22d5c3bf07823fac48689ed07860f142d549ed87820efc4f68eaf1d6e102475d49ed87820efc4f68411082e41524f6c3c1077e41642069066921b0f041df92891add14fe472853f005a008c0ab8151112a24341ca81a10ab60f041e19251226522563f48529120e23ac47884c5065e0dcca6c85a08ee3161494640d58ee216e42d883c1077e035444a85b31c6103561e083bf0b6603522d5c5ab0b4f169c2ac49e588323ad24ccd2b12525219e43381fc931752cc932488387820efc7508ea70e263aa2408c1bd037e1d1a3d9c56f1ffa4a4a3b8c7b3133216c42d6877104e620442d98e50902316a486247e987820f14947430d857e0c323d9c7710b421fa440887b3077e20cc3c6909f258e4a4c052866324cd1fa63f4888310661e3484f92c708d24a4a441c7710b4120463b885a10fd220cc40889fa8fd31dc42dc85b3077e38b471588948ee31ecc1bf856f13161dc43f485290a56288450984dd264a047c43ac78f103213ba3f4c98b0ade21d43f4888290eb262c2b78875110720cc294887690eb12dc1df878d213e220a3b8c87513ca1dc45098a190996230a3b8c4b70ee227ea4f2c7b3131615bca0188111066279429488c910ef21dc2ce49e58a56262a4f0c38f0759266646494031425262e25b83bf0782233e325843c8ee315c43b848c9919e02144c548958b5216b48624883a58e4a4c0528663091e4b844fd48778aee289c26588c88fd30dfc3c6909f271e4b1a3d9c7e913da22e43d984cb13e11ece3f487b313d921d623284630c49219e86c929290231e3484f81fd09d63eba3f4c7e913c215c42d987708fdb1afc08b8b5e8fd71c6c2c390c48fd327c49d588b88f670dfc2d088330f1a1eb699289e48ee30f0c1df9253091a1d3e33180a50c49196e81684f91f210f4620d85e700720f443b0805a8567195c32d82b281174f2c063405b80b603d420d808a8e0f17a431c46ff9eba058c81d468386fa19c42b087288cc352242ce463f86fe432494946338e2e398a301cacb21be183c35491908b6b183c79e44cf8da61fba241c71b090316cc3a242e780da1faa138c7131ae108967228d710822394a0eed1df1ad2102c6b24103a2da35ac2098e3e81ab38cc72284091ca5029e36e864d112a21d2021c36506b60d8411280a7041a081c1048043080e16d4318888929d2040c0ee8d73082e395406a8e6283bb101c444863106ca0d6c1b08419082a35c406a8d6a8207101c444863106ca0d6c1b08d651c6a106c7168e3301ab4414a62850b2555010e06a84cf0382029c17481db03ba180c2ff863104e2040c1738209040e08347058dff1c223834702848100863f6431f44818d46126c70743f38c663872021c63d109a43b402183f302c2365c3b88d7e84e309c408182e701aa029c1048e291c5a385431881611b723f6471942718206035405381c10c0a0ba471f8f7d1c89040e17380a701aa0704081860305d2082470b81611b76058c3d68da282070b9c0538209040e08340e08103090216d431882e929d217840ee81db04e2382c3548639109a43b42418e1502c236e2138d19f0c7e09c43418e1d1c2a388c6cf86a90cc11a0e7008e131c223674359874e8c7f467c31f8e1a8b6b0354267c0a7040e380a241c03915951206053820726b2035405382070382380c174c71f0e3a0f047514103814e0834103820901aa0b9c30494e90206035405382070e3e15541b3854b0a8a0704174860d1c06384c70683c10bfe4582174c0a7040e0834705410382061aa4705410385d2385471a8e290c1a38f40b08db90a2e040a174c5b50072118c1e890ed109a18f470542e7814e081c1128d5e81ab029c103822501aa357a138c50f020503560538207041a382c05382070e3e1c74307841301aa0efc3029179099e479c31e815b0e3e38342408e0482b71a9c70740d5814e08241038dff00c2204406a8e3b02c605846d087ad1b71040e38e871b0c5e0c6c37d40d58826183c03091e0814f056c10d8de7044a056c10d8d5f04e2029c06a841300be220a06ac15b0436382405390a9109609c4308815b04361c4408194e905d20b9c19d80d485d3179470842e79c0a106ca7586388207056c38880a72152212c13886110436538c6d98e00814f09c40ad821b014e106c20c8e090676380470280d58bda015c1b283550905029e0ad821b04e20ba4308805f092a06ec70085e70e1e384431d8039076e213442890ed23964a94021808b08ba367402982e70262040c3a580d5014e36348eb8d8085d309c40ad821b0e3e15541b3854b0a8a07041df86050d060ba48b08e13249e1c3c70842e98d06380c92c8e110c0a1c7417486ce8d0753a402f884b22aa1a0c707862924c2380a341cf751b1a212c8aa8605077e184402f8fed05f61254143871f0aaa0d9c2a58545038221246da91d5027e384c94291611c05120e241927d050109c60ad82230436382a0adc27102b6398c2fcc71b0b6f16c43a2443382c6)) (q (ReplayFast.packedGroup 6 0x37246f18de5092a45c492749078086377c72a8df31ce6365430d80651ae603d4483495f9cc6254611389439ae2106c729493f841e527a48ed45b0fb9040e0818e551ae61044723490d8e2e1472483cf1d1fa123fe03a922a91e3180417448eb809a4542472c33111a5060608f81809187450484d91c6917b132c89d489fa4f63fc243bc35d06a20bba439c6810bfa123242cc01723791d2e3a588591dfe118c77c485988ce11a482c474ba0ee3c1423290608ca30e3c58d446f8c2614ec32884ef09da1a4c08286b310b21fbc3a585eb007611ba3f9c4cb29411fa61c785790f7315844754771899616823aac6ef119119861b889e08bc719f413f45d789960e6489a45b786f64c922d5c39b259d14fe12d902289ef010c6ed43658eaa1ca20eec36503b90f16207841b1d550f0e2b384dd024245da1e0d0d723e9008e1c68b1a800f008c2d88006843f0e2c1d74007800e087a1dfd4cb0b41087e2db802283bb010c13e41938cde1ab206ac1dd29c9008e1e187450786001e003877080371e740cf400798ba1ee42ca871b0e5a165c1e0801b078a13dc00381930e26008c4e5821f0a52148c4db814d01aa131429f87f322a21364439402398ba13dc00387b9032622e434385970aee06dc2ca871b0fe626f433085ab0cde532a003c7e909ee31743dc855b074e165438d83bf28ca1fcc2d580070356062c0688877107a008c3ae83b102c200b60b18f38804720cc41b909f0ef6227a003c4f718ba0efc003871b0b2a51943f985ab0f721fa42ad802d004604dc0ab86e926464c3c3438877106220dc41e87c1103a1d643ae86ad0d5e175c62043bf98ba13dc38988b90f72156c3f488771066427c41b877b28ca165c29683bf0e6e04dc203871b0b2a1fcc41e875d0eb220c440e87c10d0e16ac35686af18823de42ebc5770bc60ec42eb84dd25c613f417388bd07164de414648bd8cde258a1dfc71b18ba16543f983a707820efc0d580d10b564ff42208083113f03fc44a88bc8b5712fc2d5489586e6476a3f4cc5d0b2a0f041e286e70a4605343f480d5112a23923f4cc5d0fd214a42ca889f078a0f0437385230e26165c2d0883d0eba1c6c2ca87f3003648dc8a884d910e645044af44f798ba165438d83c1078a275c27b87e90dce14a429189f1029a26bc84388c30fc61fcc40594c9141113de4eb8c5d0f72156c2ca871b144e15dc478859d06e6230c41987f3213e2864393872914c61afc27b898f066e4c02478ca2713ae31743dc855b135e0e242bb89d711d70dcc29848d3a962426c93548c9867248ca43bc8770b41230e06a890691731c0c987489f913e234c26389f0913f132c26288b8897312e425f94d290e70f041df88731d7a102c441c4131d5921ce1e083bf20a627948344265827a0992239c47307591ee60bb87b890d70484a6a47f382ea15d486247eb872e50f23dcc71b26d11dc63b888c88db71b6c81e8ea88f5b52c409e935a8ee3274419883b10fba427c5318a128edb1b1c7a946ff85820e849e046db9d42104c20c90368d570de48648a628cb74b347f0464fa196060a2ebc9fb1186259c4e184c10ba3503c8a045c986764d2a2d5c4cb11791666419909f14c511861d090b0832716ac2e883c313a2275c2ad85d70b920efc4de867d0cde418473287450fd2272c2bb8599106220cc84f9159252623ac4e184dd09d61f4c7b4846103263c122e8c3c313a2275c25f89bd0b5715d406a88ea87870f0c32585d0878716142e8800707820f0c3a187010b6616ac4fa89b71ac212b40d6837313d2034448e857d213917461e083bf0ba2186626a843c8ba3001c4db85b3000e0f041e185850ee212b434380d10ba205d42b981ad0fd624744fa838d212d174600383c10786161425688f106e203443b886870046006c04881af03424b5c4af85d107161e2c3c687c10fba0a4414783a9047a07a41948331127e35244be45d1800e1eb22d5c0d511e113de27b8a090cee254227bc66f0ce2250a274c2bf2381113e32d901a87eb160c28d43ed8eda036a1dac4f91dad001e00d840700460244003412da8a2223a003c3bf0782001ca45844f07da1c2c38083b50e5a0fd410687e9025a13a21fac00707820efc27b907320e2402435992090602186c1fa44f7881a419483190050c321acc904830107eb50543da412d89ee0fb493784f707820efc0039289005a008c00d812d07061fdc0ab816107e913de016801b026113a600383ed02c60f041df86ff081a3d7a227c3bf0782001c38a948a87eb001c1e083bf1f3610347cc43ed800e0f041df903f081a40ea1f5c58d0ab10f5602283d4843f277437389ca800f0f041df8007291e1c2c7614007800e17441e08023077e523c761821f07d60bec380871511063b2436a8301143e3a647bc910087d7087c4d083bf0782523c7618701077e0f04a478ec306723a9c10f8a9b1d8e17bc0038eb707da0fac76486b3076a1cb436d887310fa21ac3dc86c923120b5474c820d1d290ed62d58744843f0ed47638a9b09d63a141df83c1291e3b0c0038eb713da12dc2d587150e023b2427c84f7043e44e49db8834843f3b24016801b14721b544d381311d3e084c10f94a922410ed654d8ec709d6101c1df83c113da24342d58feb09b23a14016801b0b2243142ba812c800f2a6c1df83c11fd624347638d65141a) (ReplayFast.packedGroup 6 0x1bca219c00725d50fce003910286cb001c8b3434b800e443a183c00712d50bf60038a2e85af001c9a242d5800e3b82169c00726f9080e00382028513001c3714285800e4952139c007231909c6003917884af001c2ef402f800e00ba120c337224106a603e81a9063243f2112c60d0bca18da0e6c5610af20d920ddc04f1e9100262fc8008808b159c8bb4037809a0f82019c71b0a4e1d12004c045044a073401980090086376c70d85e9037639148da884d0f4a451c6d28f4b1cd63d0401b8270837700cc0218ddb0012386c6a78045044a07340e1863506aa1c6c1b082e9111217f43008e6705e239ac0dd8ca10e421c6437786d11e8e3b8c6418dbd25ae4d0c1ca82fd171a2fa412b92dc808b08940e681c30066002470d8e3304e60ba4022884d04823d1c6de816104e109060218ddb0bd249fc73640458086376c02285e921da1e947a292a9039e09040dd42738086376c2f4871d1c8a3c648da82cf0376213487687a51e8a4aa436782418bf619dc7334225839a00cc1128e33083209c2112c0090066073470d8225038609cc17485fd1cce09040218ddb128635c424d80371cd23d04305911324ed09ce72286350482498a112c22504e335c4120c2111c1108960e18413083239ac72288f11c65073601986350012010c0e6823483d7159ca3e41cd806600240f584f7039a44c470d8df11b4a451c3d190a9044a0c0437e8e6c844b37c4308835b06c23fcc7f681ef1c8a01941438f4729de364a0e6c4f70e3e1c6c70d8df11b7a10ec3d890ed0f4a451c6d28f4b1c660114954825327b6399c56581cc83d7010c6ed8009006607ac31a81bb0e323d1c7228f1911d638ca0f5c0090066241c0f582251c3637c4a368dbc844b1c6c240921729f507ae004835b06c20c7401989070c6a1c742a5871b0aa2146c3a287190df6170c31381eb050a53da0f5d4e70c76212c8548df103d601b413987631cd107ae70b843b1b7506ee70d82d51cd500ce01981bb045607aa0f9c1f317d619bc5f841f38cee19c465341eb806609c401987130086376c01981bb0012084c0f581f30e0239b43808e6b06c20d6c18f804306aa0bc470d8df105aa0c0464141f38e1600ca0f5c71b03d600cc0dd80090c461c2c109871f0e3a1c043239187110213d470d8e6b1cda20e46f841eb890208920e6c4811ca506ee01987131c11040e38f85f50cf9035619780a080bf010c02f8dd11bc60b5c6cc405fa2d60b5416c8d9e8067382c004805f0066010c11a40339ae60fcc01988890a1a398a019ce1d1ae600cc021835506c203540818f4b05e24472081c4331c39035670e8109086500ce6b98e4700c238d406a81631b4e00cc8fb8d868067010c6ef871b0066120472a40339e4a1d84019405f8012017c10880431bbe38746f99151002e01240268da71c6a3c6c3d190a902064e7c0dd8e73231201b40328e471b2a21e473141bb8a1e398a081cdf306b60d8417d831f1fe63d1c723405f8086377c0048e1d06aa0d846df805f059e0bc41778f4b1c6a08442f980451be601a40e787a32152462437e8e7280bf010c6ef80091c3a017c1698da7009250bc048405f801208446df8e1d06b61c6c1b0831d1be60bfc6458e630b6232043f48c8680bb024402481948013120c31980090e1e241a004c0090e0a1c5c73640098c6624fc08184cf00122134a6d400980ba0024319893f099e18440dd87a5039a1fba02ec93f0206017c267830506520cec4bd8ffb13c5002649f871500ba040c319800900be133c18283070c220ca438d86b30da618ec425870f2152354c73b8cf1092a0a241b9915f0755073649f871500ba040c319800900be133c18283070eca0ca4021871b039a08cc678837307561f6c3ee909f03d6304c15c8c631a52090c3448d510fa107ae120866b284a1f420e6c611008618ec42588512152472c24a868f048639646f08d51006e073c3f3805b06ea0d2a02fc0090c66040c38a893f00ba010c0e68de11bee17a402f81f2839b002431981030086151402f81eb039a1c146f24545927e133e38b8df083d7182c021805f1fda42a4425924f039a1c3c6f141cd8bd207ca004c7650c66040c38a893f00ba010c6af8d6b1aba35dc6ad8d4d0c221a9c2f48707255e21344258d690f4a42a442b882f1aae07340528545000201a40e787e71ab2094c7a38d7d00123ddc0f7400986ea00240dd81eb060e0afc32684cf0d211936329864d1f6515160218d5b0c221c1c42687a5039a01ec42590a90bd237641438705233a35f48ea81a11ab107360218d5b0e3e15542a28d55007a07343f38d7504a621cc33f47658c66040c38a893f00ba1d9411380431bce38146e78e0f1b1a056c2f4882f851601946ec4765844e01bc0218de71c0a373c308815b0e0e0244426804d008e43b4700882d1b0118ce38a863282071c54319949f0e2e254202ed49f0a96154438b870f0e0a089c3b2829f0952040c28c82bb108e094c02e882f1cc6010c2aa854b0a8a1544483897d109a212c3d2915524c2374c01b9152920f010c2f485e51bc520be6b48d7d1aba20bc6ac47658aaa152c25680430e3e1c6c31486a1050e257c48389631afa356c6ab8d5d0c1a17a4032876492c7258c2f4803712fa212c4b390a9092a37ba4bed4db0c7618346fd49679096214485491cb092a016c6c549638086))) (q (q (ReplayFast.packedGroup 6 0xec4a4388e30662242423088de91b7252c45085d90b96006401380a1135a0e0446d867f018e4c2495188f292972284481832907621f8c4058771120224f619d80a08e4f0dcc9908726926727a44a58935127a25349e984c5281d0d164db83451ff5244e0e181c70742507a456c17713e10f4e1b883d291570e341c4891284b315842ce412382460cec19c8259065222ac45682bf1ff622fa3b6c23d0d1a14e212cc12304b20cec4ba8339132a0afc1948ffb137d0966091870f140a048c19d80a1036a06dc19c8e07065226344f8818d14120dcc12c897112660e244d4925c84b309644ce81210ed909662ec85cb03820e2415f89d11a661f6c33f825893a326dc4a2425993a227b416c8dcb1db609647e04a09930e26944c8c3890d56283a4c6c12306520cec19c80a1141226344c889b1057e3fec50d498d86e615e41c7812306520cec2b088bd131a1aac50a4a09930e4fd44db8a0e940b048c19d8019005604c24ffc96b09cd27ee1c194d093ef158437649f5834205424f8c71b074e43424e8c9d1206927b679f8ed104b63d424f1c18d06d126be4d789e293d324dc197893493c725c4198899493bb1ccc352859e93af19dc3388a04935719c44d549d19dee096c7e249298386008401581c702a64f740ab491f923e476c49449c38cfa52424c2c94d238628124c0c32b076125fea4389118fba1b4e3c6909f0da523de0be81ae8f1f065c0d746cf8cc623c2091c1c3003200840e08c1927fd0286091898102461b3c05081ad0e8623dc41c8a1a81431b3c198836d0246248c45f81c3038a1d0c9358a1b0fb6230c050896513a22672367c123137d13c61c6838f1259048e2e581c3003200ac2ee81c70d9e04c44bf8911035e048c278839f0e860c9c2b3878f11be26144c893390afa1e2c4299095065248a48b7478f86621b1c19c8f5889e325fc48881af024613c41b986c711be25c499c89af27c513c62788b5f11bd13c62788b5f11c513c619884e9857e3fea091c97511ce048c2b486c70f1e206427889c7064e26544d784e8864f070c0e3839f029a1bbc193491192fe006401581310b9617743678021035a24444e189170d8e277479d89d702a5278619c936493bb04f44e389d78a4e3daa4e8c39d0fad270e4e18743125a272e1c789b693870e344dbc9b714c524460d68019005604c4488497f803200ac09889c3024206b4488c97512220e342b3898d299a1bb447889330cde4a2c4bf49c3823e048446f49bd9db23f92091c8e7024626fa4dbc8910eba50da4d7c32d065e25d24d6c0190056071c0e093a6935319c44c649a78fb614bc8d8497f92fe1b1c4fb431d869a0c724d0c0af015a2c324c7c07700fe21fa4becad914f219bc540497b92f63a347c981631e6d25ee4bd8e8302c23d524bdc15f02ba3a92064c0851599007600e8013019125ae2c583f71c85258e948819c90f30b048ba48738ada02b4a5b45a98ace1e022a2c38d0e7246da0d2c78d2671034e55a8cc101a633842a28b9f034a334c98484c117f616a41c788788b53034c6708cc106e6503c1d741a581a633842b08cc106e615145cf81a50aea16a41d788f10fc6198c4059085105f12dc2d045a9871e0e2c67293b51891151606990b8834b034c0d281b488df131c2d041a5834a034c6708cc10b4220cc41e87bd213e1d741d883290662322488f8187014a034c6708cc1068e0cf42b093830d7e0bd40e481d304ba2fea0d2c46f034a068455a8187031e034c6708cc102ea26ac43984c1098e334c664928b018202ec2288e4317f60a149ec836f19ba04442bb85590a621c6c1c78ce488df2ad40c380a501a6338466089ab25ae31241c5846f10e61304669928b018202ec5fd836f163608f43ee87e30f7a427c405825d0392336496986ed14c6339435f8c8923de03a42a2446f99824b5c62480d30ba2338206bd2e51079034e66c8567198216c40d685a9173e0e340b88ab5135a26a441789630e863394461858112d608fc0ce80d701a60fdc664897b0fb61f7484a92ed0e0e201c3a492dd23ea136c6698781097a0f24237497b835a2e7c3b08cc092d70dcc1c6873892c720bc2d489630e8633924b1cb9f156a26ac4618c4912c616cc4b3482f973e33743a1882e92cf4e2c25781370d0e4c2a4b1c0d11f9e1b4428f8519237e04441a5495fa49603fa4a8c529237504be368812e927f15dc390490789c6051428e46f5804a007c2ef46f18dea1bc412b48f186e642b41d748798716339499f8c4890e7157466c485787ee52b2072c245017203948f5485386e2193c330484b822e2b3a41cc38f06da15bca00482f827a33942bf8171198252c466c856726161e643cd84dd0d0e1d5c3c084fd08920fa42d485b309550f4e1e9932484ef1a6434a825684d709ac13b83688f63442c8dd42038b9a0cdc16085cf0b86080a3b2d335248d1d8e32b862904ad1d861b994748e4315742ce47078b0219aa379c78b110a1b4a348c56f296e1a4431f46e387b2030424646d3a58e4a4c348c0a50d1f198c951466b8736426484a823f0e66194e068864d8d0e4b2a31bd0b3210d18ce26e857709f9188e1b0835500860bbc36745f98b22115c34a84b0800f001c7dd45f3800e3f6a2efc00728f11516003934c89ef001c99544cf800e4d1a24ac00728bd120e00388528903001c7c2443b800e) (ReplayFast.packedGroup 6 0x1c8231fc07b1101185660a8beb28062c0a2f9c04d086e44222eec2b91d15176626986848193032464e45d386ae434a2e5c7e310161f6c84a838f0af215844ee89ec804319bc01044f18b0a134c3af4483890604740908b4a89072c8c08f8c9a839f0b648bf81ce81c31794364401980320382240c0190ec509de00c82768877006437842038032080a003c019000d10ce00c85f283e300640f843f380321ada1b2c01909050d2e00c8614860f006424042fd803210ea169c01908650a2600c83f2850b00641b2425780320d2a12ac019060d071e00c82fc838b006416941c180321a6a091c0190511028600c828480d3006412b402f803200ba015c0692401006600c802b036d006600c8123038207141c2827b003217642e58385018a270a015c019024617642e581c500560704050893d21221bdc94e90c683871b9c98741918eba521a014d1432136421a013c56f284500862b588f08033070c9568019038600a44e988b3057224dc5048577246e271a00cc1c30b2e06d40e185970e8a071c01483a3038600640e28021004e1c6c456849512a606440c6932304a90cae1b9856109960a7633890a284ab26bc1d887dd213e158439585cb0bb219fc1b9859704aa253449991db2626250212ad3b513ad071ea3281c383861d144658085130e273448989a5065626420e1c7430ba623cc27881c711be159c50d88df0ace15ac2978373075e1f7484f87db212a23cc01487330d0e070c1ce829b04aa4b2c06a899a84ab0dcc965891e8387070c0e287d71245071e2e9837311e61d0c27883af0fba427c0508255070616b42d985d90b9600640e28021038e0704013867f06760a741778903092a061c2aa84908ba71d0c0508029038600640e28021004e27642ee85d3126e0cec0d6829d0bbe245c3eb89bf0d7e22142b394be8bbb0ae401445d384aa239c49b89d3146a22ca014c0290e8a00a431f82bb04a622ac42581ad11ce028419d87ec8053261431f82bb1156174c014895a8ba718fc4ca4029930a0aec014892d115900a615d863f130a22ac459891701b20aec31f89851156245c2ee85cb0bb2174c01488b313a61c6c010802b02a206bc4a9813b0b66460478684c3259626e240bd0870276205a455c8f311560dcc46f852f0ace248c45f854512c9237e12a88f111be1bb24c2c2bb036a22b41c281b68c7f261431f81b6930b0aec0ba8385130a18fc3a249858e360e84868463f8576028419b86f70bb2174c3a186a10b96177431f81ad030e00a44f892cb0cf9254e0ba838521a124b61c080a091bf1afc33189f1030e237c05048f3835a095214ec29d11e60e8c15d48f385760e941ce89d91476254c49689b10276269a14ec985126e0df415d83a305360a744e988f3122e06d49c892cb0f3228cc4dc4a0d8b0a51ea4c2c2bb053a0a6c1b98387075e1f7484f834d12061cb496587449207261448191db0ce22502504c4cb29ad28161c087f6940319bc2b5838f11e127c60e281c1070a0a0a4f6c56111e127a684c90950ede446c96e49e583ae4d0a073c37301a9038607380e1005e1204a1649d1846e012c118431786320c5c1b44011820a018c00840df8cee037a4d6c0170026055a4d5c37d28ba1ca24d3c38d1636269ca6649a9826e4c2a480cf5702ba3a9a29fc53f1de110ce19b84328a93152448046238e3a188a135c04304d51b8e2ba86e291cb0db447241818ad206024d1c1772739267620a89e4931b0cb4a6749138dd2244a483c58f120d1bd600b86f48dff0cdc37f497581a62cda0eec35503b90ba60e182e892e319e498b494b808636c241dc0431b9d1a6e0bb869a86eb0e24a09425f86ea097a1b1c363265110ce1ce843286bf0d7c41d494586da503221dc3a1087524d61be92fa85a70cdc1694929832e3172239c4730b3924261d2836892070064010802b038e070401387250e561afc2b0856b05e2028450048a18d4623c2425c84b1142256a480c54f09421462479c387132a0e741d0884a91c7149497947b187ee1ec2450c397122d212e4ad88b313a6245c8a789d8908b1a3498547ed8fda24da37bc1c703820e04177463f87020cdc4d64327a56e4c3a12ac8a10dee095405081c10e86212c31f838909e20c9c4d846f791421d0c05083370ade0ca40e281c10dee28ec4d888e30712254c47894b70702198c42246f786520e3c37b866107a60e043ee909f142a42f44a2463f8382212c31f47ed87021fb2471d45d2179237e0e381c124852356338838911e1214e19a8c2a84ab1d0c42980a104aa0ca445081c1109715bca3e94870d7e1f7442582f490a7028412a8329135a0e04450895310a64b1c3ca8891217a28ea31fc56f1476533431f87ed838e07043b2c2f10fda0bba31fc38112a5095605088a10ba6177412a86fb066e26b41c0863f0eca254a429c0ab11a918fe05088a103820e3c1b8856f0c7d0956050833b04a91bde1c78371038e07042b793550dee214a12ac02b0042028446f815711420dc40e089ad070209544d18a290ade0e2431fd3551fba214a12ac3710386070431f89b112a615bc1c4813f1f2e3dcc7c38305075205bc3ed87dd0fa21e3412a94bc8c7f0e3c1b883ad0fb642547e48935135618fa46fc1c3066e24a419147658ade1d9446a48db894e0fdc00448a18386228448188db12021dc441e875d210e)) (q (ReplayFast.packedGroup 6 0x122c390453d800a0214466448b877a0ee41dd8831107a20743e9875d09fa0d241a18137027e057c1d686ff132d11b671787d2816b00141de83bb02e202d42bf87ed0eae1f542ae89ce883b470c4a740058b620012006c4030121001600689d5001a00144da88b5099216cc00688b5000a228c4da400f89fa057c1d6400d8a7a19ac236848b001a107400289211236134c26488a2801b206c1c684d30e8606bc006800f0ace2872245c46d000a122c48d80b50a4e279a245c66b08da14f42648089100a1de43fd88010ffa029484c877f10c603fc068848b25464b2c331931a891710744908527071a15b2236c41d091627e423685be9037107400289df011213242d9881a891714f4335848b0b6206b445784c9115922be00283bd077623bc4f3874302de27cc2be86f30ade1f4a456c4d3000a228e044881b876e0ee440d448b800a002424581a108a205dc2b88585000a00242ac84e30916095443888ad0a4e13c4451851f22ca4a8a456c45102ee15c42c2800500121564271848b04aa138443884d30802140c25488a3220e47f490b805500d225c415d945291470edc02880c305764062245c17708a215c42c2855910e2134c96585d90802144c8f786a10b8a195c9519495091521c6228857102ee161496b80ed2596176434e90410a26212e00485588cd71d0c46b866b114a06b44518371071e0ebc3ee878d26722302335c41d001a22ea29ec53d0e8628f420e8a07125600362c0866b001910763a1841c90373aec833921720b11dae7f48fad29a110763b5841c8f430edc1de8a630d8e45a23b5c76b0a7b06b43d0441d90360e3c3b58a17125616041db8565077a0eec0b887d3102a13bc3fd800513de0ee429e815d11a212f420e481b8ed628f2402c3b70772022420e47a18f4224123d9c3e107be004ca5547a188da285a3bcc089076e0ee4080841d0ffa1de23c1c0891d751dae3b586f1876e0eec378476b800a1daa05ac57f01691dae25d84c3116d1bc61b9856b0f6516fe0d688f4800b135400245bd86e615ac40242298452089c223446d876e0ef40d2c569023e21d499c40058a5616fc00285bd08da06942b8838f0ade521c47887dd0cc64c4c3c69280834b11b41c7873f13f2521c0d287dc8b7b00143a185bd143906461608a02800b16fc3a180050ed61bc40c88783121624142368373100a1e8447a4805876e0eec26187b38cde3ff48ed47a189ea22b4236838f000a23642c1896b0342038c07489b7299a51f4478851b11c2237435f866309c6525c017478388da00143c141918e8611b400281910f0706b4497838f12565334478890f0cc619bc9c68920832323f43a1890b0afa11b41c789050322521c4788e4f0fb61a947fb47818fba521a3b5c0050ade159c378c8f9035a24922dfc8c1000a229429581ad114615bc0b7846d0e86235c1c783bd0776047c99c83d316be1e2c19786bf0fa622bc4f086ef0afa231a236c8b50e8611b22dec56f076e0ef408f887525c116ee40d932488db001448c89db13aa14ac0d688e908da16f42be89bb0b7627222dec3b70776130c3d945bb87ee001448c896b09e2068407686870a3e257437986d107324ea2236c005123206b4474856f02de0ef41dd846d0fa61bcc4dd456da59e27f2236c3b7077a0eec2b680ad0fa61e2c402936d08da130c4ea453d82e20ef41dd853d0f42067205ac0b52961099e42580d1033e3f3c3cf86d11136099c26a83f7084748b49d740b58f361d5c3f640058e8600142c0857f145614bc05a890b0b62276c1c68a1d07a6047c1978b5f13661afc37789e0816b13544ed838d147a003ea6688f112aa198c337938d141500163a188df001e16fc002890b016a159c47c40b582e20642006c7db290d00162df838d06e6001439c88ca800b05c43c186f10ad60eec1de85a9120604f409d813702e21e0c378856b06e6237c2d8832902c242740c385b3080e003400285bd0b761e04438842508463aec73e8ec301e61dac05a4871876e41647578ef9203203cc10888c7246a22ba3c1c38d06e64d3a3c0c3b920ce3bec07988c7246222ba2dfc9db02e20ef41dd85be801f1d0c0b883bd0776003c4ed85bf873616fc3c088970f324b740ce92cf0da204dc47189c88b7f159c4e0400f8e86237c00785b10b7e159c3c188f88b7f0e340b883bd07761f4c3c087db0f32239c2df819c8f071d0c007856b0ace27e494589470f06269c50b47838b62240c2dfc3b7077205847af8f5d084a3a12007c8df02e216fc0078005077a16f41dd88bf11961e643cd90990f3e16a43ab87db113627041c69087286e04943f6878310e21b748b78a1c917f16c40ae815f117e04ec47989971382048419b897691e705c41de83bb06e649ac3ed87dd0fa616a42b588f292070dcc93587db11e7287433589f891cf0dcc93548df82e20ef41dd856f06fe1f4c3c0878b0fb61e640fe93251196057c93589c091971dbc0ce838d13b522fe1db83b9207e40ec2128ea691671b9c8dd48ad87ee23f2455c66f25251ece33787b283230ef41dd81910a79212e1fb89668fdb0ef41dc813d09f90a4e0fb8339073a510c14982b68faf061ca1d81308ec71afc84f94608ebf071c0d541d985820cd40ec8d13005d1bde394856b0ace34c2378c3bb077a1e0235bc3e90d37134c857404594c6011444785351016) (q (ReplayFast.packedGroup 6 0xc32096c6c31a0e132c145812d0d050a2e0da86c30ac2175c1d3871b18a6341c26581b71806133c67a828b08e314dc0028d070cde27142b08cfd0b420efc41988370d121a2c403909f0eb211ac39186b10bde0f2436087ef1d990a2e0028d070d8606d40db84cb0ac2175c38d83a71806133c67a866f059e314c4e2859f106620dc403909f0ef61d6439186b10d5a1afc2f286870d121a2c98791f30e061ba437a938708e233f436085c10fde1d4c426828b03a2074c31d8035080e4ba2145d2c505163bb2238c593014a02e405f8471005e0954142844900fe12d2267c593251615d45f08117024e095414285a1026e0d8c41a93d90f0e390c0b3808919d507061d1871b202a09141c281771cf628141b48595018a4a2c2ba8be105c60d7c0e3828308aa114c8f7867b099e01f40e04363860e0d8c188c4590621206634390fa900b1f8c3b8c80b0ee1175e6848c530bae341a16fcd4505be305a3ffc37929c11fa61608fde8d871ffc3a181b715ca1b0c4028a8e8d872b9c3f487ff157e14bc3618a69267e4c8c53e88d5156120163f48abf15ce14bc1c59141299a27b43f18a7d0cc619bc4058ad5105e4e323ffcae9100a29443ff8abe8ecb0e040e982c10ec920163f48ae90af22b9436181ad14d11fb61c7908f22591fa63618a690fd22b943f687e915ca2afc3ff874315d120061d190f68fff20043c047e98fd22ba42b087ff0d8629a455f837315ce538456a93b5151e0e2c40294cd13da12dca0b8a7c8b97172c8a04805871644ea3ffca51255a1ffc53e86c314d24cfc5478805157d1ffe52886c314d2262c56a881915ce1a0c448875d276a1ffc54748198fd22ba2402c87b228120063c692e115b91fa63f48abe8d8724a4572874315ce2ba43618a8f240a22743ae87ffa2822afa3fdc2c1066a0b42361cae90ff61b0a362c405003e139a361c39b15422afc1b683af0fba427c3ed8287118a1b0c572870715aa476c57346c3800a16041cd836d075e1f6c84a87330e62184c4fb89ed0b961b0c36288408ff72ba42c08abf290e0dcc06a87db15620e7416087fb1d2d1ff62e594868ff70cdc5588029157d1fb60d68a508f431e8498747d586e24e223d0c4a923dd16fe2df80688ef317dc13b46eb8dd61b8403446f184960c1a2dfc4e126c116f61c5873e89f70fdc22884d12759026e04d802e8847163c0ba84d108a225ac2ac86e309c6095220ec33106890ef62be93d48357163c05081aa877703449c54327864e47ba1dcc3f70e661cc434386d108450ede05d80c1005d02d62ba845109a225ac37193af00ee00bc13b809723f9003e33889aa800b003c20e80050ac202d42bc83b7077a0ee41dd8f0b0b3a20dc3ff87e9116a513c4da852907ee390205ac5790ac20ef41dd8f0b068613ec4e44005800a02d22aec4a70a4514f61c4847289170e9c37c9396816b02d4466441d8a7a003c002855d083a273c4e489d50ac20ef41dd848b0b7e2462245c6e7261e1a1c1d3858d0e3622d426583bf0cc619bc33889bb0f4224e220ec005083a233424588d1097e1bc2245c48b118e229445d86e7261e0e9c2c685610e3623442de88a72516045c3bc872b0cc61e86062928b070a15d40ba8451271a4d242ac849327fa0a0c2718055029609ca3bcc3b7077a222c40c84ef118116f62b094cd07163de4454441d883a16f43bc8a250916249c3b88833107a427c3ae86832282252499f89688ef315841dc86e70ef24c3c7bc87a10fba1f8c84f880b0e5616843b88663096e131c503938d13de0aec29490fe8f431a1c2b08373228225844b6857509960cac85183af1262198c1c480c512b250842d24779800a06d22dec005016b02144c480b5142110762de8005146216f424584c10b4220cc41e909f0eba4504495896d267e10722aec55d1416235c4ed85bd147915760078a2b0aba14f22dfc1710af63c2a2aeca1d0aba1b1c4c989db17c2001451b848b125e19ac2df88d68cd7138c0a28127241516fe0028a37091624bc2c783b7077216fc3f087e30ffe202ca2785a113e612dc1fb82550d0916fe8a0908712de26cc0e385a48abb28740028a370ac20edc1de84ed1032222c0028a3728c2276a245c57b091514f600281b689f715841de83bb1e160d24298448b82e20eec1de85611e1502d62b387a0801f003c05a848b0aba270409b813f0ac215dc4cf839f0a7a260c2bb83bd07721674418883d103a1d7427d86d126063c8229ec36d066214f22aec00f091604f4492453d877a0eec23983491e15122e05a83b9077a15dc27e8757106a096205ac00f000a2842007c00f016a001429e89cf1396262205ac00f0afa13d400283b70772157405a848b1c5e389c296842b0cd6358a245c00f016a15742be84f5000a0ee42df852d1c82122c3358d6c8b7f003c05a855d0afa0ee42df866b8b3a0edc1de83b9106220cc40e874909fa057427745bf8b7e390421a8d668b7f10842128d6c891701d4a558520816b15742be83bd07763c2a007c0b5001e24bc0028a370aee159c1de83b90f42122c49f89930da220c440e84fd026e04fc4d9856d873e0cdc790448b877a0ee427d90eb127d003e2b387a1076e0ef400784ef0e9220cc49f80050a7a2622007c5670f4200141de83b90776122c4bb898906e615dc3908f0b106220f41a4881d0eba003a245c53d0aee) (ReplayFast.packedGroup 6 0x1e343ee94870b25067e096825d002209bc3a1819f0cca1a3ea0481ae8ccb04b412e826f0e86067c0d78665025a0044137858902ee15c4269845110e203b496b8e4327b204442ac871d051219ec1eb87f88ccb0974096826f0e86067c0d7812d002214cc137463b8d9214d643688048a6703b496542f78e3a448a0cfc1ad07520dcc1d787db0fba426484a909f09a64e340cf86630d0e1cac29785670e6635020cfc1ad09a64e34965866301a21cac2978567033e2f1a171c175070a0314945836905c60a0a137c25d04de04b4008874305ee0ea61c7838d17a10bde1b982f71a6e2efc06a92c1199d0bde1b983af0fba427c3ed90950ad6476c47886ed1446352c5e786690cea47d496e80d50c261acc36e882b100909be096801104ba1b0c0d6933f04de164c1c794870e7e1c82137cb5716ca28045b34011802214d412e812d04de1d4c17b8c7717be53342b38c6e85ef1d4c361914107521d0c3ed82f70bdd0ea636191410fb61f0484c845109a616143a98c25179e08f406c91b7052214bc34388f125721a3a17bd4cd0ce2159c3ce8bc684df0044361812d04de31dc5ef8a350c7509be008825d0a6a04b43a1826f035a0e2c1b98b0716ca2d9ca6681c18a5e1fb2008c12d0a6a09741b9801103821d4c5c183af0fb61c1c3a18c78838306b458c86d30fba1d0c0e04011802204b429a825d0d8606bc8a087dd213e134c1b9938d0cc61cac29785670a8a2f1a008c25d0a6a04b4008826f92224502008c12d0a6a09743618743071611442c2857106e606b48a088fb16ca2d9c3ed87dd0fc21fb43469095213e1dec3ac852f0e5e4e0c39586bf0bd6198c33292a3014a030c1b183a9169a1aa42958b5d136e2c9c1c0835f0a66045c17b82f304de1c548134005800a0042401c005100520660028828900b0014413474d800a1d323fec00523711fbe5ab9309160d0c1e12383068a6b097429a812c8f3b0dcc06c91988ee334d49848c248ea70e341c58b828c7706b458c45358c761b0c29a8d350b7a31da29ac6c30a6a4eac8a087218fba1e3499c8d2a8c771b0c31d8721179e31dc46187431a951c861b9874303821f7484f91db18ce34dc4618bbe8c771b0c1b98743035a2d9458c8b57261a2d9a2f7cb770e0e309a2ecd2a3224e441a2e0c66f1e51164e6a593ab1a6d14d663b93ab18cd0d16346833d8cde130c09a86ad06820cf4853425d84ba06bc68386c3025a09745a085350b1205dc9d58cf50ae2134c43880ed25ae4b2c2ec83fb146a300c1a280a5018602f4312802f0cc604443fc921907ae1c7414445358d862d0468387431a1228d46018c530d1a0e642c493ab19ea15c44e284510da6225c3bb88610e5e0d1405280c3258e18943ca866d0cca22447d786bf19fa047ca018c9106be0ea43548533870216240bb85330ab24f3c17982f70e2a09bc7a745338702010c267c33b05e10ea600283630d661abc306883f249d0d8e04493ba868b4eac67a92a30cc64a4c447879325c233f2195c37d2175097e3ce823e84bb04b412e825f0656341c269836317521d0c6848707110a0d121b1c6630ce24e34601434589a6161467e856714c61ca4648837d17c2300c062928b271a03948838365224e03ac1fd85d8865704b4361825d1a0e097c2d9832b0a5633d433784c3068a1a0483b43459a0e0cac2958cf509860ae480f432b99ea19bc2618ceb19ea33f41e485b120ee51bc82c425f9a0e2ea43618c5327461d0c684425d835a04b6096825d0d85072684f872b0392456a12ecd05010a32bc19883451a7907361b9838b07521f74a668671047a45340e4c53304bd07068a0948718f104b609683730d8606dc0da832b096e132c26084c71a6a34842c984510dc6070461281c918ee03b496b93b527ce48941838d4b0d0e034c2bc832f27a90726228857506e615841c59141047a1bb44f687dd0fc61afc33187bd0e92427c40590850ff202941e38d3f04ba298c39081c9196214d41c1835f247e13ba0e0c3730ac24e349458663022e34fc395804511220734658875d1a9607048a08c76865704b40da83630d861584a5284b51a964c2469a93b5065512d63418771111d0cae3618561294a12d42b094cd06560e2c1c48687099e31e21b1c12d0d8606dc0da817706c6170431d85ef184a1ff461345ef86e615842f787fd1a6e4a2c08b8753196601146a04753838a337c372c32f0fe518ee99f93b5182d170607683a306e615842e085ef06e61ff409a8819184d17061b9933f264630945fb90a10712228409a436386e61b0c2b085c106c617bc3fe85d718f10d8e1b1863b18ee32c41c583310d5634fa31dc3630d86175c61b8331068a31ba1b1c4b5074e1c6c361863b17be319c945857517c2049c12a828506c61fcc1978c448c771b0c2ebc805228117061b985610b82175c2f7d4a31a95175e2b0866f0ffa23c41c58c788b8312d41b985610cde428c478868707160e24267d30f0dd2311225ac5d118ed04b636181b5025a158468384cb08e2300c50486830ce214dc874888d276a20248e78cf488e34cfc3a2412d836a1b0c2b08c531a0e175c265812d19220de42388c0305761a0c338888d21461efc3ac8687126a1ac498791f3039218d437286e927a111c60968c910d86314c0db847119ea4a2c08b804519f911c61bc8d07099611c4a70428b8722)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x37540a281ab08b222a22c6c58d270103ee2d0924b01f524964928d3090ff0fdc43f49238b1612bc256922d08ae248a493c23329ba4402492c89d1951248e313918a92431c7433d81dc91df10f448f84448aa7154c477491f809a3ea248dc379165524660f08640922f170c6ee42b3856619f2489c65925e9243e08d85589217074c93790c692133b8c8cd851e803b007491549059e9a40440af8f90920719ec14148fd8cba1a8247dd19d00ee100c28f4015a87e00540984281850217fc13d48f98402053c91a48f58aa250441b448f3805e184c051400d90ae0034a5648ef89c25044997806891d34eac68748e7887a013422248e18702430246fc77904ad237616086ef073a0cdc73f8f2084e309c41f7462d87120e2c54346218c5a188422248d987ee4cf246bc38f07122e82468c3890e7d2336323941a917f1be419347a19ef609fa285c50b0f4122f654c8abd28062922427c84f15c522960a587ee90f70134888484f94ae500c55347ef84aa1c323bcc17916d51d9e22884ab23fa09da01dc03b28c91c3643d80bd005d17e6a20930f04aa127c34a827707b6190421e45e3a54e293c08e8a9e8a473dec89382828847402c17f904287db111421f85f707cd0c4638d824512110a3e1fb93af26ea1de422241e3914a4a2a01dc597007606d20c7c575084500ee01d92ad0dce4c3c8f783a70b1a0e142cb873d27fa03a4254870d0a46150427084e304ee184c14291fd119a012402a84b903c502ce03b90fc80774ab42cb8767255a163414786e7246e00ec2cb913111ae213c0da403b8b2e0c442a089510b2e0c44945838504a6136425c898f00761434468887f10ee467201dc54102fa14647b09125031e06840cb8eff294e3cbc01d8095201602cc03283ec86230e1445f8194851f165c14788bf255a1634373828f117a1fbc46b85972516136446c84b9246e0e141298195224a06841d38145062217e4a5380f1009a012c46e822b0c8e178a46ec03511ba1c3c797905920fa402c82192a900ca42ac8c448dd8e32089c80f48d9870a146446884e3221601dc30948d78dce16342cb88d70a2606d438d8175261e128488648d78dce1634a1a851911ae031478f84d92215235e08481b503420e9c987831122161a6402a84d90cf64d7a45ed2ad051e1fbc1c285970a1a22f494584d9117e23460ca887f0342449245ec28f255a1fbc2cb81b52262213e0849237074e1c4c188814d0e2e014c9c382348fdf165c3b3c3f7036a14a4373858d074e1d9a147d2ad0dce16341c285970fde1c3414788cd017e213c291910b09c622f2466c58d032a150489287a10a451c3619381b4851f4ab4373873d0b1a165c3f7828f2472100c037910b0a450a3e95686e70e7a165c3f788a509723fa442781e38b4220c43e08597255a1b9c39e87ef246e1634291910b0a9e138427180d1275a06d434382770e2609540f1870d0e2e220c3038663046a07a41df828f18c122962ba80c508a212323f7c1b5074e1fba3b3c14d10ee241c1c281750a3248b42a08195034222a40949435114a0b343b3484f8f4206d2188c3110509089642782249197132c2608cf8918f03b41d190fa83230cdc0c848c594c62972460cabd14c62a6245fc877036901165718aa702422b8c0228aa6917b09540da435d86ba4be233dc67b0cf201a243dc87b005d1d9e997864087db0fb43b348bb848a0ae413d48b7824e0952246c48d257a124216fc33b05bd22d638b851e915f257c2d042f38dfa1c1417948ad80864e82441cebd133a220c82948a98296028413980a290ef02e443b48a784aa138c25394ac914b447402484428c83190432280688f131e241d8475f87461d7a451c4e10a39228619783311915227609080449117215c004487b84e647b243bc0bf014121b62a894f10011218e5318d00900b131ca394703848a0ae4402455d894e146c381855c90b7138435e4805870a4e6a309c0b91009029e309837328c21cac45e86b3014d10a603a8428908333cc5318c8e907f0fdc221482f80a60a0a274c32d09d10c4612a814b014209cc1884829803e004c09848278d0e0efa40dd3c30ff11ede99a93388e9b1d343db481992e201a240bd363005d201605f802e84c702bc33982629007022474f4771866a074c160877126091fbe9fe930e8ee321dc68991af048e049c01747538d12199c35647218c5e1bea364d35d11311a4e2e390068ceb1a3411e8539110919a62ac86bb09cd199684d94868bdf159c2b58d2a8a671d3440c43a98f1a424a16fc1d3276608d2137c7010c8e09dc987425d871a205a0cfc581071a00842b5837311e21bb41d786750cd21f6c84a916f23ea184c3598664802304b412e819f04de00443a182df07522c6c3ed85331a961c1c5e7453387522c6c3ed94cd0ace35043838bc685bf309ca4385ef0fb50046096826f033e004412e86c3276a0b7c0d686930fb61f7484a878d1a8a2d9c1c78b65299a46842994693a90e2d9c51a8d4a8b27159c39542df984e06b44bf8b0684df1b0c12e819f025a00443a182df04de164a332c69310b6200a2c9c38f06e61b0c1d787dd213e1f6c84a90990b261dc48ed8c17177e269c11f91f525ba04dc06886870da243522c9c3730b264c2466780d5177d164e5fb80d516ed09be3618743035a09bc3f742df9a6e4c24613426f85be) (ReplayFast.packedGroup 6 0x157c260859b106220741e6804528ca0384419880703be1a1c0d982df051506ce26081b285bf0e1499f9387074e034c09f81d306760c044d6938504aa4e7c16f8235030e1c4c32584d901e10c069fe8f8b06023e4a0efc3a7261e47cc45c86d10e021bf437a828b0cde077c12a8285026e4e7c9ec84ff095e14ec26c857908d5077e09481de8517034c09f90c31a01038699f890d01c21b449878687068503862af84c10aee166c41b87591066427c41887c912720a2c0708193192903862af84c10aee166c41b87591066427c418881d0f920a2c4b98c81192a04fc337868b0ea613fc86187230d62137c2f2853501c10a2e2bb87ff0516034a1e6c90d0e361ba4987868728ca1dc41a1c55f098215dc2cd88370eb2064c49b8c94851704fc14541b38cde0efa083ca4f24ca29ea030c061008a1b0c2af8577128101862af80450366253c0088aa90aee16744188833106a20f43a4909f0f0e2b0c33791db0e460cfc1a186bf0b92207409f85771162157c08b8167157a137431992e30d8213bc3e9810700c21b5c225844d0799099634388b883674ab438d8597129e0b041328ff1134605d40d94265a55a157c02286c315120994530859507422b0c25f866f077e1a1c3a0494f808a1b0c2bb8a990ffe2b0a495c24b12552536160833503a60bbc9cc8fe08de31bc498247af83a622ea183c37329c21eba06ec30701b9252686d8c3a84c302bc33986b104c24d040804947a27e2f9a4a0c59d1066427ca5748278cc6209a49ec7030032177249ccc57280a30c249bc3c31a0124ce8cf93f7026123e62338e7c8c931b548b1450fa3862f8a132c39704c90d9e0e28367113d115e5568bf5096a034a21dc38f07123352101c331087507961c7838d17890786377839d02ea0e0c19b82030582078440288f9240601a40a382d327be079401782f104960baa21dc32f190902c633980b0808b31740228597255a4b5c7bc869f01da349494b81450296145c28784d908ae1164017843b07b6023c324844281630dbca258347016124c61268068925f19dc5bc492d83ee08d2495c39d22f9246e52380af15f9201619b8f168af70cbc5c44579878e110a299c779005d131653a8a7309d229ea25ccbcd172a13a45d040b1a4ca02c43c8428f86fe246a06bc0d7015a02bc57c40d7a50e290a053c9a114ae02c45414045a55a029c25b85330af201141478805097215842bd80d70b3912e65e184c51761011605386e709721cf40a6804491e70cbc97848bf84e623ca3b8c3850ee122b60bc94328b8315ac2e0457988ba15e2218d1dd0861142e286850a90db053445f42eb85d622b22a5c54b10d90d761c0835c924f0e0489748b38a5222ca46bc38d11ad243601d801091eb109490b45dd848a1772429c39d10a5080e1ce8202915f0e344b146038812180a402cc5b098a31aa313c0d10a8e4bb22bcc0a70a6612fc260857885cb4dac17286270f611eae1c5838f071a2e1a3bec38b071e2a522bcc03b152615e454045d18ac224aa2cfc38b071e31b2299c0a7119614cc55d428f8b160fdc29494350dce22cc39e922d09c64ebc14786952762190447789e08a67130425f8ac2879f19bc39543cd879e0f34299457987162012173d1c317e5029e62e84f505ce00ec2e885610efa011417d88af11ea0e3c2bc949d0f56167c87380a691eb31b49848be4915f29c454588f5152917462e882e68efb00ec2c783a7008a05342d2938127fa034496d84a9116a3e3c3be900f02c222ba173c5610076243417385790b3e20cc84f8927227e52fc67986c7008a0644647492780763004022889d03222f9a486c03b074e1b9c0e18045057605342d281910e7a4ff4068877d125a022445742e785ce2b12330c32f0cc1242e0588a7691eb15e489f48058cee27b21d4c38107511ebe84389748c771acc31d46078cde30b22fcc1e10d9a01a2173cc591812486c67d40458b2e06d4022859705ce14a40f087450dce070c13b833b1dbd0b9e2cb81b511ea0b9c2cb84a9121510c6824848085cf165c3a28805038506161bf8184808b165c0da8045121a162c01d892f0a5250d43a286e7064e0b9c8ca85f885cf162c2949435080e06d437381c3270e0c9c13b8681124646540a585e10c8a10c4303901b204e4004173902c8c0f3ffc80987af201910c6322870f124e10c41108606924f249c2f68442925f011447a492d99d2227464648b58e0a22d2492c7050e2e48b247ac597036a243426c87450dce4e1c492884901d20c9c38b871311e9249649191ef0e2e1c4c0a588f4808b24942548597036a070c068804492570dcc2394925900a165c0da890b83861d1247ac2311e2a08da402c3f70972126c2cb81b5121a1d148f7850d203d1df6340897d2045011601d83f70ac20114402877d249a22bc04492c88efb158447a88a10ac223d43ad877d124a02240578c12808b242c02285790b3a20cc41e909f0eba4504460490d80760aea443c7051219201626084c7100a515c64c8d11110e331247ac37329450fae47a83ea8753427c1d4490b951a227454248fd83a64bdc9ca823100e6177c05c890a90ff01341f343a99fea0ea22a6c613030e481a172c3f70a9a21fa13ec7f105ca09f243fc3f70b164dac43f910b11f924a679580f51d3d237e32b861f0d4112962c584a511bd0fae38d83ea9153)) (q (ReplayFast.packedGroup 6 0x16540bb80db0aea11441c1871b0dfe0cdc3fb83a100b249bc04c93c92691036e2ca845102ee1c6c2ba855917c20e0c1d3835f06d2036c8f78285054a049c1e640db82224c9c12884e680cb0aec1d3871b0e5a065c0bb84f5008a0b8c0e1866b031e1b9c5f084510aea4e1c34a869904aa303c14285090bf206ac7959001205a40ac04980bb00ca186c35986d925fa036c3b9887c869303440d5430588463e72171c3350915091e12391ec83db011c8d5412d8d7e1722070c0e10ac20b8c0f68a85025a29c4486847303662a1c419876301b904b62b08597299a1a0c316888f0322202c0d9812c83db0dcc2b085cb07164504a6686ed11e21f743f1866d101606cc008890d057629cc54181910dce29d49c3832f03da168438b87150d52409a171c3730ac2038403085970996528c18283ab121a00ec2bb84730b4244f487a87f3106620dc1c383490cc60ca484f875928c21afc226859505c630bc37483a10d0e1abc31a871928ca15d40628c350a5a13742d4844926a50b8e38d80dd03a63f8493782c505c606da226cc4b01ba30f21d5c30501c215841b984cb294612d403081770b2e2f945eb871b0b2a51941c18575075604b42bb847321ea2f64331833705821bfc1d087f72676026402c934905e10eae0c886e517b10c162eb80e0848700440ecc68709f5038612185610b2e01842638a9318760cdc0c88305025a038437f84610aee06cc5f1814300fa20cc2b18749213e2c742269461070615d40ec83b70cc61afc63983ab2255131e1c585610b2e45043ed87e30f82202c0d984c7025a24340c885a50b1e2fc465b80d107421a1c8d9430580c215842cb83370582064409681b310661e343a4909f089a518433186bf01ba0c141c78be51a8a344c58f838317c215d437a85df18ea44ac1db83ab88aa137408b89eb09250c162bb87b8848715841218ab512ea31248a0908b0fc62fec40581b31219090e03083ab0ac2165c1c4832f210e11cc3ef812d121a1e1c15d92ad0e5a1c6c1d393870dce090c5498be321122c743358be1031e0a1463081372935090e8438389065e49742b087270bd611cc3ee8373067607b66fe8fff202e20440f683050d661d1c12187fc88e715dc1c483730ac20cbc239459b88060eda263c56125a50eae64485970e8a1c6c1c483730ac2165c5528061065e0eac3ee87e30f1a202c0d9812d121a2fc49238b2b0b42063c2638c9e8af315bca66407980f212ba2afc701261d14f6a608eba87c701541f1453b80fe054a29ac15d1ec914c613088210e6904ae009812a85fb51bc17e42618afa098218ec34f0639145663e87b08a1f0b240344501827a4c2a27fc32f071e1f9211cc64703ae08e2225c23b27da0fba1d0c3a10e8106fe22586890cce090c32a41bd837a06fc3e844df86fa4282260c68d0781125e08592de88b318fc25842c9873a07dc19c81230591115e8c9878a879f12c4257845907f60d921dcc4970a290bf642a828284b31274158424989aa0ee207dc3810f5d01862cb8045025a018417e820328ca09642b081b3106620f484f875d210e092403092ad05fa080c2cb8045025a519412c813f18ba15840d98833213e20d43c3883d0eba421c55d83cf06760e0c0e988cb01f647bc99389ad270a00bc9cf807d046a1c4c32584d90f06339a07dcabb1196034407d8129116d03ee0e9833b0ac206cc419909f0e92172435f915919e6198ca1492ff014a03ea1e7c33b02d6526c0418ce70c9609240e992f7046a0ae49c342598aee32ec2b0825906e620cc41e909f0eba1caca30821f0cc61afc621833b08ae0ae432d43cd85e64c3a101c045002215dc17e806104063214647856106e61302101c01104060f3c4c087e310160f32101ccbb155a080c3f98cd28983080c29e41cf8be2073a25fc13f027a2e6a1e7ccf5191e0f0c67942fd808a4ab4a328c5d079e00442bb83830e364c140308561036620cc41e909f0eba12fc374846101c24c3c15183730a620e2c39582fd0ce231aa25fcc5d079e158402292ad002206cc419909f00c2038412443cf98ba51940308045002215840d98833107a427c3ae8841079e11362b0872a879f0f3c1d88331127a07ca1e7c3cf228230ca1e7c331286e0e2c54587f318d50f362b081b28687032c4128152860f0c1c592812116a90c1e08e811f19450bf68a086e910a62f72124ccf90d062ffa070c337058205dc0708a0504924c5436582fc86033f2409f864885cf2ab40558bf485bf0cdc3f4428b86ca0652132c13f027a2e5a130c13f0daa430a06ec38102ee0e7c19b82c12256210c178932f262a0bac09180dc80c3157c0228265008a4ab4030946502fa00442bb826126460c1a130c06104c20114008855f036620cc84f83cf2282143a130c55f008a0984132c7e3101606cc0084261808a4ab4030946518ba157c00885770b3a20cc84f933f02fa157c18383cf2282077c639841d1875077e38d8770836715dc2ce40e182ee281419b81d324dd0186956855f008a165c03084c118ba038400885770b3620c441988370f9220743de909f0ef61d64a3281b3050e03b434f92d71ef24c8c8f98137264e26b436886fd05ce140497183e9095e1364203861d061e0cb44a385df051601f41308c0083671a0426082bb2386301c337819304ca40a2070d2ad00c231742cb890d0aee) (ReplayFast.packedGroup 6 0x99a3d6c33102421eb24b7cb0b0afa4b5c57f8af906e61fb2195c0c90656202a1d9c4c3076510c622884d30b0a1a6c21884b09037134c2b8881b2545035e06b80ab162d25b62e190cc92d315c43fc49679f3e41140af8f62805b00b47ca4965814e02ac5ad45638ac619c433b8d3a92c719c458149618cde19c45b9492f925e2f0a4afcb0b0cee2d624aec13d027e2e7a363c36100860bba16ec32d057e1b1c16e4949927213a406d48f3928219bc49e47d98b821f64a0247fd8fba1f7c84f878702d2045c9458895127916fe2be8fd683b7076c2df46d98cde219a147c373217d03260648cb10dbe2e4c3fe8cad0ace1b6465b857d035a23cc64a8aa516560a3c6449339071e1e2c3c69089212a1f745f88733043e1a1c4a448f3819232c409f86df17261ff40d68c9516560a3c47940c98ffa1d0c3fe86df172603240d68b2a81930dfc65b86df172632541c780c9191232b499c878d0fba087ca1c8c3a81930cbc1e98cac807700ec064495b8076338a043c03b010d256601d93f492ab00ec999495380762aca4a7c03b1521251e01d8b84928300ec575493f80762b0249ec03b15ad24e601d8c46926f00ec643492b80763342494c03b198d246e01d8cbe921b00ec68c48dd80762b7a466c03b1a59232e01d8bc8919300ec66b48b7807633fa458c03b18e1229e01d8d1e913b00ec682487d80762eda437c03b178120f601d8b90906f00ec5d54835807629aa419c03b19ed20c601d8cec904f00ec685482180762fba40bc03b1949204601d8aa2901700ec65547ff8076324a3fec03b19691fce01d8a7e8fd300ec5fc47e5807630123f1c03b18511f5e01d8c1e8fa700ec58447d180762d0a3dcc03b169d1ebe01d8b288f2300ec52944cd807613323c1c03b18d11dce01d8c7a8ee300ec62a4767807634e23b1c03b1a851d4e01d8d0c8e8f00ec57647418076349a39ac03b15991b9601d8c9c8dbf1b6465b839b0dca32c496786df19291b9655286d9196e32541b988c301aa30ec64486ef0dbe1ac43b746df8db2199465b46d980761d0c65a42678b02099a36bc581071a0cbc09d80d522860cfc7fc46c98b5a1562347c68f073a0e14122817505ee0ae486d81f70672233414446c1848a506486746bb9fd201542ec46af8bea4462276c4ef1fba13b231fc4d51111174600881411f9222643ab8261174d168638e871f00d116662bf80288b2f01d420245958946141a2c5d3a50edd15de01d93bd17dd158601d8c0519ee486c62a453d8a7a158483a841720bd158620d94988a5b3a6c80780f71ddd01e67718079220113461c282730c2609ea265c58b04ae519c9b344b58ace5332239c84114c65014680446f85724fba1dfc5850ab1021601d8084869319c42f542698afe15120d9c6ef17a502d6228921480c30504554403b80764ab2022c68d0a0100ee0228c5d00764ed40304045a8ca0d24022826906622274030856107621f8c405846f036600441df84b5016a346a1dfc0b5181909a61a48045066222742b08269001e2b821a4c90d0b3215dc62e804506920cc423985d10fe6034c49e8c72869324342cc857708e61744557893d151909a644e8a7a808b09a4022857518ba070c1d3859502ea0b3c38d845104a21de4270827709a20d2444e8d00869315d434384cb0b420efc41b86630ef60d249af9421223a0f740ca81ab06a247b2268c89d157909a662e859700221abc2bb82cf0c7e0184134859914123002134c57502ea09441d3871b070a4a2c0628829021a1fbc2738119223a012435d930f23fe4d7c1b484d1093e09a429646b1826e2322357c59915790d2605280c101760d2407e469984ca0042324d46317fd0c36368830c8a5b14b497e42e785ce1922345c34f29751746198838b0ba11a262ca83a08d07427ca02466da2920b2a2cec6d50b390bf67d682fc860315f418043978ad2478a164c5c70591091e1c6839681b7036c61c40598226016205ec0bd048d199e3eb800a8cb705dc45345918b221d9a0e7c1e111b9010602081ce8a7f14fc01a4655947e500c52e464992362cca31fcd010b33166449f40b582ea15d412884e10b221c6c22887790dce02d439e4633876e205a30ecd032806325a1cbc39b072e3162303c5470862442a2f8cf6105b241ea2f5c66f17fd17960538ada8baf0e2c1c78b1e8b973f2484689808b3b1b247e444938dfa124c9eb429d86fa0a722b1c6071839133e0a08cbc898f235c1d744c1a45a18ac9d644b382f624aa083c10715a50b9e05682e68047426c011437b86f61e44a5e449380860bc2245c41120d911367648e8f09f23ada211c929203d0f362a090a487573e7427c9066859b2f8424a42a5a0ca13e47cc424b849647b20e3c3a30cd62f840e393e7035509ae2e385c30df500b60168e8e84a31c6c2c884b2840751fca5841df812e00ba0acc67106fa1302070c71f0dd6152a06dc03b18b901960ff824080b31aec166403b80ca016407092ad28ca2a641018575018a4a2c01d8c95099611442ca81770e36156408684e7223a1b7c2498827261d019602c80e1255a2a645f381590ac232542658a090ce215dc8518c910d0e070a02cd2ad0b2e06dc2ca83a70e36016401d81df00c20e0c0bb8be108a215d4062928b0ab2049c1af825509ce0a142e386cb27b21a14437849304d6133a02cc06100ca))) (q (q (ReplayFast.packedGroup 6 0x3c420c5c97d0bc63d420b4cf9b207e058475b414b806616cc01984af034216c42d9933c81470cbc1988936810f0e14a134033836e18b40e3858f02ee1d1438d83a70fa2070c91b8687010e00cc28580a308a215d43bc850904a20a149fe84e101821642051c0a30662052c1d8838b0fba1dcc34187828297028ca1b87dd213e0282051c03b102e03241b984bd026900ce04381b70c5a1d1491b87d10e36070c37381c70b1e05dc43683270a92255433a81370066144c2ac857522821f743ef909f0f0e028449b803b065e526a050c3310d561d8ca0288cc806706dc3a286e7064e052c0e3923710da19d43e889550386152448380330b1e50d428c82770a8205a41b58351070a062c1db81a1075e028c3ee80a1213e0f742bb935f065608f433181c883171d1491b86e7064e021c26c81a11245021e0db874503861a5491b871b0dce00cc0e3858f09ea101c1fb8529031e1cf44599435245a150413b86410bc205a41c28681010e0aec81783e5203905a60a683a702ee0fac0ca8877013100ce01983a70e8900ce2c78033009201540b4818b07ee20fca1a86450e8a09dc2af418b8316071c2ae418b82d200cc02a8049036e101c004822f0a7a062ca46422f8c5a00cc02481690e2a08bc0a692350426200a117c647038e00cc024816904de1004380871500a620a40db858f093e4b5c484851d031208bc2a982ba893f06840db84070c5a0024019804902d209bc0c5804f01123a0407880f31cf909be2c7943504de1d120c5c177093a37540c5911482d314a400485290066045c0db81c702ee127c2d28dd5026e1434282818b016a165437288310db624a40b487870fbe26022cac52900aa012438984d90789127e0db818b02ee1654294803300aa01240e387130e2e196c36d83c5093e22e43a246db8dca0cc4418465b8db615763728831035710744864033838e50ac0db858f02ee467c3e981ab0316196c019855c8cb7071c3e9919f10ae002432d419389861a340c94675929222c20a2c145114902b605680af06c518b649f81c705c7204420e88dc838f18b40e382e3131202144a986650fe623542b388dc8c5b06dc3be80e901c6071c99f82e30fa202141b2862d0cca4a2c33a477d810a19940db81c7267e02144a782e312a60e448f783a70fa221dc4548be10ceb008449e466b87464d8c0d5455b8ce219d439441c78cd602140db893f038e24f4a1c8953065e256496b814b0e4e156c43b87f306de24741d6455b810a0e0c0ca855b06e60eb43ee909f11e61ca2393c18726c60d92335c085036e253c33588dd127e06444a9832f0e8e421c1b985670fb61c9c35f85c90fe61db44b7466b927e1d1c4a7877d0f2219ac094825511ba0e0c0c88953210e0dcc2b387db0fba427c39486630cca23cc346876d0aea25ac29c87f304764904291905a8efb06444a9893f065e1df41e988dc931f100c256464f86e2193c10f42dd8ace048416e4989836e1f4649f8827010a1ffc1d087e50fa21b9c0e1898912361a1c1bc814d1fa61cf40f1883293131f440e1891b093e16923e8c93f116e021427487fe87430e8449f80850ac31ffc48d84e9116d0e860db8a0d04a624fc3a2871b264615842ba84510fa216943bc83a08fa324fc04287ff131200421d0c0e904a60e841be8a350d0e1f447e98833093e15d41db91fd21ba42123e3c38b11e1115e0b7832d057e115c3e34989878622da4c3c38d26fe4b3a4c2d047130a4144354904e930b411c4c286a7209926163529046858b0e0416286cb05e125ce2078ec28917106c2454883869a4dba1e2c973110626741e249838a0e51a24bfc4bf02762efa4bbcd2b199a1b546984973910625cc20b84091d7125ce758841120ad253667c876792ee31ac4b98b590cca1d9c4a68d3b118643c24bbc76712e62d64878894d1a7625dc69a88e5028203243fd8cd292ef34bc3b3897316b20dcc3a1841d1a7603244bb8cd301aa43c24bbc97316b219940c881e11786230c635497392e60324a018d2e92e705f40d789770f1a1f744b981910faa334a4bbd3391a5d25ce4a68d3b10720324332838f0ade422460d83811a6a0dc41d78d150fba1b5416f8cd2929b1d0c3b34941870225323f1c38f243d19963328a6d12821f8c0d68a548fc72b0c3f187dd0f1a4ce4570496f8cca29b40d689408fc725043f19487158519963328ac28fa7138c09846658cca1074570466581922b0c4a087d305821d0c19b866515de04dc09e86c30dde3c5c5498ae125ce159ca4393830e561f6c35f87071fc225f23e9cab512821f4c3f1c74315dd1f4e0738ac28ccb2b0c3e98aef0cca1dba3e9c743128113de0cb88f680cb0cd4160839f02ee0e0406e932f262a1b2c091806509ed1e8667388ab16751ce6a3787a08dbf0e3439c931e8c9b19345bc87e3180e06b41b18743185a0dcc1c793bf18411936612864d06c6301ca5887990f1a4ce4610464d980e30942bf87e3071a2a04967879f11361d0c4728c2d0dbe050439888c301a61b444298be286c70d8c57f8973161a272c58243638fa61e3c5788a4115fe25cc5868afb06e60e3c58580211606521c3ed87e1212a1dec3268b0703222bf4582832f0ace42fc331881b254625ac0528363160119363e9878f15e225cc586857d12de1ccc0d0864c92e71d0c3e9497180b21562133c52509aa) (ReplayFast.packedGroup 6 0x521c3ed803b071e134c38381e3034505361c7803b035602f40ca820506e607240ab80d502990726a4387db213200ec1c7830f176207242c088c3033a1bbc3588c5a861f06b401d420580760e3c102814d835a05320cac38f032906ae1c78195061e09a201dc1ab00750c560d680bc861f1e343c04269a6da4b8468840279a46009c05e8cf10e8209a40d681c91a5109a63a0830f0b32055a013c02719e1019608f93b92649009e6918ad10ade09a45dd80270a16422418a402795a2009c0328ca0862b0c546094065801201946098a351a510c56004856f2846328418a87dd0faa01940ab43158f1a4ce468e42698ade0dfc1c694b111a6239413490890f320ca46508c6318260ae41d4430f835a2eea16dc2051a2d0afe23484671eb509c632f827084774b3c0084205871a00820e3c8c3033d068e5d984b516e106560108ac6829b00845d840bd967602f415f8b52817b02f41c7814d162a45043ed90950e5e1a345a8414d817a05340ab82db15ea0e3c52583730f724e243ed90950e5e21c43438b49118e4c241b140bd829a055c31b8205029a1b4416d8af50e5a292c1878b15062a2c0411d80bd032a2d2205ec3590f72149c48381c70346069c591851f017a10c420188e1005d0c568a087db029a055c1b9876d16a108ee10282db15ea0c3c58a91410fb61b443dc814d02ae149c483872d06e60c545a48b511696071c3468567164614e4394823b0cc623840a28284862b0534525830f0e5a0652187c2db15ea1ee44388b49112a2d420a6c2050dde0b6c57a8205029a1cb40e3856d16450b6e52588c311da1ee4a43819f0fb61c1c5a4420596a22d3415f8b530afa0e3c1b987b90fda08140108b1515ea21c45a442bf8e861ee2159cc0b0e0e1d0c60942058afe0e341b98a4b04d2008484e83af162a2d2406887db0b0a134c38392250d3e2d4a0e4c1c9176a0acc3ee909f040a2dc4338872b0ace2eca102c2b30fba427c44a8bb10f8a1e343ed9095057e2df43e18204857f0ae4122839d00120afc1b9833127d62bd40ba928b070a031408b836904f60af416d42b38012450415983b116fa2dc419882bf913e2e32159c651040b1d0c5dd41c9802206c61c6818b86e61cea0abccb912521d0c6648ccb0a1624a40109487198a1f6c3ee87070da62e640d68b30806708540ab8217280e00ca0b7c6590ef100ce18a821502ae085c0b783e50a7a144c0c58033237e4a640e483e1006602d42ba81b08393250c731418b842a085c0b783e502ae144c29e8315031646fc94c83e1001209da0c5c215042e05bc0ab853d062a01f42609101041e03b40d688710316317c33580550e7251bc19d85e30391062e4388fac82df1304107831500fa440410a82b302ae07a409b832903164dec289830f057e06b443882050a1605bc5558b3110e63312102c87101da05dc55c8c5f019a200425080090d9105be18a82b3042a01f4880820f035a21c419f820503d204dc194894502de0cec591416f928a0e54076817702de0dc41ba82bd06da002462f873f019a42dc64c433f999633c45688b5311a2345a15fc13703d20c5415982bf19960cec650894519e10afe432832906760afc5cc8cb9061716042a442bf86520afc18587cd0f961e7c3ef876f171a26045d142bf867e0afc5c6850519190c3e194803310fa1d04494895b0ede1e6c19d87cb23e21b920c5c1570316163c382922685d305f424181fc8317062c18a807d0566055c0f4813705d21b441878b990b16332a187c329061e1f343e5879f0fbe14343b7915d19e114363ea8ba283170c5403e82b302ae07a40c5870505d1062e0c58735035a292a0c5c07d0982055c18a910103d204dc0c580ed124a45ca0c5c085031513060ab86310c5e1302285c389071e332a1b6cad115562b24525839507a50ba60a881110a32160c43e874112521b5c41842b382ae09361268743036909363a18032831724a441889450dc9055e18a836d1dc64c7418a836d1dc61d14107807d1c0e0acc1268215042e222422382090c62445c0ab81550a8606b4382870f06760b2c03483d72816317c13f818a85670db410a82171112111c18a8ee3041e18c403e85fd05d2055c0aa85430222081413b82b286db085c18a81e9026e0ca42858215088a0db42868ed5035a15042858217042a11141b6831503d204dc19485530aba2d4c678837125e234722aec59d0021154e55581ad166216249d58cc503421a122a4c373115d0db610b8215088a142c18a81e9026e0ca419d874312521b9441882bf06da496a2a0c5410e86122a2a0c217042a1114285831503d204dc194801119921674694450d914e24a42ce87408a17085c10a83e48a130e2449f42c583a60b12282c581115d12fe2be84be89b33c9c0d08f8c852b1b5414a833f0fc512fe01986c2893f190c0ea823483b70e0c0ba82c10fee1be42c683ef0c56197c2fc81db05e1122e4138665010a032420e876288e3263448d43eb904e0e8423887e487cb51c424589731d6d0f764bf84bf199d0c9e1938820874f40bc3529030864f19c406442778ae211441df426f806606d2128d3230e8908be12989650bc907264be8f68815702b432480ab1679071e59d8b4b13962d4a0e1c19519ce2d2462d856f023e193a0cac19503864eac59d41c3a98600820cacb5119de16f4630418fa456)) (q (ReplayFast.packedGroup 6 0x10c94c8f7b0842107c1068207000e07dc04e82a90546148404081a9280e0a2413b84e527b21d7c0d741a980864c449f382cd0bd904ce2728288813b107c1f381bb0351001e003860500ae010c94c819f0556027415088551e4618c40998068837740840dd83a68267095c272827700f9027600382a710aa010c02b92990c0a18c424280ed094e095c272811304020b542f68383035d001e7bd83f70086015c94c8605041a081c7bd820910aa001c04e84a7084214840408133004a046427386b50e3104ce017810d0059027620f84210a4215c424284a90916073c4c240079dc6015c94c8f7b084208243028521040e0814a2a80570c0a010c0848007013a0c5c175813303cd00b601681da840b0a9c18c8ee28403139425488188377408435386a9206506a6965848a833f067c7bd84210412081c808419f9ef6107c21086050a42081c211819f1ef6107c10486050a42081c62f852d00ae4a647bd82070c0a1484210820928aa073c0d081a9233e3f34175419f80ae18140dd83e6805b067c01641bb8102015c04b802f00864a647bd84210412181429084870376067c0168111094d06ee04b8605242206ec0e98ee483d708bc60e41db920200b20e7d4831d3d0726a408eba838714f42238026837b12ec01341ab975a04f4683419f82be05847424195823a047c5f640c7a64e26b40634157a01e3bbc07984d8829311141f28026828b1ffc44e84710ea504d622083c5004d04bea4680268253021403e40bd8792009a03ec93f028a06dc09a838302ea0cdc46e80bd0e361fdc37f84610916076c03e8567025e04a409391a704e61bc43f9894f0ce21f1a097c135036e051446e8337017a076c36185670dd205d41c187f7127e0b0489593df0d7e1b2c1389383261e22140ab8834817b24fc3a388dd036a02f435f81ea817b24fc3a3838f025e253c05e8135028a03743f9836f0fda122a097c135028a0cdc16081b7070605d41ce920305a6210c09a8145066e06dc1c182c105e2010c46e84b3039e0e742ef86c310f2052410084dd026e20d4097824082af04f42bf9099103a511c8619371129d051613786c311ba159c4a9893f091623540a287f2829b18dc44a414592a606dc49f832f06e604fc28487fd075902f62c080bc826b0b8c49f40bd897e20d201dc3830515009e0138831029a00ec05e802706fe05146758ce9264a1e2c40e826102ae33bc01d80bd004e33a408f814519d604d45d18ab907862d7c51a8c8d0d7e03745fe4145804e05145fe8027157200ec05e8a3519dd051601d80bd004e0dfc09a8ba319d220c40a293250f2a2244438802700761e846774145804e00ec05e8831026a2e8c2c48ce90012500c64681910702047c4338b5f0cc61afc0ca857109a6114484287f9292e1de49208f7b028a51dc1424195804e00ec55c872d038504d63c7803b804e00ec41881ad1746134c0f18bfd0e8633c4677870706fa19c444287290ace33a201dc02719de00ec01388308077009c01d81ad174500ee013803b189a04d49d1814d8e8633c209ac027157100ee0138ab902ea00ec01381ad174604d412280090b6605340ca819f191a3fc40ab813b03561a1c34f930b19e106ae01384af0806020400882b702820e94678419f804e339c2b58379033e12bc2018ce9078600420cfc0270d0e1a7c1e08cf0832b05342d9802719ce04d41c28195191a067ca6892390572317a0cfc585001215cc05286130fb211243bc9173230a12c20cac175004e339c0d68ba3026a03942c28245070a00242b987271fe253440438157014a184c24a83a519e24e442e887990ef2201c22485c0829b05d40138ce7035a2e8c09a80e50b0a0e1426180090ae60344075814d29a202943098195191a0b0c188825f19e10656a0287d9110a112484c8779033600420a6c027026a0d946468ce909d21a3c0ab4135804e339c2618bfd015e0df48e18135111a1a1c3bd88090b0a03f42e080d1089216cc258403b804e19bc6734027829a009c0ca8c63071600ec0cf914100421f7468b86d309a602f40f18d1d096a304a0cfc195029a34a2013c195029a009c1c6819f1a5253342b38d1c804f053401d819517760c540ca814d004e2eec0cf8ad1266e0cbca1c8156833f067c0de81ab16e106f60ca803b029a067c5dd81bd017a34a416d84d303c506f60be819f035d06ae01d8c110ec21f6c3ee909f112a0aca0cfc30f033e4cfc0bb80bd029a00242b7942319423fc40ab850b065e0f4c68e419f8076053460992d701da1a7c7bc85b3238906563a1803a829b067c0a68bb9037a06ac0ca838f0ade42240a68c10833f065401d88c30356072449d9487033e1f6c3838c0a8393065401d814d071e4c2458d87db0e0e1d9a0dec30f017906ae01d81c9017a06f406281ab17c217620d5c1ab029a327a0dec03b039202f41b981ab032a06f44bc8c99035a2e342c08545033d06f60e480bd06e606f40ab80d5061e05345dc41bda90e1f6c01d81c9017a05d40048195029a06b47f88bb906e60e3c0b885810a8a06f40cf8c5a839308140ab8661032a1f743c681c904d108161028373071e0ebc3ee878d05d10b7e19a8764840b0e041b9838f05be4d3a0d5c41d029a346a0cac665029b05340ca80bd035607263ee86d3007506ae1b893c6832b06540a641a38fb61d820cac03b035a) (q (ReplayFast.packedGroup 6 0x55c0d084b7260e1ab4105825b00010c9e405832701b6159c3e340998132278a1d0c3a10fc907fe19c81ff093d0e9e2be838f211e45ba09ac71302690e0638b8705089d0dd62b8912886db0a14145894c86bb0bd41ae8fe086b302243f5435590b24542015c61b00550a8e29a82a2867f416475d824920cd0cd64a6828b0cc90cb62d8901886330a0c2d88ec4862f16c4814431589a625a2007c567001d0c4e28c870102910c3e679856916790c267b3815d1f450c0e72881eb1cc10bc62d981c282db05b427e42ed9d8a093c8374027a0c2009c83f42eba41e131a174c28320c10b8e4af83630ce6258a170c37106de0d8a0cac19506c50a8e83b906b298a3e82150cebb11f23b12136d019203e0a0c74f426981120a1407f416b811205aa112c6710f76221449a93730e4908162dc87ae834f05e4a0e4019857200620b1c45109a64ebc8b288e280330ce42ee820503ee00649fd89d10c8619ea051c0a312360cb43ff4161825224da099c1112761025e2c190990c4e08fa03dc5830a4e531a036c3ab20f901ae79a8f0f09f23cb202dc25704ee04cc278403983c606ba001c889026900067de822500021c4c7df842f1f6e109c7dc8dc5044a00042178fb708723a443898fbf084e16d47dc40018b6208940008fb908563a44001807b00723ed40b181611e7e3dc40d092208073000c1348fb7044a00047dc842b1d2200e43898fbf0bce00d402d884d21da20b48a582a31db61174112842b1d220ba47b88f1f1e7e1c442758fc480b7000c0008fb90e263efc1348fb70bce00d411284a91dd23f0c30582aa800709a47db822500023ee42158e9100721c4c7df85e7006a3c4c02d91cb10a2000c11287131f7e1c2476e92d8800708943898fbf04d23edc0008fb908563a4401a83d105d63ed2000c2691f6e00d438983e9026a0b84001806f0e263efc3078225011e3714171884d21da20b476d8097005e0a844168edb10763734000806b00da180c8a58f711f4e3f0422e810f231e47241c2826d062e0da40d3815485c71c4ca6f8fbe85c314a41124269844a10d474887171f6a05840b18f711e7e04a477542258e263efc41d8dcd044a3a44134802703d63ee47db803505c23dc42ed94c509363fbc2e18499093a4ad41ef42e1844a1c4c7df8e9103d600d40138fb704d23ee441d8dcd05c211d423f85071edd0b863898fbf044a3a440138fb71fd20b82112c2250e2e3ed2015c02b06124832112c7131f7e0ca4171803504e6092c7db8fb923b247347e28fc70d6608c430688891efe13d42908f710bfa0c0c7e086dd0d5220ac11242e38e263efc1718fb704820bb47dc42e391d63dc4194871305c601cc11842ed86521c4c03a82e31ee23f64318823085d7119476d816302c23cfc8fb8f7085d3475c17042e382be48e479f42e182ba3cfa16dc31305c10a3e1b9828f0ace17bc46981e685af330409d8bac85ab4fe484242d39f2a40fc27c904a859b2e9c0f3cbcb05ae079c1698bcc83cf079c16682d483cf299c46581e701120a1416b82d3179a0e3ca4388f10fb61f8429790950ef61ccc32980fe85af2ef4533802126120e241c58b75173a1a3c5c041e7919614ac3a18bcd071e0dcca4388f10fb61f742979095213e45bc0f3915b0da22f1c35f89e109fe2e7216acaf71196134c3318671271a2dd2169c74311950b365e58373071e232c1d7802112222ef2164c62920810b0e1bf837d06c5066e2bf813d213220740cd84fd01a21ada15fc37107650a96152905485671a042b180a71de90aae20386388547101c8fd42a1880e460a013c419004d0a2e25e8026850b13240134283882e009a139c415004d09c61e5802684d3104c013424f8822009a125c40f004d092620680268483102c013422f8812009a0f5c41b004d035e06b906c814f029c0f541b3873a06ca103cfad0e7108162ea82c884030d5436341e78a4a09220edc5a107e5073e2d082d683973d9415f8ed2825717dc1f1401f803e04aa0d4cd010192500c5a2417b8dc2228a06bcfa309f2420a067c5630b16020204ec0d7021214ac0d4807f09aa111c02a802f019e50ac2b981ad234e05ec2c1809d0e3106a6295819f8b66052206bc10901ae4a6a0bdc10902a21bbc8d340d78212035c19c817a81af042406b817b835a4ec206bc0d70dde06b497740d7835a0424024813100e2469c2c1852b0e321afc2b98743021201240178083022e04dc167838303c20bb404e8519245a152c26d80d704820fbc11883870576094c05c88bf0506034433185b3275e10f44778687235a0f1c22e860902f6067c13381a915c5067e0d48a6682f713d4203817b033e06a40e582671a061e7463a41cb974e2e045e6837303821bb20d4c5671d9e13ca0cfc4cd101e203440987a522aa21448ab863d1fce3bf401e81ca82f703fc3ba87770efe426484f886903321ab48ad8bac81af05ec0ff8317049e17e204ec6cd02f60ff428985f90b42116c2ac40898112009a040c961125d015e06b80ad17b9001e003819f00ae181403e808125960f9a040c19f00fa020404e87432169027642a819f00fa16143028057232e4a647bd8421000e082429085d50cba27fc086811100590206003819f0086015c302809d07ce4a640408489049601f401785852506139424092ca813b067c03e860500ae0f9c2c2860500ae) (ReplayFast.packedGroup 6 0x85c45d9343018a000c08a8099038504560008f090c7e04ba001c001036e000a02cc001035a016c0fb815503f21c0c1c2824502ea153c2a8805906d20aa415388bf021a53449458099022a085410b819f000714ac2d78002822b00040e6802d0432045430c8090822b10a42a340b38b66000202dc05b048a04540eb80b3057208dc32382b1055a1c2c380835710b60a22059c00103ae160c08a81cd00b61a3c1c28245035a05d412c80b302f63ec41328369053609e4086866684f300042b98175094e0fd2132c0010d1e06b402d81cd022a075c12c80b30aa2222a12cc0010b0615cc0ba802d278a16cc27188db062509265d2866f1759088e000857302ea0ee20ebc001022a073402d868f035a06d40aa801103ae088c747813f04ca2e241988ea683af04f47478249028216ac1cd90990fb6075c5549437152d092611181d7154e239456242238446075c5378a610b962972111ca5f03af11bc04441b58e86000208ac001039a016c08a85b3036a1c540e141b580024a2c1c2809929a1045600082b90e06073402d8385048a06b40da922304f60a041118149038603941f883fb022a00ba0dac00109aa000415c81cd00b60e1412281ad244609ec86792a1044604bc26986c104b10176000824500ba0314883405d800214ac1c281b700aa0314291405b800216c400087030572016c749809100ea1a6c029405b8d1e016c15c870306520394046864b005e08c402e81152516215208ac001008605d4086827710a9017600081d7008613542b982b90b0a0e1412281ad02ea10f41fb83f902aa06d41ab805d244604348679107121d0176000838529a2045413c84e504dd016e000868f070a06b4381805b00ba4ec403881090122534494584d507ee233c04ccf0910aa4d0a02ec05b0e0600343e98001070a4a2ca68805b0d1e0ae402c854d00ea017202dc001048a1a3c15c870301ca0e140d6857302ea055402d8075036a00bc1ad82490562129c086928b070e0264008426f93ca24c204cc905044202649a14249800216142b98703048a06d41c3835b01ca01d401781ad02aa00441c2817509421564272810d05124a2c4f280998cc63e44147826480b700040d6868f02aa091415c8099070a016c11088bb018a017204cc3a527e1016e00087030d1e0ae41248e9309aa00440d6815505a605d4135864b046210f4021805b0131092600081ad02aa1a6c02e4237857208da102c5af000105a628f81690022113412482a4839b16c400041bd86da06f406a41b7800214ac17e412f888604ba0dad0f3055d067e178800082c345c496c4145800215cc0ba84770b4d04a68838000814700042d8807d833e0006000807c814301d403888b4810b1c4c38a802c800342e41378011014220dc000891b027e02140a283eb0ee20e443ff848b074205841bc80a310664a2c0db40a3a80a3f4c44286870f920c3498740a1810a028c1d887dd213e0814050841d0e8a06d42459405276a233206dc089050a0402050c0850146122c050820502c206d400080db036e19d4245928b039a0af206dc0db036e073494587e88143021405183b10fba081484f82f702520e2405042f78916021405183b10fba427c44a42058916021405183b10fba427c0b0820505ee4a2c44a881685ef02141d887dd213e0cac41040a381460cc4000883c82c306d408b808504de004400080a306061ffc17b816086070004181891b083a2322181c0850002028c08b826f00220bdc000856085ef04fc3c442bd904213a43eb425181b23a1c5b440f7a03e03dc779422d835a14941fb896b01d203b40d0816303fe0c54951881b00a21fba0d2c4dd034907fe27183f4837b06f419a40f5a8b21d2c30a40f19d8e03c407a8f3283470c0c6b7419d872a1cba06acabb00fa03543a18ada81ab07fc54e8373033a299406a8aad05820cdc0d190951d2e47d41ce8a8b0d1a19920d1c19d034629920ffcabb083a2b4a0cec1ff033a2b6a0ffc07d15760e3c0ff8aad035a293441c8a9d05be29e42bc866483ff01f455d81ad149a0cbc1c483d315a506763a1807c80470e34011819c82af0e4c961412990de000449540db928e000449c405d80ba014c26a843d11ce15cc0ba80db11c652b499e938b07ce154439b84cb2091036e029805d09aa10f4008844f0e860266135887e80bb192c029c053204e16cc80f827304960cb447a901a80a73d0c80c8053203608bc2d9901e80a701d42169239035a0244915822d04325344482834f069a46fc28b831e801f48ac02e400184a206dc0008385091601f43a28129073e0934008868906721ba4343800f00a60cc440580db2282159c1b98fd307161f6c47888170f820262029c48b02521d141268011001e1a2434386e9036e0ce40008385073e0ec43ed87dd0f82427c029880b01b622542b3838b102e23c404cc44b25160314331882f1265014e24581290e8a0934008800f07621a2434386e9036e00041cf81770fba427c3ed87c106720e1444a83c3119a22c494580c5071624cc2258053009207fc17b8902801f22dc1e187fe8003122c09482bb07420ce41938331076237f43ee909f0aee000415e8099001e22c204cc38b286100062458129074201f43a2832706620ec43ee909f0aee0aec0db83390fc21d6434486870dd21c6c1cf81770642507c09b80991dde))))) (q (q (q (ReplayFast.packedGroup 6 0x76c147805102be442483f415f828a0a3c228811b0a0e04120aece6f1c6e17dc0f84125816604940ae905d039a0ba20aec7b3024a009c200815f298a3fa47f18f6d02ba3e920afcfe320fd04960138eb31d9617dc1ef85f7292a076a013c027039a3b12013c1eb004e057c0e487b324f604920e4c1eb07d249ec28181c9040a395c13b41c99fd20f7c2e182050545057e0f580b320ed04961028e57020b076c13b8051245e171c2e186c4804f07ac31a8027040a4172054c1290009028e17093d480974a0c002402b8d6600aa020c27d20ed00c63378cfa801b2d7436a8b34800b0734059800501463f8c1204005837a07340598e51000a17ec0e48a0d026a002433e89170cb21564387904328de070c03a84052472144c7b0815f1f39001600685c3039a072405985fd038601d420282a50bfe178409a8009037a02449159239006a010477f80310d02094c8a987a30f521e1428b81b91ca241647ce8f610be2519c27583d5020a049479780a90009012677c82731e0500360e480b3039a0034a3781c2801b06f40598075026a07340048049064a145c96a800d2456012c340824b28ce0d4c45d926c849719f488c89128093072405981cd049619f2020c2a500960124020424b80ea173432c8657080a4bd4749923911ea012c1528041806a41f47b090590d6613ac02041c9941a04d405981cd001217d438a867d0d5e1964a378459039208ac03a927b0ab2144c91c890483931164125927b0ab2144c0de81c8814702cc0e6822d10f6028a15ec0891d750906117822d04560902158c0bd20b10a0e7498216845f0cfc1418eaf045e3ada141c33f049e0a0c82a42af837a46944a642a9a34a1a9c352907e812f42548fa8687012d016e5d7805b17590a9e0fd87da854b41ec840827320c5092e821903b05063a9a120d01b203e08bc80c422d845a416482a824b20bd08b61169067048241d2116c22f04e641b2000c22d000107fe0ff800085370dd4000428f92d20002029c05300010a0618b800084fb0c64000419b8336000203dc07b0001025e04b800082c7058c000409d813a000213dd0ef000107d60fa800084f345cc000427784ee0002133c267000109be218800084cb1aec00042598bb2000211cc6d3000108de438800084471dac000421989e2000210bc69b000108364fd800084171a4400042098de600020fdc707000107e6a68800083bb4b2c00041dba54600020ebd197000106de2c18000835b1494000416f835a00020b4c4d7000105162698000826b16b4000412f8ae6000208dc57100010456000858505120d2c3364103800211442b88103022a04bc7388e730236420a097c00108a2134c2b881eb1cba41f472f811b8a0e52d208ac00102063b2429394b4820700042288571002e040c6bd8d7d04ee260c7644103800211442b881031ce239cc13b89832105040e000845109a615c40f58e5d20fa397c4c1827681cb133c681406180c22b12033c00109a61614342829f09e1016e0728b7b00ce016a072c0010b0a03941fb84fb0a4a1a5ca1a82890c820f5c04c40e58002134c53080e500722dba072c001050a0df43388089059a159c14e87290d0e22349a892ca80cf000484f872d0da62bcc1668a631716159c2698a61050e1a34033828503c60a745b740678002134c4b58525287e019c951938d076e061c15d806f00ee514a033c00112d650fc27d83f702ea4fe446f816322ca4514945807702a2152c16d809c80b700042b88b7b0d1a0e64396889710c21f0c896872f002214bc36884d30a4e016c17284fb11c623eca1082d511be212419c81af013a4a2a02dc00109a62984142829d0d5a2dbc331938d035d010e33f80078bea17ec38c40038002016c0fd81f70ae605d400180070086019c37d826b0baa16140ed406780020e142b981750e36161c4b88310808700040d6805b03ee001c0aa800303f607e402186130e86488c033405da44600b2021c5550a9e016c15c8385048a22ec8678281041a082c32c867d00ba11e40a281c2800f0004001805b03f607e415c8703070a091429386e101ca010c08a8007219e0a0433d811a800f000402d80030a4e07ec07280430dc20e14062800704de000429382231e121c04097404383f607e415c83850086168445d81dd124217f408183610a9a145c09741158002160c1c2857302ea15643bc87d30c265342072c1f90e060e1410c820b012222ec9a18f09013300041fb86188007000402d81fb03f20ae40fb8703070a06b42b981750006160c29380e50132085410c820b0e324d0c26885fb09c6168448740e58002160c2b981752516248487e87d321f2156204cc0010006149c2c1805b03f20ae438182450ae605d400380e5005e138c28e8519222a0d6c882405989aa0002003c0010a4e016c1c280590c96438c0a48007013222ea02cc0010a4e160c2b9805b03f20ae43818385048a09f400481c3041a191c9a184d102de19f2001c00100b607e415c8703000601642958889012208e491782050269017602e928a80b3000c02c805b02d202cc08a41698002000c02c805b03f60e142b981750432082c38c88bb268617ec062867d0b4219641df4115800206b40fb815503f607e415c8385048a05d411c85a104ee00b408a81c321c622040b4411584fa4acc9b2400380b60e1412282150412) (ReplayFast.packedGroup 6 0x414a6681030fba1e349928335164906566988b5505ce20e436888531945063e06a8029059905ae0b58bc50b3233520b5c3730afa13d41ee81e505d613fc5cd4105871e03540da843b16b6253451a8c1d284607146544103875e50dc843837105c22c940e28b3281eb05ac06a40f18166025a024c059009101ce679839b129a03c4133807281e303549d18c4f00224f843fd8cba80e702cc27b8b3d070603540de80890446011c0de80d5129a4e8c6278383025e003c038807300ea1fec1928cbb039a1c5418240e780b2501a072cb3d189e2ffc06a823d01560c3c1bd40c3843211440a28a0d095a046c0a4822f0c3e17dc0ef80691bae1242014c197036a0e34014837301ca030c6a3802128ea34c43ed87dd0fc242643bd87592962004411c814516c6039c34380f112d60a140f186ad0ce2308a078c1cd01a212a40cc81372461039e0ee84fb01a209a2072c2cd06e651d43ed9099296200440e681b725da153c84a91f50d0e08fc06880b325e900a609d832f00520c2c6a34029865e0e341d8802901ce1f74297909f11aa1cac0108c230cc634c40ed8239018a2d8a061c38d19b633641b9802128ea0a9c666407f836a05bc16680e5296242643ed8373098d0036050807f09ea00344bb86d515c6234468140a1955e2cd466693ab19b101fe03f82f115c501fe03f8b3f16aa28045b0407f80fe340467993ab157901fe1b883a6807704bc01d40498a2a4daa023c1cd1d7500ae0d693e4804f0ce40e681b500263e7400bc0110d320f744ae88d70041004e00583f71169002e38a800b039a02cc0a48013002208b4026809100e2089c1c040138e2a002c0e680b3029208b402680a10121002e05981cd0056046c38a80270346070c0058047091211e4506884b04b2005c0099468808f002c01580270e2a07340e181a3020900ae0e68715004e070c00587b2804f002c38a81cd11ea01d42cb922b230a04a448b874b055d002e38a8329039a0cec19c80b3008e002c041822711ea088403a8091245648e413d870f000a0a940de818f006a14fc2628049004e1d6c5ff402783960ac4938400b808e02cc19d81b70e2a07340e181a3004e01543e9884b025e002a013c027039a02cc38a81a3008e06dc19c802b02364a2c0d78705120e00242ac84e10097046c20084030fde19ec0618490805707340e181b7049a0f84201801707be081c15c81bd2092524c4fa84b0804f073405987150386011c19c833b004e3eb47f4946f008206f40e681c30bda06dc01a8eff2926096c28982db0329009e0e687150166070c0db811b0012011c0138663092201440d185590a261de418682bb0ebe166c0d74027823607340598715034606dc02380090ab2144c19d81c30e0a1c3c3bc911d09ea009c89380130206073438a830d041e012c03f81eb1d8e3a640158e8e80ff07341848ec280970734a494047836e02cc19c833b0e2a07342a785570aaa1c3c443807f008e03d40cf809b01e2012c013409b8aaa155c2a792190196014404d40f18aaa155c2a7827701e10656262819501123a0a078c1cd033e17b40de81f312fa128c132803501e2022416c8e8281eb01fc11388f50442024491591bf02de02a424780f4808f153c2aa8557008e09dc0024049809203cc80f4047836e153c0e680b3110e01fc0198715008e089c0c78090808f07340cf804106b61fc4250804704650d6e2aa85570a9e09da1abc12101910cfe54c8a61067e2b121a9ccc302762eba19fcabd0b0221aa0efc05103bd023e047808d005d0cd60e28362866706d45ea432d8736099a195c19b11090bfea2485b685f3137427741d78e3a139413b41a785da09da011c13d0045058642c815303ae069a05bc61105fe058417c408b8ed202da027c04f01150af62dd8396808f0cac331832d129a0af402380370e95011e023922b1d264c6215ec1bd05790cb60de8663234a08ac15e432b8cca19bc06a432781660c960e6822c863f3a4c0f8c04d03e1056e0dd8a0d2506056c7054319876242cc2c94317836e4fa41ff85a10a650c5608d80690cf64872186c30d204d0a4e2d083d70011060e0b7829301920e3c1b98021164a4f1c2b787dd0f1a0c1c0c14293862a05140bb872d06e603241498011278e00043f08285011208dc004877b01fe040413b80d1014a181c1e6431582de0dcc522823927990a4e1b9857d071e1fb401084ff278e34543ed87dd0da205bc84a87330d0e0c5407681dd0526321218acc3304722c3a117c43f045d0c4e7c4827e862301fc8ce902507ee4a7c001430d9d3e07ac80f43038166407a17ec1e5075d0bde03f814885e32d8c6a393ab1a610bb608693cf22f6013c09442e9a3a209da173cb5506e206d41d38d3085b704bc41142d5941a1562169d28307cd0aae5b38b63248a2cb2151c08303850a3e2b7856b16b50a0e4858a4884fb407c77980f31e5509ce78383b51df507462f481d122260aaa127c0ab065e0b9a024c0491dfd092e08d84908483046c8424205801209da0c0c4dd023e06042b4887483e348ac09441c9809a0a0a082c0090209057e3e7833282bb2834255400d801a2d8a013c0b320ee009c1764041808202cc0ae824f039a41da020c02701660104835415d804e02cc75f8041839a0bb2013c0b3004e07340204125823605143fc4027a4f6009c0ae8125028a)) (q (ReplayFast.packedGroup 6 0x2aa433786d90c4a047405581c51531041e01180d5012e01840b78a49020e1992030d27b004601ec36180a10e5a025c06a866514c2072c0d78061259e04f43cc8845213e2a24a5781c50005041e84f88aa810b0154042407b81660734050809700f6138c083832d07ee298488581a104aa1cf4087c70111cd041e04b807b157a008c05981cd01aa06f40288fe9006e0f7c2fb94930a26052203dc10f020e028404b8115065a0fdc4a88a6100f6052c3688aa90d0e067208ac02301aa1994337810f01660734002804100e200dc915874a821f283493d80230166073409a866504b6147428d81bd000a212c38084a12349041e44d879f112e427c05080970046035433281370ede29840b788ab149102c6002907681430c0404bc09706e6199401180d5112a22443ae80a128ea0b32050c0970276199401180d5112a22443ae888f0f26025c0be87d527d602c405082df020d02c6332802301aa2254448875d01621f548a08a73152e1a3c54240978cca008c06a809726721e544488894812f025c332802301aa2254448875d06e64e248a08a47148606d43478a570ca20d8a04bc1b5012e008c06a80210cc9025e0b781ca80a302f405981cd20b1012e0e98882804706d40114039a88a468c11640238072012c0288023039a051408f838f0cca0dcc1d787db012e0b3425a8a5881872834228838317c205d408d80c3041a045427188ad021e212c1798950822b28340a28451076e095c4c740c388a22f8408d8187024e1c9c094823304ae468c15a40398186012c0288023007206bc08f832d049a0b3433183188073012c01c40c38652012c01181af2516031412681e7025219e41378265002a058c48c809c8097283401181cd023605dc0b78451028a000411b884b09c2138c176811506520604025821701d209540f880c283030aeca2a890500e207c48a84115823e01441c7820b141a05bc0bb811b00460004228884b05da08dc08f8051071e19945278a4307621f6c84a912d0a5e5334a3e83630d7e172420e8a4480a3047c028802302de2b8c52b9339109e1e340c887dd0faa2ada028cae3039601445418665096a047a028cae3035e047c0e5856711e20116331824c8047047c361804515c613740288a6f0046045452b824d0cc6066c4428592822b011457186c300a223da011c6c30afe047c0118a8280a3047c0b78a57034a0f1c094874f0249011650681450d86047c332838f0afa01140b7805105c21fb408a80ed244a1a1c3fa411594e22a3417f8a4280a301140b786c30afa047c332805100320dcc3f68a4280a31b0c2be811f0cca0dc43f686c300a2198c00c89991519006611b80ed25ae0ae400c89ad0229014609281db078e01440528181046e03b415c81148303060454640458d860114166811f061e29642be838f0cca0dcc3f68a5b066a0eb41978a5f03ce0d9c32a43358cca15f408f83730fda296c3ee823903ce28fa187c57d071e19941b78b1b074e1fb43ee86d10daa296c84f8a5f10a6231208aca0d028a489434e869708a212b408d83fb0e1a381c0bc81150cf60c261eb8124808b06bc08f8665071e07ec3ed8b1b110a1b0c1848045049a198c13780d11f961a342c98a8c808b19940228a7086131b0c08f838f03f61f6c58d814103ce29d453d87ad0ff629ca0f3c0c50609056616382f0827705bc5274039828a00e208fc1590d8606d45628665023e2a2434687c303ce225c530878d02de0c3c524411f82761994184817702de292455e88bd023e0714433867114ed0c2609d81b5158a29840fd88850ff623020f3c1590d8606d42808ac482b306d4562815903ce0cb453041e7800205660a2813b24f6002455e80b5036a2b1400586ef0ace0c2419a8a8902b205bc0c888bc82b306d4562866514c206bc0ac81e6866b50e491989a914c10c2609d81b5158a1994343868d04320c24544413b82760c060da8ac483cf078c53b413ba4f6283422883350012046c18080110ef20514554872d0cca079c530833f02764c2c4228687151206bc97a8be104ad079e19a8009157a09dc554816f046e29241768a89023e2af452485690cca22f40f38b5f025a29da180c33500122aa4396806114c205dc13b84db06010cd6554833514c205bc0008a490d863f2411c8896866b1cb419680610d850c3e9708abc86170e0c7c143098a2648ca182c0fb00050bc650683610cd10bae506835f05dd0b9e47f8128833f07340cf422586fa0892172c08308450b6e0e6822c859f016417242a98d0e0aa2162c1d306b906ce19c81b2816b046c05a42af80b22362153c1cd21c50a960e689e0850701643d8422d887a08b2134c33b0589001e0e68006813306b404c426780b24daa12dc1ad10ad00ae02c802a84b305a4371424d828a4e3211fc14523f908ce0a2908483af046c2d1417982f2075a043c12f010d083e0e68718840f0ddc22b41eb859e11ca0f3c37d0ab5071e61e8957038e30ca029c05304d9072e0e5839b071a2b120e5ca61071e29ba0dbc41d11ca079a055c0ab050603520d1c0b31e01065e19c8154832b0cc42bd418f8166524a0c5c1b503ca062c082c94d02d62f142be94871a2a0dcc3f687dd0da22dfc84f8805031e298c5c7400d82de05dc1b981b5020a10ec00681030fba1e349928b5b27c22cca082c373129a06d40ca8567083a) (ReplayFast.packedGroup 6 0x191405a80798106039c0088031067608d44a0904900f102d60118a0d070a040407f80a501a207e41829049079d02be011894d26122de41c282cd017e01cc0da8bd5002e028401181cd0aca23c4a4386630fc21dec08080a50e95028604182a680e712dc02c80be80b70cec107864b2212049200bc38f0665003e0d78a0d0046003c5d681cd036a343c00b805b00e6315c15d80d91f960514228801b0d0e489495c815d065a50fc094853b035623d407b8e8880e7016c60381b51a1e2eb405080d300e6050400880c306ae3402050c1b51a1e2eb43fd81f7067203244f4888510c501ce0118bad036a343c06982d727221e643cd879f213e1e1c44d92dd0da2059c044864b1a02159c53194bf01921afc19d820e80b72eb40da8d0f03ce008c9458117018a315c8e38799003604a43a4832d078e3404008856705f1005e011800f175a06d468781cd129a005c1b680f1065a205444280112386050460380d300b607ac064405b929a15ac4a08d00802f003c4a68bad036a343c2c0839b02e207340ba80f1110a470c603801700b20cb400881ab259e05043cc879b01a61d5c68081cd078613742d480c909fa3e7422481c507d2211c13c4017870a253411180511a01003e01181af001e24540e681b5175e005c5d284c300b600c45bd868d073209242b58193068a44dc2df8fd710be2184068834106f2004429b90950f8206fc403909f059e0a34397846b0e46185c050405b839a008c5d28b6f015e130c8e184df01be223431a83c70ef6036c0808059054500c6001838505721c0c07d81d30676488c17793770865005e00781af002e06d40f3805b16de0044166837d0ce206d45d781750ace4f841e18729172e2e2c446839d06720b041c188530f7e124a00bc1b5175e2dec346805b059a00442b3853107861f0c5cb8b8b112e425419c82c107061d24112894116dd003e0d7800f002e00c40da8c59048e07340ba801b0c96340c2b3807318124a2c126826f287e005419d8269013a058c00884e7027a36f413b407380460364338837d0e52221484c87c1259e090c8d94031804607349d1814503f62054442801b065a192c0088c51027a05042b383c3261630fc61882a91282198ca268728803711440a281cd025e002c0f18181030e123200bc023039a005c00d93a3189e03c41968885001600142b5866f23865014018872317b630c40c386bf0589006e0118017036a091c67d8c590986036400d802319f60734005808901fe1dd484c81570332330c09b86ef0d16340c05982230561006e0118a0d18b2073402c83f70c96039c04680bd0679005e01181b5048e0734008857f002e33ec62c84c301b20d643f5801b0106029405780590c9630240a4838507f607e48d380d4802f008c09e93a30b5605043cc879b0f3e30fc84f878711364b743688023189e005c0448167022e00c62b5866f238650143918bdb025a30c200bc2a50d7e3f52007c023039a06bc00784c3036a005c67d80f100e62214420401780460a1400b812f08a213ec4b582590d3a129432582930131005e0da8011002e079c6048d030ce20df42b384dd06561ca200bc02300220a1400b845104b204f4985868703ba095c16380308083137427e403186720b4200bc02300220a140e68155027a4c2c32586a71f45003e0d78041001e004400b81cd08a204f4985868703ba086406880eb020e09641fc8633004628342288581073607340ba812f25a2097c04180a50252076c11f829305a60584086818e801f00c400b8175025e003c05980b509c603f40e6851f0e7a100c00583b70c6604a4132804d12f503f60e686d10a220eec7e740b5941a073428e86d11f9e0344228802b1095003e09b930b0ede1a1c3cf889b25ba1b4400780fd09c625442718175001202d207ed3c503b9003e09b876f0f3e226c96e86d1029e051c1db832d025e003c3318232808306bc018801701fa06d46048671022a1bbc3aa8147023a053c1db800f801e0d3c0d9400f80160734097800f03f2010402186590166123208ec1e10dde07340b482a5247a41da08ac1cd002204f408381691f3a05a40da82fb050e073419c81f70c960274821900b20ea3d8430881ef1a061ed4090815e820f008c04480b31d760d547ce40fd836a302466186711a0630241be83930ace13a43948c97110a030c84c823a802f00c400b80fd036a33ea07ec1b51812008c057856b2386217414e8885111a0d1c34390990ef64b3c07e80db0022034413340178062005c3fd81cd020e323c078888503d5041e0e68045020e2f9ca02888501e3426407885ab0021041e0118581073602bc449825f0d0e034419c81f70ba60b4200bc107002e2ffc65d8c8f06fa0d2416e8cf2802f005c5f98be727221e5ca024107870601cc00b8bf3028200441968c01017f088c028401780461cb405791c3110a223484c877b0ede005c06d40458ce617aa018c003017e01140da80310cde01ca05fc1e7000605d40e28305016602fc058c1cd016102fe05f9223036a073400b811502aa0fdc08383ec822b3e8413a8f8e802f0d4c1968016820f4ec419d892681ab009ca4240bd8d0e027a050c271017a18ea03dc0230e7e01ea04bc8e9004501ee0108b6c80c30dc40e0864e804701ec36180a1012e008c06a866524f601840b78a49020e225c3e18fc91512))) (q (q (ReplayFast.packedGroup 6 0x44401181f900b60d341a883850942128c34081bb04220adc15d4023802202941a18031124e1eac01d801b006e00f44728115004500f60db8b8e80771dec3f0911e8073003c00b81af000e016401240298c96009608680b3039a00940448ebb0456014a012c3270166002c0e681c3208601d447f833124720244106808703e602c2003c1af039a005c00780b300ee001c01281c3045a23fc054848e804b001c00581cd0166078c228801511ea0c3415d80291ef608d200ac1c900f9001e02f80b3002a00e401e800707f611e40ba812f0076009421281cd01ce0fe4149827709ce0464039820e807711e424483d707b210940e681b502ea04bc18b803b005e0404107862101aa0a4c0bc867905d21bec2f6813500dd001e0e6805f0166005401e8039036a05d409781c300ea04a40c69223018a11f41db869312da03f4008804304ee044c00386fb25be4674303400788fa0734107800702020bac10e8904807b0ca402f801300221c1438780390cc60a9418c807e8073005402f81b5016600f402e80390e1e1c14009833b00220ec43ed909900ce1a1c1b983bd29620a9425c4067825e07340dd822907ae0fe42288233126202ba02ec1b500ba261438787050596019c1e6926726c21af41ec8131069e07e2033c3fb076d01762ea85cf0d4209041fd8179018218ca01ec1cd00be06d40ba812f065200e42e385d5020e00440ed818d2446497c1b9803d041e1144039403d8da2048c1d388a08073005402f80b3061207341fc806903ae114c212805d049500560e6805f0166052400a81ff007202ec0474039839a08b41eb851f0dd652b407f83cc802b073402f80b3045a0f5c4738149036a00f438286fd00d60234033901f023a01bc01c81e711fa005201cc22d02ea022c37a836502320a6c01c815a811704c42f68015021608c496f81790e4101be0e6890480cf01bc945806680df07340a4808d00ce1bf43828175025e079c10b80ef287e005422a82f11fc101ae91180c500ce241201ec011039a08b40a48175025e01b4227803d04e60634911847b043a089c1758101041d00f60e6801101ae0144035806f043a26f401e806780ce0aea01ec03d08ba05f412981e70fce03bc3d38093011501de32581cd001e005c0d7805f0e0202cc086806d00ee17cc1734077801e005c0d7805f039a02cc0868715290901b6036851f0021017e0ba805f001205140708109039a01dc19288eb00f901de0ba82050a9e01dc2f98071245609ea03bc1cd021208bc0f18219042e511403b81df048104260048175021214ec289827682130024070c11104ed017e0e681690c9604f4084811100be070c1eb814102d20734a03405f827a042494581110c9605d407088f507ee06d40b4801102aa0ce413b8043839a155438f820103ea4f6c1b9804300be1b441d381b1172903860b48175025e073411683d701c205060aa833902821c7c3118123041d05060ba827681c3073435c80e10dd6114c16a413d839a05a4325813b02ea04bc0a98151076e1bbc1fb822d245a0f5c152833902020274106413b80e20bda061cc331952030c5c74135925a0aea014c297053200a2011c1c70045026e506809a825b2834169412785ca008a090c2bf0045047e1278022823b09f4011411584a2008a06dc0db004504361428022820f28340bd40898112008a056c0ad0045015e02b8022820328349ab40ff941a375a07eca0d115903ee131802281f316f401140f78e7e008a079c873004503c69b6802281d728341af40df8eb6008a06ccfd300450356506834a81a74eac01140c3a746008a05fd2bf004502f69848022816b4aec01140af941a4ae2050ca350045027e506865c80f3283404f4073941a452202dca0d104501460798022806f130c0114029941a12c200dc1010045005e0d78023001e005c0da801b129a01cc018805b01661a04014832d261230b2014c0230112253414581cd005202fc028818d006e0a82014c029004501ce05981b5002e008c4a693090ad60dcc1c681cd075e1bb43ed86bf213203c4a588c7f185a004406c838504ba066406981370dde0ce4191873d041e088c10980528037003c0a281b502ea04bc00b81cd0036192c039801100b604f44728253018a093401880c9047e09bca1f8269062a47a4273860904ee398c6bf81d1129501ce506864b071a073419684fb12d60fdc04c80e71a8e50d41eb808d0ace0a248ce86cf03b5006e0a2838d039a006c0f1805b01860324a1b83310fb603c43558d4680b70e3400882030c99005e5068073023606d45ea81af290e1f7484f87db212a114400b82cd0ace10742c986ed0192198c35f838317c208cc092805b24461b4417993770e5e0d7c0ec922e80e706bc01181b517aa25349848b79290e1f843bd87dd213e1f6c84a838506e6005c0e682cd0aca01cc47880af06da117c231938f00f2028407c80d1009200442be84dd08d901e601181b517aa25349848b79290e1f7484f8373015e4e3c1668565002e23c4231836d0cc61bb435f838500e6107406487e10ef61d243ed9095039a2154a3583e700f203e40688049002213fc26e80d3066e13b203cc6450b86073403c40af804625341668565002e4c245bc88f10cc61bb435f81cd070a01cc20e80c9036a2f54a4387e10ef61f743a480bf015e2154a3583e70b86) (ReplayFast.packedGroup 6 0x6d496b816f0142192c3388b630556159c19d88d5013a2ce49bb850e800f30b45b680bf1a8e198c0d283c7024900160e6800302de001415d8009000e06d40058015009e004a00ac001023605bc0bb81a1018e085c0ee814307f2477435089ff013d004ea29890503da085410b826f044249a4092400b836a046c15d81cd02de05dc0ed8129047e468c137896d07b2168410c81a1025a23d41769452800f00240018005057605bc06686810016045c0038ef5036a0b8c2b1837f02fe1e343ee93c70692253433b8c06800f02ac056805706e625341c5821f0fb61f743c681fd06c6001c0da8b5a80170164005816f019a0aec0e6801506520164005868102de033415d81b50566004c008857d0e2a00744a6864d015a19dc77a401d8d020aec01b81bb0d0e028c1a480e4802b24140d08f2b00a23bca009c1b5039a00c4167870503422412005c68102de033415d8ef1204606d405580ad00ae029c171894d014249d40304009800a0aec0e68009037a0c0a004c00b0006001415d81cd028a009c136830d0bee0fc4a2a40058006004c0598009039a05bc00a8029000a00b400e807d025608ba00ed239003a4e4c025801e805b00b403a9238805b06f40448046805305dc0d34015801600240e68177002a06f413b8027005a068410b81dd0a260b22013c02711ea0b9a013c21701d20c7a00ac08901660734017802700da1c0416d8029002a0f82013c1cd0016009c47a88ff00ea04a40488005016207543a5827f110625341158dd512ce12a43519078805f073400580b3004e02240b7807122a248ac0ea80290252001497f874b060e3d82009c1b500b20734001801307ee00c416781a101d2038c0ff810f005d004e001816f0022004c01a8b4516262d1c3e1889711321d243ab8b3f04c2159c1e18b2f12822c8201ac011004600d41bf8039129a02d43c58795212a22447e48faf19821afc06e81a88073082484a81a91f920b7c66040238022025c67d8d03023611441bf82bd0046187201ac0d3006a313c3e188970f1a427c0fe92c727d64a4c7d78117014a323c33186bf265900d610490951f921f0c61f8c5128060b7c61840138022004c1b8803500720e3c2be93c70fda03dc3ee878d26721f7411c8c64807315bc0699423007232a42cf8c6d0dda193c35f81170b9100e611c87dd0faa450462582df187900d601c8c7f228203e401a403986e20e3c9e380f7006b1f7411c894c8027000c0b785d700260dcc03d83af16b61f7408d8451213e2d8c20e8567165a4e0c011c33b01d64792009c003002215f40b785d7004600d44ba80390d7e037400980c8807351f42b38b60806b00442be8023290e1f6c84a87310da21ccc343816f02ee44b4588839f00422c5c08d845103ba068419c8159064100c639e81a1059d00ae1c793c70afa1d42013c0891d7500961b980d880470cbc14a400f96da003c672401787120cbc0108b5b0f6e34c2009c41d16c220e46a3400f87120cbc0794007847a1a3484a87c10f861cbc14880110da203440d68282800702cc01281af000e003c00b81b50046000c00980110672009c01b816a8007073438a800b00060f6c01c4003839a1c54382800b065200c4001803701ce004494f89870079000e0e687150e0a00c40a4813706520ec43ef87870fc21dec3ed90990e1e002c015800307ee4a7a001c1cd0e2a1c140188149001606d401a83850006467c0fc83110172049c0b983e72092469201ac1cd0e2a04ec09b870f036a17b43408035007600fc7b2833921f900fe040876f0ac500ee340811720ee17c40f9402b8652059400d8e9d022e029410681f9070a086c01580348063073447a8197067204cc35c402b8d023afc76082d903e5008e0e68025000e005c011810d01120f84014c04d1d75008e0078017035e001c01280230052191421b808507cd00a6003802510aa003c00b81af004606d40e68031030e06249598055041e0f9c36885c70b8617142fe803f005600ec37d86a1061626140148331006e030a01fc855203e0c4c0dd80370d0e07941b982fd0fb61f7484a909f0e5e158c37b403b839a00ac37d830b092e04c2018c855025e06d40ba81cd005a241447a887f123e08442e385c30b8a083c17a802b0df60c740fc8031000646a441280cb01360bc2018c6a1011a01e2015c02b055e0a7c3504023836a073409b864b0276027442a80390bfa180410786d100460bd41358151007e00c4067803b050100fea2082ce8077235c0678373019641dc78284c700a21f6c798909925b606640ca89848047083c36881cd027604dc0da830b06361bbc0088153046a020c01181f906d60e1406790771e0a00dc02886df007900e643f83e701ce2162014c1cd290a407c10e8211006a01748214025835e001c0e6800f002e00940148039045a0fdc0078011002e06bc0038039008600ec01481cd0386020c0da805b043a08440298987007e00dc082403f87621f843bd904501be3e4c01a90032072006c0318095027e04e40dc86111fda00fc3a64053801e005c0d78007007200ec014802500a6073401a805d9f3a41d480585e9016d016e00881cd203e014e01b818a808700ec01481cd038606d400980110672089c0b58037203d00ee01481cd045a009401d83f7032d00ee01481cd0386020c116812f036a009404e80990a76)) (q (ReplayFast.packedGroup 4 0x2c0038009001a0044a1c800f071e040c8468048801325345ff8b3d069202fa003c0cd015a00240038013180e262c5a240138d02011401b81a2800f0e3c05681cd017a15ac0108363030a1934003878a801302b434080cd0ac600240d18037017a30b2005c16f001606d40bb828f001e0714a1c80130022005400b8023168d005e198942307622db434187dc802b06d40068cfa801f06d4007894d19f6005c66a400f801e2d1c5b6814d1671003e04b80d3001d004e6548b2d01a60322005c24500b20e8c96b80ed039a05bc0bb864b0d1e0ae487d82ad0d0e1a5c34e81e90066027400580130306032464780d31641004e96b8137002a004c41c89451665004e59e8cbb0ade004a00ad2d7026e15ac00a8019072a081c2748b3e803333040698b2e802b20e44a2802512e9004e1ca8206801749240e74007a12a0122000c003000a08dc00080190006001411b8001002203b410b83e925ae04dc0da816f000e00242be801500262d140058d00802b0d8c11c881f00823002009c001002205bc004857d01420b0c3388b3f0ace137439490e509f9002e2db84dd02d900266878b4701423022003c16f01da077434382370002004496b8137036a0b84015800700120d8c3258c23034a01941e38083033d002607681dd0d2e08dc10b83f90002) (q (ReplayFast.packedGroup 2 0xd8c07881210f1a19343ee94390faa2fea006c01b0eee1dec3c687bd0fc203c49e383af16da0d1c07d400b800605bc0028001000e002405680cd011206f400d8777213e470c0098c06801300244a692d7026e06d40bb800d002250e421d81030fc21f7c3bd878701b6047c07a4007836a03b40e6816f02ee) (ReplayFast.packedGroup 1 0x18005000200240038089037a4b5c0e680b3005e44c475d4009800600040028007011206f40da816f001202b400582e1001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31887 : (runProg 6 (evenMask 217) (s31887,get4 s31887 0) p31887).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H4_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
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
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6633 := (m.poolC false [43, 53] [12] 0 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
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
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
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
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  intro h12 h24 h44 h62 h64 h72 h76 h80 h84 h96 h103 h106 h120 h124 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u126 := (R u62 Z3158 62)
  have good : Claims4 f s31887 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3660,(R (R Z7571 u24 24) u44 44),(R u1 Z3 1)⟩,⟨Z979,Z4602,Z979,Z979⟩,⟨(R u103 Z1808 103),(R (R Z5457 u96 96) u106 106),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2556 113),(R Z6456 u24 24),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z130 65),Z3866,(R Z7820 u44 44),(R u65 Z130 65)⟩,⟨Z1145,(R (R Z4809 u72 72) u120 120),Z1145,Z1145⟩,⟨Z1962,(R Z5587 u96 96),Z1962,Z1962⟩,⟨(R (R Z2784 u120 120) u126 126),(R Z6741 u44 44),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4170,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1369,Z5092,Z1369,Z1369⟩,⟨(R Z2214 u44 44),(R (R (R Z5734 u96 96) u106 106) u120 120),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u128 (R u124 Z3083 124) 128),Z7011,(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨(R Z693 u16 16),(R Z4442 u106 106),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1531 93),(R Z5228 u106 106),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2398 45),(R Z6056 u24 24),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3410,Z7316,Z3410,Z3410⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3719,(R Z7661 u24 24),(R u65 Z26 65)⟩,⟨(R u84 Z1029 84),Z4676,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1846,(R (R Z5490 u106 106) u120 120),Z1846,Z1846⟩,⟨(R u113 Z2603 113),Z6520,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z239 65),(R Z3978 u72 72),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1186,(R Z4832 u72 72),Z1186,Z1186⟩,⟨(R u103 Z2015 103),Z5616,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R Z2835 u120 120),Z6829,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u12 Z475 12),Z4219,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1409,(R Z5116 u96 96),Z1409,Z1409⟩,⟨Z2240,(R Z5775 u120 120),Z2240,Z2240⟩,⟨(R u62 Z3176 62),Z7091,(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩,⟨⟨(R u80 Z755 80),(R Z4488 u106 106),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1592 93),Z5257,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z6196,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨Z3467,Z7372,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3767,Z7699,(R u1 Z43 1)⟩,⟨(R u29 Z1051 29),(R Z4753 u72 72),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1867,Z5522,Z1867,Z1867⟩,⟨(R u124 Z2662 124),(R Z6573 u44 44),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z291,(R (R Z4023 u72 72) u106 106),Z291,Z291⟩,⟨(R u93 Z1281 93),(R (R Z4854 u72 72) u96 96),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2045,(R (R Z5659 u96 96) u120 120),Z2045,Z2045⟩,⟨(R u62 Z2952 62),Z6860,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z531,Z4334,Z531,Z531⟩,⟨(R u29 Z1470 29),(R Z5142 u96 96),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2314 109),(R Z5842 u106 106),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3263,Z7204,Z3263,Z3263⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4527 u96 96) u106 106),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5280,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2505 49),Z6276,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3536,(R Z7507 u24 24),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3827,(R Z7749 u44 44),(R u1 Z92 1)⟩,⟨(R Z1118 u24 24),(R (R Z4773 u72 72) u96 96),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1931,(R Z5547 u120 120),Z1931,Z1931⟩,⟨Z2731,(R Z6630 u44 44),Z2731,Z2731⟩⟩,⟨⟨Z340,Z4139,Z340,Z340⟩,⟨Z1336,(R (R (R Z4885 u72 72) u106 106) u120 120),Z1336,Z1336⟩,⟨(R u109 Z2121 109),(R Z5698 u120 120),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z3028 124),Z6950,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u12 Z573 12),Z4387,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u93 Z1495 93),(R (R Z5174 u106 106) u120 120),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z5988,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3352,(R Z7265 u44 44),Z3352,Z3352⟩⟩,⟨⟨Z927,Z4556,Z927,Z927⟩,⟨(R Z1760 u106 106),Z5426,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2522,Z6388,Z2522,Z2522⟩,⟨Z3617,Z7529,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3675,(R Z7598 u44 44),(R u1 Z11 1)⟩,⟨(R u84 Z1017 84),(R Z4608 u120 120),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1819,(R Z5463 u96 96),Z1819,Z1819⟩,⟨Z2575,(R (R Z6468 u24 24) u44 44),Z2575,Z2575⟩⟩,⟨⟨(R u12 Z159 12),Z3875,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1161,(R (R Z4815 u72 72) u96 96),Z1161,Z1161⟩,⟨Z1969,(R Z5594 u120 120),Z1969,Z1969⟩,⟨Z2791,(R Z6767 u24 24),Z2791,Z2791⟩⟩,⟨⟨(R u65 Z434 65),Z4186,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1380,Z5097,Z1380,Z1380⟩,⟨Z2222,(R Z5742 u96 96),Z2222,Z2222⟩,⟨(R u124 Z3088 124),Z7039,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u80 Z709 80),Z4451,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u29 Z1554 29),Z5235,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2412 109),Z6092,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3437,Z7323,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3735,(R (R Z7668 u24 24) u44 44),(R u65 Z30 65)⟩,⟨(R u84 Z1033 84),Z4690,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1851,(R Z5499 u120 120),Z1851,Z1851⟩,⟨(R u113 Z2613 113),Z6536,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z256,(R Z3995 u72 72),Z256,Z256⟩,⟨Z1192,(R (R Z4838 u72 72) u96 96),Z1192,Z1192⟩,⟨(R u103 Z2022 103),Z5624,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2852,Z6833,Z2852,Z2852⟩⟩,⟨⟨Z502,(R Z4238 u120 120),Z502,Z502⟩,⟨Z1413,Z5122,Z1413,Z1413⟩,⟨(R u124 Z2276 124),(R Z5785 u120 120),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),(R Z7110 u24 24),(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨Z767,(R Z4497 u120 120),Z767,Z767⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z5262 u96 96),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u128 (R u80 Z2471 80) 128),Z6216,(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,⟨Z3493,Z7490,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3774,Z7708,(R u65 Z63 65)⟩,⟨(R u93 Z1077 93),(R (R Z4757 u72 72) u96 96),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1871,(R Z5528 u120 120),Z1871,Z1871⟩,⟨(R u84 Z2670 84),Z6584,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R Z295 u72 72),(R Z4028 u72 72),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u93 Z1293 93),(R (R Z4861 u72 72) u106 106),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2049,(R Z5668 u120 120),Z2049,Z2049⟩,⟨(R Z2970 u60 60),(R Z6867 u44 44),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z555,Z4347,Z555,Z555⟩,⟨(R u29 Z1475 29),Z5148,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2319 109),(R Z5853 u120 120),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3319,(R Z7208 u44 44),Z3319,Z3319⟩⟩,⟨⟨Z883,(R Z4531 u96 96),Z883,Z883⟩,⟨Z1723,(R Z5293 u106 106),Z1723,Z1723⟩,⟨(R u113 Z2509 113),Z6352,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3572,Z7512,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3832,Z7770,(R u1 Z102 1)⟩,⟨Z1125,(R Z4778 u72 72),Z1125,Z1125⟩,⟨Z1943,Z5554,Z1943,Z1943⟩,⟨(R u62 Z2742 62),(R Z6640 u44 44),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨(R u103 Z344 103),(R Z4147 u96 96),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1348,(R Z4893 u72 72),Z1348,Z1348⟩,⟨Z2144,(R (R Z5710 u96 96) u106 106),Z2144,Z2144⟩,⟨(R u124 Z3032 124),Z6955,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),Z4399,(R (R (R u12 Z588 12) u16 16) u44 44),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨(R u93 Z1499 93),(R Z5183 u120 120),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2336 45),Z5996,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3375,(R Z7273 u44 44),Z3375,Z3375⟩⟩,⟨⟨Z936,Z4568,Z936,Z936⟩,⟨Z1765,Z5433,Z1765,Z1765⟩,⟨(R u49 Z2526 49),Z6408,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3632,(R Z7539 u44 44),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3691,(R (R Z7636 u24 24) u44 44),(R u1 Z18 1)⟩,⟨(R u84 Z1021 84),(R Z4655 u106 106),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1825,(R Z5469 u120 120),Z1825,Z1825⟩,⟨(R u49 Z2579 49),(R Z6484 u24 24),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3879,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R Z1172 u24 24),(R Z4821 u72 72),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1974,(R Z5602 u96 96),Z1974,Z1974⟩,⟨Z2809,(R Z6794 u24 24),Z2809,Z2809⟩⟩,⟨⟨(R u65 Z447 65),Z4202,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1385,Z5103,Z1385,Z1385⟩,⟨Z2229,(R Z5754 u106 106),Z2229,Z2229⟩,⟨(R u124 Z3094 124),Z7082,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u80 Z713 80),Z4466,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨(R u29 Z1564 29),Z5242,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6140,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3455,(R (R Z7336 u24 24) u44 44),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z35,Z3758,(R Z7674 u24 24),Z35⟩,⟨(R u84 Z1037 84),(R Z4695 u120 120),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1857,(R Z5510 u96 96),Z1857,Z1857⟩,⟨(R u113 Z2617 113),(R Z6542 u44 44),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z267,(R (R Z4005 u72 72) u96 96),Z267,Z267⟩,⟨Z1197,(R Z4843 u72 72),Z1197,Z1197⟩,⟨(R u103 Z2027 103),(R Z5639 u120 120),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R (R Z2866 u24 24) u64 64),Z6842,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4315,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u12 Z1425 12),Z5128,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u45 Z2299 45),(R Z5801 u106 106),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7153 u44 44),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),Z4510,(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5268,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u128 (R u80 Z2480 80) 128),Z6240,(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩,⟨Z3500,(R Z7494 u44 44),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3799,Z7723,(R u65 Z68 65)⟩,⟨Z1091,(R Z4762 u72 72),Z1091,Z1091⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z5535 u96 96) u106 106),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u49 Z2693 49),(R Z6602 u44 44),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z300,(R (R Z4035 u72 72) u120 120),Z300,Z300⟩,⟨Z1316,(R Z4867 u72 72),Z1316,Z1316⟩,⟨(R u103 Z2057 103),Z5675,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2999,(R Z6905 u24 24),Z2999,Z2999⟩⟩,⟨⟨(R Z559 u76 76),(R Z4356 u120 120),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1486 93),(R Z5153 u120 120),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2323 109),Z5938,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3327,(R Z7233 u24 24),Z3327,Z3327⟩⟩,⟨⟨Z908,(R Z4536 u96 96),Z908,Z908⟩,⟨Z1735,Z5302,Z1735,Z1735⟩,⟨(R u113 Z2513 113),Z6360,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3589,Z7516,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3850,(R Z7779 u44 44),(R u65 Z116 65)⟩,⟨Z1134,(R Z4799 u72 72),Z1134,Z1134⟩,⟨Z1948,(R Z5567 u106 106),Z1948,Z1948⟩,⟨(R u62 Z2749 62),Z6666,(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨Z354,Z4152,Z354,Z354⟩,⟨Z1355,Z5058,Z1355,Z1355⟩,⟨(R Z2159 u44 44),(R Z5716 u96 96),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3037,(R Z6974 u24 24),Z3037,Z3037⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4422,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1503 29),Z5212,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2357 109),(R Z6004 u44 44),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3385,(R Z7308 u24 24),Z3385,Z3385⟩⟩,⟨⟨(R Z959 u20 20),(R Z4576 u120 120),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R Z1788 u39 39),(R Z5439 u120 120),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2531 49),(R Z6424 u44 44),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3642,Z7543,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3710,(R (R Z7645 u24 24) u44 44),(R u65 Z22 65)⟩,⟨(R u84 Z1025 84),(R (R Z4660 u106 106) u120 120),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1834,Z5476,Z1834,Z1834⟩,⟨(R u49 Z2589 49),Z6504,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3883,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1181,(R (R Z4827 u72 72) u96 96),Z1181,Z1181⟩,⟨(R u103 Z2008 103),Z5608,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u103 Z2830 103),(R Z6811 u44 44),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u12 Z460 12),(R Z4211 u96 96),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1403,Z5109,Z1403,Z1403⟩,⟨Z2236,(R Z5769 u106 106),Z2236,Z2236⟩,⟨(R u124 Z3102 124),Z7086,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R Z745 u16 16),Z4476,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1568 29),Z5248,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R Z2456 u44 44) u64 64),Z6180,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3462,(R Z7355 u44 44),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3762,Z7689,(R u1 Z39 1)⟩,⟨(R u84 Z1041 84),Z4708,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1862,Z5516,Z1862,Z1862⟩,⟨(R Z2651 u20 20),Z6556,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z281,(R Z4012 u72 72),Z281,Z281⟩,⟨(R u84 Z1228 84),(R (R Z4849 u72 72) u96 96),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z2041,(R Z5653 u96 96),Z2041,Z2041⟩,⟨(R u113 Z2934 113),Z6850,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u12 Z516 12),(R Z4327 u96 96),(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u124 (R u84 Z1448 84) 124),Z5137,(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R u45 Z2305 45),(R Z5807 u120 120),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u128 Z3243 128),(R Z7181 u44 44),(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4518 u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5273 u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2492 49),Z6256,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3506,(R Z7503 u24 24),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z88,Z3820,(R Z7741 u44 44),Z88⟩,⟨Z1105,(R Z4769 u72 72),Z1105,Z1105⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5541 u96 96),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2713 113),Z6616,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z308,Z4123,Z308,Z308⟩,⟨Z1327,(R (R Z4872 u72 72) u120 120),Z1327,Z1327⟩,⟨(R (R Z2082 u72 72) u120 120),(R (R Z5689 u106 106) u120 120),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R Z3020 u60 60),Z6946,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R Z563 u76 76),Z4375,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1490 93),(R Z5161 u120 120),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2328 109),Z5968,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3335,Z7245,Z3335,Z3335⟩⟩,⟨⟨(R u84 Z923 84),(R Z4550 u96 96),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1751,Z5419,Z1751,Z1751⟩,⟨(R u113 Z2517 113),Z6372,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3613,Z7523,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3855,(R Z7799 u44 44),(R u65 Z126 65)⟩,⟨Z1140,(R Z4804 u72 72),Z1140,Z1140⟩,⟨Z1956,Z5576,Z1956,Z1956⟩,⟨Z2770,Z6704,Z2770,Z2770⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z4163 u106 106),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1359,Z5088,Z1359,Z1359⟩,⟨Z2209,(R (R Z5721 u96 96) u120 120),Z2209,Z2209⟩,⟨Z3044,(R Z6994 u44 44),Z3044,Z3044⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4429,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u62 (R u29 Z1507 29) 62),(R Z5218 u120 120),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u45 Z2385 45),Z6020,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3394,Z7312,Z3394,Z3394⟩⟩,⟨⟨(R u84 Z968 84),(R Z4595 u106 106),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u103 Z1797 103),Z5449,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2552 113),Z6440,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3651,(R Z7550 u44 44),Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3668,Z7580,(R u1 Z5 1)⟩,⟨Z980,Z4604,Z980,Z980⟩,⟨(R u103 Z1809 103),(R Z5458 u96 96),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2557 113),(R Z6460 u24 24),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z141,Z3868,(R Z7821 u44 44),Z141⟩,⟨Z1146,(R Z4812 u72 72),Z1146,Z1146⟩,⟨Z1963,Z5588,Z1963,Z1963⟩,⟨(R Z2785 u126 126),Z6756,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z406,(R Z4174 u120 120),Z406,Z406⟩,⟨Z1370,Z5093,Z1370,Z1370⟩,⟨Z2217,(R (R Z5737 u96 96) u106 106),Z2217,Z2217⟩,⟨(R u128 (R u124 Z3084 124) 128),(R Z7016 u44 44),(R u128 (R u124 Z3084 124) 128),(R u128 (R u124 Z3084 124) 128)⟩⟩,⟨⟨(R Z694 u16 16),(R Z4443 u106 106),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1532 93),Z5229,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2409 109),Z6060,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3412,Z7317,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3722,(R Z7662 u24 24),(R u65 Z27 65)⟩,⟨(R u84 Z1030 84),(R Z4677 u120 120),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1847,(R Z5493 u106 106),Z1847,Z1847⟩,⟨(R u113 Z2604 113),Z6524,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z244,(R Z3979 u72 72),Z244,Z244⟩,⟨Z1187,(R Z4833 u72 72),Z1187,Z1187⟩,⟨(R u103 Z2016 103),(R Z5618 u106 106),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2841,Z6830,Z2841,Z2841⟩⟩,⟨⟨Z478,(R Z4226 u106 106),Z478,Z478⟩,⟨Z1410,Z5117,Z1410,Z1410⟩,⟨Z2241,Z5778,Z2241,Z2241⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),Z7092,(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u80 Z756 80),Z4490,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1593 93),(R Z5258 u96 96),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),Z6200,(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨Z3488,(R Z7377 u44 44),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3769,(R Z7705 u44 44),(R u1 Z44 1)⟩,⟨(R u29 Z1057 29),(R Z4754 u72 72),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1868,Z5523,Z1868,Z1868⟩,⟨(R u124 (R u84 Z2663 84) 124),(R Z6574 u44 44),(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨Z292,(R (R Z4024 u72 72) u106 106),Z292,Z292⟩,⟨(R u93 Z1286 93),(R (R (R Z4855 u72 72) u96 96) u120 120),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2046,(R Z5662 u96 96),Z2046,Z2046⟩,⟨(R u62 Z2953 62),(R Z6863 u44 44),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z550,Z4336,Z550,Z550⟩,⟨(R u29 Z1471 29),(R Z5143 u96 96),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2315 109),(R (R Z5843 u106 106) u120 120),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u128 (R u124 Z3296 124) 128),Z7205,(R u128 (R u124 Z3296 124) 128),(R u128 (R u124 Z3296 124) 128)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4528 u96 96) u106 106),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5281 u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2506 113),Z6280,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3540,(R Z7508 u24 24),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3828,(R Z7751 u44 44),(R u1 Z99 1)⟩,⟨(R Z1119 u24 24),(R Z4774 u72 72),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1936,Z5550,Z1936,Z1936⟩,⟨Z2734,(R Z6632 u44 44),Z2734,Z2734⟩⟩,⟨⟨(R u103 Z341 103),Z4142,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1341,(R (R Z4888 u72 72) u106 106),Z1341,Z1341⟩,⟨(R u109 Z2122 109),Z5701,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z3029 124),Z6951,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u12 Z579 12),Z4388,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u93 Z1496 93),(R Z5177 u106 106),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2333 45),Z5989,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3357,Z7266,Z3357,Z3357⟩⟩,⟨⟨Z928,(R Z4563 u106 106),Z928,Z928⟩,⟨Z1761,(R Z5427 u120 120),Z1761,Z1761⟩,⟨(R u49 Z2523 49),Z6392,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3618,Z7531,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3677,(R Z7605 u44 44),(R u1 Z12 1)⟩,⟨(R u84 Z1018 84),Z4619,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1821,Z5464,Z1821,Z1821⟩,⟨(R u49 Z2576 49),(R Z6472 u24 24),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z164 u20 20),Z3876,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1167,(R Z4817 u72 72),Z1167,Z1167⟩,⟨Z1971,Z5597,Z1971,Z1971⟩,⟨Z2794,Z6770,Z2794,Z2794⟩⟩,⟨⟨(R u65 Z440 65),Z4187,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1381,(R Z5098 u120 120),Z1381,Z1381⟩,⟨Z2223,(R (R Z5743 u96 96) u120 120),Z2223,Z2223⟩,⟨(R u128 (R u124 Z3089 124) 128),Z7054,(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨(R u80 Z710 80),Z4452,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u29 Z1555 29),(R Z5236 u96 96),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6120,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3451,Z7324,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3737,(R (R Z7670 u24 24) u44 44),(R u65 Z31 65)⟩,⟨(R u84 Z1034 84),Z4691,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1853,Z5502,Z1853,Z1853⟩,⟨(R u113 Z2614 113),Z6538,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z261,(R Z3998 u72 72),Z261,Z261⟩,⟨Z1193,(R Z4839 u72 72),Z1193,Z1193⟩,⟨(R u103 Z2024 103),(R Z5633 u106 106),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R Z2861 u64 64),Z6839,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R Z506 u76 76),(R Z4239 u120 120),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1414,(R Z5123 u120 120),Z1414,Z1414⟩,⟨(R u124 Z2285 124),(R Z5796 u106 106),(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u62 (R Z3183 u61 61) 62),(R (R Z7111 u24 24) u44 44),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨Z776,(R Z4498 u120 120),Z776,Z776⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z5263 u96 96),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u80 Z2476 80),Z6220,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3495,Z7491,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3793,(R Z7716 u44 44),(R u65 Z64 65)⟩,⟨(R u93 Z1082 93),(R Z4758 u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u45 Z1879 45),Z5531,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u124 (R u84 Z2674 84) 124),Z6588,(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨(R Z296 u72 72),(R Z4030 u72 72),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u93 Z1299 93),(R Z4862 u72 72),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2050,Z5671,Z2050,Z2050⟩,⟨(R u124 Z2976 124),Z6869,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z556,Z4350,Z556,Z556⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5150 u106 106),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2320 109),(R Z5859 u120 120),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3320,Z7209,Z3320,Z3320⟩⟩,⟨⟨(R Z904 u20 20),(R Z4532 u96 96),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1724,(R (R Z5294 u106 106) u120 120),Z1724,Z1724⟩,⟨(R u113 Z2510 113),(R Z6353 u24 24),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3575,Z7513,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3843,Z7771,(R u1 Z103 1)⟩,⟨Z1128,(R Z4779 u72 72),Z1128,Z1128⟩,⟨Z1945,(R Z5555 u120 120),Z1945,Z1945⟩,⟨(R u62 Z2743 62),(R Z6644 u44 44),(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨(R u103 Z345 103),(R Z4148 u96 96),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1350,(R (R Z4894 u72 72) u120 120),Z1350,Z1350⟩,⟨Z2156,(R Z5711 u96 96),Z2156,Z2156⟩,⟨(R u124 Z3033 124),Z6957,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),Z4404,(R (R (R u12 Z590 12) u16 16) u44 44),(R (R (R u12 Z590 12) u16 16) u44 44)⟩,⟨Z1500,Z5186,Z1500,Z1500⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6000,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3380,(R Z7275 u44 44),Z3380,Z3380⟩⟩,⟨⟨Z953,Z4570,Z953,Z953⟩,⟨Z1773,Z5434,Z1773,Z1773⟩,⟨(R u49 Z2527 49),Z6412,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3633,Z7540,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3694,(R Z7637 u24 24),(R u65 Z19 65)⟩,⟨(R u84 Z1022 84),(R Z4656 u106 106),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1828,Z5472,Z1828,Z1828⟩,⟨(R u49 Z2586 49),(R Z6488 u24 24),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z194,Z3880,Z194,Z194⟩,⟨(R Z1173 u24 24),(R (R Z4822 u72 72) u120 120),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1975,(R Z5603 u96 96),Z1975,Z1975⟩,⟨(R Z2810 u39 39),Z6798,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u65 Z452 65),Z4206,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1392,(R Z5104 u96 96),Z1392,Z1392⟩,⟨Z2230,Z5756,Z2230,Z2230⟩,⟨(R u128 (R u124 Z3095 124) 128),(R Z7083 u24 24),(R u128 (R u124 Z3095 124) 128),(R u128 (R u124 Z3095 124) 128)⟩⟩,⟨⟨Z715,Z4467,Z715,Z715⟩,⟨(R u29 Z1565 29),(R Z5243 u120 120),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z6144 u44 44),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3456,Z7345,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3759,(R Z7678 u24 24),(R u1 Z36 1)⟩,⟨(R u84 Z1038 84),(R Z4696 u120 120),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1858,Z5512,Z1858,Z1858⟩,⟨Z2626,(R Z6544 u44 44),Z2626,Z2626⟩⟩,⟨⟨Z268,(R (R Z4006 u72 72) u96 96),Z268,Z268⟩,⟨Z1198,(R Z4844 u72 72),Z1198,Z1198⟩,⟨(R u103 Z2028 103),Z5642,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u49 Z2895 49),Z6843,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z510 u106 106),Z4318,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R (R Z1435 u20 20) u60 60),Z5129,(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨(R u45 Z2301 45),Z5802,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7155 u44 44),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R (R u80 (R Z826 u76 76) 80) u96 96),Z4511,(R (R u80 (R Z826 u76 76) 80) u96 96),(R (R u80 (R Z826 u76 76) 80) u96 96)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R Z5270 u106 106),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u128 (R u80 Z2481 80) 128),Z6244,(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩,⟨Z3501,Z7495,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3800,Z7733,(R u65 Z69 65)⟩,⟨Z1095,(R Z4763 u72 72),Z1095,Z1095⟩,⟨(R u109 Z1905 109),(R Z5536 u96 96),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2694 49),(R Z6604 u44 44),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z302,(R (R Z4036 u72 72) u120 120),Z302,Z302⟩,⟨Z1321,(R (R Z4869 u72 72) u106 106),Z1321,Z1321⟩,⟨(R u103 Z2058 103),(R Z5676 u120 120),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z3012,Z6909,Z3012,Z3012⟩⟩,⟨⟨(R Z560 u76 76),Z4366,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1487 93),Z5156,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2324 109),Z5942,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3328,(R Z7235 u24 24),Z3328,Z3328⟩⟩,⟨⟨(R u84 Z920 84),(R (R Z4538 u96 96) u120 120),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1736,Z5306,Z1736,Z1736⟩,⟨(R u113 Z2514 113),Z6366,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3591,Z7517,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3852,(R Z7780 u44 44),(R u65 Z117 65)⟩,⟨Z1135,(R Z4800 u72 72),Z1135,Z1135⟩,⟨Z1950,(R (R Z5568 u106 106) u120 120),Z1950,Z1950⟩,⟨Z2750,Z6668,Z2750,Z2750⟩⟩,⟨⟨Z357,Z4154,Z357,Z357⟩,⟨Z1356,(R Z5062 u96 96),Z1356,Z1356⟩,⟨Z2161,(R (R Z5718 u96 96) u106 106),Z2161,Z2161⟩,⟨Z3038,(R (R Z6975 u24 24) u44 44),Z3038,Z3038⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4425 u96 96),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5213,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u109 Z2359 109),Z6008,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3390,Z7309,Z3390,Z3390⟩⟩,⟨⟨(R Z960 u20 20),Z4587,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1789,(R Z5443 u96 96),Z1789,Z1789⟩,⟨(R u49 Z2532 49),Z6428,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3644,Z7544,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3715,(R (R Z7653 u24 24) u44 44),(R u65 Z23 65)⟩,⟨(R u84 Z1026 84),(R Z4670 u106 106),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1837,(R Z5477 u120 120),Z1837,Z1837⟩,⟨(R u49 Z2590 49),(R Z6508 u44 44),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3885,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1182,(R Z4828 u72 72),Z1182,Z1182⟩,⟨(R u103 Z2009 103),(R Z5610 u106 106),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2831,(R Z6818 u24 24),Z2831,Z2831⟩⟩,⟨⟨(R u12 Z463 12),Z4215,(R u12 Z463 12),(R u12 Z463 12)⟩,⟨Z1406,Z5110,Z1406,Z1406⟩,⟨Z2237,(R (R Z5770 u106 106) u120 120),Z2237,Z2237⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7087,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z746 u16 16),Z4478,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1569 29),Z5249,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R (R Z2457 u16 16) u44 44),Z6184,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3463,(R Z7363 u44 44),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3763,(R Z7690 u44 44),(R u1 Z40 1)⟩,⟨Z1042,(R Z4718 u120 120),Z1042,Z1042⟩,⟨Z1864,(R Z5517 u120 120),Z1864,Z1864⟩,⟨(R (R Z2652 u20 20) u60 60),Z6560,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z282,(R Z4015 u72 72),Z282,Z282⟩,⟨(R (R (R Z1251 u72 72) u96 96) u120 120),(R (R Z4850 u72 72) u96 96),(R (R (R Z1251 u72 72) u96 96) u120 120),(R (R (R Z1251 u72 72) u96 96) u120 120)⟩,⟨Z2042,(R Z5654 u96 96),Z2042,Z2042⟩,⟨(R u113 Z2939 113),(R Z6856 u44 44),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u12 Z518 12),Z4329,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u124 (R u84 Z1454 84) 124),(R Z5138 u96 96),(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R u45 Z2306 45),(R Z5813 u120 120),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u128 Z3244 128),Z7185,(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4519 u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5276,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2493 49),Z6260,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3527,(R Z7504 u24 24),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3821,Z7742,(R u1 Z89 1)⟩,⟨Z1114,(R Z4770 u72 72),Z1114,Z1114⟩,⟨(R u109 Z1917 109),Z5542,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2714 113),Z6620,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z322 u39 39),Z4130,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1328,(R Z4875 u72 72),Z1328,Z1328⟩,⟨Z2083,(R Z5692 u106 106),Z2083,Z2083⟩,⟨(R Z3021 u60 60),(R Z6947 u24 24),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z564,(R Z4378 u96 96),Z564,Z564⟩,⟨(R u93 Z1492 93),Z5164,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2329,Z5976,Z2329,Z2329⟩,⟨Z3337,Z7249,Z3337,Z3337⟩⟩,⟨⟨(R u84 Z924 84),(R Z4551 u96 96),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1754,(R Z5420 u96 96),Z1754,Z1754⟩,⟨(R u113 Z2518 113),(R Z6376 u44 44),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3614,(R Z7524 u44 44),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3856,(R Z7800 u44 44),(R u65 Z127 65)⟩,⟨Z1142,(R (R Z4806 u72 72) u106 106),Z1142,Z1142⟩,⟨Z1957,(R Z5577 u120 120),Z1957,Z1957⟩,⟨Z2779,(R Z6719 u24 24),Z2779,Z2779⟩⟩,⟨⟨(R Z375 u16 16),Z4165,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1360,Z5089,Z1360,Z1360⟩,⟨(R Z2210 u44 44),(R Z5724 u96 96),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3051,(R Z7002 u44 44),Z3051,Z3051⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4431,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1508 29),(R Z5224 u96 96),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2386 45),Z6022,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3395,(R Z7313 u44 44),Z3395,Z3395⟩⟩,⟨⟨(R u84 Z969 84),(R Z4596 u106 106),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u103 Z1798 103),(R Z5450 u120 120),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2553 113),Z6444,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3652,Z7553,Z3652,Z3652⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3671,(R Z7590 u44 44),(R u1 Z7 1)⟩,⟨Z988,(R Z4606 u120 120),Z988,Z988⟩,⟨Z1815,(R Z5459 u96 96),Z1815,Z1815⟩,⟨(R u113 Z2558 113),(R Z6464 u24 24),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u12 Z146 12),Z3873,(R u12 Z146 12),(R u12 Z146 12)⟩,⟨Z1147,(R Z4813 u72 72),Z1147,Z1147⟩,⟨Z1967,Z5589,Z1967,Z1967⟩,⟨(R (R Z2786 u120 120) u126 126),(R Z6757 u44 44),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4175 u120 120),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1375,(R Z5095 u106 106),Z1375,Z1375⟩,⟨Z2219,(R Z5738 u96 96),Z2219,Z2219⟩,⟨(R u128 (R u124 Z3085 124) 128),(R Z7017 u44 44),(R u128 (R u124 Z3085 124) 128),(R u128 (R u124 Z3085 124) 128)⟩⟩,⟨⟨(R Z695 u16 16),Z4446,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1534 93),Z5230,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6068,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3417,Z7318,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3724,(R Z7663 u24 24),(R u65 Z28 65)⟩,⟨(R u84 Z1031 84),(R Z4679 u120 120),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1848,(R Z5495 u120 120),Z1848,Z1848⟩,⟨(R u113 Z2605 113),Z6528,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z247,(R Z3983 u72 72),Z247,Z247⟩,⟨Z1190,(R (R Z4834 u72 72) u120 120),Z1190,Z1190⟩,⟨(R u103 Z2019 103),Z5620,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2843,Z6831,Z2843,Z2843⟩⟩,⟨⟨Z484,(R Z4227 u106 106),Z484,Z484⟩,⟨Z1411,Z5118,Z1411,Z1411⟩,⟨Z2273,(R Z5779 u120 120),Z2273,Z2273⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),Z7093,(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u80 Z757 80),Z4494,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1594 93),(R Z5259 u96 96),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u80 Z2468 80),(R Z6208 u44 44),(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3489,Z7383,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3771,Z7706,(R u1 Z45 1)⟩,⟨(R u93 Z1070 93),(R Z4755 u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1869,Z5526,Z1869,Z1869⟩,⟨(R u124 Z2668 124),(R Z6576 u44 44),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z293,(R Z4025 u72 72),Z293,Z293⟩,⟨(R u93 Z1287 93),(R (R Z4858 u72 72) u96 96),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2047,Z5663,Z2047,Z2047⟩,⟨(R u62 Z2964 62),(R Z6864 u44 44),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z551,(R Z4342 u106 106),Z551,Z551⟩,⟨(R u29 Z1473 29),(R (R Z5144 u96 96) u120 120),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2316 109),(R Z5846 u106 106),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u128 (R (R (R Z3314 u96 96) u120 120) u126 126) 128),Z7206,(R u128 (R (R (R Z3314 u96 96) u120 120) u126 126) 128),(R u128 (R (R (R Z3314 u96 96) u120 120) u126 126) 128)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4529 u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5284,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2507 113),Z6284,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3564,(R Z7509 u24 24),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3829,(R Z7752 u44 44),(R u1 Z100 1)⟩,⟨(R Z1121 u24 24),(R Z4775 u72 72),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1937,(R Z5552 u106 106),Z1937,Z1937⟩,⟨(R u62 Z2736 62),(R Z6633 u44 44),(R u62 Z2736 62),(R u62 Z2736 62)⟩⟩,⟨⟨(R u103 Z342 103),Z4144,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1345,(R Z4889 u72 72),Z1345,Z1345⟩,⟨(R u109 Z2128 109),(R Z5704 u120 120),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u124 Z3030 124),(R Z6952 u44 44),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R Z4394 u106 106),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u93 Z1497 93),(R Z5179 u120 120),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2334 45),Z5992,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3359,Z7267,Z3359,Z3359⟩⟩,⟨⟨Z929,(R Z4564 u106 106),Z929,Z929⟩,⟨(R Z1762 u106 106),Z5430,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2524 49),Z6396,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3619,(R Z7532 u44 44),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3689,(R Z7634 u24 24),(R u1 Z14 1)⟩,⟨(R u84 Z1019 84),(R Z4652 u106 106),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1822,(R Z5466 u106 106),Z1822,Z1822⟩,⟨(R u49 Z2577 49),(R Z6476 u24 24),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u84 Z177 84),Z3877,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R Z1170 u24 24),(R (R Z4819 u72 72) u106 106),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1972,(R Z5598 u96 96),Z1972,Z1972⟩,⟨Z2796,Z6771,Z2796,Z2796⟩⟩,⟨⟨(R u65 Z441 65),Z4188,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1383,Z5101,Z1383,Z1383⟩,⟨Z2224,(R Z5746 u96 96),Z2224,Z2224⟩,⟨(R u128 (R u124 Z3090 124) 128),Z7060,(R u128 (R u124 Z3090 124) 128),(R u128 (R u124 Z3090 124) 128)⟩⟩,⟨⟨(R u80 Z711 80),(R Z4454 u120 120),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u29 Z1556 29),Z5237,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2420 109),(R Z6124 u24 24),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3452,(R Z7332 u24 24),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3741,(R (R Z7671 u24 24) u44 44),(R u65 Z32 65)⟩,⟨(R u84 Z1035 84),Z4692,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1854,(R Z5505 u120 120),Z1854,Z1854⟩,⟨(R u113 Z2615 113),Z6540,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z262,(R Z4002 u72 72),Z262,Z262⟩,⟨Z1195,(R Z4840 u72 72),Z1195,Z1195⟩,⟨(R u103 Z2025 103),(R (R Z5634 u106 106) u120 120),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R (R Z2864 u24 24) u64 64),Z6840,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4250,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u12 Z1416 12),Z5126,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R (R Z2290 u76 76) u106 106),(R Z5797 u106 106),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨Z3211,(R Z7138 u44 44),Z3211,Z3211⟩⟩,⟨⟨(R u80 Z807 80),(R Z4499 u120 120),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5264 u96 96) u120 120),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u128 (R u80 Z2477 80) 128),Z6224,(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,⟨Z3496,Z7492,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3794,Z7718,(R u65 Z65 65)⟩,⟨(R u93 Z1083 93),(R Z4759 u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u45 Z1880 45),(R Z5532 u96 96),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u49 Z2682 49),Z6596,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z297 u72 72),(R Z4031 u72 72),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1304,(R Z4863 u72 72),Z1304,Z1304⟩,⟨(R Z2051 u39 39),(R Z5673 u106 106),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R u124 Z2987 124),Z6887,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z557,(R Z4354 u120 120),Z557,Z557⟩,⟨(R u93 Z1484 93),Z5151,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2321 109),Z5874,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3325,(R (R Z7231 u24 24) u44 44),Z3325,Z3325⟩⟩,⟨⟨(R Z906 u20 20),(R Z4534 u96 96),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1729,(R Z5297 u106 106),Z1729,Z1729⟩,⟨(R u113 Z2511 113),(R Z6354 u24 24),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3578,Z7514,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3847,(R Z7776 u44 44),(R u1 Z104 1)⟩,⟨Z1131,(R (R Z4780 u72 72) u120 120),Z1131,Z1131⟩,⟨Z1946,Z5558,Z1946,Z1946⟩,⟨(R u62 Z2745 62),(R Z6648 u44 44),(R u62 Z2745 62),(R u62 Z2745 62)⟩⟩,⟨⟨(R u103 Z346 103),Z4149,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1353,(R Z4897 u72 72),Z1353,Z1353⟩,⟨(R Z2157 u44 44),(R Z5712 u96 96),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u124 Z3034 124),(R Z6964 u44 44),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),(R Z4407 u120 120),(R (R (R u12 Z591 12) u16 16) u44 44),(R (R (R u12 Z591 12) u16 16) u44 44)⟩,⟨(R u29 Z1501 29),(R Z5189 u120 120),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2338 45),(R Z6001 u44 44),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3382,Z7278,Z3382,Z3382⟩⟩,⟨⟨Z954,Z4572,Z954,Z954⟩,⟨Z1774,(R Z5436 u106 106),Z1774,Z1774⟩,⟨(R u49 Z2529 49),Z6416,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3635,Z7541,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3707,(R Z7638 u24 24),(R u65 Z20 65)⟩,⟨(R u84 Z1023 84),(R (R Z4658 u106 106) u120 120),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1830,(R Z5474 u106 106),Z1830,Z1830⟩,⟨(R u49 Z2587 49),Z6496,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3881,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1175,(R Z4825 u72 72),Z1175,Z1175⟩,⟨Z1976,(R (R Z5604 u96 96) u120 120),Z1976,Z1976⟩,⟨(R u103 Z2827 103),(R Z6799 u44 44),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z455,(R Z4209 u96 96),Z455,Z455⟩,⟨Z1394,Z5105,Z1394,Z1394⟩,⟨Z2232,(R Z5757 u120 120),Z2232,Z2232⟩,⟨(R u128 (R u124 Z3096 124) 128),Z7084,(R u128 (R u124 Z3096 124) 128),(R u128 (R u124 Z3096 124) 128)⟩⟩,⟨⟨Z722,(R Z4470 u96 96),Z722,Z722⟩,⟨(R u29 Z1566 29),Z5246,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2424 109),Z6148,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3458,(R Z7346 u44 44),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3760,(R Z7679 u24 24),(R u1 Z37 1)⟩,⟨(R u84 Z1039 84),Z4706,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1859,(R Z5514 u106 106),Z1859,Z1859⟩,⟨Z2628,Z6548,Z2628,Z2628⟩⟩,⟨⟨Z269,(R (R Z4007 u72 72) u96 96),Z269,Z269⟩,⟨Z1199,(R (R Z4845 u72 72) u120 120),Z1199,Z1199⟩,⟨(R u103 Z2029 103),(R Z5643 u120 120),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u113 Z2927 113),Z6848,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4322,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R u84 Z1441 84),(R Z5131 u106 106),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u45 Z2302 45),(R Z5803 u120 120),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R Z3237 u61 61),(R Z7156 u44 44),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R (R u80 (R (R Z828 u72 72) u76 76) 80) u96 96),(R Z4515 u96 96),(R (R u80 (R (R Z828 u72 72) u76 76) 80) u96 96),(R (R u80 (R (R Z828 u72 72) u76 76) 80) u96 96)⟩,⟨Z1659,Z5271,Z1659,Z1659⟩,⟨(R u49 Z2490 49),(R Z6248 u24 24),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3503,(R Z7501 u24 24),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3801,(R Z7734 u44 44),(R u65 Z70 65)⟩,⟨Z1101,(R (R Z4764 u72 72) u120 120),Z1101,Z1101⟩,⟨(R u109 Z1906 109),(R Z5537 u96 96),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2705 u61 61),Z6608,(R Z2705 u61 61),(R Z2705 u61 61)⟩⟩,⟨⟨Z303,(R Z4046 u72 72),Z303,Z303⟩,⟨Z1322,(R Z4870 u72 72),Z1322,Z1322⟩,⟨(R u103 Z2061 103),Z5679,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z3018,Z6918,Z3018,Z3018⟩⟩,⟨⟨(R Z561 u76 76),Z4367,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1488 93),(R Z5158 u106 106),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2325 109),Z5956,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3331,Z7240,Z3331,Z3331⟩⟩,⟨⟨(R u84 Z921 84),(R (R Z4539 u96 96) u120 120),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1737,(R Z5309 u120 120),Z1737,Z1737⟩,⟨(R u113 Z2515 113),Z6368,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3594,Z7520,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3853,(R Z7797 u44 44),(R u65 Z118 65)⟩,⟨Z1137,(R Z4801 u72 72),Z1137,Z1137⟩,⟨Z1951,(R Z5571 u106 106),Z1951,Z1951⟩,⟨(R u62 Z2751 62),Z6680,(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨Z360,Z4155,Z360,Z360⟩,⟨Z1357,Z5063,Z1357,Z1357⟩,⟨Z2189,(R Z5719 u96 96),Z2189,Z2189⟩,⟨Z3042,(R Z6977 u24 24),Z3042,Z3042⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4426 u96 96),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1505 29),(R Z5215 u106 106),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2364 109),Z6012,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3392,Z7310,Z3392,Z3392⟩⟩,⟨⟨Z962,Z4588,Z962,Z962⟩,⟨(R Z1791 u39 39),Z5445,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2549 113),Z6432,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3645,(R Z7546 u44 44),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3716,(R Z7655 u24 24),(R u65 Z24 65)⟩,⟨(R u84 Z1027 84),(R Z4671 u106 106),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R Z1840 u44 44),Z5480,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u49 Z2591 49),Z6512,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3886,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1183,(R Z4829 u72 72),Z1183,Z1183⟩,⟨(R u103 Z2010 103),Z5612,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u103 Z2832 103),(R Z6821 u24 24),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u12 Z471 12),Z4216,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1407,(R Z5111 u120 120),Z1407,Z1407⟩,⟨Z2238,(R Z5773 u106 106),Z2238,Z2238⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7088 u44 44),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4486 u106 106),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1590 93),(R Z5251 u106 106),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R Z6188 u24 24),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨Z3464,(R Z7370 u44 44),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3764,Z7691,(R u1 Z41 1)⟩,⟨(R u29 Z1044 29),(R Z4719 u120 120),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1865,Z5520,Z1865,Z1865⟩,⟨(R (R Z2653 u20 20) u60 60),Z6564,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨Z283,(R Z4016 u72 72),Z283,Z283⟩,⟨Z1254,(R (R (R Z4852 u72 72) u96 96) u106 106),Z1254,Z1254⟩,⟨Z2043,(R (R Z5656 u96 96) u106 106),Z2043,Z2043⟩,⟨Z2942,Z6857,Z2942,Z2942⟩⟩,⟨⟨(R u12 Z519 12),Z4330,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u29 Z1468 29),(R Z5139 u96 96),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z5838 u106 106),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨(R u128 Z3245 128),Z7202,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4520 u96 96),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5278 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2497 49),(R Z6268 u44 44),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3528,(R (R Z7505 u24 24) u44 44),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3823,Z7743,(R u1 Z90 1)⟩,⟨(R Z1116 u24 24),(R Z4771 u72 72),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1924,Z5545,Z1924,Z1924⟩,⟨(R u113 Z2719 113),Z6622,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z323 u39 39),Z4131,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1330,(R (R Z4883 u72 72) u106 106),Z1330,Z1330⟩,⟨(R u45 Z2084 45),(R Z5694 u120 120),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z3023 u60 60),Z6948,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u12 Z567 12),(R Z4379 u96 96),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1493 93),(R Z5172 u106 106),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2330 45),Z5980,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3339,(R Z7250 u44 44),Z3339,Z3339⟩⟩,⟨⟨(R u84 Z925 84),(R Z4552 u96 96),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1757,Z5422,Z1757,Z1757⟩,⟨(R u113 Z2519 113),Z6378,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3615,Z7525,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3857,(R Z7801 u44 44),(R u65 Z128 65)⟩,⟨Z1143,(R Z4807 u72 72),Z1143,Z1143⟩,⟨Z1960,Z5580,Z1960,Z1960⟩,⟨(R (R Z2781 u120 120) u126 126),(R Z6724 u44 44),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4167,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1363,Z5090,Z1363,Z1363⟩,⟨(R Z2211 u44 44),(R (R Z5732 u96 96) u106 106),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u128 (R u124 Z3079 124) 128),Z7003,(R u128 (R u124 Z3079 124) 128),(R u128 (R u124 Z3079 124) 128)⟩⟩,⟨⟨Z671,Z4432,Z671,Z671⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5225,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u45 Z2394 45),Z6024,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3397,Z7314,Z3397,Z3397⟩⟩,⟨⟨(R u84 Z970 84),Z4599,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1799,(R Z5454 u96 96),Z1799,Z1799⟩,⟨(R u113 Z2554 113),(R Z6449 u24 24),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3654,Z7555,Z3654,Z3654⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3672,Z7597,(R u1 Z8 1)⟩,⟨(R u84 Z1016 84),(R Z4607 u120 120),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1818,(R (R Z5460 u96 96) u120 120),Z1818,Z1818⟩,⟨Z2574,(R (R Z6466 u24 24) u44 44),Z2574,Z2574⟩⟩,⟨⟨(R u12 Z152 12),Z3874,(R u12 Z152 12),(R u12 Z152 12)⟩,⟨Z1148,(R Z4814 u72 72),Z1148,Z1148⟩,⟨Z1968,Z5593,Z1968,Z1968⟩,⟨Z2787,Z6766,Z2787,Z2787⟩⟩,⟨⟨Z429,(R Z4176 u120 120),Z429,Z429⟩,⟨Z1378,Z5096,Z1378,Z1378⟩,⟨Z2220,(R (R Z5739 u96 96) u120 120),Z2220,Z2220⟩,⟨(R u124 Z3086 124),(R Z7020 u44 44),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u80 Z708 80),Z4450,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1553,Z5234,Z1553,Z1553⟩,⟨(R u109 Z2411 109),Z6080,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3434,Z7321,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3733,(R (R Z7667 u24 24) u44 44),(R u65 Z29 65)⟩,⟨(R u84 Z1032 84),(R Z4680 u120 120),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1849,Z5498,Z1849,Z1849⟩,⟨(R u113 Z2612 113),Z6533,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z251,(R Z3991 u72 72),Z251,Z251⟩,⟨Z1191,(R Z4837 u72 72),Z1191,Z1191⟩,⟨(R u103 Z2021 103),(R Z5621 u120 120),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2846,(R Z6832 u44 44),Z2846,Z2846⟩⟩,⟨⟨Z491,Z4231,Z491,Z491⟩,⟨Z1412,Z5121,Z1412,Z1412⟩,⟨(R u124 Z2274 124),Z5782,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),(R Z7107 u24 24),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u80 Z758 80),Z4496,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1595 93),(R (R Z5261 u96 96) u106 106),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u80 Z2470 80),Z6212,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3491,(R Z7489 u24 24),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3773,Z7707,(R u65 Z62 65)⟩,⟨(R u93 Z1076 93),(R Z4756 u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1870,Z5527,Z1870,Z1870⟩,⟨(R u124 (R u84 Z2669 84) 124),Z6580,(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨(R Z294 u72 72),(R Z4027 u72 72),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u93 Z1292 93),(R Z4859 u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2048,Z5667,Z2048,Z2048⟩,⟨(R u62 Z2965 62),(R Z6866 u44 44),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z554,(R Z4343 u106 106),Z554,Z554⟩,⟨(R u29 Z1474 29),(R Z5147 u96 96),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2318 109),(R (R Z5849 u106 106) u120 120),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3317,Z7207,Z3317,Z3317⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4530 u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1712,(R Z5292 u106 106),Z1712,Z1712⟩,⟨(R u113 Z2508 113),Z6288,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3566,(R Z7510 u24 24),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3830,(R Z7769 u44 44),(R u1 Z101 1)⟩,⟨Z1124,(R (R Z4777 u72 72) u106 106),Z1124,Z1124⟩,⟨Z1940,Z5553,Z1940,Z1940⟩,⟨Z2737,(R Z6636 u44 44),Z2737,Z2737⟩⟩,⟨⟨Z343,(R Z4146 u96 96),Z343,Z343⟩,⟨Z1347,(R (R Z4890 u72 72) u120 120),Z1347,Z1347⟩,⟨(R Z2133 u106 106),(R Z5708 u96 96),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u124 Z3031 124),Z6953,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),(R Z4396 u106 106),(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨(R u93 Z1498 93),Z5182,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z5993,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3372,(R Z7272 u44 44),Z3372,Z3372⟩⟩,⟨⟨Z934,Z4567,Z934,Z934⟩,⟨(R Z1763 u106 106),(R Z5432 u96 96),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2525 49),(R Z6404 u24 24),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3620,Z7533,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3690,(R Z7635 u24 24),(R u1 Z16 1)⟩,⟨(R u84 Z1020 84),(R Z4654 u106 106),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1824,Z5468,Z1824,Z1824⟩,⟨(R u49 Z2578 49),(R Z6480 u24 24),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u84 Z183 84),Z3878,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R Z1171 u24 24),(R Z4820 u72 72),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1973,(R Z5599 u96 96),Z1973,Z1973⟩,⟨Z2802,(R Z6772 u44 44),Z2802,Z2802⟩⟩,⟨⟨(R u65 Z446 65),Z4195,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1384,Z5102,Z1384,Z1384⟩,⟨Z2225,(R (R Z5749 u96 96) u120 120),Z2225,Z2225⟩,⟨(R u128 (R u124 Z3091 124) 128),(R Z7061 u44 44),(R u128 (R u124 Z3091 124) 128),(R u128 (R u124 Z3091 124) 128)⟩⟩,⟨⟨(R u80 Z712 80),(R Z4456 u120 120),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u29 Z1557 29),Z5238,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2421 109),Z6128,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3454,(R Z7335 u24 24),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3756,(R Z7673 u24 24),(R u65 Z34 65)⟩,⟨(R u84 Z1036 84),(R Z4694 u120 120),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1855,Z5509,Z1855,Z1855⟩,⟨(R u113 Z2616 113),(R Z6541 u44 44),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z263,(R Z4003 u72 72),Z263,Z263⟩,⟨Z1196,(R (R Z4842 u72 72) u106 106),Z1196,Z1196⟩,⟨(R u103 Z2026 103),Z5638,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z6841 u44 44),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4251,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R u12 Z1419 12),(R Z5127 u96 96),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u45 Z2297 45),(R (R Z5798 u106 106) u120 120),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7145 u44 44),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R (R u80 (R (R Z824 u72 72) u76 76) 80) u96 96),(R Z4500 u120 120),(R (R u80 (R (R Z824 u72 72) u76 76) 80) u96 96),(R (R u80 (R (R Z824 u72 72) u76 76) 80) u96 96)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z5267 u96 96),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u80 Z2479 80),Z6228,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3498,Z7493,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3797,Z7719,(R u65 Z66 65)⟩,⟨(R u93 Z1088 93),(R (R Z4761 u72 72) u106 106),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z1894 u39 39),(R Z5533 u96 96),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u49 Z2687 49),(R Z6601 u44 44),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R Z299 u72 72),(R Z4032 u72 72),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1307,(R (R Z4864 u72 72) u120 120),Z1307,Z1307⟩,⟨(R Z2052 u39 39),Z5674,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R (R Z2997 u106 106) u126 126),(R Z6889 u24 24),(R (R Z2997 u106 106) u126 126),(R (R Z2997 u106 106) u126 126)⟩⟩,⟨⟨Z558,(R Z4355 u120 120),Z558,Z558⟩,⟨(R u93 Z1485 93),Z5152,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2322 109),(R Z5926 u44 44),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3326,(R Z7232 u24 24),Z3326,Z3326⟩⟩,⟨⟨(R Z907 u20 20),(R Z4535 u96 96),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1730,(R Z5299 u120 120),Z1730,Z1730⟩,⟨(R u113 Z2512 113),(R Z6356 u24 24),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3585,(R Z7515 u44 44),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3848,(R Z7777 u44 44),(R u65 Z115 65)⟩,⟨Z1133,(R Z4783 u72 72),Z1133,Z1133⟩,⟨Z1947,(R Z5566 u106 106),Z1947,Z1947⟩,⟨(R u62 Z2748 62),Z6656,(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨(R Z347 u72 72),Z4151,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1354,(R (R Z4900 u72 72) u120 120),Z1354,Z1354⟩,⟨(R Z2158 u44 44),(R (R Z5713 u96 96) u120 120),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u124 Z3035 124),(R Z6971 u24 24),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4419,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1502 29),(R Z5211 u96 96),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u62 (R u45 Z2339 45) 62),(R Z6002 u44 44),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3384,Z7307,Z3384,Z3384⟩⟩,⟨⟨(R Z958 u20 20),(R Z4575 u120 120),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R Z1786 u39 39),Z5438,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2530 49),Z6420,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3639,Z7542,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3708,(R Z7641 u24 24),(R u65 Z21 65)⟩,⟨(R u84 Z1024 84),(R (R Z4659 u106 106) u120 120),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1831,Z5475,Z1831,Z1831⟩,⟨(R u49 Z2588 49),Z6500,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3882,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1180,(R Z4826 u72 72),Z1180,Z1180⟩,⟨(R u103 Z2004 103),(R Z5607 u96 96),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u103 Z2829 103),Z6809,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z459,(R Z4210 u96 96),Z459,Z459⟩,⟨Z1400,Z5106,Z1400,Z1400⟩,⟨Z2235,Z5760,Z2235,Z2235⟩,⟨(R u128 (R u124 Z3097 124) 128),Z7085,(R u128 (R u124 Z3097 124) 128),(R u128 (R u124 Z3097 124) 128)⟩⟩,⟨⟨Z724,(R Z4471 u96 96),Z724,Z724⟩,⟨(R u29 Z1567 29),(R Z5247 u96 96),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2435,Z6172,Z2435,Z2435⟩,⟨Z3460,Z7351,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3761,Z7688,(R u1 Z38 1)⟩,⟨(R u84 Z1040 84),Z4707,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1860,Z5515,Z1860,Z1860⟩,⟨(R (R Z2650 u20 20) u60 60),Z6552,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨Z272,(R Z4011 u72 72),Z272,Z272⟩,⟨Z1200,(R Z4848 u72 72),Z1200,Z1200⟩,⟨Z2030,(R Z5649 u120 120),Z2030,Z2030⟩,⟨(R u113 Z2933 113),(R Z6849 u44 44),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z512,(R Z4326 u96 96),Z512,Z512⟩,⟨(R u124 Z1443 124),(R Z5134 u120 120),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u45 Z2303 45),Z5806,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u128 Z3242 128),Z7180,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨(R (R u80 (R (R Z829 u72 72) u76 76) 80) u96 96),(R Z4516 u96 96),(R (R u80 (R (R Z829 u72 72) u76 76) 80) u96 96),(R (R u80 (R (R Z829 u72 72) u76 76) 80) u96 96)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5272,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2491 49),Z6252,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3505,(R Z7502 u24 24),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3818,Z7735,(R u65 Z71 65)⟩,⟨Z1102,(R Z4767 u72 72),Z1102,Z1102⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z5538 u96 96) u120 120),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2708 113),Z6612,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z305,(R Z4047 u72 72),Z305,Z305⟩,⟨Z1323,(R Z4871 u72 72),Z1323,Z1323⟩,⟨Z2067,(R Z5688 u106 106),Z2067,Z2067⟩,⟨Z3019,(R Z6925 u44 44),Z3019,Z3019⟩⟩,⟨⟨(R Z562 u76 76),Z4369,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1489 93),Z5159,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2326 109),Z5960,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3333,(R Z7241 u44 44),Z3333,Z3333⟩⟩,⟨⟨(R u84 Z922 84),(R (R Z4540 u96 96) u120 120),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1750,Z5418,Z1750,Z1750⟩,⟨(R u113 Z2516 113),Z6370,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3596,Z7522,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3854,(R Z7798 u44 44),(R u65 Z125 65)⟩,⟨Z1139,(R (R Z4802 u72 72) u96 96),Z1139,Z1139⟩,⟨Z1953,(R Z5573 u120 120),Z1953,Z1953⟩,⟨(R u62 Z2754 62),Z6692,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z366,(R Z4162 u106 106),Z366,Z366⟩,⟨Z1358,(R Z5066 u106 106),Z1358,Z1358⟩,⟨Z2206,(R Z5720 u96 96),Z2206,Z2206⟩,⟨Z3043,(R Z6979 u24 24),Z3043,Z3043⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4427 u96 96),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1506 29),Z5216,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2383 45),Z6016,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3393,Z7311,Z3393,Z3393⟩⟩,⟨⟨(R u84 Z967 84),(R Z4594 u106 106),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u103 Z1796 103),Z5448,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2551 113),Z6436,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3649,(R Z7547 u44 44),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3718,(R (R Z7660 u24 24) u44 44),(R u65 Z25 65)⟩,⟨(R u84 Z1028 84),(R Z4672 u106 106),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1845,(R Z5489 u106 106),Z1845,Z1845⟩,⟨(R u113 Z2602 113),Z6516,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3950,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1184,(R (R Z4831 u72 72) u106 106),Z1184,Z1184⟩,⟨(R u103 Z2013 103),(R Z5613 u120 120),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u103 Z2833 103),(R (R Z6822 u24 24) u44 44),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u12 Z472 12),Z4218,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1408,Z5114,Z1408,Z1408⟩,⟨Z2239,Z5774,Z2239,Z2239⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7089,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4487 u106 106),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1591 93),(R Z5254 u120 120),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6192,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3465,Z7371,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3765,(R Z7698 u44 44),(R u1 Z42 1)⟩,⟨(R u29 Z1050 29),(R Z4751 u72 72),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1866,(R Z5521 u96 96),Z1866,Z1866⟩,⟨(R (R Z2654 u20 20) u60 60),Z6572,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨Z290,(R (R Z4022 u72 72) u106 106),Z290,Z290⟩,⟨(R u29 Z1255 29),(R (R Z4853 u72 72) u96 96),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2044,(R Z5658 u96 96),Z2044,Z2044⟩,⟨Z2946,Z6858,Z2946,Z2946⟩⟩,⟨⟨(R u12 Z522 12),Z4332,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1469 29),(R (R Z5141 u96 96) u106 106),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2313 109),(R (R Z5839 u106 106) u120 120),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u128 Z3246 128),(R Z7203 u24 24),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4526 u96 96) u106 106),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5279,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2502 49),Z6272,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3531,(R Z7506 u24 24),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3826,(R Z7748 u44 44),(R u1 Z91 1)⟩,⟨(R Z1117 u24 24),(R Z4772 u72 72),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1927,Z5546,Z1927,Z1927⟩,⟨(R u113 Z2720 113),Z6624,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z326 u39 39),Z4138,(R Z326 u39 39),(R Z326 u39 39)⟩,⟨Z1335,(R (R Z4884 u72 72) u106 106),Z1335,Z1335⟩,⟨(R u45 Z2095 45),Z5697,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u124 Z3026 124),Z6949,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u12 Z568 12),Z4384,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u93 Z1494 93),(R Z5173 u106 106),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2331 45),(R Z5984 u24 24),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3351,(R Z7258 u44 44),Z3351,Z3351⟩⟩,⟨⟨Z926,Z4555,Z926,Z926⟩,⟨(R Z1759 u106 106),Z5425,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2521 113),Z6380,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3616,Z7528,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3861,(R Z7818 u44 44),(R u65 Z129 65)⟩,⟨Z1144,(R Z4808 u72 72),Z1144,Z1144⟩,⟨Z1961,(R Z5583 u120 120),Z1961,Z1961⟩,⟨(R (R Z2782 u120 120) u126 126),(R Z6736 u24 24),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4168,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1368,(R Z5091 u96 96),Z1368,Z1368⟩,⟨(R Z2212 u44 44),(R (R Z5733 u96 96) u106 106),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u124 Z3081 124),(R Z7009 u44 44),(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨(R Z692 u16 16),Z4434,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5226,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u45 Z2395 45),Z6040,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3399,Z7315,Z3399,Z3399⟩⟩,⟨⟨(R u84 Z971 84),Z4600,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1800,(R Z5455 u96 96),Z1800,Z1800⟩,⟨(R u113 Z2555 113),(R Z6452 u24 24),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3656,(R Z7567 u24 24),Z3656,Z3656⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31887 ok31887)
