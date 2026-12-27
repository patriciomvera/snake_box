import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s26701 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13087653934) (lf 57349) (lf 57349)) (node (lf 1071961176664260774) (lf 9297969753449839362088) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 64327135043605) (lf 1130538757407031332) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727329169461) (lf 8707754997987748134934) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 81605370723245044590043142) (lf 16107044931) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 101717107957927) (lf 7527136368864564609070) (lf 101717107957927) (lf 101717107957927)) (node (lf 1810635) (lf 1130533262130511942) (lf 1810635) (lf 1810635)) (node (lf 3514795) (lf 1153055656032239652) (lf 3514795) (lf 3514795))) (node (node (lf 729109) (lf 9297933718055750565916) (lf 729109) (lf 729109)) (node (lf 4362575901) (lf 1080969471202017344) (lf 4362575901) (lf 4362575901)) (node (lf 1990851) (lf 891790796242944014) (lf 1990851) (lf 1990851)) (node (lf 3408215) (lf 1044953867785797680) (lf 3408215) (lf 3408215))) (node (node (lf 88859811084653856798556166) (lf 8264925058224903012382) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 98531217821732469624815622) (lf 1130531059349127182) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040943787) (lf 8707745989688981749780) (lf 16040943787) (lf 16040943787)) (node (lf 85767142006812) (lf 8707908145663846449220) (lf 85767142006812) (lf 85767142006812)))) (node (node (node (lf 1543626759) (lf 107215269199936) (lf 1543626759) (lf 1543626759)) (node (lf 62125695639569) (lf 112161460944936) (lf 62125695639569) (lf 62125695639569)) (node (lf 9003002017000365523092) (lf 140754334040102) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 135805928259798) (lf 1153052356557783062) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 3288473615) (lf 86871082516496) (lf 3288473615) (lf 3288473615)) (node (lf 35737953558581) (lf 117659421818926) (lf 35737953558581) (lf 35737953558581)) (node (lf 6241820749) (lf 1108013062084804712) (lf 6241820749) (lf 6241820749)) (node (lf 3309863) (lf 9076626837863919976486) (lf 3309863) (lf 3309863))) (node (node (lf 86441664369572064459407374) (lf 7896071240443822080028) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 16980091037) (lf 1008922871206674504) (lf 16980091037) (lf 16980091037)) (node (lf 15638241445) (lf 8707754993589701623822) (lf 15638241445) (lf 15638241445)) (node (lf 3482023) (lf 1108019656671526960) (lf 3482023) (lf 3482023))) (node (node (lf 26940786663461) (lf 864777994706092062) (lf 26940786663461) (lf 26940786663461)) (node (lf 57730333745221) (lf 828747553519894548) (lf 57730333745221) (lf 57730333745221)) (node (lf 139104127393965) (lf 9003074038853966594068) (lf 139104127393965) (lf 139104127393965)) (node (lf 756694358199435294) (lf 8781695123058330501190) (lf 756694358199435294) (lf 756694358199435294)))) (node (node (node (lf 11342585991) (lf 116553870278723) (lf 11342585991) (lf 11342585991)) (node (lf 64325255864357) (lf 7527082324569524437036) (lf 64325255864357) (lf 64325255864357)) (node (lf 122609976533143) (lf 138005084799024) (lf 122609976533143) (lf 122609976533143)) (node (lf 1693418338862825528) (lf 1044925280483147812) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 117108525670547) (lf 1134986279256702992) (lf 117108525670547) (lf 117108525670547)) (node (lf 106115288719541) (lf 12080234548) (lf 106115288719541) (lf 106115288719541)) (node (lf 1826911) (lf 5534689832924518449166) (lf 1826911) (lf 1826911)) (node (lf 3506487) (lf 9076770953051996094502) (lf 3506487) (lf 3506487))) (node (node (lf 237585) (lf 8855392004271011168284) (lf 237585) (lf 237585)) (node (lf 141300197744825) (lf 14227767374) (lf 141300197744825) (lf 141300197744825)) (node (lf 7986798663) (lf 7305586274501646270484) (lf 7986798663) (lf 7986798663)) (node (lf 3383707) (lf 9076689898154307928120) (lf 3383707) (lf 3383707))) (node (node (lf 128105521160357) (lf 963857187447881758) (lf 128105521160357) (lf 128105521160357)) (node (lf 5302181903) (lf 828744803063103510) (lf 5302181903) (lf 5302181903)) (node (lf 131957436268718) (lf 1153011674626949142) (lf 131957436268718) (lf 131957436268718)) (node (lf 783718705078321192) (lf 1153049062452035672) (lf 783718705078321192) (lf 783718705078321192)))) (node (node (node (lf 11611119755) (lf 1597518) (lf 11611119755) (lf 11611119755)) (node (lf 6936804533563976614036) (lf 1080958476085739564) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 729173) (lf 972885282054144068) (lf 729173) (lf 729173)) (node (lf 9445872513900345131228) (lf 7969885242734605287460) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 100615985488007) (lf 7895918118056491204636) (lf 100615985488007) (lf 100615985488007)) (node (lf 1548443) (lf 12214403126) (lf 1548443) (lf 1548443)) (node (lf 140752589668568) (lf 6789140487533087719438) (lf 140752589668568) (lf 140752589668568)) (node (lf 3293509) (lf 1107986671322202160) (lf 3293509) (lf 3293509))) (node (node (lf 55528894341157) (lf 7527028273677414498334) (lf 55528894341157) (lf 55528894341157)) (node (lf 1613893) (lf 131956428636256) (lf 1613893) (lf 1613893)) (node (lf 7584161833) (lf 1153012774004375572) (lf 7584161833) (lf 7584161833)) (node (lf 756694358065217564) (lf 9076897063737167347768) (lf 756694358065217564) (lf 756694358065217564))) (node (node (lf 90673421238059478307651620) (lf 774711499716657192) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 7583899665) (lf 747687708499165220) (lf 7583899665) (lf 7583899665)) (node (lf 141303419363561) (lf 140747555078166) (lf 141303419363561) (lf 141303419363561)) (node (lf 1080958479508570156) (lf 1153052362329145452) (lf 1080958479508570156) (lf 1080958479508570156))))) (node (node (node (node (lf 1335431) (lf 918833290969448500) (lf 1335431) (lf 1335431)) (node (lf 26941189365801) (lf 7896026211044618059816) (lf 26941189365801) (lf 26941189365801)) (node (lf 102762974726248130400518164) (lf 1130504672680280102) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 134705544077493) (lf 8707836062781040951318) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 96216999387271) (lf 16913031292) (lf 96216999387271) (lf 96216999387271)) (node (lf 101717107859607) (lf 105564793733166) (lf 101717107859607) (lf 101717107859607)) (node (lf 1827019) (lf 1130538759688732742) (lf 1827019) (lf 1827019)) (node (lf 3424537) (lf 972868784883105830) (lf 3424537) (lf 3424537))) (node (node (lf 253979) (lf 8855220867485170778140) (lf 253979) (lf 253979)) (node (lf 8389107765) (lf 8265105220901695832128) (lf 8389107765) (lf 8389107765)) (node (lf 7315726437) (lf 7305739393590442262542) (lf 7315726437) (lf 7315726437)) (node (lf 3318163) (lf 140751984590896) (lf 3318163) (lf 3318163))) (node (node (lf 96218610196615) (lf 7822230222052832739358) (lf 96218610196615) (lf 96218610196615)) (node (lf 117661100425350) (lf 1071941932995690510) (lf 117661100425350) (lf 117661100425350)) (node (lf 68727060930605) (lf 8560181044298291658772) (lf 68727060930605) (lf 68727060930605)) (node (lf 954870333855924252) (lf 1153049061109858372) (lf 954870333855924252) (lf 954870333855924252)))) (node (node (node (lf 4764917767) (lf 1008911880586788928) (lf 4764917767) (lf 4764917767)) (node (lf 91882494649641645491159056) (lf 8855401018067335692328) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 65426915254295) (lf 107762541953072) (lf 65426915254295) (lf 65426915254295)) (node (lf 135805122822326) (lf 747687701318516772) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 12013707411) (lf 783705505234534416) (lf 12013707411) (lf 12013707411)) (node (lf 4362543159) (lf 7084369478396991160372) (lf 4362543159) (lf 4362543159)) (node (lf 6241755165) (lf 1099008061853302892) (lf 6241755165) (lf 6241755165)) (node (lf 3457325) (lf 8560172046994641551398) (lf 3457325) (lf 3457325))) (node (node (lf 999903581552459918) (lf 85767142047772) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4362592287) (lf 15033172040) (lf 4362592287) (lf 4362592287)) (node (lf 16443547845) (lf 8781623034677966864398) (lf 16443547845) (lf 16443547845)) (node (lf 3424633) (lf 7969876246530466807864) (lf 3424633) (lf 3424633))) (node (node (lf 57727649128487) (lf 7896071241543333707806) (lf 57727649128487) (lf 57727649128487)) (node (lf 1053954476615417994) (lf 1044920335634071572) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 9298240007368015970476) (lf 1153052356423565332) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 878307491057238046) (lf 8781713137456840015942) (lf 878307491057238046) (lf 878307491057238046)))) (node (node (node (lf 1376390) (lf 1335368) (lf 1376390) (lf 1376390)) (node (lf 93091568025198314593337364) (lf 7527136367765052981292) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9076798002144061571222) (lf 1130512370469748792) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1024123) (lf 1107975676205858852) (lf 1024123) (lf 1024123))) (node (node (lf 116558702747794) (lf 117657408552976) (lf 116558702747794) (lf 116558702747794)) (node (lf 864792845495992488) (lf 9298167918430513791028) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 6375989279) (lf 7305577264003856629774) (lf 6375989279) (lf 6375989279)) (node (lf 3473723) (lf 1153049059096592422) (lf 3473723) (lf 3473723))) (node (node (lf 532497) (lf 117658213859356) (lf 532497) (lf 532497)) (node (lf 1153027620231151800) (lf 16107044942) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16577798375) (lf 738671705970737172) (lf 16577798375) (lf 16577798375)) (node (lf 783715955024183312) (lf 9002983986652628320312) (lf 783715955024183312) (lf 783715955024183312))) (node (node (lf 1400875) (lf 8855392005370522796062) (lf 1400875) (lf 1400875)) (node (lf 6510207053) (lf 891797948437413910) (lf 6510207053) (lf 6510207053)) (node (lf 62129856946281) (lf 7969741119849947774998) (lf 62129856946281) (lf 62129856946281)) (node (lf 1080956280485314600) (lf 9076897081329353392216) (lf 1080956280485314600) (lf 1080956280485314600)))) (node (node (node (lf 13758734481) (lf 14228414548) (lf 13758734481) (lf 13758734481)) (node (lf 9002857884217955877012) (lf 117659287601196) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123709622509781) (lf 1062957274601717828) (lf 123709622509781) (lf 123709622509781)) (node (lf 141304224686305) (lf 9002902910864219226148) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 819742003734659206) (lf 86871887822876) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1564827) (lf 1080963973643878454) (lf 1564827) (lf 1564827)) (node (lf 1892581) (lf 8560027918612425900046) (lf 1892581) (lf 1892581)) (node (lf 3227975) (lf 1044942872669356080) (lf 3227975) (lf 3227975))) (node (node (lf 99517413531813) (lf 92369580261406) (lf 99517413531813) (lf 99517413531813)) (node (lf 97926681079912863791333380) (lf 1130485979371716622) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 132506789388457) (lf 972858889278455828) (lf 132506789388457) (lf 132506789388457)) (node (lf 783715955829489692) (lf 8560181070686570725444) (lf 783715955829489692) (lf 783715955829489692))) (node (node (lf 15906218149) (lf 8264916056523206393896) (lf 15906218149) (lf 15906218149)) (node (lf 12396716473472877395984) (lf 828752501791981604) (lf 12396716473472877395984) (lf 12396716473472877395984)) (node (lf 140753663541480) (lf 8560117995003019984918) (lf 140753663541480) (lf 140753663541480)) (lf 11544059948)))) (node (node (node (node (lf 1597579) (lf 1080962877555081268) (lf 1597579) (lf 1597579)) (node (lf 35737416622121) (lf 7822284270745919422504) (lf 35737416622121) (lf 35737416622121)) (node (lf 121510599237781) (lf 1044926383417786406) (lf 121510599237781) (lf 121510599237781)) (node (lf 1103514964915290292) (lf 8707908120375079010326) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 711647915559436422) (lf 702640711941718032) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 135801968320663) (lf 112161863598126) (lf 135801968320663) (lf 135801968320663)) (node (lf 2056403) (lf 1130533263338471512) (lf 2056403) (lf 2056403)) (node (lf 3178789) (lf 1107976775717486630) (lf 3178789) (lf 3178789))) (node (node (lf 1269907) (lf 8264952078723155656732) (lf 1269907) (lf 1269907)) (node (lf 12953559213) (lf 131954281152576) (lf 12953559213) (lf 12953559213)) (node (lf 7315693637) (lf 7969876223440722624526) (lf 7315693637) (lf 7315693637)) (node (lf 3178857) (lf 1108013059601662000) (lf 3178857) (lf 3178857))) (node (node (lf 100617059360903) (lf 7084369466302363254814) (lf 100617059360903) (lf 100617059360903)) (node (lf 4899528773) (lf 140747018035214) (lf 4899528773) (lf 4899528773)) (node (lf 139104396091627) (lf 1153030366190682132) (lf 139104396091627) (lf 139104396091627)) (node (lf 1080953531236483100) (lf 1153055658179723332) (lf 1080953531236483100) (lf 1080953531236483100)))) (node (node (node (lf 1368199) (lf 12886237248) (lf 1368199) (lf 1368199)) (node (lf 12148170899) (lf 9298239969427482083368) (lf 12148170899) (lf 12148170899)) (node (lf 119311441748167) (lf 138003205521456) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986913337) (lf 7969741127546529169444) (lf 7986913337) (lf 7986913337))) (node (node (lf 7748434236364146507923) (lf 98965710602256) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362543157) (lf 8265006135112823734324) (lf 4362543157) (lf 4362543157)) (node (lf 16980386013) (lf 140754334613612) (lf 16980386013) (lf 16980386013)) (node (lf 3244337) (lf 7969885243834116915238) (lf 3244337) (lf 3244337))) (node (node (lf 4362330141) (lf 8855355975473992138780) (lf 4362330141) (lf 4362330141)) (node (lf 12953575583) (lf 1135019264605536332) (lf 12953575583) (lf 12953575583)) (node (lf 1892455) (lf 8781695092272004923406) (lf 1892455) (lf 1892455)) (node (lf 3219847) (lf 9002893914660080746552) (lf 3219847) (lf 3219847))) (node (node (lf 57728185999397) (lf 86866653675550) (lf 57728185999397) (lf 57728185999397)) (node (lf 130305886871749) (lf 1130538756333289492) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129856700463) (lf 6789140491931134230550) (lf 62129856700463) (lf 62129856700463)) (node (lf 1008913529518686238) (lf 1153052359779008582) (lf 1008913529518686238) (lf 1008913529518686238)))) (node (node (node (lf 1171595) (lf 954875284275494988) (lf 1171595) (lf 1171595)) (node (lf 134702591025331) (lf 918828887084433452) (lf 134702591025331) (lf 134702591025331)) (node (lf 1777753) (lf 1098979471933243419) (lf 1777753) (lf 1777753)) (node (lf 2072701) (lf 7969822192339821985828) (lf 2072701) (lf 2072701))) (node (node (lf 1237015) (lf 6198817663272125448220) (lf 1237015) (lf 1237015)) (node (lf 105565532881064) (lf 138550545711156) (lf 105565532881064) (lf 105565532881064)) (node (lf 1843297) (lf 6124994650483552600078) (lf 1843297) (lf 1843297)) (node (lf 3375425) (lf 1153056755678101542) (lf 3375425) (lf 3375425))) (node (node (lf 303139) (lf 9298239962830412316700) (lf 303139) (lf 303139)) (node (lf 565315) (lf 9298167936022699835476) (lf 565315) (lf 565315)) (node (lf 16040911047) (lf 7969732111551181389844) (lf 16040911047) (lf 16040911047)) (node (lf 79169669586960) (lf 9003056044246666379320) (lf 79169669586960) (lf 79169669586960))) (node (node (lf 15772000427) (lf 8855446048566051340318) (lf 15772000427) (lf 15772000427)) (node (lf 7583948873) (lf 1130531059885998102) (lf 7583948873) (lf 7583948873)) (node (lf 62129856913457) (lf 882787994900496406) (lf 62129856913457) (lf 62129856913457)) (node (lf 878297596391964716) (lf 9076861061328427384936) (lf 878297596391964716) (lf 878297596391964716)))) (node (node (node (lf 112161729937546) (lf 1135030262339436640) (lf 112161729937546) (lf 112161729937546)) (node (lf 65424767508519) (lf 8264952088618760306734) (lf 65424767508519) (lf 65424767508519)) (node (lf 15034163414) (lf 1130537660042870852) (lf 15034163414) (lf 15034163414)) (node (lf 141304157569248) (lf 8707836070477622345764) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 963870386419851398) (lf 7527028272577902870556) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 2056371) (lf 123157516910646) (lf 2056371) (lf 2056371)) (node (lf 1876131) (lf 9076536752677232869390) (lf 1876131) (lf 1876131)) (node (lf 3178833) (lf 140750642249776) (lf 3178833) (lf 3178833))) (node (node (lf 8412526040113757855906) (lf 7527046288075924013086) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1026937276964839618) (lf 1130494775464869902) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 128108541542568) (lf 140747420860436) (lf 128108541542568) (lf 128108541542568)) (node (lf 819744752848519196) (lf 9076689904751377694788) (lf 819744752848519196) (lf 819744752848519196))) (node (node (lf 61026184060967) (lf 783718698971414568) (lf 61026184060967) (lf 61026184060967)) (node (lf 14430150867) (lf 1130512369127571492) (lf 14430150867) (lf 14430150867)) (node (lf 16443662547) (lf 7305793441184017317910) (lf 16443662547) (lf 16443662547)) (lf 878307492130979886)))) (node (node (node (node (lf 2483200005) (lf 13087703092) (lf 2483200005) (lf 2483200005)) (node (lf 62125695688721) (lf 92364211814440) (lf 62125695688721) (lf 62125695688721)) (node (lf 134704470204565) (lf 1130534359494672422) (lf 134704470204565) (lf 134704470204565)) (node (lf 7986667575) (lf 1153049058022850582) (lf 7986667575) (lf 7986667575))) (node (node (lf 783713206178758790) (lf 6715326490739862650896) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 9076626847213796245654) (lf 1080959575597367342) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9224371956932425629850) (lf 1062977065811017832) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3326245) (lf 7969822193439333613606) (lf 3326245) (lf 3326245))) (node (node (lf 12684861589) (lf 100066027552796) (lf 12684861589) (lf 12684861589)) (node (lf 12685058205) (lf 117653516173384) (lf 12685058205) (lf 12685058205)) (node (lf 6778560549) (lf 9002893891570336563214) (lf 6778560549) (lf 6778560549)) (node (lf 3244397) (lf 1108015258624950320) (lf 3244397) (lf 3244397))) (node (node (lf 8486285992611741450374) (lf 8264961087021922041886) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7047028807) (lf 1130493676355878932) (lf 7047028807) (lf 7047028807)) (node (lf 139104396091597) (lf 8781695095570539806740) (lf 139104396091597) (lf 139104396091597)) (node (lf 1135014318951071772) (lf 8781623065464292442182) (lf 1135014318951071772) (lf 1135014318951071772)))) (node (node (node (lf 13355835527) (lf 112155286896707) (lf 13355835527) (lf 13355835527)) (node (lf 16308920467) (lf 7895990184446622285868) (lf 16308920467) (lf 16308920467)) (node (lf 122610110881943) (lf 130852286480432) (lf 122610110881943) (lf 122610110881943)) (node (lf 7852597337) (lf 828752495148138532) (lf 7852597337) (lf 7852597337))) (node (node (lf 5704425477) (lf 105562780467216) (lf 5704425477) (lf 5704425477)) (node (lf 4362543145) (lf 12080185396) (lf 4362543145) (lf 4362543145)) (node (lf 14832803997) (lf 1130538762775740532) (lf 14832803997) (lf 14832803997)) (node (lf 3506485) (lf 9076689888258703278118) (lf 3506485) (lf 3506485))) (node (node (lf 794655) (lf 1080949679992717340) (lf 794655) (lf 794655)) (node (lf 1581121) (lf 123158993305676) (lf 1581121) (lf 1581121)) (node (lf 7047274535) (lf 1153052356020912142) (lf 7047274535) (lf 7047274535)) (node (lf 3441021) (lf 8560181064089500958776) (lf 3441021) (lf 3441021))) (node (node (lf 12416524455) (lf 7896125284738862252062) (lf 12416524455) (lf 12416524455)) (node (lf 14832738501) (lf 1130494776001740822) (lf 14832738501) (lf 14832738501)) (node (lf 132507192058031) (lf 8560027923010472411158) (lf 132507192058031) (lf 132507192058031)) (node (lf 10940039198) (lf 8707908156658962727000) (lf 10940039198) (lf 10940039198)))) (node (node (node (lf 13624270987) (lf 13691543628) (lf 13624270987) (lf 13624270987)) (node (lf 101716973625493) (lf 918828887218683948) (lf 101716973625493) (lf 101716973625493)) (node (lf 5973401673) (lf 140749837656120) (lf 5973401673) (lf 5973401673)) (node (lf 14020088513050138345532) (lf 7305793448880598712356) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 47832447049751) (lf 7084261378811794538524) (lf 47832447049751) (lf 47832447049751)) (node (lf 94905178124558540946620442) (lf 8855301946572114755638) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1153045214564942040) (lf 8781325797102559870990) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3506497) (lf 1044936275599491120) (lf 3506497) (lf 3506497))) (node (node (lf 1400995) (lf 6420223629252828135454) (lf 1400995) (lf 1400995)) (node (lf 1614019) (lf 123159664394326) (lf 1614019) (lf 1614019)) (node (lf 15503777959) (lf 6789149498030877360148) (lf 15503777959) (lf 15503777959)) (node (lf 10939924496) (lf 9003074058645175894072) (lf 10939924496) (lf 10939924496))) (node (node (lf 1417261) (lf 138549069316126) (lf 1417261) (lf 1417261)) (node (lf 6510190665) (lf 1130534358420930582) (lf 6510190665) (lf 6510190665)) (node (lf 7584194609) (lf 1062931982679670806) (lf 7584194609) (lf 7584194609)) (node (lf 94562832375852) (lf 1153055660595642472) (lf 94562832375852) (lf 94562832375852)))) (node (node (node (lf 43432789811215) (lf 15033983072) (lf 43432789811215) (lf 43432789811215)) (node (lf 93694038668630720082395158) (lf 7896026214343152943150) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 679963) (lf 1130522267014070342) (lf 679963) (lf 679963)) (node (lf 141303352131776) (lf 9076843009546522525732) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 5972877333) (lf 92369446043676) (lf 5972877333) (lf 5972877333)) (node (lf 9224227824150015983770) (lf 918839882334961728) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1892515) (lf 7969741115451901263886) (lf 1892515) (lf 1892515)) (node (lf 3424597) (lf 1071965570347876400) (lf 3424597) (lf 3424597))) (node (node (lf 1368103) (lf 9297933719155262193694) (lf 1368103) (lf 1368103)) (node (lf 1630279) (lf 882790748645785614) (lf 1630279) (lf 1630279)) (node (lf 16040960235) (lf 8781478922788425629716) (lf 16040960235) (lf 16040960235)) (node (lf 89620667236380) (lf 8781623064364780814404) (lf 89620667236380) (lf 89620667236380))) (node (node (lf 131403384971431) (lf 6715425583125804515368) (lf 131403384971431) (lf 131403384971431)) (node (lf 14430134419) (lf 1062939682415673380) (lf 14430134419) (lf 14430134419)) (node (lf 2007157) (lf 9076680872263355498518) (lf 2007157) (lf 2007157)) (lf 1080959579020197934))))) (node (node (node (node (node (lf 90117) (lf 864790095440904244) (lf 90117) (lf 90117)) (node (lf 1071952929991475342) (lf 98967321215016) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 102762974726248130400632900) (lf 140754334023716) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 139104664576213) (lf 9076689879462610255894) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 87420906365067) (lf 16107724912) (lf 87420906365067) (lf 87420906365067)) (node (lf 101717107957911) (lf 864786791201767470) (lf 101717107957911) (lf 101717107957911)) (node (lf 2056413) (lf 1071965573368102982) (lf 2056413) (lf 2056413)) (node (lf 3547567) (lf 828753594659766310) (lf 3547567) (lf 3547567))) (node (node (lf 729145) (lf 94568469331996) (lf 729145) (lf 729145)) (node (lf 8389140541) (lf 12885540928) (lf 8389140541) (lf 8389140541)) (node (lf 1990819) (lf 972855590743572494) (lf 1990819) (lf 1990819)) (node (lf 3490135) (lf 1062968266563715120) (lf 3490135) (lf 3490135))) (node (node (lf 88859811120682653817520134) (lf 8855220868584682405918) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 98531217821735768159698950) (lf 1062927584632987662) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9224444023324234301610) (lf 9002893894868871446548) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 107212853329948) (lf 8781695121958818873412) (lf 107212853329948) (lf 107212853329948)))) (node (node (node (lf 2617368583) (lf 918839888039215168) (lf 2617368583) (lf 2617368583)) (node (lf 62126769446929) (lf 11274928168) (lf 62126769446929) (lf 62126769446929)) (node (lf 1761367) (lf 101165472088112) (lf 1761367) (lf 1761367)) (node (lf 135805928259766) (lf 9076897045045469675542) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 401425) (lf 92368640737296) (lf 401425) (lf 401425)) (node (lf 3825655861) (lf 123156980039726) (lf 3825655861) (lf 3825655861)) (node (lf 8389369941) (lf 1130538761970434152) (lf 8389369941) (lf 8389369941)) (node (lf 3326247) (lf 1153022670817132582) (lf 3326247) (lf 3326247))) (node (node (lf 855771350710796430) (lf 8265006121918684200988) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1564735) (lf 1135023662652096584) (lf 1564735) (lf 1564735)) (node (lf 16443613413) (lf 9076689875064563744782) (lf 16443613413) (lf 16443613413)) (node (lf 3252619) (lf 140753863868464) (lf 3252619) (lf 3252619))) (node (node (lf 31338833174565) (lf 7527136360068471586846) (lf 31338833174565) (lf 31338833174565)) (node (lf 7047159881) (lf 1130504671472320532) (lf 7047159881) (lf 7047159881)) (node (lf 9298240007368016167116) (lf 9076861015148939018260) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 774708756708950046) (lf 9003056051943247773766) (lf 774708756708950046) (lf 774708756708950046)))) (node (node (node (lf 11275468934) (lf 123156241842248) (lf 11275468934) (lf 11275468934)) (node (lf 64325255864341) (lf 8855247897879028072492) (lf 64325255864341) (lf 64325255864341)) (node (lf 135804116066455) (lf 138005219033136) (lf 135804116066455) (lf 135804116066455)) (node (lf 1693418338862694456) (lf 1062939679261065252) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 117110136283283) (lf 9664315408) (lf 117110136283283) (lf 117110136283283)) (node (lf 101717107974313) (lf 8265096207105371308084) (lf 101717107974313) (lf 101717107974313)) (node (lf 6510338079) (lf 6051198666989325418510) (lf 6510338079) (lf 6510338079)) (node (lf 3359035) (lf 1153040263003439142) (lf 3359035) (lf 3359035))) (node (node (lf 532509) (lf 9298113862040845713436) (lf 532509) (lf 532509)) (node (lf 141300197728441) (lf 14362001486) (lf 141300197728441) (lf 141300197728441)) (node (lf 7986798631) (lf 8559964871516177481748) (lf 7986798631) (lf 7986798631)) (node (lf 734172510832263184) (lf 1153030368606601272) (lf 734172510832263184) (lf 734172510832263184))) (node (node (lf 15637749925) (lf 1080950779504345118) (lf 15637749925) (lf 15637749925)) (node (lf 7449731087) (lf 1130504671606538262) (lf 7449731087) (lf 7449731087)) (node (lf 131957436235950) (lf 747680004737122326) (lf 131957436235950) (lf 131957436235950)) (node (lf 878297596123529256) (lf 8781713147352444665944) (lf 878297596123529256) (lf 878297596123529256)))) (node (node (node (lf 13758603403) (lf 1008922877850550356) (lf 13758603403) (lf 13758603403)) (node (lf 9002857885867424759972) (lf 1135001672419491884) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6510288969) (lf 1130522266879852612) (lf 6510288969) (lf 6510288969)) (node (lf 9445872513900345000124) (lf 8560181053094384680996) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 118208171532423) (lf 8264852999531353325596) (lf 118208171532423) (lf 118208171532423)) (node (lf 2056381) (lf 7896125297933001785398) (lf 2056381) (lf 2056381)) (node (lf 140752589652184) (lf 7231862345302922264590) (lf 140752589652184) (lf 140752589652184)) (node (lf 3342661) (lf 140749836845104) (lf 3342661) (lf 3342661))) (node (node (lf 88255274414894044227608610) (lf 7895963155152276619294) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 46734412161093) (lf 138553498501216) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047028777) (lf 828743699055116308) (lf 7047028777) (lf 7047028777)) (node (lf 878294296783290396) (lf 1153055657374416952) (lf 878294296783290396) (lf 878294296783290396))) (node (node (lf 11068532865974057410602) (lf 7527046293573482151976) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 12396644405983100600336) (lf 1130494776941264932) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 141303419347177) (lf 7231952421693516349462) (lf 141303419347177) (lf 141303419347177)) (node (lf 1080958476085649452) (lf 9076897092324469669996) (lf 1080958476085649452) (lf 1080958476085649452))))) (node (node (node (node (lf 1597575) (lf 98966985883700) (lf 1597575) (lf 1597575)) (node (lf 35737416622125) (lf 8264961092519480180776) (lf 35737416622125) (lf 35737416622125)) (node (lf 119311307530437) (lf 1130511269750145062) (lf 119311307530437) (lf 119311307530437)) (node (lf 1135041812513980628) (lf 8781623039076013375510) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 96217938927759) (lf 5829873768000938803216) (lf 96217938927759) (lf 96217938927759)) (node (lf 135802102669479) (lf 954858784151896110) (lf 135802102669479) (lf 135802102669479)) (node (lf 2056415) (lf 140754334302278) (lf 2056415) (lf 2056415)) (node (lf 3490077) (lf 1044926379994775590) (lf 3490077) (lf 3490077))) (node (node (lf 221195) (lf 95667980976156) (lf 221195) (lf 221195)) (node (lf 8389107757) (lf 117660629778496) (lf 8389107757) (lf 8389107757)) (node (lf 7852597349) (lf 8781478919489890746382) (lf 7852597349) (lf 7852597349)) (node (lf 3514795) (lf 1062977062656868400) (lf 3514795) (lf 3514795))) (node (node (lf 127005338443943) (lf 8264952079822667284510) (lf 127005338443943) (lf 127005338443943)) (node (lf 126457193447558) (lf 1130534357884059662) (lf 126457193447558) (lf 126457193447558)) (node (lf 62129722466349) (lf 8707754996888236507156) (lf 62129722466349) (lf 62129722466349)) (node (lf 963859940924637212) (lf 9076861041537218084932) (lf 963859940924637212) (lf 963859940924637212)))) (node (node (node (lf 4765048839) (lf 1008913531800387648) (lf 4765048839) (lf 4765048839)) (node (lf 91882494649641645356941328) (lf 117659019165736) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 65426780905495) (lf 138001863180336) (lf 65426780905495) (lf 65426780905495)) (node (lf 1112522164304265398) (lf 6789149506826970382372) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 14161191059) (lf 95667175669776) (lf 14161191059) (lf 14161191059)) (node (lf 3825655849) (lf 8264961099116549947444) (lf 3825655849) (lf 3825655849)) (node (lf 8389369885) (lf 1130537662727225452) (lf 8389369885) (lf 8389369885)) (node (lf 3457327) (lf 8707745999584586399782) (lf 3457327) (lf 3457327))) (node (node (lf 8191210140077751713934) (lf 1080949679992668188) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4228309039) (lf 16107044936) (lf 4228309039) (lf 4228309039)) (node (lf 16443547813) (lf 9002983963562884136974) (lf 16443547813) (lf 16443547813)) (node (lf 3449251) (lf 8560172056890246201400) (lf 3449251) (lf 3449251))) (node (node (lf 57728185999399) (lf 8265006123018195828766) (lf 57728185999399) (lf 57728185999399)) (node (lf 1679437) (lf 1130531059751780372) (lf 1679437) (lf 1679437)) (node (lf 9298226494919463764140) (lf 1153055654958497812) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 107212987547678) (lf 9003074066341757288518) (lf 107212987547678) (lf 107212987547678)))) (node (node (node (lf 11275468934) (lf 589891) (lf 11275468934) (lf 11275468934)) (node (lf 93091568025198314593222676) (lf 7896071249239915102252) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 9076770979996205891734) (lf 1130522266074546232) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2072827) (lf 140748494602276) (lf 2072827) (lf 2072827))) (node (node (lf 116560313360530) (lf 123154966773776) (lf 116560313360530) (lf 116560313360530)) (node (lf 105565532897460) (lf 123157382692916) (lf 105565532897460) (lf 105565532897460)) (node (lf 15101321431) (lf 9002677718788222386190) (lf 15101321431) (lf 15101321431)) (node (lf 3506491) (lf 9076861025044543668262) (lf 3506491) (lf 3506491))) (node (node (lf 794641) (lf 8855446047466539712540) (lf 794641) (lf 794641)) (node (lf 140750441922748) (lf 16912449614) (lf 140750441922748) (lf 140750441922748)) (node (lf 15638257863) (lf 6789140490831622602772) (lf 15638257863) (lf 15638257863)) (node (lf 810737552788455440) (lf 9076770962947600744504) (lf 810737552788455440) (lf 810737552788455440))) (node (node (lf 3154485291) (lf 9298113863140357341214) (lf 3154485291) (lf 3154485291)) (node (lf 7583948877) (lf 1130512368188047382) (lf 7583948877) (lf 7583948877)) (node (lf 7584211053) (lf 8707610882799672016918) (lf 7584211053) (lf 7584211053)) (node (lf 1134999476013858856) (lf 1153055659521900632) (lf 1134999476013858856) (lf 1134999476013858856)))) (node (node (node (lf 13758734493) (lf 14227767363) (lf 13758734493) (lf 13758734493)) (node (lf 9002857885867424645268) (lf 123156845821996) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 123159866687700) (lf 1130533261996294212) (lf 123159866687700) (lf 123159866687700)) (node (lf 141304224686273) (lf 9076689887159191650340) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 963857191810515078) (lf 6420223628153316507676) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 2056383) (lf 12214452278) (lf 2056383) (lf 2056383)) (node (lf 1925349) (lf 8707601871202370748430) (lf 1925349) (lf 1925349)) (node (lf 3293511) (lf 1062957271447273520) (lf 3293511) (lf 3293511))) (node (node (lf 125905692598437) (lf 6420241643651337650206) (lf 125905692598437) (lf 125905692598437)) (node (lf 97926681115941660810297348) (lf 738675560569667598) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 131957033582820) (lf 1044916484390125588) (lf 131957033582820) (lf 131957033582820)) (node (lf 878297595318222876) (lf 8707755023276515573828) (lf 878297595318222876) (lf 878297595318222876))) (node (node (lf 1062952877763674276) (lf 8855211866882985787432) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 12396716473472743178256) (lf 1130504672546062372) (lf 12396716473472743178256) (lf 12396716473472743178256)) (node (lf 140753663525096) (lf 8781478923887937257494) (lf 140753663525096) (lf 140753663525096)) (lf 11543273516)))) (node (node (node (node (lf 1335443) (lf 1135006073083625524) (lf 1335443) (lf 1335443)) (node (lf 62125695688745) (lf 8265006128515753967656) (lf 62125695688745) (lf 62125695688745)) (node (lf 134704738771141) (lf 1130531060959739942) (lf 134704738771141) (lf 134704738771141)) (node (lf 9298262528114529304756) (lf 8781695096670051434518) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 783705509597364358) (lf 7822122127965194256400) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 7010591510958326464662) (lf 954858784151945262) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1728667) (lf 1130534362850115672) (lf 1728667) (lf 1728667)) (node (lf 3195173) (lf 140748628820006) (lf 3195173) (lf 3195173))) (node (node (lf 1269899) (lf 9297969746852769595420) (lf 1269899) (lf 1269899)) (node (lf 12953559197) (lf 138551351017536) (lf 12953559197) (lf 12953559197)) (node (lf 7315693605) (lf 8560172033800502018062) (lf 7315693605) (lf 7315693605)) (node (lf 3211625) (lf 140753058463792) (lf 3211625) (lf 3211625))) (node (node (lf 127005875364007) (lf 819741998432305182) (lf 127005875364007) (lf 127005875364007)) (node (lf 48933166964805) (lf 140754333843470) (lf 48933166964805) (lf 48933166964805)) (node (lf 132507057873069) (lf 8707836061681529323540) (lf 132507057873069) (lf 132507057873069)) (node (lf 1080949679992627228) (lf 1153056757691367492) (lf 1080949679992627228) (lf 1080949679992627228)))) (node (node (node (lf 1630343) (lf 12885450816) (lf 1630343) (lf 1630343)) (node (lf 16308936883) (lf 131952670539816) (lf 16308936883) (lf 16308936883)) (node (lf 135804250415315) (lf 127553751547952) (lf 135804250415315) (lf 135804250415315)) (node (lf 7986815065) (lf 8560036937906308562980) (lf 7986815065) (lf 7986815065))) (node (node (lf 1220629) (lf 819734302253563920) (lf 1220629) (lf 1220629)) (node (lf 3825639465) (lf 9298023803242437673012) (lf 3825639465) (lf 3825639465)) (node (lf 15101304989) (lf 1130537662861443182) (lf 15101304989) (lf 15101304989)) (node (lf 3375413) (lf 8560181054193896308774) (lf 3375413) (lf 3375413))) (node (node (lf 6509813789) (lf 9298077833243826683932) (lf 6509813789) (lf 6509813789)) (node (lf 12819292335) (lf 13690847308) (lf 12819292335) (lf 12819292335)) (node (lf 7449944167) (lf 9076842997451894620174) (lf 7449944167) (lf 7449944167)) (node (lf 3375485) (lf 9076680890955053170744) (lf 3375485) (lf 3375485))) (node (node (lf 57728186064937) (lf 963857187447832606) (lf 57728186064937) (lf 57728186064937)) (node (lf 13758980293) (lf 140754333892628) (lf 13758980293) (lf 13758980293)) (node (lf 110620845065368920025317422) (lf 7231862349700968775702) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 1080971123556745246) (lf 9076897071433748742214) (lf 1080971123556745246) (lf 1080971123556745246)))) (node (node (node (lf 1400971) (lf 1008918477656555596) (lf 1400971) (lf 1400971)) (node (lf 134702322573477) (lf 94563235069996) (lf 134702322573477) (lf 134702322573477)) (node (lf 48934106603593) (lf 1098979474550980664) (lf 48934106603593) (lf 48934106603593)) (node (lf 14020088513050675347548) (lf 8560118002699601379364) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 3691241495) (lf 6346391615862070296604) (lf 3691241495) (lf 3691241495)) (node (lf 516147) (lf 864791189248278582) (lf 516147) (lf 516147)) (node (lf 794713) (lf 675618012652552206) (lf 794713) (lf 794713)) (node (lf 3408193) (lf 882806686598234160) (lf 3408193) (lf 3408193))) (node (node (lf 319523) (lf 131951865233436) (lf 319523) (lf 319523)) (node (lf 581699) (lf 123159530176596) (lf 581699) (lf 581699)) (node (lf 16040911015) (lf 8560027921910960783380) (lf 16040911015) (lf 16040911015)) (node (lf 1008895936393117712) (lf 9076843020541638803512) (lf 1008895936393117712) (lf 1008895936393117712))) (node (node (lf 11745452171) (lf 123155906297886) (lf 11745452171) (lf 11745452171)) (node (lf 5302198289) (lf 1062934734277804054) (lf 5302198289) (lf 5302198289)) (node (lf 7584210993) (lf 891795194289455126) (lf 7584210993) (lf 7584210993)) (node (lf 810742501865848876) (lf 9076870068527682142312) (lf 810742501865848876) (lf 810742501865848876)))) (node (node (node (lf 112161730035850) (lf 1135030264486920288) (lf 112161730035850) (lf 112161730035850)) (node (lf 65424767508503) (lf 7084369475098456277038) (lf 65424767508503) (lf 65424767508503)) (node (lf 15034163412) (lf 1130538759554515012) (lf 15034163412) (lf 15034163412)) (node (lf 141304157569216) (lf 8781623046772594769956) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 7896026205551422750854) (lf 7822176177757792567324) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1400987) (lf 131953610063926) (lf 1400987) (lf 1400987)) (node (lf 1925351) (lf 1153011674090078222) (lf 1925351) (lf 1925351)) (node (lf 3211601) (lf 972886377069330480) (lf 3211601) (lf 3211601))) (node (node (lf 1026915284316102818) (lf 774706002561171486) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 116561924366530) (lf 85221681004558) (lf 116561924366530) (lf 116561924366530)) (node (lf 131957033582760) (lf 7231952420594004721684) (lf 131957033582760) (lf 131957033582760)) (node (lf 878301993364799516) (lf 1153030369411907652) (lf 878301993364799516) (lf 878301993364799516))) (node (node (lf 61026184060943) (lf 783718699374067752) (lf 61026184060943) (lf 61026184060943)) (node (lf 16309199059) (lf 1130522264732368932) (lf 16309199059) (lf 16309199059)) (node (lf 16577880275) (lf 8560172038198548529174) (lf 16577880275) (lf 16577880275)) (lf 918829992434565166)))) (node (node (node (node (lf 4630683653) (lf 963870386754863158) (lf 4630683653) (lf 4630683653)) (node (lf 35737416605737) (lf 963862685005971496) (lf 35737416605737) (lf 35737416605737)) (node (lf 9003002018649834406084) (lf 1098969578946330662) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 65427854778423) (lf 8781713111068560949270) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 1187857) (lf 7084261372214724771856) (lf 1187857) (lf 1187857)) (node (lf 9076653869361651826838) (lf 11677581358) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810525) (lf 1130533264412213352) (lf 1810525) (lf 1810525)) (node (lf 3162407) (lf 8560118003799113007142) (lf 3162407) (lf 3162407))) (node (node (lf 990895282651873428) (lf 7527136358968959959068) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 16980091061) (lf 123151745400904) (lf 16980091061) (lf 16980091061)) (node (lf 15906709733) (lf 1153029266276384782) (lf 15906709733) (lf 15906709733)) (node (lf 3162479) (lf 140753326932016) (lf 3162479) (lf 3162479))) (node (node (lf 8486322021408760414342) (lf 8855256897381701435422) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 57730333745223) (lf 1130494775867523092) (lf 57730333745223) (lf 57730333745223)) (node (lf 139104396091565) (lf 9003056024455457079316) (lf 139104396091565) (lf 139104396091565)) (node (lf 10940022812) (lf 9076770970644182138950) (lf 10940022812) (lf 10940022812)))) (node (node (node (lf 11208417415) (lf 5235081283) (lf 11208417415) (lf 11208417415)) (node (lf 8929043885775664726162) (lf 8264925065921484406828) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 135804250415303) (lf 130850138996784) (lf 135804250415303) (lf 135804250415303)) (node (lf 7852597305) (lf 882795691481890852) (lf 7852597305) (lf 7852597305))) (node (node (lf 5704687637) (lf 1080943082922901520) (lf 5704687637) (lf 5704687637)) (node (lf 4362543145) (lf 8855355988668131672116) (lf 4362543145) (lf 4362543145)) (node (lf 16980353229) (lf 140753864188020) (lf 16980353229) (lf 16980353229)) (node (lf 3522869) (lf 1153030367398641702) (lf 3522869) (lf 3522869))) (node (node (lf 4362330129) (lf 1134992876326469660) (lf 4362330129) (lf 4362330129)) (node (lf 4362575921) (lf 131955086458956) (lf 4362575921) (lf 4362575921)) (node (lf 7986864231) (lf 1153056754067488782) (lf 7986864231) (lf 7986864231)) (node (lf 3473789) (lf 8707755016679445807160) (lf 3473789) (lf 3473789))) (node (node (lf 128105521160359) (lf 8855355976573503766558) (lf 128105521160359) (lf 128105521160359)) (node (lf 15906480325) (lf 85222217875478) (lf 15906480325) (lf 15906480325)) (node (lf 131957436268774) (lf 8707601875600417259542) (lf 131957436268774) (lf 131957436268774)) (node (lf 10603749406) (lf 8781695132953935151192) (lf 10603749406) (lf 10603749406)))) (node (node (node (lf 10537279627) (lf 13690830915) (lf 10537279627) (lf 10537279627)) (node (lf 134702591025317) (lf 8855355984270085161004) (lf 134702591025317) (lf 134702591025317)) (node (lf 729175) (lf 140754334187576) (lf 729175) (lf 729175)) (node (lf 114852565098911132447113276) (lf 7969876235535350530084) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 100615985488019) (lf 7526983236581629083676) (lf 100615985488019) (lf 100615985488019)) (node (lf 1564861) (lf 105565330604086) (lf 1564861) (lf 1564861)) (node (lf 123709958095064) (lf 9076473702282449567758) (lf 123709958095064) (lf 123709958095064)) (node (lf 3547567) (lf 1062950674377408560) (lf 3547567) (lf 3547567))) (node (node (lf 1466531) (lf 6715371534432717832222) (lf 1466531) (lf 1466531)) (node (lf 1630403) (lf 131955757547606) (lf 1630403) (lf 1630403)) (node (lf 9076870068535266164902) (lf 7231871355800711905300) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 9664225296) (lf 9076861034940148318264) (lf 9664225296) (lf 9664225296))) (node (node (lf 59926403964965) (lf 6420241649148895789096) (lf 59926403964965) (lf 59926403964965)) (node (lf 7583932489) (lf 1098963531296833558) (lf 7583932489) (lf 7583932489)) (node (lf 7584161841) (lf 1071939182068629526) (lf 7584161841) (lf 7584161841)) (node (lf 918828892922937388) (lf 1153056760107286632) (lf 918828892922937388) (lf 918828892922937388)))) (node (node (node (lf 81604190059559036492267526) (lf 1135039058432458864) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 93696104730989123407855638) (lf 8855256906177794457646) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 104576584825608356753915930) (lf 1044943975603830854) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1157563658807279808) (lf 1153049058962374692) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 466967) (lf 7527046286976412385308) (lf 466967) (lf 466967)) (node (lf 1548349) (lf 7822338327135587500096) (lf 1548349) (lf 1548349)) (node (lf 1990891) (lf 8781397854696597929998) (lf 1990891) (lf 1990891)) (node (lf 3473749) (lf 1098987168514752560) (lf 3473749) (lf 3473749))) (node (node (lf 30239724216359) (lf 94568603549726) (lf 30239724216359) (lf 30239724216359)) (node (lf 47834058006599) (lf 1130511268139532302) (lf 47834058006599) (lf 47834058006599)) (node (lf 15906726091) (lf 9002839851673342902292) (lf 15906726091) (lf 15906726091)) (node (lf 85766739353628) (lf 9002983993249698086980) (lf 85766739353628) (lf 85766739353628))) (node (node (lf 131404458746023) (lf 7084360464600666636328) (lf 131404458746023) (lf 131404458746023)) (node (lf 1744981) (lf 1130533259848810532) (lf 1744981) (lf 1744981)) (node (lf 8389566549) (lf 1153029266813255702) (lf 8389566549) (lf 8389566549)) (lf 1135014320159031342))))) (node (node (node (node (node (lf 1138823) (lf 878307492533633076) (lf 1138823) (lf 1138823)) (node (lf 1071961176664260750) (lf 7084369471799921393704) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 102762089264516544363790356) (lf 91269867372582) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 139104664461525) (lf 1153030366324899862) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 96216999387275) (lf 16912769148) (lf 96216999387275) (lf 96216999387275)) (node (lf 135802102669491) (lf 7896071250339426730030) (lf 135802102669491) (lf 135802102669491)) (node (lf 1810587) (lf 1130534361642156102) (lf 1810587) (lf 1810587)) (node (lf 3244303) (lf 882796790993518630) (lf 3244303) (lf 3244303))) (node (node (lf 1261056277933637652) (lf 783712102304301084) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 4094074925) (lf 8265096213702441074752) (lf 4094074925) (lf 4094074925)) (node (lf 8929278100447367282850) (lf 140747018207246) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3391835) (lf 1071975465952673840) (lf 3391835) (lf 3391835))) (node (node (lf 88859811120685952352403462) (lf 95668115193886) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 127008023044231) (lf 1062934733740933134) (lf 127008023044231) (lf 127008023044231)) (node (lf 1941613) (lf 1153029266679037972) (lf 1941613) (lf 1941613)) (node (lf 954852741669879836) (lf 9003056050843736145988) (lf 954852741669879836) (lf 954852741669879836)))) (node (node (node (lf 4764852231) (lf 107215269249088) (lf 4764852231) (lf 4764852231)) (node (lf 91882494649641645491191848) (lf 9298113868637915480104) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 65426915254343) (lf 101163324604464) (lf 65426915254343) (lf 65426915254343)) (node (lf 135805928128694) (lf 1153055655092715542) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 1187983) (lf 6420241635954756255760) (lf 1187983) (lf 1187983)) (node (lf 3825655861) (lf 9298239972726016966702) (lf 3825655861) (lf 3825655861)) (node (lf 6241820701) (lf 140754334580840) (lf 6241820701) (lf 6241820701)) (node (lf 3391789) (lf 7305793449980110340134) (lf 3391789) (lf 3391789))) (node (node (lf 999886538786652302) (lf 8855301932278463594524) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4362592311) (lf 1008923970718318664) (lf 4362592311) (lf 4362592311)) (node (lf 15906676933) (lf 1153030365788028942) (lf 15906676933) (lf 15906676933)) (node (lf 3375481) (lf 140753998102576) (lf 3375481) (lf 3375481))) (node (node (lf 57727112241189) (lf 864777995108745246) (lf 57727112241189) (lf 57727112241189)) (node (lf 15772262603) (lf 1130511268542185492) (lf 15772262603) (lf 15772262603)) (node (lf 9298240007368016167084) (lf 1153051256911921172) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 810737553727979550) (lf 9076843028238220197958) (lf 810737553727979550) (lf 810737553727979550)))) (node (node (node (lf 1179782) (lf 138546787188803) (lf 1179782) (lf 1179782)) (node (lf 64324987297813) (lf 9297969755648862617644) (lf 64324987297813) (lf 64324987297813)) (node (lf 9076798002144061571270) (lf 17181925424) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1693418338057388088) (lf 1071946878650023972) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 117110136348821) (lf 9298113855443775946768) (lf 117110136348821) (lf 117110136348821)) (node (lf 106115288719529) (lf 116560312827956) (lf 106115288719529) (lf 106115288719529)) (node (lf 6376054863) (lf 666610813397794830) (lf 6376054863) (lf 6376054863)) (node (lf 3391803) (lf 8781695105466144456742) (lf 3391803) (lf 3391803))) (node (node (lf 794653) (lf 116558702215196) (lf 794653) (lf 794653)) (node (lf 106115624304824) (lf 1135030259721961550) (lf 106115624304824) (lf 106115624304824)) (node (lf 6912794663) (lf 8707538824106122330132) (lf 6912794663) (lf 6912794663)) (node (lf 702640711203520528) (lf 8560262128882793775160) (lf 702640711203520528) (lf 702640711203520528))) (node (node (lf 15637881001) (lf 1134993975838097438) (lf 15637881001) (lf 15637881001)) (node (lf 61028197523471) (lf 882790749182656534) (lf 61028197523471) (lf 61028197523471)) (node (lf 131407344877742) (lf 6789149499130388987926) (lf 131407344877742) (lf 131407344877742)) (node (lf 810740302842593320) (lf 9076861052532334362712) (lf 810740302842593320) (lf 810740302842593320)))) (node (node (node (lf 11611119761) (lf 1080980466318344259) (lf 11611119761) (lf 11611119761)) (node (lf 9002857885867424759956) (lf 11543363628) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 794713) (lf 1044942876092203076) (lf 794713) (lf 794713)) (node (lf 9445872513899808129212) (lf 8707755005684329529380) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 118209782210711) (lf 8855148809891132719132) (lf 118209782210711) (lf 118209782210711)) (node (lf 1564851) (lf 9298077847537477845046) (lf 1564851) (lf 1564851)) (node (lf 876647) (lf 7305649321597894688782) (lf 876647) (lf 876647)) (node (lf 3162439) (lf 891820483057057840) (lf 3162439) (lf 3162439))) (node (node (lf 88255274378863047984037892) (lf 8264898036627138740254) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 42336097181701) (lf 138554572243056) (lf 42336097181701) (lf 42336097181701)) (node (lf 108807456308923179341512744) (lf 882786895388868628) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 774708756574732316) (lf 1153056756886061112) (lf 774708756574732316) (lf 774708756574732316))) (node (node (lf 11611234469) (lf 774711500119310376) (lf 11611234469) (lf 11611234469)) (node (lf 12396716463577138528272) (lf 90170355744804) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 132507124990184) (lf 7305739397988488773654) (lf 132507124990184) (lf 132507124990184)) (node (lf 1080971124496269356) (lf 1153056760375722092) (lf 1080971124496269356) (lf 1080971124496269356))))) (node (node (node (node (lf 1204363) (lf 954862087988478004) (lf 1204363) (lf 1204363)) (node (lf 26941189365777) (lf 100066832859176) (lf 26941189365777) (lf 26941189365777)) (node (lf 134704738771155) (lf 1130512369261789222) (lf 134704738771155) (lf 134704738771155)) (node (lf 1135041812513980596) (lf 9076770944255903072278) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 96217938911371) (lf 6641530507245635469328) (lf 96217938911371) (lf 96217938911371)) (node (lf 135802102669463) (lf 963865983540854830) (lf 135802102669463) (lf 135802102669463)) (node (lf 1826971) (lf 1130531064315183192) (lf 1826971) (lf 1826971)) (node (lf 3359007) (lf 1071947978161651750) (lf 3359007) (lf 3359007))) (node (node (lf 1286299) (lf 810733700068573212) (lf 1286299) (lf 1286299)) (node (lf 8389107741) (lf 123158187999296) (lf 8389107741) (lf 8389107741)) (node (lf 7047258181) (lf 9076626824669780443150) (lf 7047258181) (lf 7047258181)) (node (lf 3228003) (lf 1071984262045827120) (lf 3228003) (lf 3228003))) (node (node (lf 100616656707719) (lf 9297969747952281223198) (lf 100616656707719) (lf 100616656707719)) (node (lf 1035945575395639430) (lf 1098963530759962638) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 68726792233005) (lf 9002902902068126203924) (lf 68726792233005) (lf 68726792233005)) (node (lf 1008895937198424092) (lf 1153051260133146692) (lf 1008895937198424092) (lf 1008895937198424092)))) (node (node (node (lf 1171591) (lf 1080969474624847936) (lf 1171591) (lf 1171591)) (node (lf 3691421747) (lf 8855446054063609479208) (lf 3691421747) (lf 3691421747)) (node (lf 103366625961301253300994070) (lf 108862053597232) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7986913385) (lf 7231871364596804927524) (lf 7986913385) (lf 7986913385))) (node (node (lf 12013723795) (lf 7822230214356251344912) (lf 12013723795) (lf 12013723795)) (node (lf 466999) (lf 864790089736650804) (lf 466999) (lf 466999)) (node (lf 15101305045) (lf 1108015261108060268) (lf 15101305045) (lf 15101305045)) (node (lf 3178801) (lf 9002893904764476096550) (lf 3178801) (lf 3178801))) (node (node (lf 253981) (lf 10469572636) (lf 253981) (lf 253981)) (node (lf 12953575607) (lf 16912449608) (lf 12953575607) (lf 12953575607)) (node (lf 15369543845) (lf 9076770939857856561166) (lf 15369543845) (lf 15369543845)) (node (lf 3506553) (lf 8707746009480191049784) (lf 3506553) (lf 3506553))) (node (node (lf 31339370061861) (lf 8855301933377975222302) (lf 31339370061861) (lf 31339370061861)) (node (lf 7315497029) (lf 1062934734143586324) (lf 7315497029) (lf 7315497029)) (node (lf 9298240007367613317292) (lf 6125057705276382412822) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 954849988058832926) (lf 9076861042636729712710) (lf 954849988058832926) (lf 954849988058832926)))) (node (node (node (lf 1376400) (lf 1597512) (lf 1376400) (lf 1376400)) (node (lf 101716973740197) (lf 8265006130714777223212) (lf 101716973740197) (lf 101716973740197)) (node (lf 9076798002144061472918) (lf 1130531062167699512) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2056435) (lf 7231952429390097743908) (lf 2056435) (lf 2056435))) (node (node (lf 954862087519248530) (lf 131951059927056) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 101717040857256) (lf 9298239976024551850036) (lf 101717040857256) (lf 101717040857256)) (node (lf 15101321375) (lf 1153002877996924942) (lf 15101321375) (lf 15101321375)) (node (lf 3522875) (lf 1153052357631524902) (lf 3522875) (lf 3522875))) (node (node (lf 794689) (lf 9298167905236374257692) (lf 794689) (lf 794689)) (node (lf 140750441922744) (lf 117661971955796) (lf 140750441922744) (lf 140750441922744)) (node (lf 15638257831) (lf 7231862348601457147924) (lf 15638257831) (lf 15638257831)) (node (lf 819744752043212816) (lf 1153040264211398712) (lf 819744752043212816) (lf 819744752043212816))) (node (node (lf 11745468587) (lf 116558836432926) (lf 11745468587) (lf 11745468587)) (node (lf 5302231057) (lf 1130522263792844822) (lf 5302231057) (lf 5302231057)) (node (lf 62129856946225) (lf 8781397859094644441110) (lf 62129856946225) (lf 62129856946225)) (node (lf 11275624488) (lf 1153056759033544792) (lf 11275624488) (lf 11275624488)))) (node (node (node (lf 94568470151306) (lf 14362001475) (lf 94568470151306) (lf 94568470151306)) (node (lf 1499191) (lf 131952938975276) (lf 1499191) (lf 1499191)) (node (lf 123159866687700) (lf 1071964473856475204) (lf 123159866687700) (lf 123159866687700)) (node (lf 141304224555201) (lf 1153030367264423972) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 963870386419851410) (lf 6641584557038233780252) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1466539) (lf 8265105215404137693238) (lf 1466539) (lf 1466539)) (node (lf 1990885) (lf 8781388847497343172622) (lf 1990885) (lf 1990885)) (node (lf 3342663) (lf 1071964470836232240) (lf 3342663) (lf 3342663))) (node (node (lf 125906229469349) (lf 6715389548831227346974) (lf 125906229469349) (lf 125906229469349)) (node (lf 97926681115943859833552900) (lf 1130493675953225742) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1080992019110461608) (lf 1098959680723877908) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 810737553593761820) (lf 8781541999571487998020) (lf 810737553593761820) (lf 810737553593761820))) (node (node (lf 1433647) (lf 9297933724652820332584) (lf 1433647) (lf 1433647)) (node (lf 1728595) (lf 1130511269615927332) (lf 1728595) (lf 1728595)) (node (lf 7986913395) (lf 9076626829067826954262) (lf 7986913395) (lf 7986913395)) (lf 810743601377476654)))) (node (node (node (node (lf 1597587) (lf 12080930868) (lf 1597587) (lf 1597587)) (node (lf 35737416622097) (lf 8855301938875533361192) (lf 35737416622097) (lf 35737416622097)) (node (lf 119311307415701) (lf 1130533259983028262) (lf 119311307415701) (lf 119311307415701)) (node (lf 1135041811574325428) (lf 9003056025554968707094) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 783713206245908618) (lf 8264843985735028801552) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 9076653869361651925158) (lf 963865983540903982) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2056395) (lf 1130538760896692312) (lf 2056395) (lf 2056395)) (node (lf 3227941) (lf 7231952430489609371686) (lf 3227941) (lf 3227941))) (node (node (lf 1286173) (lf 98966515908636) (lf 1286173) (lf 1286173)) (node (lf 16980123837) (lf 1080976068271767624) (lf 16980123837) (lf 16980123837)) (node (lf 7852564549) (lf 8707745986390446866446) (lf 7852564549) (lf 7852564549)) (node (lf 3228009) (lf 1071986461069115440) (lf 3228009) (lf 3228009))) (node (node (lf 6715398561535624495238) (lf 7527091324072197799966) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 57729259987013) (lf 698140415546802196) (lf 57729259987013) (lf 57729259987013)) (node (lf 139104127639725) (lf 9002983966861419020308) (lf 139104127639725) (lf 139104127639725)) (node (lf 1080971123422527516) (lf 8560262136579375169606) (lf 1080971123422527516) (lf 1080971123422527516)))) (node (node (node (lf 10134610055) (lf 13087801408) (lf 10134610055) (lf 10134610055)) (node (lf 12282388627) (lf 138549740404776) (lf 12282388627) (lf 12282388627)) (node (lf 119311441748119) (lf 138004279394352) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986815033) (lf 8781397866791225835556) (lf 7986815033) (lf 7986815033))) (node (node (lf 3557007381) (lf 100065222246416) (lf 3557007381) (lf 3557007381)) (node (lf 3825639465) (lf 954862082686779444) (lf 3825639465) (lf 3825639465)) (node (lf 14832804045) (lf 1130538762373087342) (lf 14832804045) (lf 14832804045)) (node (lf 3391797) (lf 8707755006783841157158) (lf 3391797) (lf 3391797))) (node (node (lf 253969) (lf 112160655638556) (lf 253969) (lf 253969)) (node (lf 12819292319) (lf 117661435084876) (lf 12819292319) (lf 12819292319)) (node (lf 7986815079) (lf 1153049057485979662) (lf 7986815079) (lf 7986815079)) (node (lf 3391869) (lf 1153029269094957112) (lf 3391869) (lf 3391869))) (node (node (lf 101716168335525) (lf 10603790366) (lf 101716168335525) (lf 101716168335525)) (node (lf 15906480331) (lf 738675561106538518) (lf 15906480331) (lf 15906480331)) (node (lf 13503521126143398363182) (lf 7305649325995941199894) (lf 13503521126143398363182) (lf 13503521126143398363182)) (node (lf 1134996726899245086) (lf 1153055658313941062) (lf 1134996726899245086) (lf 1134996726899245086)))) (node (node (node (lf 1663115) (lf 1080976073842098252) (lf 1663115) (lf 1663115)) (node (lf 103916265447589) (lf 1080958476085690412) (lf 103916265447589) (lf 103916265447589)) (node (lf 5973401685) (lf 1130537659237564472) (lf 5973401685) (lf 5973401685)) (node (lf 14020088513050675347516) (lf 8707691955289546227748) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 5838725143) (lf 6420178592157042720796) (lf 5838725143) (lf 5838725143)) (node (lf 516139) (lf 7896071254737473241142) (lf 516139) (lf 516139)) (node (lf 141302345490649) (lf 6789077437138304417806) (lf 141302345490649) (lf 141302345490649)) (node (lf 3440961) (lf 891813885987192880) (lf 3440961) (lf 3440961))) (node (node (lf 1351843) (lf 138548935098396) (lf 1351843) (lf 1351843)) (node (lf 614467) (lf 9298239993616737894484) (lf 614467) (lf 614467)) (node (lf 16577781959) (lf 8707601874500905631764) (lf 16577781959) (lf 16577781959)) (node (lf 1080943082922860560) (lf 1153049060304551992) (lf 1080943082922860560) (lf 1080943082922860560))) (node (node (lf 15772016811) (lf 9298239963929923944478) (lf 15772016811) (lf 15772016811)) (node (lf 6510206993) (lf 1130533258909286422) (lf 6510206993) (lf 6510206993)) (node (lf 7584194665) (lf 972859988790083606) (lf 7584194665) (lf 7584194665)) (node (lf 819749701120606252) (lf 1153052362060709992) (lf 819749701120606252) (lf 819749701120606252)))) (node (node (node (lf 1171471) (lf 15033720928) (lf 1171471) (lf 1171471)) (node (lf 65424633258023) (lf 819750794525327406) (lf 65424633258023) (lf 65424633258023)) (node (lf 680011) (lf 140754334285892) (lf 680011) (lf 680011)) (node (lf 141304157438144) (lf 1153040262869221412) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 188437) (lf 7895963154052764991516) (lf 188437) (lf 188437)) (node (lf 2056363) (lf 105558351347776) (lf 2056363) (lf 2056363)) (node (lf 1990887) (lf 7231871352502177021966) (lf 1990887) (lf 1990887)) (node (lf 3244369) (lf 1044943972181000240) (lf 3244369) (lf 3244369))) (node (node (lf 1026919682362613922) (lf 8264916051025648255006) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 125358017388738) (lf 137998239137806) (lf 125358017388738) (lf 125358017388738)) (node (lf 131957033566376) (lf 7305739396888977145876) (lf 131957033566376) (lf 131957033566376)) (node (lf 864780749122306076) (lf 8560262135479863541828) (lf 864780749122306076) (lf 864780749122306076))) (node (node (lf 61026049777679) (lf 7895990182247599030312) (lf 61026049777679) (lf 61026049777679)) (node (lf 14295916691) (lf 1044925283906158628) (lf 14295916691) (lf 14295916691)) (node (lf 16577880243) (lf 8707745990788493377558) (lf 16577880243) (lf 16577880243)) (lf 918841538044854318)))) (node (node (node (node (lf 4630814725) (lf 12215148598) (lf 4630814725) (lf 4630814725)) (node (lf 62125695672361) (lf 11274879016) (lf 62125695672361) (lf 62125695672361)) (node (lf 8117540287063797563540) (lf 1130537658029604902) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 135805995245751) (lf 9076861016248450646038) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 3288473615) (lf 711647911196475408) (lf 3288473615) (lf 3288473615)) (node (lf 9076653868811560468630) (lf 8855392014166615818286) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510321749) (lf 1130534363923857512) (lf 6510321749) (lf 6510321749)) (node (lf 3211559) (lf 8707691956389057855526) (lf 3211559) (lf 3211559))) (node (node (lf 1302559) (lf 864776895597117468) (lf 1302559) (lf 1302559)) (node (lf 12684992669) (lf 131948912164936) (lf 12684992669) (lf 12684992669)) (node (lf 16443580645) (lf 7969885230639977381902) (lf 16443580645) (lf 16443580645)) (node (lf 3244399) (lf 1099009158747635760) (lf 3244399) (lf 3244399))) (node (node (lf 8486322024707295297670) (lf 9297978755151535980574) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5973286981) (lf 85222083657748) (lf 5973286981) (lf 5973286981)) (node (lf 132507057627309) (lf 9076843000750429503508) (lf 132507057627309) (lf 132507057627309)) (node (lf 10469531676) (lf 1153040265150922822) (lf 10469531676) (lf 10469531676)))) (node (node (node (lf 13355901063) (lf 13086867528) (lf 13355901063) (lf 13355901063)) (node (lf 1482805) (lf 8855220876281263800364) (lf 1482805) (lf 1482805)) (node (lf 119311441649815) (lf 138004682096688) (lf 119311441649815) (lf 119311441649815)) (node (lf 7852466233) (lf 891802890870849572) (lf 7852466233) (lf 7852466233))) (node (node (lf 46732801187861) (lf 9664266256) (lf 46732801187861) (lf 46732801187861)) (node (lf 532537) (lf 9298077846437966217268) (lf 532537) (lf 532537)) (node (lf 14832738461) (lf 140754334679156) (lf 14832738461) (lf 14832738461)) (node (lf 3359031) (lf 8560262118987189125158) (lf 3359031) (lf 3359031))) (node (node (lf 6509813777) (lf 10469621788) (lf 6509813777) (lf 6509813777)) (node (lf 4362543153) (lf 138552156323916) (lf 4362543153) (lf 4362543153)) (node (lf 7449927751) (lf 6051207677487115059220) (lf 7449927751) (lf 7449927751)) (node (lf 3506557) (lf 8781541992974418231352) (lf 3506557) (lf 3506557))) (node (node (lf 15637749927) (lf 9298077834343338311710) (lf 15637749927) (lf 15637749927)) (node (lf 1062970472097464516) (lf 82471626866710) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1080995317913796782) (lf 8781388851895389683734) (lf 1080995317913796782) (lf 1080995317913796782)) (node (lf 13087522846) (lf 9003056061838852423768) (lf 13087522846) (lf 13087522846)))) (node (node (node (lf 11611021451) (lf 13691805772) (lf 11611021451) (lf 11611021451)) (node (lf 134702591025301) (lf 112161729380396) (lf 134702591025301) (lf 134702591025301)) (node (lf 6510288981) (lf 891820488761327684) (lf 6510288981) (lf 6510288981)) (node (lf 141304224719085) (lf 8560172045895129923620) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 118208171532435) (lf 711654508266242076) (lf 118208171532435) (lf 118208171532435)) (node (lf 1548467) (lf 100060793208886) (lf 1548467) (lf 1548467)) (node (lf 1153045214564942040) (lf 6125057700878335901710) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3178821) (lf 1071957873766367280) (lf 3178821) (lf 3178821))) (node (node (lf 29140078370853) (lf 7084306415907579953182) (lf 29140078370853) (lf 29140078370853)) (node (lf 1663171) (lf 138552827412566) (lf 1663171) (lf 1663171)) (node (lf 1908841) (lf 7305658332095684329492) (lf 1908841) (lf 1908841)) (node (lf 13087408144) (lf 9003083065844430651448) (lf 13087408144) (lf 13087408144))) (node (node (lf 33538393350181) (lf 6641602578033813061672) (lf 33538393350181) (lf 33538393350181)) (node (lf 5167980561) (lf 1130537656955863062) (lf 5167980561) (lf 5167980561)) (node (lf 132507192107241) (lf 1098960780235505686) (lf 132507192107241) (lf 132507192107241)) (node (lf 918841537910636588) (lf 9003083094431732973676) (lf 918841537910636588) (lf 918841537910636588)))) (node (node (node (lf 81605370651179753903570950) (lf 1135039055815114819) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 93696104703966975552176150) (lf 100067235512366) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1827037) (lf 1130531063107223622) (lf 1827037) (lf 1827037)) (node (lf 3350935) (lf 9076861023945032040484) (lf 3350935) (lf 3350935))) (node (node (lf 729111) (lf 8264916049926136627228) (lf 729111) (lf 729111)) (node (lf 4362575925) (lf 112163071557696) (lf 4362575925) (lf 4362575925)) (node (lf 1925315) (lf 1153012773601722382) (lf 1925315) (lf 1925315)) (node (lf 3490133) (lf 1107994367903711280) (lf 3490133) (lf 3490133))) (node (node (lf 88858040197222780681601030) (lf 7084333437505344225310) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 56630687899719) (lf 891797947900542990) (lf 56630687899719) (lf 56630687899719)) (node (lf 15906726059) (lf 7305793440084505690132) (lf 15906726059) (lf 15906726059)) (node (lf 918820090991370268) (lf 9076770969544670511172) (lf 918820090991370268) (lf 918820090991370268))) (node (node (lf 131403384938639) (lf 7822230227550390878248) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327403610181) (lf 1130534359360454692) (lf 64327403610181) (lf 64327403610181)) (node (lf 8389566517) (lf 7969885235038023893014) (lf 8389566517) (lf 8389566517)) (lf 11678277678))))) (node (node (node (node (node (lf 1204359) (lf 98966985834548) (lf 1204359) (lf 1204359)) (node (lf 1071961176664227982) (lf 819747495990444072) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 102762974726248130400632852) (lf 137999849750566) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139104664330421) (lf 8560262110191096102934) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 87420906365063) (lf 16912449603) (lf 87420906365063) (lf 87420906365063)) (node (lf 135802505339063) (lf 8265006131814288850990) (lf 135802505339063) (lf 135802505339063)) (node (lf 1827027) (lf 1130537660177088582) (lf 1827027) (lf 1827027)) (node (lf 3326223) (lf 891803990382477350) (lf 3326223) (lf 3326223))) (node (node (lf 237595) (lf 8264925057125391384604) (lf 237595) (lf 237595)) (node (lf 4094074909) (lf 9298113881832055013440) (lf 4094074909) (lf 4094074909)) (node (lf 1876069) (lf 7231952417295469838350) (lf 1876069) (lf 1876069)) (node (lf 3440987) (lf 1108004263508508720) (lf 3440987) (lf 3440987))) (node (node (lf 100617059377319) (lf 810734799580200990) (lf 100617059377319) (lf 100617059377319)) (node (lf 126458200121538) (lf 1130533258372415502) (lf 126458200121538) (lf 126458200121538)) (node (lf 68727060930637) (lf 7969885233938512265236) (lf 68727060930637) (lf 68727060930637)) (node (lf 954848888547205148) (lf 9076843027138708570180) (lf 954848888547205148) (lf 954848888547205148)))) (node (node (node (lf 2617434119) (lf 954870336271843392) (lf 2617434119) (lf 2617434119)) (node (lf 91882494582086001678942224) (lf 116559507521576) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 48934106488855) (lf 138001057775664) (lf 48934106488855) (lf 48934106488855)) (node (lf 1112522164304265398) (lf 1153056754604359702) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 10134659219) (lf 94567664025616) (lf 10134659219) (lf 10134659219)) (node (lf 4362543159) (lf 131953073193006) (lf 4362543159) (lf 4362543159)) (node (lf 8389369933) (lf 1130534364192292972) (lf 8389369933) (lf 8389369933)) (node (lf 3440941) (lf 7969876236634862157862) (lf 3440941) (lf 3440941))) (node (node (lf 999903581552459926) (lf 105563585773596) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4362592303) (lf 14362001480) (lf 4362592303) (lf 4362592303)) (node (lf 15906676901) (lf 8560262105793049591822) (lf 15906676901) (lf 15906676901)) (node (lf 3408249) (lf 7305793459875714990136) (lf 3408249) (lf 3408249))) (node (node (lf 31339370061863) (lf 7822284265248361283614) (lf 31339370061863) (lf 31339370061863)) (node (lf 13758980235) (lf 1130512368053829652) (lf 13758980235) (lf 13758980235)) (node (lf 8855504637150434525356) (lf 9076870022348193775636) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 864780749256523806) (lf 1153049061244076102) (lf 864780749256523806) (lf 864780749256523806)))) (node (node (node (lf 11275468934) (lf 138551552344136) (lf 11275468934) (lf 11275468934)) (node (lf 93091568025198314593337380) (lf 98967589650476) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8191327264458147414166) (lf 1130511270958104632) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1693417238545760312) (lf 1098968476816900132) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 98966516703378) (lf 116557896908816) (lf 98966516703378) (lf 98966516703378)) (node (lf 106115288703145) (lf 117659824472116) (lf 106115288703145) (lf 106115288703145)) (node (lf 6376054815) (lf 7231790287708884205582) (lf 6376054815) (lf 6376054815)) (node (lf 3440955) (lf 9076843010646034153510) (lf 3440955) (lf 3440955))) (node (node (lf 4362313745) (lf 8855401011470265925660) (lf 4362313745) (lf 4362313745)) (node (lf 1153027620231151800) (lf 15033172046) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16040927463) (lf 6125057704176870785044) (lf 16040927463) (lf 16040927463)) (node (lf 734173610343907344) (lf 8781623057767711047736) (lf 734173610343907344) (lf 734173610343907344))) (node (node (lf 1044936279962468516) (lf 10603839518) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 5302231113) (lf 1130511268676403222) (lf 5302231113) (lf 5302231113)) (node (lf 1974385) (lf 7305658333195195957270) (lf 1974385) (lf 1974385)) (node (lf 1008898686447255592) (lf 9076870059731589120088) (lf 1008898686447255592) (lf 1008898686447255592)))) (node (node (node (lf 13758603409) (lf 1135023665269669972) (lf 13758603409) (lf 13758603409)) (node (lf 9002839869819446395028) (lf 116559775957036) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 729161) (lf 1130531062973005892) (lf 729161) (lf 729161)) (node (lf 9335178535360133824700) (lf 8781541981979301953572) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 118209782145159) (lf 9297870667660967264284) (lf 118209782145159) (lf 118209782145159)) (node (lf 1564843) (lf 963870381587415094) (lf 1564843) (lf 1564843)) (node (lf 106994141370981130044981282) (lf 7969732108252646506510) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3211591) (lf 972885277557686320) (lf 3211591) (lf 3211591))) (node (node (lf 88255274414891845003001860) (lf 8855193846986918133790) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 97926681115943860034904130) (lf 698140415144149006) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 132506789404841) (lf 891794094777827348) (lf 132506789404841) (lf 132506789404841)) (node (lf 878296495806578716) (lf 7969885260326791331908) (lf 878296495806578716) (lf 878296495806578716))) (node (node (lf 15906218155) (lf 7895981175048344272936) (lf 15906218155) (lf 15906218155)) (node (lf 12396716473472877428752) (lf 137999715532836) (lf 12396716473472877428752) (lf 12396716473472877428752)) (node (lf 140753663541484) (lf 7969822184643240591382) (lf 140753663541484) (lf 140753663541484)) (node (lf 1135001675037114412) (lf 1153056760509939822) (lf 1135001675037114412) (lf 1135001675037114412))))) (node (node (node (node (lf 1335435) (lf 1008905283517022260) (lf 1335435) (lf 1335435)) (node (lf 62125695688749) (lf 7527136365566029725736) (lf 62125695688749) (lf 62125695688749)) (node (lf 119311307530389) (lf 1130522264866586662) (lf 119311307530389) (lf 119311307530389)) (node (lf 1135041812513849524) (lf 1153040261929697302) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 96217938911367) (lf 7084252365015470014480) (lf 96217938911367) (lf 96217938911367)) (node (lf 135801968418967) (lf 11677532206) (lf 135801968418967) (lf 135801968418967)) (node (lf 1728715) (lf 1062968269717995608) (lf 1728715) (lf 1728715)) (node (lf 3490079) (lf 1098969576328527910) (lf 3490079) (lf 3490079))) (node (node (lf 1302683) (lf 7822230220953321111580) (lf 1302683) (lf 1302683)) (node (lf 12953559221) (lf 9298239982621621616704) (lf 12953559221) (lf 12953559221)) (node (lf 7047258149) (lf 7305793436785970806798) (lf 7047258149) (lf 7047258149)) (node (lf 3309923) (lf 1099005860212703280) (lf 3309923) (lf 3309923))) (node (node (lf 127004935774343) (lf 98966650126366) (lf 127004935774343) (lf 127004935774343)) (node (lf 1035945575395639430) (lf 1130538755930636302) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 110016382146554406048989228) (lf 9076689878363098628116) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 1008913529384468508) (lf 1153052359644790852) (lf 1008913529384468508) (lf 1008913529384468508)))) (node (node (node (lf 1237127) (lf 1135012670153392192) (lf 1237127) (lf 1237127)) (node (lf 12282405043) (lf 123156577386536) (lf 12282405043) (lf 12282405043)) (node (lf 103367511432038939215151126) (lf 138001997414448) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986913369) (lf 7305658340891777351716) (lf 7986913369) (lf 7986913369))) (node (node (lf 14161207443) (lf 9297969740255699828752) (lf 14161207443) (lf 14161207443)) (node (lf 4362543157) (lf 7822284277342989189172) (lf 4362543157) (lf 4362543157)) (node (lf 15101305037) (lf 1130538762238869612) (lf 15101305037) (lf 15101305037)) (node (lf 3211569) (lf 1153029267886997542) (lf 3211569) (lf 3211569))) (node (node (lf 2080612369) (lf 918820091125661724) (lf 2080612369) (lf 2080612369)) (node (lf 12953575599) (lf 1008918473160114252) (lf 12953575599) (lf 12953575599)) (node (lf 9003074085041038983332) (lf 1153040261392826382) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3187075) (lf 8781532985775163473976) (lf 3187075) (lf 3187075))) (node (node (lf 57727649128485) (lf 105563719991326) (lf 57727649128485) (lf 57727649128485)) (node (lf 12249124504285601153092) (lf 1130537656821645332) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1957999) (lf 738672805482364950) (lf 1957999) (lf 1957999)) (node (lf 954870333990141982) (lf 1153051260267364422) (lf 954870333990141982) (lf 954870333990141982)))) (node (node (node (lf 1138699) (lf 112155421147203) (lf 1138699) (lf 1138699)) (node (lf 101716973740181) (lf 8855301941074556616748) (lf 101716973740181) (lf 101716973740181)) (node (lf 9076798001593970114710) (lf 1130534360702631992) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056427) (lf 7305739405685070168100) (lf 2056427) (lf 2056427))) (node (node (lf 116560313417877) (lf 138548129792016) (lf 116560313417877) (lf 116560313417877)) (node (lf 105565532897448) (lf 131953475846196) (lf 105565532897448) (lf 105565532897448)) (node (lf 14967038111) (lf 6051207674188580175886) (lf 14967038111) (lf 14967038111)) (node (lf 3350935) (lf 1153055656166457382) (lf 3350935) (lf 3350935))) (node (node (lf 6510092305) (lf 123155772080156) (lf 6510092305) (lf 6510092305)) (node (lf 140750441906360) (lf 8855446078252865290324) (lf 140750441906360) (lf 140750441906360)) (node (lf 16577847527) (lf 7305649324896429572116) (lf 16577847527) (lf 16577847527)) (node (lf 864780748316999696) (lf 8781695115361749106744) (lf 864780748316999696) (lf 864780748316999696))) (node (node (lf 11611234443) (lf 117658348077086) (lf 11611234443) (lf 11611234443)) (node (lf 6510207049) (lf 1044920335768289302) (lf 6510207049) (lf 6510207049)) (node (lf 7584211049) (lf 828744798566744086) (lf 7584211049) (lf 7584211049)) (node (lf 783720904101576748) (lf 8781713156148537688168) (lf 783720904101576748) (lf 783720904101576748)))) (node (node (node (lf 112160656195722) (lf 14362894422) (lf 112160656195722) (lf 112160656195722)) (node (lf 31339772698647) (lf 138550008840236) (lf 31339772698647) (lf 31339772698647)) (node (lf 14564376788) (lf 1130534361507938372) (lf 14564376788) (lf 14564376788)) (node (lf 141303419248833) (lf 8560262117887677497380) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 963870385950048390) (lf 7084306414808068325404) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1466523) (lf 117659958689846) (lf 1466523) (lf 1466523)) (node (lf 1876163) (lf 9002749776382260445198) (lf 1876163) (lf 1876163)) (node (lf 3457357) (lf 1098986069003108400) (lf 3457357) (lf 3457357))) (node (node (lf 810742502202319010) (lf 7084324430306089467934) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 125908377247941) (lf 747682759824424974) (lf 125908377247941) (lf 125908377247941)) (node (lf 1080992019110461608) (lf 1107966880112836628) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 878300893853155356) (lf 9002902928456405270596) (lf 878300893853155356) (lf 878300893853155356))) (node (node (lf 26941189316623) (lf 6715398561528040243240) (lf 26941189316623) (lf 26941189316623)) (node (lf 5839167571) (lf 891802896575283236) (lf 5839167571) (lf 5839167571)) (node (lf 16577896691) (lf 1153022669743390742) (lf 16577896691) (lf 16577896691)) (lf 864786796906020910)))) (node (node (node (node (lf 873787397950750854) (lf 12080144436) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 62126769446959) (lf 9298023796645367906344) (lf 62126769446959) (lf 62126769446959)) (node (lf 134704738771093) (lf 1071947981182058534) (lf 134704738771093) (lf 134704738771093)) (node (lf 2023543) (lf 9076843001849941131286) (lf 2023543) (lf 2023543))) (node (node (lf 783713206245908614) (lf 85771570872336) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 9076653869361651925142) (lf 1008901980485697582) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1663131) (lf 140754334449752) (lf 1663131) (lf 1663131)) (node (lf 3309861) (lf 7305739406784581795878) (lf 3309861) (lf 3309861))) (node (node (lf 10478164998020038606868) (lf 7896026204447548293148) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12685058221) (lf 13690830920) (lf 12685058221) (lf 12685058221)) (node (lf 7852564517) (lf 8781532962685419290638) (lf 7852564517) (lf 7852564517)) (node (lf 3195245) (lf 1099008059235991600) (lf 3195245) (lf 3195245))) (node (node (lf 8486322024707362447522) (lf 819741998834958366) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 5973286983) (lf 738675560972320788) (lf 5973286983) (lf 5973286983)) (node (lf 132507057823917) (lf 8707908119275567382548) (lf 132507057823917) (lf 132507057823917)) (node (lf 1134996726765027356) (lf 8707836089169320017990) (lf 1134996726765027356) (lf 1134996726765027356)))) (node (node (node (lf 11208351879) (lf 112161125400648) (lf 11208351879) (lf 11208351879)) (node (lf 16308953267) (lf 783720898397323308) (lf 16308953267) (lf 16308953267)) (node (lf 122610110881991) (lf 138004547862576) (lf 122610110881991) (lf 122610110881991)) (node (lf 7986683961) (lf 1153012775078117412) (lf 7986683961) (lf 7986683961))) (node (node (lf 5704491029) (lf 8265006115321614434320) (lf 5704491029) (lf 5704491029)) (node (lf 466997) (lf 1135006070465953844) (lf 466997) (lf 466997)) (node (lf 16980353237) (lf 140754334629998) (lf 16980353237) (lf 16980353237)) (node (lf 3424565) (lf 8781541983078813581350) (lf 3424565) (lf 3424565))) (node (node (lf 532511) (lf 963856087936253980) (lf 532511) (lf 532511)) (node (lf 12819226783) (lf 9298167931624653324364) (lf 12819226783) (lf 12819226783)) (node (lf 7047274567) (lf 9076861011850404134926) (lf 7047274567) (lf 7047274567)) (node (lf 3416479) (lf 7969885253729721565240) (lf 3416479) (lf 3416479))) (node (node (lf 11342766245) (lf 7822338308443889827870) (lf 11342766245) (lf 11342766245)) (node (lf 130306960629957) (lf 747682760361295894) (lf 130306960629957) (lf 130306960629957)) (node (lf 132507192090799) (lf 7969732112650693017622) (lf 132507192090799) (lf 132507192090799)) (node (lf 1134993975838007326) (lf 1153056757825585222) (lf 1134993975838007326) (lf 1134993975838007326)))) (node (node (node (lf 11476787339) (lf 1135019269370642508) (lf 11476787339) (lf 11476787339)) (node (lf 103916265447573) (lf 11543314476) (lf 103916265447573) (lf 103916265447573)) (node (lf 6510288983) (lf 1130538758749208632) (lf 6510288983) (lf 6510288983)) (node (lf 14020088513050675216444) (lf 9002839860469435924516) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 5838921751) (lf 6641539521041959993372) (lf 5838921751) (lf 5838921751)) (node (lf 417835) (lf 8265006136212335362102) (lf 417835) (lf 417835)) (node (lf 141302345474265) (lf 8707538820807587446798) (lf 141302345474265) (lf 141302345474265)) (node (lf 3473729) (lf 972878680487821360) (lf 3473729) (lf 3473729))) (node (node (lf 1368227) (lf 6346436652957855711262) (lf 1368227) (lf 1368227)) (node (lf 680003) (lf 131955623329876) (lf 680003) (lf 680003)) (node (lf 16577781927) (lf 1153011674492731412) (lf 16577781927) (lf 16577781927)) (node (lf 1134996725959720976) (lf 8781713129760258621496) (lf 1134996725959720976) (lf 1134996725959720976))) (node (node (lf 8633859947400709554314) (lf 131951999451166) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7583948817) (lf 1071941933532561430) (lf 7583948817) (lf 7583948817)) (node (lf 62129722695729) (lf 1044917583901753366) (lf 62129722695729) (lf 62129722695729)) (node (lf 864785697394393132) (lf 9076897090125446414440) (lf 864785697394393132) (lf 864785697394393132)))) (node (node (node (lf 25840603766799) (lf 15033172035) (lf 25840603766799) (lf 25840603766799)) (node (lf 65424633159703) (lf 819750794927980590) (lf 65424633159703) (lf 65424633159703)) (node (lf 1007699) (lf 972886381565771846) (lf 1007699) (lf 1007699)) (node (lf 1157563658807279808) (lf 8707908128071660404772) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 3825393685) (lf 8264898035527627112476) (lf 3825393685) (lf 3825393685)) (node (lf 2056347) (lf 12885491776) (lf 2056347) (lf 2056347)) (node (lf 1892547) (lf 7305658328797149446158) (lf 1892547) (lf 1892547)) (node (lf 3342673) (lf 1062958370958917680) (lf 3342673) (lf 3342673))) (node (node (lf 1026919682631049378) (lf 8855211861385427648542) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 125358554259650) (lf 1130504671069667342) (lf 125358554259650) (lf 125358554259650)) (node (lf 7449976939) (lf 8707691946493453205524) (lf 7449976939) (lf 7449976939)) (node (lf 878307490923020316) (lf 8707836088069808390212) (lf 878307490923020316) (lf 878307490923020316))) (node (node (lf 91277957943850287122169870) (lf 8264925063722461151272) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16309215443) (lf 1130531060825522212) (lf 16309215443) (lf 16309215443)) (node (lf 9224480056519836713138) (lf 9002893895968383074326) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 1008901984982138926)))) (node (node (node (node (lf 1105927) (lf 13087719478) (lf 1105927) (lf 1105927)) (node (lf 62126769446957) (lf 9298077839840896450600) (lf 62126769446957) (lf 62126769446957)) (node (lf 9003002018649834406036) (lf 1130538757541249062) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 135805189939383) (lf 9076870023447705403414) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 139279) (lf 8264852992934283558928) (lf 139279) (lf 139279)) (node (lf 1515577) (lf 8855401021365870575662) (lf 1515577) (lf 1515577)) (node (lf 8389402717) (lf 1130537662458789992) (lf 8389402717) (lf 8389402717)) (node (lf 3227943) (lf 9002839861568947552294) (lf 3227943) (lf 3227943))) (node (node (lf 2080563215) (lf 7822284264148849655836) (lf 2080563215) (lf 2080563215)) (node (lf 16980091053) (lf 639048) (lf 16980091053) (lf 16980091053)) (node (lf 15638241477) (lf 8560181040999756775438) (lf 15638241477) (lf 15638241477)) (node (lf 3342703) (lf 140753461166128) (lf 3342703) (lf 3342703))) (node (node (lf 1384489) (lf 100066161770526) (lf 1384489) (lf 1384489)) (node (lf 7047028805) (lf 137998641790996) (lf 7047028805) (lf 7047028805)) (node (lf 139104127590573) (lf 1153049057888632852) (lf 139104127590573) (lf 139104127590573)) (node (lf 13087506460) (lf 8707908146763358076998) (lf 13087506460) (lf 13087506460)))) (node (node (node (lf 13356032135) (lf 116559171977288) (lf 13356032135) (lf 13356032135)) (node (lf 31339638464533) (lf 7084360466799689891884) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804250415255) (lf 134150821412912) (lf 135804250415255) (lf 135804250415255)) (node (lf 7047159865) (lf 972867685371478052) (lf 7047159865) (lf 7047159865))) (node (node (lf 99516339626131) (lf 112159850332176) (lf 99516339626131) (lf 99516339626131)) (node (lf 466985) (lf 112162266251316) (lf 466985) (lf 466985)) (node (lf 16980353181) (lf 140754334695542) (lf 16980353181) (lf 16980353181)) (node (lf 3408183) (lf 8781623047872106397734) (lf 3408183) (lf 3408183))) (node (node (lf 6510092319) (lf 8265096193911231774748) (lf 6510092319) (lf 6510092319)) (node (lf 11806208975238779568176) (lf 1080980466318344270) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7449927719) (lf 675621311187435540) (lf 7449927719) (lf 7449927719)) (node (lf 3539325) (lf 9002902921859335503928) (lf 3539325) (lf 3539325))) (node (node (lf 12416524453) (lf 112160789856286) (lf 12416524453) (lf 12416524453)) (node (lf 7449731143) (lf 137998776008726) (lf 7449731143) (lf 7449731143)) (node (lf 1080995317913796782) (lf 9002749780780306956310) (lf 1080995317913796782) (lf 1080995317913796782)) (node (lf 774711505823563816) (lf 9076843038133824847960) (lf 774711505823563816) (lf 774711505823563816)))) (node (node (node (lf 13758505099) (lf 639043) (lf 13758505099) (lf 13758505099)) (node (lf 134702322458773) (lf 1008900880974069804) (lf 134702322458773) (lf 134702322458773)) (node (lf 5973385289) (lf 1130512371275055172) (lf 5973385289) (lf 5973385289)) (node (lf 141304224653501) (lf 1153029267752779812) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 118209782145171) (lf 7822131141761518780444) (lf 118209782145171) (lf 118209782145171)) (node (lf 1548459) (lf 963870381587365942) (lf 1548459) (lf 1548459)) (node (lf 140752589668572) (lf 738668407435853838) (lf 140752589668572) (lf 140752589668572)) (node (lf 3195205) (lf 1098979471933243440) (lf 3195205) (lf 3195205))) (node (node (lf 29140078338053) (lf 756691603649003550) (lf 29140078338053) (lf 29140078338053)) (node (lf 1728707) (lf 9298240000213807661152) (lf 1728707) (lf 1728707)) (node (lf 7584161865) (lf 8781397857995132813332) (lf 7584161865) (lf 7584161865)) (node (lf 878288799225069596) (lf 1153052358839484472) (lf 878288799225069596) (lf 878288799225069596))) (node (node (lf 59926672416805) (lf 6715389554328785485864) (lf 59926672416805) (lf 59926672416805)) (node (lf 7583932433) (lf 140754333909014) (lf 7583932433) (lf 7583932433)) (node (lf 141303419363565) (lf 1107967979624464406) (lf 141303419363565) (lf 141303419363565)) (node (lf 1008900885470511148) (lf 9076870070726705397868) (lf 1008900885470511148) (lf 1008900885470511148)))) (node (node (node (lf 81605370723237347941498886) (lf 16107462768) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 93696104730989123407757334) (lf 864786790799114286) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1810643) (lf 1062958374113345606) (lf 1810643) (lf 1810643)) (node (lf 3449251) (lf 1153052357497307172) (lf 3449251) (lf 3449251))) (node (node (lf 466965) (lf 8855211860285916020764) (lf 466965) (lf 466965)) (node (lf 4362575917) (lf 963875879145553984) (lf 4362575917) (lf 4362575917)) (node (lf 1925283) (lf 882783596853985294) (lf 1925283) (lf 1925283)) (node (lf 3539285) (lf 140750776483888) (lf 3539285) (lf 3539285))) (node (node (lf 88859811120685952419553314) (lf 783713201815928862) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 98531217785703672605851654) (lf 1130512367651176462) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040943819) (lf 8560172037099036901396) (lf 16040943819) (lf 16040943819)) (node (lf 918841536836894748) (lf 1153040265016705092) (lf 918841536836894748) (lf 918841536836894748))) (node (node (lf 855780147877691534) (lf 8264952085320225423400) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 48933972254741) (lf 1130537657895387172) (lf 48933972254741) (lf 48933972254741)) (node (lf 7852433461) (lf 8560181045397803286550) (lf 7852433461) (lf 7852433461)) (lf 11677491246))))))
set_option maxRecDepth 524288 in
private def p26701 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15340de9126a27f09bc0c1512b86b244aa89ec43f051a03b289dc25d082e184212bc25d05a1093e12b824f05f142be0a990aea27315dc2c751378a96416a89ac3f5093144ce27b84f9002d44c614182f8a25f07b404950f186a609dc8789111220b4414375512d87720ecc24c512b87760dd2894c1570335449e28f8570a24b003403950af8a8642ba891c28b033544862ee85470b7d447e87c85a2a23b146c2b5511b8a9a15aa88cc5ef0cba182a88bc5e1012d033608c80cca22b17bc31051138bc215aa888c1530a8a060a83ac54d20e90dde1ac851f06ed443e375910503014436005852908260dda885c6df0dcd44260039107882e097406551058e121a82881c489077944062a7901b21ff13ec2de50fd8a9e18ac21cc4fb0b8910d621c8435093143ee0f88180a1f313ec30550f786a214541fe836a889b0d6c1bb444b8896121c22650f5807e413a1ffc3ff06d543ce294841321193fde1ac8ff6a1e315042158380871b00bc024429b8aaa00cc1c6429985320b9414d50cd814a4332877c51d0ae143ae0a990ea80f7054c0f7818100f643b634f86858e461a12875c539004e060a1c3c35b070d43a60e2804c84d700e41c5426784d60b7413350e7895a132c26d5035807e40d2872c43b070d438e28f856a8c2b010c078c00500e103b6078800701d905be0aa816e8c1f029c06345ad8c2a13b430745a98b5a13ac2d450e18cd2137a86fc1e30e761aa639086a8960f17f42ff8b06a1bb0a4414681c6a1b7014403650d98b8a1792094c2e105b61334094419d866a0cdc0ce50d7826a05243d350d586660a4a869c0a701d5434627484eb0b79433e0288092a19b014403846298c9619d2312c62509ea18a285fc1410296253a804c10f20121262060c0c1217d432e0ab90c98aae0672863c32f2085431609a89aea1870b9c0f550c182961b6e0a48b0c89c7052c86044e189c611f427046cd85b21b6c36650c1826a050447150bf8972046a85ec4e90b7942ee09a814b029226aa85cc6230c420a4422350b7865e16f283dc14b20f542d626684daa167052409a814111b102460288090a1633fac06350af84e2060a856c32f068942ae0f685bea15300242824fc98a8a0dfe1a9837e9ec33d8431d86391e953d867b0863f1f91429e2a885baa14b0d4c0158380a14708bc17c462f8c6218bc7a250a182ae154c282509f8372154c0188198915f427c45785fb1159427e2fe85ff11894276205908c8d631c8c358509b8aca060484cc5c10e211cbe39786aca12f1b943785095988218b46215093839a07fa5d7cc55047e2eba848c403211f1ce437cc72b0df142361ac83768be7141432685f30931422e15e82ad15b14226193833e8e531ce4321867f8cfe1ca21b4c35106d11b9639786e482cb05440b246558c921952843c02f0089194e3248652a10b113c2374ba9975203d40178bcea05b19241848654881b151c2b5425184a2177c291865d0b4a168c339840d05d201a4810902d0c19103632e85df0ce2135c26a86730a4601a41da85f10c161834206849905d640b22f8c64d0be109462ef85230cba16942d186730ce20c4425784db03ce122c246809720423fd480a860d04a20be22f8c5f10931420e3038662a103029c06446058c0a180c282507f8616163432c4127821e049a83ec13511d141ee0a081491245199625d8664869f0554295825b037e05d21a6c34f05b60d32025c02f009541e62bf83a8871f00f41c746898e561a221c7c35b088615541c750778a3e0dc283ac157051206ec0cd50738a1e059282dc35b20b541c620b846ca0df08dc17c506d86b6152c1c64ea19d3218cc750506b8c7e18d47605069845e0a52833c0a701dd0e261ad8388a0cb0d64831c155002d1c6e397871a97132e2c5c48498a0c314b41ba46e18e121b82349c7310d25417e2f78626871310f41c4505d8a96414a82dc43d0719416605482f8a0af029c12f80ca8d3310ec313467d8cfa1a6282ac35b0711414e1ad838a8ab31564100504f86b6413a828c5790b75413e2ac838aa09b155c0cd504b82ae0672824c0ad01d1411e05380e8a08b030400b5043839a0812820c35b071d40fe1ad8559071d40f60ab8559033940ee189834aa0730c541a547198e461c6235dc5ef0c151a0e34186baa06f192c33246df8e621b7a81ac55903351a9639b86a48e071c2c38146c18e061c2c36050338dc21c2434b50318dbe1cc4389502f8bfa0c2432b502d9fd60132815c5790b4940a635b872b0e71409e2a785baa04b073410050238a9215aa2bac4e90c4515ce2b984e90ae9408627a84fb0b75407e27484eb0b754076340873ca037153c31150198ac2287280bc5470ae540561888344a01b0c1c806501382b2056c17c5011874e1262807c2df04011686325831f0b42199a7fdc6491ff5403632484ab0bfa195a7fec3251ff9402e7ff833ea01302bc09346b58e6e1ad2803c35d06be1262802c45507de101a801c22f2003073418b82f89fff1cd43694ffd845a09ea7fdc4ab0cad3fe628e856a9fef14a41bb45c38d221706397869a812f170427985c2812b025400280968d571c843554ff5865e19ca7f9c0a7002d3fc608781289fdf0fc420f47358e6e1cd27f6c02d01211a363a0868c8d1f1c2c3474feb858e1a2e18783448d031a04345411b821a046a7f4c3a50779) (q (ReplayFast.packedGroup 6 0x46fc7179189238314dc1bf51bf804607bc29c8180a0ff426c2ed8e330a8a43b483f919ea17338a471e8fc92172468a8dec6f507d146ee2868564a373154482051b79ca60e6472751b599d20e64672513d9cc638bc1cf853921da396408e9161227a39a43168e6aa36746c484d85db163a0e4484f8e5ca36338f41cc8e40a35733a41cf8ce2a34b14dc2ed837f2347425c1f451a199ce0e8c67450ed804607bc0c090ed0101467e7e49195a20a44428bfc399072239728b2d18919ce38fc71890ff8a8a07bc73bd1651f91354e29283749aa314dc2ed90fe963b176c2ec8e7695ff10946784af586ea1082235c02f08d60122494c5e10ae520f66768ce50786399a235c02f15fe055c0de846b008a20f44948471233a2bd41e091aa95eb0a7c07f8d491aa60cf42ed8af523522c72494d055234520f682a9195107a467408180ff1aa120f641e83c10206339a41ec83d1636040c07f81451aa224a4053906b80b6005a235caff037a00bc82a902f008a11ac1cc83911cba0d64835841522fd41ae07f8d5288d700bc82a902f1cc60e7c72c91a108d610548cf4aff833e00bc57f91a520d611c48ce80ff1a8f46246a48cc31a8e46be8c8854503de45928d3caf5029a2c6a835c10320d5420e80f840c9ffb40848ba4aff853e071c7fe819f005e46948c4839720d611c48ce90830b8e46a48d583c1234e0cf457f80ff06fa351c8d6c1ef0e5d46a6337834ca1070e448c48ffd210646a48d5c0ff198546a61c891a701fe351c6a6854503de427c39785d91aa9469e07f8d48a1070cf48418be717ca38ec72584e906ea42741d983b909aa1262835cffd053e41aa8d2d055232a468e23891a1a33a467e07f8d4ea33b029c86980ef23370cd48ccc4cd1fe1465e2a39050a32b040c730506b9c7e339c19e83c120d533b61e083bf19d901fe03f90ed030140be8178e61073239ba8b2c6ed0d4606028aad1551c82069c7195155835606cc714510fa21e39841c88e5aa21f0e741cb8e58a1ff0dfc37486f521e30fa4871c4d108e142e671f8d4919be390401285d50a6e0dfc72186e7213e1b7c71d850d003645541b5509b9c7a176c7315083867a438c71d507f823a09b407650739aa60e646a7506b9c7e067c0e38e3120da07bc0118e610a8a1cbc0c085d90d4239c4375837f0722427c72d502f87460e5c7314ffd813e028c66f4ea18aae42e22d9c0230b6501ee011807a8e8314e484d47378a124592395c54f21fd1c8e29e910e84a315e41284721a0d63a82387c02b21e118be316862e8e1b0544839470b8c9241fa384c64b2105196e324865a82c705440b1416782a2059a08bc107022d0d9e1a8836686db0d441b6470785423ff2090c109024106160a9818482fb054c0be438186a60e020c0c153030105fe0a9817e8dfb192481746578c92195a1c1c35307051966324865887ff0e841ff46cf8e161bf2343c6cf0d0d1bae38486ea8ddf1c8437746b78e561ada365c7370d951b1639b86c48d7b1d0435e46f58e461bd2273c70f09cd1c1638684e688f71c1c23d46cb8e0a11ea16cc6cb05b11b1e36382d88d931b2416c46c58d8a0b628c9c4fb0b4946462a2802b07820dfa8c7c551070d463625990b4a1cf11a487351118056444214dc35b053509ae1ad826a833b055c0ce4fc980563f2283cc35d20f119963258664a3170cbc80a4389807a0e2283bc35920ed416e01e905a8163044405845f78c9a17da0ebc15903ad06660ab8198832f055c0cb43a986ba0ea20bbc15502ed05d60aa817482e305540b8417382aa05ca0cac15703290dce1ac83728b07193c2c146638c96198a330c64b0cc108ee0ad823a824b043c092412b821e04aa091c10f0245199e32586669ff70c347fd437586b20dd21b8c35906e1413601d904ca0eb00ec83a503d807e40f2830c35920c1168625d85a0a31300940158cdca30f0bb41738294a30b005c27b8198a3070fc422251818b8e16ea8bfd17706e545f60dc903487ff006c1ff509b8352426a8bdc03322f3154482950e586b64392895c5790b45427e292912aa0070ccc80141fb8d6208a20cdc1b90062055c84f855303f207ec0cd5123806206e489146a38d9e1a8a8b2c1b322c944fe0d5913ea2ef019c840419b83360a0417c44398a9e10e480d51758a9e188284dc15303e2174484d5173a13215928b8c059012541360ab82912099448e0ab9122a1cb155487243ff86a214341ff516b86a645aa8b7c03f207d43fe87f862086d70d441b5418382a6060a89fc1530a7244fa8a9c31b05f1443e0a9915303ea443a8b6c5c70ce5432601d81570522432288cc523223140d60ab9034a2d7109c1c050fb82a643ea8b4c41508dd40d61449034a2cf143429985d10ac9448e2ab9122a2cb175c2b25137807a44da398c40f09311c7e25a841e8e3b152c1c5c35b00660e2a2d9c1ef0a8a054c1a983c50b661c7438f87230d9e1ba434f86870706061406c80808b670f142bb85cd0b651c5e3988716a2c71a6c113472f82a61cba8b0c41308dd457e2d986a30d9e1c7a8aec51f22ad456e0528044a2b306f40245157882a4232361c7410d860b628aac3fb08dd454e29e83c506fd45462f78622a29f105c239514d838a01228a5c2ed03fd1cbe0c082290d371cbc34d514985be07fa8a3c571228b13b43105143865a0a4c16e8344a283) (ReplayFast.packedGroup 6 0xc403e8ccf009206e44c9407d800600c48ac800300620124235829b000601f4018903f0372281c73846f5818602c2374c5ef22e901f601880491b7200c481f8db50a6e00941e0837f0dd21bd40dc91c91b5e02842ed90f080070a6c235800322fe01f4672895f19da2684026809b19ba1514667802713620e0407a80fd0dd2330c67386f522ba438c67185730b8e17741f583ad19d526c62a3842b228e33c24d0c1c5199e264e07d8ce092bf01f4001917f19ca33742358ccf05363f2437486f512be013404d80fd1342339a4afc19f038a46f4670407d853611ac4c983c112be01f46d6495f932611ac14d800312be26c4503c3c100f926ce28a836a9363464437486f50782013404d8cf3134315cc23885c71435264e235829b0006257c8bf8e67000645fc235829b00fa36d24afc19f038a257c1e091cb132607147154993804a43fc8de8e3892bf07148bf8e4f01f636d22dac5b51366034c56f45b581ae03544c9407d9632035c06a8add238a26c2001c00319ba33a466f81a90bb614e42358ccf004e0a6c8c48ce501ea03f46618ce722d2338c8dd87110b821b9487580d70701000e235829b2312281c01089a1009a026c2da90991ca601241e0811f01ea03f40018e331c5235447184003878200848c886e70dd21b7c342807d0102000c0f78e411a9238fc8848e470a1611bc8b483fb06d638ea2dac5b5238a257a50dc4d107d126868c4829b08d626841e090989343027c5038021033e047c83f89a10246467419891a69343071c0cf89b301ae467c4c98e331c520b1429b85db13420dfc0a691a2940f36d41e091c692bf286c06a895e8b6b286c06b8a068b6707bc0c0429b8b6a0a6c66e8031207e45648da429b88d616d466785b3004e0a6c8bf8ce52136151428f871b07562c6c026809b0dee11c42b9912719e213442e38547085633b41c1909707cd2c6e23585b5199e16cc14d917f2136457466181c501ee338214dd1b519d246ac14d90f319e218b467745b58b6a2c6c69ec03122b12c6e2da803108d601240dc903f1ca246da343c2db053916d669e804d01362c6c8c485b308d611c4268919d0d0e0e441e085b51ce644f46d98e2c9ce70e442a280250782013404d811f1b6638ec0f780811b7b1a14374869f0706035c0c24db38ae60134893871b213e151c03385e711ba19bc0a189a48e37147c1ba45b5878215cc2e38db31b5a147c893854506ea151c1d58dbd07ce07d4378871b0b691a1e2d98b1b08d634f4026809b231236d47178e3d03de1a1c733ce67125239b2343c11f004215cc2e3847109a21a1c07a8d4f22d239641d68e650bc639b269ec46b23122c6c2d9809f1a7a07147398e2b81f638aa739cd3d038a39cc1e08e709ce734f40e2819f1ce2151407d8e3921ba43b2738c0fb1c9d34f60e28db11b66457407f8d3c8913122426f4e5181f6458258dd1890b6611ac8b08b1b22d203d48394aff814243b22d9caff0b664684673917f072e339257fc031207e01240de902e8def15242b845b39ca211ac8c4902f038a013404d8aff0a3e0dd41d5916522aa427c7fb83971c6239c42d986f71ce53fde08f80211c5e3fdc73281ef0bb21a1c73386f78a8e15c2343c08107ce1a1c37b4e5188d6462472880fb22c94736189811a9b6f0cc40914cf3878236dc6d684d319e646428e5c0251b6236b46d781a721fd47266db8db10c7e36e28e3d1c71b59426684c907ea38f008c6da8db91b5e06a487f51c5866a048a8dec26f233d46ce11880b0a36315248a351559c7e0e5c71e4a95952a036453b510f837a00c40234e53a2aa394c71581a91c7136ce6da83911b65396e24484da95ff443c019906d15fe396c1cf8e6ea33b13340924ff789a63982733c3c30782399a20cc4191fed46260199054a2ff00cc8364e519c9e0e5c72851659b6e0e5c6da4bef97de2fc424c51619b720e646da513d823e36b286ec11f1b61426e672839119c542667318e2f035238f2734c02f20a9351e84c91ba963745fc731839f1cb12bfe1d1839d1cb911ae017846b20aa2bfc58d804899e715cc37485c723792c6e0cf81bd038a38e47158ce11c9e02842a2802303de0f040c090ff21da1a7c1c886f51c9a147c1ba83ab077639542ec91890e5d2bfe0178049005e11ac82a8e6916362bfc0dc8ce10782393a57fc19f20aa41fc1e08ced19be33a42ed853715fe11c423783fb19e64674671909b1a8d33ce23784ad16da2dac20590b90932135467950b980aa0ecc83c509ba376143400d87130dbe0daa57fc1c7033e339c26981011a8e419c8ce828d15fe2c9283fce6319ca38bc71e909b0a7246fc2e087110aca46ec2848e59213e399258dc02f20aa011404d819f163606e46708e531c9e38e401285db0a6e0dfc37486e50dea1c441f2856523760eac28383751c992c6e0cf905521ba2c6c8b290b921c641fa85cd1651c52467c136906721c642e258dc4d302022c6c8ce8d46a1bb398c6728e2f1c7a426c29c802303de41fc876813f0e5d39a6017905508d601148db81b9013641548d99055236a40bc0cf913d0782398c1cf8e5922c239a43168e6b21ba189289ed055236246d489e8399004a38cc2a291c383de43b409b872ea27b44f48175189827e0f9a83fd07f19d2339466e85db23463f2283fd07f07d21bc42e086e52312398c7e48e32a313))) (q (q (ReplayFast.packedGroup 6 0xb4c12351e988de479e26584dea3cb078c16b8248a3c7137c27084cb23c3105c23751df832243522c9c5970b2614128cfd19f1369474e2fe91d2a3bb0b141a251a1863e46828edc4af09b5476602e8016a3af149484647078c321c1a805d00b0cad06360c68292a133128c32190990cad475619f8fff0cb1474e11691c78612471a8d0c4b1234147462948374832f154c0cb51cf8966046a8e5c3f501611bfe0c8808903fd1a0e37f86830495468633491a0a39319a427051c784921adc39c86568cbb05a48e2865d03d547160b48262a37b0c4488951b787e2111a8dac5610c8146be01b8016956b17ec2fe8ab4a343166c81b519f825a46848cf51ab837e01228d3c4a30df9469612e85aca3430194496519f826a22f28bec315222543b619b90eca05340a4124516b92a604b44eb516584d2458617681eaa187430c1a25155894617ec32b51538bf63fea89fc0c50235272609689c8a27b16344a851378df2100a897c36308a63df2889c32f0695443e22c8f9aa2170cbc10251098966473287fc0d704f543ee243841aa1c7132c87150f1817a045a876c08b233143ae25684dca1c711a426e50dd8116081284dc54d032d426633f8738a12f04b44bb507f856e2b3a83cc555071541ce39c867f0c8d413e09689089fe7349c08f8e069fcb0ea424c4fdf9aa6106a345c32d05821a2a7e8c4170b593f260c381fe9f5b0b142b94f8b8a4205c2674c0a719d13d6e01a8ff29e3315140c047318c22182c11791528d9300dc39846ab899e049a0fbc1f70d561b22765c03922f126ce20089b29cfb171c04b4e7786260d1270ed10b1f9136f6296908c9b5b133c7f84da380760a248944441888241026a8c05520f134de0eb82f899df13ec2758610886f10dc218849899cb10541b9469f8a7e43ea342c1c10a4214ce12c817481030904040446b8a320da2040c51702cd0086010819f1e320124026838d003e00cc018802d013638747d68ecb1a6e15140f783c11b7a0202010c46b1f5a00cc02280a51a6e39dc010846b1f5a00cc2998f5b008a01240e28fd11e3206e476580a51a6e46fc34f868503de026c0408dac88d714cc7ad846b0a6e15147e88ecb195f0714656c031009111ae2998f5b1e3211ac7e890e9038a026c0528049071a34dc0188e1d0782047c8768eca88d73c646a8846b006200b47658d37237e1704388871488d714cc7ad8f19009201140dc80a51d9634dc1cc846a8e2b176c1cc85648a6733940108715210e38742998f8b22ba368a299c715195e070c73e801d0a3233948878ecb195a14cc715869d0d263f7a672cce5195a1c5414f8f1919de15cc052838d1a6e46748d48e1d067a047c4ae4da381ee368a677c715037a3b2c67780a51a6d33be04d8cad00421c542998f1919de008c0f78aff067a047c3978e1d1fca44dc28f8fad1f1640fe1c8846a99cb32b401087150a663c648178d3719de32bc0de8ecb08e2008c2d98aff08461a8437583831f5a44dc08f8e1c995f0e3407d8e1c995b1c5478c8caf195a06b40d38e7d19ca3b2a818c0230b8616ca7fbc11f13213f8e1b490310ac91c5638a8fd099bb00b4052805119b91c5678c81b3004218ec7f190f31f1614cc1cf85db23761c543588ff71cfa14ac81f8ecb006206dc02381730136076419e822aa07f3c640d980210c763f8c8798f8b073e0a6c69b902f805a456a7fbc5331e3206cc010863b1fc643cc7c5839f0bb646ec38986931aa200747efc2b702cd14ce7fb8fd10a6614dc7ef4ff79a7a3b2c2a2853f1fbf3eb48bd8fde9fcb3c642e98fdf1b663f927e2c01b047e059a733c1c3071938ae013826f030536b61c48e1c9aa30084286850b1f1643cc7f14cf18a5605d231cc4e920a5008631c80211cfa070c7e280fd071a3872672c1c30062354250cc52102e518e67e880211cfa3f1431c8fe30c7e0d3c7ad43e98d261c4c2b240218042029478c8e671c3a38ac69b8fc509a600bc1f48023004a3b2c8278fac87d300bc1f483c1078633c47d643e9805e3f1478c83e91fa241747d6839708d636b450c43e98042026c7e28f190746176c8d283e91f5a1bc42e091bf19c933be1e08cee9cef0f0c6784e7387824692738c48709b5399e07e8fc49ca306e40244e2b835e06840d68fd11d9641d47ad4021a10e0082672cecb22fa33926dac02303de14e439746ed805e4172010c0211f5a1a8e0198044804338746dc8d371f8a00847658031221e011c7158fd08043008478c85451b6a1bb435185b31c67067c0264e2b837233926dcc02d008936d62138397070136ce2a391129b5b06f47654d518a9a1484894819902ea400c0b94d478a5a05d2679c52d02e533c68bc8fde99df1c747d64ceb853e0a641378a0899d3105c0654ce7803a143c2b287130dbe1a4c1b48165075607648664ce58c7e3d6a14dc539053533862a2802b03e20efc73b4cdd8a8a00ac2e0912f03011cc60fe8553209510462088730805300a48b54add85f2079e0f3857d15b9333e1968346998707542824b1b823e10ac4e04ae789e6168a2c0c58115bb014c0eb40818042020250dc3310695281e20d80ca93630cf48d649a18a8e146c2ee856c8103047c04043e39f92425c1f149939382034c573466189621982141c28301dd257e013913e88d7008c8d7429ba37e176c6a3407d895e0ef2001c46b0006) (ReplayFast.packedGroup 6 0x9fc169827c8233067409340cd823244940664b6b805e419a014c029220a38aa592c46708ca116c59247f18a46447a3e1c12d02722252391c24502cd123611e85ac881b45cc0c0401f930e007c912848d0066007c4c3909f08191236899909f20a610362068c77073a3172206c391072e318200fd237003d0d3e03485a2803f007c4c3810f213e48fc062401f803e261c087909f18ca031204ac54500561704855401f930e146c391911b0e46261c28d840d0e461fc40868113003e0764246806c803f261c3f8834f0a361c8c3e1801f213e00b404a848d808215ca04ac34f091a261c086811300da07a404a448d892e12342428493182e31b4641903f1711025690d82f305d2080404a8b6b16e62d9c34885c10d3e02845b74b7381422de25b5c0a116d52d9e00e851902c91fc64c387230a361fc23e1c2f305d208046168c05176e1f0c3f8d1330ad51f0e616802b1872043c016802f16e62d9c5dd83c503ea1a844bf86eb01aa0e0a391c7c30a9215344c385dd0bc60d3c84f8723091a1214249802f089e137c23847c3930e17742f1834f179e427c3918bd317911c8e60887c3185a30e46028c2916e600ac1c887228f87304417982e904020444170811324360d2c3e181c518b21fbc3f880168f87044408987c10f86005a5e9c2f305d202940de820503312f3e4c3851b179201042b84bc9821a044c036859d8b3a01ba04ac10f012a1b5c4544bc5801642a25dbc53d0a8a305a5cac5191f89223605d80b711192e162bc85df0b792d9e29f869f030207d45b9434f869e261a54ac51b24750d3e1748bf9005a0bcc01881ff00660d3c1708345033e49245d68be122421b5a549c549224d26860fa83c5152a25fa1a7c19f05e60ba4242849317a62fe40168031006600bc0ff8bb717762d9c5e481a9034207bc5e78bb513422864342834f17ae2e145ca8bdb08420f145e28401152531ee096890498d304b444e4c6598ca31ea619c111022649025e9cbd301a2067c17082e905de2fe40188be10a361bdc2b9829d0bc60d2c1674bf9833e01225f2c3c116352f865f08c3317ca30125e9c19f175b149c0f48172970b1c6c2ce8572930f043c062924b170a48dc63f83c1249e31a45fc82e105de043c1cc83971932323c879915d195209a45d68245130e202c08f9239005e2f4a91bc033246d493e6348485092e0ef4926c2f305c2043408981eb00e5492e63482f305c207ac0529065821a044c0364c69a44a419417082ef006631fc1cc8391072e32646348c8f0386148450c871b22ba44340ba806921d20992832c1550222044c832801706b631a41c88c7ea0c70444089906280ff07d429f83c300fd4926086810f248f491448ec91d026e2372922c143025a26925bec89f025a225232cc4ab061a196236bcb7d07860f0464146a98d521b5a5bec497091a12142498b89077e2df2739c3991ce5490e90f8226a2c707c48b1869ea48313bc2788016a47f0e641cf8c5ca47b0e7c062523b8bc615b2890c579224148e6088811306b2005a91bd13320a548d61e081ef146d31961c88c6498230bcc1748c108f631e3c09687b0a46704b43bb52318a9a15b21f2c5d3077e0f92608c201182115662a6855898b30cf462c456f85c20ba41a24559837615ba135c55904d548be27d85aa8e8300ac3a0522d8aa616ea855d0ab03012f960d28be4a4570a2c311522981ea2eea899c111022644ca913c4f30b55489608780c4a4471ac41155221838a15ca90fc6930d5d48762a68198a437486c0f981ef182d486e24b848d090a124c5b7921983e22e22608c113021e02625fac10d021e1e8c096876497c32fd40d781a917c12fd65fa81a118211c3609987de87d306bc1f4870c8fa3044408987d10f9e005a384c4b706361c2290bc5250a46106a2bfc64f0afe126290ac0dd01c6005a103c25f040d484e1ac835d0779484619a84cf01ca049a308c4f509d21842907c33501c2048a4dac4f509ee13e430880c1002d03164da8137018948362bd83a8a4170c8433151e5897e4792902c4bf2409078e17f820b03c5081e29581768407081c173820283c7072c0f152098b320ef2903c187230e0802902c321023503160628af683c317f418585890caa1ce439d86b70d520782901c5fd0bfe2c8a2dac4b10b6948061fc80b0a06f0c5481b51f9806e0652125c30502ba0ad4125519f8a4e05ca2dac66d206d03168fc919f136a031409a81390b6947fe2538658a3fb06240c882cc8b6b16d445e8a5700ce47ee2c58b168b6b2ca445e83130966046c05985c700ce16d42d48b2d14ae2c5c18584a70cb21cec35491f1151e47f419791fb068947f62e38573143a08742b08f0aa3f70a7c16282c715c2474c55c51f9a3f226d2062c9b5018a47e6096892ca3c71ca47fd40c5936a47e418984b3023603142dac66d23c6198a062cb2b062612cc08d866f0696138426f832d099611bc07685b5018a105c3128ae1165a2ae459385fd1c47186471151f982722ca280ed1ed203a045a871c4ad21c5078610e815d03c20b5c12351f7830e08028fac313069105c60b891f38a56149c333447984921acc35c86c30d9e11e420351f18396083c0f151ef82ba091a8f6c58d094e196a8f2c321206d1c2e253870a85ab0bfc8f286d3067e0b5416986a783c6092435b86a6a3cb1a9435a91e4a3d7)) (q (ReplayFast.packedGroup 6 0x40cc1b649ed8b1627b27b0c3311ec1498e33686629fdf12b42348feea3ff0c54336834a8ccb0c5433586648e5b1c0c3964c65898e47fa391c02518c90a6e0d4829a88830064391403d807a11024dac4e913690ede93183b68cbb0c5c32e4ceb81a233aa975c139028a1d7a974c139028a2342972d2e500e54b06131841904c133e695f8cf91a5207c468152bfa5824afc74452e78616195a972c00d01914b8e0028072a30b055c8c252e18f1217ec3cc52df882a489296ec43d08e14b6e18d8666a5b30b9416d8262a5af02ac06452cd82aa4b3296ac4bf0ccd1f0e26887c28deb0fd437a4c83821e320a969cdb502354b461af850109ee4b3e311844ea59b05640f552cb8b0a007a87cc52321f216aa964c51d0a42098a963c31b238948fe12e923e9d330b1c33a488b9bce3d2c13b8e988f871f0c26884e3028a222a129c31704a548be276922ea1930c64739826504c605546da425b84b2096a08cc5572192046212dd06104b51bd611886f4a58b13c427f85aaa44f13a4913425b84b6108241fccf3083a097c20d445d88c6117441f516585ca02c24bec31722c9236609c814d028a2362480c52506e10c064ab897c84ab0c0417f83031201093612a824c911f13440a6907b028a223a01bc035006e44fa961c2ff06061f9a960c1f303de3afa95fc1f51e094af627a84e90c1525f64ae897d041225ba4acc1a91871226e26890bb0272053444d4957a57a25641058956a57b084410d896a991f00146475279a4ea3c421f6c61707da113a82fc12d12e92d464e9812d129d2b262fe927885030be414081fe8bdf17bc30684e920bd17d62fa8b51159117d62fe92bc84770b14163823a851f0a3c2fa52b9802603ba36dc241047e35b22fac0ad0bea08ea252c6db094a04d495c89d2894b05044a74307860e1292878c15d1425129625290f09fff3ffc8444f61899e3d8249fc0b5127d4af62fd8ac2a56f162495b502983ea3a4a17ec2fd0491196e814865aa57703c402245f38aaa17ca802c0bb20091b160e583050d894ae61898a1aa56f17f432a465b8612196a95ac00d019542f60659204a05740ac2bc90bca567407c89552b1863e0be2957c00d000e024a13dc2a304f54ab625a8499076610825a8c5ff16a1091e1168246a557061c954c33320494a9e19b84f909fe16ec93152a589f213fc2dd51c78c02128c05d91c6a54719c48de51dd865a477249fc0bb127d4a860aa8157038d4a469488aa2a53f08d414b529d86624a6e188834aa5330c945785297865e477294ac32d058a0d1a949c5ff04914a4688d8b6081cb0cd4072528fa4220b32946c331176d4a2e5b982ed179d4a26162834ca50f0b7c1a25285817635ea941c23505f14a062908174a4ff13a4306527d815a08ea93dc51d0c1949e625591c699e333c40f5527795e249d630c8b58a4e70cbc5db522d8af248b2938c6251ec949be18d8607096e199a590c46708c22c82935c56124d64552936d26d057a2b5a936c2a7161949ae23085fb20e5076e0ed8654a4d3148428e8266a247448c100820303a63fb28efc0e123bd499e2ab8626a4cb00ec101526382b2055c1005261805a024292fc5270b49497627985a49d173a2c101525b81c2036c00b42338c9a08ca92cc20503fe154c894525795e228bc0bd8aa2a3db47b45f052558bde15d430550ff8c3243fa929c3f1213e1082928c3f90931493e25e80631b6a31da925c03d01dd063619a818c990708bc64152418616455291fc4bb0b32199a91dc3ad08d548de1988ff0a44b12d41de40e5899e0394095521b8aaa188a905c32b15e147fe30c83ef08aa03642174e8b8aae188a0d8c1b11d1547b612e9204a38b12fc902825d0ccd42a685482bf142546fe016803103fd094e176825303d546be2b08f12a2e713dc27e85ba9b47071c2f1834c9953368c6548122a27f08bc1495125824e00d47f85121805e03a288fc5490c45433e01690cea23716c45a350d5805e03ba869c03122513c0e1978fea8b933c1478085c91e05432e0e3803121950636070818ca0030cdc80050ab81c60492854c2b9054e282a332c5990cc939ce0ad8e72a1330b9413050678c9e074417c503f805a011a81cc1110462400278cc08f1e313f262fd846121313f1630582669ec348540934f4985da0b7c1798cc29e33023400b4e738462005a5e4c031179136d605f80169987404c66182f8995300dc894423384660be264cc1271fe200d40494c8f801a03ba5e9c0310329093612682f8897312e45e94c83866a0be260bc319182d123e24783bc98ff161c8ff4c778632046a636c1cd03d516de2db85b90a0900a62a2802880ff008c03f4c65814239ca630c1a91b691c5629b871485370e7c14d47c3826a1f0a391c5170e45317691f8c6483c30ad40f04c59862e4712141c0ad050516ce01185b288d700742354b858a9e2e1261cc02b1e3126ce00d89b2888315442204c2d805e434a614c30b23d9305e25c913e982306a48df4c05866246625fccf610c5a18d43198f4884ff149c13f45b5862a16d25f0c4bf24152f5e0e18a1897a7046c0289044979f061c86a4bc9805a080a5ddc2e705b607aa5dbc66b20712e262668b798cde137a5b9c3331f912dbe7f880c482d30bb416e816903d50ede100820500a246ba1d8c30322a909fe0f4817684fb0ec41db8498833b) (ReplayFast.packedGroup 6 0x3b2c100818285ef304c6268bd104de0bc4175829305ea0e020c0c1c3036e304c0df8c4d05ea0bac178838f19460a54138818105ee0e060ff818286ff0f0c53b4183986a313417182eb03050bde0c081c3036e304c0df8c4d071e328c13882f105d60a5461a82f505c63b2c1008183868a0cf45394181838630d40db8c1302fb07c40f78c9d1d962e02000c1bf036e070c0cf82eb05e21aec2e08001189a304c61a818117a2060c63e817d21ca328c14a895920b5060e00081c3033e1aec2e081bf189a06dc6098c3503022f44372802b0a8a30e488890a50d3e16cc0f6826d07fe108c87e8c9c82fb00040e1819f0d7617040df8c4d036e304c61a818117a219340c18b8103de008c2d9817d215e14c413683811945060e0e181b7037e000461a8c9306b6067c35d85c1189a304c32782f5092a0bdc24582eb090605547658201193a14fc0f8817f030609c42f98ca2830732746338c8d186a120c24885270a56326c64f841b07fa17342f28a9c8303193c0138e2b04de1a7c298817d19663272000c00102db122c17592fe8003067c0db81bf0d761b742de87130dbe0004298853902da2e12000c19f036e06fc35d86dd0b821934000837f1822060c13683ff030215541c0c4430c550606372819f0b821a7c0c1826d030207b4312864f08460e044af43ff84da067c35d85c10d3e1b940df82e305d6120c1ff8b77189e3b2c1a28c49214a108c5b5811b15ee18fe0a1892c87ff067c35d85c10d3e1b948578b8f196a3b2c64490a508462dac07f8bb086ff00040db86bb0dca0ffc606838106fe108c387930b0c7d1c3e60683bf183118fe0db81bf26210ffe0db81bf18120e3c987416d85e20bac0db81bf071e0a541ad864f0c9a120c24881551cfa1414605852b02da30744d98b9b16d6029c21e8a06800318fc1c7863f0002067c0db81bf0d761b742de87130dbe1704327872100560ffc38781f112bf429c642470f8e1e0b8c175834510430cf453f43ff85ea193417581ed040205fc2a7826d1cfa18ac62f843f0a1a0dac63c83fb07fe43dc5d39057190d1c860db81bf033e1aec36e81550e4230340128b710e1e00bc17182eb068a0cf40628821008a020c92d4721981a00945b8870f05c60bac1a2833d12bd18fe0db81bf0c7e1c3c390930e92bf00bc07f8b9b16d6411c410804501064852390c02b0c6a3222387cc490056302231fc1b7037e257c1c48721071218fc3878c568c7f0e24138863f1929257e17882eb036e06fc14a819f0d761b742e0864f05ea257c0ff8a75173e30440f88a8b17152e7e3278b7103e62a2c60c495f85e20bac0db81bf052a0bd44af8a751d9608024afc19f036e06fc35d86dd0c9e07b44af8c1f03e232d4545c5510b89257e0df83890e1f18d43198c4a8dbb17046038c2712be2efc31a8c430c7e30c4872843f185e4bec31246bb837e070c32586dd0e1e30d4613863b188214ac31a8c430c7e30c48798c2b0d7614341fd836b082e006c5cf470f8e221b740df81b70386067c17582f10b7a31346098a8b18fa00ac67086170e1e42bc14a8bd10d421bac852842316d6459e5d580ff189933860e181b7033e06fc38885bd18261b745458c7d0a8a00ac651916703021a8437590a508463384985c54f261533866098ce119394c2e3268620a30313a431051678386328c0db8c130c9e07b40f88c9d214f153c2e24e7d8c9e19340aa83590a5a1412545c1c3036e304c0df864f05ea125417b848b05d6120c248815506b6324c6338e7d194617cc87285070a5605ac646841b193e0ff41b383ab219a07fc5c081ef151539f60e181b7037e0d6c626864f0c9a0bac17881550c2e0a544ac85050a5618c464f4cb383da17124accc1304e20bd4175855112b1324e1ad8c13189a193c17a84950c9a0bdc24582eb09060bc40aa852d0be6141465182950aa209c44acc201193a07c453a45bd8c9e125417b848b090605542de835b12b214b42f98cb292b3193c4ac8c09188e14e48b391bb189e171c853495986b6193c24a864d05ee122c241815512b217cc2828551192618d46394c93a2ce18d465a49598a4e14ac4ac85390c7630724acc7370c7632aa2dec64f19264c4c5c285bd03da39f44ac8c0b261e46ec2a7918092b3256462f85db2375256632689590d421bac8528423261618d48ba8c729cfb31249858c468b7b2e142de8c471cfa46ea5c2c5370a7230322dec64f0e6e4c542a785bd0b8e46ec6358b8518e94c5631a8c7326163222989c64f0c9a05541ac852d0a0a153c659531198124c3e31a8c1e996732cc986c63f0c66315a659ccb31896315c8798c558c5a3152659c63b19664c2631a8c94996743cc31a8cb89927324c6248c8522ce18ec31f8c5f190e43cc63c4c93a612313c31d8cb3261631bc879863f19254c2e2868714a61314dc2e891670aca142c9848ce118154c266708c09183a18fc8798c0ea4c70c549315307806206e4023530583be0592981c023035207bc206521fa43e08aa980c5291fdd103629c840ca5ff049c06252fd899a0cc40934029834600a297dc26d22211a6e97d8f73073a3e72112c02b03e21a7c34d8224a5f70e5c1c88f7ea5f300ac8b150a58a8a429297bc24103be058a819c01d206516fe87685bea5eb05741598e38a5e7121c26c52f18dc20db2977c4b508354bb600380c8a067)))) (q (q (q (ReplayFast.packedGroup 6 0x322c1ac8c7500160e548a68ca49033206432591570bfa211a8abc35b19160d6465dc39118e90d761ae835f197632f424c50fd86ba0d6490441478eba051c3cf50bb826e48ca849c1c302e91f96258864b06ba0d7c3f2505ba0b61e0a67dc3bf078233ea842c06b0b49416e09787aa98f3050c41247e5821e31e203bc7bd00ee20023eec8890fba21542c687e48fbb161c2c487dca0af06bc0d08ebc97972f2c7794ff38996111a715c1b3109936b61988dac9c3b192c339453d865e424a0d9c1b31c3a0e7429e4e1d83660e7427b84ef0ae20d6c70e8359038a3c9c08181b29c3b0e5c0d94dd580160112670c1c50ae1318e26684b309b91a6e28993048a7b0d6c1ac839707463da20d9c35b06b238740cf81b31baa06f47158ff31d4e318c34d85c71baa17842f18ce11eee0efc2bb853ca08f0c54187927a98c706cc1ac8c631ba93fce1c881b296cf077c5b34c79899a126229ec53d18f139f634a814324451ec697587b0836738741ad83591ece06cc75881bd1cf906ce1ad83591ece38740d98f37038a39f20d9d04706b63fcc70e8ef3053e0d6c7308179033e071c051835b06b23d9c28c801d1f3a171c2f085e31f323e5c0f881df248606ca823c35b06b23d9c27b84ef073e15ac7ca4ff386b60d647b38e1d038639f61cf8f949c570e447734e1d801601226eac39907223dd2670c3911ef132ce8828382992b0cdc7f84c93895e484a644c3bf10c131e601581f122be1a7a631c4f709de15aa62ac2b723c5313e26b84d5200d311e187834a970b0efc5c24bcb9e0e10ac6ea4bc78af215f4102458f89d213cc2d344e58b6613942c74bb984e207c40bf48f3817602d447948ed93fa02dc4764bb18a1e15925d3c31322252e9618984b88a2f145c120833d243e058a20fc5630abe259a20ec41d23a2107a5cfd06100d233ca5cdcb9b173e0e8c6ff811f1a3d2e7e6fe811f1a392e6e1cb83991fe52e3e25684da97170d341a283150ce12e161c88e1d24750dae00e836a96fb12c493141b383be06b40b241ab8366301c0d58c2696ef30bc6218425186106ce0d481b318112dc614491f895170f041df8b8a85ef0bdc6524091806a024253bc3c316fd281e24582eb1d962dba023c0a5008d26ce32782f505d616ec04b855303fd22de2a985c48aaf00941e091c084b719342ab922a8003096c000889b89160bac44ac38d25fd1f0e652862d1979138e27187c316f9223e44d90bb116e04dc44f437fa0f6223c45b81431129096e4d9800104b64a046a3837f070231f21bfc00104b6351c94089b3070229da12dca8b005a26cc01780310016000432782f50c9a0bac178815503fe2ddc1c0825b16fe30345e58c2f18fa07bc29086f70a0a0a74644854704ee0dfc642425b95162e144d98b770702281c0178031005a002c000864f0c9a122c241849102aa29dc5eb85210a0a01a45c7825b16e12e3e27486f721092dc6274838105d60bd40ff848b02560bc424882930722319c5e38c2b0dee151c2278b70970b00040264b77800233cc830806900992da61e080a111510f1617582f1053a122c0958b7117722f645e18b6903de0f140d389f296e32e6c5b88b77170a2e3a5cdcb9b1812307c60c842b04e607cc53c4b9b9342313c65a8b85834e10ac6754a8b8002012253fcc7d14ef0e446334a7584de0cf45024a7387460e5c63e4a07940e0e741c88c78940f317c1cb8c62936700044d5c033009118e601986388d3319342aa869892bf176c2e78c3c852319342ab82910c551c86326872092b318b460e48d98c9a486a390c55508761882387c55118f91b762e691628d7719343108623084609b431ad195214917ce21f8620889b07c454742658826182a0c1c2e305d6192c1a2867282fb193488f4001836e06fc000817d04ca060c83c844c8b7b0e8c1cf8c62889b113417882eb0526122c24884470c49113687285bd21e60e642268c488b7b0bc417582930b7a0e545e38c470c9a192c31d862318e213a430580f7082e2e922dec2f105d60a4c326864b18922f2c07b8ba70c76188c64384e907ff105c305418382fa00040df83ff030617cc35d85bd0c6a31222dec3950b791aee644839518e517ce87985278a4e315c31d8cb88a4f18d462a444d8c76321a1ffc265091612441ff844923110ffe132817d000206fc171848b05d6120c1a28127073e16f4296844d0a4e046c01988d920aa439c1ff45bd98e614ae31a8c468a4f14b48ab444391b20ffe1ff8137025a248a1ffc9ab0286238a17bcc5b0c6a32fa132c26507120bda0c0d30d03010bde0df8265071e05f40c08265037e0e3c986817c84cb05f400081bf04ca0e6417b4265870236f4843841504c90e061cc839f18bd099617182f10a5a0dd4879826500d205da0c1c18305ef0e8c63c4183873606069848c4a82fb00040df81b70386067c6268c13186a05f463e802b0a8a06040c1826d04e2328c17b854f193a1a7c35086eb0c4a108c1df838285ef193473e82f70c55060e61a8c4d05c60bac0c18345067a2b6a0c1cc1318fa151401582eb05e20a541c0854f193a30d462682e305d60d1419e81830136421a1c0c64d1cfa188417bcc67087e0e4c64641838c9607c439785c70ce632920c0c1c3037e2f4407d8c4c82fb070c61a81b7182606fc0c0817d182631345e8826f05e20bac14982f505ee) (ReplayFast.packedGroup 6 0x2e00584ef002a21e40d98e2b0a02024c237860b0996051a0d9c0110ce5051e1ae84af0966051c1e881b28127005443c800b002219cc04984cd0ebe0d7c1e8806703670f1c42a409387fe12b4277850106ba401c306809305e20b8c000884704c1002e0058879002b06cc033885c8017002c00a8e2b00221d7c0878c4f05d602948cc4147802231e43c140159c5613540a3810d189e0bac0528ff10ab1002e0a3800b009217a40e281bd038613bc00a85010c560f5c23e84ad0966182c064840104ce13f47b143d789ee0054005850109be132c266862101d60d7c1eb8299103d18ae715801109621f9426f875f099648148f08be08ab31b5c1af44fd80220af415b880487ff0044087810d0ebd0d7e0088825026e1eaa08bc30d022d0d6e160906886b334148148f1e86930cbc81241b1856e191a0d1ce53034606b40d781a11d35068e81b81a3036106ce0a2879e80ef1b7c2354011909a002c02280770366004443c8067014a4bac6d6847080ef004442e88788023051c27e84ef06b638ac03b866f0cda135c26a80110b4a324c3ee8987200e32046448ca6802337541888e2b00ee19b433784fd09de01a42d180f3189e043c1748011068903ce17a8cce802301dc1a0866f0cda13f42778e2b00d2168c0a3835b06b200443fd9025189e156462e80c480230d6c715807709aa0054005801100920b1487e40119c5601dc005801109aa0d04337866d09fa13bc26b80690b46019418884f7002a140431080eb0f2a03cc40f82c5058246140ba9161053903ce27b85010c42002c0088147013213f427785a300421fd4430862b0b6232d4803407789ee0d6c00a800b0a020d7c03b847d01e60c4494e834b065a188c074844f07fd03ce03b84b3095e1daa03bc4df09960d2440f801500ee1f9400580f309ee1404310917d0f610d2603b831500160cb41a482c500910f5e0a3835b1fce0efc7db407787ae2e2403b879f025a1ef236bca8b028e0d6c53b8c848c57051c1ad86d687af01dc00a800b0022137c26584cd01d60f5c03983ff89ee14043108311237a0d2c196883487af1e5427e84ef19261694034875d07ae416a049ce2b09de14041ff407789fa13bc189811b103201dc04990850b45024e0498763099600543f2800b09de38ac2808b7d227647d419680f309ee18ac41a40939c5613f42778501065e46f48fa85a522762df203bc8510022215c4288819110600440058093180a1d74400886100ee16c40a38d3890af46f444448519032019c03284fd09de169c2da87dd021a13dc280903b05d60cb480384cb0c56207c0104819828e13f427788571032019403385ab0bcd20d640f87b09033051c2f490e906991ec600584f72096004404c814706b63f9c7db8e271a762684768414789fa13dc8b9886f10f2051c3d8866f1b091ec641a886f10f2051c259810d10e6401c3d88651103236a4428835c9b5321bc43c82e32176000417a91730022177c0f58889992601c2439c86f10f2133441a8819826e1ef23d8c88910de21e40a384b31c5645cc3b183210cd2132c08d91e10cc50d7640c835c828f051c43788791b5245cc3d88c930bbe12bc27b84fd0b8a444c1878015018e21cc26f84cb08de38aa439c4ef0a0218344394da99b5245cc4378879028e19bc27e84f709de17148de834d0b5633842f550fd81d24b426d4d17310de21e40a3866f09fa13dc18a8da8828f20d40a3875f217721bc43c84fd09ee43b42e250379d06069476c419b8622066a072c08b01c9402e1ff826090df053442681b3106a134427e84f70016011409c87bd0662171423884cf10dd217642e83c910c138de1878a1a8eff0c3c3bf4da9a22617126d2ce7b035238da6c2cba70b89145e0ef8516992b022c64a486f81163fc23d9c2df051207fa3cac795025a1eca04ac0950d222d9a3b9cbe1082e48123afd0bb0ee61d7a40fc81f0c3221ba667c00103d5066e29e819b23151fee00082f505c607aa3fac7f50b0e1fea62cce811e460684767487386b20d7c431c4b50841215e3358be109de1404902834d227638aa428c4ef0a02183460b860a8f13019c032878890570344082482782ba086c71c47b1897643f23d7c59b00e11ea6335859b206d1e662b08f4e8f1f0b1c1a647898b4e47923bfc2c1199d1dde2fd87668edf19e425247678606402a3b1c64b021a12fc803416982d23162200c81906b600541ac80c9080236446c28763104e1d9c25783910ede03123b9d0bb02861ea23b7c76f0ece0d6c6c884fd09ee4a748768c79077e17146d4476f802201ba3b3c7b1028a050c94e882a8ec7100400a80c90ec61e243b387b10f1e05343bb833125c2455c1a54763802a03243b18767028a1dac25d85fb10e51dae00880728ecf0d646c284fd09de12c425785ab1b4a0eb42fd88568ec70d646c284fd09de051443184b1095e16ac42883ad1b4910063d78401002201cc257814522bd100627e84ef06b21e243b3840101fe02ec79a876f0ec61ddc0a6878f096212bc3cc85ab0efe16347c6476389ee002c1ac830f22260b1c160876b0ec644a43b9817b1d5d1ebe3d78827904e1ec43c7929d029a1dda413c4b125c11ebe05b8789028604b4413929d0f5d457e05b8862a2af12ec008831f00e5206640c9007021a043c26f87b09033000417182f11032098c423c84d06b6)) (q (ReplayFast.packedGroup 6 0x1f6c1c885e50e1e141212dc00b090612541de800105ea0b8c0f5864f0c9a14c4282825b17ee077c1d687da84b70e7c1d68836803702541b58483092a0ef400082f505c607ac1a3801b0a6a14e41cf83ad14a2077c600825b17c50d1e00082f505c607ac04a834717ed006e1cf85d70a2200041f483ad0036067c0d48cad17c5006e000864b0aca3f8c389801b0dbe2e641b3825d07f616b21f4c5d70a2200740ef83e886d700043258bfb1936176c00e8519035e0e7c22684e723761c4c36f869306d6059c1fd848c89cf14d429c802104b63052226c00b19360004327864d0a5e32ac22685310a7214140ab8c14889b00045fd8519003a46ec38986df0d260dac2ff8166812b32bc04a44458062487204ac71d012905b62418495077a0bc4175829d02da3054605834783be0eb452e416d83420d1c0b6802704ee008465a80a303be1b720b6c1a117b205b45ea434793de277c0f8862a82a7120c24a83bd05e20bac14e80010c96301c61b8be7187a310c6158bbf1882054c29f8577075a00741a882770bda2b9427385fb25e10256014800105ea0b8c1758095089a11140e285730bc2178c10081eb0be61a8435d86970dae302c637834703e227ca36bc6eb0dae30541c883bf03be294a375c62b0722278236bc1f1072227c235dcc07186e30f45c28c2a8d43000417182eb05e24574879838d04d20a7416646978342306460a83bf03be29922f9c00105ea0bac1008be717fa2f8c1df81f1153511160148095089a0714222455996862a842d88b5a888b1244245844500020bd417182eb0ae617842f1820103d617cc2ac8c0f183e30641cb83bf084a2c622f9c491091611146188b77187a0e5c1df8b188ab315642f9862b03e227c44f9837b13e918ae0008bfd03be329a2f9c001034208245f98c01084a0e5c5464559800214dc0d08bf317fa300421281f1147114de4f289e106f6279a226c1c5052330340008bf105ea0b8c1758573185e17842f181a1040232140f58c8102db07c40ef89da812b000417a849505c6120c2a4809517e230340e28a95224e0ef40f58c81185e317c1d681df0342278a04ac1bb084605f4146826d0a9205b404a82910a8a00ac88886a10dd60e0c0e28573224e17841c88347877e31ba148c391181607145494095833e449c04a829103420e44605429180020e445f64095872230aa014c55900520d1c65281c5068e32941488c8b012a32ec28f848b09221bdc65f838d17be113c2158a2a837719342a48620812b0d1c6528029012a30840dd8a1c812b002c1488c8b068e3294327864d089a32dc2a38a1d188a02544248504812b151c0008c030c9e147c28d856918ea0254658444d8b5e05e417a82eb188a08042264347868e325c2f9802904b630841488c8b0c5632dc1a38c9707360004601850f0a6d18ae1488c8b068e325c326848b092218ac6108ea1068e17cc64b462b8be6000460181a5073618aa1a3c29119160e641a343a183e228f21a3c0290742096c61083470002300c287829119161aec2a78cb70a6f1d0462243a1997e0a4464583470a6e311434b86d7074231d234bc291191615741ca869718e91b860dc8cac868f000460181af18890a460148347052232942a581c5224d0a461a38291192e41e465f86d78aba1a5e87987c2868f0a4464b83470d2e0e245ef469789160bac06892fe87430004601848b05d6176c6738b6e868f31d41a3839f19490d1e014803322990a4683c8cbf09160bac178849108a20a4463a834717be1124214916f18420a7413b8adf074245fc6524347a0f232fc31986ed19490a4683c82910a960d1a2f9c633197d0d1e1a38cbe852341e465f8291068f18cc65242918c9e193428f8bc520a500a662d800118060bd424582eb05e2124462281ad005200b40188033005e2e4c0ff8c2119162f7c14981ef04de1d8c65f844f085629e2014c02905220d1c8ac83938c9a0bac1788295052615242f9436980021934171864b05e20da21a3c29100520004171864d0c960bc41a383698a3a402c93d434782fa32fc62d863119790bde4fc82a913f50a4662d802905220004601864b047a090411f8cbd1fa22eca148cca500520bdc8728c8b0a6e0004601850f18b631140d6864b052243cc63a801d072a059c34b86930dc21c4c1b583690aca1cdc1fd83ab0b8e1fc46584291994a316c31d8cbc805300a461090f50c9a122c24882911d421112148cc9719160d1c0b68c5b05221d721a3c00b02ae193c326839b0726329463a854d0a3e1412014cc970002300c62d834717be1b5c645839700511b5e17582f102f20a4c46c8bdf02f2325c0008c0318b631140d6848b092232fc224842920da071c6754347992e316c1a3838f0eb90d1e62d8c45192e05e417182eb068e0bd4645875f0dae32dc10081f1072e20823b1c0010c9a27bc88f90ca8ebf325c62d875d8c6e32fa36bc001180631140d6854f072e1aea315c54f0d751566622819f0002300c0d08cad184114069018ab5156d13f6055900905b6046a27bc3f108d2106a277c30d2039100617682df04c10ffe005805f002d0f5e005906a86bf002c00b805b018d0d7615b82bd13f506ce47988ec828f002c831409382720514469400b8016375200ac33721b900462678c948017213400a88791c560044005864b0fca1d7c0868c4f0c55) (ReplayFast.packedGroup 6 0xe4c1af85c70002193c3268049008a067c2b385690136141400980cb08d2029400180271786302462b827702ce29f2013c24117ba307465c833d004e150c0b3872e86bf00bc05380ef21ce032a136c2eb05c60d14128426b8002309c5f3824118810946245848309b618a2121c00104a22fac5ff8243173109465d78241048a2e8a11fc6bb185d05962a681bd21a5024e2f185a480ef006c8b3823f000205940e38031008a01dc61a8c4d067a0bac1718345014a319c626848b05d60bc45c08b6f1fe208941ce916f191a10ec21e8ca3052e2f441398ff680ef30d4626833d05d60b8c1a2800117ee0bc403b841904c6024c51f423f800231340b292a1038e00c40008bf7047e2eac11e804506be029c07d8bd082cb05946338251113505960008bf7189a30d40d682e305e209ac960816484d700045fb8241047e327c20c8baa84a309441b0822484a300045fb8c4d186a06b417182eb05e20e345e890f5068a304c1498a7482cb30d40008bf700ee2774049c1df012502564cd85891339024e84f8c9a807f024c82f88fc803709ac1288029012a006c01f8165205e00046038be7187a2dd44af850f034a07d4011840c84d7025400d8c3484a3025400d8c350036025412842658c9a192c294826482cb30d40b2825180f20e8c1cf8c3118561c84879909482cb30d40008be7180e069429c864d140e30bc0b291110c6a1704211871122ea2ec462185d50c5a30dc1288c4082cb30d45038c2f00022f9c603864d04da406c62186330c5a18646188c41214a1b9c12890f30dbe30dc91d8c2a807f006c04a816509160bac1358b6f00f200fc728426b89160bac76586c900f20a2497f4165812a006c0b28c3d04d630bc1df8b1e84d705940dc848b05d640d497f4225870229fa0b2d0f500f330d41cc8c2e8037006c84f816500f2122c1758045014a3fc203cc0790189059603c848b05d600bc97f40798052025400d816500ee0bd424582eb04d600c4019802f005a0f9409581ff044a096c0f7807903be2da46404079946e229403c896a84b7096c5c0422582ca00cc01883e503420bd4175802d03fe122c017807709220104112836b088e276c29b81ef16fd0896020816503420bd401882eb005a07fc019802f00ee000432782e305e2443411285c509d2153c846829d082a09a4166426b812a006c0b2807705ea0bac1358049037201141f283e9193631f40ef80a503fe48d45c043e98052025400d807702ca09ac024819f037201141f2822501360bd424582eb014a07fc7f889b30b8e096c0f78c6107d2077c1cc8c8087d304dc4b5425b87322dfa112c2f505d6192c2f282010ce60ce411280a504b5089664d8c7d193a077c2ec822487cb304c1cc8c0c8743029491b436b83be29cc648426b84d601221b3c3a3181d09ae0b2807705ea0bac0dc826b1936304c0ef85d906ce3b2c2f28c9d04020e821b3cc9b0bb2077c60982f505d62e040ff81ef147a45e42f2426b837209ac1d18c0f0e4243cc4ac8c1e84d705940dc807705ea0bac8ad81ff22f2096e2f2895f02ce28f454c862b03be0f0c5c34167892a122c241849103de48620b2c001092a122c241849117ee059c5f7816507462fcc39090f3180218b45ff416580022fdc5fd8509163a226c0dc8be3260605920b3c48b05d60e640b3819f1129059e000839917f6142438a87110dca155c0b2d02f16d901de171909f01e5006e04a825b18ce006c00081d917ee146400e86e1182606840b286910b82059c03b8c7c82cf1b941c8919119ba2e0203bc00117ee068424582eb006601140528b8116de16cc1ce8543191a1c84651401b812a096c633801b0052192c03b839118fa00cc0b3826b22b63274051848b05d6192c5c08ff1078607cc82988a912fe489c0338c7a84d7177c815416785ea0bac0b3836b0409059e17a82eb1d9609aa03bc0950002096c5fb848b05d601dc0cf81a1182601340628b6f25fe32545b84077812a096c633800117ee146400e801b0052193c32684830c96124403b8c8d06ce16ac1d5846b0dc619f40b3823d0c1a327c20d83fd047a19343258613164617f464f4367812a32340008bf70a320074241864b0922148c90b8c9f21ee1b8c33e920302cd01de327864b00ee171c2e985a5203e327203bc2eb09164bfc5b780c5014600045fb864b07ca32748668367075601dc37943e58bbe40ac64a88ba86cf43341d583eb07ca134496e8c7c84b700a41b3825a86d7177c1b5915b13650dae01689b286cf0e7c1a3c48b05d640bc5b7425b8bb61b84605800117da143c12d9303205e2dea12dcc0b0c960e042de80330e420114639809b014a2dec63083390c5218b46389053231211a495e4163837207fa00dc0950052000417a82e303d6006c5f68c6b03be295c0b184e918ce0e2c1c0416398ce00045f681af18d6077c28985db0c9a192c1a383810b7a096c63880330c161834051823d02c61a54358822b067218a43398469237217921a3c00b18ce00045f68c6b03be144c2ed8483092a0ef417a82e303d6193c3268a550bca42848668c0b26062dea12dc3810b7a1c843168c728037120c24a83bd012a00041b5801b0a5e096c00583470bae0004327864d075a0e7c58a83e9106e17945ff85050a9e18b460043478016000417a82e303d6193c3268bf703be0eb42ec8a5114b6))) (q (q (ReplayFast.packedGroup 6 0x13e4278856c88c71e5c0a2887083630c3c18988850f9a4a840d884f909e215aa0d8c503254249ec2ae91a90a121db43c687790b66118c24f92e70e7219fc0d84509902a004c06381450aca0adc05a8d7a89cf13e4278857084f7139c2fe827a82bf022c0ff4093803e404c189830f09f213c40498ce102be123225ace31035239ba246c0090091057e00f9013061e0c4c04983430be60a7c009819f058a42c40af861282c30294602415f89e2140c306801f20260bec27f8155091a057c25a85b302c202d42d58d54896b0554740448d8eca1f9c28487d5095608b42fe865a82bf003c0af85b300e6058609681450aca12342fe87b482bf057c0b084f10a06183427f8157096a3c5c7478f0f0b4a4b1429c85c70756181484f8eee8c0b0e7c7f144b589e2140c306815702b2003c052807303fe36ac27c80090026140c05a80bb01ea1dc43b48785041e12d43c885eb24a603bc3c586271c4517ce007806c8127003c036834d09fe13c4009850302aa17cc30292a1012649ec0638f591caa35dc12286138eda04b40a280a50f4a30144074605869a181427f84f102ae05540d180931caa3a740d08eda8c0b0d3427f84f102ae056428187c50f9618342fe8e9f1dbe3d642d285df04023d740f887c08be7055c0aa85f32542068c15b87c48be70d3427f84f10a06024c93d84f909e2004c0aa80c701fe16f43b681450ad646a440745bd9aee36841208d548b6f002402245b38bfa1e5a2cec00f021a01b22c9c15902b60c4496692cb05f115ee40885fd10f5159640785fd10e1155e3ab85fd0e95150e1988315202514fe188800f0b3a4b3229bc8310a6b050c3cd452b829205043ba452989fe13c4035831d0b464b32293c7970b121d92194c3290f7104ee293813102761d0a293c775025e1d3a292c10d0c960c8480945118a22205228bc8130b122042288c5fd1109143e3e985fd0fcd14263e980b50ec9141626184c9168d139e40985ff10cd12e616d829284f717ec4064225845a09ea079c2f501e6177c1124495866247fa248c37b221d1236266838088d70cdc0458122889b029c08d443b866e0faa20dc20b21110ff618984b307fa046a20ccff1224a090a206c5ff080d0ff697e83bd18090fae26691990016049a139c27304de3a421f4cddf04e2370a1f2c60724a649ba1e2c4b1099a0c8408d9199024e0ef6028800a876f00e482a43938996460a1c0c4af09bd069e29d81a717710dae8eb83710a52199a1b4c57b06cf01541d4400b80163d6a1a3c00b17490bde0058f6085d7002c96942e380164322148c00b1ce509b60058db484d7002c92d42658016493a131c00b1e31096e0058cc284a3002c7a44243801612e2112c00b076d07f600585928377002c2db41ab801648520c1c00b2089060600591d882fb002c30241538016141200bc00b002d04fe1cc91a30aad01e603c8d2907823e6203cc3bf07863472013c6690ee6472200dc0290036009c09f8079068e054c1c4815305d60bc4149869902fa09940c0839f18e506061cf82650a5505f60a982eb05e20a4c34c852682db1054065415380020bc4171855d044a43cc32682eb038e0d141c686290526149c311862509d2439c8464079868e01e4014801b004e157487a82250306054c84f85e482a7193c45b40798052006c09f802705c60bac03c83450c52054c0b3c0310089054e87680c480f3002c2ae90f5044a00c40c181570c9e193403c81fd0bca1494282818b009101e687a82eb0aba089487980790306171c17a820504b6177c656819f013a0e640008c4917e2321c28b8c80827f04fc013801b02a6193424584911d4206020a9d0f5027f006c00080270aba071c0a9838d05d60b8c1a280010aba071c0d5848b05e20a4c093813f02ce0e8c625416786ce09bc1d18bcc827f122c2418a0512b604fc26d8a0a82a70bac00d8001004e15740e3848b112901de03b81531482161c52141538b1a162455d4077957a29142c58acc804f01dc00d802900020b8c17582f1068a009c131836904a1009e0058029003601dc01382eb05c60d1432784950c9a120c325815304da387433a85e302da0ef40b3817d0a0a15a41c6417d8ace0e320b6c00b005e193c326851f071a42348a0856708d20e4c95c850482a700a400d82eb05c60d14128800b05d6192c326802924f6006c01382e3068a193c70e867502da054c28f908d22823fbc0be8567102a14120bece1d0bc245fc0dd82f505d608041c98049052200b41e28c27057e0bda0a9c02905d6006c17183451c3a009c38e817d0a9215340a9417d801600a400d802705d60b8c1a28e1d0bc6120c24a83bd0bc21c740b3864d00020bd40f5864f05e214142b4817d052600c490e90cd040908fe15e8fc882fb002c326864f0bc6120c24a83bd02ce14142b4817d21a6054a0b6c2eb05c60d1470e802722ba34f41c9817d0e3a054e00582f505d6178410085e3090612541de800105c607ac325864d24f6193c0b381530a0a159c14885f302da08fa0a9c5e105ea0bac100800105c6178c0f585070ad2054c148816d0be5059e4038809078e202a013c2eb05c60d1400082f5092a193424584830c96124411e927b048609ac136915d1a7a387433a83930bc2178c0be820103d60ef41af8027000a00cc016844f000601c4020816c804f002c11e82431a7a) (ReplayFast.packedGroup 6 0x4a0a1b4c0f30a510d6e25b83e4869f12a4277433b88d20e4a18cc52507890bae196835a854312b427b413d85ce04f2140c3b506d109462909092849b0ccc1404237991e01c210cc31905d5085618292b682b70ab487f414f8002093209ec2f504a104ee1968bb6826708dc2fb40138fd2004c079c13d029d004e09987e90276004c188831d0a6d004e10a801300ca0d3c3fe4013842a019400987ef02921d22009c21500ca13c428182d90966046c05980130c1a03cc3a7882f1006435c2fe815a81e70524079415b866e0862079c4f10a06183496685850eae1d2c2ab82a104320ccc3a6401385b24b342c2801f0026056c19d874f026e1d1c19b84cd200203cc26f433ba59a161400f815b21ae006c80042d985b21d3c0a5882885430cec32a87390d6e0a8210cd2cd0b0a007c009901301e632f210ac53703c7004c3fe9113065e03cc295413b82661fa42948219025e04ec0f1876902821d220f1c52903c504ee09d8214843314a40ab815905b60c44231821482774a9c09d42158a6a1fba0a7c31f0986053a09ec31f0a8504ce3f4813d026608543ac4133826620c209dc13b0a6a1e9a0a7c15902b603a4284413d80ca14dc099c311259a161400f813d043201940a7866f0bc604cc19882fd09160e82099c15702b2056c0aa801b05f20d0495081a30265053e10c8065253a053a10cc0a30eb104f6188813d025e14a410c81410eb10d661ac8d3903de3b3210cc7430a7e08643c845098c964ac21a7c52b0ff6055c1a4853f0bbe2e9a0f1c157069214fc952412f89fe13c41a792cc81d304f4418850905b604f409784ff09e2078c29a806500ce03a42c985a7066614420f1c50905b604bc0f18249066614d409e812f09fe13c403280670b4e143c288c59b0a21143e09b87a083c7050c28487cd0a220a7c09781e300ca1e6a0f1c12f0a1e0b6c284859d0fd2216417f90890da61a940f1858b10fd167609784ff09e21fe43e081430ed212fc902806500ce02cc28887cf0b4e1fcc14f8667238a162c2fc82d50fd9166e8e282ca8b271f2410f87be8af706840d78ec88a13067c16d813d025e13fc27885090af6019403385a7238a0b422bdc537027b13e4278815702aa04f42bd819f0ada164c1a081a28b27192c17e457b8c960bf409e83410f9a144627c84f10ad64a8217ec593012504f609e8511029f1ee4096879a827b04bc27f84f10f1104be3ac812f027a20c2097c12f029e21d2150c2a1045a0bf22a1c59b259904f6097851110ea04f43dc452b865e164a097c149025e19b4418452784ba0b2a097c12f17c2004c4189109069a441c2704517864e1ff2097c5170f7204bc3cd45178a561446087864b0a85139e27880130a0605540648fc4827f0f0409f44c3a5964b32231d2a504010416266812681df055c74984f90012004c28190e301de189c6f08f25208209dc0828efe87d32e3c25690fa85b305240a68752854b08b48e342758fbe082c3fb424982ae056419b815e83bb10fc23841058856206a074c0e90f9e1fbc10f87f881d303a43eb82170fc103a6105820f1059024e152824901260cbc196833106460b6c27c80090026140c31187e90f721ff408280e902ae09cc16383e90f9904163dc81090396055c0ad815504121f34163826105b2212405980d3055a119c6e28db11bda2f04082827503ba1a2436343e982f6034c6e1427388c609cc1f48dce84e709dc1398e8288c73b841398dde85b3002400980e8854b024c196881c8493024c196881d09ce130c08484630c920b64049832f064620543f487fd061208b40e5820d054a1b3436387590e7e1adc614824910b202d4287c0670f35139e231865105b2024c196833109f213c428186230c1a3c840ab8e8f0012004c13b80e91bb9130e04983310f71118e04983310f722214049832f0ffa1fa40e58815060a0b64231832f0ffa1fa4107887f002604e409688750f36009c85e4463865a207415180d30026002419880e9045a04241918bbd0d861acc124812d016648143cd43598b5e0d640f981f119f90b663f485110a06024c19684f90c4617e416d82d90cc612dc40a85ff10d10b66198832d065e17e45be8875064613fc27c81570cd60d0485b8815103a21fc3dc87fd060a08b4152820f0212130c0e58ee11d063b7461282d903ea09dc34781208363102c89640938036002404983150362143c1a241b1812614940ac815b062a0be400f85850b6a043c0d887650e1a1e8a099c7610f4204cc3e341b1862a0d1429285f302aa16cc00f409389e2140c04981b109ce16741878313068618342f984f909e2118c67085850bd636ac28b80b50a4e1e42231c58504f6118c2c4857b0bd613e42788ce088c71e5c23184ad025a1ed426684de8b3b139c0d8809302b2056c17c859d02aa04342f985b38012043c009860501d216ca302c2c5091916ce2d981df172e03d45da45b3a4522e722cec0090a1f0b1c02444e782b2056c273830f17ea0be2273c1b1012613c40ab81590012140c0ad84e705f2167430680a503fe1f442878c3f183607bc5c644e78b0a13c4281834309ce183428785b30f7e07142f545f38026031a2d9c15702aa3162273c3430fc213c40ab850302aa18342878f231d9e3a042eb81a11fb207143df41b18fd20d140d8815502ae068c0cf84e68a1305540ab81a3033e)) (q (ReplayFast.packedGroup 6 0x21b432484ab07fa1eec5c4888107a2217a1a8c35710d6045460b83510cda139c44383ff1096205c22c82b70abe17f426383930e5a191a1a8c4e1182e12cc8e6811506aa0d441a984170ee610541ff8817110e03542fe8df71cd23dba1abc86d06ab1234234886b08be10141e6929d06aa0f7c1ab80b7110e1fac2fd834e880b1234234886b06aa12342288357080a11743db435786ae132c25884de880b04b41aa43df89960f341c0885a879b1234234886b06af0d54246845f0cda114422e888686ab117c265835506ae1df43bd83810cde1e4c1e8878086af0d5c1aa806710b50d5e1e6875a86ab0f3422f84cb06aa1d141ef84b316f21d521aac45f091a11a422884cb09a612cc8e6806509be02cc336866f06aa21041ed886486ab0d441ab83550942101437d86f90dde1ce41d784f10b0e12d2278c87d0e161f8a269c77b078e1e021e6c4d309e20f3441c44f189a60f741e9884e89a7123423484d308be05043c38249026a1eb2269c14109a50f161a883570789134e269877b07a61e02269c4af08be132c26984df0cda19bc42283e110f9134e22f84af239a02cc035848d08a20d441ab84a3080a1be439c845f0996137c33792410fc60f843ec43cd879a20ea246c4d309e2123442d44f188be1384273c66f11011376258866d09b9134e26591da88bf20cc013c02702861e72013c02710b6019c27343d789520e1a013c027091a0f5c8e4888087af117c1eb87bb110e192425390e707fa21b222fc4cd07ae009c5c743d787ae21aa135c31d00c209ac08d43d788be123427884d308be0f5a278c02707560d441b98f7e89a719a4440445f90d6117c4254027804e134c2374027804e139e0a4875a804f050c3ce81370f76305c40b82bd091a2204013806521da221c3f587ff094e17f410583270ecd134e246888108d2132c228886b0a7e0f5e1eb888687bf0f6c1ef8750896b0f6c422448d87b60f2c41d447b8e061b6222ec4ab06a20d5c8a9843b8bf642421ffc3ff0f7510b6337929a8833133425984de87ff09243ce43fd82120d5c1aa84c708b61b2c380839287d712cc26d43d786a20d5c2fd84a321220ec21dec4a307790f162fd84a308050ef61a8835706aa19242fd913708f50e4e1ab835301aa10b20f2d0570969053e0f2814e825705f4095418d845e0b0c0c6801286d308d4009435d857e0d721acc4b10ccd0d1e2668183024d0ca619982c5240d0bf608684fd09310bde21484251bc90b8e0098061018d0b66045820284f737946f684251bcd06de0db8cac801300241c9427580120f12136c009077909ae004843a84cb00241f5426380121062124c00907f9090e00483d6843300241ff400b8012002a0fec009068d078e00482f68377002410c41ab801209b20c1c00904d50606004826482fb002413141598012090a0abc00903f9055600481ba82a7002491c412f801206aa079c009030503be0048180812700240be40178012054a009c017001300240cf848c801f11f409340098f9a04bc07780f3002600243e6812f001e03cc268809300ca13fc278815500ce16ac78d85290a55055626880930ce903ce00784d10f9a04bc04982d8801f003c07787cd025e16dc009c0930492004c418820b0ff903a6208846e801f002407787cd025e003c2db80ef01d2029409440e9825e03bc00484b3021a046c079833501d205641af80a5233903ce00d901281d31f34097809301de0024259809b0652019412480670a224b0c14f833f0daa1a2408d80b3231a1144052882b2339003e0498829057a13c4281800f08e611c460b92110c1a15941658ede801f210c23386751e11002607787cd025e024c0ab800902aa1494190920501d20cd419b800f23ca166c1f28669038e1784022914f014a21d404980f3002620c4105827a81e709ec269815705c5003e3e6812f01d203bc2928337066a4814079809302ae003c2cc80710a86078c9508527059602945f08c170bbe11cc13a887508ba09ec171d2bf1a0509d63e680f3001e04bc074859900e203bc2928335066e150c04981e325420b2c60b8473240a149c5f085df014a13e4281862305c609d441442e382ae117413d92bf1a56349c3168d2c84f705343f741e381e6003c074859900e2481404981570bc617745f0914f0a4e02940f183590fde05343fb41e39dc63c24269926c82b3305c17140ef8f9a04bc0498831026e1ee2074c0e90a49024e278809301e6140c1b48159058e1834162806503b2004c0f18f2304f6155c077814b0ac9078e27885030c1a024c032866f0682139c62085650296155a0acc09306224b340ab81551b4504be29a812f01e6145a097c5b70a6e1f340ab815902aa024c18881eb025e368c3e68093062204bc00d82fd0682078c0f684ff09f207142e285e88af312b42374517812620c2194c8310652145c12487588a87133429fc4b121c114a60a685288a571f5c417858d104514a643887df0b1a214a288c7ef0fae20bc41181cb0616163486f870a8a1f0adc2fe8f5889cf043418e901285c713c40048503001e182c17184e68a130cdc28444f782d631b2277c5e90af217aa261c235240112a6274837488c71a6c0ef9242842b0adc2fe907304290f9619092d4878b04440c043a1874223440a1895c874304b409b88ee87270ccc0e681ff0322192c18f81810222) (ReplayFast.packedGroup 6 0x4b242b692310a920baa083c19d020e00440b884710e8618945788b4716b22ca493a849082e3041c235808b021e0b5418a90ad0c960d5c126815b81b6074c009410794d61d6c16a8171033a025c56586f700ce0c145788aa3129e08b410781cb2416041c61d86c503ee1afc03a815b1b5a2d620cec4770eb505c616a875b09760c548ee8171012e2b2c37b8aa3145e083c0ce447780ce2d42206c6b908f21b3c23b840c8ebf259409688f68ebb0104079475b968e0f2c59c4731843a067237bd11b1545169e06d82188afb3b647c58e3885ab2c3416a82fc89ff075481342d580ce2ce416a82fd8286253a16ac3390cf20eac16a813723ca2f842c7915117c20ce493689d305fa481483885271eca3d3422d84fe85ab29ac5b0858b067219e409b83ab057a050c4a7821f0c96043419091e517c248142fc85230166169c35482d509f615f439889810dee262a398c33502b21cc2354c2ff0d511d668a5829c8d830c8425f91f302ed06660cc829c85571ad436983de833b057472240d98c320aac06c8c650d8206723abd2bd21de18123aac4b10cda137a203c3ef080d038e8ce80e30ea7037407746a9a3e21aa41ef4751856a47ba20dc4cf08351d3e25391d28e9b0b148d44197832e17a23a5c1d300e11d0e3a183868e93240483b85ea8e8f31dc05f8242889708bc1344447888e112c1fb901b1d15094e1298cf08e8b0c7c2cf851d0ccd1d0e1db855121ea080a0cdc19b218d1d0606b80d513291aee33586ba8153192c03280a88e7f035c06a899082b30d5c1b5808302b203cc16e82430306472a39bc2b31a951cbe30090048e5b0b0c89f47219306087c4b5471981ae035444c471583a61bda22ec45d19051c4e30480ca8e231864506442f81ae1864217459188fa1642387c3cb168502a6054859b80b6060c235459196d64732054c05b240a0c8425f810d066a0d5c12180f3037602a42c8859a8b7318644cf44f981ae03544cf41b588d63254245808b066e043c94e918b0a7a410c27c81b5007616e4894470d8b162c3a382c2ad060a08b405d92928e0708740ae8e428e0316bc85e46fb92ee16344ea46f78666428a379c19303160b321b4c0850112004a000c00106d11bb602086eb8626030412146b38626305c35946e78d16245236fd0730df91b760a588aa8db3051448546d78296225a36ac331099e049c366cdad01ba0ef2365c58b22791b262c68b648d8f14a402446bb862640ec196834d0d670304166804104851ac62c3858b12f104e609c89848d4b0ce41ae4047805a011a350c1cd16e50f6616385ac864b0c9457943c987922ccc1e483cf162d0f261ec83c9163d07460e781d10751106e097812687bf0bfc20d43cd86060f321e2c4cf078a0f7a34cc12f02490bf6267864b23ca12fc14082fd07fd1a5e140859a8d1f052c45c468994da161c5374369839a0da232dcbf91f7919567848ec3034239d231ac31123b9187e830909f03d5187668b81f119e917ce30e861f0be518ae2a2838286d306441b4814705f106d60e68311218e14f42ef81b503d518a62ff89ca8be70a142f9462788fa440a2bac4ed0ae9160e27684e9259d130e30f8298896f01140178033236d024e25b85170cce160c049413387ee04ca06fc0df098504ce30e813283cb079471f8e89034a3c02311ce931e26069472540598662133c087812703c6016421a461389d22b9a304c11120b118162f484ef0b8917ce8338016891f11fc24743858c120e122dbc3cf117916ce2fe8ac48a13073428445af822249422d5c88d112602d4456459d863a046a2cdccef07c9165615e82ad0b29039e07380df0025165615b8aa88b272c1c55985fb155d15961568a04893f08bc14e449d893e1274462455787ee113a203c5fb080d04ae19b812a870b0dbc977418f870a063c2ad4537801a0fe47f2453580c2004a046c4cf066e3fc4093808d025d0a9615182a48a57111c83c84488a53001c06540a9801a02a469b4525846a0a72206c4610819145e2cf8595002d144619991f68a0719c481d44ffa4ea2bb227ec4ed2325009e013913889e31934837426b896609aa013c719004d131e26381491191009e0138704898f131c27844f9865e0c440e69131231513c646481411291139e1879112898f131c269c8c9026a273a263c4c704922c2a193c3271541131e5ac814b1191130623085fb20e6454a25ad1f9032a00ec6db4347866a0d1c0289198892b0cb41628e76891b12fc3d4445fa3da0d32206c0bb081904263378ba6804f009c0a2810888bb074c0c14453877a3fc2136c331099e09b46d6406380c6004a202c51d0a360f921ffc4cf07bf0ef41ef812487fb133c6d68331240a09b6136812687bf016c09743cd8e16082c7ff43c587f2037405f91b2877b021c041801287270cdc0be812286d70d5c19a812301b6090a1abc087241d098e189833104c50d5619084bf06d50d4e0c18b6a86a30cc400791cc804f009c43b814b0f3a1d6c033885b0792217a0cec17b0339042643b802788be009c1aa81090cda21b442584e7110e114c1f083db078a17ec3ad885b0df2019c39c8ffb0f39042642584e108a2117c013835109be1304266885f0f760f441e381091102216c33283bd110d0d46257885f078e216a013c02710660d44435879d06a6221c24a812d0f750d4e256884b06aa))))) (q (q (q (ReplayFast.packedGroup 6 0x4dc47240df8b5636aa048c927026e236a037c0cf01be11ba028d0b30db10006350805100de043418e80910b2e13dc000409180de019435080510a4a060c048452580de125403286d30d424aac0c383330dba05f47fe85248dbb1b640a490c48db322e409b88a08daf19cc88486708da7484403786a100ca4982037c6a100a20294037464f962604dc0a188e68b2f16142cb801f0001193609e8204802f193432780168cb712cc63b463d895e42d231bc145129d18a631489890bf62632314c5fd0c51025604a896c8c5f18bc32d8bf91ea218dc7eb462f8bf218bc5fc8fbf0c7a3d4a368d1fb14ad01c602a80708d9f051452690f115611b160a28b28894b129451285fd13f912962fd85ff140111ee709811f1a6111560a284a4867f11ec19f440788aa101c92044d196ae289c2688a668d8305145b146bf828a28ba35dc14513a51ae60a28a6a8d6b1154203d08f080d1aae0a28aca8d330514578468f8b161aa2344c1450edd1a1e0a292768ccb16242c38a488cbb051455145b7828a232a0cacb4911860f8458f4181828a2d1a0a5cb0d028b05140a58194807700ec29e414b8302052c2db88c28327192c3804001839a0ccc2788155039a0ccc2789025032600040ab81ea8c4741742f2460b946616c451140ab8156032a2f9c2cd0699124624889488baf00bc07545d186621aaa2e6c61121dd127e067894511f2127c05d87368b93186456d45a7a0aa39a401c8122893f127c481457d810e00bc6db457b89d213ac86c440989461022217c45b085d15de974875e880f128c2034557907e05ba2a9c4a30e5d11962328b20827304e45384537850e17ca049c31f0125016602c8dac8a2f044429b4509921616c449e424f849e2612268c2b502ba158472b8f8b1ea112ee91785230c1912e62c6870c896b162459e44098c02469c8478408893f24540ae88f8829b0534390449d856a46d2248c619123111e639492e688ef161400f827c88c31a2452e44578cea3d32206c40b04f900d601a92648803044c38a43d58aae182a0c8c3330322127a1e7cfe90b750f263118da50af6188a1adc20303fe151c09e4355967e02dc49c435385864a2a136d16f04da080a191cb6b08010bf62e482fd0b9a17447dc42fd9f86175c7dd426d83fe408480f85510279094e69783c11f39093e4e385b113ad091e2e285470bd505360a68217041625da0a6c9ad041e25ba09cc14d0271015e9578056846719c4623414d829a08cc1e480670db108ce0a686dc846318947e641f789ea49fa0a6c14d046206040fb4231828a24520fbc14d029622c20f1c35303b7433c6db405780ae004a0e7c619116905360a2814d0302065649e83cf1259060603383c8829b05140a6868f032a1b5c1e4866509a2305c1fe846508da06042638097039e18940a588c3116a23342d886191f8d074630c8aea832b065434741cf86620b0401b920e832b0f240ca81cf00d61b5a0e7c3c903a2073c36b41d18792131c22b81d10dae12f48e680b303b60f54467849d118e0c2c203908f22a9076e0a588a683a3305c36b41cf897a09b48e641958296230a095c0070091009e2bb8026815308b418286d301521ad412340a98c921b4436986c30e6a076a046c2dd0d0d0026046831f0c9600240e8810f0152073400a808b066e142411981ff207203bc2a981890076145c095825308fa4b6a054c1d100120234054928d253a08c43458195039e0d6c0fb41cf896a4a4404b92571abe04042398ebe832b023418f80a903a20cc41a280090d164a74118928d00ca043c325824f04b2073c0ca80c3077a078c5b58db6832b4a4404b92ed032a0bf492b8e35145e06bc2b98ec485fb4a4404b92571d1908c617e823105550bf6163865d05ce3faa155c04101dd002604680a9055649cc0e881cd021e0054045850908d64084004927c855702a417e808d00ca0aaa17ecacb05fa023405480650daa2d4217ec2fd011a019404b862516c2253c5788b590dee02d493a80d71b4e183c70f42fd811a02a419682fd0cd64a6a17ec0a9011a0c7c0e8921123ba07de04b8b6115462d6451786f708b6084c2388f0483a302340328b50820f074424c40a9961a0bf4032808d820e02343328b0d00ce0bf2046c08d0152041c335845f055502a658681f7028602340838b39129e02a41e28c1715e218945ac927516a611b41aa912f165106ae0d5920485d718b4724424d85ba12e209dc5af04310236535813b020e023412682aba51a2d42126c6650cd640ec25f91cd174e2f8435d834d064602cc2fc829f15962a8c5a98b39060a08b40e5870509421184206413b82762bc2046cb0d05fa29ac09d920503ee09340468b6b08d5093609d86c1059649b41558acb049a209c51742ab9596016c902875d161a04ec9368b5315462bc4155870483ef07dc58642d5899e1a62126ca871426082497a413b820e04ec58682fd020e02a40fb415b81160d5c235815b16e507de09b89d2833b0cd41ab85a70245041e0838b6082e3158415a857c820f0b5418a8107033a0cc47f58171215a0044235868b03ee28bc3128a6b15e208742b0927883ef405c83a82d882e30b54083819d06623fac18a80970dee05c41a28a6b145e495c10e85611d1a3c342a68ca882e30b540ce810706623fac18a82c102e21bdc04b8a2f057e1e620b8c2c1045e) (q (ReplayFast.packedGroup 6 0x1634518429594420f2c51141f983f21b4485682dd06660a540c380488da30ccc37f41f983f2461a365c5df0b511b261998758820b2b3c05a810484c30b1c130433b86760e641c88f8686773dc41cf8fa4851f11a419d828f236d1ac615382af0f151aa605b876e8c93192436046979d3e3d740f88ede8cf70024360467782f2057a2f9c9b921c626da2f7c1430c6d149631481370b2513de4d3814311bd0d6e1ad88db0286268a048c52509ee24741e580908b93172408180fb1c1517267a380fd1bd5164623f8e708acb19cc1c0444b857a159218bc31708951606134822f059d13ee7588ec10856372217bc2f71e81131621284271c2d12f6493812d135d12d609b814311d112266ff83911be512063888a2a88bb13dc0a1812d13590fbe1f7848a86b704dc1ad442f8e82034c4dc43ef828612421c7c245159d0d6e096891a867f1d7c0a18736864b0ef48ce410785e6041a191c48109110c667ec923d1f210bfe2408e5a846724940608946826325042fd8950818308cc4a9813113ae026c0a180c08467026c08a8213818204dc4eb413f8afe0ea2082cacf01762502060c8cd0426041406083350632254a060c8cd020a08cc579895301ae0a9c22d8b570c320c8446684230c4a0ce460b80c1159e0b2c1de87071bda343435e924b0e4a3d0409f8644820b0ce433982bd08b6084c2118339020a0bfc57986191f9a3d941658953182e11ba17fc42312a60c8c63141058846189419a8105071e0a347a18f4d05fe0c8e0ac846e85ff24e41bd892a842708cc21183390e0a1c0400487a50cf6305c0ac8795159e2bcc16585fd042508ce36e834721da0fbc579832512a62a9c0328a6d05fe082c1538b49098a0cfc21742138c323d942f78f6283830fc41fc80ca827b060c94f8012806b04f419880090b8e00d4045846b005e01243388b8b069606e48a4413988d6022c19880090ce22e2c3d9834a806b171c00486710b8e025c37b813d006a002494e834d1e3e176c7ea82331fc204e40e08e7f03be1ae209ccf8b042604e2119c2a5223904f6119847c806b11f42e380350dee04f4119c4b500ce06de31b8143029504f619b8009046500d600485c7006a0cc4119403588fa00d425a80670b8e025c00486771e3e052c10b81430e4100d609e808b04060cdc102846b002200d40db8049030e06e4191413d88d6171c23e802f009211ac64a803d0022408480f808b066e002400d8677097a0d6c09e81ff16e606e4933879d0d0e3d9209ec2df027a11742a7868707373edc7e6839b1fb50d6e0de835a897b004423841398f321d8c39881388427084c1078760896b0f441ed878c89171724585448387a20f6c57c447d88fa120c23e863f00ce295c2458ae108fa1b141f186d105521aa2245c3470d89120e032863e88fb1b140b08af688c3157c80c44558ac228aa1fecc470be50f8e8768a9b07a22a3a0c9c3c5096613343258067217a064c34b8516879f0f3c8768a9a879f0f2c1e790ed1522019c0a1890a879f43b45444393899619bc1c043718e0a07843ad4351807618da152c4e924b90a0e6cf8e1901ee3d52131d051079d096623082498492162c25a42498d922cea11bc8fb0b1224ca0fec6b112e216244de41e78df626ea0f1c8ff0d9624c20edc0d501ae266a0ccc0a50226043c7f6417d92d204d445141478cde444a047c14705e60b8400f858503d6419201dc249011e16dc36a803a815b41cc329408f84920cc401d84cf0136098c89283fd24221a643608785054a1aac7f5804280c709640b7403b815a0cc401d819900c6323c0478c98815b00ec0cc81da811f11f40f191cc8077023c0e68061015a0e4c29a817d0075075e22a85b6811f018c0cc81d716d636dc047804483af018c0cc91cd06a212f411b406380c636dc0cc8495207d018e1988313021a038403192370916060c02982f905060d12031c0db01c2018c29a90cc833306640f381d71b6d079e0eb8591246d075e032808b010e07f4124846d164a079a0ccc3570b360c4c8ee83310486019402d8183015a08d40eb84fb09e618840cc41e78dd6019c04d82490d0e1894121805b015a079c0eb8581004213ac2798fc706e2412c8208f7d1d823e6c1d68391077e0f8a056c331062604343d39237024e02b400582f9090647323d3c331062611f4245860923991e9615e814a8f134af4877470d8e1a05ec3c447a38bb2174c2ed8fce8f430f941908adc828b051449f46f7828a1bda004c145001104fe0a2813e8beb05142fa479f828a4a623cec14524d91e6e0a290a88e47051439143e3828a0f8a3ccc14514751e5e0a289808f2b05145af4793828a2cda3c8c14512991e360a28b2e8f1705145554789828a2b5a3c3c14516091e160a28b528f0705145844781828a2d623bec14511c51dee0a289988ef305144c54775828a27423b8c145113d1dbe0a28ac28edb0514558476b828a25d23b4c14514bd1d9e0a28a4c8ecb05144ff4763828a27da3b0c14513d11d7e0a28a128ebb0514491475b828a244239bc14511ed1cbe0a28a2c87cf05141f34729828a2d12390c145120d1c560a28a968e1b05145434705828a252a380c145169d1b760a28b608db3051459c46d38aea408a350d2bd1ff116ae04280e71ff9037e45780de8b2f0f6c1e8892e8a4b050c096924513460f2c4d644f7924a) (ReplayFast.packedGroup 6 0x3b41668557182e1bd41b4801300e609b40188573070a169406286251736107c04483971d663e947cf8dff04ee0252044c6251f2a381c0f28fbf1a4e2c6c1bd8a2a810b058c8738085095a0a14337832f23fe43b403b80ed01121bd41fa91cb05ba08e41a282cd0372080480f860d15e90226873807702c60cbc142866f011243b4076836903fe08140de916f203e0dd4062824903c20f6c146c1db16b5022603b8163065e0224052925882c701dc873832f21da058c07686f50519058e1978163051b46fc10c428b8082004a0b1d0e700ee43b40768085065e472c16e834502c60b320dace170732380a0c5d0e7092204b44c780b503690216042805f065e46fc00980c321ce01dc1428625095a19bc8ff801b009218241a180a503fe08140c581bd203e4084131860d082a18ba042c32f00ee02243758073001a021492c8f03018d0226197808925c607fc60b91fd1ced0a16197834d06960b7c03b83fd02c702940b1425b928a02ec48a424b816a0ca2124c489073e0e646f841f781aa035c4cb41e1885e1d0457141b5933e08b456489d8833316e44e741878c5204b42fe81478bfe250a09cc0cf082243aa07cc4ed230101de07c807723520782090c1f7222902f62fe85ff16a901de07c8121065e0a2c03b8311085a409429e8ffd203e066429b4077853e03e405e813900ee0cbc8ff90ed0242185c0a3890314de17f48f1845109c219bc84b414781f20b1414f813900ee048430b81470bfa06d425781e10cde061c270845123c623e20f0c0f9017a04e4876916a836b01dc0a385fd017a04e40da8b3b02be254a0dac077028e17f4162829f01f204e409086170cde138422891e308f2126c253818711e1051e03b868b01f20b1405e816f02420a3409c832f23fe28d40ae8b650cde051c6e080cf01ea355a0c3c0f90cde051c183417188de138205ec13901f20cbc8ff90ed017a27640968954817b04e403b80f921da048430b83090bfa02f40b882c5030e12743938735201a31fc49a418791f204b44b44171817a01dc2fe85c701f20cbc8ff81210c2e462c1a2825905ba0b7c81687390cfe127414a8171179d02f603b85fd0b8e04e407c832f23fe43b4090868b030e06d48c5816f017a3ff412d40bd8bfa132c87391db0b5a033c24f857308a2134405e8409018a0e7c6cd41b58b8e061c07c84af00ee17f41848139065e47fc090868b053e0a2c14282490332092c1a4820105be0d2c0da81e121ce0bec4a2926b11f106d62e381b484b707840dac54903ee0a940da41e18b8e0782125c32f0a9e3ff480f902123ce005c1a1825a849307fc27f820283c3445431084ed09fa15b40dac7a31e1e173c78e418782420cbc0c382c523ba450c16f817196e616ac8fb415f816a0d3a09cc077065e03e48ff81210c2e04240338e77092a019414f813902be17f412c902d0e7219fc230864082bf04e424a806501f21a2c0b78067021201dc19791ff0b5229bc51a82490e0504e607c832f1cee0a7c033903b021201dc8ff81210c2e2cec14b83090bfa129c32b87390cfe190c228845b07d6132c5ad40778d160cbc07c91ff15a21a2c0af8acf065e03e48ff81210c2e04e40338e77092a01942d48077053e0a345018561148e0b4c10e87391bb219fc07e8644827304e4373415f827203e434581091229051e090828b058a03e4345832f085a19bc0a3816f21ce153c8a383c882731a2c07c90ed025a263a07cc03f01f21aec0968636807f03e401f850502420cbc0da928708d641340af40f98a0a132433d81210c2e1a2c19780671cee01940b7828d0d7e1ae435586d902e2129c38585fd0e7211e435b80f9049500fe004832f0a0600fc0f0867a807f141435f85050cf61a2c1b881390cf61a2c01f43718aee0dc44814505a5120b140c3800902421a2c19783452316450c16f850489930024090868b065e0a7c1a6834523160b7416f84c9030e2f3c282cb7323ee02142a78505038e05dc07391448a0b178433844c98d160adc15f876483f33c2c2e58f0c828f0cbc0a3412182420b14024802f03f1051e0a3866f0bce0b7c2f4851b04021bcc2b844bb896200220dac08b097606d40ce81d300e500fe08a812d0daa00fc3ba41e18ca24a8a01fc11503c200fa25dc333011636dc144815e865302dc0968988860f47a427042fb8cde43b434584ab05f62b3c37e873d0d020c1c4e442fba1da1a2c32885ad022a033c14f82fb025a273217dc5fb098202dc2ed8d6c85a72afc3858a46856b07dc87741f982421a2c8fe80890d9105c632886ab0d7e1ae436c85fd02ba16346df84bb1b75048634583331cee07e4194834d215a462c18a8121120605c431b866f12a624540f088f882e31e44489866f02e22542090d0ad062a0d3437d8121052f1b043378b6482431bec37b81f9215a0b7c885807506660b7414b80d1002a0bec1a6918b06520ad435d85fd201a1ccc39c868d0d6e048416984c88243141409044c98d7e1d4435c42b58cde2d245198a6d13ae057415a84c90bfa403439987390d1a1adc8f581208df71a2c0fc8329231642b418a82df002a1bdc0b8812d12d207844bd417194de28d40ae821d02e11bde345834d0dee19bc5678ac107a22ae237bc68b0d551b563bc812d0eb515de39780350aed1b4636886d513da287a36ac5890b0e278a368cb3b13d6))) (q (q (ReplayFast.packedGroup 6 0x10a477e422f9bfe3e542148fa483cb079446641fd87a602a20f3c1fd03cd07e63d181f90b9e175478a422d821a043c02841e5918616c445540eb8286254a05ac02f21aa466c075409399de0ea2044c0b5001208b487391a1011219b45be81e523fe025c19187090c064884173832d01260b3431291890372156a116c4bb001202d43368306816b01a405a81d98152019424181430b2d041e2af80a881c73d3c2e98ed8816b041c05a80e308dd066e19682cc81c7002403291a109961d5422e80a501c502d60348009234212ec18f80b50e36066c333866307d208cc2b981830555066e03480b50e3a12ec3a2800900ca468404d81d90c0e041c20b92210ae615ac0f2819f037a151c0cd907f1ab235e46b192f91ae9041e00491a100ca12ec85a84e10cda117205ac00921ce01948d084bb063e192c05a866d045a199c2cf822f09aa02a48c48233020e42741fa8275033608ea13ac00909760c7c333866d03d203bc133831700820b3a083c1070c3e1082119c00909aa161400f864b05021042117c4bb063e00248d08065016a19b411686670b223f7a116c00921ce12ec303819b045a42d422e422da1e6105c0549189047502d600490e700ca468425d831f0cc6138438490f3082e2b3c0549189047602d44a942258bb2174c7ab421b849e03542ac4099801a001c04c41e5801219b41a641cb87b602a20b1c5db02c5072615f83a083372b3c08280b521ce08ca0c1c3f50841058e2e78edc806f12ec258803682b7070c2b9411d86f602a2085c5fb0b6503868bc8622811719bc142407b839e232203bc03b217e16da02bc46508e616b406785f5028a365201fc651033500f615f844a802b09f46a94011802a43b402b803f00221894343846b015239a41c68471038a01da00ad0ed00ae00fc008808b006a1b743128687066e3fc42358345069a0b7c00a803d0bc202a4238807788ce058a02bc05700ee11ac876807b0b36056c07080db0c1e09d4085876d0eba02d4077816f0d9e352a085d0ed00f6166c2f7407ba1da052c87686b1006a066c18181b700ce019435c86d900f6086c0f24077a1da00d414f8077033e056c0cd80570306019c03281cb02961ae403dc08b21da1e7c01a819b0012192423580d10022026c08e86ab0f021a6436c822d03ca163438587330d7a08940e482790c361b0c0bc810b05b201ec5c886cb1705060e87681b680ef0b3c876859b00ed015e008846b21da00240c1815b015239a402b8e99038a11c434386250735015e33a879d00ad060e1c6846a80af1a1c93840378ca216dc01b819b0b8e015c3448123807642fa02bc5b700a704d435d4037806e1a2c4474037845e0c6c32580370802014c8ef81ab0d160dfa029c10f0c9600dc801831b190616dc160907b240a1a2491f874a806f0cd4087822f0b6e192c01b82c120f6481412e87a0806f192c18d8c83066a00dc0918053030500de01b8056818b0d8c05440c188ce02a60548af70182031419884cf25fe03746d682a9125a05041de88bc85530b4c054c63f018a1b1405490ed05ae22f2054c0c1018a1b1419c921115c20aa4157806521ce0f140c982cb0b5a14046288a8f1572295c0548b2c855f052445e40c18d8a0314060892d0286050457b88bd08fa2cac3378b890af21382060c2af15c21b1459382ad018a0b5c01d84cd117a2bdc64a847d00ca2a3c0608a570a7e2cb41e68067162d0b5e062814900762bda169caf700760312157c6c5068e031214bc47f25e50a5606a80d314110a261398ed51da60e44570427584ea0ae4159876c84eb1d7c1578764828b0514354875a847708ec6c483911afd08ee1cc823a84db34fc6a18d410e463302124c9a9025a248211dc39f1af908e666a8de50e4637a2118cdbd258108361ba930106e503961bf8035088501de00480770cea1e941998443011603942388b251e9a0cfc0918357051246ac32a40bd817a2b3a102c19b036e074c32883c5182e2c9423686750d0e08c20e5c30306161d9a0e4c1c905ae072c32e8279066e19da0f2c4a70f3e47542c686b883a743042db419b8d8207540cd90c08233133c08c903d089d06d626780872155066e36e819b0d8206d40e986dc83ab00242db41d3801216dc0e981e5062a444c0a08a1b0ed61df43bc877b0f2e072c106830523ca2f84902822d054616142fc80b30d4d074e0e9814103a90796004848d253a138a0eac35108be1df20e9c0091c6e1dc20dac67b026a16da0cdc66b0d8102a619580a907bd022600d832f23fe0a1433783110112462c03481d3036a13b42c2801f039a0be411d80070335074e8c58089039a0c440df81ea836b168c0528bc68113006c0444085803602140da8041033709d4052819a836b006c0428089a316073403b832f059a40e48df80ee810b43b4042808901890216197808505be0d1403b86b2831701041664089a1ce4624142866f065e021416f83450112488426a90e700ee43b40e982f505e647fc0c580730dc2080c80f81d501da06d412484f9023e273a0ead09d225906d60da8d130722347a0dac39f0732343a0c5d221053e0bb4876836921ce03b431286f5239610540c5833a8113164425690e700ee43b407682850c4a0cbc04282df068a0a7c0e981d50cde47fc0448f03008207143758743018a062c0da80fd02c73efc1cc8f9a8113) (ReplayFast.packedGroup 6 0x15c02e88cd03fa148428e84e907160a5c77d81c5037a421c76a8e871ba609041378acf15d24b64396405d8a3e15a402b86dd0a3601f41d385210a3a13a40cf809b00ce01a4036838b01ca0b640e282c100ba2b3c0b081171df6090476a41618006393c15080ff019e353a08bc1df16ce39f448140e58ad2147c29080570a361b74033806900da13a428e838b00fa0e9c0e281bd0582017456780e5022e0a5c76982411ddd045e0ef80031cb239346718e2d08460a8c1e081ef0309039653082b71e4e0f04683406d8a36147c2b480570a421474036806900ce1b7403e83a7091e0714160828b00ba2b3c07280cf020a16f2072c6dd10c6029c8ce845d16fa2d92036c06900ce1b7403e83a7091e01b41508863038a06f4160828b014e467422e91430da60bac010406d8ca2019c36e807d074e0714153805d8dba099c16d92d904ca117202bc01b0a42147c28d851d00da19440ca805d0c4e123c033806902c218dc25581d9130e196439e8681022e02cc956805704ce0b1c07241d9863616243b441618ad2146c28f806d00ba058431386510ac9058618d806d032a146c28f805d00ce1484034807d092e123c313801b0a3a15a42ae84e902c2476c1c5901f08a2071416d821f03b2240c10a890c843f17642e582b083b312ac32c873d0d02045c05992ad049501760e586d90552072c28d805d03b2297418d81cb15f2087c15e81c51db5076615481d903290176154819500da072c290851f0a3615a42c485d90b9629745dd805d05be13ac27484cd083644942df905505610b7e032835a855301b4328831b0396148428d851d05520f3c0e282db0a1e2afa16dd2d91fd50aa6290851b1776071480a4195863615a40ca406d86360c2428e806d055216dc5be88c08553072c15482db00121e4a16dc2a900da0c6c0e5851d16fa2cc2154c06d02c20c6c28e806705522df449d812d138901b618d830900da16dc154c0090e5101b618d81cb0612147c28d851d055222fc03e83a711821684202806c85530c6c0e5851f0a36147416d866105510b6e1b785690ce6147c28d851d0ad213a4044835905b60b7c80f838b06360c7c0e28327043e085c51b43278562172c15e8eda863f0804288816485633bb416c8ef885532cc43138380854f033c08280bd1b41082618f82d90651034606880670e1e2cd20b8cb0b026e0a9a068c2a916b612cc03282b101a205c43128b0b0cde022c5c4878f01da37847138a6915420824240417185620aa419340d189660ac463b80bf182e0aa45ad80d1064a05c4193c68b161505c6193866f02e10c9e4d480d315a90ac61548b5b161646a433783130696138419682cd0dda11ba154c2b116b50a9e158806516b629a44e782a9068e019c5778b35054e1a3a158c065022a29a409b89cf002209f41938aa116ba082c1588b4d09460af43bb42b187d2252409b8067182e019433489cf14d22cd45ae8ac700220ac41e68aa087d30fec4a4841900ce04dc4e083170be509261248137028623821e7c3cf1662162c53143e38b020b421f0ca15026e259a1efca0f026e25821eec137137d0f6e18d924687a712cc3a34147828e244a1e8cafd03962c421e7c5890b0e29621e4d26904ce4af42b842eb85d62d6a1b7c31b160508de275836f0751078e0f189030b1608da1e3cb130cca293c2c484b916750ec6672820d20810e8e4e6812d026e247a181c317248d08fe09b8303047e13da1cfc46508e6115a1cec78306161e1a1cdc03f1dc50e6634485b6828b16b40a280cf1b290e5e0e6833320061c4a10ec2db2291057610e815c872b0efc1e08d0a872337842138efe82bb057414b4385942217ec50b437f86fe08ec17a8d1e86ff347417c8d2686fb0684252437b8d5617f436043638b862e52175c61915e50a5e0ee8e3f052e0bd471e42978716077471f854b0aaa39043198e4883eb0a5c7f941dd83ba390418382f91c7638f487990e505d6391a0b3c04d02ce071a0eec71d1c7a077416c8e3b22ba0ddc6a48469000600b402481c501fe38e20eec71d1c7a077416c8e3a83bb45748798d491c8e07d471c80f71b5e18c40ee8e4883eb4504714871d1c7a071489380490a8e00b4722820319be33b40fa8714861702dc1b142f7825a24e2159c30b02ba0acc05d86010d06154a0f9c2f706f607cc0f78dcc86f733440f88cd885ef370c6ed81f519a509ee13d82f71e6e10ac7a542f7884e0bda1b8ccf3175a01f21b2c14120f90d8e35a915486a30c341858902869f10ec1d8434988aa08bc5144343895a107219dcf8504f23ef2195c22f020e259a194cef51d660684731431f9d523ba40d08e5c81530f74054431b87a202a218bc3c701510c261f080a8860f0e7c054430586ca02a217dc45901510be61cc80a885eb0e5c05442e7872a02a216cc39101510b5e1be80a884770e8c054422f8ac602a20b1c23b045d038e0b180e285a700ec35d413d866a04f20a6c339029906162a28184851f132c1474261861e0982160c0a521b50abe1e78034855714fc004416182c200d2154c3e3006909f62a18008806f00dc96d4185805632cc0c240c78256031a107c20f043e2a1213cc39d015105a65678169149d00fe33c86750b8e00fa13acbcb084e10946ef423b898a381c2158fbe844f077c28981ef044e1abc35687170b821392119cdd31796)) (q (ReplayFast.packedGroup 6 0xa3e2da800884fb46640044275a1c60022135d19d0011098e8d480088497439c0044247a16a002211ac4cb001108ce26a8008844711a4004420b895a0022102c66900110806266800883b719bc00441d78cda00220eac4e10011073626f80088383136c004419789b200220c4c4d700110606259800882db12c4004416b895e00220a5c2791e4d04662c780890c25042620691d681bb004c20d812f22c9032e00484af0a8e098a055c27d03c9010e24c8411015500060658065008600c400040cb8002062403280448153473c004400180ca0134004810900ca0c740e684b31b72011410181ff0066046c00482e5000e02a400080dd019605b4234840f082e165416586250bee046402b8155210504660e3816b02aa3fd409e4109801204241358065063a4984101918f029601ac054800101ba060463681bf0231060600492b30bbe13820a5c0090212000406e806504d60b2402180330233165408c41098012000408484cb02960704295414b80120c748e7410980120c7413584b3089a4482054c009000209ac08480a9029644840539204815300240328469015201120a5c0090212132c03286a31b72111a084c00900ca03741658595234209ac26380ed0c4a042431280ed029637b4770873f0446076a0a5c0ed09160bac27c82231b9d046626380ed0c4a09ea084c1cf0e3237b2054c00721790006004831d0966000408d40618152002e12588be8003000406e82d100120c74030810d039a0ccc278820103fe002c14c829305e208d41cb82e300720a3c8ba40dd80120c740e69109065e04248c5806b23fe037424a81192552407c895853303d504668c58065260d0376004826b00d64424059832f23fe462c14f80dd13b2263c4df874f133d037609a8009065e47fc03288cf00ca22c4004806500d622fc25391090166462c14f8109119a0f2c8e988b2806b15340f14009801200d431b82330b6e019c36c8317030100fe12385e6806b04b435d4009801208cc2db81d7032e17446d680dd01060a2a004c009046616dc01a803f040a0b2a01fc7a5046607541cf81d707e200243d282330b6e0e6c0da80110cba00fc06e814b041603bc35c403f846616dc00481d70022197434c87a5073600fc0da81191bde09d413b81f11eca10e47af41d78012189434381d7007e11c45928fcc83af00240cb83311fd6075c312868708e2169c5928f9b1e960be40e28fbe832f065c11985b70afa012214bc3bf0561065e025833f009618dc0a18009059e1e6c11985b7006a1b74008870d052e00fc0cb8274852f002411985b700221c343cd82cf213609d601f8ea2846742fc09a82d321810006035800083af0adc156878a80bb158402e405380a6026c0eb805323ca0a0401d809b06260d2c197832d069a47b425f8663240a148c14b8417256a08cc13a429780a6138213ac09701360434674913b0be2132c263827504fb04d4127427589f23882132d0c7245a14f2029c66d0076014a125c1cb01522332120d0f50986414a0e9cf4505f23cda0dbc57300ae408a0c6c12d114101b615b806c82bf38142148fb682b33d0c07d90871c0905162948044827b3d5479a82e71e85048e13c823b1dd1003e76b92211e01002600485b70246074c004c009001e05640db400980120b1403bc35700910026004800f02b218dc908868b066a405433d8077027a185c59286ab06f6315209ec19d01060d5c09e40778d561ae436c837b02bd003e03b800f0dba00d41cc4077801e1b7401a8076801f063400782410ca248440a2418d8482003c31b868b24220c340a1839c801f0cd4025803b03a60dac1ab808304961d1c0c680db001d092e01d9211048219442d686750bea2c942368fca8483090404d812303a509062db827d0d8108ce2cc87ae828b17d42368b25028908a677383d71de507ee49480571b6504a609b88b8817f09d4119404b83f604a432d80bf00960f141de80b5064904a60fd84b302520d1c08d804706be4672094c1fb008e04a20fdc1fb04520904033801100121b0435c86bf0cba1b6415c83cc848308a40a485b683f700ec0fd806503a508a601d814a83f70194025c4cd008e012c09241e783ce09e417a8f6a83cf3ddc16c8f9683c715cc02b856a83b30ee409d4195832a0c1c16c8f9e832b3e0417c8f6a81530c240548b3a82d3079c09681e282c340cc5b340818cfa020208bc01d06d9039619783452106403a066c02b0c55027e04480cd06b101b6060805d8bfa1b7a02bc5210a3614742b484e900ae017459d80a9119a01b41d682d9060a0e2c0cf8ef71cca3eac0e281bd014a3cec75a8d21067a02040f781fb0d2901b60e281bd00ae15a402e8b3b01522334290851d0a36147c31c806d062e141c0cf80a501ca027c1a68f8d1de2397c15b833d03be05a204fc8cd033e0294072809f1ed634547758eab0a8a00ac4d840e59e4e3b4c74a8d070a8a00ac8e1409f813e3a14716833d03be09040b482db159d027e46680a500821b7407f80fb013e37446b280a7048602d415080c8813f067c19e809f04521abc35686930b8230e497b8e58813f07b40f791170c3901b6054819f1dde3dbc0e281bd1e623ab4052833d0a8a00ac8d68d1880bb01b428f856900ae017446680e5013e40bc67f40e580ae15a402e80a3119901b62b4805700ba233405182d90ad2) (ReplayFast.packedGroup 6 0x491c1cc8248837b02941ac81e7037a04ac024838d00620c9419f820319f2000c0ef81d103423a9c16c8eb083a30e8403289da837b0d640de81c5040633e40a5833d15020c5c54140c5966603145a041938c9e17ec1d1418b8a96078a0a6c10d05c20bcc61981eb25c5046e46e806512e5034e06b80d311c100fe13a811b007e273c068812d129100fe13a811b0316271c13a819301aa062c08d814d050a0d3401f832d058a0d2c16e8a23045e38648d88445053900fe13a811b032605348c4862503a2380c16c82f904ea046c0c9814d050a0d3470b8df9007e48820c5c11d0316035413a91890236064c0a68e048317064c1a6823f182e1bac81d832d031508fe0ea811d04ea046c0c9814d069a462477f8e0501ae03d46c886e1082a3aec7b983071f4e071434280c71cda1dfc0d0895a832709d412b82750326046c0b88317047d095e0c9811b135d08fe096892700ce2bf201fc1c5224e13cc84f803e84730b646fd4207938204b449b41ab849204749234193823604dc0a188e9026e046c03383dd062e271a0b8cb03026e271a0abc17104910536076834d058a0e3208dc20103aa0734105846e8127016c044816d0c96105c237823503260aac173811b029a01041458347012616ba0a6c2070092095c01881a307be072c1f0411b83c615cc3088041035503a61d48042801312a400440db9c020b646fa40af87ea11ba009c499086a02bc0464007800e0e7c0c485850036007c00982810869004e2c2801f000e0e7c11981890036004c04680af05021262046c0b5077a175a043cc2d16d6020e19a80db08a5004e84380079aa6001c2ef82050bc6076c1cf8233031203a4046822302360534589801315f617ec0f4852322320f52009c0e9000e076c102839f031208cc2f185df1aa602340a68b130236088c2288585003608e40ab826b010e0a0404180128473019487c81e90b260d1c0188041175a0e14117820883d307a418382d91f4507a67b782f91f09055e25383a30bf60e5c06287390e761be4377840308ea0eba0a6c11b0446114400d813702ae05340068325139a016c1ad864f0942031411f83ed069d055e09b82230b0a007c0168031008206d41018281139a126421983f70ab6055c180818f018a26fa0c7cee905f23b920a6c01b0502004e2d780128237161400f801b050210da046c39f0466001c0c481db0bc608142ef8d5301d2029404640f185f237ca046c46f0b0a007c00d812501e248bc9138621070e0a0424c841107ea053410183a700b6046c18e828b011a165413f82d10512068c11c8295060105360188243074d03c6032835b00ca0c0a074c585000e007c2ef85e303b60e7c1198189003605340268045000a483424c80e908660fdc0c7815701e105360a6859d2575053602880399b7209aa003c061073e08cc0c48585003604641cd801f0502001c2d782230072010c06483ff00ca016c1a385a9014a0a2c01881d720a2080c1e88137029a093c1958f0c80730e7c0038223031208cc00d82810b5e0e6c01c8d5302320cdc05281250122075c82885a9218e03bc0f48031008202dc1e283cb05f20c1c6f880f51af90f2e104847b0c1623aa1e2c32b0412234205bc12d049e273419580b71b31001e1cf82810b0a007c119801b01d20cdc00385a903ae0ee60488265814a09aa003c007073e08cc0c4801b08de161400f8281226a03ba003c39b00720e7c6a98585003e0464119818900360014003802d00620104906832508de126420883f3066e4b8c048826520a218841d883490ab20ede7d082d91f050ec61b5824f06563f4c7d0842b1c250dae09680d503e6241418d8908866f019490285a880730dac1cf82330312006c01c8337070e41542798613000a0ea40eb865f07620144086841102350cde00d839f031208cc01c8033073e08cc0c4801b20a613cc309858f0a2e075c29a80508073043c135812700720edc19b9171086d0ec6237839f87620e7c0ed81d70c260e2a1d8c39f03b6075c30981e31aa60d5a1cfc39f00c20e7c6a985e30d460d5a1cfcd53073e178c102835700660c7c1c5918920f2489c11a844900ca1d4c1d3d247062e0d6a1cfcd5302320e6c1cec38b06ad0e6e2f1811903c50e6617d807886f7076c811436f846a12da1abc37b06ad0d661b78358872f128c32941a7972a170c0d3439387263da428a8fa2872714342858f6e84df222c13782711c190e062ed85d91f710dee11d82f504f23da21b8c31b03fa23321afc16b0226404219dc33b04760c1c7bd414b86be0bd40a5436f85ea09e4772436d86da08ec17c8f9886db3eec17a8fa08247048c780436b82320e2a1afcf3705b23ca21accef305b23b9a1abc3571ece0be47ba435785b20c1c7ca40098762002204fc09f001105c60b8800881a30344004434787a600220fac1f500110d0e1b88008867f3fcc004432f86860022045c08b00110ca61c98008816b02d4004407d80fa0022106c20d001104e609c8008810b02140044327a3ce00220c9c19300110c96192800886470c8c004431f8b22002217fc2ff00110c7632d80088613476c00443058c7a0022178c74d00110b9e3aa800885c710b400442df868e002216dc41900110b4e26e800885930e0400442b986be0022154d10900110a9e97e8008854747fc00442a1980a0022149cb890011)))) (q (q (q (ReplayFast.packedGroup 6 0x9442b9846f0b9a08d4155871d00fa15c42a680a905b23b5474b8e4f06fa3cfa054ce4d1da63cc41be8e9480fb1a9419c82d1009200bc018802d0a5206d403e80650152093410e81370aea255c144407d8ae608d415586a506720b4419c8143026e0e8c314928511ad01de30b833908de45fc01f81fb00fa05e41688c170c2e01dc1588ee5077e050c49e407780ee064660b8339071a0e8410881a5032201220d2c143026e23520c2c143120505e669e838d053101f619c82cf02ca04ac86a848105763b4c6f18f271e5e3a541088277085601f20b1cf2b05f23c9a0a5c181039904560a5811502c606548bd81f882c7052c08a85c7244206dc84181e30042152c30881631dee0b6477541638ba608943188fdc822b04540a5c37703f242342e3901e822b04540fc85d90baa3ba416c917b1de904562e3908303c6152c10f41018136045406882a9240a01940338213078d03f62e1844081b7036c20a822301fa46240ca40fd81b61054111917f01fa37d47b580fb1e5a0714874914d025600b419291b11a2a2f9401040fd81b634f4111917f05b2380475a80fb1e76071491090e90d0a3bdc095803f1cca068419281db07be0c5c51140db81b6351407e8d93044604046cb917f0e36362c16c8d8082030c1c17c8d810012362a06dc1010446040407a814b1c2245fc38d80da82970c1c17c8df500123802080c10101ea3822004c0330011048e02683791ad60bd40818057038a070c6b490f303ba358c1338d6d1b721b6c6628631078235bc6b8837b057a2ab208fc11f05f20c1c6be411f9b120b646bf41039aca0b646b340eb81d6040c18382f91ee1040e07580c102060be47cd410381d643cc081811f1f66048c31d8f408247475c1b98dbd0dc239ac75c81a51dfa00842ea83ab013a40bc691411f85f203aa04ec09d044d040e0758415020643cc07a80ff05f23ecc7018f41071a421c37081bf033e3ae47358efd08821a442e08c11014a348a081c2f91b1d03ae7d28ca3194203047df80eb02060b647c38d5323ae042408dc233007d040e0758fa502060b647c3410381823efc8eb9087082a385c07a8d9c81d73e940818e1701d601340228db9006234cc76383c10a8a067c08f8aff1e2103ae7d281031c2e0b647c3802101823efc04d8f110bb2046c6ce841519ca36f41d58e7901f63d4c3708ec70342089c075411b820603d470b410381823efc16c8f8700420e3401790871e22176408d81031b39046e20a917719c9040e788809b033e008407f8f53037246ac7638e790032118c0f780eb814a34ca072c0eb162100d62d680bd03d1003e01a810306ea052c09180d106e6082c123831f065e30b48c4800f01ca0be407c816281cb00d40818d530296048c0688065022a0dcc18f832f01660304105824720c246241b082291f2e398407281df01aa297418b811a829700d408183730416091c1d3803502060dcc10581d5048e354c1ba81232312003c0ed8085203e0db40fc8953025a093a081c0c1060a0eac0919189001e00d4052909f02963e5c7798f95070205e40e986e11d6206a408181bf173d05e607f80fb01c9052e0078123231202941bf8067006a427c0ea83050356076c17c8f0107020f0417b89c281cb361c6168dfc817f4a2c85380be81a70af41568ad2817f4a2c45b829880f3034c48b400f801e06f4841400f806a34f438d800f014a080c0a58305024645fc03c82fb073233e44bf8137150501e601a871b001e052c182812302ad003e01a871b060a048c0078c2d06ee48842e4807901a21564042824880f300d469e81b70e360c14091800f185a488414c917f05f602fc27d80790ba607c413780e514f501f61df818480f334f414c812322fe0bec13d80bf09f60cf42e9826f15b1003e0bc800f0296029403c81c1024645fc03e414b83b6075203cc0351a7a33e438d83050246019c03c400f82f200d41bb871b0296121c38f83051a7a048c91081d1014a01a40338bd71ff213d40a3800f19f201e617d8248801f00d41bb871b0296121c38f922103a201a45eb8ff909ea051c05281790382048c8bf80c100f2003a0a3c28f208e0d1484c927a80f3048c5538079028d003e2ae800f01fe35a20e8c03507761c6a03cc079041d070669e80a5040505e60bc81bd8bc207520bcc547006a0ddc38d814b090e3fe438f414b806a0c2438d414780f228e2091c035046a092c18483728207026c68e8ef31cc2089c758407d954201e61cc8a9a80eb04441fa912c806b029403c8075006a1c740a3407980ea01f403c854b020648840a5407980fa078c03ac0c1006a029469383071a2100d603c8357037a462411a803502f201d403c83570aa2080c060812303de01f40e08309049605b408c92bd05fa0cec54e85fb154906f61ce807980fa078c060803502f201d403e854b0a8e0d641018cf900f22a642e98f9905b23de201ac035037a09e411d82f51d521c7475241bd9a7a43d41ab4035806a06f418381d121ea3af20e8c71d006906f601a90f51d4d00d603e8357037a00d475341bd86ae01f416c80351d61051e68882d91a39048e09183071dcd01f60de81d50bc6030403e410b8216051a0dec357037a07060e08235231106f60ea8357006605ac00380e080fb0bfc03e81d503b60c7c2f0871d014a06f45eb81c300ca04ac1c68325067e) (ReplayFast.packedGroup 6 0xe341924047833e05ac0238247029e06d40244047833e011c0424111a09e260a042c14f0221011e0cf808502ca08d40bd816b009a15cc05d806917ae073449480471a7a02dc065c29702e502de41e81a119f633dc1e18eb6810b032c05b8085033e009c0268067025603241c6817b033606a40d1d1d70af642320cdc19f004e04ac064838d0352475c84690d103f2117205bc0cb010a067c013804d00ce04ac064838d02f60ca404b81a923ae07e40248097033e00b405b88e502f208bc23d40cb846a0c22042ce33010a066c0cf80cb0092022c0188b9f0345022e095800f00921b841b48027221a019c10e80c91b7a0f8a042c19b033e38cc042808b211a012480f8bc883630d4412a8b128337067c026800f004e05ec065838d0092019c97681a88197032c0b2c377009a009c00740cb8336032c023820302ca1534199864c833705ac28d8627008e0124018820312520732065c155019505ee0cf89aa8223003c026408f822208640474171838a0b4201dc171026a050449a803b137d05c6110819f0b8e45b42b991ae82bf4bb4022412787223c2206cc15f1f3903161878230817707bc0b8821b168202ec560877f15d603145a1834d188e139c16383311536288c06c89c6818b08a411a817103de02ec560877f15d6086c5a0834d06520b9c27382c7018a2d2c54d875717a6288c2fd817b1d5902ee0b881ef047a02ec0938b43036224f4096834d251e271a093c0bb047a05c40f7812703360d32093c0bb1446086c5a0817105c60a8c53282b3169502ee10d8171041211bc0d8893d01760e24153812d138d02ee114821b047a05c4104846f0362033c5a080bb056e07bc10f81c5024d08a6104821b08de08d40f782c90e91087e2f591d7023d086e0b881ef04160a4c01f821a83ef07dc4c9421b938e084e09a88c282e307bc10982db02e1084e49e8143160508460b58326841f083c46e81351121083e0a08c6881a30344263420983de07520ffcf9d03f70be47e041ef83b607bc5818149026e050c15e88c3138e24f403280670022299459983cd153507be1028b4a83d701ec09a899e8073421c01c41e787ee0fcc23740af87f202ba0f0c37303bb088c1b741d388de003a0e8cfaf05b23e320e5c0d5114107261e18d08836712940d98d9b1ada332c3918d8c8383076c2f441bd9ee20c1c7d241b18302076c19341af9f4e0c1c7b941a981e203d408f41a59f220b647da4191831a029c046418fa31203ec03e417d860e3862078c17d01e237c20c6c0ff023d049e6b982d91ae9020e19a8083024d061e11c8e0482fb0c1c16c8dfe828b051415441798a12254a0bac3110386071486180070699058e3148187025a243c2fd8912829f009c23740a98152082418382f91cb1031e06a889c816b063444b404b82fa050402588f8804f009c0264071841604342ce8071093101de7b982f91f11009e013811b0446082c00d803f01b60294095804900ce01a405a8031064a01dc0d880c7233e0ed4001849907e6053c0eb808503b640ac15285730c4205441d880a912c604b447a414fa33e000c09580b5064a0124018814d0bbe080c0b140c78236009c00d80a500ee06c4111806900ce036c063812b016a0c940248031007e053c0fd8a190406000c0b1c3a102ae06ac923816302e734041e182b082c70c040d080d51b8d053e09580b5064a031c024803102a20e840b1814f02f203ac07c8173032105361ed845c818f04ac05a8325009200c401f808503b6025c2b981f9029a031c10d83b6829b07cc54f836b130501de052812b044602d419280490062009c03480db007e0bbc17482e105e6125c00f81ff06861614001922525be104c03b826907c60b340ed8fad012e2ea40fc80c7159e09b41228bda8243122c16f84bc81b7088c8c440c786920354195403d9aa21792013c03f000e006c08d820b004e102c830837509d605341b38498804f088c8c4803f004e076c2b980070446065409580a5054202d401e868b0c4a03ac17581cb0baa17640f08dd6807b009c01f81db0ae60124002803d00e60c44018812b0446029405a82a1010a001c14780c7023e03fc07a807d059a0d0406d817521a203e40fc81f307622a7a06dc00303d60bb414e81210e5607a40fc838e807b00fc01381db0ae6001c0ca828f00ca0962013c03f000e088c1c680db007a063c60b802716060c5c57e418f871a04ac19283a6807b0124019812b071a0c940a78c1706b60c5c924803c829f0b441ae807c807b0124019816300620014095838d064a0294039803d06b60e8403e83ad05a2063c0bc80eb050e053c0c8c0a9000505e630b8191097900f601e82df0391058e167803d00f905460c782d9060e3bd2054c1af041101de08d80a9082a102c209801b173e44b40348267003e0d745d08c2318a62fa403b824503be28fa054c11b081615bc00d912c80ef0ce41688067004e01da03ec16305b20c1c79c4077867204ac024838d00620c940d183a0804f006c2b9833905a21a9401383770e36102c01f806900ce08cc2f18077184644b203bcd470d4a0ce41688185225a261c0ef8be8804f1a9419c82d10ae6171c128807d044600fc8bf85e303f608148d8807705b20ad4013407780ee3cca013cf271e823b5479e8e4f1e7e3cec29d81510a3217b41d681df004d01f619c82d10d4a)) (q (ReplayFast.packedGroup 6 0x15047c9405783c648842b981b70a9a00b40cf8f93215e3aba028c5c70ba6420c7c7403f803e399c01983ab062e1c6c7b98ef1007e397c2378423087e3e4c028802d035a34f4757827100ad014618b80bb244100ce21e81b4805b3d0c16c8f34803f00b4026807100a203ec01981c50d4606a400f8275064e06040af40339e6a011416c803302b100b6052802d0066003c0388049007e09ac237823502960b24043818b0122003c01f846f046a0c9c0b6814b011a0d32043c03322f2021a046c78f07b2058c18c40878e3a17a2016c1b500e2014411a8275029600b40d780f501f636440438f42805b08d40a5827500e2006c0288327064611fc242816d01ea03ec227802d023e04f48d292ed0272012416381a5011a17a42a7819300221812046c07100a208d416480f501f60c9c23f844f005a121400d83230296047c09c827525da012409e82c7077100b60db808d005a0b648a68f34811b02ec16c83c11a35021e976914c80e301c4042c1b5046a09d4164837280e3021c719804d0d4601146dc8031011a0714042808f018601c405f40c399ca08448b440719c66021c3518db9008a00c4026808d038a021404781f5019a01c40304085809a02340e280450d4644340fa8085098d02fe7d3823b1f39023e0478e6d1b223aec6928fb51f4e02fc77f408f85f2023a05fc0fd1821023e7ec8d351d9239ec6cf8f1308821514818408d808a00c40268087011a09d41bb81c6811b023402280311b721a8c0438e3300a2000c0ea90f3098e035c06a808f199a36446b0811d05ae0be457f8122811f03dc7a18f6303223a8a046c6a3011a078438d8ce502b2131c17d81fa811b05ac046832700e301c435184c722d2021617d81fe80e336e4351816b00a245740fa8197098e0804093808500e102366dc86a3010e02ec0b3915d03ea094c17d84c6810f36f41058275011e023402686a31b72105426381c3010e03342f484ef017e189406c408f837e0132046c04d03861a8c028828305f2364407b8f42810f36e4028819706fe049c100808581420dc406340719a5e109c692405180a237ec038851f010a381417a8e0f211a43cc0b282751c4a03340e281b71bde18c4713408580e201446fd917f04ea0dda038c0511bf6386417c823b1c0a383c87990e51c4a18b4713405186c205f438e818680870d9405a402b829a00ac00f846f0236082c00d840b021a019c24c837500b608da015c46f0036007c20a840b098e01440218233210e01c408e8213005501c66c880f51c09010e086912d00e1007e00f8150805722740a489a4803f006402183570186006c119846f014623342ec8195003e01841ab8045076a00bc20881a880330d5c061814f005602340068233010e061403e81bf0032001c0ca804302a2176408080a500e62eec13e80ed058a1172015c18500fa030c00c8007032a010c1ab8151003608cc237814f01e206a42ec80a5037e0104135924d051a1044162805501e61172011c0fb01e100661ab814f00820544061801b046611bc1fd819f0756023c09081bf004604fc00c851902c2021200cc02305f20d5c0a78121037e008c09f81b9008601040a880c3003608cc237819f1d5200ac0c7801903361a7461c869f03da025c7c1419b811e0544349869b010b02140ca418f86ae053c09081b91d5206fc011813f0082023c1d581510136030c00d8233033e11bc08f8411014a0ed4689819502af1764113413f85b20be472e402386ae053c23780c30466006c020808f010a0d5c0a78121037e06e41d581510136067c0ca80a50bb2072c001822700463aca090c07d031e055a042c20b04320ed489a4043808602140cd4043824200e402141218186001c0ca8357019a171c23783fb029e067c04d8151030a07f403e81cb037206fc001851300463da41d6816080470c1c75285390046089c18b91c28087030c003835703b6006c119846f041601441169087182e06a4022840f0086001409f85e48187030c06681ae8187030c03080c303360d5c237820b035e07341008627098e011408e802f041e03c43b9806b08560a9427e862101d5030e1ab803f08dd021606681fd03960214020808f07560d5c237811b02a2026c10583fb033e171c01f801b03b608641fa8499074a0a040ca85e50242105c06180870726043c05f81b9037e000c11381611d4904861ab846f007e07f410580850082023c08d801b04320fd424c82810bca076c03380cd03061ba40de812107de067425a41fd814a066a0f7c0130351072e68f83071a1d066e05d81fd008a00bc01c80f10396131a087c595059601f2066c0150412131a02bd111220a033200ac1d3001e009c08d8041021e102c209841502a6005402b85670e36005c956401583a6003c0138041021e054c205811b0336006c00a419b8bd6076c0cd80670176047458581431291066e0e9820b001e046c0138041021e054c20585eb003607bc24c419181fa4442087c10f0175061607d8157832203c2087c0a5043604741bc81b503a6003c013820b0236076c2f085df003605440ca8157021e066c00683f50afe126405283a904d601a4043811f030a077c00181bf01fe01f20c2c0d1030a292a10dc2d9077e0f0468b4209823a02ea0f7c0070e3600f20dac03f03a5020e1008082808f067c023804c83370234192417b8256) (ReplayFast.packedGroup 6 0x1c00281c50006001c002801d02ea0104007834d031215bc00d801703c604642a69083033e0024038809b014a0a8400c816900e6007c027805501f6004c66b8dcb00fe386a00cc00f0312006c0018017000e078c27980710031007e79682d91e75007600b803e80331d1c02d80e90dad000e00f800f0032006c02f8067002e001c0b583ab03c615340db8005033e0024038809b004e00b402080a5051644cc0578499076a00bc053844f03a6000c1fd841700660b6428c801d022e05847d586e301023cea019c00f00320014003801703c6153401680a5036e01c402f828b015e026c004819f0756007c0338027008244cc00d816b09320ed401780a7089e000c14c806900663dac7528d0f0bb20272019c071024a001c00b81e30a9a420c10181b70012086c0d581f7040e0b9c6fa8df90c320dac04a402f805e0b646a68d5b1b02055c663402f9aba362c6a78157199100b600380172441009e003800f002e078c2a69083036e001400480712442029414580af0406032c08180a7089e0a640928273040e0dac4cb401f800e005c004801f01fe488476a82d91da5007e00780190036017c033816b000e005c0f184f521060014004807124420104052828b226602bc24c83b5016605ac07f802d044a24e41aa81430306051c5804019800e005c0ad4007802e00240078019002a062400d8007004e007c015812f029900ae038800f02260154009401f8012003c00c8223000e00140139081031a01f403882e7058e16b400f4027800e003c004801503120014020801900b606ec07382b90552043a003c00f001200540c480050082006411180170352009c02d81bb005600d408a8067000d00ae007805b000a01040c481bb00ce024c003809e804f0024002800f002a03c407d807d0352010400c8223019e0b1c12e81e9005600440178027006d00ae0048017001e03c407d807d000a006411181a9019e0b1c015826508b900ae00b80710012006400780150352001411192d7089e03c407d807d019e0b0c8808041004e07e200bc00f002e002400a8019000a0294019805f05aa076c033820500d206c40208219004e06247f4848f0056072c0ca85e5044605442e3819f00e2114404d802f0746193c0f49155257a1ce42e2867f03da00f4053818d023e01f432380b9037e06e42318e2f0536396201ec5ad089e0d4c92a40338012005c00a801b001e062400280410032088c03880330b5e0a2c077824302264b940f74033802e002400c8015000a0104013803c8057005c00480a505f20b6468983c10175009e00d800f031201c400383b50275005e00b8005038a00542f185e10b8e067c004809b014a00cc05d83170436009c28980cb067a077c11586af0e2e1a4c89c8b671ed9009e69083c31f51005e00281c3002a02942f0883d0175001600b8573002a076c0bd800517ae019403483a6800b003c00b8573005602940288015009200140bd81db0bc604ac013807105561e240a7805700b2032403983c9059e04cc02383a080b3005c2b9802b014a019c00a80bb1a7a05ec0ed85e100120c5c10d83df016e05ca02bc065019225f2028c01503b617840b8835d006500be2928347032500ae38e8017871a002400b89ab01ea03ec007801502560e340a780270012054408f807d0192441c37086c7064a019c032806303d2001c0548195258e14bc36881db0bca0b3c1c28133026e05544ab4017935603c2004c00f005e014402b802b001e00bc6728017041a0dd407c800901d5015e02b802f002e354c1ba901f03f100ae02b800f005e339400b8071002a08341b9800900820624175840b02a6006c041849900560aa431a805500e5015e017800f19ca005c0388015041a0dcc6a98189029e102c2f2801b0082054c85c849880a3009c1b9402f801e00bc038801b09260424057805f0516079c023801700a217940fc8a3280a300bc007840b00e2019c96b80af00be0a2c03482c1213a14b427584e903ce011c87982c900ae005c80f85c50556076c0458267036500be007801b00e2005c028846f005e068c1d9912d03b20ba417991be805f01c400d805706be003c028846f211a0164033802e80b301c4908812f0b0500be00b801b00e2015c00790f308ee01446de908d029a13b402384eb09d2003c237807106be05ac02c82e700ce16ec0fc802f089e15d4345806f051628ca017c00f08de00bc1c6908101ce41241308105017a366c17c8d8c80a301c400d835f001e01440134071801e08d408d81d280af003c06d86392119005e28f8071001e0ddc0138567002e102c08d805680e30ddc00785730236102c00d80578e360d7c028c075051500fe3398014806702ec016c39503923cf2012c163004a03d46c183071b35009670a83071bed007e06781a903d21b340b1401583aa06d400f8033002a0d8416c81af004a34f475d4025803e10fc019801505b20d840d78e671cda09d411a814b1f6e00942e38eff013606840168fb10bba07441d68227205e3492016c2d9003e399c73681a106c200bc8a69081005a069c6c8402585b23bfc1b081af003e078c9108573210614c42a6802d033e3ec475d908103e209c40bf83631b21005600f8033002a021403b4015810a007c019803f205e026c7b98ef11a3600941e0805107ce1bc42e086e500ae0054211843f0706))) (q (q (ReplayFast.packedGroup 5 0x73410583d9005212140c082c7064604e406f8141000200340ed81cd0416001c13182c7001206040148485064604e41ec810b04b6028c6b6400d8006003c09b80390019003e0088003026a00e44d74009800205b410281cc8003000c100804300060134001800906260aa400d800f00320054000823504020b1494b929503ca08cc61685c8801f000c00d8235001208040078013065a116c02180090626005c1a582330146000c00a800104023c1478391230155003e0018009026a005400d820108b6186402189d7133e014c189832d092a1a2c007801713b2012c4c7803b053e129c02e4015803608d40048201000e0bc400c8013026a16e2000c0030402000405a80090626000404b90210036006494b80031146000c02380608003000c004801b046a080400080130c3207aa000c0030012025c00e8313026a40841009297002a25a400080470c29007600182010085006e00182350402134a00cc003001208d410081cf0025005e1a28008802b1a2c004400f80120804035831323ba1a2c4bd816f12d205744c74009801208040074013802613e400180d11192050403c4013800618940768ddf002602849308cda802718940768ddf00260334701917f231e0702009c003119a176c2e985d91c2e387c8cb8020800b001400181288023000c45c400f935e00360018149114100260018137026a22e2003c003009900164508003802a006c0078189000a0104001807123120e2c21891330932001c02a828a800f003c00a8003071613cc8c4801b031201c428b8069001e00540c4801b00064624038838b09e6145c033800d09d210c41118005008245e487a838920ba001c0e38177052202c412f800903b60b9c1538f0324be02640fc801102221a5c098812d139a17ec4ea4011800a0104001917921ea003c1c480fb03e60442004c003000a0104007918907120904004801101a60c6c84540118012000c002804120ba019c8bc80e300221172004c00f002a000c1c58005008241748c4801b031201c48998431093245e41da85e4800f003c00a81890036000c8c48071071613cc28b800d000a0104899843109320e2400382c705220b0c0588527076a0022008c06701ca004415780050082000c8bc905d020e0c6c5818217028605e47864009800a0104001801501c200dc3394007801e00540c4801b00064624038838b09e6145c033800d0862088c002804107124174004806f0c22033c16580dd05ce0092001c005002e001c0f180030232004c020801d003202240b6864b014a01cc015826a803b05b43a3832107ca016c4da4019800e005c00981e30006046414780908027) (ReplayFast.packedGroup 3 0xc196816b002a005c0cb801d057e0adc4518feb1161005e00a82230d16000400188c711620adc00d40158002000c00a88cf03ae0c541699295029d005600188c9002e231c00a8897055201ac0598407114d005e0048003119a232422d8107002e225c255806d0d1622c200bc00900062334083806b182e229c10a88b08023004400b801f80320a9a00bc001000622d41568017003a09d4463801b80360b9c467401d8006075c467801b03ba231a00dc0090006030446681070bf6128c26080ad112e162403588a68033000c8434017800601ec0094015861a0c2a007c0030d4500260008003001a076c00382630012)) (q (ReplayFast.packedGroup 2 0x12001c01300160662000c007001a000c000801500323fac00782c705ca0314004802300f90026004801125b1000e0018017803e0032001c0030085005600181448003014c00040098012056a008c0090d41002e09a8000800b000c02240018012000c00580030072000419c80048003000c00888b90002) (ReplayFast.packedGroup 0 0xb800d0002092c0018019000e003416291430062))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26701 : (runProg 6 (evenMask 217) (s26701,get4 s26701 0) p26701).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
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
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 53] [12] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 63] [12] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 54] [60] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [27, 57] [12] 0 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h12 h16 h40 h60 h63 h64 h68 h70 h76 h80 h88 h100 h103 h124 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u70 (R u68 (R u65 Z62 65) 68) 70)
  have u4 := (R u68 Z141 68)
  have u6 := (R u70 Z247 70)
  have u29 := Z1466
  have u93 := Z1467
  have u104 := (R u40 Z2030 40)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s26701 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4420 u63 63) u127 127),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1196 u88 88),Z5350,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2156,Z6396,Z2156,Z2156⟩,⟨Z2965,Z7365,Z2965,Z2965⟩⟩,⟨⟨Z325,(R (R Z4719 u63 63) u127 127),Z325,Z325⟩,⟨Z1388,Z5533,Z1388,Z1388⟩,⟨(R u109 Z2315 109),Z6584,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3337,(R Z7565 u64 64),Z3337,Z3337⟩⟩,⟨⟨(R u16 (R u12 Z578 12) 16),Z5100,(R u16 (R u12 Z578 12) 16),(R u16 (R u12 Z578 12) 16)⟩,⟨(R u29 Z1503 29),(R Z5728 u103 103),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2518 113),(R Z7109 u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3718,(R Z7667 u88 88),Z3718,Z3718⟩⟩,⟨⟨Z959,Z5230,Z959,Z959⟩,⟨Z1789,Z6148,Z1789,Z1789⟩,⟨(R u113 Z2720 113),Z7252,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨(R Z4159 u103 103),Z7754,(R Z4159 u103 103),(R Z4159 u103 103)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4516 u100 100),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1220,(R (R Z5389 u63 63) u127 127),Z1220,Z1220⟩,⟨Z2187,(R Z6448 u64 64),Z2187,Z2187⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z7394 u64 64),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R u40 Z363 40),(R (R Z4783 u63 63) u127 127),(R u40 Z363 40),(R u40 Z363 40)⟩,⟨Z1414,(R (R Z5576 u63 63) u127 127),Z1414,Z1414⟩,⟨(R u45 Z2334 45),Z6666,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3505,Z7586,Z3505,Z3505⟩⟩,⟨⟨Z750,Z5142,Z750,Z750⟩,⟨(R u93 Z1536 93),(R Z5769 u100 100),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2552 113),Z7140,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3830,(R Z7685 u88 88),Z3830,Z3830⟩⟩,⟨⟨Z990,(R Z5258 u100 100),Z990,Z990⟩,⟨Z1832,Z6190,Z1832,Z1832⟩,⟨Z2780,Z7284,Z2780,Z2780⟩,⟨Z4190,Z7783,Z4190,Z4190⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4563 u100 100),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1322,Z5434,Z1322,Z1322⟩,⟨Z2233,(R Z6484 u88 88),Z2233,Z2233⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7506 u88 88),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z492,(R Z4881 u103 103),Z492,Z492⟩,⟨Z1440,(R (R (R Z5631 u63 63) u103 103) u127 127),Z1440,Z1440⟩,⟨Z2382,Z7037,Z2382,Z2382⟩,⟨Z3578,Z7616,Z3578,Z3578⟩⟩,⟨⟨(R u16 (R u12 Z788 12) 16),Z5174,(R u16 (R u12 Z788 12) 16),(R u16 (R u12 Z788 12) 16)⟩,⟨Z1639,(R (R (R Z5822 u63 63) u103 103) u127 127),Z1639,Z1639⟩,⟨(R u49 Z2589 49),Z7179,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3881,Z7703,Z3881,Z3881⟩⟩,⟨⟨Z1030,(R Z5286 u103 103),Z1030,Z1030⟩,⟨(R u40 Z1984 40),Z6251,(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨(R (R Z2837 u103 103) u127 127),(R Z7319 u64 64),(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩,⟨Z4258,(R Z7822 u64 64),Z4258,Z4258⟩⟩⟩,⟨⟨⟨(R u70 Z281 70),(R (R (R Z4648 u63 63) u103 103) u127 127),(R u70 Z281 70),(R u70 Z281 70)⟩,⟨Z1354,(R Z5484 u103 103),Z1354,Z1354⟩,⟨(R u60 (R u12 Z2258 12) 60),Z6542,(R u60 (R u12 Z2258 12) 60),(R u60 (R u12 Z2258 12) 60)⟩,⟨Z3205,Z7532,Z3205,Z3205⟩⟩,⟨⟨Z555,Z5067,Z555,Z555⟩,⟨(R u93 Z1487 93),(R (R (R Z5671 u63 63) u100 100) u127 127),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2486 u80 80) u104 104),Z7084,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3639,(R Z7641 u88 88),Z3639,Z3639⟩⟩,⟨⟨Z901,Z5199,Z901,Z901⟩,⟨Z1712,(R (R Z5865 u63 63) u127 127),Z1712,Z1712⟩,⟨(R u60 Z2646 60),(R Z7226 u64 64),(R u60 Z2646 60),(R u60 Z2646 60)⟩,⟨Z4126,Z7730,Z4126,Z4126⟩⟩,⟨⟨Z1117,(R Z5317 u100 100),Z1117,Z1117⟩,⟨(R u40 Z2049 40),Z6350,(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨Z2871,(R (R Z7342 u64 64) u88 88),Z2871,Z2871⟩,⟨Z4354,(R Z7845 u64 64),Z4354,Z4354⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4434,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1202,Z5357,Z1202,Z1202⟩,⟨Z2162,Z6408,Z2162,Z2162⟩,⟨Z2992,Z7378,Z2992,Z2992⟩⟩,⟨⟨Z332,(R (R Z4732 u63 63) u127 127),Z332,Z332⟩,⟨Z1394,(R (R Z5541 u63 63) u127 127),Z1394,Z1394⟩,⟨(R u109 Z2319 109),Z6596,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3434,(R Z7571 u88 88),Z3434,Z3434⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5111,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1507 29),Z5738,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2523 49),Z7119,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3756,(R (R Z7672 u64 64) u88 88),Z3756,Z3756⟩⟩,⟨⟨Z968,Z5240,Z968,Z968⟩,⟨(R (R Z1813 u100 100) u103 103),Z6154,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨Z2749,Z7259,Z2749,Z2749⟩,⟨Z4164,(R Z7758 u64 64),Z4164,Z4164⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4534,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1226,Z5404,Z1226,Z1226⟩,⟨Z2199,(R Z6454 u88 88),Z2199,Z2199⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z7489 u88 88),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4818 u103 103),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u60 Z1420 60),Z5587,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2338 45),Z6678,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3531,Z7591,Z3531,Z3531⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z5149 u100 100) u103 103),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1556 29),(R (R (R Z5782 u63 63) u100 100) u127 127),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2556 113),Z7154,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3860,Z7690,Z3860,Z3860⟩⟩,⟨⟨Z996,Z5262,Z996,Z996⟩,⟨(R Z1920 u103 103),Z6210,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2784,(R Z7289 u64 64),Z2784,Z2784⟩,⟨Z4212,Z7787,Z4212,Z4212⟩⟩⟩,⟨⟨⟨(R (R (R u68 (R Z191 u66 66) 68) u76 76) u100 100),(R (R (R Z4586 u63 63) u100 100) u127 127),(R (R (R u68 (R Z191 u66 66) 68) u76 76) u100 100),(R (R (R u68 (R Z191 u66 66) 68) u76 76) u100 100)⟩,⟨Z1330,Z5455,Z1330,Z1330⟩,⟨Z2238,Z6500,Z2238,Z2238⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7510 u88 88),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R (R Z507 u66 66) u76 76),(R (R Z4893 u63 63) u127 127),(R (R Z507 u66 66) u76 76),(R (R Z507 u66 66) u76 76)⟩,⟨(R Z1460 u76 76),Z5645,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u45 Z2397 45),Z7044,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3594,(R Z7622 u64 64),Z3594,Z3594⟩⟩,⟨⟨(R u16 (R u12 Z794 12) 16),(R (R Z5182 u63 63) u127 127),(R u16 (R u12 Z794 12) 16),(R u16 (R u12 Z794 12) 16)⟩,⟨(R Z1655 u80 80),(R (R (R Z5834 u63 63) u103 103) u127 127),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2603 113),(R Z7203 u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3994,Z7715,Z3994,Z3994⟩⟩,⟨⟨Z1042,Z5294,Z1042,Z1042⟩,⟨(R u40 Z2032 40),Z6258,(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨Z2841,Z7325,Z2841,Z2841⟩,⟨Z4298,Z7830,Z4298,Z4298⟩⟩⟩,⟨⟨⟨(R u70 Z289 70),(R (R Z4670 u63 63) u127 127),(R u70 Z289 70),(R u70 Z289 70)⟩,⟨Z1358,(R (R Z5498 u63 63) u127 127),Z1358,Z1358⟩,⟨Z2269,Z6550,Z2269,Z2269⟩,⟨Z3304,Z7536,Z3304,Z3304⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z5072 u63 63) u127 127),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1491 93),(R Z5683 u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2506 113),Z7089,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3645,(R Z7646 u88 88),Z3645,Z3645⟩⟩,⟨⟨Z920,(R (R Z5207 u63 63) u127 127),Z920,Z920⟩,⟨Z1735,Z6108,Z1735,Z1735⟩,⟨Z2667,(R Z7231 u88 88),Z2667,Z2667⟩,⟨Z4134,Z7735,Z4134,Z4134⟩⟩,⟨⟨(R u70 Z1140 70),Z5322,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R u40 Z2055 40),Z6358,(R u40 Z2055 40),(R u40 Z2055 40)⟩,⟨(R (R Z2891 u88 88) u104 104),Z7347,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩,(R (R Z4366 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4454,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1206,Z5366,Z1206,Z1206⟩,⟨Z2175,Z6426,Z2175,Z2175⟩,⟨(R Z2996 u124 124),Z7383,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R Z348 u103 103),(R Z4760 u103 103),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1406,(R (R Z5558 u63 63) u127 127),Z1406,Z1406⟩,⟨(R u109 Z2323 109),Z6636,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3488,(R Z7576 u88 88),Z3488,Z3488⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5122,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1528 93),(R (R Z5749 u63 63) u127 127),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2528 49),Z7130,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3793,(R Z7676 u88 88),Z3793,Z3793⟩⟩,⟨⟨Z979,Z5247,Z979,Z979⟩,⟨(R u40 Z1819 40),(R Z6165 u64 64),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨Z2762,(R Z7264 u64 64),Z2762,Z2762⟩,⟨Z4174,(R Z7767 u64 64),Z4174,Z4174⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4550 u63 63) u127 127),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u93 Z1286 93),Z5413,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2217,(R Z6468 u88 88),Z2217,Z2217⟩,⟨(R u60 Z3056 60),Z7494,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z455,(R (R Z4837 u63 63) u127 127),Z455,Z455⟩,⟨(R u60 Z1426 60),Z5603,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2358 109),(R Z6688 u64 64),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3547,Z7598,Z3547,Z3547⟩⟩,⟨⟨(R u16 Z780 16),Z5161,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u93 Z1582 93),(R Z5794 u103 103),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2575,Z7159,Z2575,Z2575⟩,⟨Z3868,Z7694,Z3868,Z3868⟩⟩,⟨⟨Z1004,(R (R Z5269 u100 100) u103 103),Z1004,Z1004⟩,⟨Z1956,Z6228,Z1956,Z1956⟩,⟨Z2797,Z7309,Z2797,Z2797⟩,⟨Z4236,(R Z7793 u64 64),Z4236,Z4236⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),Z4596,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1337,(R Z5464 u100 100),Z1337,Z1337⟩,⟨Z2242,Z6521,Z2242,Z2242⟩,⟨Z3158,Z7515,Z3158,Z3158⟩⟩,⟨⟨Z512,Z5057,Z512,Z512⟩,⟨(R (R Z1465 u76 76) u124 124),(R (R Z5652 u63 63) u127 127),(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨Z2435,Z7055,Z2435,Z2435⟩,⟨Z3614,(R Z7632 u64 64),Z3614,Z3614⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5188,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5845,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2613 113),Z7208,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨(R Z4011 u100 100),Z7720,(R Z4011 u100 100),(R Z4011 u100 100)⟩⟩,⟨⟨(R u93 Z1077 93),Z5303,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u40 Z2036 40),Z6272,(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨Z2847,(R Z7333 u88 88),Z2847,Z2847⟩,⟨Z4316,Z7835,Z4316,Z4316⟩⟩⟩,⟨⟨⟨(R u70 (R Z296 u66 66) 70),Z4702,(R u70 (R Z296 u66 66) 70),(R u70 (R Z296 u66 66) 70)⟩,⟨Z1369,Z5516,Z1369,Z1369⟩,⟨(R (R (R Z2293 u76 76) u100 100) u124 124),Z6560,(R (R (R Z2293 u76 76) u100 100) u124 124),(R (R (R Z2293 u76 76) u100 100) u124 124)⟩,⟨(R (R Z3311 u124 124) u127 127),Z7547,(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩,⟨⟨(R Z563 u76 76),Z5079,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1495 93),(R (R Z5701 u63 63) u127 127),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2510 113),Z7093,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3689,(R (R Z7651 u64 64) u88 88),Z3689,Z3689⟩⟩,⟨⟨Z931,Z5213,Z931,Z931⟩,⟨(R Z1759 u100 100),Z6120,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R (R Z2678 u100 100) u124 124),(R (R Z7237 u64 64) u88 88),(R (R Z2678 u100 100) u124 124),(R (R Z2678 u100 100) u124 124)⟩,⟨Z4142,Z7739,Z4142,Z4142⟩⟩,⟨⟨Z1155,(R Z5330 u100 100),Z1155,Z1155⟩,⟨(R u109 Z2110 109),Z6368,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u113 Z2927 113),Z7353,(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z4380⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R (R Z4468 u63 63) u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1211,(R (R Z5374 u100 100) u103 103),Z1211,Z1211⟩,⟨Z2182,Z6436,Z2182,Z2182⟩,⟨(R u60 Z3009 60),(R Z7387 u64 64),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R Z352 u103 103),Z4772,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1410,(R Z5562 u103 103),Z1410,Z1410⟩,⟨(R u109 Z2328 109),Z6654,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3496,Z7581,Z3496,Z3496⟩⟩,⟨⟨(R u70 Z714 70),(R (R Z5137 u63 63) u127 127),(R u70 Z714 70),(R u70 Z714 70)⟩,⟨(R u93 Z1532 93),(R (R Z5762 u100 100) u103 103),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2532 49),Z7134,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3813,(R Z7680 u88 88),Z3813,Z3813⟩⟩,⟨⟨Z985,Z5253,Z985,Z985⟩,⟨(R u40 Z1824 40),Z6180,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨Z2774,Z7279,Z2774,Z2774⟩,⟨Z4184,Z7778,Z4184,Z4184⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4555 u100 100),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1299 93),Z5425,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2222,(R Z6478 u88 88),Z2222,Z2222⟩,⟨(R u60 Z3066 60),(R Z7501 u88 88),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u12 Z474 12),(R (R Z4858 u63 63) u127 127),(R u12 Z474 12),(R u12 Z474 12)⟩,⟨(R u12 Z1430 12),(R (R (R Z5616 u63 63) u100 100) u127 127),(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u109 Z2362 109),Z6704,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3569,Z7603,Z3569,Z3569⟩⟩,⟨⟨(R u16 (R u12 Z784 12) 16),(R Z5168 u103 103),(R u16 (R u12 Z784 12) 16),(R u16 (R u12 Z784 12) 16)⟩,⟨Z1606,(R (R Z5810 u63 63) u127 127),Z1606,Z1606⟩,⟨(R u49 Z2579 49),(R Z7169 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3876,Z7699,Z3876,Z3876⟩⟩,⟨⟨(R u68 Z1023 68),Z5279,(R u68 Z1023 68),(R u68 Z1023 68)⟩,⟨(R u70 Z1968 70),Z6244,(R u70 Z1968 70),(R u70 Z1968 70)⟩,⟨Z2820,Z7314,Z2820,Z2820⟩,⟨(R (R Z4250 u63 63) u127 127),Z7818,(R (R Z4250 u63 63) u127 127),(R (R Z4250 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z4618 u63 63) u127 127),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1347,(R Z5473 u103 103),Z1347,Z1347⟩,⟨(R u60 Z2250 60),(R Z6530 u64 64),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R Z3182 u64 64),Z7522,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z531,Z5062,Z531,Z531⟩,⟨(R u29 Z1483 29),Z5659,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R Z2482 u104 104),Z7064,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3618,(R Z7637 u88 88),Z3618,Z3618⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5194,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5856 u63 63) u127 127),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2617 113),Z7216,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨(R (R Z4046 u63 63) u127 127),Z7724,(R (R Z4046 u63 63) u127 127),(R (R Z4046 u63 63) u127 127)⟩⟩,⟨⟨Z1095,(R (R Z5312 u63 63) u127 127),Z1095,Z1095⟩,⟨(R u40 Z2041 40),Z6280,(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨(R u40 Z2856 40),(R Z7338 u88 88),(R u40 Z2856 40),(R u40 Z2856 40)⟩,⟨(R Z4331 u100 100),(R Z7841 u64 64),(R Z4331 u100 100),(R Z4331 u100 100)⟩⟩⟩,⟨⟨⟨Z309,(R (R Z4708 u63 63) u127 127),Z309,Z309⟩,⟨Z1381,Z5526,Z1381,Z1381⟩,⟨(R u45 Z2308 45),Z6576,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R (R Z3315 u124 124) u127 127),Z7555,(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨(R u12 Z569 12),(R (R Z5087 u63 63) u127 127),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u93 Z1499 93),(R Z5717 u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2514 113),Z7100,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3710,(R Z7656 u88 88),Z3710,Z3710⟩⟩,⟨⟨Z936,Z5220,Z936,Z936⟩,⟨Z1765,Z6130,Z1765,Z1765⟩,⟨(R u113 Z2708 113),Z7244,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨(R Z4150 u100 100),Z7750,(R Z4150 u100 100),(R Z4150 u100 100)⟩⟩,⟨⟨Z1187,Z5340,Z1187,Z1187⟩,⟨(R u109 Z2122 109),Z6382,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2946,Z7360,Z2946,Z2946⟩,Z4406⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4426,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1197 u88 88),(R (R Z5351 u63 63) u127 127),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2157,(R Z6400 u64 64),Z2157,Z2157⟩,⟨Z2978,Z7368,Z2978,Z2978⟩⟩,⟨⟨Z328,(R (R Z4720 u63 63) u127 127),Z328,Z328⟩,⟨Z1389,(R Z5534 u103 103),Z1389,Z1389⟩,⟨(R u109 Z2316 109),Z6586,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3339,(R Z7567 u88 88),Z3339,Z3339⟩⟩,⟨⟨(R u16 (R u12 Z584 12) 16),(R (R Z5101 u63 63) u127 127),(R u16 (R u12 Z584 12) 16),(R u16 (R u12 Z584 12) 16)⟩,⟨(R u29 Z1504 29),(R (R (R Z5731 u63 63) u103 103) u127 127),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2519 113),(R Z7111 u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3722,(R Z7668 u88 88),Z3722,Z3722⟩⟩,⟨⟨Z960,Z5231,Z960,Z960⟩,⟨Z1791,Z6149,Z1791,Z1791⟩,⟨Z2731,Z7254,Z2731,Z2731⟩,⟨(R Z4160 u103 103),Z7755,(R Z4160 u103 103),(R Z4160 u103 103)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4518,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1221,(R (R (R Z5396 u63 63) u103 103) u127 127),Z1221,Z1221⟩,⟨Z2189,(R Z6450 u88 88),Z2189,Z2189⟩,⟨(R (R Z3047 u124 124) u127 127),Z7395,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u40 (R u16 Z373 16) 40),(R (R Z4798 u63 63) u127 127),(R u40 (R u16 Z373 16) 40),(R u40 (R u16 Z373 16) 40)⟩,⟨(R u12 Z1416 12),(R (R Z5580 u63 63) u127 127),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u45 Z2335 45),Z6668,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3506,(R Z7587 u64 64),Z3506,Z3506⟩⟩,⟨⟨(R Z771 u80 80),Z5143,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1553,(R Z5772 u100 100),Z1553,Z1553⟩,⟨(R u113 Z2553 113),Z7143,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3854,(R (R Z7686 u64 64) u88 88),Z3854,Z3854⟩⟩,⟨⟨Z991,Z5259,Z991,Z991⟩,⟨(R u40 Z1835 40),Z6192,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨Z2781,Z7285,Z2781,Z2781⟩,⟨Z4194,Z7784,Z4194,Z4194⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z188 u66 66) 68) u76 76),(R Z4570 u100 100),(R (R u68 (R Z188 u66 66) 68) u76 76),(R (R u68 (R Z188 u66 66) 68) u76 76)⟩,⟨Z1323,Z5439,Z1323,Z1323⟩,⟨Z2235,(R Z6488 u88 88),Z2235,Z2235⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7507 u88 88),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z495,(R (R (R Z4882 u63 63) u103 103) u127 127),Z495,Z495⟩,⟨Z1441,Z5633,Z1441,Z1441⟩,⟨(R u45 Z2386 45),Z7039,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3589,(R Z7617 u64 64),Z3589,Z3589⟩⟩,⟨⟨(R u16 (R u12 Z789 12) 16),Z5176,(R u16 (R u12 Z789 12) 16),(R u16 (R u12 Z789 12) 16)⟩,⟨Z1645,(R (R (R Z5827 u63 63) u103 103) u127 127),Z1645,Z1645⟩,⟨(R u49 Z2590 49),Z7182,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3978,(R Z7704 u64 64),Z3978,Z3978⟩⟩,⟨⟨(R u68 Z1031 68),(R Z5288 u103 103),(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨(R u40 Z1987 40),Z6252,(R u40 Z1987 40),(R u40 Z1987 40)⟩,⟨(R (R Z2838 u103 103) u127 127),(R Z7320 u88 88),(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩,⟨Z4260,Z7823,Z4260,Z4260⟩⟩⟩,⟨⟨⟨(R u70 Z282 70),Z4656,(R u70 Z282 70),(R u70 Z282 70)⟩,⟨Z1355,(R Z5486 u103 103),Z1355,Z1355⟩,⟨(R u60 Z2259 60),Z6544,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3207,Z7533,Z3207,Z3207⟩⟩,⟨⟨Z556,Z5068,Z556,Z556⟩,⟨(R u93 Z1488 93),Z5674,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R Z2487 u80 80) u104 104),Z7085,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3641,(R (R Z7642 u64 64) u88 88),Z3641,Z3641⟩⟩,⟨⟨Z905,Z5202,Z905,Z905⟩,⟨Z1723,(R (R Z5868 u63 63) u127 127),Z1723,Z1723⟩,⟨(R u60 Z2648 60),(R Z7227 u88 88),(R u60 Z2648 60),(R u60 Z2648 60)⟩,⟨Z4128,(R Z7731 u64 64),Z4128,Z4128⟩⟩,⟨⟨(R Z1119 u6 6),Z5318,(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨(R u40 Z2052 40),Z6352,(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨Z2877,Z7343,Z2877,Z2877⟩,⟨Z4355,Z7846,Z4355,Z4355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4438 u103 103),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1203,Z5358,Z1203,Z1203⟩,⟨Z2164,Z6412,Z2164,Z2164⟩,⟨(R Z2993 u124 124),Z7379,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z334,Z4751,Z334,Z334⟩,⟨Z1395,(R Z5544 u100 100),Z1395,Z1395⟩,⟨(R u109 Z2320 109),(R Z6600 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3456,(R Z7572 u88 88),Z3456,Z3456⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z5114 u63 63) u127 127),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1509 29),(R (R Z5742 u63 63) u127 127),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2524 49),Z7124,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3763,(R Z7673 u88 88),Z3763,Z3763⟩⟩,⟨⟨Z969,Z5242,Z969,Z969⟩,⟨(R (R Z1814 u100 100) u103 103),Z6156,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨Z2750,Z7260,Z2750,Z2750⟩,⟨Z4166,Z7761,Z4166,Z4166⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4536,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1227,(R (R Z5407 u63 63) u127 127),Z1227,Z1227⟩,⟨Z2209,(R Z6456 u88 88),Z2209,Z2209⟩,⟨(R Z3051 u127 127),Z7490,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4825 u63 63) u127 127),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u60 Z1422 60),Z5593,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u45 Z2339 45),Z6680,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3540,Z7592,Z3540,Z3540⟩⟩,⟨⟨Z776,(R Z5153 u100 100),Z776,Z776⟩,⟨(R u29 Z1564 29),(R (R (R Z5785 u63 63) u100 100) u127 127),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2557 113),Z7155,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3861,Z7691,Z3861,Z3861⟩⟩,⟨⟨Z998,Z5263,Z998,Z998⟩,⟨Z1924,Z6212,Z1924,Z1924⟩,⟨Z2785,(R Z7291 u64 64),Z2785,Z2785⟩,⟨(R Z4224 u103 103),Z7788,(R Z4224 u103 103),(R Z4224 u103 103)⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z192 68) u76 76) u100 100),(R (R (R Z4587 u63 63) u100 100) u127 127),(R (R (R u68 Z192 68) u76 76) u100 100),(R (R (R u68 Z192 68) u76 76) u100 100)⟩,⟨Z1333,Z5458,Z1333,Z1333⟩,⟨Z2239,Z6508,Z2239,Z2239⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7511 u64 64) u88 88),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R (R Z509 u66 66) u76 76),(R (R Z4897 u63 63) u127 127),(R (R Z509 u66 66) u76 76),(R (R Z509 u66 66) u76 76)⟩,⟨(R (R Z1462 u76 76) u124 124),(R (R Z5646 u63 63) u127 127),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u109 Z2409 109),Z7050,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3595,Z7625,Z3595,Z3595⟩⟩,⟨⟨(R u16 (R u12 Z795 12) 16),Z5183,(R u16 (R u12 Z795 12) 16),(R u16 (R u12 Z795 12) 16)⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R (R Z5837 u63 63) u103 103) u127 127),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2604 113),Z7204,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3998,Z7716,Z3998,Z3998⟩⟩,⟨⟨(R u29 Z1044 29),Z5296,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u40 Z2033 40),Z6260,(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R u40 Z2843 40),Z7327,(R u40 Z2843 40),(R u40 Z2843 40)⟩,⟨Z4306,(R Z7831 u64 64),Z4306,Z4306⟩⟩⟩,⟨⟨⟨(R u70 Z293 70),(R (R Z4671 u63 63) u127 127),(R u70 Z293 70),(R u70 Z293 70)⟩,⟨Z1359,(R (R Z5502 u63 63) u127 127),Z1359,Z1359⟩,⟨(R (R Z2290 u76 76) u100 100),Z6552,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3305,Z7537,Z3305,Z3305⟩⟩,⟨⟨(R Z560 u76 76),Z5074,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1492 93),(R (R (R Z5686 u63 63) u103 103) u127 127),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2507 113),Z7090,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3649,(R Z7647 u88 88),Z3649,Z3649⟩⟩,⟨⟨Z922,Z5208,Z922,Z922⟩,⟨Z1736,Z6114,Z1736,Z1736⟩,⟨(R (R Z2675 u100 100) u124 124),(R Z7232 u88 88),(R (R Z2675 u100 100) u124 124),(R (R Z2675 u100 100) u124 124)⟩,⟨Z4136,Z7736,Z4136,Z4136⟩⟩,⟨⟨(R Z1143 u88 88),Z5323,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u40 Z2056 40),Z6360,(R u40 Z2056 40),(R u40 Z2056 40)⟩,⟨(R (R Z2892 u88 88) u104 104),Z7349,(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩,(R (R Z4367 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4462,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1208,Z5368,Z1208,Z1208⟩,⟨Z2176,Z6428,Z2176,Z2176⟩,⟨Z2997,Z7384,Z2997,Z2997⟩⟩,⟨⟨(R Z349 u103 103),Z4761,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1407,(R Z5559 u103 103),Z1407,Z1407⟩,⟨(R u109 Z2324 109),Z6640,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3489,(R (R Z7577 u64 64) u88 88),Z3489,Z3489⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5125,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1529 93),(R (R Z5752 u63 63) u127 127),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2529 49),Z7131,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3794,(R (R Z7677 u64 64) u88 88),Z3794,Z3794⟩⟩,⟨⟨Z980,(R Z5248 u100 100),Z980,Z980⟩,⟨Z1820,(R Z6168 u64 64),Z1820,Z1820⟩,⟨Z2764,Z7273,Z2764,Z2764⟩,⟨Z4175,(R Z7768 u64 64),Z4175,Z4175⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4551 u63 63) u127 127),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u93 Z1287 93),(R (R Z5414 u63 63) u127 127),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2218,(R Z6470 u88 88),Z2218,Z2218⟩,⟨(R u60 Z3060 60),Z7495,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z459,(R Z4841 u103 103),Z459,Z459⟩,⟨(R u12 Z1427 12),Z5606,(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u109 Z2359 109),Z6692,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3563,Z7599,Z3563,Z3563⟩⟩,⟨⟨(R u16 Z781 16),Z5163,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u93 Z1590 93),(R (R (R Z5795 u63 63) u103 103) u127 127),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2576 49),Z7161,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3873,Z7695,Z3873,Z3873⟩⟩,⟨⟨Z1007,(R Z5271 u100 100),Z1007,Z1007⟩,⟨(R u70 Z1957 70),(R Z6232 u64 64),(R u70 Z1957 70),(R u70 Z1957 70)⟩,⟨Z2810,Z7310,Z2810,Z2810⟩,⟨Z4240,Z7794,Z4240,Z4240⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),Z4602,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1342,(R (R Z5465 u100 100) u103 103),Z1342,Z1342⟩,⟨Z2244,Z6522,Z2244,Z2244⟩,⟨(R Z3179 u64 64),Z7516,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u12 Z518 12),Z5058,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u29 Z1473 29),(R Z5655 u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u40 (R u16 Z2453 16) 40),(R Z7056 u88 88),(R u40 (R u16 Z2453 16) 40),(R u40 (R u16 Z2453 16) 40)⟩,⟨Z3615,(R Z7633 u88 88),Z3615,Z3615⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5189 u63 63) u127 127),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5846 u63 63) u127 127),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2614 113),Z7209,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z4030,Z7721,Z4030,Z4030⟩⟩,⟨⟨(R u93 Z1082 93),(R (R Z5306 u63 63) u127 127),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u40 Z2037 40),Z6274,(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨(R u40 Z2850 40),(R Z7334 u88 88),(R u40 Z2850 40),(R u40 Z2850 40)⟩,⟨Z4318,Z7838,Z4318,Z4318⟩⟩⟩,⟨⟨⟨(R u70 (R Z298 u66 66) 70),Z4704,(R u70 (R Z298 u66 66) 70),(R u70 (R Z298 u66 66) 70)⟩,⟨Z1370,Z5521,Z1370,Z1370⟩,⟨(R (R (R Z2294 u76 76) u100 100) u124 124),Z6564,(R (R (R Z2294 u76 76) u100 100) u124 124),(R (R (R Z2294 u76 76) u100 100) u124 124)⟩,⟨(R (R Z3312 u124 124) u127 127),Z7548,(R (R Z3312 u124 124) u127 127),(R (R Z3312 u124 124) u127 127)⟩⟩,⟨⟨Z564,Z5081,Z564,Z564⟩,⟨(R u93 Z1496 93),(R (R Z5704 u63 63) u127 127),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2511 113),(R Z7094 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3690,(R Z7653 u88 88),Z3690,Z3690⟩⟩,⟨⟨(R Z932 u66 66),(R Z5214 u103 103),(R Z932 u66 66),(R Z932 u66 66)⟩,⟨(R (R Z1760 u66 66) u100 100),(R Z6122 u88 88),(R (R Z1760 u66 66) u100 100),(R (R Z1760 u66 66) u100 100)⟩,⟨(R (R Z2679 u100 100) u124 124),Z7238,(R (R Z2679 u100 100) u124 124),(R (R Z2679 u100 100) u124 124)⟩,⟨Z4144,(R Z7740 u64 64),Z4144,Z4144⟩⟩,⟨⟨Z1158,(R Z5332 u103 103),Z1158,Z1158⟩,⟨(R u109 Z2115 109),Z6376,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u113 Z2933 113),Z7356,(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z4386⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4490,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1212,(R Z5376 u100 100),Z1212,Z1212⟩,⟨Z2183,Z6438,Z2183,Z2183⟩,⟨Z3019,Z7388,Z3019,Z3019⟩⟩,⟨⟨Z353,Z4773,Z353,Z353⟩,⟨Z1411,(R (R (R Z5565 u63 63) u103 103) u127 127),Z1411,Z1411⟩,⟨Z2329,Z6656,Z2329,Z2329⟩,⟨Z3498,Z7582,Z3498,Z3498⟩⟩,⟨⟨(R Z720 u80 80),Z5139,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1533 93),(R (R Z5763 u100 100) u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2549 113),(R Z7136 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3818,(R (R Z7681 u64 64) u88 88),Z3818,Z3818⟩⟩,⟨⟨Z986,Z5254,Z986,Z986⟩,⟨Z1826,Z6184,Z1826,Z1826⟩,⟨Z2775,Z7280,Z2775,Z2775⟩,⟨(R (R Z4186 u63 63) u127 127),Z7780,(R (R Z4186 u63 63) u127 127),(R (R Z4186 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4559 u100 100) u103 103),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1304,Z5426,Z1304,Z1304⟩,⟨Z2223,(R Z6479 u88 88),Z2223,Z2223⟩,⟨(R u60 Z3067 60),(R Z7502 u88 88),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u12 Z475 12),(R Z4864 u100 100),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u60 Z1431 60),Z5621,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u109 Z2363 109),(R Z6706 u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3570,(R Z7604 u64 64),Z3570,Z3570⟩⟩,⟨⟨(R u16 Z785 16),(R Z5170 u103 103),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R u16 Z1620 16),(R (R Z5813 u63 63) u127 127),(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R u49 Z2586 49),(R Z7172 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3877,Z7700,Z3877,Z3877⟩⟩,⟨⟨Z1024,Z5281,Z1024,Z1024⟩,⟨(R u70 Z1969 70),(R Z6246 u88 88),(R u70 Z1969 70),(R u70 Z1969 70)⟩,⟨(R (R Z2834 u103 103) u127 127),Z7315,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩,⟨(R (R Z4251 u63 63) u127 127),Z7819,(R (R Z4251 u63 63) u127 127),(R (R Z4251 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u70 Z275 70),(R (R Z4619 u63 63) u127 127),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1348,Z5477,Z1348,Z1348⟩,⟨(R u60 (R u12 Z2252 12) 60),(R Z6532 u64 64),(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,⟨Z3183,Z7524,Z3183,Z3183⟩⟩,⟨⟨Z550,Z5064,Z550,Z550⟩,⟨(R u93 Z1484 93),(R (R Z5662 u63 63) u127 127),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2483 u80 80) u104 104),Z7066,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3620,(R Z7638 u88 88),Z3620,Z3620⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5196,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5859 u63 63) u127 127),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2626,Z7217,Z2626,Z2626⟩,⟨(R (R Z4047 u63 63) u127 127),Z7725,(R (R Z4047 u63 63) u127 127),(R (R Z4047 u63 63) u127 127)⟩⟩,⟨⟨Z1102,Z5313,Z1102,Z1102⟩,⟨(R u40 Z2042 40),Z6282,(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R u40 Z2859 40),(R Z7339 u88 88),(R u40 Z2859 40),(R u40 Z2859 40)⟩,⟨Z4334,(R Z7842 u64 64),Z4334,Z4334⟩⟩⟩,⟨⟨⟨Z321,Z4714,Z321,Z321⟩,⟨Z1383,Z5528,Z1383,Z1383⟩,⟨(R u45 Z2312 45),Z6578,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3316 u124 124),(R Z7556 u64 64),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨(R u16 (R u12 Z571 12) 16),Z5093,(R u16 (R u12 Z571 12) 16),(R u16 (R u12 Z571 12) 16)⟩,⟨Z1500,Z5718,Z1500,Z1500⟩,⟨(R u113 Z2515 113),Z7103,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3712,(R Z7657 u88 88),Z3712,Z3712⟩⟩,⟨⟨Z941,(R (R Z5221 u63 63) u127 127),Z941,Z941⟩,⟨Z1770,Z6132,Z1770,Z1770⟩,⟨(R u113 Z2713 113),Z7245,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨(R Z4151 u100 100),Z7751,(R Z4151 u100 100),(R Z4151 u100 100)⟩⟩,⟨⟨Z1192,Z5341,Z1192,Z1192⟩,⟨Z2136,Z6384,Z2136,Z2136⟩,⟨(R u60 Z2958 60),(R Z7361 u64 64),(R u60 Z2958 60),(R u60 Z2958 60)⟩,Z4416⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4428,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1198 u88 88),Z5352,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2158,(R Z6402 u88 88),Z2158,Z2158⟩,⟨Z2989,(R Z7369 u64 64),Z2989,Z2989⟩⟩,⟨⟨Z329,(R (R Z4730 u63 63) u127 127),Z329,Z329⟩,⟨Z1390,Z5536,Z1390,Z1390⟩,⟨(R u109 Z2317 109),Z6588,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3385,(R Z7568 u88 88),Z3385,Z3385⟩⟩,⟨⟨(R u12 (R Z589 u4 4) 12),(R Z5107 u103 103),(R u12 (R Z589 u4 4) 12),(R u12 (R Z589 u4 4) 12)⟩,⟨(R u29 Z1505 29),Z5733,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2521 113),(R (R Z7117 u64 64) u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3735,(R Z7669 u88 88),Z3735,Z3735⟩⟩,⟨⟨Z962,(R (R Z5234 u63 63) u127 127),Z962,Z962⟩,⟨Z1811,Z6150,Z1811,Z1811⟩,⟨Z2734,(R Z7256 u64 64),Z2734,Z2734⟩,⟨Z4162,Z7756,Z4162,Z4162⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4524 u103 103),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1223,Z5401,Z1223,Z1223⟩,⟨Z2197,(R Z6451 u88 88),Z2197,Z2197⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z7396 u64 64),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R u70 (R u68 Z380 68) 70),Z4799,(R u70 (R u68 Z380 68) 70),(R u70 (R u68 Z380 68) 70)⟩,⟨(R u60 Z1417 60),Z5582,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2336 45),(R Z6672 u64 64),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3528,Z7588,Z3528,Z3528⟩⟩,⟨⟨(R Z772 u80 80),Z5144,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1554 29),(R Z5774 u100 100),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2554 113),(R Z7144 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3858,(R (R Z7687 u64 64) u88 88),Z3858,Z3858⟩⟩,⟨⟨Z993,(R Z5260 u103 103),Z993,Z993⟩,⟨(R u109 Z1905 109),Z6196,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2782,(R Z7286 u64 64),Z2782,Z2782⟩,⟨Z4202,Z7785,Z4202,Z4202⟩⟩⟩,⟨⟨⟨(R (R (R u68 (R Z189 u66 66) 68) u76 76) u100 100),(R Z4583 u100 100),(R (R (R u68 (R Z189 u66 66) 68) u76 76) u100 100),(R (R (R u68 (R Z189 u66 66) 68) u76 76) u100 100)⟩,⟨Z1327,Z5441,Z1327,Z1327⟩,⟨Z2236,(R (R Z6492 u64 64) u88 88),Z2236,Z2236⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z7508 u88 88),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z504,Z4887,Z504,Z504⟩,⟨Z1444,(R (R Z5637 u63 63) u127 127),Z1444,Z1444⟩,⟨(R u45 Z2393 45),(R Z7041 u88 88),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3591,Z7619,Z3591,Z3591⟩⟩,⟨⟨(R u16 (R u12 Z790 12) 16),(R (R Z5177 u63 63) u127 127),(R u16 (R u12 Z790 12) 16),(R u16 (R u12 Z790 12) 16)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5830 u103 103),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2591 49),Z7183,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3979,Z7712,Z3979,Z3979⟩⟩,⟨⟨(R u68 Z1035 68),(R Z5290 u103 103),(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨Z1996,Z6254,Z1996,Z1996⟩,⟨(R (R Z2839 u103 103) u127 127),Z7321,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩,⟨Z4262,Z7825,Z4262,Z4262⟩⟩⟩,⟨⟨⟨(R u70 Z287 70),Z4659,(R u70 Z287 70),(R u70 Z287 70)⟩,⟨Z1356,(R (R (R Z5487 u63 63) u103 103) u127 127),Z1356,Z1356⟩,⟨(R u60 (R u12 Z2261 12) 60),Z6546,(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,⟨Z3208,Z7534,Z3208,Z3208⟩⟩,⟨⟨Z557,Z5069,Z557,Z557⟩,⟨(R u93 Z1489 93),Z5678,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2495 49),Z7086,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3642,(R Z7643 u88 88),Z3642,Z3642⟩⟩,⟨⟨Z906,Z5203,Z906,Z906⟩,⟨Z1725,(R (R Z5871 u63 63) u127 127),Z1725,Z1725⟩,⟨Z2651,(R Z7228 u88 88),Z2651,Z2651⟩,⟨Z4130,(R Z7732 u64 64),Z4130,Z4130⟩⟩,⟨⟨(R u70 Z1127 70),(R Z5319 u103 103),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨(R u40 Z2053 40),(R Z6354 u88 88),(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨(R (R Z2889 u88 88) u104 104),Z7344,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩,⟨Z4356,(R Z7848 u64 64),Z4356,Z4356⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4442,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1204,(R (R Z5362 u63 63) u127 127),Z1204,Z1204⟩,⟨Z2165,Z6416,Z2165,Z2165⟩,⟨(R Z2994 u124 124),Z7381,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z340,Z4755,Z340,Z340⟩,⟨Z1396,(R Z5545 u100 100),Z1396,Z1396⟩,⟨(R u109 Z2321 109),Z6632,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3460,(R Z7574 u88 88),Z3460,Z3460⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z5119 u103 103),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1510 29),(R (R Z5746 u63 63) u127 127),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2525 49),Z7126,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3769,(R Z7674 u88 88),Z3769,Z3769⟩⟩,⟨⟨Z970,Z5245,Z970,Z970⟩,⟨(R Z1815 u100 100),Z6158,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2754,Z7262,Z2754,Z2754⟩,⟨Z4170,(R Z7762 u64 64),Z4170,Z4170⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4538,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u29 Z1255 29),Z5408,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2211,(R Z6458 u88 88),Z2211,Z2211⟩,⟨(R u60 Z3054 60),Z7491,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u65 Z446 65),Z4831,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u60 (R u12 Z1423 12) 60),(R Z5600 u103 103),(R u60 (R u12 Z1423 12) 60),(R u60 (R u12 Z1423 12) 60)⟩,⟨(R u109 Z2356 109),Z6682,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3545,Z7594,Z3545,Z3545⟩⟩,⟨⟨(R u16 (R u12 Z778 12) 16),(R (R (R Z5156 u63 63) u100 100) u127 127),(R u16 (R u12 Z778 12) 16),(R u16 (R u12 Z778 12) 16)⟩,⟨(R u93 Z1580 93),(R (R (R Z5788 u63 63) u100 100) u127 127),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2558 113),Z7156,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3863,Z7692,Z3863,Z3863⟩⟩,⟨⟨Z1000,Z5264,Z1000,Z1000⟩,⟨(R u40 Z1936 40),Z6214,(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨Z2786,Z7307,Z2786,Z2786⟩,⟨Z4227,Z7789,Z4227,Z4227⟩⟩⟩,⟨⟨⟨(R (R (R u68 (R Z193 u66 66) 68) u76 76) u100 100),(R (R (R Z4588 u63 63) u100 100) u127 127),(R (R (R u68 (R Z193 u66 66) 68) u76 76) u100 100),(R (R (R u68 (R Z193 u66 66) 68) u76 76) u100 100)⟩,⟨Z1335,Z5459,Z1335,Z1335⟩,⟨Z2240,Z6512,Z2240,Z2240⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7512,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z510 u66 66),(R (R Z4900 u63 63) u127 127),(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R (R Z1463 u76 76) u124 124),Z5648,(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨(R u109 Z2412 109),(R Z7052 u64 64),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3596,(R Z7629 u64 64),Z3596,Z3596⟩⟩,⟨⟨(R u16 (R u12 Z796 12) 16),Z5185,(R u16 (R u12 Z796 12) 16),(R u16 (R u12 Z796 12) 16)⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z5842 u63 63) u127 127),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2605 113),Z7205,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z4002,(R Z7717 u64 64),Z4002,Z4002⟩⟩,⟨⟨(R u93 Z1070 93),(R (R Z5297 u63 63) u127 127),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u40 Z2034 40),Z6268,(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨Z2844,Z7328,Z2844,Z2844⟩,⟨(R (R Z4310 u63 63) u127 127),(R Z7832 u64 64),(R (R Z4310 u63 63) u127 127),(R (R Z4310 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u70 (R Z294 u66 66) 70),(R (R Z4691 u63 63) u127 127),(R u70 (R Z294 u66 66) 70),(R u70 (R Z294 u66 66) 70)⟩,⟨Z1360,(R (R Z5505 u63 63) u127 127),Z1360,Z1360⟩,⟨(R (R Z2291 u76 76) u124 124),Z6554,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨Z3306,(R Z7538 u64 64),Z3306,Z3306⟩⟩,⟨⟨(R Z561 u76 76),Z5075,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1493 93),Z5693,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2508 113),Z7091,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3651,(R Z7648 u88 88),Z3651,Z3651⟩⟩,⟨⟨Z924,Z5210,Z924,Z924⟩,⟨Z1737,Z6116,Z1737,Z1737⟩,⟨(R Z2676 u124 124),(R Z7235 u88 88),(R Z2676 u124 124),(R Z2676 u124 124)⟩,⟨Z4138,Z7737,Z4138,Z4138⟩⟩,⟨⟨Z1148,Z5325,Z1148,Z1148⟩,⟨Z2083,Z6364,Z2083,Z2083⟩,⟨(R u49 Z2895 49),Z7351,(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z4370⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4466 u63 63) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1209,Z5369,Z1209,Z1209⟩,⟨Z2177,Z6432,Z2177,Z2177⟩,⟨(R Z2998 u124 124),Z7385,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R Z350 u103 103),Z4763,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1408,(R Z5560 u103 103),Z1408,Z1408⟩,⟨(R u109 Z2325 109),Z6648,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3491,Z7578,Z3491,Z3491⟩⟩,⟨⟨Z671,(R (R Z5126 u63 63) u127 127),Z671,Z671⟩,⟨(R u93 Z1530 93),(R Z5757 u100 100),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2530 49),Z7132,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3795,(R Z7678 u88 88),Z3795,Z3795⟩⟩,⟨⟨Z983,Z5249,Z983,Z983⟩,⟨Z1821,Z6170,Z1821,Z1821⟩,⟨Z2769,Z7275,Z2769,Z2769⟩,⟨Z4176,Z7776,Z4176,Z4176⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4552 u63 63) u127 127),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1292 93),(R (R Z5417 u63 63) u127 127),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2219,(R Z6472 u88 88),Z2219,Z2219⟩,⟨(R u60 Z3061 60),Z7497,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u12 Z471 12),(R (R Z4848 u63 63) u127 127),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u60 Z1428 60),(R Z5610 u100 100),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u109 Z2360 109),Z6696,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3564,Z7600,Z3564,Z3564⟩⟩,⟨⟨(R u16 (R u12 Z782 12) 16),(R (R Z5164 u63 63) u127 127),(R u16 (R u12 Z782 12) 16),(R u16 (R u12 Z782 12) 16)⟩,⟨(R u93 Z1591 93),(R (R Z5806 u63 63) u127 127),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2577 49),(R Z7162 u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3874,(R Z7696 u64 64),Z3874,Z3874⟩⟩,⟨⟨Z1017,(R (R (R Z5276 u63 63) u100 100) u127 127),Z1017,Z1017⟩,⟨(R u70 Z1960 70),Z6238,(R u70 Z1960 70),(R u70 Z1960 70)⟩,⟨(R Z2812 u63 63),Z7311,(R Z2812 u63 63),(R Z2812 u63 63)⟩,⟨Z4246,(R Z7795 u64 64),Z4246,Z4246⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),Z4608,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1344,(R Z5469 u100 100),Z1344,Z1344⟩,⟨(R u60 Z2245 60),Z6524,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R Z3180 u64 64),Z7517,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u12 Z519 12),Z5059,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u29 Z1474 29),Z5657,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2467,Z7057,Z2467,Z2467⟩,⟨Z3616,(R Z7634 u88 88),Z3616,Z3616⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5192 u63 63) u127 127),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5848,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2615 113),Z7210,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z4035,(R Z7722 u64 64),Z4035,Z4035⟩⟩,⟨⟨(R u93 Z1083 93),Z5308,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u40 Z2039 40),Z6276,(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u40 Z2852 40),(R Z7336 u88 88),(R u40 Z2852 40),(R u40 Z2852 40)⟩,⟨Z4322,(R Z7839 u64 64),Z4322,Z4322⟩⟩⟩,⟨⟨⟨Z300,(R (R Z4706 u63 63) u127 127),Z300,Z300⟩,⟨Z1375,(R Z5522 u100 100),Z1375,Z1375⟩,⟨(R u45 Z2306 45),(R Z6568 u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R Z3313 u124 124) u127 127),(R Z7551 u64 64),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨(R u16 (R u12 Z566 12) 16),Z5082,(R u16 (R u12 Z566 12) 16),(R u16 (R u12 Z566 12) 16)⟩,⟨(R u93 Z1497 93),(R (R Z5709 u100 100) u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2512 113),Z7097,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3691,(R Z7654 u88 88),Z3691,Z3691⟩⟩,⟨⟨(R Z933 u66 66),Z5217,(R Z933 u66 66),(R Z933 u66 66)⟩,⟨(R (R Z1761 u66 66) u100 100),(R Z6124 u88 88),(R (R Z1761 u66 66) u100 100),(R (R Z1761 u66 66) u100 100)⟩,⟨(R (R Z2680 u100 100) u124 124),Z7239,(R (R Z2680 u100 100) u124 124),(R (R Z2680 u100 100) u124 124)⟩,⟨Z4146,Z7748,Z4146,Z4146⟩⟩,⟨⟨Z1167,Z5334,Z1167,Z1167⟩,⟨(R u109 Z2116 109),Z6378,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u113 Z2934 113),Z7357,(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z4388⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R Z4510 u63 63) u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1214,(R (R (R Z5381 u63 63) u100 100) u127 127),Z1214,Z1214⟩,⟨Z2184,Z6440,Z2184,Z2184⟩,⟨Z3041,Z7390,Z3041,Z3041⟩⟩,⟨⟨(R u16 Z361 16),(R Z4776 u103 103),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1412,Z5568,Z1412,Z1412⟩,⟨(R u45 Z2330 45),Z6660,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3500,Z7583,Z3500,Z3500⟩⟩,⟨⟨Z724,(R Z5140 u103 103),Z724,Z724⟩,⟨(R u93 Z1534 93),(R (R Z5764 u100 100) u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2550 113),Z7138,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3821,(R Z7682 u88 88),Z3821,Z3821⟩⟩,⟨⟨Z988,Z5256,Z988,Z988⟩,⟨(R u40 Z1829 40),(R Z6186 u88 88),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨Z2776,Z7281,Z2776,Z2776⟩,⟨(R (R Z4187 u63 63) u127 127),(R Z7781 u64 64),(R (R Z4187 u63 63) u127 127),(R (R Z4187 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4560 u100 100) u103 103),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1307,Z5427,Z1307,Z1307⟩,⟨Z2224,(R Z6480 u88 88),Z2224,Z2224⟩,⟨(R u60 Z3068 60),(R Z7503 u88 88),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z478,(R (R (R Z4867 u63 63) u100 100) u127 127),Z478,Z478⟩,⟨(R u60 (R u12 Z1432 12) 60),Z5623,(R u60 (R u12 Z1432 12) 60),(R u60 (R u12 Z1432 12) 60)⟩,⟨(R u109 Z2364 109),(R Z6708 u64 64),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3572,Z7612,Z3572,Z3572⟩⟩,⟨⟨(R u16 Z786 16),(R (R (R Z5171 u63 63) u103 103) u127 127),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R u16 Z1623 16),(R (R Z5816 u63 63) u127 127),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u49 Z2587 49),Z7174,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3878,Z7701,Z3878,Z3878⟩⟩,⟨⟨(R u68 Z1025 68),Z5283,(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨(R Z1971 u104 104),(R Z6247 u88 88),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R Z2835 u127 127),Z7316,(R Z2835 u127 127),(R Z2835 u127 127)⟩,⟨(R (R Z4252 u63 63) u127 127),Z7820,(R (R Z4252 u63 63) u127 127),(R (R Z4252 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u70 Z276 70),(R (R Z4620 u63 63) u127 127),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1349,(R (R Z5480 u63 63) u127 127),Z1349,Z1349⟩,⟨(R u60 Z2254 60),Z6534,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3195,Z7525,Z3195,Z3195⟩⟩,⟨⟨Z551,(R Z5065 u103 103),Z551,Z551⟩,⟨(R u93 Z1485 93),(R (R Z5664 u100 100) u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2484 u80 80),Z7082,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3632,(R Z7639 u88 88),Z3632,Z3632⟩⟩,⟨⟨Z894,Z5197,Z894,Z894⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5862 u63 63) u127 127),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2628,Z7218,Z2628,Z2628⟩,⟨(R (R Z4048 u63 63) u127 127),Z7727,(R (R Z4048 u63 63) u127 127),(R (R Z4048 u63 63) u127 127)⟩⟩,⟨⟨Z1106,Z5314,Z1106,Z1106⟩,⟨(R u40 Z2043 40),Z6284,(R u40 Z2043 40),(R u40 Z2043 40)⟩,⟨Z2867,(R Z7340 u88 88),Z2867,Z2867⟩,⟨Z4336,Z7843,Z4336,Z4336⟩⟩⟩,⟨⟨⟨Z322,Z4715,Z322,Z322⟩,⟨Z1384,(R (R Z5531 u63 63) u127 127),Z1384,Z1384⟩,⟨(R u109 Z2313 109),Z6580,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3328,Z7559,Z3328,Z3328⟩⟩,⟨⟨(R u16 (R u12 Z572 12) 16),Z5097,(R u16 (R u12 Z572 12) 16),(R u16 (R u12 Z572 12) 16)⟩,⟨(R u29 Z1501 29),(R (R Z5724 u63 63) u127 127),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2516 113),(R Z7106 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3713,(R Z7658 u88 88),Z3713,Z3713⟩⟩,⟨⟨Z957,Z5224,Z957,Z957⟩,⟨Z1773,Z6134,Z1773,Z1773⟩,⟨(R u113 Z2714 113),Z7248,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z4155,Z7752,Z4155,Z4155⟩⟩,⟨⟨Z1193,Z5345,Z1193,Z1193⟩,⟨Z2150,Z6388,Z2150,Z2150⟩,⟨(R u60 Z2959 60),Z7363,(R u60 Z2959 60),(R u60 Z2959 60)⟩,(R (R Z4418 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z4430 u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1199 u88 88),(R Z5353 u100 100),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2159,(R Z6404 u88 88),Z2159,Z2159⟩,⟨Z2991,Z7377,Z2991,Z2991⟩⟩,⟨⟨Z331,(R (R Z4731 u63 63) u127 127),Z331,Z331⟩,⟨Z1393,Z5537,Z1393,Z1393⟩,⟨(R u109 Z2318 109),Z6592,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3390,(R Z7569 u88 88),Z3390,Z3390⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5110,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1506 29),Z5736,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2522,Z7118,Z2522,Z2522⟩,⟨Z3737,(R Z7671 u88 88),Z3737,Z3737⟩⟩,⟨⟨Z967,(R Z5239 u103 103),Z967,Z967⟩,⟨(R (R Z1812 u100 100) u103 103),Z6152,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨Z2748,Z7258,Z2748,Z2748⟩,⟨Z4163,Z7757,Z4163,Z4163⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4528,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1224,(R (R Z5402 u63 63) u127 127),Z1224,Z1224⟩,⟨Z2198,(R Z6452 u88 88),Z2198,Z2198⟩,⟨(R Z3049 u124 124),(R Z7397 u64 64),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4812 u63 63) u127 127),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u12 Z1419 12),(R (R Z5583 u63 63) u127 127),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u45 Z2337 45),Z6676,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3530,Z7590,Z3530,Z3530⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z5147 u63 63) u127 127),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1555 29),(R (R (R Z5778 u63 63) u100 100) u127 127),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2555 113),Z7152,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3859,Z7688,Z3859,Z3859⟩⟩,⟨⟨Z994,Z5261,Z994,Z994⟩,⟨(R u109 Z1906 109),Z6200,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2783,Z7288,Z2783,Z2783⟩,⟨Z4210,(R Z7786 u64 64),Z4210,Z4210⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u66 66) 68) u100 100),(R Z4584 u100 100),(R (R u68 (R Z190 u66 66) 68) u100 100),(R (R u68 (R Z190 u66 66) 68) u100 100)⟩,⟨Z1329,(R (R Z5442 u63 63) u127 127),Z1329,Z1329⟩,⟨Z2237,Z6496,Z2237,Z2237⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z7509 u88 88),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R (R Z506 u66 66) u76 76),(R (R Z4888 u63 63) u127 127),(R (R Z506 u66 66) u76 76),(R (R Z506 u66 66) u76 76)⟩,⟨Z1450,(R (R Z5642 u63 63) u127 127),Z1450,Z1450⟩,⟨(R u45 Z2395 45),Z7043,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3593,Z7621,Z3593,Z3593⟩⟩,⟨⟨(R u16 Z791 16),Z5179,(R u16 Z791 16),(R u16 Z791 16)⟩,⟨(R Z1654 u88 88),(R (R (R Z5831 u63 63) u103 103) u127 127),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2602 113),Z7202,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3982,Z7714,Z3982,Z3982⟩⟩,⟨⟨(R Z1037 u88 88),(R (R (R Z5291 u63 63) u103 103) u127 127),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u40 Z2031 40),Z6256,(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨Z2840,Z7323,Z2840,Z2840⟩,⟨Z4294,Z7828,Z4294,Z4294⟩⟩⟩,⟨⟨⟨(R u70 Z288 70),Z4666,(R u70 Z288 70),(R u70 Z288 70)⟩,⟨Z1357,(R (R Z5493 u63 63) u127 127),Z1357,Z1357⟩,⟨(R u60 (R u12 Z2262 12) 60),Z6548,(R u60 (R u12 Z2262 12) 60),(R u60 (R u12 Z2262 12) 60)⟩,⟨Z3209,Z7535,Z3209,Z3209⟩⟩,⟨⟨Z558,Z5071,Z558,Z558⟩,⟨(R u93 Z1490 93),(R Z5681 u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2505 49),Z7088,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3644,(R Z7645 u88 88),Z3644,Z3644⟩⟩,⟨⟨Z907,Z5204,Z907,Z907⟩,⟨Z1733,Z6106,Z1733,Z1733⟩,⟨Z2661,(R Z7229 u88 88),Z2661,Z2661⟩,⟨Z4132,Z7734,Z4132,Z4132⟩⟩,⟨⟨(R u70 Z1131 70),Z5321,(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨(R u40 Z2054 40),(R Z6356 u88 88),(R u40 Z2054 40),(R u40 Z2054 40)⟩,⟨(R (R Z2890 u88 88) u104 104),Z7346,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩,⟨Z4362,(R Z7851 u64 64),Z4362,Z4362⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4450,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1205,Z5364,Z1205,Z1205⟩,⟨Z2166,Z6424,Z2166,Z2166⟩,⟨(R Z2995 u124 124),(R Z7382 u64 64),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z343,Z4757,Z343,Z343⟩,⟨Z1402,(R (R (R Z5550 u63 63) u100 100) u127 127),Z1402,Z1402⟩,⟨(R u109 Z2322 109),Z6634,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3465,(R Z7575 u88 88),Z3465,Z3465⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5120,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1527 93),Z5748,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2526 49),Z7128,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3773,(R Z7675 u88 88),Z3773,Z3773⟩⟩,⟨⟨Z972,(R (R Z5246 u63 63) u127 127),Z972,Z972⟩,⟨(R Z1817 u103 103),Z6164,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2757,Z7263,Z2757,Z2757⟩,⟨Z4172,(R Z7765 u64 64),Z4172,Z4172⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4546,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u93 Z1281 93),(R (R Z5411 u63 63) u127 127),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2212,(R Z6460 u88 88),Z2212,Z2212⟩,⟨(R u60 Z3055 60),Z7492,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R u65 Z447 65),Z4836,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u12 Z1425 12),Z5601,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u109 Z2357 109),Z6684,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3546,(R Z7596 u64 64),Z3546,Z3546⟩⟩,⟨⟨(R u16 Z779 16),(R Z5157 u103 103),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨(R u93 Z1581 93),(R Z5791 u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2574,(R Z7157 u64 64),Z2574,Z2574⟩,⟨Z3866,Z7693,Z3866,Z3866⟩⟩,⟨⟨Z1002,(R (R Z5267 u63 63) u127 127),Z1002,Z1002⟩,⟨(R Z1949 u6 6),Z6224,(R Z1949 u6 6),(R Z1949 u6 6)⟩,⟨Z2787,(R Z7308 u88 88),Z2787,Z2787⟩,⟨Z4228,(R Z7790 u64 64),Z4228,Z4228⟩⟩⟩,⟨⟨⟨Z194,(R Z4591 u103 103),Z194,Z194⟩,⟨Z1336,Z5460,Z1336,Z1336⟩,⟨Z2241,Z6520,Z2241,Z2241⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7513,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R (R Z511 u66 66) u76 76),(R (R Z4903 u63 63) u127 127),(R (R Z511 u66 66) u76 76),(R (R Z511 u66 66) u76 76)⟩,⟨(R (R Z1464 u76 76) u124 124),(R (R Z5649 u63 63) u127 127),(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨(R u109 Z2421 109),Z7054,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3613,(R Z7631 u64 64),Z3613,Z3613⟩⟩,⟨⟨(R u16 Z797 16),(R (R Z5186 u63 63) u127 127),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R (R Z1658 u80 80) u88 88),Z5843,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2612 113),Z7206,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z4006,Z7719,Z4006,Z4006⟩⟩,⟨⟨(R u93 Z1076 93),(R (R Z5302 u63 63) u127 127),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u40 Z2035 40),Z6270,(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨(R u40 Z2846 40),(R Z7332 u88 88),(R u40 Z2846 40),(R u40 Z2846 40)⟩,⟨Z4314,Z7833,Z4314,Z4314⟩⟩⟩,⟨⟨⟨(R u70 (R Z295 u66 66) 70),(R (R Z4692 u63 63) u127 127),(R u70 (R Z295 u66 66) 70),(R u70 (R Z295 u66 66) 70)⟩,⟨Z1368,(R (R Z5508 u63 63) u127 127),Z1368,Z1368⟩,⟨(R (R (R Z2292 u76 76) u100 100) u124 124),Z6556,(R (R (R Z2292 u76 76) u100 100) u124 124),(R (R (R Z2292 u76 76) u100 100) u124 124)⟩,⟨Z3310,Z7546,Z3310,Z3310⟩⟩,⟨⟨(R Z562 u76 76),Z5077,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1494 93),(R (R Z5697 u63 63) u127 127),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2509 113),Z7092,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3675,(R Z7649 u88 88),Z3675,Z3675⟩⟩,⟨⟨(R Z930 u66 66),Z5211,(R Z930 u66 66),(R Z930 u66 66)⟩,⟨Z1755,Z6118,Z1755,Z1755⟩,⟨(R Z2677 u100 100),(R Z7236 u88 88),(R Z2677 u100 100),(R Z2677 u100 100)⟩,⟨Z4140,Z7738,Z4140,Z4140⟩⟩,⟨⟨Z1154,Z5328,Z1154,Z1154⟩,⟨(R u45 Z2084 45),Z6366,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2921 113),(R Z7352 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z4378⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),(R (R Z4467 u63 63) u127 127),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨Z1210,Z5371,Z1210,Z1210⟩,⟨Z2178,Z6434,Z2178,Z2178⟩,⟨Z2999,Z7386,Z2999,Z2999⟩⟩,⟨⟨(R Z351 u103 103),(R (R Z4767 u63 63) u127 127),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1409,(R Z5561 u103 103),Z1409,Z1409⟩,⟨(R u109 Z2326 109),(R Z6652 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3495,Z7579,Z3495,Z3495⟩⟩,⟨⟨(R Z696 u6 6),Z5132,(R Z696 u6 6),(R Z696 u6 6)⟩,⟨(R u93 Z1531 93),(R (R (R Z5760 u63 63) u100 100) u127 127),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2531 49),Z7133,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3811,(R Z7679 u88 88),Z3811,Z3811⟩⟩,⟨⟨Z984,(R Z5250 u103 103),Z984,Z984⟩,⟨(R u40 Z1823 40),Z6178,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨Z2773,Z7278,Z2773,Z2773⟩,⟨Z4182,Z7777,Z4182,Z4182⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4554 u100 100),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1293 93),(R Z5423 u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2220,(R Z6476 u88 88),Z2220,Z2220⟩,⟨(R u60 Z3062 60),(R Z7500 u64 64),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u12 Z472 12),Z4854,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u60 (R u12 Z1429 12) 60),(R Z5615 u100 100),(R u60 (R u12 Z1429 12) 60),(R u60 (R u12 Z1429 12) 60)⟩,⟨(R u109 Z2361 109),(R Z6700 u64 64),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3566,Z7601,Z3566,Z3566⟩⟩,⟨⟨(R u16 (R u12 Z783 12) 16),(R Z5166 u103 103),(R u16 (R u12 Z783 12) 16),(R u16 (R u12 Z783 12) 16)⟩,⟨(R u93 Z1593 93),Z5809,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2578 49),Z7165,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3875,Z7698,Z3875,Z3875⟩⟩,⟨⟨(R u68 Z1018 68),Z5278,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨Z1967,Z6242,Z1967,Z1967⟩,⟨Z2817,Z7313,Z2817,Z2817⟩,⟨Z4247,(R Z7796 u64 64),Z4247,Z4247⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4616,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1345,(R (R (R Z5472 u63 63) u100 100) u127 127),Z1345,Z1345⟩,⟨(R u12 Z2249 12),Z6528,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R Z3181 u64 64),Z7519,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u12 Z522 12),Z5060,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1477 29),Z5658,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2473,Z7063,Z2473,Z2473⟩,⟨Z3617,(R Z7636 u88 88),Z3617,Z3617⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5193,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5849 u63 63) u127 127),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2616 113),(R Z7214 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z4042,Z7723,Z4042,Z4042⟩⟩,⟨⟨Z1091,(R (R Z5309 u63 63) u127 127),Z1091,Z1091⟩,⟨(R u40 Z2040 40),Z6278,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨Z2853,(R Z7337 u88 88),Z2853,Z2853⟩,⟨Z4326,Z7840,Z4326,Z4326⟩⟩⟩,⟨⟨⟨Z308,(R (R Z4707 u63 63) u127 127),Z308,Z308⟩,⟨Z1380,(R Z5524 u103 103),Z1380,Z1380⟩,⟨(R u45 Z2307 45),Z6574,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R Z3314 u127 127),Z7552,(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩,⟨⟨(R u12 Z568 12),Z5083,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u93 Z1498 93),(R (R (R Z5716 u63 63) u100 100) u127 127),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2513 113),Z7098,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3696,(R Z7655 u88 88),Z3696,Z3696⟩⟩,⟨⟨(R Z934 u66 66),Z5218,(R Z934 u66 66),(R Z934 u66 66)⟩,⟨(R (R Z1762 u66 66) u100 100),Z6128,(R (R Z1762 u66 66) u100 100),(R (R Z1762 u66 66) u100 100)⟩,⟨(R u49 Z2682 49),Z7243,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z4148,Z7749,Z4148,Z4148⟩⟩,⟨⟨Z1172,Z5335,Z1172,Z1172⟩,⟨(R u109 Z2121 109),Z6380,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2942,Z7359,Z2942,Z2942⟩,Z4402⟩⟩⟩,⟨⟨⟨⟨Z88,(R (R Z4512 u63 63) u127 127),Z88,Z88⟩,⟨Z1216,Z5388,Z1216,Z1216⟩,⟨Z2185,Z6444,Z2185,Z2185⟩,⟨Z3045,Z7393,Z3045,Z3045⟩⟩,⟨⟨(R u40 (R u16 Z362 16) 40),Z4779,(R u40 (R u16 Z362 16) 40),(R u40 (R u16 Z362 16) 40)⟩,⟨Z1413,Z5573,Z1413,Z1413⟩,⟨(R u45 Z2332 45),Z6664,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3501,Z7585,Z3501,Z3501⟩⟩,⟨⟨(R u16 Z729 16),Z5141,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u93 Z1535 93),(R (R (R (R Z5767 u63 63) u100 100) u103 103) u127 127),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2551 113),Z7139,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3825,(R (R Z7684 u64 64) u88 88),Z3825,Z3825⟩⟩,⟨⟨Z989,(R (R Z5257 u63 63) u127 127),Z989,Z989⟩,⟨(R u40 Z1830 40),(R Z6188 u88 88),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨Z2778,(R Z7282 u64 64),Z2778,Z2778⟩,⟨(R (R Z4188 u63 63) u127 127),Z7782,(R (R Z4188 u63 63) u127 127),(R (R Z4188 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4562 u100 100),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1321,Z5432,Z1321,Z1321⟩,⟨Z2225,(R Z6482 u88 88),Z2225,Z2225⟩,⟨(R u60 Z3072 60),(R Z7505 u88 88),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z491,(R (R Z4875 u63 63) u127 127),Z491,Z491⟩,⟨(R u60 (R u12 Z1433 12) 60),(R (R Z5624 u63 63) u127 127),(R u60 (R u12 Z1433 12) 60),(R u60 (R u12 Z1433 12) 60)⟩,⟨(R u109 Z2365 109),(R Z6712 u64 64),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3574,Z7614,Z3574,Z3574⟩⟩,⟨⟨(R u16 Z787 16),Z5173,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R Z1628 u64 64),(R Z5819 u103 103),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2588 49),(R Z7176 u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3879,Z7702,Z3879,Z3879⟩⟩,⟨⟨(R u68 Z1029 68),(R (R Z5284 u63 63) u127 127),(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R u40 Z1983 40),(R Z6248 u88 88),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R Z2836 u103 103),Z7317,(R Z2836 u103 103),(R Z2836 u103 103)⟩,⟨Z4254,Z7821,Z4254,Z4254⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R (R Z4647 u63 63) u103 103) u127 127),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1353,(R Z5483 u103 103),Z1353,Z1353⟩,⟨(R u60 Z2256 60),Z6536,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3199,(R Z7530 u64 64),Z3199,Z3199⟩⟩,⟨⟨Z554,Z5066,Z554,Z554⟩,⟨(R u93 Z1486 93),(R Z5666 u100 100),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z7083 u88 88),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3633,(R Z7640 u88 88),Z3633,Z3633⟩⟩,⟨⟨Z900,(R Z5198 u100 100),Z900,Z900⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5864,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u60 Z2645 60),Z7223,(R u60 Z2645 60),(R u60 Z2645 60)⟩,⟨Z4124,(R Z7729 u64 64),Z4124,Z4124⟩⟩,⟨⟨Z1108,Z5315,Z1108,Z1108⟩,⟨(R u40 Z2046 40),(R Z6292 u64 64),(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨Z2868,(R Z7341 u88 88),Z2868,Z2868⟩,⟨Z4350,Z7844,Z4350,Z4350⟩⟩⟩,⟨⟨⟨Z323,(R (R Z4718 u63 63) u127 127),Z323,Z323⟩,⟨Z1385,(R Z5532 u100 100),Z1385,Z1385⟩,⟨(R u109 Z2314 109),Z6582,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3333,(R Z7563 u64 64),Z3333,Z3333⟩⟩,⟨⟨(R u16 (R u12 Z577 12) 16),Z5098,(R u16 (R u12 Z577 12) 16),(R u16 (R u12 Z577 12) 16)⟩,⟨(R u29 Z1502 29),(R Z5726 u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2517 113),(R Z7108 u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3715,(R (R Z7659 u64 64) u88 88),Z3715,Z3715⟩⟩,⟨⟨Z958,(R Z5227 u103 103),Z958,Z958⟩,⟨Z1788,Z6136,Z1788,Z1788⟩,⟨(R u113 Z2719 113),Z7251,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z4156,(R Z7753 u64 64),Z4156,Z4156⟩⟩,⟨⟨(R Z1195 u88 88),Z5347,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2151,Z6392,Z2151,Z2151⟩,⟨(R u60 Z2962 60),Z7364,(R u60 Z2962 60),(R u60 Z2962 60)⟩,(R (R Z4419 u63 63) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26701 ok26701)
