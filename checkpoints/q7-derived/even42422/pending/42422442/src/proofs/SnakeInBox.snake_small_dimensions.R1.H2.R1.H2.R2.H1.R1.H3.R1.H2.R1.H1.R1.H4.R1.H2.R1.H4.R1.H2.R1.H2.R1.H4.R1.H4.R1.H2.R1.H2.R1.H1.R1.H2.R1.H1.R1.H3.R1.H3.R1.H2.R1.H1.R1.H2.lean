import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s31799 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293509) (lf 57349) (lf 57349)) (node (lf 100617059377319) (lf 12885590080) (lf 100617059377319) (lf 100617059377319)) (node (lf 140750441922744) (lf 1130537656284774412) (lf 140750441922744) (lf 140750441922744)) (node (lf 132506789388489) (lf 140747555078166) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1188989885655097348) (lf 3441023) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 61026184060943) (lf 8855220865286147522584) (lf 61026184060943) (lf 61026184060943)) (node (lf 100344827939109294114947084) (lf 138002668585008) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 131407344877742) (lf 9076545771971115532324) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 10268876947) (lf 900814488306475052) (lf 10268876947) (lf 10268876947)) (node (lf 9002857885867424645268) (lf 98967321477172) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 794711) (lf 9076473698983914684424) (lf 794711) (lf 794711)) (node (lf 135805928128694) (lf 1108016358136594480) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 101715094462613) (lf 10603839518) (lf 101715094462613) (lf 101715094462613)) (node (lf 516139) (lf 864791189650931766) (lf 516139) (lf 516139)) (node (lf 843877) (lf 140747018076174) (lf 843877) (lf 843877)) (lf 3162383))) (node (node (node (lf 1204363) (lf 3359067) (lf 1204363) (lf 1204363)) (node (lf 128104447402121) (lf 131955086458956) (lf 128104447402121) (lf 128104447402121)) (node (lf 1026932878649892996) (lf 1130533258775068692) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 16040943819) (lf 1153056754604359702) (lf 16040943819) (lf 16040943819))) (node (node (lf 9597722763) (lf 12886237248) (lf 9597722763) (lf 9597722763)) (node (lf 35737416622125) (lf 7896071238244798824472) (lf 35737416622125) (lf 35737416622125)) (node (lf 61028331806735) (lf 140754334187576) (lf 61028331806735) (lf 61028331806735)) (node (lf 141303419363565) (lf 9076680879959936892964) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 84022336846697872777953286) (lf 918833290969448500) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 101717107957927) (lf 138549740404820) (lf 101717107957927) (lf 101717107957927)) (node (lf 12765570287955020955674) (lf 8707610875103090622472) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 2056435) (lf 9076734940747651481668) (lf 2056435) (lf 2056435))) (node (node (lf 1302559) (lf 15033761888) (lf 1302559) (lf 1302559)) (node (lf 4362575917) (lf 963875879145603136) (lf 4362575917) (lf 4362575917)) (node (lf 1990891) (lf 1107963581577953294) (lf 1990891) (lf 1990891)) (lf 3227941))) (node (node (node (lf 10000343173) (lf 3228009) (lf 10000343173) (lf 10000343173)) (node (lf 15772000427) (lf 138554572243056) (lf 15772000427) (lf 15772000427)) (node (lf 4899512329) (lf 16844718112) (lf 4899512329) (lf 4899512329)) (node (lf 132507057873069) (lf 127550328537120) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 918828891447050372) (lf 16912769148) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 16308953267) (lf 9298122867041077215256) (lf 16308953267) (lf 16308953267)) (node (lf 132506252353741) (lf 1130538761970434152) (lf 132506252353741) (lf 132506252353741)) (node (lf 16443662547) (lf 882796790993518630) (lf 16443662547) (lf 16443662547))) (node (node (lf 118209782145171) (lf 1135012670153392192) (lf 118209782145171) (lf 118209782145171)) (node (lf 1515577) (lf 810743596075876398) (lf 1515577) (lf 1515577)) (node (lf 6241820749) (lf 8707800026287440527368) (lf 6241820749) (lf 6241820749)) (node (lf 210014640521278) (lf 9076861061328427384936) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 53330676293657) (lf 100067235512366) (lf 53330676293657) (lf 53330676293657)) (node (lf 4362592311) (lf 138546787287118) (lf 4362592311) (lf 4362592311)) (node (lf 16443580645) (lf 9003083042754686468110) (lf 16443580645) (lf 16443580645)) (lf 3457327))) (node (node (node (lf 9597689991) (lf 3252619) (lf 9597689991) (lf 9597689991)) (node (lf 90673421238057828838834188) (lf 92369177919512) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1044949476249731208) (lf 1130534359360454692) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1957999) (lf 1099005860212703264) (lf 1957999) (lf 1957999))) (node (node (lf 95668115988614) (lf 918823944785068062) (lf 95668115988614) (lf 95668115988614)) (node (lf 134702591025331) (lf 8265042151815214858270) (lf 134702591025331) (lf 134702591025331)) (node (lf 7852433429) (lf 639585917098639368) (lf 7852433429) (lf 7852433429)) (node (lf 139104664576181) (lf 1062957271447273520) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 31338296188951) (lf 109961363914776) (lf 31338296188951) (lf 31338296188951)) (node (lf 106115288719513) (lf 8855401021365870575662) (lf 106115288719513) (lf 106115288719513)) (node (lf 778271) (lf 936825693676109836) (lf 778271) (lf 778271)) (lf 3350935)) (node (node (lf 99517413531813) (lf 117659824472116) (lf 99517413531813) (lf 99517413531813)) (node (lf 864796144030826654) (lf 1130531058946473992) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 7986798631) (lf 1153052356423565332) (lf 7986798631) (lf 7986798631)) (lf 3227961)))) (node (node (node (node (lf 155659) (lf 3457357) (lf 155659) (lf 155659)) (node (lf 127004935774343) (lf 138551351017536) (lf 127004935774343) (lf 127004935774343)) (node (lf 680003) (lf 1130494775464869902) (lf 680003) (lf 680003)) (node (lf 1080992019110461640) (lf 9076680872263355498518) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 92919001325701) (lf 10939990040) (lf 92919001325701) (lf 92919001325701)) (node (lf 91277957943850287122169870) (lf 810731501447970840) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 130305886871749) (lf 138005084799024) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129856946225) (lf 1044925280483147812) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 12147957909) (lf 1080958479508570156) (lf 12147957909) (lf 12147957909)) (node (lf 65424767508519) (lf 900819992307105846) (lf 65424767508519) (lf 65424767508519)) (node (lf 794709) (lf 828737101985218568) (lf 794709) (lf 794709)) (node (lf 7986913385) (lf 140753998102576) (lf 7986913385) (lf 7986913385))) (node (node (lf 84122707067016) (lf 131951999451166) (lf 84122707067016) (lf 84122707067016)) (node (lf 1548467) (lf 8265042165009354391606) (lf 1548467) (lf 1548467)) (node (lf 827427) (lf 7674584203072756809742) (lf 827427) (lf 827427)) (lf 3277077))) (node (node (node (lf 1089541) (lf 3490139) (lf 1089541) (lf 1089541)) (node (lf 128105521160329) (lf 15033172046) (lf 128105521160329) (lf 128105521160329)) (node (lf 14430052487) (lf 1130494776001740822) (lf 14430052487) (lf 14430052487)) (node (lf 1941613) (lf 1044925280483049504) (lf 1941613) (lf 1941613))) (node (node (lf 13624270987) (lf 13690830883) (lf 13624270987) (lf 13624270987)) (node (lf 1369129474381430828) (lf 7896125281440327368728) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 12322920488879339945998) (lf 1130534361507938372) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 141303419363537) (lf 8781587017975575740452) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 84023517546408279781031942) (lf 864791194952532022) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 135802102669463) (lf 8264952087519248678956) (lf 135802102669463) (lf 135802102669463)) (node (lf 2056413) (lf 936823494652854280) (lf 2056413) (lf 2056413)) (node (lf 1711436585663037500) (lf 9003056050843736145988) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 86441664369572614550798358) (lf 98967589650476) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 8389107757) (lf 8855355999663247949896) (lf 8389107757) (lf 8389107757)) (node (lf 1876069) (lf 9002839848374808018958) (lf 1876069) (lf 1876069)) (lf 3162407))) (node (node (node (lf 11074117765) (lf 3195245) (lf 11074117765) (lf 11074117765)) (node (lf 8633859947400709554314) (lf 7084261376612771282968) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729796874249) (lf 138004682096672) (lf 57729796874249) (lf 57729796874249)) (node (lf 132507057823917) (lf 17180262432) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 43433863536651) (lf 92369916723224) (lf 43433863536651) (lf 43433863536651)) (node (lf 31339638579237) (lf 92369580621854) (lf 31339638579237) (lf 31339638579237)) (node (lf 131956429430984) (lf 1130537662727225452) (lf 131956429430984) (lf 131956429430984)) (node (lf 16309182643) (lf 7674728331454972461094) (lf 16309182643) (lf 16309182643))) (node (node (lf 118209782145159) (lf 1135019267223158860) (lf 118209782145159) (lf 118209782145159)) (node (lf 35737953558553) (lf 7379562416274619760686) (lf 35737953558553) (lf 35737953558553)) (node (lf 16980386013) (lf 8781695088973470040072) (lf 16980386013) (lf 16980386013)) (node (lf 141304224686273) (lf 9076897092324469669996) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 1297089473536073752) (lf 11677581358) (lf 1297089473536073752) (lf 1297089473536073752)) (node (lf 4228309039) (lf 1135039055815114836) (lf 4228309039) (lf 4228309039)) (node (lf 15906676933) (lf 828743699054985236) (lf 15906676933) (lf 15906676933)) (lf 3211569))) (node (node (node (lf 10134610055) (lf 3187075) (lf 10134610055) (lf 10134610055)) (node (lf 130303739076749) (lf 7084324427007554584600) (lf 130303739076749) (lf 130303739076749)) (node (lf 13758980235) (lf 137999849750566) (lf 13758980235) (lf 13758980235)) (node (lf 7584210991) (lf 1108015258624950304) (lf 7584210991) (lf 7584210991))) (node (node (lf 3422740499) (lf 1134996726899245086) (lf 3422740499) (lf 3422740499)) (node (lf 103916265447573) (lf 783720904437121068) (lf 103916265447573) (lf 103916265447573)) (node (lf 12618104422856248672278) (lf 5534689829625983565832) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 138554908754100) (lf 140750642249776) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 3825410071) (lf 117657945423896) (lf 3825410071) (lf 3825410071)) (node (lf 101716973658265) (lf 864790090139303988) (lf 101716973658265) (lf 101716973658265)) (node (lf 1843297) (lf 1153055654421626892) (lf 1843297) (lf 1843297)) (lf 3514795)) (node (node (lf 125906229502117) (lf 105565330604086) (lf 125906229502117) (lf 125906229502117)) (node (lf 35737953509409) (lf 1130538755527983112) (lf 35737953509409) (lf 35737953509409)) (node (lf 15638257831) (lf 1107967979624333334) (lf 15638257831) (lf 15638257831)) (lf 3506491)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539279) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8486285992611741450374) (lf 117661166649416) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 97926090784102505085681668) (lf 1130531059349127182) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1080992019110232232) (lf 1153035863883120662) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 900803497552822404) (lf 11544059948) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 131404458746023) (lf 819738700300075032) (lf 131404458746023) (lf 131404458746023)) (node (lf 130306155323533) (lf 1130511270958104632) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129722695761) (lf 1107975676205858852) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1237015) (lf 864786796906020910) (lf 1237015) (lf 1237015)) (node (lf 65424633258007) (lf 918844286421270600) (lf 65424633258007) (lf 65424633258007)) (node (lf 696345) (lf 140746615422984) (lf 696345) (lf 696345)) (node (lf 7986815033) (lf 9076843020541638803512) (lf 7986815033) (lf 7986815033))) (node (node (lf 253979) (lf 12080971828) (lf 253979) (lf 253979)) (node (lf 1564843) (lf 7527172407557188288576) (lf 1564843) (lf 1564843)) (node (lf 106994141370981130044981282) (lf 9076536752677232869390) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3408159))) (node (node (node (lf 4630585349) (lf 3490145) (lf 4630585349) (lf 4630585349)) (node (lf 8560118005452542083208) (lf 15033172052) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 15436677254) (lf 1130517865746268182) (lf 15436677254) (lf 15436677254)) (node (lf 68727060930605) (lf 91262686642208) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1206988890263601156) (lf 639043) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 1369155863667154988) (lf 1080947480969461784) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 62127843434573) (lf 1130531063778312272) (lf 62127843434573) (lf 62127843434573)) (node (lf 141303419314385) (lf 8781695104366632828964) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 87421443301511) (lf 1080963977066709046) (lf 87421443301511) (lf 87421443301511)) (node (lf 135802505322663) (lf 7527172396562072010796) (lf 135802505322663) (lf 135802505322663)) (node (lf 1728715) (lf 1098953083654111240) (lf 1728715) (lf 1728715)) (node (lf 141304224719085) (lf 9076861041537218084932) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 104464276177038) (lf 112161729380396) (lf 104464276177038) (lf 104464276177038)) (node (lf 16980123837) (lf 1008916274136907848) (lf 16980123837) (lf 16980123837)) (node (lf 7047258149) (lf 9002893891570336563214) (lf 7047258149) (lf 7047258149)) (lf 3309863))) (node (node (node (lf 13221798021) (lf 3285391) (lf 13221798021) (lf 13221798021)) (node (lf 33538393350181) (lf 7895918115857467949080) (lf 33538393350181) (lf 33538393350181)) (node (lf 13490495625) (lf 1130494776941264932) (lf 13490495625) (lf 13490495625)) (node (lf 139104127590573) (lf 1107986671322202144) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 9961593105864873598986) (lf 864780748853870616) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 64325255864357) (lf 783713201815928862) (lf 64325255864357) (lf 64325255864357)) (node (lf 16309215443) (lf 1130537662861443182) (lf 16309215443) (lf 16309215443)) (node (lf 7852679253) (lf 9076861025044543668262) (lf 7852679253) (lf 7852679253))) (node (node (lf 7896026202252887867526) (lf 1135039058432458864) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4362543157) (lf 900815588623450158) (lf 4362543157) (lf 4362543157)) (node (lf 2072797) (lf 9003074032256896827400) (lf 2072797) (lf 2072797)) (node (lf 141304157569216) (lf 1153056760509939822) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 1351843) (lf 131953073193006) (lf 1351843) (lf 1351843)) (node (lf 516143) (lf 1130484879457419272) (lf 516143) (lf 516143)) (node (lf 15369543845) (lf 7674584206371291693076) (lf 15369543845) (lf 15369543845)) (lf 3195187))) (node (node (node (lf 1237127) (lf 3416479) (lf 1237127) (lf 1237127)) (node (lf 1062952877763674252) (lf 7895981166252251250712) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 44535388921925) (lf 1130531060959739942) (lf 44535388921925) (lf 44535388921925)) (node (lf 110620845065368920025317422) (lf 140753461166112) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 14161191059) (lf 100066833752118) (lf 14161191059) (lf 14161191059)) (node (lf 103915996881045) (lf 1080958479844114476) (lf 103915996881045) (lf 103915996881045)) (node (lf 16577716439) (lf 8707529810309797806088) (lf 16577716439) (lf 16577716439)) (node (lf 2023543) (lf 1107999865461932080) (lf 2023543) (lf 2023543))) (node (node (lf 31337759285257) (lf 11275583518) (lf 31337759285257) (lf 31337759285257)) (node (lf 864792845495992472) (lf 900818887158333492) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 141302345490641) (lf 1153003977508569102) (lf 141302345490641) (lf 141302345490641)) (lf 3211529)) (node (node (lf 8412490009117514285188) (lf 12214501430) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 11806208975238511067168) (lf 1130494775330652172) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 2023655) (lf 7231862349700968775702) (lf 2023655) (lf 2023655)) (lf 3408193)))) (node (node (node (node (lf 1335429) (lf 3424599) (lf 1335429) (lf 1335429)) (node (lf 92919941079177) (lf 13690847308) (lf 92919941079177) (lf 92919941079177)) (node (lf 125907840344261) (lf 1130494775867523092) (lf 125907840344261) (lf 125907840344261)) (node (lf 13355938164705535279146) (lf 9076861016248450646038) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 900812294652502148) (lf 12080930868) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1071952929991475342) (lf 7379562404179991855128) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 8117504253868195217548) (lf 1130534360702631992) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13577312605488510992464) (lf 7674728330355460833316) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 47832447000599) (lf 1080959579020197934) (lf 47832447000599) (lf 47832447000599)) (node (lf 93696104730989123407855638) (lf 1008918477992099916) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12691792315561036808216) (lf 8707601867903835865096) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 958521) (lf 1153055657374416952) (lf 958521) (lf 958521))) (node (node (lf 14765162636) (lf 13691584588) (lf 14765162636) (lf 14765162636)) (node (lf 2056363) (lf 8855337980866691924032) (lf 2056363) (lf 2056363)) (node (lf 1876131) (lf 882783596853985294) (lf 1876131) (lf 1876131)) (lf 3211553))) (node (node (node (lf 2483200005) (lf 3309923) (lf 2483200005) (lf 2483200005)) (node (lf 3154485291) (lf 131955757547606) (lf 3154485291) (lf 3154485291)) (node (lf 5436416069) (lf 1130537656955863062) (lf 5436416069) (lf 5436416069)) (node (lf 110016824881924623630630956) (lf 1098969576328445984) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 13758472331) (lf 15033720928) (lf 13758472331) (lf 13758472331)) (node (lf 12282405043) (lf 1080947480969510936) (lf 12282405043) (lf 12282405043)) (node (lf 12396716473473078771784) (lf 1130538760359821392) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 1153054011597586640) (lf 9076870031144286797860) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 118207768879239) (lf 105564055699520) (lf 118207768879239) (lf 118207768879239)) (node (lf 9076653869361651925142) (lf 8855337969871575646252) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810525) (lf 8707745983091911983112) (lf 1810525) (lf 1810525)) (node (lf 9445872513900345000124) (lf 1153049061915164752) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 999903581552427150) (lf 123156845821996) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1548461) (lf 1080976068271784012) (lf 1548461) (lf 1548461)) (node (lf 7852564549) (lf 9003056021156922195982) (lf 7852564549) (lf 7852564549)) (lf 3440941))) (node (node (node (lf 2617319431) (lf 3457393) (lf 2617319431) (lf 2617319431)) (node (lf 59926672416781) (lf 810740302104395800) (lf 59926672416781) (lf 59926672416781)) (node (lf 128107132035269) (lf 936838887815544859) (lf 128107132035269) (lf 128107132035269)) (node (lf 8855504637150434525356) (lf 1098986069003108384) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 783713206178758790) (lf 783715955963707422) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 93091568025198314593337364) (lf 864777995511398430) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5704933445) (lf 140754334679156) (lf 5704933445) (lf 5704933445)) (node (lf 8389566517) (lf 1044936275599491120) (lf 8389566517) (lf 8389566517))) (node (node (lf 13745439023113) (lf 95667712540696) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115288719541) (lf 8855355985369596788782) (lf 106115288719541) (lf 106115288719541)) (node (lf 778327) (lf 1107962482066194444) (lf 778327) (lf 778327)) (lf 3187075)) (node (node (lf 1351717) (lf 109963242962996) (lf 1351717) (lf 1351717)) (node (lf 12953575583) (lf 137997836484616) (lf 12953575583) (lf 12953575583)) (node (lf 7986815079) (lf 1153022669609173012) (lf 7986815079) (lf 7986815079)) (lf 3522869))) (node (node (node (lf 9740205143286557491204) (lf 3539325) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 26941189349415) (lf 7084333434206809341976) (lf 26941189349415) (lf 26941189349415)) (node (lf 59928820162573) (lf 1130538757541249062) (lf 59928820162573) (lf 59928820162573)) (node (lf 1080995317913796782) (lf 747687701318516772) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1220629) (lf 783720904101576748) (lf 1220629) (lf 1220629)) (node (lf 9002857885867424759972) (lf 1080959579355742254) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6510272597) (lf 6789077433839769534472) (lf 6510272597) (lf 6510272597)) (node (lf 7986667575) (lf 1071986461069115440) (lf 7986667575) (lf 7986667575))) (node (node (lf 2214797321) (lf 100066161770526) (lf 2214797321) (lf 2214797321)) (node (lf 516157) (lf 9298059832039456702516) (lf 516157) (lf 516157)) (node (lf 140752589668572) (lf 882783596853854222) (lf 140752589668572) (lf 140752589668572)) (lf 3326217)) (node (node (lf 10846928735012479320070) (lf 138550679928886) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 106115624304824) (lf 1130517865075179532) (lf 106115624304824) (lf 106115624304824)) (node (lf 7584161865) (lf 9076545764274534137878) (lf 7584161865) (lf 7584161865)) (lf 3547567))))) (node (node (node (node (node (lf 155653) (lf 3342661) (lf 155653) (lf 155653)) (node (lf 96218610196615) (lf 117660629778496) (lf 96218610196615) (lf 96218610196615)) (node (lf 140750441906360) (lf 1130538755796418572) (lf 140750441906360) (lf 140750441906360)) (node (lf 132506789388457) (lf 9002839852772854530070) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 92919001325703) (lf 3473791) (lf 92919001325703) (lf 92919001325703)) (node (lf 61026049810471) (lf 6715425574329711493144) (lf 61026049810471) (lf 61026049810471)) (node (lf 114912724082885) (lf 138004279394352) (lf 114912724082885) (lf 114912724082885)) (node (lf 1974385) (lf 828752495148138532) (lf 1974385) (lf 1974385))) (node (node (lf 99516071190675) (lf 918828892922937388) (lf 99516071190675) (lf 99516071190675)) (node (lf 1499191) (lf 1008905283852566580) (lf 1499191) (lf 1499191)) (node (lf 712777) (lf 1153003977105915912) (lf 712777) (lf 712777)) (node (lf 1112522164304265398) (lf 140753461166128) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 101715094462601) (lf 10603888670) (lf 101715094462601) (lf 101715094462601)) (node (lf 417835) (lf 7527172402059630149686) (lf 417835) (lf 417835)) (node (lf 876645) (lf 6125057700878335901710) (lf 876645) (lf 876645)) (lf 3244303))) (node (node (node (lf 1335435) (lf 3391835) (lf 1335435) (lf 1335435)) (node (lf 101716168319113) (lf 138552156323916) (lf 101716168319113) (lf 101716168319113)) (node (lf 125357748953220) (lf 1130534358286712852) (lf 125357748953220) (lf 125357748953220)) (node (lf 16040943787) (lf 90163174998048) (lf 16040943787) (lf 16040943787))) (node (node (lf 11476770955) (lf 12885450816) (lf 11476770955) (lf 11476770955)) (node (lf 62125695688749) (lf 8855301930079440338968) (lf 62125695688749) (lf 62125695688749)) (node (lf 12322920488879407095882) (lf 1130517868833275972) (lf 12322920488879407095882) (lf 12322920488879407095882)) (node (lf 132507192107217) (lf 1153029267752779812) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 84023517438318590189256710) (lf 1008905283517022260) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 105015777091751) (lf 1135030262674980960) (lf 105015777091751) (lf 105015777091751)) (node (lf 1827037) (lf 9002758780282980319240) (lf 1827037) (lf 1827037)) (node (lf 2056427) (lf 1153035866970128452) (lf 2056427) (lf 2056427))) (node (node (lf 18144022421519) (lf 16107503728) (lf 18144022421519) (lf 18144022421519)) (node (lf 8389140541) (lf 1135012667535818816) (lf 8389140541) (lf 8389140541)) (node (lf 1925283) (lf 140747018207246) (lf 1925283) (lf 1925283)) (lf 3260709))) (node (node (node (lf 11074084997) (lf 3309929) (lf 11074084997) (lf 11074084997)) (node (lf 11745452171) (lf 756691609017630744) (lf 11745452171) (lf 11745452171)) (node (lf 57729259970569) (lf 138001057775648) (lf 57729259970569) (lf 57729259970569)) (node (lf 139104127639725) (lf 130849266073632) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1171471) (lf 16912449603) (lf 1171471) (lf 1171471)) (node (lf 16308920467) (lf 8855446045267516456984) (lf 16308920467) (lf 16308920467)) (node (lf 132506252353737) (lf 140754334580840) (lf 132506252353737) (lf 132506252353737)) (node (lf 16443662515) (lf 936839987327270950) (lf 16443662515) (lf 16443662515))) (node (node (lf 100615985488007) (lf 1080973872671359048) (lf 100615985488007) (lf 100615985488007)) (node (lf 35737953558581) (lf 7084369475098456277038) (lf 35737953558581) (lf 35737953558581)) (node (lf 8389369941) (lf 9002947931467330224136) (lf 8389369941) (lf 8389369941)) (node (lf 210014103650366) (lf 9076897090125446414440) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 1297071879269629976) (lf 105564793733166) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 4362592303) (lf 1080981565829988430) (lf 4362592303) (lf 4362592303)) (node (lf 15638241477) (lf 1153052356020912142) (lf 15638241477) (lf 15638241477)) (lf 3506479))) (node (node (node (lf 10134560903) (lf 3375481) (lf 10134560903) (lf 10134560903)) (node (lf 95119232770189) (lf 92369177968664) (lf 95119232770189) (lf 95119232770189)) (node (lf 5302231115) (lf 1130537657895387172) (lf 5302231115) (lf 5302231115)) (node (lf 7584211051) (lf 1108013059601661984) (lf 7584211051) (lf 7584211051))) (node (node (lf 783713206178758790) (lf 89620801503262) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 99517816152213) (lf 9298077834343338311710) (lf 99517816152213) (lf 99517816152213)) (node (lf 102762974726246480931749908) (lf 7231763262812585050120) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 139104664461493) (lf 1071964470836232240) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 2214797335) (lf 112160387203096) (lf 2214797335) (lf 2214797335)) (node (lf 101717107875993) (lf 7084369478396991160372) (lf 101717107875993) (lf 101717107875993)) (node (lf 15101321431) (lf 140746883989516) (lf 15101321431) (lf 15101321431)) (lf 3416479)) (node (node (lf 95119098552453) (lf 123157382692916) (lf 95119098552453) (lf 95119098552453)) (node (lf 1581121) (lf 1130533257969762312) (lf 1581121) (lf 1581121)) (node (lf 16040927463) (lf 82466593570838) (lf 16040927463) (lf 16040927463)) (lf 3277113)))) (node (node (node (node (lf 286731) (lf 3490125) (lf 286731) (lf 286731)) (node (lf 100617059360903) (lf 112163608428616) (lf 100617059360903) (lf 100617059360903)) (node (lf 1613893) (lf 137998239137806) (lf 1613893) (lf 1613893)) (node (lf 1080992019110461608) (lf 1153029266813255702) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 110511187370117) (lf 10940039198) (lf 110511187370117) (lf 110511187370117)) (node (lf 96218744414351) (lf 8855247886883911794712) (lf 96218744414351) (lf 96218744414351)) (node (lf 130305886871693) (lf 135247849455643) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129856913489) (lf 1062939679261065252) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 99516071190661) (lf 1135001675037114412) (lf 99516071190661) (lf 99516071190661)) (node (lf 65424767508503) (lf 963870387090407478) (lf 65424767508503) (lf 65424767508503)) (node (lf 6510256153) (lf 1071931485487104008) (lf 6510256153) (lf 6510256153)) (node (lf 974965) (lf 8560226100085774745656) (lf 974965) (lf 974965))) (node (node (lf 101165338640532) (lf 138549069316126) (lf 101165338640532) (lf 101165338640532)) (node (lf 1548459) (lf 8855337975369133785142) (lf 1548459) (lf 1548459)) (node (lf 876647) (lf 8560027918612425900046) (lf 876647) (lf 876647)) (lf 3162391))) (node (node (node (lf 872488965) (lf 3539291) (lf 872488965) (lf 872488965)) (node (lf 828755251310133384) (lf 16107044942) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 15503794311) (lf 137998776008726) (lf 15503794311) (lf 15503794311)) (node (lf 68726792478797) (lf 1098968476816801824) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 13624500363) (lf 13691543628) (lf 13624500363) (lf 13624500363)) (node (lf 11216124835161333678124) (lf 8265060162915189489688) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1712209) (lf 1130537660042870852) (lf 1712209) (lf 1712209)) (node (lf 141303419347177) (lf 9002947946860493013028) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 87421443301523) (lf 900819985864613942) (lf 87421443301523) (lf 87421443301523)) (node (lf 100617327796375) (lf 9297969755648862617644) (lf 100617327796375) (lf 100617327796375)) (node (lf 1827027) (lf 1044909887320358920) (lf 1827027) (lf 1827027)) (node (lf 1711436585662906428) (lf 1153049061109858372) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 86441664369572614550798350) (lf 100067101294636) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 12953559221) (lf 9298077857433082495048) (lf 12953559221) (lf 12953559221)) (node (lf 7315726437) (lf 9076626824669780443150) (lf 7315726437) (lf 7315726437)) (lf 3211559))) (node (node (node (lf 13221601413) (lf 3244397) (lf 13221601413) (lf 13221601413)) (node (lf 1417261) (lf 7526983234382605828120) (lf 1417261) (lf 1417261)) (node (lf 7047028745) (lf 138005084799008) (lf 7047028745) (lf 7047028745)) (node (lf 139104396091597) (lf 1044936275599491104) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 43433863667727) (lf 92369177829400) (lf 43433863667727) (lf 43433863667727)) (node (lf 29140480991253) (lf 1134999475678314526) (lf 29140480991253) (lf 29140480991253)) (node (lf 1080987069898653896) (lf 1108015258624950299) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 9224480056519836713138) (lf 8707745999584586399782) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 6715326495144419672198) (lf 138549404860494) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4362543159) (lf 8265006131814288850990) (lf 4362543159) (lf 4362543159)) (node (lf 1843421) (lf 9003056017858387312648) (lf 1843421) (lf 1843421)) (node (lf 141304224555201) (lf 1153055660864077932) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 303139) (lf 11677630510) (lf 303139) (lf 303139)) (node (lf 4228309023) (lf 16844718107) (lf 4228309023) (lf 4228309023)) (node (lf 15906676901) (lf 1107966880112705556) (lf 15906676901) (lf 15906676901)) (lf 3244337))) (node (node (node (lf 11208351879) (lf 3219847) (lf 11208351879) (lf 11208351879)) (node (lf 846771849111306380) (lf 7379472332187444281368) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 15772246155) (lf 1130504672680280102) (lf 15772246155) (lf 15772246155)) (node (lf 62129856700463) (lf 140753326932000) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 5570224147) (lf 94569275613228) (lf 5570224147) (lf 5570224147)) (node (lf 101716973625493) (lf 810742502201393196) (lf 101716973625493) (lf 101716973625493)) (node (lf 16577650899) (lf 666607513789169672) (lf 16577650899) (lf 16577650899)) (node (lf 134706416615604) (lf 1062963868517138480) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 18143619751945) (lf 123155503644696) (lf 18143619751945) (lf 18143619751945)) (node (lf 106115288604825) (lf 9298023803242437673012) (lf 106115288604825) (lf 106115288604825)) (node (lf 6510338129) (lf 6051198666989325418510) (lf 6510338129) (lf 6510338129)) (lf 3547567)) (node (node (lf 125905692565637) (lf 109963377180726) (lf 125905692565637) (lf 125905692565637)) (node (lf 11806208975238779568176) (lf 140754333794312) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16577847527) (lf 140747554947094) (lf 16577847527) (lf 16577847527)) (lf 3522875)))) (node (node (node (node (lf 1106053) (lf 3244369) (lf 1106053) (lf 1106053)) (node (lf 8486322021408760414342) (lf 123158724870216) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 97926681079912863791333380) (lf 1130533258372415502) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1080992018976014504) (lf 8707908120375079010326) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 900812293645844612) (lf 11543273516) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 131403384938639) (lf 7896026202248525037592) (lf 131403384938639) (lf 131403384938639)) (node (lf 130306960629957) (lf 1130517868027969592) (lf 130306960629957) (lf 130306960629957)) (node (lf 62129722695729) (lf 140748494602276) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 17044108140563) (lf 900815593925050414) (lf 17044108140563) (lf 17044108140563)) (node (lf 34638307581975) (lf 109962437705800) (lf 34638307581975) (lf 34638307581975)) (node (lf 794697) (lf 738665108900970504) (lf 794697) (lf 794697)) (node (lf 974905) (lf 9003074058645175894072) (lf 974905) (lf 974905))) (node (node (lf 12684796045) (lf 12215189558) (lf 12684796045) (lf 12684796045)) (node (lf 2056383) (lf 900825484228100160) (lf 2056383) (lf 2056383)) (node (lf 1892581) (lf 7231871352502177021966) (lf 1892581) (lf 1892581)) (lf 3440927))) (node (node (node (lf 1409392645) (lf 3514795) (lf 1409392645) (lf 1409392645)) (node (lf 1044936279962468488) (lf 16107044948) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 126458200129670) (lf 1130531059885998102) (lf 126458200129670) (lf 126458200129670)) (node (lf 62129722466349) (lf 828753594659684384) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1207006482449645572) (lf 1335380) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 1466419) (lf 1134990677303214104) (lf 1466419) (lf 1466419)) (node (lf 62127843434569) (lf 1130533262801600592) (lf 62127843434569) (lf 62127843434569)) (node (lf 1153054011731837160) (lf 9076843009546522525732) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 100615985504407) (lf 1135007172595253302) (lf 100615985504407) (lf 100615985504407)) (node (lf 135801968320663) (lf 900814488709169196) (lf 135801968320663) (lf 135801968320663)) (node (lf 2056403) (lf 140746615554056) (lf 2056403) (lf 2056403)) (node (lf 141304224719069) (lf 1153051260133146692) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 122056462221454) (lf 11543363628) (lf 122056462221454) (lf 122056462221454)) (node (lf 12685058221) (lf 1135017065582329928) (lf 12685058221) (lf 12685058221)) (node (lf 7852630117) (lf 8781587005880947834894) (lf 7852630117) (lf 7852630117)) (lf 3326247))) (node (node (node (lf 1105927) (lf 3342703) (lf 1105927) (lf 1105927)) (node (lf 26941055082509) (lf 8855148807692109463576) (lf 26941055082509) (lf 26941055082509)) (node (lf 15638077641) (lf 137999715532836) (lf 15638077641) (lf 15638077641)) (node (lf 139104127393965) (lf 140749836845088) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 9961593105864873598982) (lf 1134996726496591896) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 64325255864341) (lf 8264925058224903012382) (lf 64325255864341) (lf 64325255864341)) (node (lf 14430134419) (lf 1130538762373087342) (lf 14430134419) (lf 14430134419)) (node (lf 7852679221) (lf 1153052357631524902) (lf 7852679221) (lf 7852679221))) (node (node (lf 7896026205551489900678) (lf 86871619387416) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 3825639449) (lf 8265042160611307880494) (lf 3825639449) (lf 3825639449)) (node (lf 1826911) (lf 9076861008551869251592) (lf 1826911) (lf 1826911)) (node (lf 141304157438144) (lf 1153056760912593012) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 1368227) (lf 138550143057966) (lf 1368227) (lf 1368227)) (node (lf 516127) (lf 1130485978969063432) (lf 516127) (lf 516127)) (node (lf 9003074085041038983332) (lf 8560027921910960783380) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3375413))) (node (node (node (lf 1368199) (lf 3441021) (lf 1368199) (lf 1368199)) (node (lf 8707709974640019669132) (lf 8855211858086892765208) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 59928551710789) (lf 1130533259983028262) (lf 59928551710789) (lf 59928551710789)) (node (lf 132507192090799) (lf 1108019656671526944) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 12013723795) (lf 11275624526) (lf 12013723795) (lf 12013723795)) (node (lf 134702859460757) (lf 1135001675372658732) (lf 134702859460757) (lf 134702859460757)) (node (lf 14967038103) (lf 675614713043927048) (lf 14967038103) (lf 14967038103)) (node (lf 974963) (lf 140751447654448) (lf 974963) (lf 974963))) (node (node (lf 1677893641) (lf 94568603549726) (lf 1677893641) (lf 1677893641)) (node (lf 833265998702641304) (lf 7896107282434980642868) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 141302345474257) (lf 747675606019473422) (lf 141302345474257) (lf 141302345474257)) (lf 3227913)) (node (node (lf 8412526037914533249156) (lf 117659958689846) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 11806208974138999439392) (lf 137998104920076) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 16577781927) (lf 7674584207470803320854) (lf 16577781927) (lf 16577781927)) (lf 3440961)))) (node (node (node (node (lf 1138823) (lf 3211609) (lf 1138823) (lf 1138823)) (node (lf 128104447402149) (lf 13690896460) (lf 128104447402149) (lf 128104447402149)) (node (lf 112713432342661) (lf 137998641790996) (lf 112713432342661) (lf 112713432342661)) (node (lf 16040960235) (lf 9076870023447705403414) (lf 16040960235) (lf 16040960235))) (node (node (lf 1138699) (lf 12080144436) (lf 1138699) (lf 1138699)) (node (lf 1071961176664260750) (lf 7527136356769936703512) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8707800064226900869260) (lf 1130537659237564472) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13577312605488510795824) (lf 8560172045895129923620) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 30238650327059) (lf 1135002774548742190) (lf 30238650327059) (lf 30238650327059)) (node (lf 93696104703966975552176150) (lf 1080976072030158924) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 778333) (lf 9002749773083725561864) (lf 778333) (lf 778333)) (node (lf 860217) (lf 8560226106682844512324) (lf 860217) (lf 860217))) (node (node (lf 14765490324) (lf 1376334) (lf 14765490324) (lf 14765490324)) (node (lf 1126004373065187498) (lf 9298059838636526469184) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1925351) (lf 936826793187737614) (lf 1925351) (lf 1925351)) (lf 3244321))) (node (node (node (lf 4630683653) (lf 3342691) (lf 4630683653) (lf 4630683653)) (node (lf 90068884478223274941366282) (lf 138552827412566) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57729796874309) (lf 1130538756467507222) (lf 57729796874309) (lf 57729796874309)) (node (lf 110016382146554406048989228) (lf 1107976775717404704) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 11610988677) (lf 15033172035) (lf 11610988677) (lf 11610988677)) (node (lf 12148170899) (lf 1134990677303263256) (lf 12148170899) (lf 12148170899)) (node (lf 12396716473473078755400) (lf 1130533264412213352) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 1990771) (lf 1153055656032239652) (lf 1990771) (lf 1990771))) (node (node (lf 118209782161559) (lf 105558753960000) (lf 118209782161559) (lf 118209782161559)) (node (lf 9076626847213796245654) (lf 9298059827641410191404) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510321749) (lf 8781532959386884407304) (lf 6510321749) (lf 6510321749)) (node (lf 9445872513899808129212) (lf 9076861048134287851600) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 35736342749209) (lf 131952938975276) (lf 35736342749209) (lf 35736342749209)) (node (lf 16980091053) (lf 1008918473160163404) (lf 16980091053) (lf 16980091053)) (node (lf 7852564517) (lf 9076842997451894620174) (lf 7852564517) (lf 7852564517)) (lf 3457325))) (node (node (node (lf 1543626759) (lf 3482023) (lf 1543626759) (lf 1543626759)) (node (lf 59926403915789) (lf 819747501359153176) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912455598217) (lf 1130517866685792292) (lf 114912455598217) (lf 114912455598217)) (node (lf 9298240007368015970476) (lf 1107993268392067104) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 86871016292486) (lf 810737553727979550) (lf 86871016292486) (lf 86871016292486)) (node (lf 93091568025198314593222676) (lf 8265006123018195828766) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 6241820741) (lf 140754334695542) (lf 6241820741) (lf 6241820741)) (node (lf 7852564533) (lf 1107986671322202160) (lf 7852564533) (lf 7852564533))) (node (node (lf 31337759301653) (lf 98966247473176) (lf 31337759301653) (lf 31337759301653)) (node (lf 101717107974313) (lf 963865983540903982) (lf 101717107974313) (lf 101717107974313)) (node (lf 6376054815) (lf 140746883858444) (lf 6376054815) (lf 6376054815)) (lf 3195139)) (node (node (lf 10773348927599370608674) (lf 112162266251316) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 12819292335) (lf 1130504670667014152) (lf 12819292335) (lf 12819292335)) (node (lf 7047274535) (lf 8707908119275567382548) (lf 7047274535) (lf 7047274535)) (lf 3359031))) (node (node (node (lf 1188989884648439812) (lf 3359103) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 26941189316623) (lf 7527055291976643887128) (lf 26941189316623) (lf 26941189316623)) (node (lf 59928551661581) (lf 140754334040102) (lf 59928551661581) (lf 59928551661581)) (node (lf 1080995317913796782) (lf 7674593222366639472676) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 46732801155093) (lf 810742501865848876) (lf 46732801155093) (lf 46732801155093)) (node (lf 9002857885867424759956) (lf 819754099502661684) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 712789) (lf 8707538817509052563464) (lf 712789) (lf 712789)) (node (lf 7986667575) (lf 1108015258624950320) (lf 7986667575) (lf 7986667575))) (node (node (lf 3825475609) (lf 105563719991326) (lf 3825475609) (lf 3825475609)) (node (lf 499763) (lf 1008905279020630068) (lf 499763) (lf 499763)) (node (lf 1153045214564942032) (lf 1071934784021987342) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3178765)) (node (node (lf 10847144912193109418018) (lf 109964048269376) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1153027620231151800) (lf 1130531059214909452) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 13282160193960349040712) (lf 828744798566744086) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3178821))))) (node (node (node (node (node (lf 90119) (lf 3375437) (lf 90119) (lf 90119)) (node (lf 127005338443943) (lf 123158187999296) (lf 127005338443943) (lf 127005338443943)) (node (lf 565315) (lf 1130485979371716622) (lf 565315) (lf 565315)) (node (lf 128108474212521) (lf 9076626829067826954262) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 110511187370119) (lf 3506559) (lf 110511187370119) (lf 110511187370119)) (node (lf 61026049777679) (lf 7084360455804573614104) (lf 61026049777679) (lf 61026049777679)) (node (lf 130306155323595) (lf 138004547862576) (lf 130306155323595) (lf 130306155323595)) (node (lf 62129856946281) (lf 882795691481890852) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12147925139) (lf 94568939421740) (lf 12147925139) (lf 12147925139)) (node (lf 31339772796951) (lf 1135006073419169844) (lf 31339772796951) (lf 31339772796951)) (node (lf 5839069209) (lf 738665108095631368) (lf 5839069209) (lf 5839069209)) (node (lf 135805122822326) (lf 1108019656671526960) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 101715094446217) (lf 117658348077086) (lf 101715094446217) (lf 101715094446217)) (node (lf 11584834534455200006170) (lf 900819986267308086) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 942181) (lf 738668407435853838) (lf 942181) (lf 942181)) (lf 3293455))) (node (node (node (lf 1335443) (lf 3440987) (lf 1335443) (lf 1335443)) (node (lf 128105521160357) (lf 688206) (lf 128105521160357) (lf 128105521160357)) (node (lf 125358017388676) (lf 1130537656821645332) (lf 125358017388676) (lf 125358017388676)) (node (lf 15772246187) (lf 882795691481792544) (lf 15772246187) (lf 15772246187))) (node (node (lf 13624254603) (lf 13423108168) (lf 13624254603) (lf 13624254603)) (node (lf 62126769446959) (lf 8265042148516679974936) (lf 62126769446959) (lf 62126769446959)) (node (lf 100949364644900102929465358) (lf 1130531062973005892) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 141303419363561) (lf 8560226089090658467876) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 84023517546404981246148614) (lf 1080962877555081268) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 101717107859607) (lf 8855220876281263800364) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810643) (lf 828737101985349640) (lf 1810643) (lf 1810643)) (node (lf 2072701) (lf 8707908145663846449220) (lf 2072701) (lf 2072701))) (node (node (lf 34636696838159) (lf 16912810108) (lf 34636696838159) (lf 34636696838159)) (node (lf 4094074925) (lf 918844280381472840) (lf 4094074925) (lf 4094074925)) (node (lf 1990819) (lf 8560117990604973473806) (lf 1990819) (lf 1990819)) (lf 3309861))) (node (node (node (lf 13221568645) (lf 3342697) (lf 13221568645) (lf 13221568645)) (node (lf 15772016811) (lf 6346391613663047041048) (lf 15772016811) (lf 15772016811)) (node (lf 7047094345) (lf 138001863180320) (lf 7047094345) (lf 7047094345)) (node (lf 139104396091621) (lf 134148203610144) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 25840603750411) (lf 734173610880778264) (lf 25840603750411) (lf 25840603750411)) (node (lf 8929043885775664726162) (lf 9298167903037351002136) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 131955422757064) (lf 1071986461069115419) (lf 131955422757064) (lf 131955422757064)) (node (lf 16577880275) (lf 1107976775717486630) (lf 16577880275) (lf 16577880275))) (node (node (lf 118208171532423) (lf 112155421147203) (lf 118208171532423) (lf 118208171532423)) (node (lf 31339772813337) (lf 7379517380278345973806) (lf 31339772813337) (lf 31339772813337)) (node (lf 8389369933) (lf 1153035862943596552) (lf 8389369933) (lf 8389369933)) (node (lf 1720439936224313406) (lf 1153056760107286632) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 1297089471455674392) (lf 109962840309806) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 4362592287) (lf 1008923970718318676) (lf 4362592287) (lf 4362592287)) (node (lf 15638241445) (lf 9076897040647423164430) (lf 15638241445) (lf 15638241445)) (lf 3522863))) (node (node (node (lf 11208302727) (lf 3424633) (lf 11208302727) (lf 11208302727)) (node (lf 130303739125901) (lf 1080956279747117080) (lf 130303739125901) (lf 130303739125901)) (node (lf 7181279307) (lf 1130538757407031332) (lf 7181279307) (lf 7181279307)) (node (lf 7584211047) (lf 140753058463776) (lf 7584211047) (lf 7584211047))) (node (node (lf 1204243) (lf 89620801552414) (lf 1204243) (lf 1204243)) (node (lf 134702322573461) (lf 1080950779504345118) (lf 134702322573461) (lf 134702322573461)) (node (lf 1761367) (lf 8707502788712033533960) (lf 1761367) (lf 1761367)) (node (lf 138554908754148) (lf 1098986069003108400) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 31337759301641) (lf 10201186328) (lf 31337759301641) (lf 31337759301641)) (node (lf 106115288703145) (lf 7379517383576880857140) (lf 106115288703145) (lf 106115288703145)) (node (lf 15101321375) (lf 1153049057351761932) (lf 15101321375) (lf 15101321375)) (lf 3449251)) (node (node (lf 125905692598437) (lf 131953475846196) (lf 125905692598437) (lf 125905692598437)) (node (lf 35738356228145) (lf 1130534357481406472) (lf 35738356228145) (lf 35738356228145)) (node (lf 16577798375) (lf 828744798566613014) (lf 16577798375) (lf 16577798375)) (lf 3359035)))) (node (node (node (node (lf 286739) (lf 3408207) (lf 286739) (lf 286739)) (node (lf 127005875364007) (lf 13422411848) (lf 127005875364007) (lf 127005875364007)) (node (lf 46734412161093) (lf 1130511268139532302) (lf 46734412161093) (lf 46734412161093)) (node (lf 8855486620552901755048) (lf 8781587010278994346006) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 110512261243017) (lf 10603749406) (lf 110512261243017) (lf 110512261243017)) (node (lf 131403384971431) (lf 7084369463003828371480) (lf 131403384971431) (lf 131403384971431)) (node (lf 130306155323589) (lf 138005219033136) (lf 130306155323589) (lf 130306155323589)) (node (lf 62129856913457) (lf 1071946878650023972) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 12147925125) (lf 810743601377476654) (lf 12147925125) (lf 12147925125)) (node (lf 30239992635415) (lf 1008906383364194358) (lf 30239992635415) (lf 30239992635415)) (node (lf 696393) (lf 1098953083653980168) (lf 696393) (lf 696393)) (node (lf 7986913337) (lf 9002947957855609290808) (lf 7986913337) (lf 7986913337))) (node (node (lf 101165338640520) (lf 11544100908) (lf 101165338640520) (lf 101165338640520)) (node (lf 2056381) (lf 9298059833138968330294) (lf 2056381) (lf 2056381)) (node (lf 843843) (lf 8781388847497343172622) (lf 843843) (lf 843843)) (lf 3277079))) (node (node (node (lf 1409359877) (lf 3318163) (lf 1409359877) (lf 1409359877)) (node (lf 1044936279962468516) (lf 16912449614) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 15436792008) (lf 1130504671606538262) (lf 15436792008) (lf 15436792008)) (node (lf 59930564993069) (lf 1107975676205760544) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 909820592747806859) (lf 13690830915) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 1369155862660497452) (lf 83568521494552) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 44535523156041) (lf 1130538759554515012) (lf 44535523156041) (lf 44535523156041)) (node (lf 132507057856721) (lf 9076734923155465437220) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 100615582834835) (lf 100066497560630) (lf 100615582834835) (lf 100615582834835)) (node (lf 135801968418983) (lf 7379562415175108132908) (lf 135801968418983) (lf 135801968418983)) (node (lf 1827019) (lf 1062924286098276360) (lf 1827019) (lf 1827019)) (node (lf 1711436585126035516) (lf 8781713136357328388164) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 86441664369572064459407374) (lf 105564659515436) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953559213) (lf 1080973869248528456) (lf 12953559213) (lf 12953559213)) (node (lf 7852597349) (lf 7674728318260832927758) (lf 7852597349) (lf 7852597349)) (lf 3227943))) (node (node (node (lf 11074183301) (lf 3309933) (lf 11074183301) (lf 11074183301)) (node (lf 26941055131685) (lf 711652309242986520) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027399365) (lf 138005219033120) (lf 14027399365) (lf 14027399365)) (node (lf 139104396091565) (lf 1071957873766367264) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 9961448981879698046982) (lf 783715955561054232) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 64324987412517) (lf 6641602572536254922782) (lf 64324987412517) (lf 64324987412517)) (node (lf 1728595) (lf 1130538762238869612) (lf 1728595) (lf 1728595)) (node (lf 2007157) (lf 8707908129171172032550) (lf 2007157) (lf 2007157))) (node (node (lf 7895918115861830975622) (lf 138549404860500) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3825655833) (lf 7527172397661583638574) (lf 3825655833) (lf 3825655833)) (node (lf 16980353229) (lf 1153049057083326472) (lf 16980353229) (lf 16980353229)) (node (lf 141303419248833) (lf 1153056760375722092) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 319523) (lf 117659421818926) (lf 319523) (lf 319523)) (node (lf 516151) (lf 1130480481410842632) (lf 516151) (lf 516151)) (node (lf 16443547845) (lf 140747420729364) (lf 16443547845) (lf 16443547845)) (lf 3309873))) (node (node (node (lf 1171591) (lf 3375485) (lf 1171591) (lf 1171591)) (node (lf 1062952877763674276) (lf 7527046284777389129752) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 128656552321162) (lf 1130511269750145062) (lf 128656552321162) (lf 128656552321162)) (node (lf 7449960527) (lf 1099009158747635744) (lf 7449960527) (lf 7449960527))) (node (node (lf 10134659219) (lf 95668787241006) (lf 10134659219) (lf 10134659219)) (node (lf 134702591025317) (lf 900814494748966956) (lf 134702591025317) (lf 134702591025317)) (node (lf 14430134423) (lf 666607514862911496) (lf 14430134423) (lf 14430134423)) (node (lf 1135041812513980596) (lf 1071971067906097200) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 31338296188949) (lf 131951596797976) (lf 31338296188949) (lf 31338296188949)) (node (lf 7084382990303170461848) (lf 7527172400960118521908) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 6510223393) (lf 6051207674188580175886) (lf 6510223393) (lf 6510223393)) (lf 3383707)) (node (node (lf 6641602578041397330052) (lf 112162400469046) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 11806208975238779568160) (lf 1130484879725854732) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1958119) (lf 6125057705276382412822) (lf 1958119) (lf 1958119)) (lf 3350935)))) (node (node (node (node (lf 1138821) (lf 3342673) (lf 1138821) (lf 1138821)) (node (lf 8486322024707295297670) (lf 131954818023496) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 97926681115941660810297348) (lf 1130534357884059662) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925227) (lf 9076843001849941131286) (lf 1925227) (lf 1925227))) (node (node (lf 7379454317793297612932) (lf 11678277678) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 855780147877691534) (lf 8855256894083166552088) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 130305886822541) (lf 1130531062167699512) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129722499121) (lf 7674674287159932289060) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 30238650343447) (lf 918829992434565166) (lf 30238650343447) (lf 30238650343447)) (node (lf 65424633159703) (lf 109962437754952) (lf 65424633159703) (lf 65424633159703)) (node (lf 794649) (lf 7231862342004387381256) (lf 794649) (lf 794649)) (node (lf 958569) (lf 9076861034940148318264) (lf 958569) (lf 958569))) (node (node (lf 14832279693) (lf 12886278208) (lf 14832279693) (lf 14832279693)) (node (lf 1466539) (lf 7896107289032050409536) (lf 1466539) (lf 1466539)) (node (lf 1925349) (lf 1153012773601722382) (lf 1925349) (lf 1925349)) (lf 3473695))) (node (node (node (lf 2483134469) (lf 3162467) (lf 2483134469) (lf 2483134469)) (node (lf 1044936279962452104) (lf 16912449620) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 15436791942) (lf 1130533258909286422) (lf 15436791942) (lf 15436791942)) (node (lf 68726792233005) (lf 882796790993436704) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 9887797121270128132100) (lf 688195) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 3691421747) (lf 963853888913047576) (lf 3691421747) (lf 3691421747)) (node (lf 62127843418185) (lf 1130534362313244752) (lf 62127843418185) (lf 62127843418185)) (node (lf 1085498367919587536) (lf 1153049058962374692) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 118208171548823) (lf 900825489529700416) (lf 118208171548823) (lf 118208171548823)) (node (lf 7010591510958326464662) (lf 900814489111822380) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2056395) (lf 7674728314962298044424) (lf 2056395) (lf 2056395)) (node (lf 141304224719037) (lf 8707908152260916215888) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 122058542669974) (lf 11543412780) (lf 122058542669974) (lf 122058542669974)) (node (lf 1548469) (lf 8265105225299742343240) (lf 1548469) (lf 1548469)) (node (lf 7315693637) (lf 9002947934765865107470) (lf 7315693637) (lf 7315693637)) (lf 3309867))) (node (node (node (lf 1006706695) (lf 3375473) (lf 1006706695) (lf 1006706695)) (node (lf 59926672416805) (lf 9297870665461944008728) (lf 59926672416805) (lf 59926672416805)) (node (lf 14027399305) (lf 1130504672546062372) (lf 14027399305) (lf 14027399305)) (node (lf 9298240007368016167116) (lf 1062957271447273504) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 96217938911371) (lf 92369916772382) (lf 96217938911371) (lf 96217938911371)) (node (lf 64324987297813) (lf 8855220868584682405918) (lf 64324987297813) (lf 64324987297813)) (node (lf 16309182611) (lf 1108019656671526939) (lf 16309182611) (lf 16309182611)) (node (lf 64329148440629) (lf 9076897053841562697766) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 1253401) (lf 11275534360) (lf 1253401) (lf 1253401)) (node (lf 4362543129) (lf 8855337970971087274030) (lf 4362543129) (lf 4362543129)) (node (lf 794719) (lf 1153056753664835592) (lf 794719) (lf 794719)) (lf 141303352131776)) (node (node (lf 1400995) (lf 100067638165556) (lf 1400995) (lf 1400995)) (node (lf 12953575607) (lf 1130493675550572552) (lf 12953575607) (lf 12953575607)) (node (lf 1892455) (lf 828743699055116308) (lf 1892455) (lf 1892455)) (lf 3391797))) (node (node (node (lf 1122313) (lf 3473789) (lf 1122313) (lf 1122313)) (node (lf 1062952877763625100) (lf 9297933715856727310360) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 59928820162629) (lf 1130534359494672422) (lf 59928820162629) (lf 59928820162629)) (node (lf 132507192058031) (lf 140753863868448) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14161207443) (lf 11275624532) (lf 14161207443) (lf 14161207443)) (node (lf 134702322458773) (lf 819750800967778350) (lf 134702322458773) (lf 134702322458773)) (node (lf 16577650839) (lf 6051207670890045292552) (lf 16577650839) (lf 16577650839)) (node (lf 974935) (lf 1099005860212703280) (lf 974935) (lf 974935))) (node (node (lf 3825410069) (lf 95668115193886) (lf 3825410069) (lf 3825410069)) (node (lf 864792845495894168) (lf 8265042163909842763828) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1153045214564942032) (lf 78068547059726) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3260681)) (node (node (lf 8412526040113556504708) (lf 123157516910646) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 141300197744825) (lf 1130504670935449612) (lf 141300197744825) (lf 141300197744825)) (node (lf 1892519) (lf 8560027923010472411158) (lf 1892519) (lf 1892519)) (lf 3473729)))) (node (node (node (node (lf 1204359) (lf 3277145) (lf 1204359) (lf 1204359)) (node (lf 101716168335497) (lf 117661435084876) (lf 101716168335497) (lf 101716168335497)) (node (lf 125358017413317) (lf 1130504671472320532) (lf 125358017413317) (lf 125358017413317)) (node (lf 15906726091) (lf 9076897045045469675542) (lf 15906726091) (lf 15906726091))) (node (node (lf 1006739467) (lf 12215148598) (lf 1006739467) (lf 1006739467)) (node (lf 1071961176664227982) (lf 864774696573861912) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8707854109071898132620) (lf 1107986671322202139) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13577312605488242360368) (lf 8707745998485074772004) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 30238650327047) (lf 819754099167117364) (lf 30238650327047) (lf 30238650327047)) (node (lf 93696104730989123407757334) (lf 1135019267558703180) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 761939) (lf 747672308155727880) (lf 761939) (lf 761939)) (node (lf 1693418338862825528) (lf 8707800059272789360708) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 14765490316) (lf 1376340) (lf 14765490316) (lf 14765490316)) (node (lf 1548349) (lf 105558754050112) (lf 1548349) (lf 1548349)) (node (lf 1990887) (lf 1071934784022118414) (lf 1990887) (lf 1990887)) (lf 3178789))) (node (node (node (lf 4630814725) (lf 3178857) (lf 4630814725) (lf 4630814725)) (node (lf 11745468587) (lf 131956428636256) (lf 11745468587) (lf 11745468587)) (node (lf 44535120437257) (lf 140754333909014) (lf 44535120437257) (lf 44535120437257)) (node (lf 139104396091627) (lf 140748628738080) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 13758472325) (lf 16107462768) (lf 13758472325) (lf 13758472325)) (node (lf 16308936883) (lf 8265105198911463276568) (lf 16308936883) (lf 16308936883)) (node (lf 123709085556937) (lf 1130534363923857512) (lf 123709085556937) (lf 123709085556937)) (node (lf 13651122103080490516530) (lf 1153056755543883812) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 100615985488019) (lf 963875879145463872) (lf 100615985488019) (lf 100615985488019)) (node (lf 9076653869361651826838) (lf 8855355984270085161004) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510321741) (lf 1153029265873731592) (lf 6510321741) (lf 6510321741)) (node (lf 9335178535360133824700) (lf 1153056758496673872) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 53328528793625) (lf 138550008840236) (lf 53328528793625) (lf 53328528793625)) (node (lf 2072765) (lf 1080976068271833164) (lf 2072765) (lf 2072765)) (node (lf 6778560549) (lf 1153049057485979662) (lf 6778560549) (lf 6778560549)) (lf 3359023))) (node (node (node (lf 2617368583) (lf 3391859) (lf 2617368583) (lf 2617368583)) (node (lf 90673421238059478307651620) (lf 864783497632940056) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 128106595131529) (lf 1130531060825522212) (lf 128106595131529) (lf 128106595131529)) (node (lf 9298226494919463764140) (lf 1107999865461932064) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 95667109314694) (lf 819744752982736926) (lf 95667109314694) (lf 95667109314694)) (node (lf 101716973740197) (lf 7527172388865490616350) (lf 101716973740197) (lf 101716973740197)) (node (lf 7852433477) (lf 630578717843881992) (lf 7852433477) (lf 7852433477)) (node (lf 7852433461) (lf 936856480001851440) (lf 7852433461) (lf 7852433461))) (node (node (lf 1677910037) (lf 100065759117336) (lf 1677910037) (lf 1677910037)) (node (lf 101717107974297) (lf 1080959575597416494) (lf 101717107974297) (lf 101717107974297)) (node (lf 778319) (lf 7674584201973245181964) (lf 778319) (lf 778319)) (lf 3219847)) (node (node (lf 10773348923200854310916) (lf 12080234548) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12819292319) (lf 1130511267736879112) (lf 12819292319) (lf 12819292319)) (node (lf 7986864231) (lf 1153049057888632852) (lf 7986864231) (lf 7986864231)) (lf 3408183))) (node (node (node (lf 9740205143286557491204) (lf 3383707) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 61026184060967) (lf 783709903281045528) (lf 61026184060967) (lf 61026184060967)) (node (lf 100344827939109294114947140) (lf 138001057775664) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 131957436268718) (lf 8560036937906308562980) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 10182981044251920580612) (lf 819749701120606252) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 9002839869819446395028) (lf 864790095776448564) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5839167513) (lf 8781325793804024987656) (lf 5839167513) (lf 5839167513)) (node (lf 135805928259798) (lf 140753326932016) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 3825410057) (lf 109961766567966) (lf 3825410057) (lf 3825410057)) (node (lf 499755) (lf 9298167918430513791028) (lf 499755) (lf 499755)) (node (lf 140752589668560) (lf 1098956382188863502) (lf 140752589668560) (lf 140752589668560)) (lf 3195149)) (node (node (lf 10847144907794593103878) (lf 112163071557696) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1153027620231151800) (lf 1130533258238197772) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 132506789404873) (lf 936831191234248726) (lf 132506789404873) (lf 132506789404873)) (lf 3195205))))) (node (node (node (node (node (lf 155655) (lf 3391821) (lf 155655) (lf 155655)) (node (lf 100616656707719) (lf 131954281152576) (lf 100616656707719) (lf 100616656707719)) (node (lf 614467) (lf 1130493675953225742) (lf 614467) (lf 614467)) (node (lf 132506789159081) (lf 7674728322658879438870) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 110512261111943) (lf 3539327) (lf 110512261111943) (lf 110512261111943)) (node (lf 91277957943850287122169894) (lf 7379508360984463310872) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 114912724082829) (lf 138004682096688) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129856946257) (lf 936838887815643172) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10268876933) (lf 1008900885470511148) (lf 10268876933) (lf 10268876933)) (node (lf 31339772698647) (lf 864791195288076342) (lf 31339772698647) (lf 31339772698647)) (node (lf 712729) (lf 74770012176392) (lf 712729) (lf 712729)) (node (lf 1112522164304265398) (lf 140753863868464) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 828746454143238280) (lf 123155906297886) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1564861) (lf 7896107283534492270646) (lf 1564861) (lf 1564861)) (node (lf 827459) (lf 7231862345302922264590) (lf 827459) (lf 827459)) (lf 3195157))) (node (node (node (lf 729663413244969092) (lf 3473755) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 128104447385737) (lf 14362001486) (lf 128104447385737) (lf 128104447385737)) (node (lf 15503909065) (lf 137998775877654) (lf 15503909065) (lf 15503909065)) (node (lf 9224444023324234301610) (lf 936838887815544864) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11476787339) (lf 13422362691) (lf 11476787339) (lf 11476787339)) (node (lf 62126769446957) (lf 918817892102406168) (lf 62126769446957) (lf 62126769446957)) (node (lf 12322920488879407095822) (lf 1130533261996294212) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 132507192074449) (lf 8707800041680603316260) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 84023517546408279848181766) (lf 1135006073083625524) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 135802102669479) (lf 7379508371979579588652) (lf 135802102669479) (lf 135802102669479)) (node (lf 1810635) (lf 882780298319101960) (lf 1810635) (lf 1810635)) (node (lf 1711436585663037532) (lf 8781695121958818873412) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 52228882882575) (lf 95669054717996) (lf 52228882882575) (lf 52228882882575)) (node (lf 8389107765) (lf 918844280784126024) (lf 8389107765) (lf 8389107765)) (node (lf 1089999768121016482) (lf 8781478919489890746382) (lf 1089999768121016482) (lf 1089999768121016482)) (lf 3326245))) (node (node (node (lf 10000375941) (lf 3391851) (lf 10000375941) (lf 10000375941)) (node (lf 15771984011) (lf 6715326495137909162008) (lf 15771984011) (lf 15771984011)) (node (lf 5436416009) (lf 138004279394336) (lf 5436416009) (lf 5436416009)) (node (lf 132507057823949) (lf 135247849455648) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 43432789794827) (lf 92369177567256) (lf 43432789794827) (lf 43432789794827)) (node (lf 1482805) (lf 9298239960631389061144) (lf 1482805) (lf 1482805)) (node (lf 131956429430988) (lf 1130534364192292972) (lf 131956429430988) (lf 131956429430988)) (node (lf 16577880243) (lf 140748628820006) (lf 16577880243) (lf 16577880243))) (node (node (lf 118209782210711) (lf 1080976071694614604) (lf 118209782210711) (lf 118209782210711)) (node (lf 3825655861) (lf 7896026214343152943150) (lf 3825655861) (lf 3825655861)) (node (lf 15101305037) (lf 8707908112678497615880) (lf 15101305037) (lf 15101305037)) (node (lf 141304224686305) (lf 9076870070726705397868) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 10625756967207516225560) (lf 112161863598126) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 532543) (lf 1135030259721961556) (lf 532543) (lf 532543)) (node (lf 16443613413) (lf 675621310113693716) (lf 16443613413) (lf 16443613413)) (lf 3178801))) (node (node (node (lf 1122439) (lf 3449251) (lf 1122439) (lf 1122439)) (node (lf 103915460010125) (lf 6420241640352802766872) (lf 103915460010125) (lf 103915460010125)) (node (lf 15772262603) (lf 140754334023716) (lf 15772262603) (lf 15772262603)) (node (lf 7584211023) (lf 1099008059235991584) (lf 7584211023) (lf 7584211023))) (node (node (lf 1543675923) (lf 1008895937332641822) (lf 1543675923) (lf 1543675923)) (node (lf 103916265447589) (lf 1134993975838146590) (lf 103916265447589) (lf 103916265447589)) (node (lf 7986667543) (lf 9002650693891923230728) (lf 7986667543) (lf 7986667543)) (node (lf 1135041812513980596) (lf 1107993268392067120) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1677910025) (lf 10201235480) (lf 1677910025) (lf 1677910025)) (node (lf 106115288703129) (lf 7379562419573154644020) (lf 106115288703129) (lf 106115288703129)) (node (lf 14967038111) (lf 9076861010750892507148) (lf 14967038111) (lf 14967038111)) (lf 3482023)) (node (node (lf 99517413499013) (lf 138550545711156) (lf 99517413499013) (lf 99517413499013)) (node (lf 35738221944865) (lf 1130537656016338952) (lf 35738221944865) (lf 35738221944865)) (node (lf 1908967) (lf 1071939182068498454) (lf 1908967) (lf 1908967)) (lf 3391803)))) (node (node (node (node (lf 548883) (lf 3457359) (lf 548883) (lf 548883)) (node (lf 6715398561535624495238) (lf 13422461000) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 97926681115943860034904130) (lf 1130517865209397262) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1049465172316979368) (lf 9076734915458884042774) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 756688309476966532) (lf 1376419) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 105015105872015) (lf 7527091320773662916632) (lf 105015105872015) (lf 105015105872015)) (node (lf 114912724033677) (lf 17181925424) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129856716849) (lf 1098968476816900132) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 810731505810817156) (lf 819750800632234030) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 65424633258023) (lf 900825489865244736) (lf 65424633258023) (lf 65424633258023)) (node (lf 5704851481) (lf 1107960283042938888) (lf 5704851481) (lf 5704851481)) (node (lf 974953) (lf 9003056044246666379320) (lf 974953) (lf 974953))) (node (node (lf 101165338624136) (lf 11678318638) (lf 101165338624136) (lf 101165338624136)) (node (lf 1564851) (lf 1135007169977679926) (lf 1564851) (lf 1564851)) (node (lf 843811) (lf 9002749776382260445198) (lf 843811) (lf 843811)) (lf 3359007))) (node (node (node (lf 2483101701) (lf 3375457) (lf 2483101701) (lf 2483101701)) (node (lf 1044928033423917192) (lf 14362001492) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 14362935430) (lf 1130511268676403222) (lf 14362935430) (lf 14362935430)) (node (lf 68727060930637) (lf 140748494503968) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1155085) (lf 1335374) (lf 1155085) (lf 1155085)) (node (lf 1369155863667154990) (lf 963853888912998424) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 53331750412365) (lf 140754334285892) (lf 53331750412365) (lf 53331750412365)) (node (lf 141303419347153) (lf 1153035864822644772) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 118207768879251) (lf 1008906383028650038) (lf 118207768879251) (lf 118207768879251)) (node (lf 105015642742935) (lf 864785692092792876) (lf 105015642742935) (lf 105015642742935)) (node (lf 2056415) (lf 1071931485487235080) (lf 2056415) (lf 2056415)) (node (lf 14020088509751603462204) (lf 9003074065242245660740) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 105014031999119) (lf 109962706092076) (lf 105014031999119) (lf 105014031999119)) (node (lf 1581245) (lf 1135017065582280776) (lf 1581245) (lf 1581245)) (node (lf 7047258181) (lf 8707745986390446866446) (lf 7047258181) (lf 7047258181)) (lf 3260711))) (node (node (node (lf 13221666949) (lf 3162479) (lf 13221666949) (lf 13221666949)) (node (lf 26941055131661) (lf 711652309645639704) (lf 26941055131661) (lf 26941055131661)) (node (lf 15638012101) (lf 17181925408) (lf 15638012101) (lf 15638012101)) (node (lf 132507057627309) (lf 1098979471933243424) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 9961593105863866925062) (lf 819744752580083736) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 31339638464533) (lf 774706002963824670) (lf 31339638464533) (lf 31339638464533)) (node (lf 5839167571) (lf 140754334613612) (lf 5839167571) (lf 5839167571)) (node (lf 8389566579) (lf 1153049059096592422) (lf 8389566579) (lf 8389566579))) (node (node (lf 7896026205551489900690) (lf 1135024764781297750) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 35737953542169) (lf 900815588220796974) (lf 35737953542169) (lf 35737953542169)) (node (lf 1810637) (lf 8781713103371979554824) (lf 1810637) (lf 1810637)) (node (lf 141304157569248) (lf 9076897093423981297774) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 352291) (lf 123156980039726) (lf 352291) (lf 352291)) (node (lf 4228243487) (lf 1130481580922486792) (lf 4228243487) (lf 4228243487)) (node (lf 16443547813) (lf 738671705970737172) (lf 16443547813) (lf 16443547813)) (lf 3326257))) (node (node (node (lf 11208417415) (lf 3391869) (lf 11208417415) (lf 11208417415)) (node (lf 1062944631225090188) (lf 774702704428941336) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1679437) (lf 1130517866820010022) (lf 1679437) (lf 1679437)) (node (lf 7449731119) (lf 1108016358136594464) (lf 7449731119) (lf 7449731119))) (node (node (lf 12013707411) (lf 98967322124340) (lf 12013707411) (lf 12013707411)) (node (lf 134702591025301) (lf 918828893258481708) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804116164759) (lf 6789068426640514777096) (lf 135804116164759) (lf 135804116164759)) (node (lf 138554908639412) (lf 1098992666072973360) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 2214797333) (lf 138548666662936) (lf 2214797333) (lf 2214797333)) (node (lf 864792845495992488) (lf 900818886755680308) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 12986944728738600452128) (lf 7231799294908138962958) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3178761)) (node (node (lf 8412526040113757855906) (lf 12214452278) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 11806208975238779502624) (lf 1130493675819008012) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 16040911015) (lf 738672805482364950) (lf 16040911015) (lf 16040911015)) (lf 3375425)))) (node (node (node (node (lf 1204357) (lf 3375445) (lf 1204357) (lf 1204357)) (node (lf 101716168335525) (lf 138551887888456) (lf 101716168335525) (lf 101716168335525)) (node (lf 97926681115943859833552900) (lf 1130493676355878932) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7449976939) (lf 1153049058022850582) (lf 7449976939) (lf 7449976939))) (node (node (lf 900812294652502150) (lf 11677491246) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1071961176664260774) (lf 9297978751853001097240) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8707854109071898132676) (lf 1130533261190987832) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 62129454063665) (lf 9076626836764408348708) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 47830836387863) (lf 1008901984982138926) (lf 47830836387863) (lf 47830836387863)) (node (lf 93696104730989123407855654) (lf 1080973873006903368) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 598041) (lf 7674584199774221926408) (lf 598041) (lf 598041)) (node (lf 7852597305) (lf 9076897063737167347768) (lf 7852597305) (lf 7852597305))) (node (node (lf 12617678988) (lf 13423149128) (lf 12617678988) (lf 12617678988)) (node (lf 2056371) (lf 8265042170506912530496) (lf 2056371) (lf 2056371)) (node (lf 1990885) (lf 828740400520232974) (lf 1990885) (lf 1990885)) (lf 3490079))) (node (node (node (lf 4630618117) (lf 3195235) (lf 4630618117) (lf 4630618117)) (node (lf 1400875) (lf 123159664394326) (lf 1400875) (lf 1400875)) (node (lf 1646665) (lf 1130534358420930582) (lf 1646665) (lf 1646665)) (node (lf 110016824881924623630630988) (lf 1071947978161569824) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 11610988683) (lf 14362001475) (lf 11610988683) (lf 11610988683)) (node (lf 92487031301390908245950482) (lf 1008889885857841176) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 62128917192781) (lf 1130537660848177232) (lf 62128917192781) (lf 62128917192781)) (node (lf 1153054011731804368) (lf 9076861023945032040484) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 100615582834823) (lf 918839888039215168) (lf 100615582834823) (lf 100615582834823)) (node (lf 9076653869361651925158) (lf 8265042159511796252716) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1126021967398977738) (lf 8560172030501967134728) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 139104664527037) (lf 9003056057440805912656) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 122058542669966) (lf 117659287601196) (lf 122058542669966) (lf 122058542669966)) (node (lf 16980091061) (lf 9298167929425630068808) (lf 16980091061) (lf 16980091061)) (node (lf 7315693605) (lf 8781695092272004923406) (lf 7315693605) (lf 7315693605)) (lf 3391789))) (node (node (node (lf 1543577607) (lf 3408241) (lf 1543577607) (lf 1543577607)) (node (lf 33538393350157) (lf 783718704340123672) (lf 33538393350157) (lf 33538393350157)) (node (lf 15638012041) (lf 1130511269615927332) (lf 15638012041) (lf 15638012041)) (node (lf 9298240007368016167084) (lf 1071964470836232224) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 96217938911367) (lf 774708756708950046) (lf 96217938911367) (lf 96217938911367)) (node (lf 93091568025198314593337380) (lf 8264961087021922041886) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 133055269986450) (lf 1130538762775740532) (lf 133055269986450) (lf 133055269986450)) (node (lf 8389566549) (lf 1153055656166457382) (lf 8389566549) (lf 8389566549))) (node (node (lf 18143619768341) (lf 94568200896536) (lf 18143619768341) (lf 18143619768341)) (node (lf 11511056563710617616408) (lf 9298059828740921819182) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 6510338079) (lf 9002650696090946486284) (lf 6510338079) (lf 6510338079)) (lf 3162371)) (node (node (lf 1466531) (lf 105565196386356) (lf 1466531) (lf 1466531)) (node (lf 12953575599) (lf 1130494775062216712) (lf 12953575599) (lf 12953575599)) (node (lf 7449944167) (lf 140747420860436) (lf 7449944167) (lf 7449944167)) (lf 3424565))) (node (node (node (lf 1188963496369373188) (lf 3506557) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1433647) (lf 6715398552731947221016) (lf 1433647) (lf 1433647)) (node (lf 44535388872717) (lf 1130537658029604902) (lf 44535388872717) (lf 44535388872717)) (node (lf 131957436268774) (lf 140753998102560) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 945853788350218387) (lf 138549740724348) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 6936804533563976614036) (lf 900815594260594734) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1108007568553951382) (lf 675614714117668872) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 974903) (lf 1108013059601662000) (lf 974903) (lf 974903))) (node (node (lf 31338296188937) (lf 98966650126366) (lf 31338296188937) (lf 31338296188937)) (node (lf 864792845361676440) (lf 8855337974269622157364) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 123709958095056) (lf 828740400520101902) (lf 123709958095056) (lf 123709958095056)) (lf 3293449)) (node (node (lf 1368103) (lf 131953610063926) (lf 1368103) (lf 1368103)) (node (lf 141300197728441) (lf 1130511268005314572) (lf 141300197728441) (lf 141300197728441)) (node (lf 1908841) (lf 747680004737122326) (lf 1908841) (lf 1908841)) (lf 3522881)))) (node (node (node (node (lf 1335431) (lf 3342681) (lf 1335431) (lf 1335431)) (node (lf 128105521160359) (lf 123158993305676) (lf 128105521160359) (lf 128105521160359)) (node (lf 112163609419908) (lf 1130531059751780372) (lf 112163609419908) (lf 112163609419908)) (node (lf 15906726059) (lf 1153055655092715542) (lf 15906726059) (lf 15906726059))) (node (node (lf 2885804043) (lf 12214362166) (lf 2885804043) (lf 2885804043)) (node (lf 8781505959233624260750) (lf 864774696976515096) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8707854109071898083468) (lf 1130538758749208632) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507192107241) (lf 9002893903664964468772) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 47832447049751) (lf 864790095440904244) (lf 47832447049751) (lf 47832447049751)) (node (lf 93696104730988573316399126) (lf 131952670539860) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 778267) (lf 7231871349203642138632) (lf 778267) (lf 778267)) (node (lf 2072827) (lf 8781587035567761784900) (lf 2072827) (lf 2072827))) (node (node (lf 120958896734348) (lf 14362673238) (lf 120958896734348) (lf 120958896734348)) (node (lf 4362575925) (lf 1008911876090347584) (lf 4362575925) (lf 4362575925)) (node (lf 1892515) (lf 1098956382188994574) (lf 1892515) (lf 1892515)) (lf 3195173))) (node (node (node (lf 9463472261) (lf 3211625) (lf 9463472261) (lf 9463472261)) (node (lf 11611234443) (lf 138553498501216) (lf 11611234443) (lf 11611234443)) (node (lf 7047028805) (lf 137999849668640) (lf 7047028805) (lf 7047028805)) (node (lf 132507057873101) (lf 101158828245024) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 13758734477) (lf 16107044931) (lf 13758734477) (lf 13758734477)) (node (lf 12282388627) (lf 8855401009271242670104) (lf 12282388627) (lf 12282388627)) (node (lf 132505178579145) (lf 1130537662458789992) (lf 132505178579145) (lf 132505178579145)) (node (lf 16577896691) (lf 828753594659766310) (lf 16577896691) (lf 16577896691))) (node (node (lf 118208171532435) (lf 1080969471201927232) (lf 118208171532435) (lf 118208171532435)) (node (lf 9076653868811560468630) (lf 7379508373079091216430) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8389402717) (lf 8560226073697495678984) (lf 8389402717) (lf 8389402717)) (node (lf 210014640652350) (lf 9003074085033454960744) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 53330676293663) (lf 98967723868206) (lf 53330676293663) (lf 53330676293663)) (node (lf 1564735) (lf 1135019264605585484) (lf 1564735) (lf 1564735)) (node (lf 15906709733) (lf 9076861011850404134926) (lf 15906709733) (lf 15906709733)) (lf 3408175))) (node (node (node (lf 2617434119) (lf 3424627) (lf 2617434119) (lf 2617434119)) (node (lf 90673421238059478307651596) (lf 900812294651969560) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 128107132035209) (lf 1130533259848810532) (lf 128107132035209) (lf 128107132035209)) (node (lf 9298240007367613317292) (lf 140751447654432) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 95668115988618) (lf 864780749256523806) (lf 95668115988618) (lf 95668115988618)) (node (lf 101716973740181) (lf 900806792127774750) (lf 101716973740181) (lf 101716973740181)) (node (lf 5704818709) (lf 6051171642093026263048) (lf 5704818709) (lf 5704818709)) (node (lf 68727329169461) (lf 1044942872669356080) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 18143619768329) (lf 105563317338136) (lf 18143619768329) (lf 18143619768329)) (node (lf 106115288719529) (lf 1135002771931168814) (lf 106115288719529) (lf 106115288719529)) (node (lf 6375989279) (lf 882782497342357516) (lf 6375989279) (lf 6375989279)) (lf 3227907)) (node (node (lf 10773348927598900822020) (lf 12080283700) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12819226783) (lf 1130517864806744072) (lf 12819226783) (lf 12819226783)) (node (lf 7449927719) (lf 9076861015148939018260) (lf 7449927719) (lf 7449927719)) (lf 3424567))) (node (node (node (lf 1188989885655097350) (lf 3408255) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 61027123601455) (lf 8264925054926368129048) (lf 61027123601455) (lf 61027123601455)) (node (lf 100344237589254090412032012) (lf 138001863180336) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 131957436235950) (lf 9002758795676143108132) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 83418980840614172431630340) (lf 900814494413422636) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9002857884217955877012) (lf 900818892795478068) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510272585) (lf 9002686722688942260232) (lf 6510272585) (lf 6510272585)) (node (lf 135805928259766) (lf 1099009158747635760) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 84122774184073) (lf 112160789856286) (lf 84122774184073) (lf 84122774184073)) (node (lf 516147) (lf 7379562420672666271798) (lf 516147) (lf 516147)) (node (lf 140752589652176) (lf 1107963581577822222) (lf 140752589652176) (lf 140752589652176)) (lf 3244301)) (node (node (lf 10847144912192639614982) (lf 12885540928) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 140750441922748) (lf 1130534357749841932) (lf 140750441922748) (lf 140750441922748)) (node (lf 128108608430249) (lf 1107967979624464406) (lf 128108608430249) (lf 128108608430249)) (lf 3227973))))))
set_option maxRecDepth 524288 in
private def p31799 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1dba82dc21d0bde01941085059a0b2279c36b89dea0b31b6436e8a34a0af01ec3cfc79f20ab21ac3b847cb90c21f2a829c5fb03fa41463b4883c8f8f21a43e3504f803a008406d504d8e1232e2825c23d0529309664d82cf184941260228422a08f169c39086c50a6d41162f1860a90cb0f0c1f547658eca2192821c53f0e4d41062028412a07f072c0ee503d834625c281bc2950cf53dd61d3872885c31a842e387310cae19543a8874f075a151c81b857704ca14bc0708fd31eea3f1c37382e1073540ee20285af0876104a81cc77f0f4140de3a883ad01c23f4c7ba8fc7047a1b9c176826a9eff0f747bf503583220f2c08a81a8a06706441e780cb035540c61d486350e591cee2a6873a88071c7c39c873b0d7e171c2d3440183a2010c2e782ed044607ca04cc403070e100204bc0990026025a3aec04f083d1d6e008875d0eb540be310846ca05b029424380c0a04301c4810502b8ade1d0c7b3882ea04313d42f884349def13d48104ed99db21c4c77b50298e361c3c76d50278b861072306c5c504361832812c1d3064a087c10950238b620772810c3332015407e2e0860aa03b17c480dc6bf06521c0a80cc2c10735405e027810e9b7703b40a84daba02e36ec38d8daaa02f1c4c3878da48fc721443f1501583a201440135013889e401a249c5c909261092808c23d04d51e1e4358786909f21a44274c15982a14da807c5d100a21082400c82d10014036435879ea0171afc381500988a6401e2f38430a00b03bc1cd47a7809a0bd408747618ec21e9a40ec851103902a605480daa00717b42fa82969feb074c7f2478f9fea1e3a7c2c66105351e563b38794901f3e1440750018c3619da7ffc5f508613ff60e982149ff703b40a54ff9897a15da7fbc54b07e53fd643e882e9fe708f414d4ff18bea10d27f7c1d30bea08527f6c3af07fd1dfe430877e9fd70ec41ff478990a21e22425c86110951f6635f86e48ed71dac3ec4fe98e3e1cea7f3c86b0ff93f962fa82128ecf1d9c4074f9790e21eda40cc76510313e261d7819c9f07200441687a49eb70eb47dc481b8ffa21ac40d487b8a9e3d6a3b6c5511f2d1d8e3fe886b107d129e26084bd0ae212ac3b18f89142a151c253874b1fca27141e88669141a285c2ae874310f61db442a869b0c623e0a7f2c9c505463e0a7f1c2a51389129e2538a0c9f2f0ef40ce44a7894e030c7cb89c4894f129c1e383d11691129e333855d094d3f8636c83a70e553f761d783f89f13151c25e87631f121d2c7ee4fdf9f961a6a7eec3af07f20d044cb8f6506be283450b89d91fba27aa360c7210d8214da7eec55d03361b641d383cd0dee0ad407c8fdb8e820b647ecc87b10fa1f4a7ebc23d052d392e2c986fe8c271c5438c8e4a8c2318442c986129fab393c38d8e609fa716742d086769fa3164c2ca86769f9f15747bb4fcd8bd61bfa7e5c87b10fa215242cc76710b13f267b3886c9f8f0eb41fc4fc586d60fe27dfc3671ec53e263b184c1097a15c42a387511f8a27ec50a8fbf0e3e3d6c1de819d03363ef47dd8487017214dc07880271f5228344d7897d0aba199c1d083c703761d0c4b0887b02121db47c489d89f8b130425e854713f628547df8f5b141a26bc1d08f609f870cfc7e0c395053d3efe7ad8f9c9f7b02f40ce4fbb83aa075c1cd4fb79f6e0fb27dcc23d04e13ede7ae87429ec3199c7b04f9d9f3a28527dac4690a6d3ece1e08f8c9f633e641f64faf9f320faa7d6c1e1076609aa7d5c3a307422cea7d4c0d7036d3e9e3f887d590e21f527d2c6311f353e8e318825e9f430ae47cfc23d07660e6a7cec2a7135d3e6e1a886d907d61ca47ccc86f0fe13e5e0db8f90950f0d541a88a869f2b0ed47c9c10903353e4650680cb12f93e3e0ce8199076a043a7c6c2b506313e2e1b1818c9eff04cc0da4f6d8b821822535c5cd08451e5e3ce876990d21ea23b1c4c1097a151c2558763141a28541df83870cce15743a1887b110a1db43b487ef0f2e3db41eb83df07b627ec4be89eb032206a41a5811506f20fb41538a6a9edb283450a83bf138a3dfc4fd83d912fa032c7b64f7f854a199c2ae874310f61db43f7885506f21c6c34e467f8e8219f67ae837881c319f42cd867e81bf037c00d80e08ec7130425e854709563dfc3b14f8986a21fbc1f54f87910e0fac3fbc76b0fed1f163b587c4906b19a437b873e8eb31d6441a85909f0b216c4414a6b873e29aa3b1c3bf142a27ec506876312fa0f741ef89eb138a0d2c37b866b054a15743a2887b0eda1fbc1f583a11f073d6c4d74763914a0efc1c381bb12c23d6c0ce819b021226bc05c80bd01f2040450789d907420a9c01383510dba0fac3f887630faa0b6415a899713d60d8c7c0c083026e06327bfc3bf07b20f5c50a8a0d12fa27142af86670196129e3a188830ece203c2534f7d8e860a2444187c190b61f027bdc6691ef315843a14f778cce1d0a535cf5b033629ac0848b269eeb0f5c3a847bd90fa1ef27b9c0ed004d21be438886e9ee31fbc7b7c87d0f1d3db62af81910cce0f4c3a181ab1ed722147b4c8330f2d3d9e43e887a9ecb0d947b1c3ab07f13d861e3855d0e863d7e1f78f5d90f621f43f74f5b817e0fce1dc819c87e316842ca83bd0aa2066c39e81090dd50de61f9837907e13d660c88557078a06a27abc08d031d3d561a483c107e1) (ReplayFast.packedGroup 6 0x14c743816721de01fc18a87710eee3ab4435882d0ffa1ec486b85810bbe003c7548e9921b209fa878c07100ce01cc68b805300da362473d8e951be6059418390ef1d0d09fe2f3827ea1df073413d807f20ba07e2311c6230cf5435e0e690d6a1db16fc30d869f0cb143ae1ec81b0a1d3068c1f481c2a1cf0c0c872c6bf0dfd000e0018d171d4a438e2f38457086143860e98fe4a1bb05fc04a50a189be259a836c56707b206da82ac5e50c1540961d781969d5f00fc0494d5d83fa0abc3e3c7c70f51316e01d84df01ce10540928c598ff61e2e434878a8b1316242c0885f860e07fa2eec04b0bb90ba617482df073511ce0e6847290bb185c31d473781ce0492399c0471ee5177624a842084ff170c412400d89d614da001cea5000616242c0873304fe003475687330bce17743898e9486631b0c1cd400d8b021ccc2c4800d04ff39ec02c827e801b1ccc00681d30b521ccc2f38c5b0c12113c74c85b91d561afc2d3861f0e6e1bfc196c32d06620e6a39bc5a90e6e1b9241bd0011d511cce75385b520263a62307c86b106e164226dc1d3042503ae2f3844f0b86183a040c2ef0dd5000e75280030bce03ac75680811d2a177473d81cd00b2178413fc27f0eee20b43d881fd09b609dc2f38e8704fa428475445dd8b7e1772239c5e120d9020607587131d5901fe03f8001010103ae2f387331cf6016413f877110d61ff40758e95001e11ca412c44f0c111cce2f381d301d63a5410f8705864e084a075c5bf0e323abc0758eaa8d7b1014018841489b71a7c26d462d830236ea310c69f0bc619ea2eec21f001a182a209d0cb0ca903ae35f87310dc900363558eae80073a9475380031cf601640068e9504fe1dc443587fd01d6401c2278e99080a00c420a84132192137c007847b1d5637447568d5d05de0c540238df30302423226dcea904fa3a1a007c405001d09fe03d802900623a6422785c308450856279853681d701640e687710eee21ac41687fd0f6207fc2c685e11d5a401c2278e99001f00c420a90c909be09fc75582ef1ba1003602c817d00fe1dc443587fd0eee20b43d880590e263abc756800d06060c1c26d84f51be500360e681ff03f2177c13b8ea90d4a0382001cea70bce074c0758e95204a087c6f982130422015c0b38303064e09dc03f8ead0ee21ddc3b784e710d620b443488370ffa1f343c58125001e0034001821f0bce1c2c7558eaf0b8242ec305844f1d0e1a0c3528e99055a3aa4209862d0bba4372075cea703a603ac7f28e8702fa179c218844f0c0a3a6401880810ee21ddc435882d0f9a1ff420282148c2b09141cd44db8bce10cc381844f0d7e3a641798eaa88e73a642278430866741543fe42f38062432213fc03121923aac2e0870481d70c0c0be81d30bce1c4c38c8eaf1d5a3aac199832d0662170435f8df30b4e015c743807f0ee21de43b7886b0fda21a441b87fd10a61e2c075858d04fe049427290e3086600c4870427f8d7e316c0738dd109b610d427584f10a6e18941cd82f30e6a1b9a075c6151d5a3aac35f85c11d5e179c62d843509ca13ac2788127024a003400180eb01d2136c29b86211d52003c34485910d7a217442f887110ce21fc41284730ce209fc2b0874089b71ccc37244738bce31642af8431089e3a6420a841309b611cc29050e38bce139427d8433082a43862278e98a1bf07342f0831503fd43763798590a1b71afc37e4e278bd2409210ace270bd2074c743821504ee0abc15486830c66182422784131d31389e1f48e26a1b31a9475750d784f607f286ac52d092d434e2f58fcd0b4219e2868c5a10d01433e13e81fca19b195c865c5a10dc9432620285b909ba1052824c4512091431e0398ffea18b1afc2e685a6a187137c20a50c1862a42e219ec82d0eed0cee19d838f067942fe01f9088a17b016c0d18122a177170430750b9839a42c285bc1cd04f607f406687838f5a21843c150b580260532859c1cd03fa417403e50b18bb6017c0ff48518f5e1e36428878c860301b421842fd86020e2417e50af832215541e987411ed606a2856c5630aed3f960398fe49b9304d42b384f6965711642e186088ddf0e8c1cf83a11655054e0be81731b91053e0a9801d029d1ba637785970dd1197e01080b91f1d196e32f85950cb542ae43a87bb90b61eea5d1c6d90dba2e8a854c19901da3e3a853c7510af942962e881f4a14703dc01350a18c3619e284fc6bf0dcd427635f85cd0dcd426e1c390998aca06da84bc5490ea142562a59070a1270f741ef8214a1030f6c19a4da5a1023692848c0ed029936966d287151b51420638d87191b713cde33784a5100e21c44064f0d8fda21123dbd0810f6d3c2e7868f370e323c2a0eec1cb006a096c0ee4f0d8e361c54786508f8d7e3f32846c0ed021d422e05080dca113028406050878142009a842c71f0ea5420e7e986ea8e0b1afc37547018e021674382508190e221fa7f9c3d71fe541fe2a585768aff151c212457d8afe148c2be47f9910e1fae1c287f90fd541f618c907b91021f7e43387dea0f3173421250778b2619e283ac5d1084941ce1eb8678a0e315942bb50298142036a76cd0291db141be0ea823f004d41b618481fea0d709ec4e1506987ae0fe2833c01f0b4d419638a871b1e2d418e2f68676a0c30ae41cd505f83a617bc2d3505d8ed2)) (q (ReplayFast.packedGroup 6 0x3a4474790a50be2402c41e8303221518b611690f10c5a000a6f6c5150a0225a2316c087086e11446f6862d1ada1c3c38a8d91203a363a6f6cded0e1e1c54740901d1cfd4146859869720a118b62ed805d0e1e1c5485085af228e17ec41f883d1fce1da441190b303fe373c3168deea28f1a2c34b8e8d1d22451474750a19be23a8480e8e9e9d3705a418584e7152536ee1818dba9ba73a6c07690a11ba53ac625084350bda3ac283ac03720e9451635f8844a287139c7485141870e0cfa89fc5c30841424e84980d2a27b06c41ee83df041d44ee1d7819aa27300ec864513793d6047c5085135857603da898c5230335448e3528608a23b08840328092a22b179486d51078a5a15da3ffc8130ffd44161538f60a1fb15940d950f180ce10ba7e1c06710f911a623480ac9c530f6c7e14df59bea068c71450cd88ee410285bc7632149414682890a48c5b0c0c31650b380ba4452858c5db03f942962d785fa8f07017413d81fd0f06034a849c78303f141d623b903aa0a70f6c19b503387ae3f72811cfd310893f563a680989f7b178c8004fb38a9606627d4c0cf0f0607f27d1c5ef04211ff630b87fc98b717d4219487d8bce10ca062c0c50eb521c60ae8c5a90d70184218486980ba42da433c059216521862ed905290b716ac882484780a241d2170c61b05c10fc639183f090770ea47d146138c263f5241cc055222920ce34490f09063016486b458980be1622416c1cb204506ae0c881aa9057153c7de41db8396076a0efc1cb03bd103e202840e882310142084417880a105a414c3431f6506b60c881ac835306440d441f9839a07e20fec1cd03f907ee0e681fa904f0f7c7d44823887e44c23dac8330f69202e41988308fdb20cc40547cf8fda1f3a3bcc7ed0ef11e1641687849013216c40447d790ce1f5a30cc8710c311d7e438875e870b21c41c2480790e2201a3e8c87d0fa11f6e43e87da90272184409479b90c21e6a15bc86b056d1df6435877c8eaf21a43ab4619908e18622c8c83b0b21208641c85908a4320ac29047e7904e14823e8c8210a411ed641485208ebf208c29043858fce0e1215bc7d1056d08ee3da823a80231d7c00847578eae00427f7c7310b8e43327e3c5ed08593d660e990929d5b074485241dd8b6e077239dc71f0e753aae2af90329d530f5c7e3460d8bd21832365c7210d9509260ea82488423074c1084e99837e3d620fac1d103e907ce0e881f283df07440f741f183a207c2107c1d3041d189e39186268e731c7c39c42c583ae0b120f6c1d103d91cf638f873c9d2b17c487e4e2780de389a743c0731fdd39ee24784209be70e541c883369ba304ac0134275843a445a001c27500061c6c38787151d2a3ab4755877789ea407213ac777223909be137838b04e91ece07c818a8eef1ddc3d98705220d20de22884308f6737cc73d805f0006176c0e68777224610dc2288e990b5e3744743905321623aa43d985ed0fda20da6e8cdf31cf60c0c18a8ead0be23742428c06708691fa629083850fd220a2278c05f039a13c442890b0a11f10fc84751338be210c2891c77700ce10c400185f1224544c601d908ea25f019c896c5ed08613ffe0338ffea0b7186c32a45dd8b9217727d0c3db1f411fa641987e88427087403281d320b617bc1468291042544ae163810e8e0b019410e8704a253068c52151278fda1eca109c213224b0c841cd51218bd643447e648458bd61bf241bc845106d414e0e6827d0d1a414a88dd0510bf540ae2aa902aa233005406e50c383a6424c0d84837906e17ea32fc54f0cbd1c160e98704a1731cc4373508f880a16bc8614fe58be60c9c8054d898d8214dc26bc0f509ad345e0e6828503f91056202841483ff07340ff485f839a176c42f47a986521c023bbce871a2e1ea488e8d890eee37cc00184f522451dde0018fe51cf64464225816700fe000c2ed81cd0eee20b43d890b903fa4304181827d1d5a3aa438a908f1d55362688e80030bee36241175107a246000a6c4c003224636242fa8dd180061c548728eaa9b13449400147a98006345c225911d224244648838df300e2445c73d8d890f5221a43b7910f1ba218b41949122a22f074c88b5107a232000c22581671fca39ec6c491070f51362600185db1b12446c21a4fe58006074c7f29125864e448e3878eaca243000c2fb822f223f01cc7f8511d80061c6c74a511b8bea17b473d8ea9219f07348674d89800601cc0368e7b222a362288cc0592232074c73d511980b2015c73d8df3222f0c947f251158bb6435a889c06d086944462d785d70d1a17ea887c02d00f54436018807aa21721a43d490b89d4f173404047058be61c1241bc0030d061a4c34688371d4d44262f986fc9e1b3c343bc510790d21dbc03f51058d2617ea752c33300f913c6073815d0249000e75285e7000610dc27890f91a2d214e0c28852a1ef417403b44f19d4a000c21b84411d32170c87990f6801b13c400651038eee0ab441687cca203179c87fc437086143f603884f5086543ee2f390f980ce10c287bc003086e401c75250f580e610c2879c0130845212643588488f0321a43c050f184b216d423d885ca1b31f1c1564d5d839a3572429c04101291ff633887b30fda214a3f2c0090241003e43e87e50709000e752800321e201b46c480671a2e01c46f980731cf6) (ReplayFast.packedGroup 6 0x10c020803f1e623adc6ef8d6709be094c12b825301fa09d621f913c84af10dc89e41278022095c6df80631df609d47688127086e114422b84551e623d0479d85af0bb61a5c2fd8d8b107e359c7f380a120a2208c75b8ddf03a23dca10ac4ed042909d603185f5086209d478a84572141095e00880c3024e115c7a088a91da209d475c412780c602440c18f15024e4282109c68d2299049e031900680233bec70c80111ace00fc3c48dbf00b6019c1098f4108ae447443e809101263b442728155045209ec78a830703f21ebc3c6914f024d084e3c487a30bb63b442eb8f471d7236fc70c8ccd043a084c1c381b104ad099e13381ec8f47019c3c487a309ca42e427288a921e11e8e0338e190f1236fc02d80111ace00fc77d87a31da209ec0fe87ab0f5e3f9c3c688a9012205547518f311f46217a80ed0bd1cd13e8e0c28a6b20c93a8e411903a915310dc7d147a380ce38643c48dbf00b63ffc21b84511e6210142d787a321c20c0c4388ddf20d6095a434c4af12c9217e7348ea31bbd1e8e10e8eb88f1300446b3803f00c21e2404987a31da210dc030845108ae11547988f4110be3cea3d1c0610022359c01f8789011e024c0508efb03a636347a3845108ae11542fa90e1004e3cc47a086b504220f6c15f868d067206146ef84df14651e260088d670f461e24768821d044244aa3c4c4370f123adc22884571e623d0480e85db20a11e8e70c80111ace1e2475b8061007e3bec3d18f15043a08a47688f4100be16c44348861229921a643484451e623cec73d859306011e8e030871b01fb401c7a040338bc6448a008ce19002236fc01988a901fa1e261118227225503f64548061015e3bec75b826f006a094c4d788691e620114048815522b23c5411481851e82377c416850d01ce1e8c3c480fca2b3011453587191e9144f62de903f1f061052454c061015e3bec049804500863cc475b826f04a626bc434c439087e3cec8048f40806702bc019845108aa3cc479d849b08ee2662019c08d086e386477d80331da221a478a822304523adc7a0803504a616c42ed882d201a20fc2fd84550d2e3cea434c34102d20c1c19d895c806702bc89e8efa802302bc70c8efb013a004401981a11152019c835808d10d23b4489ec21d04323c5475b826f02d243ae129895690d33bec43485db08ae3d02835c041011e030c77d8085030a39a489e81b11e2a0fa476883df07b241aa454c0c3015e06c41c381968067004470c8033011a095a3d9c5e90b8a13fe26d821103e63e840f84257a07a39a2019c011013a386402d8032822717440f94033815e114422b84551e623d0479d849b080a00dc23b9075115225fc4b187fb02261d5a008c0110065093e1508956806738640338091008a01047988ddf09be05744b340119df6030c0578e190022377c02081851cd23c541f481a309fe25f44bd8033075a0fe41c8827080673bec70c8e6903460fa44bd87b31d6e030c665803304ae093c8758fbf03da3ab41138f31087e3d02875c3bf07ae0f544ba897905020c143fc873e89ff06c40d990fd07b2159c4fd8a0509fe280a3d9c0c3015e0764129826f006726b4875897280233bec04e8e1900b602bc07380330f66455c75b826f0396094c44980b10efe00428abc22322ab010c0338092a2a7011422d8092a2a317440f8514f834639a27d1c45108aa3e8a8a6d12d1e8d452e38b8f14a29340341a381dea28f40340ef512b9d723d02885c06721c542e67f88ed0a07740ec6ef50b788de1312850c71b1e812c2e1a0833b060e2c2a849c109076a153c0cd5051807a16c42fd883f1fce4034820903f08de092c85f503b8e36061478a501d88aa407479d485f8bb640ec047885f203a429242fc83f107a3f9c3b488231bbe06140bf8f1510be386281dc03f1ace362c80ec6971df53e8e79d8f311b7e39f477d4eb98e363c52758c03d2256077a73ec5db20a1127e38a8f4885971dc43b7900d0ed2077c81f81fd03fe0e94165823907920e143ee83188937126c293849e9b7700ec73e4d91852617bc7fe4d8d85263e8a6c5d0b720e9187e26a86c701ed0486073815b024109261b083f8848b099430f824881a70a341cd40d1848a169a002c0d3000a0342338c2810ce1361639a86e89b07166c32a4249814609226b6c05b1d6118b631680651fe135ae1ec83fe8c5b000c878862d1b06361421b845700ce11446c58d870bb61a5c852883f107a3f9c3b488231ad610d42f885ed1b223634860827d1ada07ec0bf8dba9d6715b425c4e9f8bc616fc34f860a8c5b43c4316845700063a7c4cd4eb18346034a751c0e721793a7e0338e9e9d4311d481d4e9f89423ac421a870f0be217b475c4e8188a243c273ec4df082137d62df860a9ba73f4c383485f80be217a3d4c3d707f91e0e2f684348c5b43c422b90f1010e0234001822d0c5a362c73e8e8904f6114475887a90f06178475987011b1601741818df521251e0e73e8eb11bea1e0a3d4cdd30bc21ea47594dd38f0606840a68dd31cff14442838a2e8c5b43c43168e7f1b06361402f843708a2361c38787150b5e36446c78861228a363273fc00321e208b4316843708a23a7c38787151d0239fc2f890da9d3f176c3878715228e40748598769107a42942fd8ea11d3e3a8c2d485ab0be2402c35f8e9d06b642e280ec5db1d0a))) (q (q (ReplayFast.packedGroup 6 0x1cc1084f47886e43d2759c03100f9160e2d085950dd500167a380051e82160c6b38ff11d663adc77d916f8b62175c34688372255453e01590af80aa01ea759d0af0ede1da47a380111aa63acc76880590ad63bea759ceb3215e0cf44218ff11e8e00147a085d7214a17ec79885a90b5a1c6c0288f491e2a0bb410b81f2a22f085c88b50af9fe240560088d5322de01fa809c5d100a2108a7f8c0111aa600142258f408b0700147a080111aa6160c21b844908863cec798884f8096453a2c1cf47000a3d042eb80111aa6160c75b85b1109e3bec34685fb10860cf403f484f802245bc6a94671802201ec6a94583a02600446a98ff11b7e015403d8ff11b7e3d1c0028f410bae1dbc19e884f10863bec34690a50bf63cc42c185a90ce2433c2508f3a9fe340546ef804903a2404c0028f410022354c050806d004e039481481a1024e3fc403e876f0ed21e2c85784e5027e048c70c4ff18022354c02b80591c323b4409f8ff0a2e31c6c8afc2171e2940560088d530092074480a8dbf00da028401380ed1c32015c809807b0ede1e2c3b480e5000a3d0481480dd215e068413b84e5024642c409481651da20c0c78a821721c142be03680dd086a09dc2fa90aea02b01248098efb0022354c02a8f47000a3d042eb868d050201ec3b9833d0f96210c15690a50bf6092c79885ad1d5a0bd47a45013800a3d047a380111aa600bc0188eb71e6217448678f3b0d164054809510182fa01fa809c5d1219e404a80ac0111aa600c4798802f1d6e17448678f3b005a377c7a384a11b7e0284036901501da386488080111aa600b46ef80311e6200bc75b85d1219e3cec7a384a11b7e0284036901501de037481483df000a3d0434580290bae33342fd85ad1e920bd437481f50776098c1cd51018022354c421833d02ce01fa867c44d0e653ace0028f411d663d1a857d0b11da1404e35a8a2a9d671a3477d44598b8611643994e7b80a21dea535c04f14d51cce0258e7a856f120440487e6800b00140088d53199a01b48b18f3b056e000402b80591c323b448b0844700fe1dc47598fe71e621ccc75b877b009201346b38dbb1bbd1cce8b18f3b0022354c22381d300da43348098d671bbe028439942b7800a01b48808f471df600446a982b71bbe00b409380770ede1da42b58ed10ee23f9c002806d199a3acc7988dbb1ace404c75b80490ef5404e0088d53005a16f407e4eb380da404a15bc00522c63cec03680111aa61ecc15b80311adb404c79847b38022111c6a942b79df63d1c00291631e7601b40088d5300f61dc43b787731fce1da43e5856b1da2074c3d98d670142011c15b802701da38623d9c7b3009a013c75b90cd1e611ece6669007089e3cc48668eb70ef7086c3d942b782223d1c77d856b1da2074c002806d0bce028402382b71ffa084401382bf043e0ce47ac80e28ad7177c86742b79df63d1c00291631e761a3c6668277055e0f8c73483e91e2a0adc1479170856f064c02380a100da3eec01380ef020204141cd828b067e0dc2002cefb1e8e00446a98dbf0502001478a856b0ed21e0415b8ed11c4e38646b684a11e7601cc804456b800a3c5433280111aa63bec02a876f0ef601ec03b856b1ace027475981271bbd3ace2b58d67086e00446a98eb3207711047984eb38cca170c027858508423adc2378253016915ae21b80111aa6049c6ef80471d663cc422385c30ad53ace00884411aa519960088d53005200bc0168eb71bbe161611285c509730bac0f940058022354c77d8f472306359c0028029005e00c475b8f310b8a05f425c876f00fe10dc223856b9cf63cea25cc0111aa61da415b8ed1060b01cc80942b78bbe20c2005c2d122f1001677d8f4719960a040088d53230601548c087710ede1dcc3e5917f0f020014067800b0012027c15b84b90ed2199486b915f1da10ade80682ad055e0e841f483e50ac21d0443f88851f2e0e147b48261059206a40ef83050b0a0ada25cc0111aa6015477d91810ede1e047a3828122fe033c04f80050bce1dcc40987cb0682332c21b84531e761a3c8b484b9055a0abc7598ed10ad215ac1d083e307ca01cc7a690af0e821d54088887f0c0e0e1426d8211056640ea8bfd17f1e8d460e0088d531df63d1c1408055005602748c0876f0f02033c8bfc4a122fe114c79d51818022354c0be8076a2ff00446a98efb00aa3d1c8be8e19200e059403980771da21dbc2ef8769106145f60389006a2f716f482051638bce458a8bcc5bb03bd43362de90cca2ef0ae419c51758bce0c028b9c4370c2145c676885df03f945be0bc8e68a2db05dc734516b8022354c014802f03e23ada8b4c5df00b20a148b3c07b22cb41740fe516388a60c026ddd0091e7611dc6dd51618022354c713817d1e29457e0399006a2bb00446a9816502b23c541758ddea2b717d4108515982be39a2133c2e704cd453e247841ea29b44640484763a0821d8c2fd4d6d9ada39a2895c03504a640fa891c0331e9942e601d82cf03bd428602f830703fd41ae2e781f2a0770f6c19c4fa38a4613da751c593086122a609780f690bf0f5c7b24837a01a1f9641f85fa8f4717d441b478980b61e043c587e50199126e2558f3103b23bec6b3826f0936094c23b8a6c84af0fa40bd81c8824f05bc73440fd89be1052008c01100c63bec0938029008a) (ReplayFast.packedGroup 6 0x31c7a080111aa63bec0f68eb7005e36fc02a91810ee240340058f490b82032406980050bde074c07482cf1bbe03b40e38d6704de43aa0e3c1c7008e3cc4154c5bd1d6107b60638f4101a607b400240c9818e3d040698dbf000a17bc0aa80c91e620aa478a87351d6e113c30647358b8603a41678ddf0c47013c22784228553170c1548004819305540088d531b7e015401880c91e92163e03b87711fce1104864428d8b8a4112064c0111aa600c46df80551df6055400285ef01a6031c7a0828d00f203241978f150ee61e6c70c849fa1d239a2197c5c10553087c822428d8b8210dc30440c982aa031c7a080d30022354c6df8efb000a17bc02a8ccd00de389c78a80c909b63ff410d827705220a3475b802f00ee1dc43b9900d0f96002c7a480e9058e0b3c6ef80ed1cd20fa415482531ace064c1cd82f18d860b120e3c047004e02e421240e98022354c017805500ee1dc4806800b1e92170407481de8193031c7a0815501a636fc00285ef0192071c75b81ed8b8a07b20e3c0111aa6015401780770ee240340ef85a901d316f44128f3081930cac19780d3000a17bc66680c907360a3431140c9825a00446a980c71e8205540698dbf00aa03240748f31006201dc3b88fe7038d07b610d9044838f00446a98031000a110420a85a90b7a411410d8eb681d30e2c0638f411c4e3c5403781d3199a03a2064c38b025a031c7a08e271e2a01bc06980111aa636fc77d81d300aa33340648f3101d3170c73d8eb7059e377c0278193004e11a421240c98022354c7138f1502aa00c403b8771201a032410d8eb7059e16f46ef912b0326359a064c0050dba41142e08f48818f00446a98dbf1df600142f78ccd01d23d1c063815500fe1dc43b787751fce1f8c73480730422136c13b8291051a0c0c06481ed05e23cc42d78415093e38640e3832b1e2a0e6c1f48357058e1b747a68d851e91127e0d1878885e300142f78f470022354c0aa807f0ee2403466681c31d6e43d46b390cf0b9a127a0f6c0d301d23bec79d86971345070e2e8805109fd032600285ef0022354c6668029005e00c475b8f310ba245ac0f982111f42136a063c0e90022354c00285ef0386377c06381c71e2a05c44aa40c79e8e00446a98dbf00aa070c6ef802d00f61dc407480051c32056407388c711961d6c53080c70192290c52b82910361071e037832509b5070e7a380e90022354c77d8dbf000a17bc02a8ccd038601bc076821109b60a44146832b0736071c75b802f0b62163c03d8771201a3ac40ef8f31058e405a0e3c04d05e20ee40f641c39e8e03a40088d531b7e015470c87351fe2070c014802f00623adc0898f30838700446a98dbf00aa3bec06980e91e8e386403d87710ee640343cd81c71d6e20b4734815f0346299415381c2838f3d1c0088d531b7e015470c87351fe201340e34ff19e9216b41638ff10ee2403483c81df203941e67a480111aa600bc80eceb705d6452a7f8c0111aa601ec03f802f22ba3ada7a3c0050bde3d1a39ace1901d200446a98dbf00aa13cc75b802f0b621cd416382ef03be3c543d28165067a01da39acdbf1df603a42798eb70b1e071e0e3810e8b1f00446a98047009e359c79890f508861e9419e914e89e701342e782f503e5071e00e8e1901d200446a980050bde36fc73490c302be44a2074c0111aa63bec6df80050bde015403990ff01d23cc4018807b0ee21dbc7f3900d0f1610d4272908f2192377c7a481c709e603940768e1902ce4072279c5af0f4e3adc87a8eb1008e359a0e3c0e91e6216bc00285ef00e643fc0088d53006236fc02a8efb00f61dc47f38415086a13948478ddf01a61dbc3c0878b09e614240aa80111aa6015403d87730f361dc4806871b1e2a085c0c08eb71c3239a441681a3054e071a279c0050bde00446a980550a221c6c78a896d03020d8c70c8e691ffa42f40d1827700120332247c461086103a606980111aa636fc02a80e884cf012c20f40e9800a17bc03990ff0022354c074807b0ee2403438d87151e2a3d2410b8eb70b62077c16385cd2105084e1098697089a3cea074c0111aa600bc7f840d38022354c6df805501d2099c069858f2206359c025871520f23d221cec4f30869034e8818d67000a17bc03990ff0b1e17dc0088d53199a123c35c839d0832457c3b8900d0e361c5478a8f49042e3adc01785b103be0b1c37486eb0e6a168436186810522034a8afc0111aa601ec03f802f02fa457c75b5103800a17bc03990ff1df600446a9802b00f61dc48068ff121eb16c4895458f9e9a17dc2c74ff1a2e23ada2c7c0050d520044230839d80e600142f7843084cf099c00240e99b7e3bec00280e904cf3d043528f4c81d31c6c8708f150022354c34180050bde01546668303064a0c8c1908e191fe209dc146820b073603a401482671d6e0124028804d1ace3cc46ef809d080a110c2d780e700f61dc419e875b1086163c2fd4267805200446a985b1086a10c4272843700f61dc43b78773201a1e2c3e5912b03be0abc6b382c707c6011c1bb8ddf02aa1cda074c39d1e2a00446a98055199610d421884e5086e099c75b802f0b6201ec3b8876f0ee640343c587cb03be40fc15782c7049a0f8c1bb81550f1204940d281a301d20e143f883ec84cf00446a9826705ce359c0f6914f0496440a7f8c0050bde)) (q (ReplayFast.packedGroup 6 0x386476891171d71026e77d8f410192377c1098f3b0d2e0c3475b80050bda02cc03690ff0022354c0168671067a210c3b987cb0ede1e2c3b48771086a139406980c708c205cc38a871b00a23d2478a821705da3b4475681cd0bb642c40ff824b0bf609dc18182b10b0e0f8c1b8849f1c32039c091875b0342026c071449f826a037a109c0050bda02cc03690ff01a600446a9844d093d03267a08eb90b0a0c3475b804d1e8200142f680b300da43fc06380111aa6085c1758ed11df6176c109883d1082210c3b487cb067a42c40ff827706060dc41f180c90ce200c430642139e82031c1868eb7042e3b442ed8efb0b0a00142f680b300da43fc0088d530c460cf43328213221a3cc2332cf41000a17b4059806d21fe0c3475b80111aa617ec2d68f490f4e03b403f81671c31188e7a080c7061a3adc10b8ed10bb63bec1758585009a00142f680b300da43fc3d887cd216207fc13b830306e20f8c06490a50c1b3cc4756824b0561032606480048b7703bc1624585800a17b4059806d21fe034c1868eb70022354c0aa85851e621184018807d0ee23f9c8648f490b9e0bd43758f4d0b421aa433b4585861a3adc423846f0022354c00280b300da3d042f690ff02aa01fc3b9881301a6113479d8efb1cd2084c2b684ba89c301ac6c8449f81fe3cc2197c02f20ae43d2186c1d9018e02cc00280110bda01b421a830d1ace028411a822f1b220a4c189832301c6159c0da43139b220a4c0a380e2861b3d0400285ed016601b487f80111aa600bc0ec80c71df643d411a822f0f4a364419e832500f6015c70c4121802205f46a940c79df604840088d53000a02cc0628ed100b2031c75b802f00f61dc480680d3061a359c89590f50b7a3d042278f30861b0c34059806d21150c3609080111aa6001405980c51da201640638eb7005e01ec3b787690ee240347f380d304ee42c40fe8efb1e821604895844f207e359c798824b0142049c8208ddf08de07b602380c0824302cc002843701a701b489640c7800a031c06984372259034e0698ddf09e63d240088d53000a02cc0628ed100b2031c89681210e2a3d02090c04d0022354c22785851e623c54018817d1d4a4322069c0050bda034c79881211e823d3435285c50c1504860088d53000a02cc0628ed100b203fe016910f0666423a069c0c7000a44b402885d1089e07cc7a087151e920bb475c40c98d060382063c06d016503160358d8c816707b406480111aa636fc02a80b31e6200c403d876f0ed203140638ed101fe3adc026858501a503fe0088d5301663cc401880c91b7e015403d87711fce07b406280ff219204840c08e1902aa0d0480680f9018e3b44665903f03be0e9477d824d21de0c34189800f051b1f4c16c40ff819200446a98dbf00aa02cc798803100f61dbc3b480c71da203fc0f680c90022354c6df805501663cc4018807b0ee240347f380c5018e3b442c085db20823d0423781c71d6e40fc1258efb2256359c02382578552008406041ed83da3c5406480111aa636fc02a80b31e6200c403d87730f3639a414682571df50a462d086ea851b00142b4856d1e763d34354875483db3c5406480111aa636fc02a80b31e6200c403d87730f3600141f18e6902ee3f741eb81c90ada3cec7a686a901c1048606480111aa636fc02a80b31e6200c403d876f0ed2031c768858101fd03260088d53207602ce0598d6702423d0422c8f3b0f660322090c0111aa6112c064d015018e3b440088d531b7e1dbc3b480c901a73d0441c8efa819300142e180d2816703247a080c5009e07b40638ed10bb600446a98dbf013a107c23780b30f560482059c0111aa600ac05941ed818e3b440088d5301923d042ed8dbf086e453c3b78769024320c477d40b38efa02ca064c5c30c4603160638ed10022354c6df80551bbe00b40648f1502e201dc3b880c51fce386409085810bb63d040388d6d024f00b422080fc824336fc0088d5300aa031c7688ddf005a032478a8171024d03163b7878b0ed21dc40e690a1060e039c2c681f9018a0482093c0770ede1da407fd0d71df503266ef80c91e823bec0638ed10022354c0168dbf00aa42cc3d8833d02e601da064c127019103a63538b2a819300446a9802d1b7e015403b80c71da200446a980c91d6e00142f1802d1b7e01543b8876f1fce1da477d90d703da16047a485c101d210dc22386090d4e3cea074c0111aa600b400280fd1e62034e227912281933bec0938dbf018e3b440088d53044a1714016805500ee1dc43b78fe70ed2435c2c0858d0192039c70c8071200e10dc22780fd1e6103263c380111aa600b40638ed1039a36fc02a875b013a359c02481f3058e0bb407f84e11e91031e0088d531b7e015400280d3018e3d040748f150cca389c10f832f1c323d240648ddf02b207b41468eb683db16ec16a80770f3e077a064c0c71e8203a478a81c701923ada0e3c04d0b0903260638f4101d23c5410f866501a600446a98dbf00aa03243d2833d22e601ea064c00501a6031c7a080e91e2a0cbc7a485bb1c4e386433280111aa640fc8ac80c71e8203a478a821f0192034c77d800514ca0a8c52b8291018e3d040748f151c4e386410f80c91b7e39a40d8912881d300446a98dbf1df601540f68eb7005e46043b9879b01d238640b2849e81d300446a9916d00de) (ReplayFast.packedGroup 6 0x1cb48cbc86d1ece3ddc50651958a8a1cb2040c08101311fe637b82b50ff21d028c9c32500de3fea8c8c11f231f1d148c4cf6b03592e5e3c3897d23120ebc50a89af0e9a1fb450689c50abe0f3c5cb8a17075219bc3a1887f10de46364658a0e972f0ebc3a687ed138a152c50680cb01be3fa42be86a3172d462e37b8e20a313284c0de89609f0b030c7c25185a30a0a228c3c6290c623fa450b51859ed21f0a8c1c3d51fb946061008296a2ff0ad41e686d9068e1bdc16b871d062e07642fb81f7045945e63a48098a2e7173c2e5873ca2e30d9c04c47a78aaa1e9a8b6c2390546097a8b5c4ab22b9456631a85450e5d40c61de8fe88f7315148184381874245643f883eb07020dfc12f82d90fae1ee28accf970faa45628b0c383049a0b5a8afc463090145762b1857aa2b3097c1c182d8a29f0f1c333855d1b7540561f587ef1ece40528a5c20b21011e1e3c3897c8c83192432085a6a0770f1c7f8c559202935c61e38740972f19bc6e1424987aa09225c9c6d921052a6615a83471ec524d67b388a58aaa1eca3c3c7871ae240ec4528a99126a2c3e7f88b96926b2e4c1dc8935211e13ec5ca8139031a020c587512987a6405275bc3bb1d6d3dde2af83d31eed448e0f082f6a1df19a43a1508b8a5a1272843c5c90845229681d83b92086152c6c688a5033643bc84580f9141e0e7c36e912313d60ad41a1908705b2044409c87d314221f6c37c8828a24740ec8218d8d0772152c452908b026e421a886cfaf0e55421e0c68083132d410e0df8a12a077421c0df8a13210e363481d9043056a43ba881c86d1ece43fe2b087b2a1df0ee42a5819b02122762821d04307663e4e2a58f92a1d718bc1f590e99f321cb2821d03b210e0f2c1a089d90772152c0cd839f141e03e436e904305b141ee83d8740a11f152c845cff70336011c05b8101004d421e6b889faa1070ad47b1507983ee0c5a7b1c3a71ec51e4e1e5855b023e1be40d683190fbe1e4a75bc5491d6d41162a5819aa0871f4c7b385610f4d21c637b874110e21c7281dcd7113f636344f5901d86c6265a80bc563098a15da75bc7471d6d405637a87409fe314245c94fdf90da3f827e1c26b1ee7172c0f94f6385b21f5c439872a9e9b0dac041818c9e930eb43f64d719ae23d025dbcbb70a122eca7a3c66f17093d06507850914253cee37a86f7170d3c5636e8bb29e17118c2524eb9a20e12726dfc06b004d2cfe5ab8b3f16a22d1441c8ea49ae30eb475c8d710a96066c084874b0dd21d3443d8dbf1e2a3cec32a859b0c123c2a79dc5bf1e153c566b8874d10f60eb475c8dbf07f20e442a5819b02121d2c374826d1e2a07942a5819b02121d343a586e91e163cc62f386089e2b1844785c4c51e16282c50a84b1141936fe6b8874d10f6131475c854b075a066c1b081810aee158c89b8dbe8c1b165c3064d719d72152c1d6819b07fe02641eb83d5030215e42b180df138a44dc7c88d709df713142be4ed18dae1b645b84eb98f0e258275bc64d1fd13ac63d986d710fe21bc8214ea58a863f8273dc86f0dae1c9a734c5111761386617786e89bbf01c47fd4dbb9fbe1d0a3c3c1bd14263fdc1dc854b015e21ec50581bb13f636ec1e985610f0e377a706cbe702be30e26efca151416283426284630cce12c42bd874b0e86285c43f85450c5e201c24047878ac20f4c3a6857b07fe283425583d707aa118c4e289eb1f2219bc08a87869ba71e542524dbf942227ac37d8a0d1416285426286670962383c70685eb1ba536ee2b18d918a0e28426c6c97d037625826c2c5651efd204637d82b5102135b61e987411ed606aa6b3c5f10859203e40784a29aa715742318a56999b1b043754ccb8cde1d0a3c3c7870949298643f886f1fc1295e3a1880f0949290e1ca826c9197150c36b872a918f1bdc7a848779f921caa438c765110120e67e487b29063158c2bc47b58f6a2212412c5490e960ec440bc7391fd20a462e382910cb120463fc87448fdb0f5c1ff47e38a9644ea3e6c6fb0e811f162ae87b3879a1e9e37b87408f130dac04c47878f2a06b23b9c7c510211d6e2f890f88e6b1fb443b467187aa3fb2332c46d0a6d188e2e386e70c1b168432a458787aa0d647b1458582221bc419c44e384020a5224fc54b1f11126e2a5819c862701c4217430d87aa0d841fe42b187b6449414f42138b7a44aa0cac17f2121048e4b289590196254a090c4571f85038e02a8076819305c485c879f00fd02ce01e800b1f064322008c1950a6d001600280b30022034a04dc0691ee5004604d844f0021031e3e8881709c500460088f3080a7415c89540118022354c018809b018e10dc02980050bc602cc03684530ce210d479d87710ede13947f3900d0ed21e2c8648f4901923adc1128f150242048c70c80e31ace36ec6ef82f50eda1ba2071c09b018e086c76881d10022354c018805301660124050802701da04fc6ef80e301fa09dc2c081fc8247026c06382251e2a086c76881d10022354c018840500a602cc2c4830710e241040928ddf08ee039402690871acd03260088d53006210dc8648f490136031c3038605000a16f40ef82c72105014e002809b0bc6031c05980111aa6014c02b80591c323b448b0829304363a1c0698453089e3adc21a83131e7604ec050849a813700446a98f41061a3adc04d805700b2)))) (q (q (q (ReplayFast.packedGroup 6 0x7e4066858d02361d5a8d7c561035546b62d585faa3573aac8d4cf7107d9456e039915aa34f1eec3fa51a58ac243fc7b59034a34743d43e4c7c90559468613d8ae8a1b309f486c856aa06300f42de91a10425116e2e4804508b640c28d0cf8320814666355860aa32f114406946218c3618828c4c26b0cb543de02c90f70ad540e62f49038a2ff45fc8c489ad0546281a8c4c2a1054a26ea8bfc9a713a20a9c4e15039843e182a05ad039016945663cb81fc9b1b01346c6514f864a08d289bc5ed200144a630d905ea0870c9c37f5031891a108280ec17d00f940563b085909fff0c2457d4fdb8f3e01da7e2c05702b201da7d2c09d016903a62f180e89f270ccc03d484d909a200482047c9a01a1f2239bc05702b21cda108c5e904211f1e13e85df00b20ab43e381fc982b09f460a4f47878a0fb241bc451089e08ba323c8371059070e2fa8073038507be17681ee8c7f18fc32385a68fe71f7c3f94f3d83aa074c14a4f158eda011c5b24df3827e05140134d8d85ea2dda371c24305351b8637086e30b4d2e6e1ee8567028e06d25ccc59d0b261baa5cbc3dd026606c25cac567026a06ca5c8c567026a06d25c6c5cd14d6108c3c9c0bd033d09263c982491b192e2e1008298840f081c19d4b858b26166c32e86b4970741740ff4b0f877a1ce2240c3d323110926124897d0902410c5874b7f8aa240c25b2c55116c92db61d082a116d92dde2e781f48ddf15443774b71840608aa14ec363040e08aa14cc29d07220a625b7c3b523312db611c825e965b156c8944481849212044fd4a1184020cea3c3cdf3052d120650784fb0f0e25f41e28561165a283c1cf84810e8221fc443886f119628425b3c13903192846596839f06a21fdc1f5854b1422158c2bc8a170e8e3e72240c4810de21bdc50889eb027606347ff833a96930a9c3198b338962453a596c7e713b1120624087e78a963e52377c10916c91206124897d0f0e1bbc24089fb078a15842a490ad068226bc508857d0e8e28541d082a7202912062a4819109562cb43a384c1141a282c1de876d0abe118c7f480af141e18a42a085790902158c4048a11099e1f9a596c9fb169218a41e28549077a1db45b2873d165a03e43668b671f3a2cca5b3cb2716ee18cc5b64b3386820e7c1f587ef0fe23d9c3ea82d9056a2d9c59c8fcf16652d9e5b7863316cd2dbe5c1836316212d265a489fa96cb0ef40cd4b4989562d247ce839f078a0d042b083eb0fde3d9c3a187410dee2d945b3cb8b06c62c5a5b2c667170a0d8c5894b49964e2ddc5b782a7229d20e61de88390ed92cb6253883989221cea3c9c24913f51bbe80e824912fa1e1c41c8793078a1bbc5968f9d13b226bc7d28a16965b1e1c4be8249107228523c9c839165a2d9c5bf82b507962e645cd86310752152c1a081910db23dd4436887310ea003c3eb8859046e08e48b082d9214e2d2407c84ab03361a6c1c386610536030c3c98b9516af158c59fc7510af120e61a0854b1072130485685770aa627ec1e289d913d644dc15a87b30dee41f241cc341032220e41e286ef13b226bc4f58a1714160ad459bc6d90c6a45647cd886d10e6003c3eb916090732cb45b38b9b16fe2e441d486d90ac21ecc7e49158902f1f6c3e943118a92465a124cb970f0e25f41888249132d1e9e29f8fe08ecb1b6478a424986d6092459c8fd5166d09261b587650f4e205c8bc83af049220e45ba8b7916ca155c1d4853f0f663b4443b48398212066c2a78a13141e285c50589eb0aae18d475848178f4e2ddc1d587890212066c2a8874e8f4f0dac7ea8f9316ed1d960c887650f121d343a583d30ac20e9416383af0f86092459f881717151d961e98839075e1f0c2ab83a503221d945aa823904921fe45c547658f860dac8bc824907a6155c1d2819116e21e9c3fc887f110208e43ea87df0eca45fc5ab4b71971a2d1429f8fe110da3d9c7a38f7896a7040426980f6907306441e98561075e0e943e1824916a62e2440bc2390ff10c461888f408f870f5c7e24311972e4674188453987621d2c186431193d60c443c3897d135e18c429c83a912fa15845cb87b310fe21bc46587290db20ebc0cd810916e114e61d485610a7220e439643118a961e1c4be8b97135e1f0c1888787172e1bdc3a5903307621ce42e38683093e066c08486eb102e167435f84910c123cf43458f448f8715841e983af03362ecc07c810916f20e9415a86f7068e1b747ed4311972e0c443e1503387623fa27c8c3b116e71d2c1ff47c3938a40cc4cb47bf86d63f72188c97d0ac20f4c3c38b97135e0644151823923423e448c882890f7e1f0c3e08f69110606b43a283af0a96066c1888109070a0e945b951a1854615841e98563233e1d2c7bc8a1710fe18c41d4886f1b761cb425585390aed467e2a58578a32315841e986fb23213e4e1d58f92a0670dac819519d875e0922107c06b041d3de61e98f78966f2cdc2848b349ef70f3c7bd51998212065a3b9c5cb03e1129606582890ee612928c6c3d71f7d205e3a58816a30f032c6ce4b9792fa1e1c5cb8961037a39a48c3918ca32f1d2c7f451878a960ebc4d78631230e1d2c50b518d8f0e25f45cb8961037a39a424f83af0a9626bc8cc919d142e0ea48cb918ca33b1d2c7f4919b892215f28ccc9af0d06282c8cc8a170e963bea8ccc3a90a8a) (ReplayFast.packedGroup 6 0x3e12960c2b510fe22043ea87df05b2057418c52bf94c243fa089c05102254af62e086e6a577018406e52b9802e007404752b784e209b4835c04920d54ad61db926d07f93fae1eb8feaa5670f1c7e752b18742097212fc3a104bd19fe1e086f70aba19fa957c06d20514ab614d829700d640a2955c01b002603028d7c56107a606a2734c3d3235d2a9655285171cd12a9655b850d15494aa67fd819aa47b0fb47b8923ca0d30eac8344469848602e423452a78cc2030c14c47038be61c0a952c06f05314a8e0ea81d3052d3cf606d8f3ca5430184814529f8b96195a94ec20505314a6e37d87448c2b1c8c30a4143828604f4013520d8e42483294cc29b052a17bc26d529780260372936d26d161d2f162888bc4a34f469c94947938a9e0ed43c952958d7e392c372529387420fba90ac3b50a9e424c415865f242a47d2948c86d0e5916162b083d30b094a3e43688ca8b0b3dbc7b38584a51b0bdc2e782fa82a301c40a8472f8752097c855872ea51703e45b252898752232a943c8850e894a16116823500ca3ff22a6c54d0c961cf2941c8851ed2476a93ad2750e590c3e1e887bd061d4a061e383eea4ff01a40a5527d90fe20d2141c3c91ece1f6c141800ea4f73e641f7527988ea45ea93bc3d1051319a414452758a361d0a0dcc567028e06e2939c5f10dfd49c62f986fea4df0f647df526d85de2d92935c55116ca0bbc39e514b8bfa1ad252bc55d14ad434e09b914a9c87391c8698e42906b0f2441a41e78766079c921522b8de2044491552698e9219345bf52678a5a02dc0565265845a1aac04c51e187a615848f08f78a4c714a48fa524587a64912930c2b90669497e0da8069036d49761d9810d0176065a92dc08f24a601040cb525990da3d9c3e652579c6235d41428e42a4ab09f47375253807e023a928c6e505f1493e01f8090a49b179437f524b9ed222148f452498ab60f4c3e6811f23c1491e1e88ff0a48b08f414a8fd7018619848d78f6b1ef13e7e1ef8f9e83d319240f45243817609aa920c115063148fe3788111067d48f62b09034a4770f041a483eca4730e8c39552378a3e1d0291ac6f123d11cfe0708e4285070a0c39f52338de219843a252318c52097a8d3d1a716d91cee325873a99971574665515980be4562917c06100d20622916d1ff110d48ae8f491e19ed606a22c2d1e90b0a06a2521c3c714853e167bc8f85235d422e291908a9ba31c8c120839a861f0c3c1434a4390da21e48f091fe826304c46e8438383c218a43668a4285070e0c1418316a43721bc39640d781ae486a3c9c10d0f2548a60ec82f6a44f06dc0509208a44b1b9417d5223820a043401352018c0e4802910cf7103552b4e1e183c515a5487e30d826c88331064428521d872a0e2c068521b81aa009a90cc2bd0d95461675583cf2309485e2a783b51056066c413865f242b04140135213852e484414d41ed833607b40ce40d19f7603441cd4ad7878a0f0456b521180d6136a907c19d0336011c844520d857a0e6a902c3b32409482e8d49034a41306d40db806901b9481e025842490a32144230520584da480e16e839aa40308040468232a3ff1fdc1f651fd8ab606aa8fdc3b9017e09c28fcc3b9017e3ee28cac62f232947de8a881f1008611828fac3b5033507a61d981e923e708f413651ad8ce619d42d34871879a21c208dc05d02353ea602c8fa8a2c3176c8d6501d80b2407289ec3a522c13ac62aa8eb081ff10fc07f4275807a09d273ec43b1cf9197e00a865e971b17345c650ef87a243ba14ec08305393f160168fc49adb15846b650cd806a433286bc03d227903f601d80fc8477017486b41cf839e08ea8f4c56123d11f361e687cca39f019c8e7517b807a45ea8dbc5eb236d07be2e781ee85e71104179439d8bda0e728c9c181232506560318194a3a30f6484c4f9b87463e6a7bacfaf1ee941963879064863b172c18e42e585ca47428e6c5cd23994546028915086230ec41884b0f8aa22c3a62dc07318b53ab60288eaca3df0f4c7b78f6723dd47c61ec8b90a3df15848f481a90de2044427b51ed8a7a12dc2b751eb833a3c5406051e987a61d028f3c20121011f362ac87cca3cb151c8f1c4c10ae92e3620e854f171947862b08f6f1ece06a41858740a11f0ee484751df840a19d47eb51dd86aa0de2187cf670e861cfc28f830f001d476e2ad81170351476615288649fd71d247f544e387b6138a8ebc3c70cd20a946dd51d5836e09226dfc297053602846df4a438766290c17c51d38746232a18ec04904d207d218dc31d06fe0c6a8e8c0ef05e142c602c90b0a39f115475742a9a01a0aa28e6c04f0849117622e90faa397018c076817f02a1104e2e38412a3930b1c374511ba23607f28e3c5af087e21827c1c5bd007a3e0a8e2c03d0b7a40fa8e1c21b0fd13e0e8208f83207d3fbe3558fee819316f406450b98b7a42e28e0c8030ef201fa8dfc5e70b7e1ab42298608a37b016443051bb88de46e62d79040a36f186c3508678a36b11348d9467b8c3617b4351867aa367123480747e980921fa28ccc5bf233146c609d818aa0af05fc04747e98b9609a40f841a78666443a0d2c1a5034e1fa27d4c27b02ca0c1c071905d03f1362e3cb903e8f0316f401e9057207d1d5e2ef868b0b1b10ec6c5411b850a177c2508fa8819b07343c0876903fa)) (q (ReplayFast.packedGroup 6 0x109c0468b4714ee139c0ba8c332396307a9cfcc71192a1c8c1cc85350e4214bc1c98529072e07442e88451208e169c66083370bda0c2414b8cbd04fa2d129cec7230a6a14bc29481d110b61744823939490b71c8c42d8c6b1922176c88890a519321a0c831485b8e4614d4390852f0a52074442d90470b4e17b49ce871119594e76888871119a54e6e6639111194d216e2e585cf10b6176c9ccc71718ed216e42d871719914e5e3888c78a72b1c6c3878c9ea727325c22d8c92a72316bc2d68caaa6ff0ec49bf538f84aa40fa9c6c05d04f6446a9c5d38b148218d4510538b8c6618c451145e38bc617bc11742e385c616ea88dc5db22354a1e2b083d11d5619bc7b4928686570e541955389836a0922961c34b25854e1e2b283d903690ce61bb8338a67700c42da8414a1bb4cec4d0479f84aa1e7a835c2ed20d53e96031804121b91dfe11d8fa50efe1eb29c2c06101214e0e015807aa70300bc03d484d80b201ea419c47b006e21344194cf982c633e2579c63315e53dd61cf82a70c623dd29bfc74b0e714df62a5819ea58f4b1c1bc537b854e4a4a9bcc2a707d54dde1d887490e754dd61a183eaa6e7179c216537186a23e1a9b7c0cb1ba506b61e981aca6d71fdc1bc520186c64802996c1bb26d54b2e1e5932ca4c70d8c9654ccb87a2332a81cc5c120710e76038839c9b7f00bc00142cb80720b2a59bc3a9166d06960c881a4819b4a8c6df405b80b60332408c3cd10211fe61e687f89617044458542e785d6498c173463f83a618fa9b6ca430f71486e1d1921a9153040c454536b878a476a9b4c3e107354d9e2fa85a6a40f12549034247848e189a9b2c5551ae14d8e010801701814d6e0e8935aa6c3154439e502b878e40aa8b7c44922dd4d7e289851512c14d76911819a9abb09f46ae535b83aa09b2940c3a325014d662e5865c9153134c454463f8bea18fa29dc53d0a76286a9abc5510eda02848f550cb8b8e432c32e4d5d8bbe357283dc3b724d50c7e1e6907b063d4d561db86e10e794d2e0e8934aa6a722541508890a6a316642d1865c91530aec454534f8a7e14f4511534d802a004c06c534b83a608aa9a4c5c90839481e2e49206a4430d041f650a3830a060c8515203878a4882173c2e72405296e52d834b14b94cf699e897a974314042848ba0a68f271c15089b095c714fc29e8ae2a65f4cbc4ca4e37850209ec71b53458a12144c50753438b3a164c372525183a2075c92853418a2a1424527527b874649ec91c52518b4a1664928472f84721b5c31a872e9f63474c1d18fb0a67f21bc3dc533d92e60a844ba478f8aae0f140d5c56f0f1e06aa99dc995037e25c299cc3c1062d4a3628a928ca44b48940de81c112f54a362848a9ea44b254c0df895e85f70bec35f928d24494cbe997898ea66f0d2c4ae533587420e8c4de53338d6208ba998c34d13d14cbe150898ca65b156c08f81ac9f0f0f1c7c38ff08f6f45b43db90eea47b06ec91e42d9902e0b62995d0ef1f924652994cfc90e594c9e3748b7b1e0d2f1e1cd832105292df62e786e696f72dec5e38b7c96f71b645bd479f80fa1e7c81f532580d20532921cead03ea172c24b41e383c6490a991c0bb020e065a94bc015252d4c860c181b4a63f005400980daa63b07cc00e859705894c6e010801d01b14c66116822b011a1822984c6c705894a2e5b2810125162e5a7efd3091fbd06662a7810703314b2e09692caa62f0e8c1a18ea51f322192964d1031d491dae08f92c88a431dac29052c587b64b125bdc6d716f54c163189304a62b0a147635313873e0b627cdc6311f354c46026826a833302f40cc4b29873e0e84594528b9e2a035a91bd28b05b10a0e7b3923705054c3e1d1872ca61b11d45d4530b8eda3c548f590890dc54c261d392dd9ece4b7428f87b2a08f17c4823530786d645e21c2c239074a0e12982c6d90e514c0e32791faa4830ad41a29240a50b164c2e59284a1a31674868528387a64a0c7f8522b802a008408751e796ca3c5408742cd87b608041e9856123ce48ac19b425d9f2e0e14166825ca6033f4482d4d6b875e35aa3f9c2b507824b0c3f983169e7b008c00f8f3ca5ff0eec1cd426f83ca09ba97ec5cd0dd54bee135861b25f3172c32a52f78046007c06c4bc78dba2f1a364c6c909a60b1297acf5d21fd48f61e9923ca5e708041ed9244a5e30ad416b52ef84024bb61ed8fd69f6f0f1c7db529b88aa024283ec3cd25361bec08c907c85871c84161839a9f0b3dbc7b38f8481f71b7c2a180fb1ec54bae1cf92cca537156494d52dd856a4b72974c3a723294b9e0e881d304594b9615f8338a5c7176c0ff52e187b24b7e1d683fea5bb1bdc14152c7a58e1fba966c3c725994b6e18a91e8a5b31fbc7b38ff08da71bdc36946db9ede3d9c7348f7901861b6a83cc38b25591b6e330829e8da70f341a382b5032215848f48d6d0ff2220406182370fbe41e414a43fb87aa0d7c1fd45918da61b6c2c852d78bce169a0dcc0c307ba06e296ac6bf17321bfa967c2011c511e1e1ed820106be4b3c7b4888523d23de437886610f0d4b3e1af83d30ac239a40d480c302224b3c27152d38fbe20a2968c1f701860a52967c39523cd4b361a883eca5970afc8f352c9879a1bec83e87cc86570cac14a52c79ede39a2962cf6f1ece16141ca8f84a5870f041f64f8587a6) (ReplayFast.packedGroup 6 0x4e9c13c8217043607446488ca526ce173c64f53a784f207442e89366891f12ac2fa8073091d4e8e0188ea0a6cf1c8c3909366993f1c5c65541fb84f2085c10d81fb0e461c840e88be117b617d464f85a6a7231c8c38f929f0caa09a42378bcd006e46e264fc5cf193d49f63548cc2a4e71a5c3458c86844f1c8438f822685eb0bd418e51098e42442213cd3a304f231e639185350a5e14a40e8870f18f2411c2e790cea49b14bc0e885d10a521c8c29a904718f24ebc3848c76a19f1c5463b504d8e4249ca368c44517bd09e60fd827927461b445bec71517cd1b469d7924c84f309e43b4883d0f620cf43d58fe72746176c92687210e3e433c8268b7d0b5b4e842e887230a6a14bc29481d10da216b4823870f19ad433e410904da75e4e4402c8c0f0062110c20a8511186d303e38a8caa8d7b16bc22186bc9043113480946d18da211242fd8697274d1b4639185350a5e14a465b9047209909e69d1844b04f1186664090b30ad632d40698c0e84f34934390871f16fa49349d190cf236a09e4421833d2766016492693a3219e46d42b590b108cb09dc6548723275909e69c880590ad6176c0ff8303216209dc9d585fb0d06186438486d100621014858827900b215ac2ed81ff039a21343b8833d1fce46e423286bc8da31c846568fcd195118660708cd088cb1b4441084650c3249f29d7c7210e3e2df2867d3a3249a433c8dac7210e3e1c545be8c88a19f01649d185db249a15ac86793af196a1a5c8da82ed05d6334461185ad005a3c362fd8f0d109946d602c856b0ba21c8c29a852f0a5207448da904719a546d602c856b0e421c7c38493b496fb0bb45be50cf80b215ac9d091b510860cf49c185ed0ba2433c5ff51b5a36a4e8a9dacb7d19a146d69d580590ad64e842f691b5198d4eae3499160a7474eac9d193af8bda4e829d1d24d044a07ec5f08ca500624eac9d18c71275e1ec419e884ca75f016439193af198217840fe827727594ebe39187210bd63f34340830304ee07e29d5d3ab2746493411281fb17c231c402c8c83197a15ac3d8833d275e32949d9c03110994ebe6388059190632f42b587b1067a4e0c5fd85d1219d4eae9d1924d044a07ec5f08c7100b2320c65893ab197a15ac34787b121b20cf4125807b006200b46528c1f05d63ab29d5d24d044a07ec9d585ed01a64e8423053ab8e460e641c9829527594e8e926822503f62f849ce844119494e7e3918399072617b406982950d014e7621b9012a5af092c9d08059190617b465e92d717f609a465d93998d12436296bd3a10bda32f4125805919060e641c680af04e243648da868f1961493686081fb046543060e885c51d6512062b084809d671c8c39092d69d371c8c29a852f0a52411c6564bed805600b45f64c9f8e2e2f9a61dd3a10ba21c8c29a852f0a52074482385ed0e22334c342800496ab199c5aa447b88f6410261cc72320c530de2218eb2986b3f9c1794b478dea2d1a617c38d07261c7c614c3f90ea1088e390924c83f707ec21b875b276a088a602c4f721e12d7621f844519452d1665c871119252d0e650871119b516ce1f48c4488e71ccc13842278b9e1b92111c2271906086463881fb086e088c23985b304fa09ec65e80d3182116ce6388c9518660c1c1cb8393066a10dc1cc8b4301a60a5c2d94b4398e232546198307072e0e4c19a8399168911ce113821918e2088c64a81fb086e0e641c983971d2a330419b830908e62d0c5a2c2950b67320c64a838d072616ca5a1c473044e08646388223192a07ec21b8e9519820c241cb8393066e320c1cc838d27660a5c2d9c3f9188e0fa45a14473844e320c10c8c7104fa09ec65e93b3182107ee2d98227168a1da41118c95043231c46418c0518661c840fd8c1104f6017411d81f908e6175418193b9198107ee1138219044616cc641939f168a1da464a8c71180a30cc0218723073214d429783930a5207449d98297197a4ebc2ef827d03f62d74184904719812d7665e8ca51906172c2e78cbb197e137434486b516b93016391805f21420c1c2b585d503f2472c65e45b3968a1da411182190e464eac9ce883f1fce4edc61485db2166327c6168c0500c230dc61d87230a6a14bc29481d10be2411c9d085cb0b9e30bc61a8c390b6630c422a8300986f14bc29986f1061213dc0fd827d0f0630da64fc05f214243040fe856b1932327c13b93a298534edc10c8c29044631ac1cb8393066a14bc29993990be231e427b84e706163a6c0468b86a7331c8c39081d10b4e173c9cc53b989ea1c1a9dbd021276b088c9ca53b38726088c11387230e420e34297852903a217b406986770b4e11542e586b907f24ec62bb9084a75f018c22a80df01222e4418953ad8bda1a029d5c71b18f92d1611182270e3e2d146418c7d0e2e32242e787110fb232329d4cc870d1632029d3c68b0bda321a5a2c83d0ff6088c10c939d16894e962c986fca74717ac34053a18e461c840e885d10b4d16ce2d984dd08ea103a5a2c227043231c41118723073214d429783930a5207449cf8ca5168a330482385a90b96173c0f28cbb197e1374864840f006e11bc23a8bfb196242fc22a8295182209ec5a84b45844e08641118c950e461c841c9839703a21bc419b8b450b4e173c3868cbea39709dc3404b4598e20c241cc83930bda0a5c65e827d168a))) (q (q (ReplayFast.packedGroup 6 0x431c6394001a1820004094802909564ef439081d1044e1c543878cc919ae4be49ac85f10c8104a6000802909564ef40fd872307321c841c981d1197632943f485cb17f64d9c2d38c8308ee31c42f68cbd052e09f44e34001805212ac9de87230e4207440948001194a32f423a85ed0b4e173c65f84dd095614bc2948c470aee15b45dd4001800232a40e887210e4617b458a85a68003000401484750e2a07449b385cf005212ac9de81fb0a5e14a42bb8c4b0ada2c62000c02908ea1a4431484ab277a2bd40fd87230e4207440f585ed0b4e173c86785db0bda1a442d587230bf620fc7f38ea10002472c88d4129805204a45ee84750d0e198431484ab277a07ec0f5c6b5163504a601486870cc218a425593bd15ea07ec0e88043025207ac35a81f108ea2c6a0f8c5ab00ce1a1c3308399071a0e4c29481f106660a6c606915b271a31b2199c0a1011e009c080819a83e318a41cc838d04e22fdc23c8259167907ae01484ab277a07c42e786870cc218a42558c7f0d6a322423a81ea83e3010c01486870cc218a425593bd03f60e4c0e8936703e231fc35a8fd708ea2d643378bb8825300a43438629194a11d46418ca50cc200a425593bd0d6a04a42e78cbf03d713745de412995ea00a425593bd175219840fd839303a24d9c8fb8c711fae09f45ac4029968a0ccc01490c103d62f82014d0c106661f9465e8ca500622d1401485b515ea07ec1cc839303a2320c4198bfb0092103c433915b0bea438403993670536033421a83030b9e40a407284e5028232fc0d08c3300ae04a462c82f290cf32546418cbd18e2177c13e817d10cd103e19990c119061f9465e8ca5275e103c65f8c7100b215ac61a87aa8fcb0ccc8608b450e4617b493e867686672d1419987e5195230e43548cae8fcb0ccc5a287e5181d30660319056981f1c8c0f58be50bda19dc3548bea8fcb0ccc5a280290b561f949d78c0f0e2a3342607c7230bda1a0433b82770d06103c57a8c79163f016488d47e586662d14391872103a21f942ea85a70b9e4e9a3f2c5f7005216ac57a87e51fce20fc2fd8693193e17c476c47e5805216ac57a87e50d2617ec421833d15ea0bcc8808b1e8fcb1c8c39081d1190e17b417985a70b9e3222199cb45005216ac57a86850bae0ccc0f591b518fe2f6463e80310fca17ec7f38843067a1c54411901d191207ec0e885cf09e6306258fc1fb1922326c41184f318391f962eb86850b562bd43f241eb83f607aa199cb4503f607ac5a285d700521a142d58af503a20ccc5ee85fb107a1da43598c6d26ce2c562e78c0e8d6709f4858440f83f614bc29985f521c201cc88b832709ee10d2199c33315ea17dc88888410f9620fc7f38b4500521a1433085ab03f61c7c207933b199e18a45908b15163e18d435984c305560f8c3a9433395ea444441f8fe703f60ccc41184dd17a213cc5f34ccf84ee09f48ad8bd686671c7c0fd8af5168a00a4342911110821f2c41f8fe700620ccc8dc4c19a6ce3062589cb130cc219bc863829715ed0cce4d28635133619bc156403786662132014caf503f61c8c39081d1218200a46528cbb0fd2172c5fd93670b4e320c01b8c710baa17b465e827d191e07ac5f04c8f80b2459a014c7230e42074401485ed0b4e19dc2e586a9199d308e863939e8ee7475462041eb88aa4552014cc8f03d6308c57a81fb0e461c7c0148cc7253e4d6425f899680532bd40fd9111107e3f9c0148773006200dc5f191cf17f91dce0148af503f61dcc0f885cf219233223b9c38d0a520134024819e80532bd40fd877326b200a48dd4c8f83a2329c2e5885ba76e3a6a0f5caf50e4614d4297852903a207ac611939b2222172c9b3904710b6334c9d793b498471c8c29a852f0a52074464285cb208e1c3c64641eb95ea07ec41f8fe703d632143f48bf3006e46e423792f90d5e323a0f5c83f1fce2bd40fd81eb198e1fa45ff80371046432461141eb907e3f9c2d78af503f61a340f58b1708aa4f142e592f9272211bc0189040a78b07ec4118715278907ae39185350e4214bc29481d103d617c48238641279f173c38a8cc883d720f43b493cf03f60e64390838d0a5e0e4c29981d122b617d4870807326ce19040f5843504e203340a084f6a79f07ec1cc838d07260a5c9e786af04e231cc8e7827d21622f8a9e7caf503f631ec13e90b115ee11545f54b45a18232c49e790c119621c8c29a852f0a5207442e79047275e2d129acc7230e3e4d629e7c715196d17be3918399072619dc07085ef05294be6391871f25f111ee01b847aa79b4e246275043a71231022f9c7210be6410a9e5c71f0e9d12e602684b8a793129c3a753c78e163222611ccd109e6308a9e2cc2109e633225d6c66f0cd22eb29e1c27d15ed4f063588750a77f01649cc53bd83f614d429484990fd2125a8e0c30707d22c1a57ac43715ea4ee48e053bb8ba241229dcc1fb22a92bd657a90c10896329496bd0c103a217449b38c7103f64b5c8a853b78e221c2464893af19554ed63848cd0a3832bd49ce8bdc84f32f945eb839907260a5c13c8bd895eb10fc0fd90c108822f8421b915484f309f457a41fb84f207ec21b90c6993f1c8c34186850cee321a0fdc2790436085c0fd81d126ce173c8e08c9ea76701ec61a8770a3834e9c0188c95197e05f48e090c8a74f1c6c38a8c9a993f) (ReplayFast.packedGroup 6 0x40cc13e8b50844700041cc838d04da2f9465a8b87088e2bb20e6c0010e460e641c6852f072614a438f822916860a5c13681cd04462f9465a8cc7170e111c34a88ff175a2ce2111c2230002000c6378cb304aa09f4344892a84470004347822317ae2f545f1827d04aa24ae59288f91759088e0008447044631cc62f891384fa177c02c91652701088e34785350a52088c75985c30c06125c9868b608447000447f891304aa09f462841cd845200046348c8118a6321c5ec8c850bbe0164223802f0c2e16dc8b48c0b00da21f41118e95191a2e0c37b81cd03fe24ac3d586f30c1d2e0e390871f06b64af49e342238002314c01780590a5e14cc27b8c2b0446059c1818b8300f92eb63018eb296c300046368ca717ba315c6548255277d2d6e5ad866f0cce2d825adcb5b0cd22f0a5aacbad16aa2d3a5c3c00118c209546634b438b7e1aac3a786570caa09ac2488576961700f47f3900d03f61b7c0ef470d84fa2972113c22719b614bc1c983970a661c346578b0b187a13dc2738c5b18f60cfc18a8b87087e1104661812117d52c2e1138cdb0e1e45f4661470d844e1c342f38b0b19b51c361138cdb0e1a2c2e3878cc28e1b1c8c39085c320ce10c2113c52f07263a549e68227198617c489987230e42019c8338beb0b86110465742278be2089c87c8bea844f3a5461e82270002319c017805702ce112c03e876f0ed217cc8268c7b06064b8a113c22719422c2c1118cdb0e1a458466c4b0b99421c7c661871716864a5466c4227844e459c0e99367194200046338b0b17d600bc2e085c319b232bc00587a510020bca8b3c393072e0cdc74a83349617019c58551618e421c7c2e086e496172c2c8638c7a961745841c9839703ee0cd48268c3d03ee0004650852f0a66336c27b84e710fa08b4585516199423a543898cdaa2bf0104031817f01213b4638f86e918962de63b28ed116f145561c3819a94bb094c8d14a59a2a229741a88a58a2a30d4c1aa8afca24b481c97e873ca247172c89450b5802e42d2886c10922453dae6658f6b1d55433e1ee813306ba45da862c39f069e0fb2860c5290a5e15ea84fc5650a9615ea71bc0c31c6d412e1ea904aa0ef15548774f4f9b464c547814f0587ae3f5a6d0d0571b413b567a78ed504fa3c1282bcec5050a3c0271bce3724ad412e1ac9176a08f0d7c8c150338002315c26e8c62a063000400182551901334e1cc8cd297732ee432a4ff59f921ee27d7c3611d513e0e12a8f829ee316bc01e87629e1b0ea474dd3291ef1335e1e2937a99a700041364cd190de1c9a667c00107320e341364c9f8746465264dd32d1ee23d1a2b7c4af0add325e3258b7e87fb0d641fe4c798dee001227fc00109fd1cee2a883bd16fe1cec32691ea86ff0d4436c83a31fc23d8c43c837f23fd316611c80cb230930ee258915e98731d243269032984319348f94c139f323d1a601c3c71805303e1de819e98070e7c96c92cc97ff0e8c8864bf5874e3ebc7524bed874648ea5dec86f1d492ee643d86568ed70ad43b54ba987ae412a5acc565233d2d162a4915c967b09548e24b1b87be2e42058c09d04a602c258ac6d71ccd2c4636b8c4a95eb0f7c0da479f8b6e1e7a191c3232249166e2c9859b0cb1214e032885290cf0154224807a9067015c419485b8b6217ea419c02f02ca01f2108cff507b608423f4c3af0fd91f962b285788e230ea4318853f0e5916b62e38731213d123e23b903088f716d423d44738b6e4e3a232c48d0b8e1072207c61b20ee19520fdc03d082907ae2a4937e838717c48624029838600060148b4503f600042e8915107320e340f5844d000109e62538578844f328438d8cc283d746cc23941138e36325a014c029000211449dc4029800209e496b81d1000217449b381eb249a00049d081fb022609e40e885d10a5e14a43918535208e07ac17680290956175457a8059044e01ec19e88430b5909e60fd8001022607ac1768be721821c545f041eb80024e842e881fb0e4614d429783930a520e5c0e881eb17b64d9c82385ed17ae0cdc5f4830904f107ae00093a10bea000496b802903f6103c3f485f700024e842ea81fb22a2092c2e88af50e4614d4297852903a2411c2f6927303d6119463e8c9903e231aa232d39700b21c4464690d919a5103e0fd800122a2092c9d08c85192e31cc2f68c3b00b2436466342278bee00042e881fb005a07ac3f4800518421c4425c8c9683d700042e881fb00562fb425c8bfb18061c445fa40298002211c0fd91510a6a14a431484ab017e1272000c1eb2182000403a848f005107ae0f590c1000200a457a82270d2216ac2078c7f18da016458f886108c9103e01481eb15ea000486082270d224e8c7f3883f22c231e2113cca518e200c42da8475006f00dc82041eba18200040148af503d6329c65d80310b5e089c6398c850667176c34b8f0c844f07ac0e887210e46089c66385ed0b4e173c6648001194e00c457a81fb018a304c02a93b2844f07ac8608cbb03a2089c63993cf26cd089e0f58ca7218232ec2d7800115ea01644308c8483d707ac8608001005212ac9de8af503f61c840e887e90b964be49ac864126ce17b4113847717f62ffc5f98bf10b5e46f2113c1d10b96430442d8ca483e309f464741eb800201d486080290956118401484ab277a2bd40fd8b108253)) (q (ReplayFast.packedGroup 6 0x31042258179271201f452f870f022206041658c1a8da31c3c3ad8c8c8cdb493c0ce46478002314a30cc0010c8d04a600081290da21864323c5b118a5186636a81290c320734323866d0da231a43768843067a0164000938118a51bb62ed93a90bf51b5636a812917b11b56368866d039a04a430c86470daa00046348c8118a6321c60592730b620a1402e911a8dab0e4c297904300c2060c0488c691902321c022803f18fe1d5c5f946d1839a04a4641466d839a04a46418129088a3202323cc8319021114297839301a61dca31fc44b0da1186609481cd190617ce38785f3191911e699f87f084b30a0423c8c08825304a4033822704b204a40228619012214bc294836b2761186602280928bdf111463744798a6a14bc294853304f63052094c259039a089c00085ef08f215b40948c5d04aa32ea2b6c00117aa09545f14129844e073412c85ef08f2126400084490ada317c2d8802f066604a22b6c49908921a5c00085ab04aa431c1178c51162e4e3435a80d3180d12668188cb288f3000423c849900062f7c017856d1059126623c8001093217bc34b861901a61ad4578862ba18e08ba30cc479093218fc8638bcf00020e641c9822f052a46845eb447988f217bc000872318ba32c465d8be10d2a16dc017903f0f42212c3e582ad04ee099c237885d275a32f223cc5ef093214d4294849d044618646588cbb17f611e44d846198bde088c2948535093a126400086190c7e2f8c5e684790c562bbc48185cd26ce08ba31fc449135d18ae11189af08922df2111c0010c56088c62f462b84aa094c5fe46198002000c5ef8bf921ea15b63ce87690c3231bc0e993670b9a15b230cc0590c3117be24c80010e461c8438f85c90bba195c32e86830d4218fc11785ef0c56000c5fc8cb50e1a31ba315c39907260a5c315800117ae314463a916f17e118ae00085db0c8e18ac5ea8c6117de112413e802b191d18ae2d882530c562f32323caed15d2112413e8be48bdf000462e8be117f632f463882530f8d12660008399071a09ac2ee8cd284b30734000849918ba32c46528259049617bc5f0843d0f0201648638c708bdf0e641c6800104d6092c62e85bd007a40fc3d288010bde061460f843901f917be01f85e380ce024212cc1cd09323294658843904b117661cc839301a60a5c2fa886a84b3073424c8ca5000231742de803d04b21c8c390871f0bb21974237917b10061d840ef82c70dce32fc26e82c70e421c7c3768bb30db232fa2ecc1cd000231742de803d0e3e171c65f90c910061d843b281de8933096424c87210e3e1c543368cb68adb32dc3848b24893309641138001073214d41c685290e3e1a5c2ec843b0bc615b435089430bde12648c445ef8c8e17bc01f83970a66028485180908c8f01842f7456d8876191c2978529189215dc2b68a128c8f191c00086d50e2a318a36ac7210e3e19b62e386e48c8f175c21d85af0d2e1c8c29783930e3e123c7b8885b08de20fc41e900d238a092c32e85c70c8e41448ea8c4b007a40340ef8fe703f6072c202871f16161b545d7866d0eb1191e2d7803d201a077c7f381fb0dba30022f1c22704b2176411381cd218e10ec34b800107320e4c11785e3162e1a845898c748bc710ec2d7869700020e641c98b170d420a5c57b827d18c22f9401e83328bb31a5c0008c570b6217641298bf7218e31b42f18bdd0c57112401783328bc731b40008c570b620e34294803f16ba4e346068061012206140cd45d98002315c2d885d917ba11240178333218e31b22ecc399071a00042ec826b0a5e0e4c01f80670122060c5ae93891889176634b872307320e4c2ec8bdd0bc617b435080d315e219e410e82948bc7431c6548399072631b414b827d134d17660008c57089200bc59c882d0d424034654883f0bae216a12cc1cd00020e6429a838d0a521c7c136849704b2328c62b8ca5194e1a5c0e585b704aa178c59d8b3112022bb4315847917ee191c1178bdd0be600bc656882d0bb21bcc80a4647843a191a2f1c5e30b263294651844921f22f722f1cca516ba32940008c57194e09542db8ca30d2e14a429a849707320e3413687230e422cc459c88ff15da11e435a85a70bc62fdc82f8647a17e31b49c68c0c84b3073412c85290a6a125c0008399071a09b449586470bb2176c5ae8b2508ea2cc412a8c650be63142592ccb90be631ba495c00107320e3413681cd18ba32c412a847508722cc2323c5290a6a125c5ae8001053e000c23a8a0a853f1a4c2da803d04aa191a12cc0010e3e32cc62f8cbb0d2e00f42de843b04b20a7c852883f201a47240ef429f8bb2176c00285f318e5096665d80010e461c842e98cc904b217542ed85a703a631ca12cc00118be16f401e90a5107e3f9c80681fb0dba077a111c25917dd0736863822700021c8c1cc838d0a5e0e4c38f85e704460734358916316561d443088609036e0a7c1b282290b7e09b44958b4316a211040008c6d18ae32a45928ca696a30e4c29791d51da12d0e0008bd717aa2f945f18b2584fa1a2412a8b24925731fc6208bd908820922111c5e701a61a9481b41cd8bce14d429481cd01d6466485d8497044632046428c7f191211d421c84dd174d088e07590fb07320e4c14b8001071a09b45b082231256110421c8bde92572bb44958255278631ca495c00118a2) (q (ReplayFast.packedGroup 6 0x1b6449048fd874a06442b088f584721fe224cc5990b4a2be438f838d11ea1b9c47e849907fe1d3c3418baf012a10dc38f85a303a607446318c771912094c12a8c0119924d440e6846f092a32fc65585db1ee1126657c838d07fe23f447a85990b4a2be438f86e70b461d3404a8657086e241c4a38903094e254424c869512132ebc64449078b32169438f86e7175e3322481c5990b4a1c7c37381d10c622ecc6318255191123f647a85990b4a2be438f86e70b46242c5858c89012a336421b88fd0e9a195c4848cc90c5e1a5448184a7196d23f647a85990b4a2be438f86e7161623ac4858cd9012a23ec483874f0a7e15543038fe125ce21b41af8f670f6623f247acf6511e92f3e37b893291eb23d457c4bcd86ca4b9a47ac38d0e3e49441b388f49293251c48589090c5e240a47ac8f50a2223224a3c94712a218cc4a449478c6a18c44a34bcb9e0e095475d4bc383aa075c1d6839a9767249436c8950975f230436c889882df05bc0bc817b19dd2eb60b7817902c633a2432cccb1eba21925c3c565003e008c87e81b507be03725c1c3b901812df62a38eb896c3168c2cc887b077219549ad4b5d83a6075c8294b5187820f0c4874b43878e2ce67528f9921890ade0c8855f08c60ada592c8e907be246a58fc27d0e892c5e25e857c95ff1c7c57f4b13897a4252585c8fb0db2242a1bcd20306f12c260e981d525ce1a7c14b4aff877a3eea57ec38706692bee1ea8af9875e3eea384c3db047a0a6c1dc839b057e0b0438480b70176009a57bc4b11e152bc637b89f495db1c4c3858f1295d74e2c4d889bb0c5e26f2574c29b2546035a52fc0010732334c13586a10199269e1ec8f909287047c1a386f907963e32495d1a90351240632991fa91ff150c3af486b87be42623e3c6350e651df61ef86d48ef70e7c9b8477386aa3d1a3b2c2a110c91d862e087d88eaf0ebc2a5849b0eae066a3acc0bb2622065a3abd3870bde4742399c3a321d20fba386c65323f11c2611e82951f72448c13546f387ae0332376c565104d1b562b29099013606d2368c563233d19b61aa83a30c7f06ec64d461da6de3aaa30cc02f00b2362c0ff430b86160c1c76245f39bfe0c246fb408b811602140134037806210f401b45ef8142011c04d45d9888244022d9c1b7070e06722b6c5490aca0ef40cd849b1e2a42640da80a1013507ee2de84df03f5044e0ac811288cb01b42174077a1664174071402b80aa00ac03b42d58746232c7cc8bec85a31ac430842cf8096481c21285cd0e790b2e30e80a508d9096635093c8846b10f493c42278bb60164017822703fe08d41a6807c846b16c48a48770844f01642d8802f0f561ec4806833d03be0d4c03e4223809a1dea0d3c1a7024d044e017805700f902c6076817f00820aa204ad0c7012a17dc058800107320e341cb82230462044c31f823504b2089c2258bd517ce10fc5ee85cd14d6119439982f717a22f8c5e68273059e096c575425988962f6a11ac44b17ad089e0008397071a1b3417c85f704620e4c2258bd505a208d474a833517a60c1c57d4113812a02c400082230e3e089c1c68393072e4e549d38259022630a212cca6b05ee4272089c6830e364e540008c5518fa2f6c6358c910b622c7c2ed8059238e0a7c13b8c99236e044a111c0b1000202542fb822d044e15b416582231f4a018c1c9838d07f2096438d82d484b300041cb838d05ee096457e42d598fa111421f82d522a6324a111c393071a0fe400085f7045a0e5c19a89930b6631f46358c2d088a10fc02f80671926324475786a90d5e4e4c1119399193116ce2d985d90bde0c1c2228c308bb300041cc838d07261aa4357829704da4cba2d9cc69060e30aa165c3930162000404a85f7045a14bc1cb82cb1f4a0cd49c48b09184e30fc1838c42859702c4000838d072e0bdc57f8259859609622b6c0b1185e089a165c71f0dd108d65f48bdb07260e5c11a8bd6812b0b2c04a42d58b663242165c22701620b2a169c34924790b2e1c9838d07f214bc294871f0ea24214358857684b3000412c8c5518c60b4c60b4259984a0b4416a8c1c839b16fc0e642238002088c6298bf304b632120e6c6ab0cad02560588001012a04a6863822c812b07340008c5d192a320c1c68393072e025409482cf183e3e9461990c7188e0fe46388335238102560338001192a320c1c68393072e0bdc0208fa5012a30cc7df90c7188e31c493091c082531c841c98397218e04a46388c9507260e5c6608235866e3ffa0e6c393072e08d486381cd066d08d6000823521c207346608713192907363908393072e04a674a85f1066a1bfa058c2cb039a04a42b68be10bb230446118cbd07320e4c64190c7052e096463880b10be6270482686f7198102c664185df04761eac3be800118ba2fec01a80b08bb314bc29983010be243c427b81830bb218622b6cc83218e31c403a8001045e317401783990726308c14b8cbd04fa43dc28b8af68597073400090c7059601d4117844b132d0b2e11381cd02520b2c8638c230cda0e641c9829700020e345eb822f17ca1a3413e8af90d5e09b42b68ae88cdb14bc299875b0cda060c602466d80ce0e34294866c8c33019c8a645f380ce473c1b1924e8597073416585f318d10b2e00081f70da208bc32386d117b200bc02c85db179618641a0852f0726) (ReplayFast.packedGroup 6 0x167c2d288ef119a1bfc8d286f711b20f646268af887cb22441f280d1112222844698387077e23cc314864d0c9e230445583a30a8a1cb443c87f707da0d041a892511131234e31488f30c9e234c1dc851a91a7075c0ea88e1122a234c1dc839a91e72254472c2a51179238638f92fe91a702541e388c1111e0e8c2a286070e5a4b9c43c834123fd146e7dd81d3187e313c13e86a111c90f961dc935a81a322442d1859f03a6075400f81d101a23c1448c83ad1752333c135867720521a846b540d1914222441f280d106aa2222068c5a30b3e16640e981d50b4a075c0e888f307724d6c13580bf0caa146c14b80d10d42313a28dc8f307724d6c0ea81d104d602fc31483db07be238428d83a311a6469449948e1918a23a447088dd17da151490d87f091e707441dd8c2106110f9644881d503a20ee49ad826b017e0f941d1839f11e6247447b892712070da492848f38b46166447943e583aa07441dc826b017e4d6c2d1859907ca23ce184865487cb07540e883b904d602fc9ad891d07ca068479e83db0a360d0492888e68a37074c46743e58c520f941e388f307da146c2ae87f110de4c3c4a548f384ee074c0ea83c707da1fbc3f88f6710de1d0c330829707be2c9447088e38a8a4c3a1f2c62904ee0d041f288e3120a21fc437890311ee2c9458448e38aba238c1ef8b0911e524161a081d303aa1d0c6b886610de20a5c5ae83df06962372481c1d703a21ca498786cd0a8a0be448148cf919e3d1a141c6f7050502d601a80b5207d1e3e2a8873d0b3216943c748d19c6e242a463cd7b04fa35ca457c35b06d224a48d288d08f1f49ac3754309917a1c7c2d1859f0b4a2bfc1848afb07ae227444a86790cd212dc45c874b0dfe231a25bc50911650c2645e81d3114224944458905117223e449188950612052c43d88ab096e14f43c792a720550c2657f8923112a22f44508905124a23e41de830911220e847b088ae86130f6c44e888b1172155c45e83bf03a621ec455935b1c6212dc3148308924722f44508923120b228445e892511162d9407c8aff077e158449688890fce241444c88b30dba24bc44a83db113a1bdc4908fd90e8124be45088bd0b46167c13b82a50cd219e477f492d83760d548d2889d07b6225433ec2a50cfa3dea492c8a115fe22f42d1859f0b4a0f7c1ee8895113a19e415286690dfe1bdc78049238eda02bc45c89230c521d545bf4923a0ee21fc7cb855516da475c44884b710f622aa490c343056a4c4a1bcc64d26b50c266dd86610532030c1bc83091ad924761dd8c2092330f5c5e1490b9ae635ec13e8d74851b1b74146490783022e1a482c5990b4a1f9c37548fb92520f2448848f9911623d645c81bf114123c6065866b096236ca477c36724a123b649a87ee91d7074c00c801f03a2130c04886a7045d239e1a8834b123923960ea81d718920e6a46bc5650032075401280230fca41c43a886a911ab2ba490448cf8fde3dbc7b386e4919314fc0df83a306a2304c7f047dd9112070445c40fb856a03ea3edc25304e91e9e29f92388dcb39a49538f788be7093475e451f8ac613da24cc86f0f4d0b5616a88e4870b24b47d88932862f167c2cc81d30032007c0e8809106171824117425d8aa2303a0a5c8a111220a9c45e40d98b4a12641ea859f0dfe0c5c06c83d707b20efc0e9801f004a09741b2836702960c2c46a856111da232437b81151bf209ec13e918e8617235446486f7022a37fa12ec5a509320f542cf86ff062e03641ec838703a6075c0e882f905ee0e1412e934b0a3e1b9418585f31bf50c2e18a830b1d7d1b9676d830b1bfd147e00f802502fe052a12ec59f0b323b6404c860b0e9209721c2c1d109320e1c06c81d705f216642d286e509320f5c8bc88bd112a0a8c448431781b212641ea838703ae0744478836505f209741c2892d0a22233a12ec5990b4a1b9206cc49907aa097447880d9093209741eb83d911da235447588ef032215841d488f484bb12641ea889d01b21c9412e849907ae0f542cf85990b4a1bfc3738317121a0d1c37b8f1707ea3d4a18bc5990b4a036439283170dce097424c85a507aa167c37f81d30dee3d4c76a83f50d4a4b9a18bc0d90e4a097424c83d707aa168c2cf85990b4a19e437f86e70b4616643928657062e23e448c863118f10c5e0e9828d8dee3b5206cc25d09320f5c1ea83d9077e007c01280d911ae23a446d88dd11b208e415a83a511aa0e140a588c5068a0a3437b83170fa648da18bcf670fb6003c18b851f163d0a361ec83d511ba0d1415a83bf0b3e169437f86f71916391c6ff800f02ae0a321c2c36b0b3e16640e981d111cd036624c83d5113a169424c83d50b3e1bfc0c8856111f60f5c00f802307b203641df83e303a6226444886f7068e0ad41c2887f0fba20d43a28319062e198408e8d5d1b4123ee24c83d71129239e8bc9318851319bc0659190850319847a7828104fa365212ec25d11f61b74482425d8d9a2ebc24c838726c22ebc2d2849907aa167c37f86290d9a2c3c1ec83d507ae1b340f588e7077e168c2cf874907ea41cc2aa82891262247446e890f054643bc1d281910472097443f42898aaa074437b88a511061f041448347193a241a144c1d3121a249411c82a320ae0a22483c6f7074a0d1c3fc8edb049a3a5a473c8e7125e245c47e89229207)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa60628e2d00a235fc1568dcb1a1e00b4014939d1c76343c731811306fe07c42f68e6e8227343c71d80591cc6397419985ab00f600143b787690d6642c473782770bda044a0f8c5db03e10dfe226830085c339dc1708e7280530ab473180c5005238b2155c4491f8a01fc6f48171222e3942062c0511afe0ab47318dcb05560314002837f107e403487a92071ab10dfe01b8e3b1cc617d41bf85b10bea0a4c089c61b0d01031668780371c76398c01c81d90d2611cc3d2900d067a20fc2fa837f10b6044c2eb8de91cde03148a784e086ff10dc18042ab806e38ec03587a280a315ac02884511a1d01462b5843700a238b41568e6300aa0cbc1bf82ab1ab116c673785d70d1a216a2b5c0511c5a00dc22dd0c71c750dfe1568e6300a238b46e5803908e61e9419e844b215d01de349847304aa1f22028cdcb00a200b403b405180a201de9dd8d0e80a3174402882ad1cc6372c03b817102b239446f491171c7642cc3d8833d109a10dc211407780ee38ec014c029042e23ca156ce47089e0c1471d8037202638b2155d2070009076e01b8e4682ff1c5c73940b582fe372a01bc0b51cb600dc68782ab1afe465c73781db1cba11747318045088a23da155c0371a1e02d472d845d1cc6076c72e869708a209ec8598a5d0f5a35643e585dd055a095400241db806e343c05a8e5b08ba398c2d888d308b639bc002827d0d1a095430b856b1afe42cc3d587ad109240343e5885d0c7211cc0ed82ab0a8a00e41bf456b806e343c05a8e5b08a20c042c99048816b02d42b58e5c816b02d46bf80371a1e19ec73780d3086e115c2478e631ab2176c34b90508cf702d46bf80371a1e177c347867b091e3564828910b1cc519ee01b8d0f00ce10dc21d90071cc515ae05a8d7f007a00dc687916311a6398c737856b105a403441f843f222115ae125825504a600146ac8491217d02d601b8d0f007a019c05a8e5d1cfa438c73140b5806e343c05a8d5900ba09ec06181f708aa234c73782990ad627143d5900d08e6001424889c7081a272a05ac05d0b7a00dc6878253042602743ce80b50ed211dc2b58e5d0887234c73740378efe396c22084431cc61dfc72d85bd005e016401a8d59121635fc8b18e5d122600dc3c08e6f08de11d412590ed0009110e3bf8e5b0b7a00bc02c85db08860a7c48788610666001413b8e6f0cf639723bfc02f00b21dfc73185b1120a15ac8598e6f1afe034c21b844d06663972482c02f0f561da4806890521ea11cc21b8d590bba00123bfc02f00b2113c3bf890d1afe09ec85787710ede40343b4847303fa00142c085dd22563562486c0d3122639ba3bfc4470efe3972485c27b0b7a242c23991c5000a092c486890f1cc643b48df8e6f1cba10f4489490f80b2110c8588769120924362378491006e3972485c7a5067a1104857477fa2c635fc229845d08b2343c6ac802f04a61dfc0748e6e8eff01742ef90d90efe1a0c85b4905805e1dbc03d48f780ce07640fb845d08a2398c04980910b622184116818300be37a247ac7171ca123ce38d8e5091df41c406d48e582e6059c6e585ef1bd10aa60528487205d03961de9360800f00c4072800705521dc403e458f8062163a3f9c39f0fe52276150889c84470004111432b871e0caa46dc0592705236602c856a90a7010460c456d95fe15b2365c21d10a506b62b081ac89170e4436542cb89160b2a469c455225d23361a392c0918f0f6c5e348aba126485a3f9c3430fe522761e191a6902315644084895876a4d72448c3a526091f761538f9a8cff16fc9424053869619fa01ac03500a50f2e1e592408d970e6490e451b85821b2a1f3d2c50fdd0de611e930281a32244068828186f20c22068c28101a2224428d83b9003200941f388ab11290f9e44a88c70fba152c0cd80f9119a22842cc85a50dce4d6c31488c111322ebc1f388d307b62272466c7dd26b6074c00c81d5004a075c45088890376222c1ef85651f3e0a5c52f86a30af51f763ee88a0918f167c00f88c711f20f7c5c88434918f4d6c314864f118e16642d2854b0fce066c3738baf01f2233446983db07be237446d88df07cf0f9c39488730fae2482469c019004a3eec52f8cd8919b23a44a68b25172213ec4a748c7834223d479e854b0fce0f6c0cd8baf01f2230446383e70e52440c44e48c7926e247c4948545153122ae3f683d714be246228dcb6111210a06068828111210de61dd837885030a0413b85a30b3e074c00f802301ba1a0439642818502146c45583b926b60de435790950ea522ae47288a08a370f9414088f903a607441dc854b26b6066c35588a11116223c0dd92e7045e06144444281875a4d6c1f2864d0c9e18a413b81d30a362304455889d0a8a231c6b592f711161cb4140869f1ef221fc447886f179a2ebc39348c78e9a22e475888b28a370f541fc835f111d0f961848b6081a3224406883e5075a4d6c28d864d06111cb61408dc304f63b4a28dc3ad26b607540e8826b017e233444a872d07aa168c2cc851b0ca91cb62d185990caa18a40e988c71236243448a890f074e1514396886d1ede3d9c4698e3d1ad6236496d91ae91a71d344528916918f074c28d83d925ee234c3508e37118d23362d18599075a4d6c0ea81d104d602fc32a81d30b0e233428d83d924a24bdc1fa88d39c7a09ec6c048cd921e) (ReplayFast.packedGroup 6 0x39742c68d590ec611c441f8fe7082a1504806846f00ca391c01a871509b203f42fa8e731b9601ec71691c503be02c48288251049a37a46bf90c3016602340c289711ca20b240d240b3a38a092c01f825680ef115401a403b800e398c0148e5b007600f46e58e2d043213cc73988f5080239cc00387151cc500d60038e6311e6044c0148e5b000e398c0598005006a38b414f8e46806b044c0148e5b000e398c2d7803500ee343c0ac8e730bf6210c19e803105da2e6409340b382b239cc05980071cc600a472d80771a1e00c405a8fe7237211bc73b86af0191056603b8d0f0052396c61a80b4824f0c048578d7e8227001c0898e62816702cc73b41138bb6116a059c0771a1e00a472d80071cc600c405a8fe72372397423b8d591d42001401a86bd0b5e044c73785d70bf620f44218769067a219c6bf806d014202cc71681d1063a391c91186b31b960aac71d40b3a01a00a472d80071cc616bc0ef86dd1ce61cc405941138052396c03b8d0f006202d47f380071cc639747508005006a1a8450a403580ee343c05a80071cc600a472d80311fce46e42378e770d061c5473980c9006a0012064c731082502d6723883f0ee200a472d80771a1e00c40038e63222242bc73780d31afd02ce7f3900d22f64714237824b219501f60038e630052396c01f8041008635646e58e2d09be1f6a03bc45b1c8e01f403b8d7e80fb00a472d80071cc616bc73e805d1cba2184221407780ce076c7168e470086001c73180291cb616bc0698e6f10c2444402f883f1bd23f9c07e80b5012100d63498e468017168432c4007800e442c68740078052396c22080351ca200a472d80071c7601f46e580b31c5a08940058059034e16d403b40b380b216f40d3407d806a39440038e3b038e089a03bce9f0009002e73780351ca2001c71d8059001638b40e38dcb221e1dbc3b4807c806b001c71d80291cb600c403b80350f620cf480e40778052110472d4035800e38ec02c80291cb600c47c9800b1c5a001c71d80590052396c01880771bd201c480482f31cba39cc03d85810b6a07f401a800480fb2364723407b8052396c82080fd08ea11dc6e5800505ea356203bc0071c7601640148e5b00620c1c850858903f2177c82082771cde188400284751cba458c7238fa91afd00d613b80071c76188492a8e468017044c003c0291cb6001c1108d0f088200a472d80070442343c018821f1ca2391c10d8e2d006a1dc48068473238a002c002824b03e239ca01ac0351b9600a472d80070442343c018821f1ca2391c10d8e2d03a642bc4198d7f1bd2458c2f7817f1cb900d60148e5b000e08846878031043e394410d8e2d02e242e43d2833d01c635fc8b18e5d087a0322003c077006a343c0148e5b000e372c01d81591afe015403d88030ef2110403c407b80f601dc01a8d0f000e049c00280b300f9049e01a8d0f000e372c0148e5b0b6a049a0acd16300f7397401a807b000e01dc03ec18f12a901ee01a8d0f1c4e37a402b80291cb610f403b80071b9600ec03c87711fce44e4739903900f6356483581fb1c5901ee0148e5b219a11ec716800505da07bc32686e880ef00d468780071b9605c40ac8e511c4e37a201ac06521c5001e00384e5006a04846874035806a39740148e5b006210f403b8de900ae01ec71681c709e6394473981650b7201e43b88fe7208211d423b80052386356203dc0351cba01dc6f480570052396c21e80310bd201ec3b88fe7046a00148cc8e7680ef001c27285e900de10d201ac453000e139462d4007800e071c716803500ee343c22f86ca80ef00a472d803d1c4e37a402b807710061de4220816700f901de03b86b11ced01de01480771cb502ce0148e5b0d5a01de81c82f31ce500d68ad8007006a343c0328041030a023a01ace5d0052396c00381c71c5a16f47138de90bd2313402b843d00ee35fc908828b1c8e0c8c01a81931ab101de0148e5b1cba10f47138de900ae16f401e8e47215e1e043b8824b04aa3f9c0029041133611bc25090ed1cdd001e86380771a1e39440e980291cb610dc229807321c23974111830302fa38b40598e47091e35642ec85ef008e1dbc6f4818d0f16015c0038124816700a472d80b31ce6343c72e8d7f00aa17643c0877104963f9c11a800503e33fbc73b407788ae01da0bfc48f1ab101de020911c805300a4687845d08a207c47314029805201dc731817f1c5a071c728844f14d61c64739417f80ee398c182811280ef05fc03b8e3a82ff0cbc0bf802903b638b4175887b1d590cbe423822783b638b20bfc1f1086e00a40bf807780e601da0bfc5f700ea394471d8233044e38b4279817e855b085c25c407783e2113472e80771cde1a2c2eb85f5086e00a4156807f0e361c5419e8e511ce639dc42182ef0dd217ec39885ab00090ab60e98029009e05f40b38e511bd203b48c98325004e3d647fe80d70dc501de028871b1ca2391c0f8844d1cba10dc014804f0b9a47342378077000a44a424a849309121b046ac839d1bd2015c19791371c5a193c6c640778b561a4403b82171c5a00bc12a82ad08e501de279915b1c5a09dc0178076855b1e84806884b107e18ec2c585fa83e300a453580508227076c71d40298052391a062c1f111e500a61568e6300520314716811303e31004028411391e6398a028c7151ce5)) (q (ReplayFast.packedGroup 6 0x201423e847f0c5e02bc24f893e851b158414642ab8fa24a3a14fc5471ff10a36461828d0a8622d2146c1910812101c3e8875f10da21fc91c870b23d10a0620384a30cce22fa13ac3ab20c1096618a861884af098c1734251847a0e2415f826d1f720124013424d877a154498542358d3a3f2c7bc422786960d341a38a84844b152439e41438aca050c0da4223891a4d22110c3a126f1086e29f8a61114908661e383a30a7e0fb4389871910ee4d92109c3bd26ad07f61c78fc083f72d5473841f990aa215c7b3886f24e907c613d805d03f1006600c85ee8117006404541ef80321df20f2c0190da9076e00c870883af00643ab41c38032070a04dc0190135075600c8eb283a7006444a41d180324d520e6c0192445050e00c81428263006409841a780324a2a0d2c0192429065600c88aa81af006406b4171803219020b2c0192359052e00c8df281e7006437040d98032423a068c019080501f600c85a6804f0064013407b80be437a01dc3310e7100963378c588047068c4a94019896e006200fc3d11ef9006601188b90076223c06c817100320f940a5401989822e1c03e8b590986074c00c801f03a21ac40b2822f03020242011c0d10076223c45c854b01e601ec012819d212a074c00c81d5003e074401184c309820244060822f0d5a09b2012c88f00760344079807b0aca00640ea802500460e1c0b888eb11a905c684a803a80f716642d2807b0dce152c06c81d303a2235c1c3819b175e3c1c0b28185266642520b2c1d303a208b4358909481e7223c01d85650a96167c2cc81d303a203cc98c8907033601f41c3932116260c2a079c88f0076034406c83e50aca152c3a885990b46195c2bd8efd129212f418b40d1911e074c00c801f03a20ef4184816501a21e3c11681a704550346184876d05020064011864b018100ee44780f301b223e444780f3034a00ec0ed859902ca169403d86e70b4607445d78ebb1e0e03441258bcb04a63d2c6b4919b0cb900ee0d280f3111e03640f281cd03a607441168607012a1ac4352822b01b2167c2d281d702ca00ec3a9854b215a1bf40b8833b066e06548aa417181b207bc1c383b9254605c44738899068e24a20f7c54b03a6007c0118fbb07c223bc14c41e5911e036407981a50b3e074c00f81d103b605943a9854b03ca066c0c2822f0c0e1ac4856843283cb0ee41c380d903b605941b183690682168c2cf8f3d0d0205c60b8859f0b4a1bfc2cc86e703a622640f2893912220a3449441e5a6a623045fa88b283b703640e6c8a1111206ec44541a5911e03641848751111e03cc2cc85a307ca0c2432b80d90b3e007c0a58efd129210c42d1859f11f212f433b8ef3117a1a1c78140f3911e03642d1859901e60f9418486570ea207447358e491c5e095406840f3911e03cc0b281d3004a07448f381a5045608bc83d86ab24d90696012816523ce074c00c801f03a2069411681a78c0e02420d2c76d15fe0a0406c81d320f649b41ad864b0d420f8485f829882cb0ef42a882810b32169401186ef0dd615340f640f3911e03642cf85a502ca01ec01d835b0dfe03cc00381a511be231416a88dc834b00ec1ad834107a61bdc1c288ae82cb223c06c85990b4a1b9c0d28baf02c906960e9894111d2249c1cf835125d6158446787ef1f6e246c7b786611c6e39a20b2c0d90b4607447228e751c56034412a824b0752399c39481cd10f2059497387f72442228207fc54b215903662cc80d9050216941f281a506ca1b9c12580d101fe2ebc78340ff8b32169437380d907ea242407f41a581b20eb49ad81d303a249920bfc24d0ff105c65a888fa82cb0f1c45041598196049e11c9276822718cc00240ff87723eea07ec6f7000d03ce2cf85a50dfe2f3c00340c98dfa031637a8006816b474c4368f67207502ce2a1807e816310346d8407f90ee2cb203ec54b0032008c0cd8b831f6501ee1da890280a30d445ff403b876a494201bc1e523e500d635b861b0d7100a62f380710869001e0038e630052396c21f8e47006e38ec01d8d0f0052396c018803510860cf48578d7f00d6001c731883f1fce46e4237900d03a63134028847b167a356471680a12052012406e83df01ae030414583b9073603cc0778077a26206d2028c0050076343c0148e5b006a20fc7f382f31ce6171c01a883f1fce00a472d80071cc616bc07e8dcb0076343c0188843067a42bc6bf900d006e38ec0e9807f0bb223947288d59055a084c7164035800e398c0148e5b222239bc01b8e3b0076343c01a80050e363944028805500ae35fc6f4832509c101460038e630e2a39cc38d8e51006e38ec01d8d0f0052396c07f8dcb00a238b42e782ac80a300c412a879f0a2209d201ac007005200ec01a84610d4644da01bc0291cb600ec68780071cc616bc2ed805910c239bc01b90a527561a0c89b8004806f00ec68780291cb6001c73180371c5a074402c883d10861da419e90b3186e236c6bf88e51ab100ee0038e631c8e00ec71d8037018a38b201dce47006a001c73180291cb6019401d85d508aa397403e8077000a11d47c18e2d043213fc2e7805080ef001c7318035007611542eb8e6f000e398c38a82e08077391c0038e6300761a0c34686930d2e39bc0028e5d1cee186c38a8e730b8e1cc412c8654807700a472d80071cc600ec2d785fb00ee) (ReplayFast.packedGroup 6 0x28e424982a521de0e7c44389e10fee1bbc7aa896887df027c4c28495146e0e0c2b683df139a269c5018eb707de26da249c3c7054a3d7c87743ef83a2289a1c1ca3b013e261424a8a3703ae280c1d1854b070625a41f789b707723fdc0cd80bb016e07bc0f289cd07ba27cc1a48fb70cde289a1f7c38312d2027c4c28495146e075c5018565144e07444e6886b104e03541f74383813e261424a8a3703ae280c1c18a3a87df027c4c28495146e152c0e989e103ae280c1e38a3b167228ba1c1cd850b0227ca15ec66f1f6d07461e383a119960a847af41cf8c5e334208ec7ef10da0fb438c87a6813f027c4e68f6b144d033e1a08382813f074415e809f13c2033c4db83a50946027c4f080cf136e0e947f58a03133e04744f98343119e07dc37b87f2823b08041a888ce819f027c4f080cf147212dc1eb84f31f2228da067c9e1077a154475b864d123a30e451b80e51f7201242e781f314064bac97987ef126a27ca04fc09f136e124c04f89b7077a15840678a030742267c166856b13e5027e38f8fa1039e27cc50183ef1472027c1a4899f023a25a21f7ceb706bf125451b42bd83a228ec1f789b707520af44f0835f094728e415384ff14050d7e4db82bd13c20ea42b0835f1406267c1a88581119e08044f9435f93c213c451b853f06bd0af615e849394720a9c0e78a02857b158415e8a03133e16044f982cd85720d6c16642bd857a124c51b43ef947607441f789e1074e128c51c84b7047a0f5c7c2886d232a287405f84e1093e14fc51b44a394760fbc4f083a70946280c2c289f314863a9451744a3894613c451b43ef8ac2073c501858107dd1616979899e8b030e8c2b5c7b31eba4b0a2a6c23d07b63e84922920d199e08340b844b79406027c1a183ef933e4bcc4f941d18ac20f4c0e889e1096e280c1cf83ef0fde3d9c3a186611ede39a406190ff13e62e2c4cf44b783a212dc3f48749147215343a584f3146d15364f089b7074a13fe1eb86d313e61e1c4cf44f387ae158411e89011f0a287441791ec896f0ebc0e889e114760e9c25b8a3709e228e427989b7112221b44cf8f670f0e43fc4f944f387ae08f49228ea918821b4c19189f289e31d343f444b783a212dc51d44e187ae08f48fd8f850c524a4225bc53f13c20d7e10d8fe113e621bc1af44a38a7e0f5c2b0823d06f23e1450e882f0ade289a17fc74b1e9107462b083d3076a125451b854b0fce25a42518a3b0e3e46944f983db05723e8430a839b136e08dc12184a9140647741aa83a10fde1fc49638fb712563d9c7cb80c30cc204443a086f11c52083410581d101e6073431482ff03b24ac2254c74b2569128e3f3896907a6073c501928107460b4c3f789f307b60ae42c283411f6228ba24ac509145d033e3a480ce89270f5c7df8dec857b0eac3a680cf819e1ea20e7d069019f0d9c1ac80cf12d1027e15389b7047a267c13b92f313e6027c4f08fad0ac2047405f8969143a0b4c81a83a31ede28ec41781cf23da28da08ec3b903c247cc11e81e71f5a04241b482fd05ee0e3c15d82bd0b8e491489480cc813f15841e28191073e0ad47db8f471256198c33387ef023a3dbc007809f1cd1073e75b8a390cfa27344cf92f3019f46944f9409f813e033c3c281ce86bf27843f892eb14060ebc1ea83f906be267a247c79110fe47a48d786f10222412a246c5cd083912262f3844f085911f61ac906888bb1c2c39540c7818e117445d443387b2159c219906c88933e9c49043e787ce4dea221c3bd08922e34221825c88f704e43b680bd817202f401344718b8216fc072445d8a1222d222dc0a1031248bc01f80268893013c535908701c9102637b83cb87961f7c2044443a40e0392219c01903691096269813f020a44d20d8c3df01ae06c2167c3bd0aa20b3c12e804f239a10942e480e4882b20e42be4409910247a2203c5630e9a478a202c547098215da201c31509e110062a4874b0af10f962b1833084f3151c13c857687a3025429b439d80e210c21c2c75d04ce4df21bfc3b91fee02dc0cd80bb03dd0cc62a483308667107c20e80131d45031e45a850d018e229a198c7470af10cbe37b89f6863b01142f14309a15a425c2be42c9863a06d2063c0c7098612f418483e311621574164431d8a960ee47fb801903350c163af8304818f031c84a888c862f12c452b4309818e22340eb88a2818f031c184874b114622c418b80c70ac21524203831d0cce3ddc440888310321d9c254832f034642b420488b70dea13a2197c407063a199c2b08f7711061d9c25480cb110e1fdc18b80c70a921c7c66b90ad112e224c45b92eb2492226c7d0889e863b031c1848747117d0c5e06383090e8e1d2c2b084bd05910c26184857d097a22b2184c3170afa130c4588309117d0c5e06387470e9611bc2b082c88613158420383168593101c45888a3117e0b2418492b2862f12c4185cf770613199c4074307898642b2182c87f1fe10bd625e80fe85db0d54170c3a31e8d0b561aa8fb0851b1514317873285031b5c93d40c7851a031c261857d0e9a24ec27d80ff1279031e461828d03220a0414f855305aa1f8c07c88b5080a102420385430dae031a16ac8c3051a0a0425e90a68503158414082c9916222b425888be8503064420484070592251414088b511fe2032164c191080a102420385450fa2))) (q (q (ReplayFast.packedGroup 6 0x13fc0a285690946195c7a4863d8e9e3ebc8c683d70b4608f45b2876d11c2040431e44a3828a195c8c68faf24d2128a33dc977043625e232bc6570cc706fc32ec5091401195e00a82ca8cab04bc013464f816e09aa27fd341037a0fa62848966828b00540a284ff002a0fa227fc975037a25621f4c87b09fe4d040de83e889ff258c0de897e87d3116c4b24145828a16241f484fe8b2314244e544ff828a13fc5b281010eda02dc2c48027027214247a6899c89ff05148ce84a38a1228d44ef821b13e1116e1e780cb09451096097810103150fa6084836711522dbc05b80270272019c0c3408b804e022c5b34145802a05141e4c1bf059714244c14145802a21ec4bd89c3079e27fc06583e8802b159c1dc801507be08f40db81b501aa1d640a54015828a159c1ec81b5027e41b48f880150596164200ac3d924be03749138015021e4092165c56707b206d409f925f24ba41bc9138f89204a14a41744145859621ec1e481c112b2258c29e8425173625741dc8567036e06cc1c8813f028a259c1a280271e2a02ec92e896f032e256c36f80f9056a0d0c7b14425878621ec4b180c3094625921e4c95f084a030c4e18b9b13d20f2443d83e8884b2e6c4f48567036e06cc1c88a01068a052c78a925d141203ec4eb4345816e02b429383f281f70d1407d43e9938627f425189fe85972e5409a8b9b07d219545ca8135084a116c5ca8b9b07d2083c2b48b91072204d42b382cb0c9e1d4a165c2cb0dd213fa22dcb9517360fa41078569026a1d5422d8655884a0dba22dcb9107222e5409a8b9b0ace1954212c4250212116c5b7465590f60ee416585b109ff416478c8e1f1dae470478343e98ad22e540618b9107220e3c5cd856709fe0fa41b4864f0c96229482c887f10de142450087a714690fa6320864f0ea61ba41f489f913d2275436c83511e31193e43d83b90c9a15443b680e507e209b405b85cf08da333227fc5690eaa192c32783410aaa229444387f70a1228044e584ff14650b2e2a8876d16fe2c3c16586511999193e325864107d1192e28489f08c830ee488643e98c821ba482c8f071e320fa41a389d68c8315443b68b7f161e0b2c33f8ccc89ff19a415284ff23b1002e17285bb01ca165c005463d819a18ee7e985ba8c730c8c2798165052d188e00e8013021d188655f8667155d18666f68bc51579183e3a38c968be70f7c2b645ef961e0394350824c8bd302ec01344d78d8a135a2f1c6510c8601f22ecc36b1fa917561ed91808ba30cb436387028b730f7c11e83b90b4601dc0d880d70262499c0db40778256040403b42358bf208d22dac5470ae212f41e845b18c464ada2d3c387244d1696206847e8b470ee4991459fa15620ea2cccfc91d4916461ec8fdc8b1b1bdc5a3458b8212062a2c4c1070176409227fc37d003d13ce390901886ff152c1bf40c7818e1642270c0c70c1d12de061811121f911a61dc85848703059c6f5435f8c9e02fc84542d78be22142133c2670eba3eca141c3b50b0908b606b8468813f0d2490540518db2014201cc35f09fe280c04f89e1073e13cc1168a39007226142b28d8513e60f1c1a186f709c2220444387df0fee20a48ec811115ea273201cc03909fe280c517809f13c21b745b280f9050627cc37b89211fb247a2141c03909e613fc5018a2f013e278436e835116ca03e41e2822d14720e7c1af828310fe221c3ea87f705b608840ec89b7133e0a7406c428389fe280c1e2822d09c228e2116c35f007215243a387e506be00e45138eb7136e1d1c27f8a03013e27841cf85490e3e26140c8855f16ca1db478a83bd161e2dfc39d80f9015e1b342e38b770c5218f40518b990dd60d44068803b07020a844e683db13e61fe437b85f2838b1594198409f86be1f9c01c835f076e13fc501809f12d206ec4c285650ada16141ef89f30e02273437b833114720a9433480e11e0100e651d84f306be1f9c4f0815509fe280c1d18569013e0f1c1a886d9045a26140e285651b0a1e644f9900d056a1bdc25b89cd05061f4c3f7886312420b5c1f5871d00720a8441644b78dee0f7c51381b50f8a04449698880845b28ec279835f0fce278436c84ff14060d441e38589136e08b425b4589947613cc1af87e713c21b6427f8a0306a2152c1d1887b0772036450e819b145e151407c8ea51ec621cc15a87d713e60b6c0ec829d133d08b62b08191147613cc1af87e713c21b6427f8a0306a20f1c1d189b7045a27cc87f87f910fe221c3ea87f7227a0faa116ca3b09e60d7c3f389e109fe280c1a883c7045a2fd4517422d936e064427f8a03147613cc1af87e713c20d441e382a1133e27341b183db24c608041168a1d166e1ee4159886d066e3d9c91a422d86c61f9c2a58199098210142be852d248608b414e86ab017a2df22c2c54b0936066c02381428ad718c43db414387ba050c050909889ff0d7c27f8a3b0e9602642b5836b133d15ae1af84ff14761d2c7c883d513e6075c4c28969029e0454380918a89ff0d7c3f180f909e61f9c8ce8a2f13c227cc36f8543153113ce4b48511145d13867e78a26896f3dd451c425182e20942251c66f095e354a24ac8cb1f9222921f7c55f0cd6032c755879515ed0e0e2318eab019619bc6e9409f813e1574513409f813e261424a8a370706269c501856d07ba0f7c4f989cd07de) (ReplayFast.packedGroup 6 0x1a8c01d47d19a56110476f47c98bda431c14c47c794f22ccc53e47b18bce11823d1ce490f032564152895e85d31e04174874e8f030ba45558ac5158618bc3d187e914fe19a43e842e992c61e8c174865b12de1ec453987810c6a21b47b78f6703ae294c8d790ff23d2044454a86f120962ae43748b148f6325bc174862f0a96127c1d781d703da02bc05187b112ae0ea43dc88750f7645b44ac47b192ae254c3dc886d07ae3e12174c96312de1f242a281d714a60ba43d88a8085d3075c52987e307ae08f47c28ea910da3f8454587c705de2c4417447c98f92075c4a947d19cd6103c73847c98f921f2e4b7862f0a8a25647bd887f10de1c9c36b89668ec719a43b147c98f920dfc4a947c9847a0f5c4b7862f0a8a3e1443692e90e4e1b5c3e3ca8910be298a156c23d255a3f447e99129055a09b23d8cf6b15611eb615083c30f8d1e8e4b787a312bd1ea62f48ff68f471e8c4b647a794da1a1c55347a392c60e8c8ca886d1ece4acc4b2414da6c64aac0a643fd87560ff23d0c66f20f912be2848ace8233046408b897888d712bc2354217842e3dca22ecf15211a2d9210cc701018904761d183c7043204743f88f6710de11749b2479f91da4b0a0e6c0af03991dce1d087728f330ea424a479587420e7c4d4437394e60dcc4fb47918cea4a72118c20104611e3e1ed90608f0f0e845664639a00a043a01bc001006d09c611e901104e2000431c466b8a1226d2285c9590a16272a252c2a304720f3c231866b09491e165b2871f075e0f5413a900523cd1c5e28a850914dd11b638b846c8f0329cc3dc8ac68ecb18bc3198a748e2f18941cd416f8cce2b42056d06f01590566151815882a705bc0a9458b86ce162a320c3690c81049e151812688f704bc23d46d387c6296213ac3d504e91a1e1d091048cf70eec3434673802a00e218ec451063918f611e84e28c2b333c902456f802a26c21f7c3ef153909063fb82ec819f033c1f6423f847e0904236446b879e1c5a1f9c3c305424a4a1b9c3a125850c861d18864858b0e843b242c38fee476212ec14b0365094637b8a8c848f28ac33489c883d311ac12341cd839a0972024c1f5009a012412e4045808a08ba00ac3f30ade00547a44037847a094200ac3f3002a46741f9863d0ade00548f8918d07ae08f41d68037209e4c7c52f839b058a165c2ce87c3035708f41909212806f0fcc2b7863d002a46341eb823d075a3fcc33a86a10c2a3d6c13680490f861e1200ac63d0ade0de41f9856f002a15a401b81ab173611f41eb931f268249143c3820b205205d20d5c2c31d5100de1f9863d0ade0f5c11e83ad006e41a40f48365241a05948708f04806f00541f9856f0c7a00dc3a480c306e64d3c3c0867b07a61b4c0d54373875a0dcc0f1813e806f0f5c11e83ad1fe62ea433986750d4218547ad826d006e0b9c8344037847a09b402480370f0b4c7494c463d87e615bc35e85690c791e064c5896f234a27e23bfc98f0cde266a2b7c01507e61af48f8856e8efb11c430442598bc20962396c72d1e9d09f687a85d704fa45623b3c241243d0946105825107350c860f986a104d90b0e7f98ba906421d9a0edcba90416076a01bc23d040600dc2f482c320bd1d9e1eb823d11c2185433a874e8c2b0f5c11e83ad0c2a0e6c33b86a1199d0946160820d04a11d8e3338a7c85f70bec825475d8a4643521fcc39501ee41ba1b9c3d923e22e6c1b983f88eb3165c7254757a18e1d6c19d46e184661b8411547438882435a399c39b0d924c2427b4175847a0eb47e18f5a82a7054c67581751a111a062c98d82806b1adc01a86808b974c6c9a6810e84e309c42e5826a8d9314cc364839a815b009c2f480ac868b08fc1a2472989a21b246e8807c8e3b112c21f8d348e2f032c0d54709884e05c22b7c56f05951b4e28a86d28e072e6c4ae46e18b8a1822351c3db06e20524729419f877217a48378107033d194682c8e4e8aaf4cdc4af453b86aa4cc21a9c3b9033506ae2ab81aa844f04e4097853a8293052411383528293089c328414182920504013465186aa0d445414353951a0d4c5b1464d97462dac36b8b688aab0d34583453b8bd21db21f9c6a310f614ec00a8569036e4d1435e865107e60b2c36f85550c9a15be2848a251ed6272a2aac64b0aaa14244528a250ade221236fc50914350fce2c185510e3e159c7bf8135172a199496a83f28ca3154421486508adf202c2b746d593a63dac51646d390d2258a365c3b90736374411e868087e71b1403685e907e51a8e9a286a30d7a2e5416586cb0a12280451a88c913bd1b2e35186bd172a0b2c00a84290ca2149429191ef0fde1b042848219140119461dc810911521942362c5251f451a8e2b48753002a1a8c35e806d115217a45b746c18a1228d2351c6e90d451af628486b38a2a259a351d0591ce90cfe15c833e8d3b02dc05d814a83c708f40f1468b8c46446408746658042134c33241e38772078a32bc0b70ca9079e11e8fad0d16079c32b468b86d207840418b708cab04e432a4651833e17a605b85e88c9b0ee411e83db09e619343aa8b0f16fe1944375464d8c9a247407285cf0dd51a1e3268fb88cff14542848aac857f0afc4704657816e009a27fc067253506de58780e50c9a1d5209fc56707be06dc0da813f01ad128e2848ad8828b04e47a64015802a)) (q (ReplayFast.packedGroup 6 0x159a127d335049e424c5b78f950a463dfc36083e9172a00e405a834b0b030a844da43e9a52e4222127c57b049e0a060e083e8849f0f0c1408515049d0a0629f82810d6515ee28a896e869702d47c3834b13e1159e29f811c8a9b04245b791f5017602dc291813103664aec0c3412d825a4b921c4c389228113661c480f6899f133c38e85e2899f10e422284471a6d12de6e3816719d512b65bd8f188593055416444a5873e1bdc9788fd91ae10bfe1e982fe88ff1d248b8446581963da40d64025854206ec01242ad874a08e415643f38d4a0a621f7c7c908610e0e1c48afc846f0e9411b82c484bb159c12e430f8ac20e0a182cb4b15b63dac5cf42c98a0e186204fc3c10376027a03cc43700f101261de855122e60122156c66f102109d63ea87f10589093632286ea82170da47ab41038206042c01341cf8aa23e545bf8291161d0206040896b0592075c4b1824d039e1d342b1854b093e13c4183857b015e0924255895312ce259409189590abe118c79b8304839f258c12686d112da254c4b3896507a615043a58fcf12de21fc36b81ce849b258c126803909e2075c2ac896712a625944ac819107a60996231866f07dd0936126896284af1b641d3807e849b127c3f1804703ae0ebc1328039061e09d41eb824d1d5208f415692ad17523f44827810f04ae18543b38bb8861f13ec55c42758f96254a132c49f0e9607ac18882751e92190c13280990f0a49b45cc8679061d09d624f81eb0622171c3a5854907621c7c0f68659104a028c30d82750fda0c3e187896c85ef19bc17b43ef8a821bd426787b50e890f962a4874b0af50eee2b18400861f1c043b18f5105571bd4187424d8cb609341558abf0776294a155c24d0a8a1d941558a710c423c3452842ab8a8a156437a83bb000a29145268a4f20460ea42318667198a0aaa126cab31582295455d84630aba06441e9824c87770f4c1bd84fb14dd0b26164895e8557133c155437b9fea3fc2164c2c912d602041bd909509860df64b0850d12cd0dee4b3837b12de0df4261850d04910df605a80ff00710dee27d83e500710c3e37b8a92803f08e41508561003d0b264b1895f12d60c3c4b683bb06fa0b241ef83dd0f02038453e83ef14ee3fdc33380c321fa1a741bd803886fb0eec15283c306320b241ee895c85931594164909886f7139437c87011e010c661a58835110e1fdc44187c111021f7c37b91d906fa0dec93b84b706310fbe53e83c7062f118c33383168777257c4b1895312da15840c889650d46118c959887f1fee02bc4b388070a821d7c26c847e86e717e434c430f92c625b44af81e112ae18cc5998964860b150423184ad0b4909362a0824c85ff19a423184b105ed007e33780cb003d0b0e7bd839f06a20b0a17cd13d0fd50bde0658a5685c312c42af84a485870b0c4434273a242001a0e2c545172502060e2896b010213c40eb895304be25644b2895d0dee4a1a12fc74d0ce107164b58081038a0be412f895e84e34ab4138425f84e60bdc2b0825f05c216044ae42e1847a0f6c7c287ef05fe0b8212fc3a304bd0bfe36983b30a990be64af896b0102071413982f712b23dac4b242f792a60ee42c2895d0b0215744b242739d6e25ba0e2c96b038a09cc4b142e98716090c0f6427384e6257a143d31f270909ce4ab8273078e0e841438ff1007225bc4aa87b904be21e44a987f725861c0a143c87f10de1ee44b7427392ae17cc4a983a112aa097e12f87ef25d64b0c4ad82cd12b9097e7b78f6723d21b9437b820112b90946232842c849b133c18241c592d60204126895912be07140dc8956838b09440e2896e84a3255c1508953004a2592126ca9b14da29ec0e88aa6846f4b743f742359fe64ab498f8174839b0e849b641b98a8a1eb2093d2f525d503ce9168d70810325ac17480f301020bfc0938a810e964b847c88a5315620f543d19286824f020417f8126810307ac18885c70e9619642d080810fc5049e3a587d281e70ba4079812714e606e45408aa303a22ac20dcc127154617cc52981b91ece3de48f486610dee2a541ed824c83731fbc1b992eb15160b345324127839a049c5348a790cd20ef415181b9149216141288e4283730fbc54d4127839a08d453d8a6d054e0e841e183f30fde1ef47b382390cd20c3c7f88f7b024e2a3c55481b9149508d60e6823514ce19a4152873e846b073415386330eda02bc44e87c6839b257c3d381e10be608d44ab83c70c661a1c9bd87ef0fe23dbc7b38f97235e39a47bc91e90222030c33086f10dee2a441ed8e29259e082c7c292c50dc608dc1bb81cd04bd08d6522868714990786153895681e725544b689630fca0ba4079895f07761e040f0895912a616144ae87e9106907863c08561078e0eec4ac86691ef619f424991e111060d041a8834b06fa04443e0895b12ba0a1c0f082b903ee0be44b382f7066a1cc4082839109f609cc01c85e908521f6c11a89608fcb25b43f289628fd3221c1a5936a8fcb0dfc4a986a30ac22594185c46306151e8e37b8a948f1f001c385870f1cc1178e78d84411a7d119623287c881e70ba43d183bb0a921ce438f823d01e62e643c785e28fb712d44b042bf847a0f6c15f47d381c21d8c73846a3896225922f1c5790aca158c01c8701029e001c2738dea81e708f41dd8fe90c861ce438f85e301e6) (ReplayFast.packedGroup 6 0xdbc11790950efa12440df415980fe0bf42b2815906620f3a0acc15905fa01fc2b282c506b303647fb85a3016e01b409842e589f627c2162c07f03ae0b120acc07f05fa075c21940b39ed6283203fc275016601fc0ac42c5a2fe1dea03fc3510db20e9c27d807f165a15144438a1b0fee21ec4e582c5136902ce13a80b307920ebc172874d061a05641ac89cb144a0a244f843c992f605641bdca0106b3150c12b40b3858e05641d3800f0e4a2dec4c3800f016628c2172c15905ca25d44c489830ab2166487742e586f60bf40ac8433093e02bc2ad82e510f60e9c27d8a330ad626d2172c3a709f628cc9958a1a841b003c7f08ea50a8a2eea0acc37b079e0bf410681591d6e1dec27d8580841b0dec106815884eb13ec4c1420d841a099627d8a3282b310cc1ac815913a610cc1ac8159048a09942ec8aca84cb0ebc3a6830d13f20a245164245801e28fa0acc37b260e25c40c883af0e920c345b28b0f05ca1c7c3b68b7f048a0e6c1df930726ee156413a815904ca266a1acc2fd08660d641e483cf89f628d21e4c74b08290d6621982fd06b20f2427d8b5e879310cc17e8359079213ec57343c988660bf41ac84fb17922efc17f8bc086b31d2c1ac437b89f6272a1acc789069713ec4ce42fd801e13ec51842f190f645fc06f897b01c2270c4ff812b230d0b2e2dd9368856f150415b42b3940a003e00786bc841b0a943bd41718fde3d9c51992b3144900de11e83db09e6059411e83db09e63f5c106803702e209b2007c5010ce6003a151cf69110a3fc2140c9f9193e27b211ac2a71355081e51981e1854e26d209bc1e112d904b61b1812d0bd204dc10341fd847a08d2085c10b03f909d650c828913d9098632a8b53004d04c609881b282df09840b78ad4849f0e8c8754247975a12da11bc351046d090e2af861c821744240854239a6be2a9210dc3af049d042e1ca85d080771c8401d40d595da0012007c66b0216142400789df01aa056451a821b233a27c20acd307133903560858509146603544c183af144a3ddc44187c102b2272c3e18494845b199c512416f84c205ba0dfcb9901c906f609d8f8a834f11241e093748217197433581bd034e14540df87ef1ede3aac08541bf801e14240df410b87423dbc7b38e99022214244e5879f26ca192c378810b133906fe97589de837b035416541b1870e41e20d3c65d01aa0f220c3c4e71bf904762f8911281ab061c06a811d0a1228944e58a351996126443f418781aa047428489b513960a043b680af16ca03e48f88b9b1402061c4f8400b80ee0f7c38f8b650aa2069c1de810103da090c1cd82f10bde002a0ccc4fb007104ae123866f0cce274203bc19900ee04ac116813080ef0f7c0d881b5020201dc29584d8830f08e4150839f068609d416289210fe21b347cb923101c904ce2c9841882170d8c508400f801e1af2081c48b0c4d003e163800f023a03561ef8b910501003e00782ca8087012c84540158dae01fa007c0430cc6040c02181bd058e15a4007801501aa25bc4ab89670f32257206ac3d706b203541fe400f858e15a4085800f0b220f3c849919d026613e41448a24826726ac4fc837b13d9042e1b380d50131040e0818043037e1bbc946410380861bbc163801510be06f44aa4043858e0a8c021810b02660d2c08141338216010c35e918d0945042e0858495059a04cc1d0879f0c95042e35e8109030e042c24a4133826619720c3c509056504ce8c686bc8207159c4c540d5a0d21d4a047c0692549010e1ef86bd011e0ae409990cf06ba434c840820d17223dfc5cb852b01aa040c0c380f70362010c86d82fc811f0f7c35e8b91011d12be39c86af0e791256284899c88ff38042738f08867f0f6c105833e88d7413c992445b8a9e197c0e943e98bf2268a047c08f00710eae3178c3a8433400c889408f89ca0862032c065011d0bee2ff860500f90b865248a4f016a2952151c501001d005600784e51bd9003e01c83e90b22047417d82a305c211ac35e810916de02bc1d586bd06ce005422d83cf032228b400789b285c3047416542a388fe0f3c0c886bd06ce0eac00a86ef02122dbc05782a3148226ec007c239001d0a8e00a82e1054619aa170c015137a0b84516447f8d7a2dbc05786ef002a262c25782a31311003e3dc83a90c6a003a235c47f0d790bee1f486bd21260d9c1d586ef0212286c511856f075212544f682b902760bea159c51316690a8e11c82a30b3e1c42130c66f0cd22b92007c86d10ea003c3dd82b3245209821f4c0390a1619742c883e9037e14f423585158a1228921f4c3e90dbd142e1f48591023a142c1a58ae30d7a25fc00a83b50212065c057933d13061cbc4b9450b8696262a1f4c3e90ad2424c30c43e9823a0fa428a850b0b22424c00a8717003e19fa28ac50b0b2214247b58b9c8a170474849934087d3424c912411d8a160fa408e89d723e20a02285c3e90a29008601091e68833180420c43e98d7a047493783e9002a2e821f4d09316de0fa45ca8ba0886713ec500424f8a9e44ec219819c83831c042c68006823b093c4df824f023a1bbc285411d849e274c1d1853f023a07044ac8f950a46272c7bf84951381145628a895a849f093c28489de849f093c1a5c6ef0d790a062808038849f093c00a8039050215341b486c1016a2672140c57b0502)))) (q (q (q (ReplayFast.packedGroup 6 0xe41098b95025f0acc0ba8363041a0924097412982ea014405280490251083600781458a1a28c2052cb6501f201441de8551001600e41068b0f16fe1b345cc85830b8e034437584d11b920294159814502e90836005803916ca040407c8f1500a21db41de85510e3e1d540528185085202f40138213059e028c5ca8461095e1b34159814506de231c096d0dd025905161a08363028905fe720870f000d0516007814513c626e44c389f5032215840d3817f094902960058039011602340ba408b8eda3c545b28101011602942a8871f042a06320fecb990efa325c955843083e73bd42258d30825f003c5ba8ae1024e2e22096c12f025906ae00786e90959067e00782b313c626e44c38a3d147e0f1436c8f74825f003c0978a28832f4d8c06080a30e6505d600789a0828b003c594412f801e2b4c3ca8987139e020c8d540d9801e28144dc82a1139d020e00789e306a22812028c0370b12002c01c91f10772014411e83d70f8646747a48175016e19540fe80d901061a847e68ccf04da065c171839a81b30f5c3648fd301b23f3428f40d9a7961d3c1cd863b16c9020e2cb859d0355014601b887b001600e404185630a9642b406c85790e9a0142042c08516421b6458040858dae1b745824083847e003c0a28083006e162443d800b007247c41dc919d0eb207cc1068b7b049a021496f838f072209ac05b842904c1021613183410b1221ec1dc83f5010a067c1328101025e187c1fc870904d909961dc906f0bd209aa131c589077210947ee808b0722193a126c00f143e273c4c38a2905fe28f2106cb650eda040421485e8836f06dc6be805d1c7102160078139010a062407c8b19161a2c0c59185452105051601b8589001600e48f887bf028a0e3c106423f801e28c42868a12841b08fc1304083801e00dc0418b7b0dd21624005803923e2467406f83450caa003c06f8af1130e08346e281a31c39020e01b926910f6002c01c876d16ca04042f48429099647c406f80e1010508fe06f8344832f168c1dc819b032e195c3624227801e278c4e78a05147e27d498b8a30841b003c4e78987250e28a20cfc3b90a4a134c0cf86c883b3003c4f182c5147d020e00789cf143e28f44c388f1145100de01b80d900da020a0dbc1d91cc1020e0418037001600e42b1854b0af2036485681b70ea21aa40398298841315e4183875083b338e472c8e45238e39b2041c03701b201b40db83b9006e002c01c85630a9615e40ec905901b221ec0cd8307215a1ac43548385044e025435786e9027200747fb8b9507c202c4041818506de1ccc131823f0ba608bc29b82090e51020e0c680830419089e6c280df0dd204e40589059044e0d8c126827104ca25c2138c77f1b810996065898e849b28942868a0c844f3e04106c613041a0d444c8420d9c0640f46d440b181be1ba44e18a0113fa25ec4fd89ff0c9a032c05841d9806e06dc2a5800b16ae00e20dbc00b007200dc06c854b10f642b475b8051801600e421484c4806f003c01b8753041a16e411e83b913c6281451f8987145201441a886d906f2287c2a28fe110da3d9c3e28f790dd227d43308f1907b609c2028c00f041a16e44c38561006e28fc4f186d9140a0f1c1a8839f147a0ff450f85450c5e014474d868d0cc2268443892ef13e900de00782b3041a1c340058039044e16e41dc89e3130e0e7c1a88a290abe06dc366824d123a19ec0ec85cf016e129401b89f4849b003c514855f078a287c3aa8a3d098e12c418b86671c22068c7db420d801e093443d89e3139e28fc106886d1ece332c514424d801e2d94080876d0bd203e44f189cf140a28c41cf83510dba28a4665887f0faa0b6c49081d913ea0a744d041eb801e4c9a0f0c55d057904b600783048017002c3f382fc80ff276c4f289a916922772005c359001601fc17e812d0fc603e41d787c303ae46740f083a70db213ec4f88ac9056a0d1c16c894283c32b2c59688810fbe250c27d8b8e825b13c43a5831103d63d2420a82908017078417e812d001613ec81d887f0a0621bc7f08545141e286c5898274801713ec03f8275001628d2096c1e106a204b417241e1825a07841d386d9049a01fc4f4897b055a01dc2a289fc849b2cb412b88810a861f7c4a18b8083c30bf40f0812d849a04b417e8d8500fe300c27d8503049248044ce424d85fa36144bd837b00fe0bf409683db1412152c1de8eb70c1e1d1c174803b161e09345bf412d8dea1394096870104ca1c943a886d90dd23d4a132c265025a0bf41e7807f0be609d41a882e58ed60b92132c12d05fa078603f89e914120d1c2f9876b12f504b61328433025a13ec0f0877a825b01fc17e84e51fee0d2c1ed92ef204604b21fec00f147a01dc4c383c50fba21ec4dc43e7878e0f9a005c5b900150c66152831880ff0bf43f3807f06b313ec4ef42ada4b21caa0dfc00f1461056600789e280ff13ec4e584fb00fe0d640ac858107f901fe272807f02b206fc6c281d706b21c9416387010dea13ec374864d17022cbc5ce8cd50559122e87e81b508930e1c90744198a9615947d985a703350d6603f81bf0aca0d621fec3a726e10f2650d89f10a8a0d0c7ef41bf801e273c0ac800f037e491a162cea5146106fe43f8bbd146104c63b68b65020202f478a8565017204c4030806b10f6012414f81d71b0a) (ReplayFast.packedGroup 6 0x281c0c881cf131228cc8e9886d1ece14444b68d8513ee1f1451541d7839e06f44c441cf8322075c0e7896d03ce002c01c8a33077629042a192bf233a27da0f3c1cf12da075c163803a83b3134c08741d793ca06442a58f9512da073e2888a32834f15f484b8576832f0f0c18c418395d60c440c181290c6606420bac74d0fd9056600585790ac600e2097c159037a04bc1d781cf032e05d40cf87c3034d073e0ac81cf025206f409788fd033d073e0ac819f037a04bc02881a78202069c1e541bd83ae06f48f8821b001e072628881be837b00e400581d7059204020dbc73525d104260058109236200e20d8c5c30b921ae2032c21d00c906ae21f8823103605fa040c7e7001f003c04041a7801e2bc20cfc00f13e9065e00789ce8323003c51e4183801e287a0bfc00f0a3105c600784ba828b003c5d84135801e2ada098c00f176904be0078986825b003c0e44129801e26e2093c00f14510406007896a817b002c01c4085810a4bbc08083b90179040604292ef07b6477c080816501160b0436541018c9209ba042c10100720214089c00f0a0e0202080cb9b255e18f2068c3811a2102f611e92fb1f7102c62a58f95007502962df905a81171c84391807c810b014432082bb03cd020e2a591f48093002c01c8b9508922e4201dc051001600e401d85630a9615e40248083172a2e443a88387080a483a041c0b10076020c00580390ac6022c202826700921ba42a590ad0af21aa435786b1010a014482c80a501a2060c0c2836f1f66066c044821d21120e1c0d881b7017a4e22068c75b00fd02c601d8083001600e42b1808b080a0214028813b0eae06141b18fb325563aba052c9fb141226b44fe8a01081a18d47974085801600e401d80830ac6152c2bc8085215a014404584050d52483c06f83870716431c14b408b801600e401d80490ac6152c59f4085801600e401d80850092158c2a58579080a1d42042c0850076152c0058039215a01242b193c10af10216024803b001600e42b1854b0af242b404186e904ce022c3548085027602940c08fb3033606c405840a589ea01fa042c03b0a96002c01c90ad0ac615e404586a90106099c02486e900a2029424d838707160a6c04281bd016302c409380bd8a1a28d44ef83c91395029601d800b00720624083818d0a9642b42b1857901161aa4041809500a24aac0c9902d018214dc05184d1014a0dbc16587910861029602486e9012a01441b182b1010b4cbc0428128811700ec041800b0072152c80b4083809200ec00580390ac6152c104407f8106022a024cb6500921db4080807f00ce02f2045d0651e1e1c4c7a140838d9a1c2c83287191e2101fe00580390076158c19880490a96405c00580390a9611548564049801600e401d85630a961c7c85680510eda3c54816853709a20cc41de807f009211c437582250922166c229877c80ff002c01c803b0ac60cc40288b95026a084c098818c809300ec3b6854b077a01440058039215a0294112849103da028c2b183310b36084c3148b65010606041a0871f1e2a40b429b84cd015e03e402484ab2002022c1b78197077e04b403f879502260344103822f0dee0ad436e81f72626205c99c411382260fac36e8170825b27fc4bd8a01056e27f2052c0a50076160c5cc800b0072158c2a58b6501060ef43b6871f215a014478a902d0a6e1344892810100920cc4096862b06dd049e124897d13b2049c4f5412d8a96002c01c90ad0ac60d8c33b84c504f202f4036807305324cbc1f487d0814b00ec00580390ac6152c38f90ad00a21db478a902d0a6e134437585790e621b345b2808303020d041de84cd01f20124198829f1fa2084c0f6800d0146022c1b78197077e029206ccfcf110e1fdc11040a5845e07dc06c80a50f2a044c10380d1025a28844c489e51456150423181910ac21484490412d854e26a44d8897313660ad437b83170ac2068c18f411387d61fbc7b381130aba3f3c1978d70822727740d389ee814b26b450389fd014a044a06cc00702fe029437b80d1846a27da052c6f713d1022e1b182b1133626644d1898f05fe25c2041c03b0a96002c01c8563215a0cc40c6808b08f6131201dc051001600e401d808301a2036400786e916f639d40a28248810703440058039007601440418b1b0355020e007803b16f61ba406880a500a239d4041860721b9020e041819e81a31d4c01dc0a500a21db401d80d103fa2c3a068c0a501a20394355875481a302942388f150076108c00580390e622e64375877d09a21afc35880d108f61d7427b40d1814a00ec028876d2556401a01dcb6502023c54052847100a21db41de8551001600e40968b0f16fe2e642c186eb01a2134436184291b9202f4130902921da073c05186070076084400782990e5a273a096c00b00721db478a80a508e201441de871f0eaa1aac35286070bfa0fc4072807d09a21afc36184291b9240a413080a30736084414c812c825307cc1248e44814b0294094800b007204bc02881d901b32e6c58d80d9044d07660078b7b0dd20d040ec8e7506c643720ecc00f13c628143ca89b9130e28fc0ec8a3113ea2b5c0c8887310f22fd415a87d705f106ae06c81ea825f04a40528083035504a63a980a596ca04a4052876d0202002c01c820d017a04bc0368b94841b04a405280510016)) (q (ReplayFast.packedGroup 6 0x3c43d81bd0a96071c2bb857d0aa6158c3a580390f9a1bec44089531032047c4ab896f12ca0ea431886671d36147427441c7825a003c0de854b12a60644278840712b225941448038825b003c43d895703920b1c0e389650cce1a0c0de83e312aa217c1b280df024603846d38d7b06ae1f843cd812c8393256c0e38965037a0e944aa81c9039a22444368f67208e3ddc52341cda08e2a5a0e4c9650aba071c24f80af075e0c443a5862907f61fb43db8a76838f064412f895c838301cc2bb41bf8a8e027a039c5f500e6158c21a41b991a207020a9c18f02a6003a0b9c18902e506860bc816319f9067e2fc801e832b08340a0417582ce1d0c703416f82de045c5ad41478456415419d4141899e118400f4131896a007a097c549013d04a62178783229610d2093c1bd06e904262a390708203130404f40b5933a269405a899481fb07dc52d40f38a76155a059c40d003d027e079809f021202ca079c0fd037e03cc1228127033e1ecc43f886f0a224a240808271025103f609380f3048a067c15987b310fe21bc8e981be81e7154404f8f9501670724080409f813e06fc01d80b2813f06fc04f80b38a22040204fd19d025d01de28b801f803e153c07983af1e8201dc04f800b061a00e425390ac813f0b144b04077803e03cc7a081bd049209d42b1827880a71d2c41c83e4803f007c04f80f3037a25f403b83af1e82014c3a683ff07aa27ac0ba81bd0a96037c3a680b304123602059c74d141a118c144866f048645ac01c40779e82014c1d781751389014e50a8f4100ee0504059805301fa4ba44ec405390ea2024436814101e6127c05781bd00ee051c2a28c3b15be3d9c7b780b301e606f4124805300ee02543418e691ef643fc06189eb0262196c0ed89c4828f3d9c07981bd15ba3ddc5d240b3828203cc059854b1f2a003c0de824900ee25f45078e7b234a123c4f5414180a6285a098c6e916f2399a07ec0b30e4e1b5c5d34053803e014c3a589fa80ef014c03b874b01e501de50b862f1415014e00f89fb0a9603f41c3819b072201dc0de83d7049202640988e6b00a609b40e38e490d263992098c683081e07ea07ecfed01e7007c4fd4077803e01dc04fc249037a27ea03bc01f13f62c3c1de83ff01320f5493689eb25aa03f2029c2150c5e18c4598401f83c2014c04f8fab078e04c47a0801f135e28342ae81d10e8203cc4e2887f10de1ee4505814112fa159403b8195150d050604f89af026228344cb81d1138a014c7d58f41034227643f382cd12c20b4c4f5401f828e1bc404f89af141a25f400f89c51e8204c40f0897d013e26bc0dc8a0b034227643f3896100a6027c7d581e105a627ac3c98f410fce116c32f81cd02820cfa0d0c1e102620f8c163803b0341051e5068131013e26bc0e889c507be3d042b281b50dee1bd44f58147007107860298a168167150c2a28ba6813f014c0988a17013e02cc0d0c9611686283a059c09f058e014204fcf4113b21f9c4ec8053142e0e8c125813112c206844be8561013e27ac10980b3138906861d98053142e0e8c0988f410b0a0dfc4f589c506920784506405380a60f8c7a080b1058a003a029cf410c1e28540298996828b1bd401c405380a621ec4d78131056d014e0298683078e04c47a083e3142e282c1d19195051a21e47f18f9d0fee00dc04283ed001e0d244f5405383423d044f583c7026205142f98fe30632014c5a74145828a25f20d0cf41028a06841ed856d12f906861e381311e823f8c0a281a1001e47743f78f671f9e0ef42c28ade8343073c7a04145826215840d089eb028a271433e8493058627641aa83a10572003c32089ae828b04c49798144834304c47a083e3234a02c400741458ac20f1c09883db059a08040a281a10fde3dbc7b386db035247a41ca923e828b04c41a0835107ce2c9a098cf41026209242b2909504f20cc4262413184920af44f58b9b026215946c282791b22003a098cbb7026202d40a242bd9e8209242b282bd0fce0b04162c511141d0b0613c800e857b0f8c01d89d912c20e7c37b83c1142e1b6446687c5141906860d082491e8e4bac1d08b2685774a0c01c4213860626bc15d89d883730f1c0dc8212857727ac04a8fa0856f1a1c50641cd86aa0e8c31f803883730d043dc81b9039a21b44f592c51389010e20e8423008647920b9c173001d00de3f380368563144450042ad878e084a150c51114490a762888a1a85231ba43c742758e023cec00342718b1201440058b6f007202dc32a858a84df1d1c5a242678a963ecc0cd924f00c2426a093c55d024d02ae055839a82130d7408442658f9243e2131d003086109862cb93a4849b12047bb42478322091c5798b1c848f18c43178aee847f11dc83a87ff02e108d62f38b84844f177c68b421b82ae376210acbab0c662cea109c3a108f20fb20d5c4df0355084673584131ce9083630587b10c2108265a68ba501962b720fecd0b02ce379a0fbc3550aa907ce2b0932a82e72eb4123817302ba33ca0f5c527220d079e36290ac83af144400741cf87c602c20c8ca3309f606440eb8a41039e26240f389a7140d079e01c8a3303ce14444b641e7839e262458d81cf13122e6c4fb83c10322075c5208549215a2e5425580c30322073c4c48565146628ac0958a5708c62884286827881e70f1c07941d783ae) (ReplayFast.packedGroup 6 0x54404f40e3803e034e78e8d351d9211cc12a879d0f4a1da419e88d91e3e034c6d6823b01c617840f08f211d2a05d2014c5c50c0a00a2006c00d1acd057600f8d4282a311bc3018605098a152c8569372828f0dac31187e2826f15cc1e841318c0606443028275026228642df85c30956027c2a38146824b0e9c0f9411d8ef61e1c7c3411b823634e413c8d468237007c1228f24815702ac29b40eb800636fc01e8d3481ab091c06a40e981d23c8c12f8d3c81d307ec00f8d4481cf14444c140c7823e027a04ec23d07b63e8431c407987ae08f41d68ff31e0a4ab498f8fb904d60b9c10b405f8f02064202bc4c3013d010e09b895e8067458c35382988063353413c8d3c805b4d0c03f402b8d8e1bf2014c5e7005203ac87c802b04be007c76e82d11dd100ae69381fb1a520b4469940298bce00a4114821f005634740168d2703f600f42de8d2922c6338401886090b2a16fc2e08d2d1a6200cc8318d2e8067072c2ef82270c2e1eac89380c7228d00c611486b11a6500b613f8683005a34a401885dd1a5a45d467080431a5e00cc69940438942177c11382850ff900c6016827f0bce0c0466e8d290b86338404e809f023634bc019869f008500b613f845922c603a43568cdd19c234bc69681dd0f2e089a015c21f04be007c016802b1d823b0c358827e8057087c016801f04be179c03b8029039600c476e91630d62366430485950b7e015c6af90630055015e2f386b11eda3b943858ee70c1216fc770859722c6087c13880770492015c0078239156a121c27585b480af36641b483631f9a3b8c14c85df044e0a1430b9127018e2d02018c029005e179c0e5827f0b8600cc34186b10d563bb477585df0c2e16dc018804b084211bc8ba8d9b044e1eac424900d09c218dc0ef86bb0e4a1b3c16386e71ddd00c60148d6100560c046cd402d803e097c03b80291dd23bcc763827f08b2458c07486ad1ac6368c015c02b0ee21dbc806876903ba089c77c402980be344c014824504be007c74480031d0a179c1668b2a805300b402f8d1305b200a2016c05f1a26015c02c8def1cf200b47418e271d121c3c08e402d80be344c02c8e790bea015c6f787190e263a3c77b8e908053027c0168e89024a00a422784531d0a01e4007803103ce00e2018c05f1a2600c40928e910e263a0c01481811b9e137c073407980be344c0168e89089e3a1401884530bce049474887131d0611bc0ae821f00f239e43b8876f0bc23f9c3b4828d00f607fc26f8def0606373c0c080ed05ea05420aec5471d2646640a3c1eb092d04960168e890bca00a402f8d130c8e113c74280310b1e01e474787750b821afc40e807d02fe137c3b0809f0dd6373c2a483b705de445487284f504de00340a386250659039e0bf82cf103d00b638a8e8f0e1e3a4438d8e830eee37bc7498029035600b42268e8502ba373c17785ad0dd2027c188803a805b1c54747870f1d221c6c74187771bde17c435f85f70052017c68981411d4e373c01680e700f21dbc3c590e7024906ae3878e910be21c5474786bf00be344c323800f05123a142e681c30836027c233857f001a1bf208ed0211d21017e02f845100520474001805f1d0a115c7448e930e3616bc38a870f1d063a3c74887770e0a37bc73c85db02ba373c17785ad1d1611d434882b31082204c0b8415d82ba06aa09fc2f5013d04d60509029027e037208ec45500bf43e42f385f11d121c3c748402989ca092428380291d120b6c387871b1d223a0c02f82c1001e12f408e862c80bf00a4744870f1d22141c12484fb00be04d2014c50709f600a4005813480530924272802905c6115c1698d128053139401482490a0e003c23784fb05d237bc22b844f05c90ba61248507001e12f42a384e505d23a3c38c8e83065241c40a742e989ca4452172ce851a2600c414688030ef2015c03c42e389ca00a68a180291bdd0b6e283824909f61394744870f0e2a1c6c7488e8f1d063f941178a6300bf0b6c6f785f11d12139438a8e930e363a3c8a28e8320163f94746830306ba39e42eb85ad00be3a2c0ff85ab0d0a1da441e82b285b717c42728e890e2a1c6c747901b1d050b660bc8e2285a70b4c2448e8485a740846f7805702aa007c01891151d1e0bcc40182cf8ef201e2144c0310b5e30dc007877108de3f9c14442cd8d623a4a165cd0902ce3792164c00702f2058c680426f898609ba00ac543002905662a581588067170c01942c5813e158c01c800b12be280404f856309fa00e2161c5790d5215da160c2b9030a0af63f1809e849f151412742b98162027a15bc36106ba00ea159c4370bf505fe21b817e82e310dc0b8428d886e1042144c4372081007e220801e84f310fc00f42758966007a138c50d003d097e223801e8497141400f42498a06007a122c44b003d07f6222801e830718a40c141a1834207f206cc3c701b1090e11e82e8826712fc099423f887608fa115c5450755089e02e8226814b1a7c05242158952027a109c4ef09ad08362a58fb300823e3a104d0f126e605020fdc439003d07e643d800e83c3143c00f41db897a027a0e6c99b133226345a48994839311b429b412d82aa04b401c41c79c12007c21e8d00825b141c08fc1c712ca199c24f800f023e124418884bd003e12ac09683cd10f6255c4b783a90c6207e41b9411f825a))) (q (q (ReplayFast.packedGroup 6 0xd0443d8037021213c40c8849f015e042c4ea90ff10fe018c4ee410b813e21ec01b85450fc603e4754834109e2064424f80af25d221d4404822b172627ba084c98b12f207144bb41058d0237d207ece87045d03ee43e8013227d03ae811810a81bb05042df819481af33cc0b482ca81a705e46f140a990f60212051c06d0151022e374902d03da196c26280a30d9214dc0008453084e11342e9808a8093423408781d901de13dc826804880eb05e403a817d059502e60ac809e816b091400f8f2a816315f404f40aba15a027a040c13b01020b043ab408182760adc0c64037806e02044ed4037943600dc04f80b103ad00de01b829d001d00de50d82c7006e25fc04f80ab13da14e41b08a230dd23f541d388cb10da3d9c02881830cb62bb48f440ab806e25fc05592c9144502ae04f874b02b100de01b81bd13f900de01b8039022602f401bc08113b60f8c04f8b9b13da0d0c05c8a230156003c01b80b481732e6c4f6808113b6027c05c85f3138d020604f829d010102d658d9347016902e604f8197046e064475b89b0815703ec50d400b8016027c05880d28017002c01c80b9137a02ac1d88b73013d02e60058039136a035c4b980b913564674069c0d3136902e687f8fc90171035e8f880d38a22255a055c09f077e0f641ea89731356158437b80ab0e961d044de887f10de26d405cc09f0a223a944ab87e7135102ae368809e8017141c005895680df027c260806f001e1d3402b824b0da200e2037c09f0e9a056202ec3d308c60bda02dc74b016101463f38050809302ac0e4403b813e1f9c00781bd01ce027c01d84f107ae085423e819100b6127c0578f7710fe201c02489ed045627e2024c09f007613c40c8805b1eee22043ef854b04860f5c3f3800f069a1bdc08a824d25a20c6a01dc05b0aba012404f87e7001e06f402e83cd0dee00ec3a289831396221408a846480c7201c115405d8076161c4f8405b813e1f9c02cc2a1001d012604f87e7001e0164150809f0fce003c337804880b3198404f87e3020a043424f854b04861bca024c5111395006604f87e7001e00640dd8a010077027c3f381d68033027c3f3800f01ce002604f8019037a0024849803a801300642a79071003221ec02c81a50a9e01240cd882b093602e40f28069205a1304248800900da43f2004c5650af206bc0a58d890011016600c854f0092066c415849b017207bc84690fd0c460372024c0190cbe00642b28387009212f492f838b2136098c06e4049821200660de8019013e00dc2a580488033027c02e8083020a0a0c1da849b001e06f4069805900b60dfc2f4801921fa083c0fb8e331bca264c3bf831504e6393200cc37f037a0064037806303ee35dc719827b131d018e0de80fd1c7d016e02c80d300c60174041810d076a126c00781bd01ae38fc0be8d0680b3034c031805d010604341da849b001e06f402c80d700b5034e02e8283024d02d650c8a230642271a02ec0b500ba003c0de837701d638fa05ac0b5001e06f404f854b133226544c8834f01a6050c4c980d707720dfc0cd898f01f20a940c88eb7038a269206bd32f211221aa069c1bd00ba02d405d8f15001e26344d28999132a26441a782ac816b1db402e800f037a1ba41bb91510ca101a62a58393071a07940cd405d837a017402c809f265e1bb42a5824307be17cc131854b00d20c1c05a803880d307340c8405d80b2027c06b813100d2034c2a5920f0326018c00781bd06ee0172098c059013e152c84d819b245607b2075c1bd22a1035e2a585650915034e04f8fb301da035c06940e396b2027a06bc09f1f66126c1c3838b0aca152c2d9868b01ae098c04f8063037a12f494b800f0432016c5cd836c80b705ec02d40d3a12a027a031c0d300c6214c9298fb281a7159487e81b500c20e1c92d405d80ba05dc0b68cec80bb34940b58dd480b3016404f405b82f2349202cc87b037a00dc00780558a22267201ec6110c12000e2c9860521f218148638002805f01dc1be402980ee048a001c0030c0618142c986e08013474484d82250ea1000e0018055005e00a410f82290b8a16fc2e0860522fa05442cb85a9003e34646908cfb1aa200f426e84170ff61da411381f100f6353c1818fcd0009000e02a802f0052087c11485c10c0a16a402c8003007a2cf43ce87a50f16200400f937322fa0544272841709ba07846918cff217a09ec004805a8007000c04f805500b200bc11485c50b8218148b1801f1a3613748be8cf521fa068c4c14059805e181400f802f005208a42e285c10b5234140698d0c80ab00bc302801f005e000c8b18029045217142df85c10b52337c67280d319cd00be02e800322c600a410f85c50b8616fc302802f1b0e36bc6c98d7900b2038c0af917d1add00be02e8029043e17142e185bf0c0616540178e551c4a38d412a93bf20c6395a017c05d0052087c2e285c30b7e180c2ca80551d3a3b2c017817921ee418c79640558c0a164c21880290b8a170c02e805502f2038c0388df1034601c400191630c06181426490fd04e2260a071c02f1fb611ca02ec00322c600a410f82290b8a170c2df86030b2a345468f8d3919c6095402e939920c634ea069c03d02e9000e2e281310452170c07580030052087c2df85c10c0a16a4069815d01c635040bac47309ba1e94400841702a3) (ReplayFast.packedGroup 6 0x4bc055412d80f6046c4c080ed001e040c09784ab037602ac09681b8823701ec076800f020612ac0c18149007213f4512407b80f600da081c4ab023600dc03d810302962b94255815100d202ac15d414b80d2040c0a8803700f612ac51689810a8a05940dc814b015600e20b2cc9f048221e2081c4ab037a040a0a8c151037a12ac0818151806e01ec25580ed001e28b44c0854500d202ac01c814b037627fa0a5c03b04ae277208dc0b5001d040e3a8815081db12ac05ac0ff017901ee2588190809b0d4c06080f4804f03b40268026809f06cc0da83df252d012e9a1901e807b1bd455040338096013a006c00d0816046c006803303f6007c6a040338066179c358803c8067003403d85e70602431c01e81010d4e00dc01980b30e5a272a03dc0b526e500360c5814b030a05fc0818165218e3b340df825f1e6a120c006800500f60c4c01c84e71c2501ee27280ef0a6e13b4709831500f61ebc3c687370e16376c5358f3e82cb0594081c14b1e4a179c0c58103034605fa0c5c14b02fe0ccc792818b0347097c78e418b898a1ac479941859976329c2e181d482ff052c69c8d4702cb170c87990068297091469c8be303fa350438a8d5114d633c424681bf0906003486380051a42052c27280ef0a6e13b42018cfa802700342f88013086100360df84830019052e01c831309ce33ea09bc42f085a164c8794103820200f205ac06902fd024e08d86891e4e007c6a4404f809e03d2009c013083d00c605a8030811b04dc04d408983621082031cb6506a6196a01fc9751386274c4e583c505a900b60318edf003e34aa001c00301fe00fc01682b9011a0224077836b0346062c32a84ed012a0704262402d811a03bc0c282b9029600b2001c03f0006068c15c4003807e02340018f30807f019c01f80fe80fb01f40b28102807f024c020803f01e9024e22a8092838306fc7da41b9806e064425889fe835f179c01e41ab853203bc0dc402da1f21d6c016409f839e027a02dc05b013d0146028809e826f04dc04f41a78586027a0d1c5d9013d0676234809e80a7014c04f407380e6027a096c12d013d065e106809e81ff03fc04f419584ce027a0c1c9a7013d05fe8ae809e82fb0eec04f417ba0fe027a0bcc1eb013d05de418809e8107020c04f41758c1e027a0b6c419013d05ae183809e82d30dfc04f415f880a027a0aed19f013d0566278809e82a3427c04f414b8802027a0a4c309013d051e14f809e82872c5c04f4131a182027a093c7e7013d049675b809e823f126c04f410f893e027a086cefb013d042e853809e821343f404f40f59f66027a077c563013d035e3a3809e8177159404f40ad8e9a027a04ec74b013d026e2bc809e812315dc04f40798aea027a03ac571013d01a62a5809e80c7091413c8d268093444c88f82988003027c29985290a5e14d42bc85b5026e015c000920f0092038438f865b0121012604f83930a6a14cc29785290af204dc02b872307321c8414a829b1fa2417a000c09f00ea14a40cd819d008e14bc29a85330af204dc02b85b50e3e02dc034800100c6333c98080788003027c29485350a6614bc2bc813700ae1c7c3a8809f0a5214bc29a85330af204dc0cd819d008e02dc034805700a201d42da800107320e4c38f826d0d02026c1b29047028e012421a409b8e3e00ec0c8803712e226444d28125131d02460958aeb198d01d61c98fdd00c7027c38f852f0a5215e429a8533026e015c3a84017813e0ee42a5819b013e0144311809f0f52027c03a806500c601441dc8017003a4ae407780ed0bea136c1ed809d00020ce419380ad202101d604f806504060804028809b00ea024493880bb03c6043c04f80650402026c03a809124e21c842d0856306f2152c33240bb813e1c842d0856306f20ee42a5937d0cca17a2048c09f00ea0194101820103c601441dc837f0a96066c04f85631ff6043203ac09f00ca026c1bf820100a2053c1bc800f03c6018c2a5809106e201d2048c09f0406024426181c0815b027c02880bf00ea003a04dc09f00ca0814101820103c6018c02883b9047a0dfc0a4837101ae042c04d85310a660e6c14780ad09a603d426a87070175026e04f806504020dfc03182030216042404f806504021c042b18063021601441b8814903c613d40d3809f00a213fc04d4109813e01441b881490772152c954809f0a3e02ea06bc09f00a2078c1dc823d071e0e5c31c80d6817702ec01c4065813e01440fc809f00c60424032805102920dc406b837f1bbe026a08ad045013d04360ec84f68217027c02881f88213027c084837f0772152c0ce92a10532019c3c14109813e01442a580d7008213fc85640d7813e0ee482240bb8dea04647024065813e019415f805123cd019604f83b90a9601940cd407580ea026c0bd80d681533fdc04f40658152027c03280bb1fed019604f805100c60ddc032409b859601d467c4065813e0ee42a5819d016e08f41ed8051052a026c19a83970139018e04f83b9047a1f8c1eb84f11d5221ec7c88063208e01949768fd120b612e41364065813e13c41dc83d71f2221ec11e8063208e16c424f80bb1d52014408f87e306fe0194191919320b238346254063813e3aa41a083d71f221f8c07c887b00a2047c1bf80370212018c4fc840913cd018e04f837f0fc603e41eb8f911d52)) (q (ReplayFast.packedGroup 6 0x11607780bb029900fe0b1803e806b03b443d82c5017606ec4c080d912e500960c880bb01be03843b1812300be3672002c005011a0262002c7010022053c0228e0f1bfe00942378005006a4dcc7e38050806b37fc7078005001202b434183e302e2181c40a80510f9e00d413b82ae800b064434b868f0d2a385470d8fbd00090116008814f0e0237fc04c801b008a076c0348e1503221a4c3468003000a386c04e930080d3117c164404580ee0262012c011029e1c040128dff1c1e385434b819100a202b40ac80358bda00d2012c7010022053c707802500d2383c30380ad008a04840e340698022053c3808191000602746ff868f0d2a386c0528004804b1c04008814f1c1e03b4004c02502b200940978069001201bc04b801b027a401c00d813d06660824863806d01de0fcc03c406780ce496a037c11b007204bc004811280c325544b881bb132900260308175001200e4097897112aa265433689a480af006c0bd402580120094097800f0036015a027c0ef1cfd010600d80b1015a06ec034807e804b006c058815f015a01bc00d812f06be25540058971132a00944c7403193960a945004023a23e01cc27b401385ba0bac07b400d801a1154058400d803e003405880310082004c0018e65004604249c280bb009d008e14380231b79004e00d8012808300c4058800d0006055404b809322ae087402081550036234c033924f0146399471e8e491c5e39c413e8d5a8147055c6ee8dd71bc21a340c8409382aa02c400680930083010427f40938006024c0ad81611b99024e10d8e528063442c0064013833e0642006c00d01d2004c0188f3904be3532018c24503fa3512009d37301de01e40df9026801b024c0068031012a004a006c0930062000c05188210446213c00690c7014e1c3c6a640a7848a3ad46b28ecf0b6e096c12c40a39aaa09147a240998022031a049c01b035d000e04c8e11003600fc0ed8003035e385a001c0991c2200fc0ed8279048a382c6818e8100060c7201fc0931a0600fc04c84551c21024e0518e170132024c708403f813200fc70840a38132384400d84530989026625580b0812709140348177012638842f8871521b6387a049c4530e1e385a048c13721e200c2046c1190071022e0fc804281130cec840838301d501fe162809080a3006c0a5404b830e3bc2022cc5b201e022407d8044805b059c069401f8572004605e801f025e06bc097802d00220d841b3813f02fa03bc034810f075e02d405c805107ea022a016c1070579004600f802d0bca04bc0be813f00220414025805101a900b6028801f002204bc30585970006063409d817d027e041402586ff01a90046097813f02fa0044028865a8023014400f813f0006063c00884d105f6043c09780470182064c0f487c301c1004607f8003031e0264077810f008e40b4008401f800600b40c4807f02fa0d8400f836b06ce0d0401b815101f226444d28b93132500b603f81810579007e04c80ef025e06fc09f80ab003e062409c808d005a13b489685370322067c2428092811b007c0c481bf015603bc09f848309da023200fc07f037e05dc1fb80ab027e0d9c0be812f1c32028c0c8819f20b2352c00f8f288147213c08f407f824e06340c7809902fa03bc374810f016a0144083902d0022084c03f40998a520004055408f803602c2037c06f09f62892037c03900c3006c07f405d80c204d202bc50701fe00e201fc4c50037006c05d810100ae04bc0348009037a00fc07181a70d620174047806f01760f745cd83130369023e0de800900d205b404182430baa0dc2037c37105d618aa02ed0c7046500fe0ca804122be4e140844001871a000200dc03f00ae0174863801b01460a6200dc10100ae44b400d902e80bb017401f805700d201bc29b80ef04a101be02b809480bb0174078852b0a4a00fc02b812f034e431c1288299263e01b40a48f8e80bb00fc02e806f013204bc080808f0166036c827927f014e0f6c14b832502a502ce037803f0132023c02b83ee8133015c33a839c80df0174080817280bb00fc0978057050e099201fc12f0202003c2558037007e026403781bb138601744ff4099820204bc073800e807f040401b8069025e003c02b803f12ea2604065897b015a00ec08783af057a02641ff8977008e0d041ea866f12f20ad43d0803901de0764046833313060aa40598e56819700fc4c08975020200dc097800f0786332c0e8887f110e25cc43787f7024a43144c5897112ee15141d188e3019e48e201fc101006e01bc0b2803f019604bc02b80288197040401b806f02ca04bc0078e691ede002c3f78772807f00fc0928e691ede1fbc080812f001e0bb436a403f824a01bc080812f001e040c065803e82cb12ac4e1830f13fd04f61998140823b13f44c140f5858a06ec08e4027825e0ddc303837102ca02ec1ee925f036a0c9409e812f01ea065c9158027045d059601c81650d4204bc1bb811f07160dc42ea80f50eda02a430380570d06416470c85cb001605ac6dc8db51aae367c11f82531b623ab46c7416b8a0e048a0b2c057016105462a285411469052e05686b680fb1e4403e4149808e04d2097c0b9015a0ae2096c7010bd61bf43638334823701a40b5410387a627fc51681bb06aa3ec451240ed80f6046c4c080ed001e040c255812d0576) (q (ReplayFast.packedGroup 6 0xc01b810f007602bc4bb8981036e08aa003c1bd0001000e00280010022003c2888003013a28d2001c00302b900060028001003e0ac400740018002001c01183c70035001e0068005032200dc004800700162d245124007801a002400389f10e3e001404f800f06aa06440ce8983037619f400b89ca80030034003819107c60a9c00580010e3e00244f88017006100060068191054e002c00283e3006e008c3a8862f0026007436b8015001a001404f800f03220f8c153800b002600743a882a50376000400b801912e900760068005032200c4042899c802f3e8400b4013801a001c0c88005050221b47b392b313dd001e006800900420f04002809f001e0d540c880070016081c11087f510b203b4116869a800f002400e8039000a027c0078013000d008e0048a3480430034002809f001e004c01b81910c66002c004801d0072001e0038982803b001404f811280370034002809f001e0d540c8824f006d002604f800880332e6c0cc4009800a075a003c00d0772047c05b8115008e05a434e825d0256038402e81a0800b000c006800507c606fc0a3809b0ea2006401740058006051c0028249007100160df8007000a0024500808103c2257a004c01b001200e200dc099027e01da003c1db0155001600281bd003e001c4af81e11401001e0018146800b001c002800d05e1001600681910022001409f812b01c2067c00d800d035d006e06f80291b6d001e43d801f0006006c02980068037000c00681bf0036076c0558079000a1d4200dc003037e025400382bd021e001404c8047003614dc81681788037076442f8054800b05140024001800204c200cc05b017100560068210802706ec8d2400d8006015a003c2b112bd000e00380030013141c04c400781de00e2001c0ef017a03bc01c800d000e0b14001800f03f205d400a400380260034003801b07a6000c07780390176045c00c91db1ed22214004814f0e0203cc37a8e0480270034012801c801300242a98b8b2466004a00ec0070036003400180ef0072007400c800f02ea00840288248804303bc6d58da504c21f6200ec0ef0039001e07780210e0200e437a802b000d008600680ef007200ac94180230056009c02f801b001a0f4c001855323d222147b481a9022200841008954805700340778039003200fa013c00d004b03bc01c80bb024600649414023801a017c925801b001a0f4c00180ef007247f40d680190222003c01281f900860084100820b034a29646cb402181de022200dc0bb01be006c149931f209e0a2c14780cd0a463e3a00dc01b01de02ec23580c3001a000c01c833b0042006415591e9110a3da4965895c804303bc061801d801a0f4c01c82a31cd1006e07780bb08d64c7c06f80030e0209841ed801b004242041c192610056179400e92ef03ea08c4950811e803b02ec37880c3003a0032010c0ef0e0202ec06f86f101860034100801d80c235b200dc0bb01be03bc38083db052604b200cc1bb0589004e004820107b603bc05d8a11066e11ac195400d81de00e405d850712a5000e0778003001a004c00d81370411004e0778751035e0242006c0ef0886003403a8208801b003405888390219003600d80d70161000e001800d01ae49b4010873a801b0034001801900260d1443d80a9001e481c13480230012181c00d80ef0a4601cc117808705ae074c14840138006003400d80090c0e006400e86a1005a0d040778039017601cc14c8013028221440438235034a0104026401380e6000c004800d01de148c2958033240e20dc8548f8f0026009a016c0090c0e006c077807303560d6c14882d71d5a20da00ec08f0005006605d8523209e4c7c9578f8e800700341a080ef0176000c085876d240e44dc00c8653003a214421a8049221601c4012917f034200b40b78cf6803b01cc085876d16ca03bc01c80bb0be210ac9579091053200948bf80c5006a012a00cc0ef022600e2001c523001a076c0318075003203bc001926d00ca2c3a001c0ef0d02000c1ad86230869006600680ef00720ddc00e807503b649b400c860d0d02032200ec00d06ee0ed408f920700ce0372001c0ef007202ec0a78701000611fc08c808a801b003405d80ef029e00e400e835b06950076006801d0a4603bc05d90b5215242341a9814300890076006801d0a4603bc05d90b52152053c194846b068200e4296852b00ea042c004860706b61ba4846851b06a60114099807d0522416402082e10246005401e8dc4808303bc01c80bb00824cf407a401da0f61172006c0ef0a5a148c00681db093a02fc00e804f0ea22d9483d80e500cb188c0344035806a0642027c0ef007202ec06b804f009b0b8400a80ef007213ec54f4015a66a259c00a896e807f13ec4b3402381de00e405d8041023900760a1800d801e007403a800d007d007600e800906ee03b400c907b0ea2397a00ec04d01de14ac032835b003a042c30386b500d60e2c27190d1108a008c1c4406b81de148c0cd86230251007607791e701ca0074034cb990869019600780ef007202ec295870106e2020c1da82ef05be41ec175811f2432046403280ef000604a43a840658176021c95591f307c2374417d80fc809b02ec29180df209e4c7c7c7902901424224035804d00ca0ee417591f280bf03bc0a240518c0e002201fc03f01a1) (ReplayFast.packedGroup 1 0xc002800100220162001c00d000615840028037032201ec1854003801a001c00080050322)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31799 : (runProg 6 (evenMask 217) (s31799,get4 s31799 0) p31799).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4057 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [23] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 58] [12] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [12] 0 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6701 := (m.poolC false [57, 58] [12] 0 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h20 h44 h60 h63 h64 h72 h78 h80 h88 h99 h103 h106 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u29 := Z1466
  have u93 := Z1467
  have u35 := (R u99 Z1765 99)
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s31799 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3639,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z967,(R (R (R Z4852 u8 8) u72 72) u106 106),Z967,Z967⟩,⟨(R (R Z1657 u80 80) u88 88),Z6092,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨Z2666,(R (R Z7342 u64 64) u88 88),Z2666,Z2666⟩⟩,⟨⟨(R (R Z167 u8 8) u20 20),Z3883,(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨Z1158,Z4975,Z1158,Z1158⟩,⟨Z1948,(R Z6464 u88 88),Z1948,Z1948⟩,⟨(R (R Z2839 u103 103) u127 127),Z7499,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u78 Z486 78),Z4331,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1359,(R (R Z5345 u20 20) u106 106),Z1359,Z1359⟩,⟨(R u60 (R u44 Z2248 44) 60),Z6777,(R u60 (R u44 Z2248 44) 60),(R u60 (R u44 Z2248 44) 60)⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z7683 u88 88),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z594,(R (R (R Z4776 u8 8) u72 72) u103 103),Z594,Z594⟩,⟨(R u29 Z1474 29),(R Z5656 u106 106),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u49 Z2490 49),(R (R Z7081 u64 64) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3733,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1025,(R (R Z4872 u8 8) u72 72),Z1025,Z1025⟩,⟨(R Z1761 u97 97),Z6216,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u113 Z2719 113),(R Z7397 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4006 u8 8) u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1203,Z5006,Z1203,Z1203⟩,⟨Z1987,(R Z6532 u64 64),Z1987,Z1987⟩,⟨Z2868,Z7529,Z2868,Z2868⟩⟩,⟨⟨Z533,Z4434,Z533,Z533⟩,⟨Z1388,(R (R Z5401 u20 20) u106 106),Z1388,Z1388⟩,⟨(R (R u45 Z2312 45) u61 61),Z6813,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7746,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z724,(R (R (R Z4794 u8 8) u20 20) u72 72),Z724,Z724⟩,⟨(R u29 Z1502 29),(R Z5732 u106 106),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2515 113),(R Z7116 u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3795,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1077 93),(R (R Z4899 u8 8) u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u44 Z1833 44),(R (R Z6304 u80 80) u88 88),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2764,(R (R Z7428 u80 80) u88 88),Z2764,Z2764⟩⟩,⟨⟨(R Z296 u72 72),(R (R Z4042 u8 8) u72 72),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u93 Z1293 93),Z5045,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2070,Z6668,Z2070,Z2070⟩,⟨(R u113 Z2927 113),(R Z7568 u88 88),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z554,Z4546,Z554,Z554⟩,⟨Z1413,(R Z5514 u106 106),Z1413,Z1413⟩,⟨(R u45 Z2334 45),Z6858,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7835,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z796,(R (R Z4814 u8 8) u72 72),Z796,Z796⟩,⟨(R u29 Z1554 29),(R (R Z5821 u103 103) u106 106),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2550 113),Z7167,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3854,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1120,(R (R Z4944 u20 20) u103 103),Z1120,Z1120⟩,⟨(R Z1870 u108 108),Z6388,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2787,(R Z7476 u80 80),Z2787,Z2787⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4218,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1337,Z5272,Z1337,Z1337⟩,⟨(R u44 Z2152 44),(R Z6736 u88 88),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2979,(R Z7647 u88 88),Z2979,Z2979⟩⟩,⟨⟨Z571,(R (R Z4741 u8 8) u72 72),Z571,Z571⟩,⟨Z1445,Z5573,Z1445,Z1445⟩,⟨(R u63 (R u45 Z2398 45) 63),(R Z6974 u88 88),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,Z3328⟩,⟨⟨Z920,(R (R Z4832 u8 8) u72 72),Z920,Z920⟩,⟨(R Z1604 u127 127),Z6008,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u49 Z2590 49),(R Z7289 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3583⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3675,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z972,(R (R Z4857 u8 8) u72 72),Z972,Z972⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6120,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2675 u124 124),Z7360,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z181,(R (R Z3974 u8 8) u72 72),Z181,Z181⟩,⟨Z1172,(R Z4984 u106 106),Z1172,Z1172⟩,⟨Z1956,(R Z6484 u88 88),Z1956,Z1956⟩,⟨Z2844,(R Z7506 u88 88),Z2844,Z2844⟩⟩,⟨⟨(R u78 Z497 78),Z4354,(R u78 Z497 78),(R u78 Z497 78)⟩,⟨Z1369,(R Z5353 u20 20),Z1369,Z1369⟩,⟨(R u60 (R u44 Z2254 44) 60),(R Z6782 u80 80),(R u60 (R u44 Z2254 44) 60),(R u60 (R u44 Z2254 44) 60)⟩,⟨(R u60 Z3054 60),(R (R Z7687 u64 64) u88 88),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R Z4780 u8 8) u72 72),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u93 Z1485 93),Z5667,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2494 49),Z7087,(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3417⟩⟩,⟨⟨⟨Z35,Z3739,Z35,Z35⟩,⟨Z1035,(R (R (R Z4878 u8 8) u72 72) u103 103),Z1035,Z1035⟩,⟨(R u99 Z1800 99),Z6244,(R u99 Z1800 99),(R u99 Z1800 99)⟩,⟨Z2734,(R Z7405 u80 80),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4013 u8 8) u72 72),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1222 u8 8) u20 20),Z5023,(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨(R Z2003 u35 35),Z6556,(R Z2003 u35 35),(R Z2003 u35 35)⟩,⟨Z2874,Z7542,Z2874,Z2874⟩⟩,⟨⟨Z538,Z4470,Z538,Z538⟩,⟨Z1396,Z5438,Z1396,Z1396⟩,⟨(R u109 Z2316 109),(R Z6821 u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R Z3180 u61 61) u64 64),Z7756,(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨Z747,(R (R Z4800 u8 8) u72 72),Z747,Z747⟩,⟨(R u29 Z1509 29),Z5757,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2522,Z7125,Z2522,Z2522⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3811,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1091,Z4926,Z1091,Z1091⟩,⟨Z1837,(R Z6336 u80 80),Z1837,Z1837⟩,⟨Z2773,(R (R (R Z7433 u64 64) u80 80) u88 88),Z2773,Z2773⟩⟩,⟨⟨Z316,(R Z4058 u20 20),Z316,Z316⟩,⟨Z1309,(R (R Z5201 u20 20) u106 106),Z1309,Z1309⟩,⟨(R (R Z2081 u72 72) u103 103),Z6680,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨(R u113 Z2939 113),Z7589,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z558,Z4614,Z558,Z558⟩,⟨Z1419,Z5532,Z1419,Z1419⟩,⟨(R u109 Z2358 109),Z6870,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3305,Z7846,Z3305,Z3305⟩⟩,⟨⟨(R (R Z803 u8 8) u14 14),(R (R (R Z4818 u8 8) u72 72) u103 103),(R (R Z803 u8 8) u14 14),(R (R Z803 u8 8) u14 14)⟩,⟨(R u29 Z1564 29),(R Z5848 u106 106),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2554 113),(R Z7191 u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3866,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1140,Z4955,Z1140,Z1140⟩,⟨(R u109 Z1906 109),(R Z6404 u88 88),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u63 Z2796 63),(R Z7481 u80 80),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R u1 Z420 1),Z4246,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1345,(R Z5313 u20 20),Z1345,Z1345⟩,⟨(R Z2215 u35 35),Z6748,(R Z2215 u35 35),(R Z2215 u35 35)⟩,⟨(R (R Z2995 u106 106) u124 124),(R (R Z7651 u64 64) u88 88),(R (R Z2995 u106 106) u124 124),(R (R Z2995 u106 106) u124 124)⟩⟩,⟨⟨(R u44 Z575 44),(R (R Z4745 u8 8) u72 72),(R u44 Z575 44),(R u44 Z575 44)⟩,⟨Z1453,(R Z5601 u106 106),Z1453,Z1453⟩,⟨Z2435,(R Z7035 u64 64),Z2435,Z2435⟩,Z3337⟩,⟨⟨Z927,(R (R Z4838 u8 8) u72 72),Z927,Z927⟩,⟨Z1623,Z6024,Z1623,Z1623⟩,⟨(R u113 Z2605 113),(R Z7305 u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3688,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z985,(R (R Z4862 u8 8) u72 72),Z985,Z985⟩,⟨Z1734,Z6148,Z1734,Z1734⟩,⟨(R Z2679 u124 124),(R Z7376 u64 64),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R Z189 u72 72),(R (R Z3990 u8 8) u72 72),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1192,(R Z4994 u103 103),Z1192,Z1192⟩,⟨Z1966,Z6496,Z1966,Z1966⟩,⟨Z2852,(R Z7510 u88 88),Z2852,Z2852⟩⟩,⟨⟨Z512,Z4378,Z512,Z512⟩,⟨Z1376,(R Z5373 u20 20),Z1376,Z1376⟩,⟨(R u60 (R u44 Z2258 44) 60),(R (R Z6792 u64 64) u80 80),(R u60 (R u44 Z2258 44) 60),(R u60 (R u44 Z2258 44) 60)⟩,⟨(R u60 Z3061 60),Z7721,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R (R Z4786 u8 8) u20 20) u72 72),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1490 93),Z5708,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2505 49),Z7093,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3762,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1039,(R (R (R Z4884 u8 8) u72 72) u106 106),Z1039,Z1039⟩,⟨(R (R u99 (R Z1814 u97 97) 99) u103 103),Z6264,(R (R u99 (R Z1814 u97 97) 99) u103 103),(R (R u99 (R Z1814 u97 97) 99) u103 103)⟩,⟨Z2749,(R (R Z7411 u80 80) u88 88),Z2749,Z2749⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),(R (R (R Z4019 u8 8) u72 72) u103 103),(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨(R (R Z1227 u8 8) u20 20),(R Z5032 u103 103),(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨Z2033,Z6608,Z2033,Z2033⟩,⟨Z2883,Z7553,Z2883,Z2883⟩⟩,⟨⟨Z543,Z4498,Z543,Z543⟩,⟨Z1404,Z5464,Z1404,Z1404⟩,⟨(R u109 Z2322 109),(R Z6826 u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3195,Z7761,Z3195,Z3195⟩⟩,⟨⟨(R (R Z771 u77 77) u80 80),(R (R Z4804 u8 8) u72 72),(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨(R u93 Z1530 93),(R Z5769 u106 106),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2526 49),Z7134,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3823,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1106,Z4931,Z1106,Z1106⟩,⟨(R u99 Z1848 99),Z6352,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2778,(R Z7442 u80 80),Z2778,Z2778⟩⟩,⟨⟨(R Z324 u8 8),Z4078,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1322,(R Z5227 u103 103),Z1322,Z1322⟩,⟨(R u109 Z2121 109),Z6692,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u60 Z2949 60),Z7625,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z562,Z4714,Z562,Z562⟩,⟨(R u60 Z1426 60),(R Z5544 u106 106),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 (R u78 Z2365 78) 109),Z6875,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨(R (R Z3312 u124 124) u127 127),(R Z7851 u64 64),(R (R Z3312 u124 124) u127 127),(R (R Z3312 u124 124) u127 127)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4822 u8 8) u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5964,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2558 113),Z7207,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3555⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3875,(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨(R Z1145 u88 88),Z4960,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1925,Z6428,Z1925,Z1925⟩,⟨Z2810,(R (R Z7485 u64 64) u80 80),Z2810,Z2810⟩⟩,⟨⟨(R u65 Z441 65),(R Z4266 u20 20),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1350,(R Z5323 u20 20),Z1350,Z1350⟩,⟨(R u99 Z2232 99),Z6759,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨Z2999,(R Z7665 u88 88),Z2999,Z2999⟩⟩,⟨⟨Z579,(R (R (R Z4768 u8 8) u20 20) u72 72),Z579,Z579⟩,⟨(R Z1462 u124 124),(R Z5610 u106 106),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2469,(R Z7067 u64 64),Z2469,Z2469⟩,Z3352⟩,⟨⟨Z932,(R (R (R Z4842 u8 8) u72 72) u106 106),Z932,Z932⟩,⟨(R Z1631 u64 64),Z6052,(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨(R u113 (R u99 Z2615 99) 113),Z7310,(R u113 (R u99 Z2615 99) 113),(R u113 (R u99 Z2615 99) 113)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3719,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1018,(R (R (R Z4868 u8 8) u72 72) u103 103),Z1018,Z1018⟩,⟨Z1750,Z6184,Z1750,Z1750⟩,⟨(R Z2705 u61 61),Z7390,(R Z2705 u61 61),(R Z2705 u61 61)⟩⟩,⟨⟨(R Z193 u72 72),(R (R Z3998 u8 8) u72 72),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R Z1197 u88 88),Z5002,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1972,Z6520,Z1972,Z1972⟩,⟨(R Z2861 u64 64),Z7523,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z522,Z4406,Z522,Z522⟩,⟨Z1383,(R Z5385 u20 20),Z1383,Z1383⟩,⟨(R u44 Z2264 44),Z6801,(R u44 Z2264 44),(R u44 Z2264 44)⟩,⟨(R u60 (R u44 Z3068 44) 60),(R Z7731 u64 64),(R u60 (R u44 Z3068 44) 60),(R u60 (R u44 Z3068 44) 60)⟩⟩,⟨⟨(R (R u78 (R Z719 u77 77) 78) u80 80),(R (R (R Z4790 u8 8) u20 20) u72 72),(R (R u78 (R Z719 u77 77) 78) u80 80),(R (R u78 (R Z719 u77 77) 78) u80 80)⟩,⟨(R u93 Z1497 93),Z5713,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2510 113),(R Z7108 u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3470⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3773,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u29 Z1044 29),(R (R Z4890 u8 8) u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u44 Z1829 44),Z6284,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2756,(R Z7420 u80 80),Z2756,Z2756⟩⟩,⟨⟨(R u78 Z282 78),(R (R Z4030 u8 8) u72 72),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R u93 Z1281 93),(R Z5038 u106 106),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2055 u8 8),Z6624,(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨(R Z2892 u88 88),Z7562,(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨Z547,(R Z4526 u106 106),Z547,Z547⟩,⟨Z1409,Z5469,Z1409,Z1409⟩,⟨Z2329,Z6843,Z2329,Z2329⟩,⟨Z3207,(R Z7807 u64 64),Z3207,Z3207⟩⟩,⟨⟨(R Z776 u77 77),(R (R Z4808 u8 8) u72 72),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u93 (R u78 Z1534 78) 93),(R Z5792 u103 103),(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u49 Z2530 49),Z7160,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3530⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3829,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1111,(R Z4939 u20 20),Z1111,Z1111⟩,⟨Z1856,Z6369,Z1856,Z1856⟩,⟨Z2783,(R Z7450 u80 80),Z2783,Z2783⟩⟩,⟨⟨(R Z347 u72 72),Z4198,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1330,(R Z5261 u106 106),Z1330,Z1330⟩,⟨(R u44 Z2138 44),(R Z6708 u64 64),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u60 Z2959 60),(R Z7637 u88 88),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z567,(R (R Z4737 u8 8) u72 72),Z567,Z567⟩,⟨Z1440,Z5555,Z1440,Z1440⟩,⟨(R u63 (R u45 Z2394 45) 63),(R Z6944 u80 80),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,Z3318⟩,⟨⟨Z883,(R (R Z4828 u8 8) u72 72),Z883,Z883⟩,⟨(R u93 Z1582 93),(R Z5984 u88 88),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2577 49),(R Z7247 u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3570⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3879,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1149,Z4968,Z1149,Z1149⟩,⟨Z1940,Z6444,Z1940,Z1940⟩,⟨(R Z2835 u127 127),(R Z7489 u88 88),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z459,Z4314,Z459,Z459⟩,⟨Z1355,(R Z5336 u20 20),Z1355,Z1355⟩,⟨(R u44 Z2243 44),Z6768,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u60 Z3009 60),(R Z7678 u88 88),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u44 Z583 44),(R (R Z4772 u8 8) u72 72),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u29 Z1468 29),Z5615,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R Z2484 u80 80) u108 108),(R Z7072 u80 80),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,Z3359⟩,⟨⟨(R Z957 u20 20),(R (R Z4847 u8 8) u72 72),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R (R Z1653 u80 80) u88 88),Z6072,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u60 Z2645 60),Z7330,(R u60 Z2645 60),(R u60 Z2645 60)⟩,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3641,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z968,(R (R Z4853 u8 8) u72 72),Z968,Z968⟩,⟨(R (R Z1658 u80 80) u88 88),Z6096,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨Z2667,Z7350,Z2667,Z2667⟩⟩,⟨⟨Z175,Z3884,Z175,Z175⟩,⟨Z1161,Z4979,Z1161,Z1161⟩,⟨Z1951,(R Z6472 u88 88),Z1951,Z1951⟩,⟨Z2840,(R Z7501 u88 88),Z2840,Z2840⟩⟩,⟨⟨Z488,Z4334,Z488,Z488⟩,⟨Z1360,(R Z5347 u20 20),Z1360,Z1360⟩,⟨(R u60 (R u44 Z2250 44) 60),(R Z6778 u64 64),(R u60 (R u44 Z2250 44) 60),(R u60 (R u44 Z2250 44) 60)⟩,⟨(R Z3049 u124 124),(R (R Z7684 u64 64) u88 88),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z599,(R (R (R Z4777 u8 8) u72 72) u106 106),Z599,Z599⟩,⟨(R u29 Z1477 29),Z5663,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2491 49),Z7082,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3735,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1029,(R (R Z4874 u8 8) u72 72),Z1029,Z1029⟩,⟨(R (R Z1762 u97 97) u106 106),Z6220,(R (R Z1762 u97 97) u106 106),(R (R Z1762 u97 97) u106 106)⟩,⟨(R u113 Z2720 113),(R (R Z7399 u80 80) u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4007 u8 8) u72 72),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1205,Z5008,Z1205,Z1205⟩,⟨(R Z1998 u35 35),Z6540,(R Z1998 u35 35),(R Z1998 u35 35)⟩,⟨Z2869,(R Z7530 u64 64),Z2869,Z2869⟩⟩,⟨⟨Z534,Z4450,Z534,Z534⟩,⟨Z1391,(R Z5410 u20 20),Z1391,Z1391⟩,⟨(R u109 Z2313 109),Z6815,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7747 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z729,(R (R (R Z4795 u8 8) u20 20) u72 72),Z729,Z729⟩,⟨(R u29 Z1504 29),(R Z5736 u106 106),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2517 113),(R (R Z7117 u64 64) u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3799,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1082 93),(R Z4921 u20 20),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1834,(R Z6308 u80 80),Z1834,Z1834⟩,⟨Z2769,(R (R Z7430 u80 80) u88 88),Z2769,Z2769⟩⟩,⟨⟨Z300,(R (R Z4043 u8 8) u72 72),Z300,Z300⟩,⟨(R u93 Z1299 93),Z5047,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2073,(R Z6672 u64 64),Z2073,Z2073⟩,⟨(R u113 Z2928 113),(R Z7570 u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z555,Z4574,Z555,Z555⟩,⟨Z1414,Z5521,Z1414,Z1414⟩,⟨(R u45 Z2335 45),Z6860,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7840,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z798 u8 8) u14 14),(R (R Z4815 u8 8) u72 72),(R (R Z798 u8 8) u14 14),(R (R Z798 u8 8) u14 14)⟩,⟨(R u29 Z1555 29),(R Z5824 u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2551 113),(R Z7169 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3542⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3858,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1127,(R (R Z4945 u20 20) u106 106),Z1127,Z1127⟩,⟨(R u45 Z1873 45),Z6392,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u63 Z2789 63),(R Z7477 u80 80),(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨(R Z352 u103 103),(R Z4222 u103 103),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1341,Z5283,Z1341,Z1341⟩,⟨Z2161,Z6738,Z2161,Z2161⟩,⟨Z2990,(R Z7648 u88 88),Z2990,Z2990⟩⟩,⟨⟨(R u44 Z572 44),(R (R Z4742 u8 8) u72 72),(R u44 Z572 44),(R u44 Z572 44)⟩,⟨Z1447,Z5587,Z1447,Z1447⟩,⟨(R u109 Z2409 109),(R (R Z6981 u64 64) u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3331⟩,⟨⟨Z921,(R (R Z4833 u8 8) u72 72),Z921,Z921⟩,⟨Z1606,Z6012,Z1606,Z1606⟩,⟨(R u113 Z2602 113),(R (R Z7295 u80 80) u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3585⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3677,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z979,(R (R Z4859 u8 8) u72 72),Z979,Z979⟩,⟨Z1712,(R Z6124 u88 88),Z1712,Z1712⟩,⟨(R Z2676 u124 124),(R Z7361 u64 64),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z182,(R (R Z3982 u8 8) u72 72),Z182,Z182⟩,⟨Z1186,Z4987,Z1186,Z1186⟩,⟨Z1960,(R Z6485 u88 88),Z1960,Z1960⟩,⟨Z2846,(R Z7507 u88 88),Z2846,Z2846⟩⟩,⟨⟨Z499,Z4362,Z499,Z499⟩,⟨Z1370,(R Z5357 u20 20),Z1370,Z1370⟩,⟨(R u44 Z2255 44),(R Z6789 u80 80),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u60 (R u44 Z3055 44) 60),Z7706,(R u60 (R u44 Z3055 44) 60),(R u60 (R u44 Z3055 44) 60)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R (R Z4782 u8 8) u72 72),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 Z1486 93),Z5668,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2495 49),Z7089,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3422⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3741,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1036 u88 88),(R (R (R Z4879 u8 8) u72 72) u103 103),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u99 Z1801 99),(R Z6248 u88 88),(R u99 Z1801 99),(R u99 Z1801 99)⟩,⟨Z2742,(R Z7408 u80 80),Z2742,Z2742⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4014 u8 8) u72 72),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1223 u20 20),Z5024,(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨Z2030,Z6560,Z2030,Z2030⟩,⟨Z2877,Z7543,Z2877,Z2877⟩⟩,⟨⟨Z539,Z4475,Z539,Z539⟩,⟨Z1400,Z5441,Z1400,Z1400⟩,⟨(R u109 Z2318 109),(R Z6823 u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R (R Z3181 u61 61) u64 64),(R Z7758 u64 64),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨Z748,(R (R Z4801 u8 8) u72 72),Z748,Z748⟩,⟨(R u93 Z1527 93),Z5759,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2523 49),Z7126,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3813,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1095,Z4928,Z1095,Z1095⟩,⟨(R u44 Z1838 44),(R Z6340 u80 80),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2774,(R Z7438 u80 80),Z2774,Z2774⟩⟩,⟨⟨Z320,(R Z4059 u20 20),Z320,Z320⟩,⟨Z1315,(R Z5206 u20 20),Z1315,Z1315⟩,⟨(R Z2082 u72 72),Z6681,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2942,Z7592,Z2942,Z2942⟩⟩,⟨⟨Z559,(R Z4642 u103 103),Z559,Z559⟩,⟨(R u60 Z1420 60),Z5537,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6871,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3306,(R Z7847 u64 64),Z3306,Z3306⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z4819 u8 8) u72 72) u106 106),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1565 29),(R Z5906 u88 88),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2555 113),(R Z7200 u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3868,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1142 u88 88),Z4956,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u109 Z1917 109),Z6408,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2797,(R (R Z7482 u64 64) u80 80),Z2797,Z2797⟩⟩,⟨⟨(R u1 Z421 1),(R Z4254 u20 20),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1347,(R Z5314 u20 20),Z1347,Z1347⟩,⟨(R u99 Z2229 99),(R Z6749 u80 80),(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨(R (R Z2996 u106 106) u124 124),(R Z7662 u88 88),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨Z576,(R (R Z4746 u8 8) u72 72),Z576,Z576⟩,⟨Z1456,Z5606,Z1456,Z1456⟩,⟨(R u44 Z2440 44),Z7039,(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3339⟩,⟨⟨Z928,(R (R Z4839 u8 8) u72 72),Z928,Z928⟩,⟨(R Z1628 u64 64),(R Z6028 u64 64),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2612 113),(R (R Z7306 u64 64) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3691,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z986,(R (R Z4863 u8 8) u72 72),Z986,Z986⟩,⟨Z1735,Z6152,Z1735,Z1735⟩,⟨(R Z2680 u124 124),Z7383,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R Z190 u72 72),(R (R Z3991 u8 8) u72 72),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1193,Z4996,Z1193,Z1193⟩,⟨Z1967,Z6504,Z1967,Z1967⟩,⟨Z2853,(R (R Z7511 u64 64) u88 88),Z2853,Z2853⟩⟩,⟨⟨Z513,Z4382,Z513,Z513⟩,⟨Z1377,(R (R Z5374 u20 20) u103 103),Z1377,Z1377⟩,⟨(R u60 (R u44 Z2259 44) 60),(R Z6794 u88 88),(R u60 (R u44 Z2259 44) 60),(R u60 (R u44 Z2259 44) 60)⟩,⟨(R u60 (R u44 Z3062 44) 60),Z7724,(R u60 (R u44 Z3062 44) 60),(R u60 (R u44 Z3062 44) 60)⟩⟩,⟨⟨(R u78 Z714 78),(R (R (R Z4787 u8 8) u20 20) u72 72),(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R u93 Z1492 93),(R Z5710 u106 106),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2506 113),Z7097,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3763,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1040 u88 88),(R (R (R Z4885 u8 8) u72 72) u106 106),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u99 (R Z1815 u97 97) 99),Z6272,(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨Z2750,(R Z7412 u80 80),Z2750,Z2750⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),(R (R (R Z4022 u8 8) u72 72) u106 106),(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨Z1254,(R Z5034 u103 103),Z1254,Z1254⟩,⟨Z2036,Z6612,Z2036,Z2036⟩,⟨(R Z2888 u88 88),Z7555,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z544,Z4506,Z544,Z544⟩,⟨Z1406,(R Z5465 u103 103),Z1406,Z1406⟩,⟨(R u109 Z2323 109),(R (R Z6828 u64 64) u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3196,(R Z7762 u64 64),Z3196,Z3196⟩⟩,⟨⟨(R (R Z772 u77 77) u80 80),(R (R (R Z4805 u8 8) u72 72) u103 103),(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨(R u93 Z1531 93),(R Z5772 u106 106),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2527 49),Z7148,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3506⟩⟩,⟨⟨⟨Z88,Z3825,Z88,Z88⟩,⟨Z1107,Z4933,Z1107,Z1107⟩,⟨(R u99 Z1850 99),(R Z6356 u88 88),(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨Z2780,(R (R Z7443 u64 64) u80 80),Z2780,Z2780⟩⟩,⟨⟨(R Z325 u8 8),Z4114,(R Z325 u8 8),(R Z325 u8 8)⟩,⟨Z1323,Z5230,Z1323,Z1323⟩,⟨(R u109 Z2122 109),Z6696,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 Z2950 60),(R Z7629 u64 64),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z563,(R (R Z4734 u8 8) u72 72),Z563,Z563⟩,⟨(R u60 Z1429 60),Z5546,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2382,Z6876,Z2382,Z2382⟩,⟨(R (R Z3313 u124 124) u127 127),(R Z7852 u64 64),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4824 u8 8) u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5968,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨Z2574,Z7209,Z2574,Z2574⟩,Z3563⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3876,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨Z1146,Z4962,Z1146,Z1146⟩,⟨Z1930,Z6432,Z1930,Z1930⟩,⟨Z2817,(R Z7486 u80 80),Z2817,Z2817⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4282 u20 20) u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1352,(R Z5325 u20 20),Z1352,Z1352⟩,⟨(R u99 Z2233 99),(R Z6764 u80 80),(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨(R u63 (R u60 Z3000 60) 63),(R (R Z7666 u64 64) u88 88),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨(R u44 Z580 44),(R (R Z4769 u8 8) u72 72),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R Z1463 u124 124),Z5611,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨Z2475,(R Z7069 u80 80),Z2475,Z2475⟩,Z3353⟩,⟨⟨Z933,(R (R Z4843 u8 8) u72 72),Z933,Z933⟩,⟨(R Z1632 u64 64),(R Z6056 u88 88),(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨(R u113 Z2616 113),Z7312,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3726,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1019,(R (R (R Z4869 u8 8) u72 72) u106 106),Z1019,Z1019⟩,⟨Z1751,(R Z6188 u88 88),Z1751,Z1751⟩,⟨(R u113 Z2708 113),Z7393,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z194,(R (R Z3999 u8 8) u72 72),Z194,Z194⟩,⟨(R Z1198 u88 88),Z5003,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1973,Z6524,Z1973,Z1973⟩,⟨(R Z2864 u64 64),Z7525,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z524,Z4414,Z524,Z524⟩,⟨Z1384,(R Z5386 u20 20),Z1384,Z1384⟩,⟨(R u45 Z2297 45),Z6803,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u60 (R u44 Z3072 44) 60),Z7742,(R u60 (R u44 Z3072 44) 60),(R u60 (R u44 Z3072 44) 60)⟩⟩,⟨⟨(R (R u78 (R Z720 u77 77) 78) u80 80),(R (R (R (R Z4791 u8 8) u20 20) u72 72) u103 103),(R (R u78 (R Z720 u77 77) 78) u80 80),(R (R u78 (R Z720 u77 77) 78) u80 80)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5715,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u113 Z2511 113),(R Z7110 u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3471⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3774,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1065,(R (R Z4892 u8 8) u72 72),Z1065,Z1065⟩,⟨Z1830,Z6288,Z1830,Z1830⟩,⟨Z2757,(R Z7421 u80 80),Z2757,Z2757⟩⟩,⟨⟨(R u78 Z290 78),(R (R Z4031 u8 8) u72 72),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u93 Z1286 93),(R Z5040 u106 106),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2056 u8 8),Z6656,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2893,(R Z7565 u64 64),Z2893,Z2893⟩⟩,⟨⟨Z548,(R Z4527 u106 106),Z548,Z548⟩,⟨Z1410,Z5471,Z1410,Z1410⟩,⟨(R u45 Z2330 45),Z6844,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3208,Z7810,Z3208,Z3208⟩⟩,⟨⟨Z783,(R (R Z4809 u8 8) u72 72),Z783,Z783⟩,⟨(R u93 Z1535 93),(R Z5797 u106 106),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2531 49),Z7161,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3830,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1114,(R Z4940 u20 20),Z1114,Z1114⟩,⟨Z1857,Z6372,Z1857,Z1857⟩,⟨Z2784,(R Z7451 u80 80),Z2784,Z2784⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4202,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1333,Z5263,Z1333,Z1333⟩,⟨(R u44 Z2147 44),(R Z6712 u64 64),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u60 Z2961 60),(R Z7641 u88 88),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z568,(R (R Z4738 u8 8) u72 72),Z568,Z568⟩,⟨Z1441,(R Z5560 u103 103),Z1441,Z1441⟩,⟨(R u45 Z2395 45),(R (R Z6945 u64 64) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3319⟩,⟨⟨(R Z905 u20 20),(R (R Z4829 u8 8) u72 72),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u93 Z1590 93),Z5988,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2579 49),Z7278,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3572⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3880,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1154,Z4970,Z1154,Z1154⟩,⟨Z1943,(R Z6448 u64 64),Z1943,Z1943⟩,⟨(R Z2836 u103 103),Z7493,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z475,Z4318,Z475,Z475⟩,⟨Z1356,(R Z5340 u20 20),Z1356,Z1356⟩,⟨(R u60 (R u44 Z2245 44) 60),Z6774,(R u60 (R u44 Z2245 44) 60),(R u60 (R u44 Z2245 44) 60)⟩,⟨(R u63 Z3018 63),(R Z7680 u88 88),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R u44 Z584 44),(R (R Z4773 u8 8) u72 72),(R u44 Z584 44),(R u44 Z584 44)⟩,⟨(R u29 Z1469 29),(R Z5633 u106 106),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R Z2485 u80 80),(R Z7078 u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3372⟩,⟨⟨(R Z958 u20 20),(R (R Z4849 u8 8) u72 72),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R Z1654 u88 88),Z6080,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R Z2651 u20 20),(R Z7332 u88 88),(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3671,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z969,(R (R Z4854 u8 8) u72 72),Z969,Z969⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6108,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2670,Z7351,Z2670,Z2670⟩⟩,⟨⟨Z176,Z3885,Z176,Z176⟩,⟨Z1167,Z4980,Z1167,Z1167⟩,⟨Z1953,(R Z6476 u88 88),Z1953,Z1953⟩,⟨Z2841,(R Z7502 u88 88),Z2841,Z2841⟩⟩,⟨⟨(R u78 Z491 78),(R Z4342 u106 106),(R u78 Z491 78),(R u78 Z491 78)⟩,⟨Z1363,(R Z5350 u20 20),Z1363,Z1363⟩,⟨(R u44 Z2251 44),(R Z6779 u80 80),(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z7685 u88 88),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z605,(R (R Z4778 u8 8) u72 72),Z605,Z605⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5664 u103 103),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u49 Z2492 49),(R Z7083 u88 88),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3737,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1030,(R (R (R (R Z4876 u8 8) u72 72) u103 103) u106 106),Z1030,Z1030⟩,⟨(R (R Z1763 u97 97) u106 106),Z6224,(R (R Z1763 u97 97) u106 106),(R (R Z1763 u97 97) u106 106)⟩,⟨(R u113 Z2726 113),(R Z7401 u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4010 u8 8) u72 72),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1210,Z5016,Z1210,Z1210⟩,⟨Z2001,Z6548,Z2001,Z2001⟩,⟨Z2871,Z7540,Z2871,Z2871⟩⟩,⟨⟨Z536,Z4454,Z536,Z536⟩,⟨Z1394,Z5427,Z1394,Z1394⟩,⟨(R u109 Z2314 109),(R Z6818 u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3158,Z7754,Z3158,Z3158⟩⟩,⟨⟨Z741,(R (R (R Z4797 u8 8) u20 20) u72 72),Z741,Z741⟩,⟨(R u29 Z1505 29),(R Z5753 u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2519 113),Z7122,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3800,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 Z1083 93),Z4922,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u44 Z1835 44),(R Z6312 u80 80),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2771,(R (R Z7431 u80 80) u88 88),Z2771,Z2771⟩⟩,⟨⟨Z314,Z4054,Z314,Z314⟩,⟨Z1304,Z5049,Z1304,Z1304⟩,⟨(R (R Z2079 u72 72) u103 103),Z6673,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨(R u113 Z2933 113),(R Z7576 u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z556,(R Z4591 u103 103),Z556,Z556⟩,⟨Z1416,Z5522,Z1416,Z1416⟩,⟨(R u45 Z2337 45),(R Z6862 u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u63 (R Z3237 u61 61) 63),(R Z7842 u64 64),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R (R Z799 u8 8) u14 14),(R (R Z4816 u8 8) u72 72),(R (R Z799 u8 8) u14 14),(R (R Z799 u8 8) u14 14)⟩,⟨(R u29 Z1556 29),(R Z5838 u106 106),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2552 113),Z7170,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3543⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3860,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1131,(R Z4948 u20 20),Z1131,Z1131⟩,⟨(R u45 Z1879 45),Z6396,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u63 Z2792 63),(R (R Z7478 u64 64) u80 80),(R u63 Z2792 63),(R u63 Z2792 63)⟩⟩,⟨⟨Z406,(R Z4226 u106 106),Z406,Z406⟩,⟨Z1343,(R Z5288 u103 103),Z1343,Z1343⟩,⟨Z2189,Z6743,Z2189,Z2189⟩,⟨(R (R Z2993 u106 106) u124 124),(R Z7649 u88 88),(R (R Z2993 u106 106) u124 124),(R (R Z2993 u106 106) u124 124)⟩⟩,⟨⟨Z573,(R (R (R Z4743 u8 8) u72 72) u103 103),Z573,Z573⟩,⟨Z1450,Z5588,Z1450,Z1450⟩,⟨(R u109 Z2412 109),(R Z7026 u64 64),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3333⟩,⟨⟨Z922,(R (R Z4834 u8 8) u72 72),Z922,Z922⟩,⟨Z1611,Z6016,Z1611,Z1611⟩,⟨(R u113 Z2603 113),(R Z7296 u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3682,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z980,(R (R (R Z4860 u8 8) u72 72) u103 103),Z980,Z980⟩,⟨Z1723,Z6132,Z1723,Z1723⟩,⟨Z2677,Z7373,Z2677,Z2677⟩⟩,⟨⟨Z187,(R (R Z3983 u8 8) u72 72),Z187,Z187⟩,⟨Z1187,Z4991,Z1187,Z1187⟩,⟨Z1962,(R Z6488 u88 88),Z1962,Z1962⟩,⟨Z2847,(R Z7508 u88 88),Z2847,Z2847⟩⟩,⟨⟨(R u78 Z502 78),Z4370,(R u78 Z502 78),(R u78 Z502 78)⟩,⟨Z1374,(R Z5358 u20 20),Z1374,Z1374⟩,⟨(R u60 (R u44 Z2256 44) 60),(R Z6790 u80 80),(R u60 (R u44 Z2256 44) 60),(R u60 (R u44 Z2256 44) 60)⟩,⟨(R u60 Z3056 60),Z7709,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R (R (R Z4784 u8 8) u20 20) u72 72),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u93 Z1488 93),Z5670,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2497 49),Z7091,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3427⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3756,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1037 u88 88),(R (R (R Z4881 u8 8) u72 72) u103 103),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R (R u99 (R Z1812 u97 97) 99) u103 103),Z6252,(R (R u99 (R Z1812 u97 97) 99) u103 103),(R (R u99 (R Z1812 u97 97) 99) u103 103)⟩,⟨Z2744,(R Z7409 u80 80),Z2744,Z2744⟩⟩,⟨⟨(R Z244 u77 77),(R (R Z4015 u8 8) u72 72),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R (R Z1224 u8 8) u20 20),(R (R Z5029 u103 103) u106 106),(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨Z2031,Z6564,Z2031,Z2031⟩,⟨Z2878,Z7544,Z2878,Z2878⟩⟩,⟨⟨Z541,(R Z4486 u106 106),Z541,Z541⟩,⟨Z1401,Z5454,Z1401,Z1401⟩,⟨(R u109 Z2319 109),(R Z6824 u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R (R Z3182 u61 61) u64 64),Z7759,(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨Z750,(R (R Z4802 u8 8) u72 72),Z750,Z750⟩,⟨(R u93 Z1528 93),(R Z5764 u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2524 49),Z7129,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3816,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1096,(R Z4929 u103 103),Z1096,Z1096⟩,⟨(R u99 Z1845 99),(R Z6344 u80 80),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨Z2775,(R Z7440 u80 80),Z2775,Z2775⟩⟩,⟨⟨(R Z321 u8 8),Z4066,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1316,Z5209,Z1316,Z1316⟩,⟨Z2083,Z6684,Z2083,Z2083⟩,⟨Z2946,Z7618,Z2946,Z2946⟩⟩,⟨⟨Z560,(R Z4666 u106 106),Z560,Z560⟩,⟨(R u60 Z1423 60),Z5542,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 Z2363 109),(R Z6873 u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3310,(R Z7848 u64 64),Z3310,Z3310⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4820 u8 8) u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5956,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2556 113),(R (R Z7201 u64 64) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3550⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3873,(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨(R Z1143 u88 88),Z4957,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R (R Z1920 u97 97) u103 103),Z6412,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨(R u63 Z2801 63),(R Z7483 u80 80),(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4258 u20 20),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1348,(R Z5317 u20 20),Z1348,Z1348⟩,⟨(R u99 Z2230 99),(R Z6752 u88 88),(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨(R Z2997 u106 106),(R Z7663 u88 88),(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨Z577,(R (R Z4747 u8 8) u72 72),Z577,Z577⟩,⟨Z1460,Z5608,Z1460,Z1460⟩,⟨(R u44 Z2453 44),Z7054,(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3341⟩,⟨⟨Z930,(R (R Z4840 u8 8) u72 72),Z930,Z930⟩,⟨(R Z1629 u64 64),Z6036,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u113 (R u99 Z2613 99) 113),Z7307,(R u113 (R u99 Z2613 99) 113),(R u113 (R u99 Z2613 99) 113)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3696,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z988,(R (R Z4864 u8 8) u72 72),Z988,Z988⟩,⟨Z1736,Z6156,Z1736,Z1736⟩,⟨Z2681,Z7386,Z2681,Z2681⟩⟩,⟨⟨Z191,(R (R Z3994 u8 8) u72 72),Z191,Z191⟩,⟨(R Z1195 u88 88),Z4998,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1969,Z6512,Z1969,Z1969⟩,⟨Z2856,Z7514,Z2856,Z2856⟩⟩,⟨⟨Z518,Z4386,Z518,Z518⟩,⟨Z1380,(R (R Z5375 u20 20) u106 106),Z1380,Z1380⟩,⟨(R u60 (R u44 Z2261 44) 60),Z6796,(R u60 (R u44 Z2261 44) 60),(R u60 (R u44 Z2261 44) 60)⟩,⟨(R u60 (R u44 Z3066 44) 60),Z7725,(R u60 (R u44 Z3066 44) 60),(R u60 (R u44 Z3066 44) 60)⟩⟩,⟨⟨(R u78 Z715 78),(R (R (R Z4788 u8 8) u20 20) u72 72),(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R u93 Z1493 93),Z5711,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2507 113),(R Z7106 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3464⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3765,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1041 u88 88),(R (R (R Z4887 u8 8) u72 72) u106 106),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R (R u99 (R Z1817 u97 97) 99) u103 103),Z6276,(R (R u99 (R Z1817 u97 97) 99) u103 103),(R (R u99 (R Z1817 u97 97) 99) u103 103)⟩,⟨Z2754,(R Z7413 u80 80),Z2754,Z2754⟩⟩,⟨⟨(R Z270 u8 8),(R (R (R Z4023 u8 8) u72 72) u106 106),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u29 Z1255 29),(R Z5036 u106 106),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2042,Z6616,Z2042,Z2042⟩,⟨(R Z2889 u88 88),(R Z7556 u64 64),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z545,Z4514,Z545,Z545⟩,⟨Z1407,(R Z5466 u106 106),Z1407,Z1407⟩,⟨(R u109 Z2325 109),Z6840,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3197,Z7803,Z3197,Z3197⟩⟩,⟨⟨(R (R Z773 u77 77) u80 80),(R (R (R Z4806 u8 8) u72 72) u106 106),(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨(R u93 (R u78 Z1532 78) 93),Z5774,(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u49 Z2528 49),Z7149,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3826,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1108,Z4935,Z1108,Z1108⟩,⟨(R u99 Z1851 99),Z6360,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨Z2781,(R Z7448 u80 80),Z2781,Z2781⟩⟩,⟨⟨Z340,(R Z4190 u20 20),Z340,Z340⟩,⟨Z1327,Z5231,Z1327,Z1327⟩,⟨(R u109 Z2128 109),Z6701,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2956,Z7630,Z2956,Z2956⟩⟩,⟨⟨Z565,(R (R (R Z4735 u8 8) u20 20) u72 72),Z565,Z565⟩,⟨(R u60 Z1432 60),Z5547,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R Z6883 u64 64),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,(R (R Z3315 u124 124) u127 127)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4826 u8 8) u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1580 93),Z5976,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2575,(R Z7227 u88 88),Z2575,Z2575⟩,Z3564⟩⟩,⟨⟨⟨Z141,Z3877,Z141,Z141⟩,⟨(R Z1147 u88 88),Z4964,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1936,Z6436,Z1936,Z1936⟩,⟨Z2820,(R (R Z7487 u64 64) u80 80),Z2820,Z2820⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4286 u20 20) u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1353,(R Z5328 u20 20),Z1353,Z1353⟩,⟨(R u99 Z2235 99),Z6765,(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨(R u63 (R u60 Z3005 60) 63),(R Z7675 u88 88),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R u44 Z581 44),(R (R Z4770 u8 8) u72 72),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R Z1464 u124 124),Z5612,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R Z2482 u108 108),(R (R Z7070 u80 80) u88 88),(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3355⟩,⟨⟨Z934,(R (R Z4844 u8 8) u72 72),Z934,Z934⟩,⟨Z1639,Z6060,Z1639,Z1639⟩,⟨(R u113 (R u99 Z2617 99) 113),Z7314,(R u113 (R u99 Z2617 99) 113),(R u113 (R u99 Z2617 99) 113)⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3729,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1023,(R (R Z4870 u8 8) u72 72),Z1023,Z1023⟩,⟨(R (R Z1759 u97 97) u106 106),Z6192,(R (R Z1759 u97 97) u106 106),(R (R Z1759 u97 97) u106 106)⟩,⟨(R u113 Z2713 113),Z7395,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4002 u8 8) u72 72),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1199 u88 88),(R Z5004 u103 103),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1974,Z6525,Z1974,Z1974⟩,⟨(R Z2865 u64 64),Z7526,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z529,Z4422,Z529,Z529⟩,⟨Z1385,(R Z5388 u20 20),Z1385,Z1385⟩,⟨(R u45 Z2298 45),(R Z6806 u88 88),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R (R u60 Z3074 60) u64 64),Z7743,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R (R u78 (R Z721 u77 77) 78) u80 80),(R (R (R (R Z4792 u8 8) u20 20) u72 72) u106 106),(R (R u78 (R Z721 u77 77) 78) u80 80),(R (R u78 (R Z721 u77 77) 78) u80 80)⟩,⟨Z1500,(R (R Z5725 u103 103) u106 106),Z1500,Z1500⟩,⟨(R u113 Z2512 113),(R Z7114 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3793,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1070 93),(R (R Z4894 u8 8) u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1831,(R Z6292 u64 64),Z1831,Z1831⟩,⟨Z2762,(R (R Z7422 u64 64) u80 80),Z2762,Z2762⟩⟩,⟨⟨(R u78 Z291 78),(R (R Z4034 u8 8) u72 72),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u93 Z1287 93),Z5042,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2067,Z6660,Z2067,Z2067⟩,⟨(R Z2916 u61 61),(R Z7566 u64 64),(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨Z550,Z4531,Z550,Z550⟩,⟨Z1411,Z5477,Z1411,Z1411⟩,⟨(R u45 Z2331 45),(R Z6847 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3209,(R Z7817 u64 64),Z3209,Z3209⟩⟩,⟨⟨Z784,(R (R Z4811 u8 8) u72 72),Z784,Z784⟩,⟨(R u93 (R u78 Z1536 78) 93),(R Z5798 u106 106),(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u49 Z2532 49),(R Z7162 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3835,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1117,(R Z4941 u20 20),Z1117,Z1117⟩,⟨Z1860,Z6380,Z1860,Z1860⟩,⟨Z2785,(R Z7466 u80 80),Z2785,Z2785⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4206,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1335,Z5268,Z1335,Z1335⟩,⟨(R u44 Z2150 44),(R Z6719 u88 88),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u60 Z2962 60),(R Z7644 u88 88),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u44 Z569 44),(R (R Z4739 u8 8) u72 72),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨Z1442,(R Z5568 u106 106),Z1442,Z1442⟩,⟨(R u63 (R u45 Z2396 45) 63),Z6951,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,Z3320⟩,⟨⟨(R Z906 u20 20),(R (R (R Z4830 u8 8) u72 72) u103 103),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u93 Z1591 93),Z5992,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2586 49),(R Z7282 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3574⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3881,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1155,(R Z4971 u103 103),Z1155,Z1155⟩,⟨Z1945,(R Z6452 u88 88),Z1945,Z1945⟩,⟨(R (R Z2837 u103 103) u127 127),Z7495,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨(R Z481 u14 14),Z4322,(R Z481 u14 14),(R Z481 u14 14)⟩,⟨Z1357,(R Z5341 u20 20),Z1357,Z1357⟩,⟨(R u44 Z2246 44),Z6775,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R Z7681 u64 64) u88 88),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R u44 Z585 44),(R (R Z4774 u8 8) u72 72),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u29 Z1470 29),Z5645,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R (R Z2486 u80 80) u108 108),(R Z7079 u80 80),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,Z3373⟩,⟨⟨(R Z959 u20 20),(R (R Z4850 u8 8) u72 72),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R Z1655 u80 80),Z6084,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2660,(R Z7335 u88 88),Z2660,Z2660⟩,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3672,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z970,(R (R Z4855 u8 8) u72 72),Z970,Z970⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6116,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2673,Z7354,Z2673,Z2673⟩⟩,⟨⟨Z177,Z3886,Z177,Z177⟩,⟨Z1170,Z4981,Z1170,Z1170⟩,⟨Z1954,(R Z6480 u88 88),Z1954,Z1954⟩,⟨Z2843,(R Z7504 u88 88),Z2843,Z2843⟩⟩,⟨⟨(R u78 Z496 78),Z4350,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1368,(R Z5352 u20 20),Z1368,Z1368⟩,⟨(R u60 (R u44 Z2252 44) 60),(R (R Z6781 u80 80) u88 88),(R u60 (R u44 Z2252 44) 60),(R u60 (R u44 Z2252 44) 60)⟩,⟨(R Z3051 u127 127),(R (R Z7686 u64 64) u88 88),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4779 u8 8) u72 72),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1484 93),Z5666,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2493 49),Z7085,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3413⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3738,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z1031,(R (R (R Z4877 u8 8) u72 72) u103 103),Z1031,Z1031⟩,⟨(R u99 Z1799 99),(R Z6236 u80 80),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨Z2731,(R Z7403 u80 80),Z2731,Z2731⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4011 u8 8) u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1216,(R Z5021 u103 103),Z1216,Z1216⟩,⟨(R Z2002 u35 35),Z6552,(R Z2002 u35 35),(R Z2002 u35 35)⟩,⟨Z2872,Z7541,Z2872,Z2872⟩⟩,⟨⟨Z537,Z4462,Z537,Z537⟩,⟨Z1395,Z5433,Z1395,Z1395⟩,⟨(R u109 Z2315 109),(R Z6819 u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R Z3179 u61 61) u64 64),Z7755,(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨Z742,(R (R Z4799 u8 8) u72 72),Z742,Z742⟩,⟨(R u29 Z1507 29),(R Z5754 u106 106),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 (R Z2521 u97 97) 113),Z7124,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3803,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1088 93),Z4925,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u44 Z1836 44),(R Z6328 u80 80),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2772,(R (R Z7432 u80 80) u88 88),Z2772,Z2772⟩⟩,⟨⟨Z315,(R Z4057 u20 20),Z315,Z315⟩,⟨Z1307,Z5052,Z1307,Z1307⟩,⟨(R (R Z2080 u72 72) u103 103),Z6676,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R u113 Z2934 113),(R (R Z7577 u64 64) u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z557,Z4606,Z557,Z557⟩,⟨(R u60 Z1417 60),Z5526,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2357 109),Z6869,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3304,Z7844,Z3304,Z3304⟩⟩,⟨⟨(R Z802 u8 8),(R (R Z4817 u8 8) u72 72),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z5845 u106 106),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2553 113),(R Z7173 u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3545⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3861,(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨Z1138,Z4952,Z1138,Z1138⟩,⟨(R u109 Z1905 109),(R Z6400 u64 64),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u63 Z2795 63),(R Z7480 u80 80),(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨(R u1 Z408 1),Z4234,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1344,(R Z5296 u106 106),Z1344,Z1344⟩,⟨(R u44 Z2199 44),Z6745,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R Z2994 u124 124),(R Z7650 u88 88),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u44 Z574 44),(R (R (R Z4744 u8 8) u72 72) u106 106),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1451,Z5598,Z1451,Z1451⟩,⟨(R u109 Z2421 109),Z7029,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3335⟩,⟨⟨Z926,(R (R Z4836 u8 8) u72 72),Z926,Z926⟩,⟨Z1620,Z6020,Z1620,Z1620⟩,⟨(R u113 (R u99 Z2604 99) 113),(R Z7303 u80 80),(R u113 (R u99 Z2604 99) 113),(R u113 (R u99 Z2604 99) 113)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3684,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z983,(R (R (R Z4861 u8 8) u72 72) u106 106),Z983,Z983⟩,⟨Z1733,Z6140,Z1733,Z1733⟩,⟨(R Z2678 u124 124),Z7375,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R Z188 u72 72),(R (R (R Z3986 u8 8) u20 20) u72 72),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1191,Z4993,Z1191,Z1191⟩,⟨Z1963,(R (R Z6492 u64 64) u88 88),Z1963,Z1963⟩,⟨Z2850,(R Z7509 u88 88),Z2850,Z2850⟩⟩,⟨⟨(R Z509 u106 106),Z4374,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1375,(R Z5363 u20 20),Z1375,Z1375⟩,⟨(R u44 Z2257 44),(R Z6791 u80 80),(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨(R u60 (R u44 Z3060 44) 60),Z7720,(R u60 (R u44 Z3060 44) 60),(R u60 (R u44 Z3060 44) 60)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R (R (R Z4785 u8 8) u20 20) u72 72),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u93 Z1489 93),(R Z5691 u106 106),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2498 49),Z7092,(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3758,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1038 u88 88),(R (R (R Z4883 u8 8) u72 72) u106 106),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R (R u99 (R Z1813 u97 97) 99) u103 103),Z6256,(R (R u99 (R Z1813 u97 97) 99) u103 103),(R (R u99 (R Z1813 u97 97) 99) u103 103)⟩,⟨Z2748,(R (R Z7410 u64 64) u80 80),Z2748,Z2748⟩⟩,⟨⟨Z247,(R (R (R Z4018 u8 8) u72 72) u103 103),Z247,Z247⟩,⟨(R (R Z1226 u8 8) u20 20),(R Z5030 u103 103),(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨Z2032,(R Z6568 u64 64),Z2032,Z2032⟩,⟨Z2880,(R Z7545 u64 64),Z2880,Z2880⟩⟩,⟨⟨Z542,Z4494,Z542,Z542⟩,⟨Z1403,(R Z5457 u106 106),Z1403,Z1403⟩,⟨(R u109 Z2320 109),(R Z6825 u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3183 u61 61),Z7760,(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨Z767,(R (R Z4803 u8 8) u72 72),Z767,Z767⟩,⟨(R u93 (R u78 Z1529 78) 93),(R Z5766 u103 103),(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R u49 Z2525 49),Z7132,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3818,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1098,(R Z4930 u106 106),Z1098,Z1098⟩,⟨(R u99 Z1847 99),(R (R Z6348 u64 64) u80 80),(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨Z2776,(R Z7441 u80 80),Z2776,Z2776⟩⟩,⟨⟨(R Z323 u8 8),Z4074,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1321,(R Z5215 u106 106),Z1321,Z1321⟩,⟨(R u45 Z2084 45),(R Z6688 u64 64),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u60 Z2947 60),(R Z7622 u64 64),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z561,Z4686,Z561,Z561⟩,⟨Z1425,(R Z5543 u103 103),Z1425,Z1425⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6874,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R (R Z3311 u124 124) u127 127),Z7849,(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4821 u8 8) u72 72),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1567 29),Z5960,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2557 113),(R Z7203 u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3551⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3874,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1144 u88 88),(R Z4959 u106 106),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1924,Z6420,Z1924,Z1924⟩,⟨(R u63 Z2807 63),(R Z7484 u80 80),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4262 u20 20),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1349,(R Z5318 u20 20),Z1349,Z1349⟩,⟨Z2231,Z6753,Z2231,Z2231⟩,⟨(R (R Z2998 u106 106) u124 124),(R Z7664 u88 88),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R u44 Z578 44),(R (R Z4749 u8 8) u72 72),(R u44 Z578 44),(R u44 Z578 44)⟩,⟨(R Z1461 u124 124),(R Z5609 u103 103),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R Z2459 u64 64),Z7058,(R Z2459 u64 64),(R Z2459 u64 64)⟩,Z3351⟩,⟨⟨Z931,(R (R (R Z4841 u8 8) u72 72) u103 103),Z931,Z931⟩,⟨(R Z1630 u64 64),Z6048,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u113 Z2614 113),(R Z7308 u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3707,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1017,(R (R Z4866 u8 8) u72 72),Z1017,Z1017⟩,⟨Z1737,Z6180,Z1737,Z1737⟩,⟨(R u49 Z2682 49),(R Z7387 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z192 u72 72),(R (R Z3995 u8 8) u72 72),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R Z1196 u88 88),Z5000,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1971,Z6516,Z1971,Z1971⟩,⟨Z2859,Z7520,Z2859,Z2859⟩⟩,⟨⟨Z519,Z4402,Z519,Z519⟩,⟨Z1382,(R Z5378 u20 20),Z1382,Z1382⟩,⟨(R u60 (R u44 Z2262 44) 60),Z6798,(R u60 (R u44 Z2262 44) 60),(R u60 (R u44 Z2262 44) 60)⟩,⟨(R u60 Z3067 60),Z7730,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R (R Z4789 u8 8) u20 20) u72 72),(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,⟨(R u93 Z1495 93),Z5712,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2508 113),(R Z7107 u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3767,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1042,(R (R Z4889 u8 8) u72 72),Z1042,Z1042⟩,⟨Z1818,Z6280,Z1818,Z1818⟩,⟨Z2755,(R Z7419 u80 80),Z2755,Z2755⟩⟩,⟨⟨(R u78 Z281 78),(R (R Z4027 u8 8) u72 72),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1278,(R Z5037 u106 106),Z1278,Z1278⟩,⟨Z2044,Z6620,Z2044,Z2044⟩,⟨(R Z2891 u88 88),Z7559,(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨Z546,Z4518,Z546,Z546⟩,⟨Z1408,Z5468,Z1408,Z1408⟩,⟨(R u109 (R Z2328 u77 77) 109),Z6842,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3202,Z7805,Z3202,Z3202⟩⟩,⟨⟨(R (R Z774 u77 77) u80 80),(R (R Z4807 u8 8) u72 72),(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨(R u93 Z1533 93),Z5781,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2529 49),Z7159,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3827,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1109,(R Z4938 u20 20),Z1109,Z1109⟩,⟨(R u99 Z1854 99),Z6364,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨Z2782,(R Z7449 u80 80),Z2782,Z2782⟩⟩,⟨⟨Z343,Z4194,Z343,Z343⟩,⟨Z1329,Z5253,Z1329,Z1329⟩,⟨(R (R Z2133 u97 97) u106 106),Z6704,(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,⟨(R u60 Z2958 60),(R Z7631 u64 64),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z566,(R (R Z4736 u8 8) u72 72),Z566,Z566⟩,⟨(R Z1434 u20 20),Z5549,(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u45 Z2386 45),Z6898,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3317⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4827 u8 8) u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1581 93),Z5980,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2576 49),(R (R Z7237 u64 64) u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3566⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z3878,(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨Z1148,Z4967,Z1148,Z1148⟩,⟨Z1937,Z6440,Z1937,Z1937⟩,⟨(R (R Z2834 u103 103) u127 127),(R (R Z7488 u64 64) u80 80),(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R Z455 u77 77),(R Z4306 u20 20),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1354,(R Z5330 u20 20),Z1354,Z1354⟩,⟨(R Z2238 u108 108),(R Z6767 u88 88),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 (R u60 Z3006 60) 63),(R Z7676 u88 88),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨Z582,(R (R Z4771 u8 8) u72 72),Z582,Z582⟩,⟨(R Z1465 u124 124),Z5613,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R (R Z2483 u80 80) u108 108),(R Z7071 u80 80),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3357⟩,⟨⟨Z936,(R (R Z4845 u8 8) u72 72),Z936,Z936⟩,⟨Z1645,Z6064,Z1645,Z1645⟩,⟨Z2628,(R Z7320 u88 88),Z2628,Z2628⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3732,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1024,(R (R Z4871 u8 8) u72 72),Z1024,Z1024⟩,⟨(R (R Z1760 u97 97) u106 106),Z6212,(R (R Z1760 u97 97) u106 106),(R (R Z1760 u97 97) u106 106)⟩,⟨(R u113 Z2714 113),(R Z7396 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4003 u8 8) u72 72),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1200,(R Z5005 u106 106),Z1200,Z1200⟩,⟨Z1976,Z6528,Z1976,Z1976⟩,⟨Z2867,Z7528,Z2867,Z2867⟩⟩,⟨⟨Z531,Z4426,Z531,Z531⟩,⟨Z1386,(R (R Z5399 u20 20) u106 106),Z1386,Z1386⟩,⟨(R u45 Z2305 45),Z6808,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7744,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u78 (R Z722 u77 77) 78),(R (R (R Z4793 u8 8) u20 20) u72 72),(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨(R u29 Z1501 29),(R Z5727 u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2514 113),(R Z7115 u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3794,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1076 93),(R (R Z4896 u8 8) u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u44 Z1832 44),(R Z6300 u80 80),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2763,(R (R Z7423 u80 80) u88 88),Z2763,Z2763⟩⟩,⟨⟨(R u78 Z293 78),(R (R Z4035 u8 8) u72 72),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u93 Z1292 93),Z5043,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2068,Z6664,Z2068,Z2068⟩,⟨(R u113 Z2921 113),(R Z7567 u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z551,Z4539,Z551,Z551⟩,⟨Z1412,Z5511,Z1412,Z1412⟩,⟨(R u45 Z2332 45),Z6857,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7834,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z787,(R (R Z4813 u8 8) u72 72),Z787,Z787⟩,⟨Z1553,(R Z5800 u106 106),Z1553,Z1553⟩,⟨(R u113 Z2549 113),Z7165,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3538⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3837,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1119,(R Z4942 u20 20),Z1119,Z1119⟩,⟨Z1863,Z6384,Z1863,Z1863⟩,⟨Z2786,(R (R Z7467 u64 64) u80 80),Z2786,Z2786⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4210,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1336,(R Z5269 u103 103),Z1336,Z1336⟩,⟨(R u44 Z2151 44),Z6734,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2965,(R Z7646 u88 88),Z2965,Z2965⟩⟩,⟨⟨Z570,(R (R Z4740 u8 8) u72 72),Z570,Z570⟩,⟨Z1444,(R Z5570 u106 106),Z1444,Z1444⟩,⟨(R u45 Z2397 45),(R Z6972 u88 88),(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3321⟩,⟨⟨(R Z907 u20 20),(R (R (R Z4831 u8 8) u72 72) u106 106),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u93 Z1593 93),Z6000,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2588 49),Z7285,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3575⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),Z3882,(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨Z1157,Z4974,Z1157,Z1157⟩,⟨Z1946,(R Z6456 u88 88),Z1946,Z1946⟩,⟨(R (R Z2838 u103 103) u127 127),Z7498,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z483,Z4330,Z483,Z483⟩,⟨Z1358,(R Z5342 u20 20),Z1358,Z1358⟩,⟨(R u44 Z2247 44),Z6776,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z7682 u88 88),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z593,(R (R Z4775 u8 8) u72 72),Z593,Z593⟩,⟨(R u29 Z1473 29),Z5653,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R Z2487 u80 80) u108 108),(R Z7080 u80 80),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,Z3375⟩,⟨⟨(R Z960 u20 20),(R (R (R Z4851 u8 8) u72 72) u103 103),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R (R Z1656 u80 80) u88 88),Z6088,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨Z2664,(R Z7341 u88 88),Z2664,Z2664⟩,Z3635⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31799 ok31799)
