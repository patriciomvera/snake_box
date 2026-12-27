import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s35765 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309861) (lf 7674728341350577111096) (lf 57349)) (node (lf 57728185999397) (lf 918841538447507508) (lf 57728185999397) (lf 57728185999397)) (node (lf 57729796874311) (lf 1008906378532012072) (lf 57729796874311) (lf 57729796874311)) (node (lf 16443547813) (lf 1130531062167699512) (lf 16443547813) (lf 16443547813))) (node (node (lf 11208417415) (lf 3178841) (lf 16509747308) (lf 11208417415)) (node (lf 12282388627) (lf 1144050655733727352) (lf 12282388627) (lf 12282388627)) (node (lf 5436432455) (lf 9371954891426951331886) (lf 5436432455) (lf 5436432455)) (node (lf 140203907735787) (lf 1130538761970434152) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1712265) (lf 1335363) (lf 1712265) (lf 1712265)) (node (lf 35737953558569) (lf 105564793733166) (lf 35737953558569) (lf 35737953558569)) (node (lf 9003002018649834291348) (lf 828747552714588168) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 69827109511223) (lf 130851011411976) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 14966579351) (lf 878288799225069596) (lf 14966579351) (lf 14966579351)) (node (lf 4228309023) (lf 16912449622) (lf 4228309023) (lf 4228309023)) (node (lf 9298167940976408625308) (lf 1130534357884059662) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 1139548161054572732) (lf 91269531746326) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 1204359) (lf 3195187) (lf 130854232637496) (lf 1204359)) (node (lf 3020251149) (lf 1144021519950659638) (lf 3020251149) (lf 3020251149)) (node (lf 114912455614661) (lf 116554004594728) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638257863) (lf 138001863508036) (lf 15638257863) (lf 15638257863))) (node (node (lf 2885804043) (lf 3514795) (lf 2885804043) (lf 2885804043)) (node (lf 101716973740197) (lf 16107405340) (lf 101716973740197) (lf 101716973740197)) (node (lf 53331750395977) (lf 1080976073640476736) (lf 53331750395977) (lf 53331750395977)) (node (lf 16175186128) (lf 6789041405042750504968) (lf 16175186128) (lf 16175186128))) (node (node (lf 99516339626131) (lf 11677491246) (lf 99516339626131) (lf 99516339626131)) (node (lf 136352328261812) (lf 123157382692916) (lf 136352328261812) (lf 136352328261812)) (node (lf 53332287348821) (lf 1130538755527983112) (lf 53332287348821) (lf 53332287348821)) (node (lf 1144050661371822262) (lf 114358605185036) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 319523) (lf 1144021518205829148) (lf 319523) (lf 319523)) (node (lf 1441187619047702584) (lf 1144000075715117084) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1843297) (lf 1130494776001740822) (lf 1843297) (lf 1843297)) (node (lf 3219847) (lf 135249997512726) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630618117) (lf 3506497) (lf 13154222148) (lf 4630618117)) (node (lf 3154468879) (lf 1008918479804039244) (lf 3154468879) (lf 3154468879)) (node (lf 128107668971721) (lf 8264925065921484406828) (lf 128107668971721) (lf 128107668971721)) (node (lf 13282196222757367775272) (lf 1130534361642156102) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 13758472325) (lf 3244397) (lf 13758472325) (lf 13758472325)) (node (lf 9002857884217955877012) (lf 136350046027806) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5839151123) (lf 1080987069562224716) (lf 5839151123) (lf 5839151123)) (node (lf 68727597867061) (lf 6789149491433807593480) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 30238650327047) (lf 13423370312) (lf 30238650327047) (lf 30238650327047)) (node (lf 1466523) (lf 112163071557696) (lf 1466523) (lf 1466523)) (node (lf 123159866671304) (lf 936833944040112140) (lf 123159866671304) (lf 123159866671304)) (node (lf 13872496543863466033208) (lf 101164599672846) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1026919682631049378) (lf 109964249595944) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 97926681079912863791333380) (lf 8265096193911231774748) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 942147) (lf 882795697320525860) (lf 942147) (lf 942147)) (node (lf 3260681) (lf 8560172045895129923620) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1543577607) (lf 3457357) (lf 127557308317776) (lf 1543577607)) (node (lf 8781505959233624260750) (lf 136350381572182) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 59928551710733) (lf 1135001672419557420) (lf 59928551710733) (lf 59928551710733)) (node (lf 109412288176133265261412394) (lf 13959913552) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 11745222795) (lf 3449251) (lf 11745222795) (lf 11745222795)) (node (lf 101717107859607) (lf 17046683688) (lf 101717107859607) (lf 101717107859607)) (node (lf 12544308434414017740820) (lf 9372063005305799114848) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 136905641205973) (lf 7674737322161552801800) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1269907) (lf 1966243) (lf 1269907) (lf 1269907)) (node (lf 8389107741) (lf 116561923440716) (lf 8389107741) (lf 8389107741)) (node (lf 1728715) (lf 747682759824424974) (lf 1728715) (lf 1728715)) (node (lf 1121531562716496056) (lf 828743702544842772) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 1035927981061849222) (lf 918841537910636588) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1630279) (lf 1117024659587399710) (lf 1630279) (lf 1630279)) (node (lf 8929278100447367282850) (lf 1130522264866586662) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3375389) (lf 135250937036836) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 90119) (lf 3227943) (lf 7969885253729721565240) (lf 90119)) (node (lf 57728185999369) (lf 98961818411060) (lf 57728185999369) (lf 57728185999369)) (node (lf 57729259986953) (lf 105558888153128) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449944167) (lf 1130537659237564472) (lf 7449944167) (lf 7449944167))) (node (node (lf 1122313) (lf 3342681) (lf 1122313) (lf 1122313)) (node (lf 1482805) (lf 86871887822876) (lf 1482805) (lf 1482805)) (node (lf 5436399631) (lf 8265096207105371308084) (lf 5436399631) (lf 5436399631)) (node (lf 140203907735727) (lf 138005084799084) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 5570224147) (lf 13087506460) (lf 5570224147) (lf 5570224147)) (node (lf 66524816023605) (lf 11677646894) (lf 66524816023605) (lf 66524816023605)) (node (lf 65426915254343) (lf 891797947497889800) (lf 65426915254343) (lf 65426915254343)) (node (lf 69826975031351) (lf 6789068428839538032652) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1302685) (lf 878297595318222876) (lf 1302685) (lf 1302685)) (node (lf 8523341855) (lf 138553498501216) (lf 8523341855) (lf 8523341855)) (node (lf 8523620447) (lf 16845488142) (lf 8523620447) (lf 8523620447)) (node (lf 14093884496544902529118) (lf 9076626829067826954262) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1335435) (lf 3424567) (lf 7969885260326791331908) (lf 1335435)) (node (lf 7315234853) (lf 105558888177728) (lf 7315234853) (lf 7315234853)) (node (lf 119311039013063) (lf 136347495612456) (lf 119311039013063) (lf 119311039013063)) (node (lf 16040911015) (lf 1130538759554515012) (lf 16040911015) (lf 16040911015))) (node (node (lf 1155085) (lf 3228003) (lf 1155085) (lf 1155085)) (node (lf 103916265447589) (lf 10603528222) (lf 103916265447589) (lf 103916265447589)) (node (lf 14027432137) (lf 9371954901322555981888) (lf 14027432137) (lf 14027432137)) (node (lf 7986913395) (lf 6789068426640514777096) (lf 7986913395) (lf 7986913395))) (node (node (lf 117108525670533) (lf 12080144436) (lf 117108525670533) (lf 117108525670533)) (node (lf 516123) (lf 139650057355316) (lf 516123) (lf 516123)) (node (lf 66526963769431) (lf 698139315498287116) (lf 66526963769431) (lf 66526963769431)) (node (lf 2039929) (lf 6789077437138304417806) (lf 2039929) (lf 2039929))) (node (node (lf 1368227) (lf 878300893987373086) (lf 1368227) (lf 1368227)) (node (lf 565315) (lf 9297933718055750565916) (lf 565315) (lf 565315)) (node (lf 193520556818512) (lf 1130522263792844822) (lf 193520556818512) (lf 193520556818512)) (node (lf 3318163) (lf 8560036937906308562980) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9463472261) (lf 3195205) (lf 114362497499206) (lf 9463472261)) (node (lf 7449468967) (lf 1144026468625399884) (lf 7449468967) (lf 7449468967)) (node (lf 8560262142083443769540) (lf 8265006130714777223212) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 136904835915977) (lf 13288562758) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 112710479093893) (lf 3162479) (lf 112710479093893) (lf 112710479093893)) (node (lf 65424767508519) (lf 11677319208) (lf 65424767508519) (lf 65424767508519)) (node (lf 16309182611) (lf 1135023662652112980) (lf 16309182611) (lf 16309182611)) (node (lf 112434676557187077582389332) (lf 7231952413996934955016) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 100615985488019) (lf 14227767331) (lf 100615985488019) (lf 100615985488019)) (node (lf 2056347) (lf 16107700288) (lf 2056347) (lf 2056347)) (node (lf 1117015867454554312) (lf 1130531059214909452) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 136905775554745) (lf 114358739402766) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1368103) (lf 136350381572136) (lf 1368103) (lf 1368103)) (node (lf 125907840344261) (lf 9150593952646429409308) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990885) (lf 1044925283906158628) (lf 1990885) (lf 1990885)) (node (lf 3244301) (lf 108862657576996) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2617368583) (lf 3293521) (lf 130855843250256) (lf 2617368583)) (node (lf 4362444841) (lf 138546787303491) (lf 4362444841) (lf 4362444841)) (node (lf 59928551661581) (lf 9372062976718496792620) (lf 59928551661581) (lf 59928551661581)) (node (lf 68726792478797) (lf 138003205685336) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 96217938911371) (lf 3391869) (lf 96217938911371) (lf 96217938911371)) (node (lf 135801968418967) (lf 105564659515436) (lf 135801968418967) (lf 135801968418967)) (node (lf 117112149942421) (lf 138003205521435) (lf 117112149942421) (lf 117112149942421)) (node (lf 139104664461493) (lf 108860778528776) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1279055281468424212) (lf 16644333688) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 16980123837) (lf 136353133035596) (lf 16980123837) (lf 16980123837)) (node (lf 1663131) (lf 882790748645785614) (lf 1663131) (lf 1663131)) (node (lf 1040507) (lf 7969876226739257507860) (lf 1040507) (lf 1040507))) (node (node (lf 22542605918217) (lf 1135001675037114412) (lf 22542605918217) (lf 22542605918217)) (node (lf 98531217821732469624815622) (lf 918828887084204072) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047258181) (lf 137999850242086) (lf 7047258181) (lf 7047258181)) (node (lf 3490077) (lf 101166210285606) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 548883) (lf 3195179) (lf 8560226100085774745656) (lf 548883)) (node (lf 11745468587) (lf 1144021519816441908) (lf 11745468587) (lf 11745468587)) (node (lf 57730333745221) (lf 954873077803057192) (lf 57730333745221) (lf 57730333745221)) (node (lf 7986864231) (lf 891820488761327684) (lf 7986864231) (lf 7986864231))) (node (node (lf 9740205152082650513412) (lf 3473755) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 31339638464533) (lf 98966515908636) (lf 31339638464533) (lf 31339638464533)) (node (lf 12322920488879407054918) (lf 9298167918430513791028) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 1080995317913796782) (lf 1130538762373087342) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 12013723795) (lf 13087522846) (lf 12013723795) (lf 12013723795)) (node (lf 106115288719541) (lf 138550143057966) (lf 106115288719541) (lf 106115288719541)) (node (lf 65426781003799) (lf 1130522262853320712) (lf 65426781003799) (lf 65426781003799)) (node (lf 136905775538359) (lf 7969732107153134878732) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1843359) (lf 918841536836894748) (lf 1843359) (lf 1843359)) (node (lf 17114341567) (lf 17047617662) (lf 17114341567) (lf 17114341567)) (node (lf 6376054815) (lf 1130511268542185492) (lf 6376054815) (lf 6376054815)) (node (lf 1148555360443678942) (lf 936831193113559062) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 7158066364012550996100) (lf 3359035) (lf 8560226106682844512324) (lf 7158066364012550996100)) (node (lf 846771849111306380) (lf 918844288233209928) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 119310502125705) (lf 1135030259721961512) (lf 119310502125705) (lf 119310502125705)) (node (lf 9076870068535266164902) (lf 936857584546742342) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9887797112474035109892) (lf 3211625) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 134702591025301) (lf 100066161770526) (lf 134702591025301) (lf 134702591025301)) (node (lf 132506252353737) (lf 1008916274136924232) (lf 132506252353737) (lf 132506252353737)) (node (lf 16577880275) (lf 82472499068936) (lf 16577880275) (lf 16577880275))) (node (node (lf 954848892909928580) (lf 12214362166) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1548459) (lf 116560447045686) (lf 1548459) (lf 1548459)) (node (lf 66526426865737) (lf 738675560435449868) (lf 66526426865737) (lf 66526426865737)) (node (lf 66528440295513) (lf 7231862345302922264590) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 29140078370853) (lf 1116999920575774750) (lf 29140078370853) (lf 29140078370853)) (node (lf 1614019) (lf 8265006121918684200988) (lf 1614019) (lf 1614019)) (node (lf 15101305049) (lf 1130537656955863062) (lf 15101305049) (lf 15101305049)) (node (lf 3449251) (lf 7305739405685070168100) (lf 3449251) (lf 3449251)))) (node (node (node (lf 10000375941) (lf 3342661) (lf 13288439878) (lf 10000375941)) (node (lf 96218744414351) (lf 131955624009812) (lf 96218744414351) (lf 96218744414351)) (node (lf 8560262142083443769480) (lf 1080973873275011116) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 136905372803273) (lf 1044949473161969744) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1171471) (lf 3195253) (lf 1171471) (lf 1171471)) (node (lf 93694038668630720082395158) (lf 13422362664) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 64327135158293) (lf 9372081013107238862932) (lf 64327135158293) (lf 64327135158293)) (node (lf 136905641320661) (lf 828737105475076104) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 100065692762246) (lf 704547) (lf 100065692762246) (lf 100065692762246)) (node (lf 4362575917) (lf 112163608428616) (lf 4362575917) (lf 4362575917)) (node (lf 1810643) (lf 1130534357749841932) (lf 1810643) (lf 1810643)) (node (lf 136905641238745) (lf 130851414065166) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 88859811120682653817520134) (lf 139651063988264) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 125908377247941) (lf 7084324430306089467934) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990887) (lf 11007123492) (lf 1990887) (lf 1990887)) (node (lf 3178773) (lf 8781623046772594769956) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4765048839) (lf 3391829) (lf 127557845188696) (lf 4765048839)) (node (lf 167130062766120) (lf 131956429054048) (lf 167130062766120) (lf 167130062766120)) (node (lf 114912724033677) (lf 9297978763947629002798) (lf 114912724033677) (lf 114912724033677)) (node (lf 13429720636300764741676) (lf 14496235547) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1171597) (lf 3539325) (lf 1171597) (lf 1171597)) (node (lf 9076653869361651925142) (lf 11543429164) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 134704738771093) (lf 698134917183275016) (lf 134704738771093) (lf 134704738771093)) (node (lf 9298276040563618513076) (lf 114358336749576) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 103914386137229) (lf 16912769148) (lf 103914386137229) (lf 103914386137229)) (node (lf 12684992669) (lf 123159530176596) (lf 12684992669) (lf 12684992669)) (node (lf 16980386013) (lf 936833944174329870) (lf 16980386013) (lf 16980386013)) (node (lf 2056435) (lf 114359142055956) (lf 2056435) (lf 2056435))) (node (node (lf 7046766631) (lf 878307492130979886) (lf 7046766631) (lf 7046766631)) (node (lf 1035937878814244998) (lf 900815587817930792) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7315693605) (lf 1130537658029604902) (lf 7315693605) (lf 7315693605)) (node (lf 3440927) (lf 936839989206581286) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1204357) (lf 3211569) (lf 9076770962947600744504) (lf 1204357)) (node (lf 15772016811) (lf 107214598225974) (lf 15772016811) (lf 15772016811)) (node (lf 48933703852041) (lf 1135017065582231592) (lf 48933703852041) (lf 48933703852041)) (node (lf 7986798631) (lf 1130522266879852612) (lf 7986798631) (lf 7986798631))) (node (node (lf 13490004101) (lf 3375457) (lf 13490004101) (lf 13490004101)) (node (lf 93089501971846011145191444) (lf 112160655638556) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1712209) (lf 9150593966940080570422) (lf 1712209) (lf 1712209)) (node (lf 132507192074449) (lf 16846323828) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 29139004465171) (lf 11543273516) (lf 29139004465171) (lf 29139004465171)) (node (lf 105565532897460) (lf 109963242962996) (lf 105565532897460) (lf 105565532897460)) (node (lf 103366625961301253300994070) (lf 137997836976136) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 140204310421687) (lf 7969876222341210996748) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1843393) (lf 131954482839580) (lf 1843393) (lf 1843393)) (node (lf 12819226783) (lf 8264852999531353325596) (lf 12819226783) (lf 12819226783)) (node (lf 17114603743) (lf 137998642282516) (lf 17114603743) (lf 17114603743)) (node (lf 9408965512754617893054) (lf 1044917584170647574) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 2483101701) (lf 3350935) (lf 972885278900027460) (lf 2483101701)) (node (lf 846771849111306380) (lf 1117002671837872200) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 114912455598217) (lf 139654083887144) (lf 114912455598217) (lf 114912455598217)) (node (lf 13282196222757368004680) (lf 1130531063107223622) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 13758472331) (lf 3342697) (lf 13758472331) (lf 13758472331)) (node (lf 6936804533563976614036) (lf 116558836432926) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1080987069898653896) (lf 9298167929425630068808) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 68727597867123) (lf 7305649318299359805448) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 954862087519248516) (lf 12885450816) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1564843) (lf 136351656640566) (lf 1564843) (lf 1564843)) (node (lf 123709622493385) (lf 882790748511567884) (lf 123709622493385) (lf 123709622493385)) (node (lf 66528306077753) (lf 8781388847497343172622) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 125906229502117) (lf 94568939094056) (lf 125906229502117) (lf 125906229502117)) (node (lf 1613893) (lf 900805693153017884) (lf 1613893) (lf 1613893)) (node (lf 843877) (lf 16845553686) (lf 843877) (lf 843877)) (node (lf 3383707) (lf 9002839860469435924516) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13221666949) (lf 3293511) (lf 8560262142076933308496) (lf 13221666949)) (node (lf 1071961176664260774) (lf 1135023667417153620) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 13758980235) (lf 9371864818334892130348) (lf 13758980235) (lf 13758980235)) (node (lf 1117020816129425608) (lf 1130534362313244752) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 2080497671) (lf 3252619) (lf 2080497671) (lf 2080497671)) (node (lf 93696104730989123407757334) (lf 15033172008) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 64327135043605) (lf 139654083887190) (lf 64327135043605) (lf 64327135043605)) (node (lf 134706483601589) (lf 7674728314962298044424) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 237595) (lf 15033172003) (lf 237595) (lf 237595)) (node (lf 4094074909) (lf 16107765832) (lf 4094074909) (lf 4094074909)) (node (lf 1827027) (lf 10403020812) (lf 1827027) (lf 1827027)) (node (lf 1121531563521933528) (lf 6789140490831622602772) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 127005338427527) (lf 878300894926897196) (lf 127005338427527) (lf 127005338427527)) (node (lf 7822338331541218279556) (lf 7822284265248361283614) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925315) (lf 882796796832153638) (lf 1925315) (lf 1925315)) (node (lf 3162391) (lf 127554355527716) (lf 3162391) (lf 3162391)))) (node (node (node (lf 13355786375) (lf 3408215) (lf 135254426697816) (lf 13355786375)) (node (lf 92487031301390908245950482) (lf 138554572562556) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 936861435992506508) (lf 1080973873409228846) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7449960495) (lf 138004279427176) (lf 7449960495) (lf 7449960495))) (node (node (lf 1712271) (lf 3441023) (lf 1712271) (lf 1712271)) (node (lf 1515577) (lf 138550008840236) (lf 1515577) (lf 1515577)) (node (lf 8117540287063797563540) (lf 1130485978969063432) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 9298276040562678857908) (lf 1044909887589253128) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 10551960982613777399830) (lf 17046986878) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4362592303) (lf 139652204838996) (lf 4362592303) (lf 4362592303)) (node (lf 14832803997) (lf 1130531059349127182) (lf 14832803997) (lf 14832803997)) (node (lf 1711436586065756220) (lf 6789140491931134230550) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 3825541157) (lf 1116999921649516590) (lf 3825541157) (lf 3825541157)) (node (lf 48933166964805) (lf 954862082686615592) (lf 48933166964805) (lf 48933166964805)) (node (lf 16443580645) (lf 1130511270958104632) (lf 16443580645) (lf 16443580645)) (node (lf 3178789) (lf 1044926380263669798) (lf 3178789) (lf 3178789)))))) (node (node (node (node (node (lf 155653) (lf 3326245) (lf 7969876246530466807864) (lf 155653)) (node (lf 3825541129) (lf 954862082686738484) (lf 3825541129) (lf 3825541129)) (node (lf 44535120453641) (lf 1116992771199516712) (lf 44535120453641) (lf 44535120453641)) (node (lf 15369543845) (lf 138001058201656) (lf 15369543845) (lf 15369543845))) (node (node (lf 13355901063) (lf 3211609) (lf 13355901063) (lf 13355901063)) (node (lf 16308953267) (lf 1144050657881211000) (lf 16308953267) (lf 16308953267)) (node (lf 7449747531) (lf 1080969475765305396) (lf 7449747531) (lf 7449747531)) (node (lf 132507192090799) (lf 16846225512) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 114358739894408) (lf 16107724835) (lf 114358739894408) (lf 114358739894408)) (node (lf 66524816023607) (lf 109962840309806) (lf 66524816023607) (lf 66524816023607)) (node (lf 48934106587207) (lf 1130504670667014152) (lf 48934106587207) (lf 48934106587207)) (node (lf 66528440148023) (lf 134149546344456) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 14966579343) (lf 107212853018652) (lf 14966579343) (lf 14966579343)) (node (lf 8523341879) (lf 17046683734) (lf 8523341879) (lf 8523341879)) (node (lf 1826911) (lf 1130537656418992142) (lf 1826911) (lf 1826911)) (node (lf 139104999932092) (lf 7305739397988488773654) (lf 139104999932092) (lf 139104999932092)))) (node (node (node (lf 1335431) (lf 3309875) (lf 134152767569976) (lf 1335431)) (node (lf 7315234859) (lf 900827140743299136) (lf 7315234859) (lf 7315234859)) (node (lf 119310502125765) (lf 131955623100456) (lf 119310502125765) (lf 119310502125765)) (node (lf 15638257831) (lf 1071964473856475204) (lf 15638257831) (lf 15638257831))) (node (node (lf 9597722763) (lf 3539297) (lf 9597722763) (lf 9597722763)) (node (lf 101716973740181) (lf 136349911810076) (lf 101716973740181) (lf 101716973740181)) (node (lf 1513262256791060552) (lf 9371864829330008408128) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 132507124957392) (lf 639585921125171208) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 117108525670547) (lf 13087653934) (lf 117108525670547) (lf 117108525670547)) (node (lf 516157) (lf 16107601972) (lf 516157) (lf 516157)) (node (lf 48934106603593) (lf 10402988040) (lf 48934106603593) (lf 48934106603593)) (node (lf 1117028513516142774) (lf 972854492574449676) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 352291) (lf 774708756708950046) (lf 352291) (lf 352291)) (node (lf 12953559225) (lf 7379472334386467536924) (lf 12953559225) (lf 12953559225)) (node (lf 1585320401457315920) (lf 882790749182656534) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3260675) (lf 6789149506826970382372) (lf 3260675) (lf 3260675)))) (node (node (node (lf 2483200005) (lf 3522881) (lf 134153572876356) (lf 2483200005)) (node (lf 7449468971) (lf 1117004870861127756) (lf 7449468971) (lf 7449468971)) (node (lf 119311039013001) (lf 1080959579623637036) (lf 119311039013001) (lf 119311039013001)) (node (lf 13282196222757233557544) (lf 1130537660177088582) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 11611119757) (lf 3260781) (lf 11611119757) (lf 11611119757)) (node (lf 9002857885867424645268) (lf 138549069316126) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 102158438002440724053245970) (lf 1135039061183922252) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 66528305913909) (lf 7969741112153366380552) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 47830836371463) (lf 13691543628) (lf 47830836371463) (lf 47830836371463)) (node (lf 2056371) (lf 116561118134336) (lf 2056371) (lf 2056371)) (node (lf 136354476007636) (lf 972862741059141644) (lf 136354476007636) (lf 136354476007636)) (node (lf 13872496543862660726840) (lf 107761669537806) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 1026915284114751620) (lf 112163272884264) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 97926681115941660810297348) (lf 1116978477548617756) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 106994141370981130044981282) (lf 891802896575283236) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293449) (lf 107763145932836) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2617319431) (lf 3359055) (lf 1071971067906326608) (lf 2617319431)) (node (lf 3154485289) (lf 136347495612483) (lf 3154485289) (lf 3154485289)) (node (lf 59928820162629) (lf 1080987067414741036) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040943819) (lf 13959651408) (lf 16040943819) (lf 16040943819))) (node (node (lf 10671480967) (lf 3187075) (lf 10671480967) (lf 10671480967)) (node (lf 135802102669479) (lf 95669054717996) (lf 135802102669479) (lf 135802102669479)) (node (lf 12544308436063486509076) (lf 137997836312584) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 136905641205941) (lf 7969885227341442498568) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1269899) (lf 1966147) (lf 1269899) (lf 1269899)) (node (lf 12953559221) (lf 13690912844) (lf 12953559221) (lf 12953559221)) (node (lf 2056403) (lf 1130494775464869902) (lf 2056403) (lf 2056403)) (node (lf 1121530463204868280) (lf 101165002326036) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 8486322024707295297670) (lf 131952939393068) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5839069255) (lf 1144046257351671838) (lf 5839069255) (lf 5839069255)) (node (lf 1876069) (lf 1044926383417786406) (lf 1876069) (lf 1876069)) (node (lf 3391773) (lf 7674674288259443916838) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 155655) (lf 3260711) (lf 9076689898154307928120) (lf 155655)) (node (lf 1400875) (lf 107214464008244) (lf 1400875) (lf 1400875)) (node (lf 48933703852101) (lf 1008911876090232872) (lf 48933703852101) (lf 48933703852101)) (node (lf 7986815079) (lf 1130538758749208632) (lf 7986815079) (lf 7986815079))) (node (node (lf 1188972292462395396) (lf 3359067) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 31339638579221) (lf 10469310492) (lf 31339638579221) (lf 31339638579221)) (node (lf 7449747471) (lf 1080980470881746996) (lf 7449747471) (lf 7449747471)) (node (lf 140203773485231) (lf 1269868) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10134659219) (lf 10603487262) (lf 10134659219) (lf 10134659219)) (node (lf 66524279119913) (lf 123156980039726) (lf 66524279119913) (lf 66524279119913)) (node (lf 48934106488855) (lf 1130512367248523272) (lf 48934106488855) (lf 48934106488855)) (node (lf 113039213253971786519593014) (lf 7674512144379207122956) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 12953313437) (lf 878300893853155356) (lf 12953313437) (lf 12953313437)) (node (lf 12953575607) (lf 139653010145376) (lf 12953575607) (lf 12953575607)) (node (lf 6510338079) (lf 747682760227078164) (lf 6510338079) (lf 6510338079)) (node (lf 14093884496544902398014) (lf 101165136543766) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1597579) (lf 3178809) (lf 8560181070686570725444) (lf 1597579)) (node (lf 7315234829) (lf 107215269314624) (lf 7315234829) (lf 7315234829)) (node (lf 128107132035271) (lf 138546787303464) (lf 128107132035271) (lf 128107132035271)) (node (lf 16577781959) (lf 13154607172) (lf 16577781959) (lf 16577781959))) (node (node (lf 42333143932939) (lf 3309923) (lf 42333143932939) (lf 42333143932939)) (node (lf 103916265447573) (lf 94568603549726) (lf 103916265447573) (lf 103916265447573)) (node (lf 132506252353741) (lf 7822338331533634011208) (lf 132506252353741) (lf 132506252353741)) (node (lf 7986896979) (lf 7231790284410349322248) (lf 7986896979) (lf 7986896979))) (node (node (lf 117110136348821) (lf 13087703092) (lf 117110136348821) (lf 117110136348821)) (node (lf 94905178124558540946620442) (lf 105565330604086) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 66526426882121) (lf 1130484879725854732) (lf 66526426882121) (lf 66526426882121)) (node (lf 66528440393833) (lf 82472901722126) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1400995) (lf 878307491057238046) (lf 1400995) (lf 1400995)) (node (lf 581699) (lf 9371720694350722990108) (lf 581699) (lf 581699)) (node (lf 193520556769360) (lf 1130531059885998102) (lf 193520556769360) (lf 193520556769360)) (node (lf 3326211) (lf 8781397866791225835556) (lf 3326211) (lf 3326211)))) (node (node (node (lf 10000343173) (lf 3227973) (lf 8560262136579375169606) (lf 10000343173)) (node (lf 7449468943) (lf 116554004594755) (lf 7449468943) (lf 7449468943)) (node (lf 7969930299079227113608) (lf 1080969475228434476) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 136905372803301) (lf 16845946950) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 112711552835717) (lf 3285391) (lf 112711552835717) (lf 112711552835717)) (node (lf 65424767508503) (lf 12080021544) (lf 65424767508503) (lf 65424767508503)) (node (lf 1089987672217763986) (lf 9150593983432754987092) (lf 1089987672217763986) (lf 1089987672217763986)) (node (lf 112434676557187077582389300) (lf 7305739390291907379208) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 100615985488007) (lf 14228414548) (lf 100615985488007) (lf 100615985488007)) (node (lf 9224227824150015983770) (lf 136352327729216) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 778323) (lf 85221547278348) (lf 778323) (lf 778323)) (node (lf 136905775456473) (lf 972855592086077454) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 30239724216359) (lf 138549404860456) (lf 30239724216359) (lf 30239724216359)) (node (lf 112713432342661) (lf 9371954881531346681884) (lf 112713432342661) (lf 112713432342661)) (node (lf 1876163) (lf 90170356236324) (lf 1876163) (lf 1876163)) (node (lf 3293453) (lf 114360215797796) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4764852231) (lf 3342673) (lf 134154378182736) (lf 4764852231)) (node (lf 1369129474180087848) (lf 138551552344150) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 12248998395249496195084) (lf 9372080991117006307372) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 68726792478765) (lf 1130534362850115672) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 96217938911367) (lf 3416479) (lf 96217938911367) (lf 96217938911367)) (node (lf 135801968320663) (lf 109962706092076) (lf 135801968320663) (lf 135801968320663)) (node (lf 134705007239381) (lf 138004682096667) (lf 134705007239381) (lf 134705007239381)) (node (lf 139104664330421) (lf 7969930263337716285448) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1279055281468424204) (lf 16643981379) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 12685058221) (lf 138552156323916) (lf 12685058221) (lf 12685058221)) (node (lf 9224371956932425629850) (lf 1130511268139532302) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1007723) (lf 7674737328758622568468) (lf 1007723) (lf 1007723))) (node (node (lf 57727112241189) (lf 1135014320024813612) (lf 57727112241189) (lf 57727112241189)) (node (lf 126457260597442) (lf 1008900880973791272) (lf 126457260597442) (lf 126457260597442)) (node (lf 7047258149) (lf 1071947981182058534) (lf 7047258149) (lf 7047258149)) (node (lf 3522845) (lf 108862791794726) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244331) (lf 936849884811231288) (lf 77978150488493595035746308)) (node (lf 11611234443) (lf 954863182198366262) (lf 11611234443) (lf 11611234443)) (node (lf 48933166948361) (lf 109956934729768) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449927751) (lf 1130512371275055172) (lf 7449927751) (lf 7449927751))) (node (node (lf 1188989886728839174) (lf 3490139) (lf 1188989886728839174) (lf 1188989886728839174)) (node (lf 64325255864357) (lf 100066027552796) (lf 64325255864357) (lf 64325255864357)) (node (lf 12322848423588385046542) (lf 1008906378532274230) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 1144046262788374702) (lf 16846274670) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 14161207443) (lf 1335336) (lf 14161207443) (lf 14161207443)) (node (lf 136901614297269) (lf 139649654702126) (lf 136901614297269) (lf 136901614297269)) (node (lf 65427317907527) (lf 1044920334828765192) (lf 65427317907527) (lf 65427317907527)) (node (lf 140204444672231) (lf 90169349013516) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 1581213) (lf 954870333855924252) (lf 1581213) (lf 1581213)) (node (lf 12819292335) (lf 138555109113976) (lf 12819292335) (lf 12819292335)) (node (lf 1040479) (lf 1130512368053829652) (lf 1040479) (lf 1040479)) (node (lf 1148555360443678910) (lf 114359276273686) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 1089541) (lf 3391803) (lf 936856481880997956) (lf 1089541)) (node (lf 103365704237220) (lf 954873085252239432) (lf 103365704237220) (lf 103365704237220)) (node (lf 128106595147913) (lf 1144037459110920232) (lf 128106595147913) (lf 128106595147913)) (node (lf 1908841) (lf 1130517868967493702) (lf 1908841) (lf 1908841))) (node (node (lf 9887797121270128132100) (lf 3228009) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 103915996881045) (lf 105563719991326) (lf 103915996881045) (lf 103915996881045)) (node (lf 15101206729) (lf 131954817810504) (lf 15101206729) (lf 15101206729)) (node (lf 16577880243) (lf 6125057697579801018376) (lf 16577880243) (lf 16577880243))) (node (node (lf 954862087519248530) (lf 13087719478) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1548443) (lf 12214517814) (lf 1548443) (lf 1548443)) (node (lf 66526963769417) (lf 747682759690207244) (lf 66526963769417) (lf 66526963769417)) (node (lf 66528440295481) (lf 7305649321597894688782) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 88255274378863047984037892) (lf 1135014319085289502) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1630403) (lf 1080969474154692636) (lf 1630403) (lf 1630403)) (node (lf 15101305041) (lf 1130538756467507222) (lf 15101305041) (lf 15101305041)) (node (lf 3482023) (lf 7969822192339821985828) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11074117765) (lf 3162439) (lf 130855172161606) (lf 11074117765)) (node (lf 131403384971431) (lf 1117009263874179139) (lf 131403384971431) (lf 131403384971431)) (node (lf 8560262142083443753096) (lf 7822338316140471222316) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 9150666052579048063176) (lf 1130531063778312272) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 25840603750411) (lf 3277173) (lf 25840603750411) (lf 25840603750411)) (node (lf 93696104730989123407855654) (lf 13690830888) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 64327403610181) (lf 1117015860944044118) (lf 64327403610181) (lf 64327403610181)) (node (lf 136905641320629) (lf 9076626821371245559816) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 100066162565254) (lf 1335382) (lf 100066162565254) (lf 100066162565254)) (node (lf 4362575901) (lf 116561655005256) (lf 4362575901) (lf 4362575901)) (node (lf 1810635) (lf 1098963530625744908) (lf 1810635) (lf 1810635)) (node (lf 136905641238713) (lf 134149948997646) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 88859811120685952352403462) (lf 783720904101576748) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 117111747289221) (lf 7527046288075924013086) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892547) (lf 16845668388) (lf 1892547) (lf 1892547)) (node (lf 3195157) (lf 9002983975657512042532) (lf 3195157) (lf 3195157)))) (node (node (node (lf 9597689991) (lf 3424597) (lf 14496399448) (lf 9597689991)) (node (lf 167130062749736) (lf 131956429316192) (lf 167130062749736) (lf 167130062749736)) (node (lf 121509793800333) (lf 9371765740242601426990) (lf 121509793800333) (lf 121509793800333)) (node (lf 1957999) (lf 14496784472) (lf 1957999) (lf 1957999))) (node (node (lf 14026924173) (lf 3359103) (lf 14026924173) (lf 14026924173)) (node (lf 9076626847213796245654) (lf 123156845821996) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 121510330671253) (lf 1130480481410842632) (lf 121510330671253) (lf 121510330671253)) (node (lf 9298276040563618382004) (lf 8560262102494514708488) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 8117414155484147122316) (lf 16912449603) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 16980091053) (lf 16107864148) (lf 16980091053) (lf 16980091053)) (node (lf 15101304989) (lf 1130517865209397262) (lf 15101304989) (lf 15101304989)) (node (lf 2056427) (lf 118757188632596) (lf 2056427) (lf 2056427))) (node (node (lf 31338833174537) (lf 107214061355054) (lf 31338833174537) (lf 31338833174537)) (node (lf 126457193447558) (lf 1008901980485435432) (lf 126457193447558) (lf 126457193447558)) (node (lf 7852564549) (lf 1130538757541249062) (lf 7852564549) (lf 7852564549)) (node (lf 3473695) (lf 114360350015526) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1335429) (lf 3244337) (lf 118759604551736) (lf 1335429)) (node (lf 8633859947400709554314) (lf 1116992774085738550) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729796874249) (lf 1144024264971190312) (lf 57729796874249) (lf 57729796874249)) (node (lf 6912794663) (lf 1044942876092203076) (lf 6912794663) (lf 6912794663))) (node (node (lf 109960357789828) (lf 3408225) (lf 109960357789828) (lf 109960357789828)) (node (lf 93091568025198314593337380) (lf 116558702215196) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5436448841) (lf 9371954895824997842998) (lf 5436448841) (lf 5436448841)) (node (lf 132507124957392) (lf 16510050422) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 29139004465157) (lf 13087637548) (lf 29139004465157) (lf 29139004465157)) (node (lf 1116998273120780468) (lf 112162266251316) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 103367511432038939215151126) (lf 1071941932593037320) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140204310323383) (lf 107761535320076) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 123158188507292) (lf 1116999920441557020) (lf 123158188507292) (lf 123158188507292)) (node (lf 17114325167) (lf 9297870667660967264284) (lf 17114325167) (lf 17114325167)) (node (lf 15101321375) (lf 1130534358286712852) (lf 15101321375) (lf 15101321375)) (node (lf 3162371) (lf 127553416003606) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630585349) (lf 3375425) (lf 118760409858116) (lf 4630585349)) (node (lf 103365704188044) (lf 1135017070347386952) (lf 103365704188044) (lf 103365704188044)) (node (lf 128107668906181) (lf 1144052852273938472) (lf 128107668906181) (lf 128107668906181)) (node (lf 13282196222757368004648) (lf 108862053908550) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 112710479093899) (lf 3457387) (lf 112710479093899) (lf 112710479093899)) (node (lf 9002857885867424759972) (lf 10603905054) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1728595) (lf 1117024662405972040) (lf 1728595) (lf 1728595)) (node (lf 68727329415253) (lf 7969732104954111623176) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1237015) (lf 13087801408) (lf 1237015) (lf 1237015)) (node (lf 1564827) (lf 138550679928886) (lf 1564827) (lf 1564827)) (node (lf 136904298930389) (lf 1130511268005314572) (lf 136904298930389) (lf 136904298930389)) (node (lf 66528305946681) (lf 9002749776382260445198) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 125905692565637) (lf 107213926793256) (lf 125905692565637) (lf 125905692565637)) (node (lf 46734412161093) (lf 8265042150715703230492) (lf 46734412161093) (lf 46734412161093)) (node (lf 827459) (lf 747687708499165220) (lf 827459) (lf 827459)) (node (lf 3178761) (lf 101166076067876) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13221798021) (lf 3342663) (lf 972891875969794128) (lf 13221798021)) (node (lf 1071952929991475342) (lf 1144030866671910996) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1053954476615417994) (lf 1080980470344876076) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1117024664621465800) (lf 1130537660848177232) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 3154370575) (lf 3277175) (lf 3154370575) (lf 3154370575)) (node (lf 93696104730988573316399126) (lf 1966120) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 12544308436063486623812) (lf 1135043453861691478) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 139104933028069) (lf 7969876220142187741192) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 253979) (lf 15033172035) (lf 253979) (lf 253979)) (node (lf 8389107765) (lf 136352864600136) (lf 8389107765) (lf 8389107765)) (node (lf 1827019) (lf 16845471756) (lf 1827019) (lf 1827019)) (node (lf 1121531563521933496) (lf 7231952420594004721684) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 819750800901554310) (lf 878307491996762156) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8412634141899923931268) (lf 864777995645616158) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925283) (lf 1130511269750145062) (lf 1925283) (lf 1925283)) (node (lf 3211543) (lf 11006738468) (lf 3211543) (lf 3211543)))) (node (node (node (lf 10134610055) (lf 3424599) (lf 130857453863016) (lf 10134610055)) (node (lf 12282405043) (lf 138554572824700) (lf 12282405043) (lf 12282405043)) (node (lf 990906280989769868) (lf 1080976072432517166) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 69826438291503) (lf 1071984265065775208) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1155209) (lf 3473791) (lf 1155209) (lf 1155209)) (node (lf 35737953558581) (lf 139649520484396) (lf 35737953558581) (lf 35737953558581)) (node (lf 9003002018649834406036) (lf 738675560167014408) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2023543) (lf 127552476479496) (lf 2023543) (lf 2023543))) (node (node (lf 10551960982613777399822) (lf 17046683715) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4362592287) (lf 15033172054) (lf 4362592287) (lf 4362592287)) (node (lf 16980353229) (lf 85221681496078) (lf 16980353229) (lf 16980353229)) (node (lf 1711436586065690684) (lf 7305649325995941199894) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 2751766537) (lf 1135002774548742190) (lf 2751766537) (lf 2751766537)) (node (lf 57729259987013) (lf 131953475354664) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638241477) (lf 1130512370469748792) (lf 15638241477) (lf 15638241477)) (node (lf 3195173) (lf 127554489745446) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 286725) (lf 3162407) (lf 107764488110136) (lf 286725)) (node (lf 7046897705) (lf 954870335466537012) (lf 7046897705) (lf 7046897705)) (node (lf 57730333745223) (lf 1135007169977434152) (lf 57730333745223) (lf 57730333745223)) (node (lf 1099005867796758692) (lf 1071957876786708536) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 13356032135) (lf 3277145) (lf 13356032135) (lf 13356032135)) (node (lf 16308920467) (lf 1144052854756982908) (lf 16308920467) (lf 16308920467)) (node (lf 5436432399) (lf 1080973873811882036) (lf 5436432399) (lf 5436432399)) (node (lf 140203907735783) (lf 130852286480492) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1543675923) (lf 10940022812) (lf 1543675923) (lf 1543675923)) (node (lf 66524279136297) (lf 112161863598126) (lf 66524279136297) (lf 66524279136297)) (node (lf 65426915254355) (lf 882790748243132424) (lf 65426915254355) (lf 65426915254355)) (node (lf 69826975260759) (lf 135249057988616) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 14966841503) (lf 774708756574732316) (lf 14966841503) (lf 14966841503)) (node (lf 4228243487) (lf 16107962464) (lf 4228243487) (lf 4228243487)) (node (lf 6510338135) (lf 1130538755930636302) (lf 6510338135) (lf 6510338135)) (node (lf 1139548161054572732) (lf 7969822184643240591382) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 1597575) (lf 3391797) (lf 135252279214136) (lf 1597575)) (node (lf 59926403964941) (lf 918841539252813888) (lf 59926403964941) (lf 59926403964941)) (node (lf 128106595147973) (lf 123151745466408) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577847527) (lf 1130534361507938372) (lf 16577847527) (lf 16577847527))) (node (node (lf 11476787339) (lf 3162467) (lf 11476787339) (lf 11476787339)) (node (lf 99517816152213) (lf 138548935098396) (lf 99517816152213) (lf 99517816152213)) (node (lf 123709085556937) (lf 1080980471687053376) (lf 123709085556937) (lf 123709085556937)) (node (lf 16175136976) (lf 78074452492296) (lf 16175136976) (lf 16175136976))) (node (node (lf 117110136283283) (lf 12080021539) (lf 117110136283283) (lf 117110136283283)) (node (lf 1007677) (lf 136351522422836) (lf 1007677) (lf 1007677)) (node (lf 66526426882133) (lf 16845438984) (lf 66526426882133) (lf 66526426882133)) (node (lf 1144050661371723958) (lf 118756651761676) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 417827) (lf 878296495940796446) (lf 417827) (lf 417827)) (node (lf 106115624304824) (lf 7527046286976412385308) (lf 106115624304824) (lf 106115624304824)) (node (lf 1585320401457315920) (lf 1130511268676403222) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3285391) (lf 7305658340891777351716) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630683653) (lf 3547567) (lf 7969930297422576746566) (lf 4630683653)) (node (lf 4228243495) (lf 1135019264605519939) (lf 4228243495) (lf 4228243495)) (node (lf 128107132035209) (lf 9297969755648862617644) (lf 128107132035209) (lf 128107132035209)) (node (lf 136905372803303) (lf 1130538759688732742) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 13758603405) (lf 3309933) (lf 13758603405) (lf 13758603405)) (node (lf 1499191) (lf 139648580960286) (lf 1499191) (lf 1499191)) (node (lf 16309199059) (lf 131955623116884) (lf 16309199059) (lf 16309199059)) (node (lf 68727329300533) (lf 8560036922513145774088) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 47832447049751) (lf 13690830915) (lf 47832447049751) (lf 47832447049751)) (node (lf 1400987) (lf 12885606464) (lf 1400987) (lf 1400987)) (node (lf 136354006204616) (lf 1130522263121756172) (lf 136354006204616) (lf 136354006204616)) (node (lf 136905775554793) (lf 108861181181966) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1026919682161262724) (lf 116561319460904) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 97926681115943859833552900) (lf 1134992876326535196) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892581) (lf 1130512369127571492) (lf 1892581) (lf 1892581)) (node (lf 3326217) (lf 7969885242734605287460) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4764803079) (lf 3457359) (lf 1098992666073202768) (lf 4764803079)) (node (lf 4362461229) (lf 136352529055830) (lf 4362461229) (lf 4362461229)) (node (lf 44535388872717) (lf 9150593961442522431532) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040943787) (lf 16846028880) (lf 16040943787) (lf 16040943787))) (node (node (lf 11745222791) (lf 3219847) (lf 11745222791) (lf 11745222791)) (node (lf 135802102669463) (lf 98967589650476) (lf 135802102669463) (lf 135802102669463)) (node (lf 119311307530437) (lf 85221278965768) (lf 119311307530437) (lf 119311307530437)) (node (lf 136905641074869) (lf 8560181037701221892104) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1286173) (lf 1966275) (lf 1286173) (lf 1286173)) (node (lf 12953559213) (lf 123158993305676) (lf 12953559213) (lf 12953559213)) (node (lf 1728667) (lf 828747553117241358) (lf 1728667) (lf 1728667)) (node (lf 2056315) (lf 7305793440084505690132) (lf 2056315) (lf 2056315))) (node (node (lf 2751782949) (lf 1116987276527599660) (lf 2751782949) (lf 2751782949)) (node (lf 6912925767) (lf 783720896249823272) (lf 6912925767) (lf 6912925767)) (node (lf 7315726437) (lf 1130531060959739942) (lf 7315726437) (lf 7315726437)) (node (lf 3440925) (lf 8560118003799113007142) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 548871) (lf 3309863) (lf 108863999754296) (lf 548871)) (node (lf 3154485291) (lf 1116999922052169780) (lf 3154485291) (lf 3154485291)) (node (lf 57729796874309) (lf 131954280759336) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047274567) (lf 12349300792) (lf 7047274567) (lf 7047274567))) (node (node (lf 1188989884648439812) (lf 3391835) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 64325255864371) (lf 94568469331996) (lf 64325255864371) (lf 64325255864371)) (node (lf 7449698319) (lf 1080987067951611956) (lf 7449698319) (lf 7449698319)) (node (lf 140203773452463) (lf 2056300) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 12013707411) (lf 10940039198) (lf 12013707411) (lf 12013707411)) (node (lf 66524816023593) (lf 16107552814) (lf 66524816023593) (lf 66524816023593)) (node (lf 65426915254295) (lf 936833943771676680) (lf 65426915254295) (lf 65426915254295)) (node (lf 113038991888536552793096246) (lf 82472767504396) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 15100797085) (lf 878307490923020316) (lf 15100797085) (lf 15100797085)) (node (lf 12953575599) (lf 16644964472) (lf 12953575599) (lf 12953575599)) (node (lf 778327) (lf 1130494775867523092) (lf 778327) (lf 778327)) (node (lf 14093884496544365527102) (lf 107762206408726) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1335443) (lf 3211577) (lf 108864805060676) (lf 1335443)) (node (lf 59926403915789) (lf 1135014321366990912) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912455614601) (lf 139646433148968) (lf 114912455614601) (lf 114912455614601)) (node (lf 16577781927) (lf 13154345028) (lf 16577781927) (lf 16577781927))) (node (node (lf 42333143932933) (lf 3342691) (lf 42333143932933) (lf 42333143932933)) (node (lf 101716973625493) (lf 95668115193886) (lf 101716973625493) (lf 101716973625493)) (node (lf 15101206733) (lf 1080976074177347656) (lf 15101206733) (lf 15101206733)) (node (lf 16577896691) (lf 7305577260705321746440) (lf 16577896691) (lf 16577896691))) (node (node (lf 117110136283269) (lf 12214255651) (lf 117110136283269) (lf 117110136283269)) (node (lf 1564861) (lf 109963377180726) (lf 1564861) (lf 1564861)) (node (lf 53332287332425) (lf 698140415009931276) (lf 53332287332425) (lf 53332287332425)) (node (lf 66528440393817) (lf 6125057700878335901710) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 1466531) (lf 954870333990141982) (lf 1466531) (lf 1466531)) (node (lf 614467) (lf 9371765730346996776988) (lf 614467) (lf 614467)) (node (lf 15101321433) (lf 137998776500246) (lf 15101321433) (lf 15101321433)) (node (lf 3350935) (lf 91270471270436) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074084997) (lf 3260741) (lf 118760544075846) (lf 11074084997)) (node (lf 61026049810447) (lf 116561319477332) (lf 61026049810447) (lf 61026049810447)) (node (lf 8560226109437932765320) (lf 9298023798844391161900) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 132506789388489) (lf 972891879123910736) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 112711552966797) (lf 3482023) (lf 112711552966797) (lf 112711552966797)) (node (lf 65424633258007) (lf 12214255656) (lf 65424633258007) (lf 65424633258007)) (node (lf 1744981) (lf 9298167936022699835476) (lf 1744981) (lf 1744981)) (node (lf 112434528969722038816768052) (lf 7674674271766769500168) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 86871553228934) (lf 14227767363) (lf 86871553228934) (lf 86871553228934)) (node (lf 1548349) (lf 138551351017536) (lf 1548349) (lf 1548349)) (node (lf 12765696389844098957338) (lf 137998105411596) (lf 12765696389844098957338) (lf 12765696389844098957338)) (node (lf 136905775456441) (lf 118756785979406) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 88858040197222780681601030) (lf 138551552344104) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 125908377215173) (lf 86867190284318) (lf 125908377215173) (lf 125908377215173)) (node (lf 1876131) (lf 1071946881670430756) (lf 1876131) (lf 1876131)) (node (lf 3211535) (lf 8560262117887677497380) (lf 3211535) (lf 3211535)))) (node (node (node (lf 2617434119) (lf 3293523) (lf 135253889826896) (lf 2617434119)) (node (lf 167128854790184) (lf 139648916504662) (lf 167128854790184) (lf 167128854790184)) (node (lf 12249124497688531386380) (lf 7379517380278345973806) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 68726792429645) (lf 1130537661385048152) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 783713206178758790) (lf 3441021) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 7010591510958326464662) (lf 112161729380396) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 134704738771141) (lf 138005084799003) (lf 134704738771141) (lf 134704738771141)) (node (lf 134705544077493) (lf 8560226073697495678984) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10478020865789331144716) (lf 16644595832) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12685058205) (lf 139651667968076) (lf 12685058205) (lf 12685058205)) (node (lf 15101305045) (lf 891797947900542990) (lf 15101305045) (lf 15101305045)) (node (lf 2072827) (lf 7969885233938512265236) (lf 2072827) (lf 2072827))) (node (node (lf 3825541159) (lf 1144021519279570988) (lf 3825541159) (lf 3825541159)) (node (lf 109964519030918) (lf 131952938418216) (lf 109964519030918) (lf 109964519030918)) (node (lf 7852630117) (lf 1130534359494672422) (lf 7852630117) (lf 7852630117)) (node (lf 3359007) (lf 7969930279830390702118) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1106053) (lf 3326251) (lf 114361557975096) (lf 1106053)) (node (lf 15772000427) (lf 100066497577014) (lf 15772000427) (lf 15772000427)) (node (lf 57729259970569) (lf 131954817695784) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449927719) (lf 936856485035114564) (lf 7449927719) (lf 7449927719))) (node (node (lf 1188989886728839172) (lf 3539291) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 64325255864341) (lf 105563585773596) (lf 64325255864341) (lf 64325255864341)) (node (lf 12322920488879407054862) (lf 131953609850934) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 1144046262788341934) (lf 1130538762775740532) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 7748434236364146507923) (lf 1597480) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136902151184567) (lf 100067638165556) (lf 136902151184567) (lf 136902151184567)) (node (lf 65426780905495) (lf 1130531058946473992) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204444672183) (lf 828739304498331660) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1843357) (lf 107212853395484) (lf 1843357) (lf 1843357)) (node (lf 12819292319) (lf 139654620758136) (lf 12819292319) (lf 12819292319)) (node (lf 778271) (lf 1130522263658627092) (lf 778271) (lf 778271)) (node (lf 1148555360443547838) (lf 972859990132588566) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 872488965) (lf 3506491) (lf 114362363281476) (lf 872488965)) (node (lf 95119165653132) (lf 109964249710664) (lf 95119165653132) (lf 95119165653132)) (node (lf 119311039013061) (lf 136355548954664) (lf 119311039013061) (lf 119311039013061)) (node (lf 66527500738633) (lf 1130522267014070342) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 10537246859) (lf 3260777) (lf 10537246859) (lf 10537246859)) (node (lf 134702859460773) (lf 109961766567966) (lf 134702859460773) (lf 134702859460773)) (node (lf 16174948553) (lf 1117002666804428872) (lf 16174948553) (lf 16174948553)) (node (lf 9224480056519836713138) (lf 6789140484234552836104) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 954862087049461892) (lf 12885426211) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 2056381) (lf 123157516910646) (lf 2056381) (lf 2056381)) (node (lf 12691900403601495457864) (lf 1130494775330652172) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 66528440164409) (lf 7969732108252646506510) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 88255274414891845003001860) (lf 1144003926154002462) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1663171) (lf 9298023790048298139676) (lf 1663171) (lf 1663171)) (node (lf 15101272273) (lf 10403102742) (lf 15101272273) (lf 15101272273)) (node (lf 3514795) (lf 8560118002699601379364) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221601413) (lf 3211591) (lf 134153707094086) (lf 13221601413)) (node (lf 131403384938639) (lf 1117009268907638868) (lf 131403384938639) (lf 131403384938639)) (node (lf 630859) (lf 918828887755554860) (lf 630859) (lf 630859)) (node (lf 1117024664621465828) (lf 114359612047440) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 2080497675) (lf 3309941) (lf 2080497675) (lf 2080497675)) (node (lf 93696104730989123407855638) (lf 14227767336) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 48933972254741) (lf 1144037459110920278) (lf 48933972254741) (lf 48933972254741)) (node (lf 139104664576213) (lf 101164197019656) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 819742003734659206) (lf 704579) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 8389140541) (lf 13422477384) (lf 8389140541) (lf 8389140541)) (node (lf 2056413) (lf 1130537656284774412) (lf 2056413) (lf 2056413)) (node (lf 136905641107641) (lf 135249460641806) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 100617059360903) (lf 878297596391964716) (lf 100617059360903) (lf 100617059360903)) (node (lf 125908377182341) (lf 8264925058224903012382) (lf 125908377182341) (lf 125908377182341)) (node (lf 1892515) (lf 828753601303609382) (lf 1892515) (lf 1892515)) (node (lf 3277077) (lf 118758262374436) (lf 3277077) (lf 3277077)))) (node (node (node (lf 10134560903) (lf 3539285) (lf 130856380121176) (lf 10134560903)) (node (lf 1466419) (lf 136355548954659) (lf 1466419) (lf 1466419)) (node (lf 990906280989769924) (lf 8265006131814288850990) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 8523735147) (lf 14496522328) (lf 8523735147) (lf 8523735147))) (node (node (lf 1171593) (lf 3383707) (lf 1171593) (lf 1171593)) (node (lf 9076653869361651826838) (lf 16107536428) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 134704470204565) (lf 1130481580922486792) (lf 134704470204565) (lf 134704470204565)) (node (lf 9150688575524852891828) (lf 972852293551194120) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 1302559) (lf 16913031292) (lf 1302559) (lf 1302559)) (node (lf 16980091037) (lf 136353669906516) (lf 16980091037) (lf 16980091037)) (node (lf 14832804045) (lf 1130522263255973902) (lf 14832804045) (lf 14832804045)) (node (lf 2072701) (lf 1044916484659019796) (lf 2072701) (lf 2072701))) (node (node (lf 57728185999399) (lf 1008901984982138926) (lf 57728185999399) (lf 57728185999399)) (node (lf 1646665) (lf 131953072652328) (lf 1646665) (lf 1646665)) (node (lf 7852564517) (lf 16845684774) (lf 7852564517) (lf 7852564517)) (node (lf 3490079) (lf 972868786225610790) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1597573) (lf 3309873) (lf 127555697705016) (lf 1597573)) (node (lf 1417261) (lf 1116999922186387510) (lf 1417261) (lf 1417261)) (node (lf 57730333745161) (lf 1008918473160097832) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040927463) (lf 1130531062973005892) (lf 16040927463) (lf 16040927463))) (node (node (lf 1006739467) (lf 3440993) (lf 1006739467) (lf 1006739467)) (node (lf 93091568025198314593337364) (lf 10469687324) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6510223437) (lf 7527172407557188288576) (lf 6510223437) (lf 6510223437)) (node (lf 16175186152) (lf 16846340214) (lf 16175186152) (lf 16175186152))) (node (node (lf 46732801187861) (lf 11677319203) (lf 46732801187861) (lf 46732801187861)) (node (lf 136351858475188) (lf 116560312827956) (lf 136351858475188) (lf 136351858475188)) (node (lf 103367511432038939215052822) (lf 1130534357481406472) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1144050661371822310) (lf 108861046964236) (lf 1144050661371822310) (lf 1144050661371822310))) (node (node (lf 1335331) (lf 1135014318951071772) (lf 1335331) (lf 1335331)) (node (lf 17114325151) (lf 1008892084880736284) (lf 17114325151) (lf 17114325151)) (node (lf 17114587295) (lf 16845537300) (lf 17114587295) (lf 17114587295)) (node (lf 3187075) (lf 10067214358) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1409392645) (lf 3408193) (lf 1044942872938086468) (lf 1409392645)) (node (lf 1433647) (lf 1144024269602144328) (lf 1433647) (lf 1433647)) (node (lf 119310502109321) (lf 6715398563727063498796) (lf 119310502109321) (lf 119310502109321)) (node (lf 13282128667113555558440) (lf 138001997725766) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 10537246853) (lf 3178861) (lf 10537246853) (lf 10537246853)) (node (lf 9002857885867424759956) (lf 123155906297886) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5839167571) (lf 1144046260170244168) (lf 5839167571) (lf 5839167571)) (node (lf 68727329415221) (lf 738665112927502344) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 30238650327059) (lf 13423108168) (lf 30238650327059) (lf 30238650327059)) (node (lf 2056383) (lf 139650191573046) (lf 2056383) (lf 2056383)) (node (lf 136903762026697) (lf 891797947766325260) (lf 136903762026697) (lf 136903762026697)) (node (lf 66527500640313) (lf 90169483231246) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 125906229436549) (lf 98966985670696) (lf 125906229436549) (lf 125906229436549)) (node (lf 97926681115943860034904130) (lf 1080973872201269276) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 876647) (lf 1130494776941264932) (lf 876647) (lf 876647)) (node (lf 3211529) (lf 7305793448880598712356) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1105927) (lf 3375433) (lf 9002983999846767853648) (lf 1105927)) (node (lf 1071961176664260750) (lf 16106831907) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1679437) (lf 9371900847131911159852) (lf 1679437) (lf 1679437)) (node (lf 1117024664621449416) (lf 1130538760359821392) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 9961448981879698046982) (lf 3342711) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 101717107957927) (lf 16643981352) (lf 101717107957927) (lf 101717107957927)) (node (lf 12544182333624451366932) (lf 1135039062526099552) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 139104933028053) (lf 8560172030501967134728) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1286299) (lf 15033983072) (lf 1286299) (lf 1286299)) (node (lf 4094009373) (lf 138551887888456) (lf 4094009373) (lf 4094009373)) (node (lf 2056415) (lf 1130485979371716622) (lf 2056415) (lf 2056415)) (node (lf 1121531563521802424) (lf 7674674278363839266836) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1035927981531652258) (lf 918828887084204067) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 8412670170696942895236) (lf 900806792664645662) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990851) (lf 1130512369261789222) (lf 1990851) (lf 1990851)) (node (lf 3277079) (lf 9076870031144286797860) (lf 3277079) (lf 3277079)))) (node (node (node (lf 11208351879) (lf 3490135) (lf 135255500439656) (lf 11208351879)) (node (lf 12148170899) (lf 139654084452478) (lf 12148170899) (lf 12148170899)) (node (lf 990904631520952460) (lf 9371864819434403758126) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 8523735087) (lf 1130534363923857512) (lf 8523735087) (lf 8523735087))) (node (node (lf 14026907785) (lf 3506559) (lf 14026907785) (lf 14026907785)) (node (lf 31339772813353) (lf 98967723868206) (lf 31339772813353) (lf 31339772813353)) (node (lf 9002984002601856041108) (lf 747682759421771784) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 69827109511283) (lf 1071931485487726600) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 86441664369572064459407374) (lf 17047249022) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8523358271) (lf 1966166) (lf 8523358271) (lf 8523358271)) (node (lf 14832738461) (lf 137998239629326) (lf 14832738461) (lf 14832738461)) (node (lf 139105000128732) (lf 90170020102166) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 7046766629) (lf 1135014320159031342) (lf 7046766629) (lf 7046766629)) (node (lf 40136939708425) (lf 900819985864507432) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638241445) (lf 1130517868027969592) (lf 15638241445) (lf 15638241445)) (node (lf 3227941) (lf 130853024677926) (lf 3227941) (lf 3227941)))))) (node (node (node (node (node (lf 548869) (lf 3211559) (lf 7674737348549831868472) (lf 548869)) (node (lf 7046766601) (lf 98966985949236) (lf 7046766601) (lf 7046766601)) (node (lf 48933166964745) (lf 900825483422728232) (lf 48933166964745) (lf 48933166964745)) (node (lf 1892455) (lf 1130534360702631992) (lf 1892455) (lf 1892455))) (node (node (lf 7305658333200028598407) (lf 3293529) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8929043885775664726162) (lf 1144052856904466556) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 7449747527) (lf 1080976072835170356) (lf 7449747527) (lf 7449747527)) (node (lf 132507192058031) (lf 138004682096748) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 3422724115) (lf 10469531676) (lf 3422724115) (lf 3422724115)) (node (lf 35737953542185) (lf 116559910174766) (lf 35737953542185) (lf 35737953542185)) (node (lf 48934106587159) (lf 1130511267736879112) (lf 48934106587159) (lf 48934106587159)) (node (lf 69826975162423) (lf 78074720927756) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 8191210140077751713934) (lf 878296495806578716) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8523341871) (lf 136354475212896) (lf 8523341871) (lf 8523341871)) (node (lf 794719) (lf 10403037198) (lf 794719) (lf 794719)) (node (lf 2089087) (lf 828744802056470550) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1204363) (lf 3424565) (lf 7674737355146901635140) (lf 1204363)) (node (lf 3020201997) (lf 954868679756505152) (lf 3020201997) (lf 3020201997)) (node (lf 110514274869385) (lf 16106831912) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040911047) (lf 1130537660042870852) (lf 16040911047) (lf 16040911047))) (node (node (lf 7453250302387237781643) (lf 3195235) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 134702322573477) (lf 139648446742556) (lf 134702322573477) (lf 134702322573477)) (node (lf 132505178579145) (lf 1080987068756918336) (lf 132505178579145) (lf 132505178579145)) (node (lf 1990771) (lf 6051198663690790535176) (lf 1990771) (lf 1990771))) (node (node (lf 99516339626117) (lf 12080930868) (lf 99516339626117) (lf 99516339626117)) (node (lf 516147) (lf 138550545711156) (lf 516147) (lf 516147)) (node (lf 53332287348809) (lf 698136016963354636) (lf 53332287348809) (lf 53332287348809)) (node (lf 1144050111280365750) (lf 6051198666989325418510) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 1351843) (lf 783713201077731358) (lf 1351843) (lf 1351843)) (node (lf 1597507) (lf 9150359765465805717532) (lf 1597507) (lf 1597507)) (node (lf 193520556818520) (lf 1130512368188047382) (lf 193520556818520) (lf 193520556818520)) (node (lf 3293443) (lf 7969741127546529169444) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630814725) (lf 3178821) (lf 8560226107782356140102) (lf 4630814725)) (node (lf 3154436111) (lf 1135019269370642508) (lf 3154436111) (lf 3154436111)) (node (lf 128107668906121) (lf 9371765739143089799212) (lf 128107668906121) (lf 128107668906121)) (node (lf 132506789404873) (lf 13288824902) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 13758734477) (lf 3342701) (lf 13758734477) (lf 13758734477)) (node (lf 31339772698647) (lf 11543085096) (lf 31339772698647) (lf 31339772698647)) (node (lf 14295916691) (lf 1117009263874195540) (lf 14295916691) (lf 14295916691)) (node (lf 68727329169461) (lf 91268592222216) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10256777044238822162438) (lf 13691805772) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 2056363) (lf 123158187999296) (lf 2056363) (lf 2056363)) (node (lf 136354476007624) (lf 1044920335097200652) (lf 136354476007624) (lf 136354476007624)) (node (lf 136905775554777) (lf 936826795067047950) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 8412526040113556504708) (lf 16107724840) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 117111747322053) (lf 1144000075715493916) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925349) (lf 972867689868099620) (lf 1925349) (lf 1925349)) (node (lf 3195149) (lf 8560181053094384680996) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1543626759) (lf 3244369) (lf 13959528528) (lf 1543626759)) (node (lf 4362461225) (lf 138549404860502) (lf 4362461225) (lf 4362461225)) (node (lf 59928820162573) (lf 9371954890327439704108) (lf 59928820162573) (lf 59928820162573)) (node (lf 1126030764498567338) (lf 1130531064315183192) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 11745353871) (lf 3375485) (lf 11745353871) (lf 11745353871)) (node (lf 100617327796375) (lf 100067101294636) (lf 100617327796375) (lf 100617327796375)) (node (lf 134704738771155) (lf 108862054031430) (lf 134704738771155) (lf 134704738771155)) (node (lf 139104664461525) (lf 891787500258377736) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1279038238836817932) (lf 16643981347) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12953559197) (lf 16107798604) (lf 12953559197) (lf 12953559197)) (node (lf 2056395) (lf 1130504671069667342) (lf 2056395) (lf 2056395)) (node (lf 1024123) (lf 7674728321559367811092) (lf 1024123) (lf 1024123))) (node (node (lf 31338833174565) (lf 1116999921515298860) (lf 31338833174565) (lf 31338833174565)) (node (lf 5839052807) (lf 810742494416699432) (lf 5839052807) (lf 5839052807)) (node (lf 7852597349) (lf 91269867864102) (lf 7852597349) (lf 7852597349)) (node (lf 3473693) (lf 828753598149492774) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 286739) (lf 3326247) (lf 7969930289725995352120) (lf 286739)) (node (lf 90068884478223274941366282) (lf 1144013272338382900) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535120437257) (lf 918844280247222312) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047274535) (lf 16845832248) (lf 7047274535) (lf 7047274535))) (node (node (lf 9740205152082650513412) (lf 3440987) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 64324987412501) (lf 95667980976156) (lf 64324987412501) (lf 64324987412501)) (node (lf 7449665551) (lf 9150593965840568942644) (lf 7449665551) (lf 7449665551)) (node (lf 1144046262788374758) (lf 1130537662861443182) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 14161191059) (lf 10603749406) (lf 14161191059) (lf 14161191059)) (node (lf 11511308765289750364200) (lf 136351119769646) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 65426781003847) (lf 1130517864806744072) (lf 65426781003847) (lf 65426781003847)) (node (lf 140204444672243) (lf 6789140486433576091660) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1581215) (lf 900827138327379996) (lf 1581215) (lf 1581215)) (node (lf 12953575583) (lf 16913399932) (lf 12953575583) (lf 12953575583)) (node (lf 8523604055) (lf 1130504671472320532) (lf 8523604055) (lf 8523604055)) (node (lf 115457101795695841518534718) (lf 108861718052886) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1597587) (lf 3277113) (lf 7969930296323065118788) (lf 1597587)) (node (lf 95119232770189) (lf 1144021520621748288) (lf 95119232770189) (lf 95119232770189)) (node (lf 128107668906183) (lf 131956428505128) (lf 128107668906183) (lf 128107668906183)) (node (lf 15503777959) (lf 16845930564) (lf 15503777959) (lf 15503777959))) (node (node (lf 42334217805837) (lf 3178857) (lf 42334217805837) (lf 42334217805837)) (node (lf 134702591025317) (lf 98966650126366) (lf 134702591025317) (lf 134702591025317)) (node (lf 16174948557) (lf 1080980472223924296) (lf 16174948557) (lf 16174948557)) (node (lf 16443662547) (lf 7674512142180183867400) (lf 16443662547) (lf 16443662547))) (node (node (lf 810733704834072708) (lf 12215148598) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1548467) (lf 112162400469046) (lf 1548467) (lf 1548467)) (node (lf 66526963769429) (lf 1130485979237498892) (lf 66526963769429) (lf 66526963769429)) (node (lf 66528440393785) (lf 6789140487533087719438) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1351717) (lf 107212987613214) (lf 1351717) (lf 1351717)) (node (lf 680003) (lf 864776896133988380) (lf 680003) (lf 680003)) (node (lf 15101321425) (lf 1130534358420930582) (lf 15101321425) (lf 15101321425)) (node (lf 3416479) (lf 7231952429390097743908) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13221568645) (lf 3293509) (lf 127556637229126) (lf 13221568645)) (node (lf 61026049777679) (lf 1008922877850550356) (lf 61026049777679) (lf 61026049777679)) (node (lf 8560262138234951729288) (lf 9371810775139363586092) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 136904835899593) (lf 1130522267685158992) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 7527046286980775231620) (lf 3178869) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 65424633159703) (lf 12885426216) (lf 65424633159703) (lf 65424633159703)) (node (lf 46734814781461) (lf 9372062998708729348180) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104933028083) (lf 8560117987306438590472) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 100066162565266) (lf 14228676692) (lf 100066162565266) (lf 100066162565266)) (node (lf 4362575925) (lf 139650862661696) (lf 4362575925) (lf 4362575925)) (node (lf 1827037) (lf 1071941932861472780) (lf 1827037) (lf 1827037)) (node (lf 136905775325369) (lf 127552879132686) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 88859811084653856798556166) (lf 139648916504616) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 117111478853765) (lf 131951998861342) (lf 117111478853765) (lf 117111478853765)) (node (lf 1925351) (lf 1107975678689460260) (lf 1925351) (lf 1925351)) (node (lf 3244303) (lf 972867686713983012) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4764917767) (lf 3342675) (lf 1044953868054364248) (lf 4764917767)) (node (lf 167130062766124) (lf 139651063988310) (lf 167130062766124) (lf 167130062766124)) (node (lf 112713566560397) (lf 819750795464851502) (lf 112713566560397) (lf 112713566560397)) (node (lf 68726792233005) (lf 1130538760896692312) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 9597722761) (lf 3506557) (lf 9597722761) (lf 9597722761)) (node (lf 9076653869361651925158) (lf 116559775957036) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311307415701) (lf 2056219) (lf 119311307415701) (lf 119311307415701)) (node (lf 9298276040563618513108) (lf 936823496532164616) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10537312397) (lf 16912449571) (lf 10537312397) (lf 10537312397)) (node (lf 16980091061) (lf 14227783764) (lf 16980091061) (lf 16980091061)) (node (lf 15101305037) (lf 1130512367651176462) (lf 15101305037) (lf 15101305037)) (node (lf 2089211) (lf 7969930269934786052116) (lf 2089211) (lf 2089211))) (node (node (lf 2751782921) (lf 819750800632234030) (lf 2751782921) (lf 2751782921)) (node (lf 1035937878814244998) (lf 819750793317302312) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7315693637) (lf 1098969578946330662) (lf 7315693637) (lf 7315693637)) (node (lf 3408159) (lf 8560226090190170095654) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1138821) (lf 3178801) (lf 9002983986652628320312) (lf 1138821)) (node (lf 11745452171) (lf 100061330038838) (lf 11745452171) (lf 11745452171)) (node (lf 57730333810761) (lf 1117002666804314152) (lf 57730333810761) (lf 57730333810761)) (node (lf 7986798663) (lf 1130517868833275972) (lf 7986798663) (lf 7986798663))) (node (node (lf 13490004103) (lf 3318163) (lf 13490004103) (lf 13490004103)) (node (lf 64324987297813) (lf 109961632350236) (lf 64324987297813) (lf 64324987297813)) (node (lf 12322920488879004368910) (lf 1144014369366655030) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 1144045712696983726) (lf 16375832692) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1220629) (lf 11544059948) (lf 1220629) (lf 1220629)) (node (lf 136902151184565) (lf 105565196386356) (lf 136902151184565) (lf 136902151184565)) (node (lf 103367511432038939215151174) (lf 85221278842888) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 136905775440055) (lf 101164465455116) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 15101075613) (lf 131952335355932) (lf 15101075613) (lf 15101075613)) (node (lf 17114325175) (lf 139654889193596) (lf 17114325175) (lf 17114325175)) (node (lf 8523603999) (lf 1130531059751780372) (lf 8523603999) (lf 8523603999)) (node (lf 1148555359906676926) (lf 118757322850326) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 1409359877) (lf 3522875) (lf 8560262135479863541828) (lf 1409359877)) (node (lf 103365704237196) (lf 131954818703432) (lf 103365704237196) (lf 103365704237196)) (node (lf 128107132035269) (lf 138554572242984) (lf 128107132035269) (lf 128107132035269)) (node (lf 57731139051561) (lf 1044943975603830854) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 11610988683) (lf 3309929) (lf 11610988683) (lf 11610988683)) (node (lf 134702322458773) (lf 112160789856286) (lf 134702322458773) (lf 134702322458773)) (node (lf 16175079633) (lf 1135017065582346312) (lf 16175079633) (lf 16175079633)) (node (lf 2007157) (lf 7231862342004387381256) (lf 2007157) (lf 2007157))) (node (node (lf 7822230220957683957892) (lf 12886237248) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1564851) (lf 16107618358) (lf 1564851) (lf 1564851)) (node (lf 12691900407449987481672) (lf 828747552983023628) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 66528306077785) (lf 8560027918612425900046) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 99517413499013) (lf 1144021518340046878) (lf 99517413499013) (lf 99517413499013)) (node (lf 1728707) (lf 9371810766343270563868) (lf 1728707) (lf 1728707)) (node (lf 1013431976714764496) (lf 10067337238) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3547567) (lf 828752498637864996) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074183301) (lf 3260743) (lf 135253218738246) (lf 11074183301)) (node (lf 855780147877691534) (lf 1135023662652096579) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 15772262603) (lf 1080976072298299436) (lf 15772262603) (lf 15772262603)) (node (lf 1080992019110461640) (lf 1071971070926241872) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 25840603750407) (lf 3211639) (lf 25840603750407) (lf 25840603750407)) (node (lf 93696104703966975552176150) (lf 704552) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 64327403610133) (lf 136355548954710) (lf 64327403610133) (lf 64327403610133)) (node (lf 139104664576181) (lf 7305793433487435923464) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1269787) (lf 1597526) (lf 1269787) (lf 1269787)) (node (lf 4094074925) (lf 123158724870216) (lf 4094074925) (lf 4094074925)) (node (lf 1810587) (lf 1130538755796418572) (lf 1810587) (lf 1810587)) (node (lf 136904835801273) (lf 82473304375316) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 127005875364007) (lf 810742501865848876) (lf 127005875364007) (lf 127005875364007)) (node (lf 8412670172896167502018) (lf 1080963976730689566) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990891) (lf 1130504672680280102) (lf 1990891) (lf 1990891)) (node (lf 3293461) (lf 8781695104366632828964) (lf 3293461) (lf 3293461)))) (node (node (node (lf 11208302727) (lf 3359063) (lf 134154915053656) (lf 11208302727)) (node (lf 3691421747) (lf 136355549569144) (lf 3691421747) (lf 3691421747)) (node (lf 8117504253868195217548) (lf 9371810776238875213870) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 69826438324271) (lf 16846094424) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 14026924169) (lf 3408255) (lf 14026924169) (lf 14026924169)) (node (lf 9076653868811560468630) (lf 136350985551916) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9003002018649834406084) (lf 1130484879457419272) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9298262528114529304756) (lf 118756383326216) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 10551816850382935736334) (lf 17046683683) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4362592311) (lf 138552693194836) (lf 4362592311) (lf 4362592311)) (node (lf 16980353237) (lf 1044920335231418382) (lf 16980353237) (lf 16980353237)) (node (lf 14020088513050675347516) (lf 134150351650836) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 57727112241161) (lf 1116988376039227438) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535120453701) (lf 900818886352863272) (lf 44535120453701) (lf 44535120453701)) (node (lf 6778560549) (lf 882806692436803640) (lf 6778560549) (lf 6778560549)) (node (lf 3522847) (lf 118758396592166) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1138823) (lf 3326257) (lf 12348915768) (lf 1138823)) (node (lf 3020251173) (lf 1144014371850010678) (lf 3020251173) (lf 3020251173)) (node (lf 99135754491495030974873608) (lf 131955086164008) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 16577798375) (lf 107762542280772) (lf 16577798375) (lf 16577798375))) (node (node (lf 5033271307) (lf 3490145) (lf 5033271307) (lf 5033271307)) (node (lf 93091568025198314593222676) (lf 123155772080156) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 6510223433) (lf 1080973874617188416) (lf 6510223433) (lf 6510223433)) (node (lf 132507124957392) (lf 76974940848136) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 10182981059645083369476) (lf 11678277678) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 136352328261814) (lf 12080300084) (lf 136352328261814) (lf 136352328261814)) (node (lf 1777753) (lf 1130537656016338952) (lf 1777753) (lf 1777753)) (node (lf 9372063017957968363702) (lf 936825695555420172) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 303139) (lf 1144003926019784732) (lf 303139) (lf 303139)) (node (lf 1581121) (lf 131951864643612) (lf 1581121) (lf 1581121)) (node (lf 139653010940062) (lf 738675561106538518) (lf 139653010940062) (lf 139653010940062)) (node (lf 3195139) (lf 134150485868566) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2483134469) (lf 3440961) (lf 127556503011396) (lf 2483134469)) (node (lf 3154468903) (lf 954875284275494988) (lf 3154468903) (lf 3154468903)) (node (lf 128106595131529) (lf 7527055302971760164908) (lf 128106595131529) (lf 128106595131529)) (node (lf 108807751456828358694338600) (lf 1071965573368102982) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 11610988677) (lf 3195245) (lf 11610988677) (lf 11610988677)) (node (lf 9002839869819446395028) (lf 16107421726) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 7718232147) (lf 1080980472492359756) (lf 7718232147) (lf 7718232147)) (node (lf 68727597867093) (lf 90169080578056) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 47830836371475) (lf 13422362691) (lf 47830836371475) (lf 47830836371475)) (node (lf 1466539) (lf 109964048269376) (lf 1466539) (lf 1466539)) (node (lf 136904298930377) (lf 1130512367516958732) (lf 136904298930377) (lf 136904298930377)) (node (lf 13872496543863466164280) (lf 91268994875406) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 810742502000967812) (lf 100066497314856) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 97926090784102505085681668) (lf 9298059818845317169180) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 843843) (lf 828752501791981604) (lf 843843) (lf 843843)) (node (lf 3227913) (lf 7969876235535350530084) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1006706695) (lf 3375437) (lf 118761215164496) (lf 1006706695)) (node (lf 1071961176664227982) (lf 16107724886) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 59928820162635) (lf 1008900880974135340) (lf 59928820162635) (lf 59928820162635)) (node (lf 7449976939) (lf 13959299099) (lf 7449976939) (lf 7449976939))) (node (node (lf 10671480971) (lf 3424633) (lf 10671480971) (lf 10671480971)) (node (lf 105015777091751) (lf 16912449576) (lf 105015777091751) (lf 105015777091751)) (node (lf 12544308436063486623764) (lf 9298276029010826690656) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 139104933028021) (lf 107761266884616) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1302683) (lf 1966115) (lf 1302683) (lf 1302683)) (node (lf 8389107757) (lf 139651399532616) (lf 8389107757) (lf 8389107757)) (node (lf 1826971) (lf 738675560569667598) (lf 1826971) (lf 1826971)) (node (lf 9187586568371679461560) (lf 8560117993903508357140) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1035923583015338118) (lf 918828892922937388) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8412670172895966150788) (lf 1144001175227121694) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990819) (lf 1130517866820010022) (lf 1990819) (lf 1990819)) (node (lf 3326231) (lf 134151425392676) (lf 3326231) (lf 3326231)))) (node (node (node (lf 13355835527) (lf 3539287) (lf 16375513196) (lf 13355835527)) (node (lf 16308936883) (lf 1135043458626453624) (lf 16308936883) (lf 16308936883)) (node (lf 990906280989720716) (lf 1080980470479093806) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 13503584176538450182190) (lf 1130537662458789992) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 1712269) (lf 3539327) (lf 1712269) (lf 1712269)) (node (lf 66524279136309) (lf 100067235512366) (lf 66524279136309) (lf 66524279136309)) (node (lf 9003002017000365523092) (lf 1130494775062216712) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 69827109511255) (lf 9127690248) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 10671546511) (lf 711654507528044572) (lf 10671546511) (lf 10671546511)) (node (lf 4228309039) (lf 16643981398) (lf 4228309039) (lf 4228309039)) (node (lf 16980353181) (lf 1071941932995690510) (lf 16980353181) (lf 16980353181)) (node (lf 139105000128700) (lf 6789149499130388987926) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 31338833158153) (lf 900827139937992756) (lf 31338833158153) (lf 31338833158153)) (node (lf 48933703852103) (lf 100061329932328) (lf 48933703852103) (lf 48933703852103)) (node (lf 16443547845) (lf 1130522266074546232) (lf 16443547845) (lf 16443547845)) (node (lf 3260709) (lf 7305793459875714990136) (lf 3260709) (lf 3260709)))))))
set_option maxRecDepth 524288 in
private def p35765 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x478e1988256a3c310fc8ea47d991c61f628efc2c703a14776172831e85570aac151834a812b068404a51db8cbe19c28ecc105028d11ce239846f0ad51c3e38785e0a3af01948df48d591ca229c2e141e183520782427c8d5109d47562fd8658a3a72124046516d804e033a04ac61922d9024e04980010129474617181e0a39f0ea401d83c2a3870ec48e151cd8fc61fba8b0c219069521268b08848826f05c409b51cb807646b28e4c1a10c320b3c0e851c380b2470a8e3c1a10c3607428e2c6232239470e21d83dca38308f407651bf8756185c28483e8a37b0a2418751bb802a00842778130a36721648d98638a373156c23a51b78bca18fa8dac5d70d2d46ce44b88b6a363452c45751af8492073a8d6c3a90be6134c1e1514f8766109c8a751ab810a43c28d4c4d50785469e2ff84ed22a1210e1d88842a34b0b3c8ca51a38c2e14541f451a1a30a01948cfc8b70122467644b87c285eb01d404d42f385e60cdc17a519b8bf21d4432c51998bf21d4c32c519583424652404c1a1059207d40e891590c811f3e06e880911b21f3a8cbc01502994656307806d03a11d2635687490e450fae1d983eaa327051c40587dd91961f72161c07f07dd0afe161832f057d46460ad87690b120e243c5909302f1435e04290d6988b0d541a783511889054e2aa854f072e1e520a7c1530042053a8c7c715222d46361839186a317069c02981bea3130bf41838b2aa30f2c941868b168df3042c09746f38df2172437951858c1a18fa8c1c603038d13a6274856aa3031ab4378517f87260bb245cc10b029908b641c88b88367067c01f822d036545f609582bca2f7042c05180308e4b1ab437a47218e4217443925179876215b42b783de906f23fc1958845106d45de47c882991c220a28bac7030dfe2cf28b9c4c50d6945c642a88d191ca23428b7c1ab042600c28b6c2c903a145ae01185e0a2d30eac03883e891a7232c469516784f60d2a8b2c1a90c5217828b1c6950f751fee04787fb22c323943de515f9166206e46c881aa2bb18f48adc1cf22b31a544574869912e21a28abc8e3102d214e42988e30f75455620d84011a15454e108825690e723844395151876210f48a7c04f07b945362f087710d6215aa329c43b0ca523a630e86548f5f23a43d7889b0b4d23b61a983a091bf23b43a087b18f62237a1e0c3a90781452e4718852a2930b245fe5147833e06ca3bbc7670eed1abe3b886aea28b0ea42f4840d07811abe357856aa28717a4208863e8f030c3c40288e310551bae3758780a283042c098513f8b3a0e743cb513d8aea0f1c23b513b82b60e1406d817aa273194489bc4a70d491b5637386d50bc144d63b486ff0f1144ce1af866f0ef544c644f88a1108144be3b685770dba1e12896c76f07221e5a895c51b0f07432c3f8416982b2169c26b8168827315ec3c141338266006409c47a1834e013430082af03890f6602c83d88f3f004c3d0879ea253020c87551278ede1c3c3ca85590d6944962d4878d224723cc44c51218bf60f5a88fc5fd0cad44760d482e103c1446e3048640a2332b2433e8ae090070ecc4015117872e1e4a3ebc4f10a851ea63d487d6a22b188c0f051138aea11ea888c6e50ebd221613d82ee8f4b1e944428534a21f042c0a847998ede1e62417c8cb105d0fb61d983eca21b0ec40d3805b0061220e21290fc8017002c00088828fa723943e948c991c6232246ac7a911a9442e6c08d7f0ad5442688188b0a20f180c02d83daa20b225c4274883823e220c29a510391ca1fea880c2fb15950fb621483eca1ff10ac87ec62121f1200e21483f0821b04341a547ad8f5a200a053c163014d433646588848fdb43343f650fb87660fb287cc3b307dd43c61d990f0825304a43f650f78ce6097287ac49321e71ecc3f950f18c5e0fba877c62d03c1078e0d481e2825323d444c41238252048c01850ed84220972431c57509f11ee62c384930f72218a875c62b07e70ecc1f950e9876618bc1f950e7835218bc0f150e58ade129423b50e390961f2646c87c8a1c323d443147d591961f52460c8d91181220e44187d2a1bf15c486ec36f21b71db43c150d991ca212286bc62f03c1435600680010bde19c41e088c111b2212a869c89910ef23d443b48658fc6226a3d9c7b310c91ee63dc88990b51434684c889aa19f21dc866c8f511cd21f6450887ca1971ec443d50c986ca42ca441c8e51105431e41388e10fc91e4e3b78792a18b212447288b08ef31b041ad87788cbb084412c465b8cb6171432e50c38ba2175c34750c18b8a171c34750bf8f6a23ba85ec0a9216542ee47988e6a1734264856c359215942de17b833f04c142d60d581ad069542ce1088236a1631db41b98784a15f1d9c3bc50ad8ece1b043bc50aba1360e82854c83d0fc723ac3f1482591d62092853c3b5076e15aa852c2f905a9428e08b86b709f5428613d909e977f0d541a98bbea13f08441b5834aa13b05640b4509ba13220f2452c36b046d210e2ff83dc8d2b238c40246938d26173c34a47b78f6e210a3cec79d114a170a84cc8eb11d1425e41d909591ea1fb2849c8fd0feb22843fa48f391ea23ca848c0a9046d423e19782eea11b0dac11947e991e623d441d47b58f6a1fa2845c5870b5142260ac835302d1421e0ad858b06f605e2842c45708e9420e33383450ad5) (ReplayFast.packedGroup 6 0x3eaa79ac48b07e6189c7eb46439e7a190c03b90f11e693cee09281149e6f179c39c863e9e67010484146439e7a3f2c24486429e6317cc1e146438c86488c7e446438c863cf2793c4ef07b9190e3218fcb245612247e38ad091d7091c0e74643a26a190c7e58f3724463ccc7988f270eae478430e88ea9e4f44d47e586431e6e488c79891c31e4e469c79d8f331e5e0afc14a92169e6f3cdc9189142a46b013c2fd83daa26b48ac79ad2351f95190e7e58643226a3cd491183ff1e6548e603b809aa46f187c3a686588c873f2c321923589123f22919c6950399190e3219231809e48be03c809aa36346c42dc51ed8c3e1d148f64fb585020452472c8e51f6a07c47d14cab89b232aa87ec5751f9b13e42b084769f83219c425464391c201e487e8fc11f7e10347e64641915e16e632185b90c811e7e04e879ea45b22bc31c522b80f243ea404c7331011488e03c90fca43716740c3520b88b2029a6e2cdc31b8a15aa85bc393216d47a63a884fe9e633ccc1fb8f30a35307c48e34fc79f8e07c47d251a3a18a456a7e0c41708163f028d0d15b0bd2011445890d9078546362948b54a2bb01a4123860f039d21a643488b6a2b717a431e4f379e6e100479951439e6e103479851359e6a105c79b508fa11e0e92899c22105162052841c46522893ef63b186ad0ec13ea62f387390c8502d605a80309e73430c38e48f5858a1c9a475c489090e3ce2472c20503da3ea2471c62903bd23864708fc507ee3efa470c40b07fe3ef23eac7d5002513ce85384f291b718b438e48d98102450a404c60f1011233620491a09197183c8ae48bb8bca486a456c60f22b5025630780948f03018c3c048ab8ee6420a454c3b124452286202920a913f0eac8d1489780e247a244ac39f2319224e3b391328dd71db437548918b1e44d2329c5fb0ca505de0ad817682f7056c0bd41b5833e06d20b5c15902d505b60ac816c82cf05640b343bd87520ef21dfc3a9077d0f161d483c482fb056c0be417982b605e20e9c1a103a507360d081cc87d30eac1f441cf8342073a3c7c7690f1d1e2e3b4878a8f131da43c447798ece1de23bdc7670ef51e363b4878c908b10448d447f7908a1fda3f5c8450fd520ce45088329073228444f47a390721e8a3d5c8390f55207e41c881e8f8b20e43e24821912e20823d3c8970f4d221e44b888690b3225c42c47cb912e1f2a330c8cd0cc121864668860904f2384413482391d6208a40ac8eb102920d647a8834911f232c46d420f91b2083a433c8d910cd204e47288129023239440847c791ca1f1a3cdc8e30f35198645d86608b8722b42e1488d9156170a445c8a90b85153644a854c90df223c2a6486d9122153241ac88b0a9920ce449854c904722342a644c390de130a410c86d09850cae41a832a902b20cc1954279904609e2409c82104f1083e409820e9023204410747a3902a083a009c7a300251e6e3cd80128f4f1e9c00947ab8f56004a914c62707d5471e03891c6a3af101c8eb42c387660b0a8c1c1a7230545ce3b89172836717c40d941398eda04e289dc59522750f661d883d887db020c1f6512187624482401c0831005447e311911e822b058408a46b58ee21ad210dc1ab04351e463b787908f2b1dbc3ca47978ede1e5a0efc1a903bd07760d481dc88b70ed422d417382ba05ca0e3c1a7038d07160d381c48383069c0e041c3834e070a0edc1a903b50f7e1d883de8ccf1dcc333477f8eda1dfa3bec76d0ef90a1e0d6828689970edc26541bf834e06fa0c3c15f030d1e163b68784a44f0d8485743db87620f6a1ebc3b107ad43be04090ee87e318ac1f851c58102471289fc76f227d439e04290e6a20f0ec488352258af642c2911c47107b5485619f833905dd450e0d4814f01ce076a11dc4112285074630781a1242a074211ac235066208ea910c07921f146a602291a8a2bb07c48ae521f8c4e43e2850c3932141487603b91d0901f20e4407521b840a18f28efc1f523bd0b7616e834aa2b707c40d0911b0492456a8aec1a10492457290cd1590c79450e0229143218a46a290bc3e3163d21ee2a6887b0a3502560fa8733012a48568ac863ea1df06a417590eea4270b8c3a7831ea3a306a48e8521189b6226c438c8eb10e146a61d485e92351483e01d8090a40f0eac90344f38d5e15ac08984ca89d313cc27443c387520f0a8efc1a10c1e477a906c16f025d482e2f38737230948160d49204a41300dc04852078a160fa28d7c1a1235d435e0d482e321ad21ee43d88e1111d481617090d6a40701fc1f952018bd2182431e51d18c5a47428ffc08521d108b63e2822d0c7947f611687c4a3f7458c04547c3811608ac3e1826d112e2072892c80f0b8620e445643f18766020c1f848dd8aea13ea453c58922491f7e2968b74801f184432f870d11ae23744728839114e1f7c2e1800f028d22fe47288bea3f317cc26c86cc8f0307cc1648781012947de11585ef08d2476a8c9c065020a464a8fac80504d947ce01380eca3270b3c28a9193238d47c6025809aa38717ec8e151ef845611a405951c389de470a418c8f510620caa8f6c6ad0e3947ae2eb8690a3d30b1c8e343ef8766188421983eea22b06a486b45018352445227ec4fd0aa214021eec3b107b9479e30f8654a3cb19542f082190d0609728abc46904562bb2402d1571009)) (q (ReplayFast.packedGroup 6 0x4e046f38d4b02c6057c1d883b31c3e38ec020861b00e24dec6e582270bee07948a387f90d2a23ac0e791c11af54e060b08163035200c49c08e8a9377089c4dd53818aae15a41d8847d2702155c2b483b108fa08a44f08d5907624e0e2348e2aa703172c1d893810456278423481c31b814e060e18d3093ab18348cf49d382c2058c4ea89d300614dfe1148d30a6fb06a40b0816326fe081c678804d26f94dfe0b181610c1206a49bc937d80624dee2e581c2a6f3058c0b0910d1a720134678841526ef4a4431e46eb8aee0dbc37547a58a121e948df41c1855e07029bac0af02d51f9e34390f888db1274057816b0fce11b29b9c37705a20e8441fc829107d4dc63b986630ad54dbe0d581a904ad4db609686e509f94dae2c4876902b2208a9b4c21704b94d9e1d883b508e94d9636b86e90bc14d8e2c492df26c3448c2d3535f8ba2171437a535d88a6112c31083f2a5bf0e0c96f535b90ca169a064c0c902e54d660bd93578252169a9aad0311dda0ff482353538a6614ac5bd533786ea1e1212fc57f266d096e12f833904b54d469818892a69f1a249a6c39b0f2d4d2e30081c283bb18b40ee534986d2436a0bec59707121c240be534780fa076a9a2c3890b2e1e329a1c35703620c2c14f5307822e4c1a358c6b109950a6610f8298a683237c9135177a2ee1e3a0bec1450f1e424c0be50f781a243da99fc7150f294cf629785a2a67718043c252df8b124b7a99cc66f0eed4cde1ba90daa66b1a248c7446d88aa11b2999c5250d7e1d0228dc4bd0a4a146a998c6df0f0945fe0ea917ea617163c985532f86fa1e2a996c8f125d54cae1ad86c7215d4ca61b990daa5bb16441c486ff25ba4baa993c373262d02de05f80b6a64b08441cd825c816f02dc018532384f60af2990c55b08f54c7e2cb92e0a63b13ec98dc56108f54c6641487f0a62f15c486d53158c520772989c6890736096403e825ca62323cc3c6530f898e0452986c1d501ca095a43ac7eb10e94c2e37f878aa61318943a453078d6e0af224ac45509294c1603e8030a60723bc41c85a2a603031c11b50f3a1e6125291ec625247920de3b4870904ee20da97fc3890f164bf6849817aa5f718ac1f552f98cfa1e3297bc7010e12335a97ac8f721321de2979c33f04654bc619c823282db02a40b652ef8d7e42ba976c59325c14bae35f9226a5d342ec85752e7906623f241bc8370f1d4b961c6825c89cf139c2b552e38e121e2a970c38325bf1c043c552dda1761e2a96dc0e704b94b66860861d0cad218631181dc8fcf21843f3487d90fa23f296bc057037d4b5609d86fb05e14b4e2fe81c0a5a3020c87d52cf8bfa4b3602681c2a59707e493752c980be022a963c10f00614b1630d81cea5871fec93751f3a52216e20aac2c5047a05fc03d91f302a94b06087812ea57f0e742ce8794a57b16643ca521f80fe487a95dc6990cad4ae615681329e63136479852b788122b4295ac603086a22a2928c07d24a147ae2e891eaa56700dc209925ca563014c0e152978c064a5a955c1fb0bea0a5c955528b80ae4a2a957c053020504de0288136a55b180c02d9256a23b020488e52ab836a4a1e9438800a553015c30082b703894a9e24e8b849e4f108c79352a58e7200dc46652a38bd649ba950c60300b60f7a94fc81b04d94a762eb85c70de94a6e01a805f011d4a6608582ad02694a5e02d83dca52b00d4304919ea52710844545291916e4674049519fa33e18f2947c5b50a814a362fd84371151496602d92589153015445451af8c2a46ba945c5fd25130ab40e24883810a220a941c29325054a1e8ce808aa50b17dc1e0442b8c4210aa941c5f503694a0622b8666a4ff09ec178527d8c4210948cc527b811e458c0e752798eae110432d442b88560b0a93bc42f0cb149d63ab8654a4e718bc0ef485390a60232938c2c7159949be01f8227228d461630081c4a213011c1fd81b522124612936c27b07260bc28afc26d22be16e2935c5c521f149a6026809aa4cf17140e1526586d642ca931c0c708f14986026807724b1497e2fe81c2a4bb13541e1525b8a160ffc1f452598c4617f492bc1e103be071485081c2a4ab180c0e248578c06070a1f7c07907dd1e963d2885697ff0be417982c717fd43c630790f0a4a7183c0fb81ce88ff018c0fb920888f311e42a9847ea4a3095447151a3a3463cca903c39505e13cf603792068c87190c79e524f9132169a321cfcb0912190a926c38b0749492e2d388231135492613d82b8911f18b40ef46438c863f22386c6390e1a223c45a5247850645ca871c2190bc13f7686285b89fa313d41ef46438c863f1603b90e88c87190c79e4fab971a14a45be4f398c4a3ce27d2c6e509ed190e32184891f95190e7e586431f4a01e47d54f358bde0274020822b0166438c1e046439f96190c7e483f5086210cc7e280791e6a3f747e8524582ea490e2d0819aa10743044744fd183e2420a7e2cfc500f23f427eec0791fb9490623191449fbb122c79a83f30e6218ac3138fdca47f0e5c1a5523da1861c9a91dc5710ef946ce2f291b2a463179431c48b980ea22e290bc7e90f19478631383f2a3bf01b48ef4fd189160fcc3138fd0a34f20d43f051438a422b5a89ac56d09f143c62f4863d115e1a548ae5083a2ba1a543204fd7867e45fa7e3c56f08e93eae24583f30c4e) (q (ReplayFast.packedGroup 6 0x22f44ee809f08d235042158e10813f188c04f90e91c21027e115815f17a605745d281570bde47dc46288c70f96441440f83c50782027c1fa90f919cd277670d846918ae03e434f48bd917a386c2f791f708d20ff44e9c8c5220a0f0245ec613075608ac32f862313a636fc6fb85fd0bde47dc23485e1117a2774353879c93a7188c1a08565238a47444e985fd17cb17844efc1c10d69274e6e08d9f1b9e11a428a8c549347006c00e83410aca016c6e48dbf0c4617ec8e885e10d6a466493e84371b86121c7e5426f8f860d1419d80f704b2155c2af85690aca22ac3fc801b003a0ccc11b83411346274c13783b917ca07f40fc8d131a02188c2fd91d10bc21ad48cc927d086e34242438d0c84df274c678822b19ca0ccc1a282370ff20cec07b825d134600cc2b4815702ba155c0af847d1a0a17bc8fb8469118a231c5d28bd30f96441440f83c5013f034411e80b304de027c1bd83530b2a05ec3f787e31046133c84e49d3868a0cec07b80f504b9268e2b485571a9e346c115804f13bd1f0e1a280f7047a1fe419982370f8600cc4d18cfb19e2013c0268d3926de34c42f789d299f708ac1368819117e440c8fb81b317cb2f9402d804f19f52f96682804d1b81268e2b485571a9e346c115804f08fa345c71147c3868a0cec07b825904ba08f43fc80330f864dbc4d185f113a7451c4ddd29f0ff91f0e1a2833b01ee096412e87f9066608dc2b481610aae058c886847d00ae058c0b0910d047a00cc4dd89d31a4e1f0c69c83fd17c9349e0b18161221a023c3de87bf21b2206c136822b1a7234a42f792b31e620f046a18d531a824df46a386230882466a4e9cd4f1c4608ac68b49bb82c6058488680091376024c3de87bf21b21f1c40d89d31a9e47bc71149d380c201944e9826d045634e46948d3d0bde4acc31783c11a86200c6a049d38cbe34b46d1822b08d243524ddc06507ea2f944e989bb1c7d2f961fa89bb1a79274e115826d103222fc8fb8e11137718bc16149a3806615a42af85570aca4dbc699826d103a4674049808b07ea01946a540f7934603dc4dd8d2706660d1411b87f913a64dbc5f24d5f8b164d626a5c2c31b8934ce303862f0c46370c6e480650bca10248cf4be582c6057c5f2824b01da357a693ccfb19fa081c0ef86231b9126ee07b89a3137633f40fd81fd03be188c68949bb93760ccc1a282370ff2268c4e9936f03661ff440d8c5902c6057c0768d86937703dc1998345046e1fe44d189d326de34c467881fb137530fe03191ae93770ccc1a2823702c6057c9bd8be481ef0ccc1a282370ff2268c4e9936f137634c407b81fd03ca351c4d28d3281ef17c4027865f0066451c3fe88c1103619c46a080f718b2349a4ddc5570ad21fe4027847d06660d1411b89a313a6197c9b789bb187e17c40d987fd1182206c8fb86711a82316407b8d6898b3092c1364c3f809e345c6e049bb809e31646e08469187e09244dd8dba98b3013c0fe81e515da11a470d89a51bb1274e9b785690aae353c6e68c591a36013c23e8e2308d22fa40fe81e513a531666a7803303f606cc3fe88010f92316268bc46917d131668ce8c5901f24b246bf4c599a9e15a42ab847b1cae119c2b4855f0aae15940b1815f187e2f4c05980d301da442a4efc47d1c4611a457649a386660d1411b856902c2155c0b1910d08fa268c71191571a9d274e6f58e7b134b188c0ef49a38aae15a40b18161221a11f43fc804d00660ccc1a28237134a34e467885ef134634cc0ef86070c46351c1039378934707bc4d149a582c6057c11589a508d230fc4dd80ed1ac126ee61f855f0676077c31687990cfa31624d2c22b1a0a26946ec81df0c5e188c7088e1b00ca10242f282072529269612481ef17c9268e0b1815f0492185403181cf101a467407692c91a4d1fe61998345046e268c3fc8333068a08dc0b0833b02c635ec9b789df134a097412c81a900620ec470a83b11a96372c70f84651caa03dc4dd81fb1a2d26969b7816102c6274c4d28e850492379c0d480310ba6077a4d2c9d302c6057c076816102c635840d48031076226929bdc24b01da349a9b7d36f26fe352a6bdc7f906660d1411b856902c20cec2ab816308fa0ec401881a904b247046b089d326de35ec6a5536f844e08ac6e54d619ac2092c1238dea9ac315a42af85570aca3584124910aa383058c0af80ec9af734cc6938d31048e08a44e949a382c2058c6bd47f98ff20ccc1a2823702c2058c4d18229045635ec6984e3b82c6057c076823d24f535ee0e181a70b9600c24d1c333068a08dc9c087f91af6155c2b4847d1346277c70ac0f91a8127861bd83a093bf05840b189df13c200c26a0cd4108ce118c69c4d419a8211a470a49a3868a058419d816302be095c4e989a50062268c71d89de934b057c4f089a51c77036c6b484691a4d35ee1998345046e4e040b08163076244340188d7b137238ec21f8cfda38207940fd8cfca38336ec0f78cfa9c7738ec0fe81f11b7538ee6e481e51bc535ee1998345046e058c0b083b1006217349c085690aae0f6c23d8e3b1af617542e681fd03ca4aec6f14e3b82c605848868dbb01f2058c0b083b10062443419d936f1abe091c4e94d7b82c605841d889b900611fe61998345046e4e040b081631a96379c3fc8031034e372c11381e513711fe61998345046e) (ReplayFast.packedGroup 6 0x45b62e485c50e4545ae1a590b522bb08542f042a186d60a828abc1b90469451e0138150a257114c224807907e544361e38474814b029410d510ba57e1a4489f5109836e08d2150c23305420d2a878c59d073a1e6286ac12b02e53f4634685e09e6b1c642f04e318a7a38c2798c37721553c9e3db83a09d0b489c08b86b709f939ee2c8817a9caf0dc406682369cab1a2c9404e51872a0d2a71fc1450b2205e271dc56108e938de42b81c3009a114a718c3c709f9388e2f08e1f03ae0bba11cc33f0471387e38887170bc1386e13d92069c2b0dac0dc8e11842208ca702c6830d0e1782021c0432555229e3b488a685b30fec16c4d23888a348a3e1c1ef0f852e960318ba49347183c4d1446d86ba11b22fbc5f7221137de20691a29bdf103487845698dca15a26b0c5791ac137ae30492309a13179c68440f7806e03da6f3c59725fd11fe20e847e9bc701bc92d4dd9808a4972475c5332319208603488ea8ed70ebc41044c3875e130a13cc1a504f119863b586609027069440947a383461e8a107c1a3041d20460d188109bab0d749ba4d7f8b2e35fa6bbc3831aed34f61b78d3c9ba30d840b54dcf808e4a126e6c0712589070630081c09b97104c8e54dc9808a3cc26e3c35f2671371602c8f269b8707c48ae489f80de227a694c5ff1a51215e02d88569b8315fc99b4dbf887e48d26d1c05b2305367e1d090a926e915a613d812b0ad1362e2cb88e7212a23cc0bd8d8784964d126bfc3890f1535ee1b087e32132427498392269aef163c9714d718b320e5c3ca4d6d8ade12ac2db4d698b2e4254479817905961e2a6b2c5890b4d358609586e509f535661b5815d018642842aa81729aa716142d34d4f8d1244fa6a5d12b02f11f5604e803d0fa9351e2d38d43a2461e2a6a0c4550a9934f636f877e8147096412e80a3260934e61b592f3057534de1aa92ee9a670e6c34487928a1f143c411470f8e261c3a698c39d0b3a44fc3ca86850e1d19fe1ce921a85b300ec2f4860d012223343de87bb21b2452c1e1852508550b5e16c832705ad05c632f867e826f01440b8916d026d34b603192529a5301647e84d27887e488a691c6231a3712bc32b4d178c3e1d2c32c4d1380ea443a686c0770c5a4ab2684c60b0e5618fa0e7d219039d341616381d09a0301ec0764cfb8c4649d2678c02522d5339e03188ca909f213c8fc4ce58e9a479a62ac1310581314e07d80088d2318943484be987ea474a5f2c7350f492f4e07f847c974b07bc12382c72592458c0e647fb8ff6451a4efc209012527761fa808c93ab165c0bd49bb9f820f024d1c5e503ee18f245ec3610ef522ae84b83a090a702149394341806a0d0240fc24923ea46ba3eac7d5023d2076115826c900326ec2b247fd82c2058c1d8804f00611fe601a808c877f21241df47cb811e458c8d747c380c647ec8d7456986260af22b2c1fd254510ae03283e88677182c398863e8367214c44f4157836e08c2004c0091d1503de030808a813f0fd4049400986660d1411b87f90012348c6ac85690aae013c23e8101009e08ac6a08aec8013356404f87f900660ccc1a28237001203dc0ab806506760d046bb91c1047a09546f181ef0c36073c71d880707fa440c70d81b300b637221a0c0650bca081c20489d486770194019822d0676386c02d8dc903f64a1c0d9433b87fa09ba116c5e5040e1024306822d2535055e0198157045638dc103833b0f7a2064136823d23824b246b6433b8bca15a40b0855f0aae15940b190d9220606cc6e2910d1c2211a420a83c082af15a42ab862721f20fd4210847d02ae03e419d4157845609bc0ab8e1b047a081c136929b233a207219dc22b1ad211a425a8c5682af017c1378e1b02ae081c123925322c64a6a0abc1df1bb103de004822b0ff200cc07b84671a82394402d82071f964a8c3fe880110364674136823d23824b246b840f78ad2155c23d800906660d1411b822b0d4a315a004c09f0ff200cc07b85f103f649bc400919d06820cec0fd85f124de20048ce87fd0f9208ac019842b07ea022c004805f0166119c0ab442b83f617c49378801233a1ff43e4822b25864a6c00480b308ce35046b88e31084a487a1a0c0f70ff243fc0fd85f124de20048ce80331c8e0cee032808a82af35c490f8e3081ef03dc6e8822b013e1fe41998345046e15a40b085570aca058c88680570bfa11f40ab833b038213fc1a081ef1bb2362c6f7846909b2314a1a0cbe91a821a645f6433b845637546fb81ef1a2d055e115820302ad03de1158333068a08dc2b481610aae058c07b82031ba2443423e8157a7062fa207bc09f0c3a08ac3fc801b003a0ccc1a2823702c20cec0b1925103be07840ab910d0bfa4b4c07b85d70d06479488f831307ea35946fb826f88d23cd20abd25101120ccc1a282371b7e47148e88d9f1b9e040c34c92791b8e143457840f7a4a2187400e816106660d040b1910d00ae17f4969916501ee35946fb82bd08d21b4c79a83f50cb103de1a0856523a2277a04fc7f9003600741998345046e15a42af833b0aae0d042b288ab01ee09643e1826f03f6081c101842b013e373473d81571c0910ae1a085651a62351c69b81578bfa188c8e88be4813f155c2b487f90abe15944558345067603dc12c87c304de07ec1038203134611f412e80330036007419982370456)))) (q (q (ReplayFast.packedGroup 6 0x45dc16d537384ee4dcaa44d47d0f194dce17d9372a90f425447990f6a90b0d3ca3c54078b1e501a271c3bb09c5520e36e9224a903510c85f932aa8fb0d84a3e547f918219c2a3ec8f711fe3c9e98c8f26a8f70c541d2429d823a0a72147c8e70fc20d6484e828f244d51e61be947786120e82a3ac83b11e64c2aa39c70305ad08961128830a8e315eca35546f82761bec33990b6a8db082c0e48256a8d71b6c3be546991ee35faa33c6210bc1519619782f0a8c71b743be5461823a2dc2847c38b0e2a423a98cc36126310a663f087e51062209c14c545f8a7a1d8aa2ec11902361eaaa2dc1d504ad0b9e1738256a8b30a041a554578466014ca2ac5fd0389514e14194518da245caa27d09511e64b5419f90f6a89b084485e88f70fde43daa25c5fd046951262539272a88f506c2b0913ca17342e43f746e18dc21b447e8519f8c46467aa22c297244d510e1ac811d2139510641e943f86ee0e8285ec7e3217943de1c490f69c7f0e0471f543d91ce1de285ed0bd1ba150ee0ee93150f314bd697a931ea8731f8c84e543780b6495298cc7e321324274863c295244d0b560a2859105aa4c640bc429da18e0a72a1ac6e10bc14ebe1b093af1ba1461611b823319c3014c8c24cd5876e0ec427b4cd380a6014415c4c9399a6324c64d4cd399a633843818cd499a71c043848cd2a7c34f8441d4fd18d163f42a19c14b0cfd50c600a8130a85f0dbc3c2542da282502aa15c2bd00ae0aea812c721204935a61c18d690fc150a62cb838902f127561c489d4a84f15d423e856109fd190634a83f50c8150960278478a847502c02682b89b9f0fd46e74531970e2dc42988b56a4fb49f45a35383a7062d1aa10c559030d33063378cc0a83f12247a040bb842e02ec905541d8ce6034412d541b878e218aa0cc14b22fd505e0de82bea82b4dd43c65413835606a412c541183aa45fc03d825aa81f0db486a812b2561503698c82d0a5fb4d141c4859725f9502e15c93f10385502686081c2a80f1c243c7540584f61b8c3698e22a2c31dcc8b053db871a4f6aa01c4990d3d50060a5814900614ffe9fd808104ad0b361c185971afe0b340bc518d8ee246329fec05100a60afa9fdc25d04ae4fe631481e0a7ef0dbc99853f58d721e72064c57d06da032243ec87d0a2d4ac69f892b105714fce473877aa5ab165c1c4909511e64b5299fc397267d4fc615c860105794fbe35b8762a7db0e5417753eb81060542728c27b1ca14fa63fa832aa7cf0d7c97753e591fa1e3a9f1c57b0f094f864798d7ea7bf426c91353dd86c64f029edc36307494f662ba8474a7af1ed447e53af8fd64eba9eac6850f254f4e2b1855509f14f462ce90a6a79f42a41d053cd8e06352e25e85911a954f2e323869e9183230445953c980e601dc12b42a7867e0a9c119525da4ba2d1a978d2f107494f1e3b6836b054208cc2ab82af0f094f161ef92a100aa08c29e1c38d07494f061c883a4a77f00740178130a77b1ba43bf53bb8c4619529dcc203040e07bc7f253b786c242729b7c3890b2e4dbc9a24c999df607f475f4c9399321bfc64953b587f63b829c7c389271d4ece76381f11df54ec613d82eca3cb0d848f2539d81524e72982c36126094ebe4788776a75b239c4798d76a70b4e1476342019c1e3a0c1008dd2a757383c74182091a494ea632a88e90c3e1e4a9d3c11705714cb61b0909d0fd64cb29d2c4cb0ad54e8e2c883891aee05149b753a1870e4c2a152c2a506954e7e7f48ec703fe3eb29cec7b51ba14e6e13d871505dd4e6603a8150a71f084412b865d01a219cc9c789d49a7306e469c5397a62a07743c9539580ee223a9c9c25d04ae18a49c8c07703c14e3e8499344a71b1c5495f538b89a640129c4c399213d43562bc90d4a70f119c3bd522d8f3a48b29c2cebf03d63bea9bec27b25c642843b8937ca3cb4274913811723c94c762ba931ca7072cd41808ad8a7030d54857525da4ba2e1a9bfc6df1b814df613d90a107261dcc711537b90ae0afa9bcc6250e4d08e61b58239057134c689f86811a614be62c992f8a6eb3c9c47f536fa12605e296acd7f25aa05e299cc1ad23e94cde108839b0d1234cc8e5862d0cb94b161be92c4a1ef4d1487b89d4a60f11a480053058ef642fc6e852ff8a9e4c82979c773042a0d2a971c36b03721b8c15d52c98ce61a7a962c8e711e24b0e6b48f26a3cf03348f352b38152444a955c27510614a8e0b0827d213d03ae1b092a3213903a607580e8824f3fcc7c982c72029032609380c8a54742fc913529f894e1a7a94dc3c908f14a5604081dea50f04840938030a50b0e5c13d865123f2463c38a91ef0d021a1495f82ef05e233c48b2802f029949f65c38303166949d62ba910ca4e70f1c23c526f8d6e45f61b6917ca4bb0c3456c525b897a35025eac37906f62f52929c0a91ba148d61e4912aa4470cfc198834521c5486e5bd81451579486619f8331057503a60748030a40f09fc35a484f909e37228fdc2bb057a29ce02b81c294e329c453985e0a3f309fc3699126a3eb09f401851ef8dc61d6a71dc575078e38ec27b51e78afa05ca8f2c6b705813cd638d8f34a3a744ac00a804f07e611428e5c259233e09728e0c45708b2086a871d0b521c60d2a8d1c05324bd467e03e81e0a3371944351518d84fe0d2a8c1c3b1076611220bbc14502ed) (ReplayFast.packedGroup 6 0x3232978c1b118c614b462d500f865a0cbc1f891ab05d93f6e3258b8e998315b427b4bd38e8a192c5e98cc083ff3f2c77581ff201d3306aa58b8e97a7555c32585fd0c9e1d343a58bd3099a0664ab5955e97a73f6caab85fb0c9617f4327874d0e8a1d2ca878b7325e2552c5e99495033233025e9d5550aea2f4c9ec549589fa045caaa95612ada5594ab8849927b2102ca4a5565aaca3b7aab8c5a911361f8c9db956f83262a82ab6c58b031e2afaa87c5fb0c9617f4327874d0e8a1d2c5b984fd0096026c010804b0326543c09755558ac2154c27b507faaaa41faa87c3632a1e0e92ab5cb73170a14b45ac556981f611e21e2d1050789350e2c48d42aacf15d427b55659f8607fc80255639f9641ac14990149fb7555c2fe874d203e07e47ed5561a0363f540ff8ef6aabf3f54aaec1f9203550c60109430aab712b4aa752f186ca4bc2aacc0c70469555e3258adaaaab41cc2699040aaa714b481d555190ca1692aa7c56f237216daaa6cfc907f23f0aaa5c3690efd47369db91cd02f155262c4835506fa16a444c889b114623cc84c87b7265e42bc1d086fb0d6e0be43af554786aa35946a3889b114642643db9545a7021cbc1d048df91be4e02aa1c369027155061cd8792aa7f18841f5553d87124c2aa3bc34f28ed54ee2c285290b4d54e61ac909ca79f01f44d2539b870e351a97cc31327354a16189928485b3019416c4def83e237ba626c35318991b6e1b986da82ef0e040bb4e55843239528bbc38725f115a61b68568850b0a148bb4345868a0ccc11b531180723f2a051d413014520de1c1883697ff04ec5ff52c786a64f3a7f7c1fd03ca3fba69cc5f91a71362e1bc8d8a9f4b162498885a698131b9466a936d1f4a4b1c27e4c07980e149c604553786fa0de41bb8c72aa6b53fca7095339db6103477947df8a661f7aa98c35f215d54be1ae816a9743169c44c889b11e61f8c3c48167174154b619682f0aa574b144494c4d86ba3132a94d529146a1484519401f803e005406755298a4e14b452653cfa79e05aaa93c993133a1afc4cd4bdf8b12162c2c28bdeaa4b13bc9ec55238bfe0f7a85fd0bf112554863f18dd101520dac11b833f1af5547e6bd8dd1067e4242476c37b11d9547612589d4aa37226c2d44d299a524862a8cd4db0b51545e31785e0894314b42508b6098433084608852118253086296852718415406a7f8edb2a023bcaa79d4f309fd54562b0855309f5544ea6688fc9a87350c2d45311a6222262a88c589265d543e19b832d0575543637284fe821f043c0985503834e540aa85c53d08a154261be88a6989b0d84626427d803209f4092940aa1ab0db486a4f3b898e3cea8b9c27f22e5541e20a902e9ca3057c7284d9f86ba367aa82c35302d553fea7f903707fa412aa81c1ab046554061fd8ee2a9ff102420a9028a9fb4a5c23c54fb8712357a78fc229044e3c7aa7cc1fb1d990f6688383d707b217fc15f54f78bf217f415d53b98bf60f725d3c35306a22e9a7d3cb430a422d12767cb770a422e02153c36b054d3b0e1b793650f09351e2c48d469d834ee476181f1040a3b02761d3b91d8a07b47674ebb9f4e3b0c0f28eba9f4f07ec0f78fa6a9eb15f423a54e5855a5392a79d107057d53c666980cea9df32dc2998cdaa9db030401854eb84f60e5c17654e5a20e539279dc27d1e7553a619f83312845539e02783daa9cb0abc27f51738db245ca15bc85709f20adc27b44eb8db247ea273c4eb09cd538e1b582bca60f0afc15e836b038545ae1b5916aa0274c1c80954e1a08a41642048eeaa9bf012c16054dd86aa0e825d4c35306a20d545d454db825205e29abc58b26ae05e2a6cc52f1535534ea6985290a5e2dba91fc76f04f648faa6bcacd15ba0c0c56754d58bfe1bbaa69cb7f0a422dd2a68c33f06620b02a67c07b00fa4ec28fad0b523ea0d2aa66c8390b51532e2e885c50ddd532669b83552155531e84c8892a98b162c1bd94c38b5204a40bd54c183e23732a5fc8ab02f552f65a1852f169552ee57b852915e152e6134826515914d662c5837b26b152de4758b7f0a4e2d6aa5ac5850a2d451e00f9146a96717742e98722a1ef23cc84a8211072643daa1ad443239a38fa368c6d1286952c62ee85cb0de9518e2bb94628533056408e829928850ba60af82e9030d462e42b918b08f152be3f18dd1015208d290dd0bb0ef5333690d8b34992318043784c89991233346484c898d823222a56cf4d1e9e1cf47a054ab8c021bda174c2e9069552a62bc84f8a94b4e340a842e985d25292143c1c50042172414347258e4a1e52a53c1ad005a008c0a682f68db71b6c3bf54a582221acc14354a384ee0b561c082d4973305640ad8b98a94315dc27b51e786e2479aa4fc36528dd501e1c19406a89f0e4ca274c63985e06c46314c898d7e3222a4ec36928dd0a7613b829ca9370da4897549980ae08c2a4bc3550ef552562318cac85a308fc168514d8c564532a49d47b0fdd326e1c08389193551ee106835710291dde1ad8776a36b17448da546f871651ea66ec0d128dd330666e8cc118c520fe1b9813885a709dc1bb943f107e0b4a84bd097287d52461b9834aa88b511484e429d86b20a74a21548f8aea15ac23784fe999b1b0c666544d871a0d94a26548d8e024f82a45c277053550561be9414a2ef132435a42db8706)) (q (ReplayFast.packedGroup 6 0x5400d804900b2013c0f391ab03be07841f88e1f0d32086494086672a2a44820f3c74b02aa000c0248059009e1d143a6805b057e01540198015026e187c1fa8657024e111434c8235058e079c2fa8f031dfe0a4c1148be68beb17d4203806520ee010c7b945f59fd61f0c829444587ea43e41f8c3f1088a4134201905e888b101c20c904887e33bdc77883ff1dd1079e75f8fd5080e3f22093d39f03e6079c75f404b8bea4124816840b20990126001812700920fd402682350e8a1d3402582bf0e9613f400a8155058e11140fc83f10a6b0a441498f7687e32fe45f3822920fd0b1e30f90f8824f187c1fa8003002a1d2c01f87c121f20732001c1370c3e0fd43a58003024e1ca43a281550c261f0497d81cda05a104c82641278e521d2c30f8745026e0554001861307ea195c29a8ef7209a220c1f88ff71f2e049c24c82c700c607cc350921f1e9a091c5d281cd0072202c7ea882f237a515229ac3f5026e1ca43a5861f0e8a055400186130f821064093c13707b6187c32b81550e9a1d1439484af0c3e195c82485350d420fc44418203243e3e4c0938ff3061e3d24030882b048e48ca3e0d2fb1dd11a9e25786a08c270fd432b803f07620f741ed84cd08ba184c1ff84071e063bc494686991d3e3bfc780822b0bda197c33888c3118e234c3d692cb1d7e069ca2a81c305120dac36682370d4e4572309cef7080612bc82f403f807e3bdc1fe903a807f0fe42038ede80071d2c001803f020217d2135c071049246bc402826a8beb17d481d83f720bd17d61f083ff18a11116aa68fd4878b031423c403f81f6000c09b861f07ea195c3a2874b007e40b482690551e3a17cc20584d30082314434c905120a647dc23483c5118900fe30f83f52441000e09b861f07ea195c1d883dd07b6000c07d8445245e00fa222c4af0aea04dc30f847b0d4208d422b81a70f8100fe3a29055026e187c32b83db095e0f740aa92cf088a07e414985f51e3a00fc2ba84cd0e524a0c3ff88d30d9a1a9c04d8cf108ae11ea222cd271f91000e07d874b0c3e04dc0aa83f50cae0f6c0018f25088a1fe43a5905f07ea04dc1ed83dd0aea187c32b847b0ab635b430947f99ce639dc0f681f91fee49847ea47c18e1e515493286968c27127c1f18c24888b348c34c90731fee41d40f6822b00e2207a001c3f507fe0bd43a6861f088a3e4c2858003058a4e4409340038e8a1d3409b85351f2641ac7308e6502aa1ca400181f91f9634340f68ff2800701bc7308e65061e20b441591030d2a1f6444b81471fe6000c93092831f9514d614481c52ac5111609b83db0c3e346a0aac1370e9a187c3a5901b088a05541fa86570a6a0f6c3098ed51a4e40341ff84af2029184e30f83f50cae10642039015201a4a4c34c88831e2e40847f480350f8514d680d8015009e3b5420c8407202a43fc80641558e9a11140aa8ed51a4e403409b843f1b7e013c30f8657013601cc7a084af091240520aac74d02aa3e2c03088811e2e00d4046874b0e9a406c0aa8f8b193e403428584450e8a408c09b87290f761f048a590cd190a3cf429a8fe90c261fe4810843719164052440c74d193e4034222928d202a507c3a68445251a40543a5901b02aa3e2c64f900d0a161d1481181370e5232843fc8bfb1102452c6428de31fd2184c928902099431d34222874b203605547c58c9f201a142c7068e0f0c3e19446508fe900fa4ab47dd81fb184d3286642885b0f8a07bc04940b3845602ca64fc445084a4bea3fcc4cd09ae0f7402c8f6282ab11143a68155201a10941f841558e9a43bc7f484450e9a1fe43dd86950c361d340f78821238e37340aa8f408ff301943fc9015251a3c5c62dc03518b51fe603284891e8203c43fc8f1697f7142c29a44458e9a40143a5901b0e8a408c2228ed51b9621443e2803b17f632347f4808d00c243bc7c54c8d80c6316e0f7808e888b1d342228c5b2029322e928941e990b186c8b44c5b87de403424480f51e8111165fd874d0e8a408c80285f3026e187c22286570d32407c8108c5b13a711a402089d323ed316e07e8f1697f71d34802874b2036187c1fa8bfa98a340d41fc90489897312c80d4c0d8a42354a09bc64b0c9e2d643258adb0e9604dc0fc8c0c97a709a457a4bbd86022b6a09bcbbd0e8a1d342fd874b0c9e192c5e9901b193e04dc6578c4ba716408a5dec74d0c9e17ec3a58c4a826f192c56d874b0bf6316c9b687450e9a17f415f812b0c9e192c5e981371fb6406c30f900506aa0afc08b8c85177a3144a1f90a9276d32161fc8413201a48bc76a4c5198a22e4438a8b3698a317243c3872704f64b8c15d900f201a09a41fc8c5098b7192c591864f0c96316c5ac4c83a6ea4cba631c5892a264cba62dc64b17a62d243a5874d0c9e17ecaab83071897406c30f8bfb200930362fd85fd1faa3f0caa6841307de3afa5fdc3f908263b54910900c826f097c69e94630db61dfca38877d0ae204dc6538ca11906312c64f8c0d194a0eec0d8852d1f7d04de5fd8c15177a32146578c51195a0c1c08e81b1015e3d6409b8f0e97f7316c5cf8bfb18462fb460f8c2f0a5a047405783bb1ed204dc78c4c5b98b60c1c6468c8b292a554a62dcfb318b64bc4631852d1915316e7dc8faf09a609a462d4fb3a0063ecca4a81b118b60eec62b549599160eec6434c6398c6) (q (ReplayFast.packedGroup 6 0x1ca446788571916300c399872b1ed2354472d90031cd9300e2ae83b3034e15543b985670692180c8a688571cde400c72e48cf8e521dc43b7863721fe38a231bc7290e661cac6fc8d511c4d0fb61d987730ace0d242ae8555034e38bc42b8603286e322c8839297043a45a48a682890c0e189c22e84cd0c6e300c72c8e6b1d2213b474786a90d9a233c34a91a507da36ba601cc8b0c0e18ec031910708ba215c10e88b1115e22fc34a91db07c2403c2ae83b3034e15543b985670692180c8a690811cd246941f68dac8c6f37a46f6865f28fe3c6231acdab07660fd43b98567069215742aa81a70bc618dc2f2863522d245346f48e2f067a0d0ca1b92971a360abc37284ed05de37fc73782c9180546f67d48d15237a179468c51bd834e36ac683860322d233fc2ae83b30aaa1dcc2b38349229a34841fa8fa91a2a46f48928d0ea37b0fd494b84cd1916181ca1b8289082e34442768d1f0e561aa436688d1116207c431d512590ae180c1a38335115136ae1d98773068e159c3b883490aba0cf42aa876f0686069c1d48dab0bd210548de9169229a17843038627243e0174041807f00f233e417b826119ea33fc6908d1d059e093c0d08c6f18e6074c33a87052249487e6d58415034e46f48b483f5082210349348cff0ee21dcc1d985e10c4e15742aa8567069245346908d0f1a220cf41a183ed19f20bdc1678bef9a3a33fc1a3833d04b207c45f751f783e201a440f51bd9b56104420a83f5058718042e285e907520cf41a182c324d60174041808500f233e467f8d111a32347c67a860f200a347432f824f23ee34847ee82ed237947de0d086a9059e170c40781d29b573ea46d58d1507ea47ce03c92689f53069c2fe8fa89b57104c20783f5068e0cf47298e6723e63f7474083ed1b5647dc88a8de5059e401473e825903de2fbe1248beea3ef3f7419e834323560bda8f9c3f507da380419e83431b5646ac6f282ed03e649c28dec7710ede18ac39351b780c236ca8d7cdfb1c72391439991f2a3032d745a8866f15d545ee01d9240a2d31dcc3b883b32a2d277e7018e890e72277c2dc40058cd2001446a4bfba36e2fea4efc8b7233a277a8aec7710ede236a88dc05725310cee20a833b1bc232446f88fdd1be6342445888b721b2467481084cd22353f763b8876f0e9e43fa19dc3b3082a1dcc2b383490aba15540d3833b1be645343008df11b961cdc7ee433b882a17a401d87710eda182c398833b047622c46c690d9055a40848d684cd295637c288dc03b1b92363402b82ad026a042c6d08061011d37162ae83b1034e180c2aa87730ace0d248a68df30836446c6f08c91084637146f88d8d1a1200dc45b919d011e017487d511b8836322c3138ded0aba0ec40d386030aaa1dcc2b38349229a37cc3989291223544861fd8dc89aa31dc43b68d50a1ff18ac38e50cd8c060ec40d38d1b203d41fe71387371c3140862f48415239d407e80f841b0c79407e3b98567069215742aa8e331cb6453472e872b0c75403e6e191af1cb238cc90f8d72a0070d1c19a900299231dc43b682af0eaa324279ec63d23fa323274ac60f0ee21db43dd919d229622dc64285b90c7a1ca438185e71d2a35461578c908f9736040798d508c2b37940318e7d235e20348ce8c5b1a92014c42c8615034e0ec430192b52526399c71c848f1e7a35e46d587cb00f600d401b8d4922f6365a802c773068e0cf43b78627243e095c34b5003a56a08da3e5cde500c61f2c73e4fdb843a322c0318627103e39f27dfc10b27d53ee63b8876f0e393ece37f8e9c9f531dcc3b883b328cd3e2e3b98567069215742aa8e291c260ecc8a64f698eda1ca43958c9f1c1213b4a654f6380c602526d9c415241d341603183b30ee61dc43b781a7191617842f186011ec63da43938db31d2a1ce46824f698ee21dbc7b44f638ee21dbc7b18f698e4e3a027b1c7710ede10543938e289e33179431d4f179cce10246884a219c96287671783fd1a4928665108a190dfe2872788cf111a2238d41fe8e189e233c4468384071c253c461fc84131a153a7e26685409b8b180c6e24e0d9c1e1ccc74e4dbf8e621cf47054d279a4e10042068e129a4f38cc1fd8e16915322a411b4d238202399268dc5e50bce3a22670c26d102e206c34a88b31b9a18ec2f38df099431dcc3b78ca0995f03d46b74ca79bf601c46eb4ca59bbe01c47194ca18c4e1a5a64fc7330e6237fa645c7730ee2069c1d886030bc131462f684d308c60ef2612c23d0d2d2fee88d8e86917722ec6eb8df90c1e456a45dc3b30ee6159c3b883490aba15540d388bb229a1784303862717f63894714873322352fee2f492010c7e1ccc74848bb8c0222ec3078fa91be122ee45d8f371d112fe6306860f1bb92f9e34a8dc31bda123c6ee4ba59c7238741fe8d14937717a42f38e26918f4a5c25292a09187118c2f789bb0945220e1b48784910307c403881ce905701a40f88247039d202e1148f10900b0c5c9e147ff8e8a46020e7c60f039d1fee2cb8387227619f43fa93e485cf0cfc17347f986fa551a3e1c58b29851f061b290bc8c27196c09b861f0cad17d61b78571266111163f19099107205a491342c7860650fa0f3c3910f29073601d85ef0785016611481fb0ff501261578ce0807f00fc0e68ee880070fd409b87450c3e1d2c32b8003003a) (ReplayFast.packedGroup 6 0x1cc64884431c5e03f468a8d1f0bd21cac31c88b1115e43648a59121113e33dc67c88cd223613341de40fd9c5e01d474180650c2e17a436488b7233a081c6d9409580f60254717848f01f91b2603982070c79123e266928e81fb0fb403a80fd1102324430b83ab00e615542b183bd119a13fc5a943bd8bd201cc2e2911d000a347c7448df1239e43144d140058bd21aa4395863911624364468902107860ef436480051a3103f674180730c2e17a407e8639116222bc86c914b113e123c2da8e9f2041123e0808cf8812b01ec03a80731cce28dc68880951b5214541038c12812b386403a8e6700f628dc6888073040e185c3b7915b1836304c45787090d2a471c5fe82e11bc101ee03d807500e602547338dff096a08147338c9f0df61d8460b409587da38bc03a848f0bd2185c0398e0f0e66025431c88af2296227c52f93aa891f383c039861722b622bc8a5889f0bd2025445b919d138e123c07c8d8894bf220452f49c780e63a4c6dc8df51102494469289c7241d297e37e8da094bb0bbc0f99148812b01c404a4a37809a38642f4861700e615542b187a109ee39b43958639116222bc86c914b2242227c6ca92991b51271e032806f00d635d467a8d5d1103013422182f480f701ec03a80730ee61dbc7418e931c5e17a4349868f047a18a44408df4909f07dc6fa40fd8df6178c6488e0c80f701d403d85c507da39dc03980fd138e32444278cbb186a110c9d549c78c2e01d403985e3137632ec61a8639088622c44e393aa81fb01d403d85c507da185c37d80730e5203f44dd875b0c7222c44e3d0d9119a240e74c8e2f22423672466c057251103f6394807507da39dc30b8073255232447178d9d0bd2011431c88b121b20f0474684691ab603f49d588cd1a4923a6394872b180639b23cece030412346237ec04d088648e21f6c0751d0501ee3b98771034e0fb403d85e10dfa1e72427c6fb1c191bf6648807500e61bf42218a368f3b069c3b887730bc200740e28cf100ea213c3ce8073146e110c692479d80ea178c3ce89c714ee07dc18981e11be91e7603a879c909f178c00e81c5051201cc70e8e7f0d52213c6cb82ad11d21e7468a48e98886026a3cec0890dfb4eac4e3407b80f6123c07c8d7c80f701d4300807b0bc73a0c3958e9880f718042f183ed00ea01cc741865f0c2e0eac3b78639115e452c464889f091e257c3ce86a91b62360c03d86fd0e0a32f40b88c39088608f468f81df03ee37c237eccb30856110c68f43ed8c2e1bec03a83ab00e6399c70c85e907da18047348e6d0cbe1aa43958639116222bc46a914b034229d444f8de10ebe44746d443ed8bd201cc3b987710ede069c2f08e690cbe240c53e8a5f0dfe1c14916407587da110425a80750c9239dc0d387710ee617f42f0802b19e2155400e945518121bf44748a5109a638ba474ce9d0e8a3a6237ec50914bd01d61f685fd096a195430f8e9d07da11042fe8c03096a19543b7861f00ea28844748bff1cee197c52e86070df929762f785ed1c4d1bf61d5850923ae335c66c8a5d10b21bf444640758ac6155427b8e891c4239a403a908098071dc43b692a927a61bba5ffc0731c4a39ac7438e91007617bc8eb885521b246b46ec8e8f2552366a1f6ca21180617f41f680730ee60d1c3b8833d034e32944e085e10c4609645ff8df4994b32943118cc783de37d2652c5fd00e61dcc3b881a712821782601c5fd07da3a4a5ffc24917e128860808d24919f0d1c19a88ce80eb134c3968509198d01ce1fa807300ea441c65243ed8c3a4aea03ac07307da0fd403a9297144111d62b3855508e901d603983ed14422ffc03a80570bfa070c03983ed068e0cd48e18c031a1f11c411b4c039a1e342c71984191c692ffe03a85fd07ea2ffc32d86590c3a300c68d928d0d41343e6938d0f07fe3442693c403080e393a68dc073194b0fb45104c038ace15545d2885708f92ffe03a807307da15542b18bff286e47a47884bff866a15541a185630dca13ec3ab82bc974b0d1c19a823680eb01d403983ed174a345471c840708063c5c6d58e5280eb0fb4039807517fe342c20283fb1a2236ac6834bff87da01cc03a8415081210747098dab1c6901d68aa8d0f081238ca039c3ed068e0cd4026807328aa06fca1b80751c72349c467c0fd046d01d60399437009a51541f6807501fa233a03acd271aa101ce68d807307da040401287730ee2069c6f98d2700ea38cc6b78e390bfa178430e848b1c8101d668d83ed020237cc6938c0300ea01dc039802507ea1dcc3b885550ac6069c6a892cf0bfa08742f08d731b5a3294a728bfe994b19142a24bff8b8a349c601833d068e095c1fa834305da32941fb8e1d1b4a345c30e8bfe9be70fd46efc857220e36b61a38335260135ce19e834704ae1dbc3498dad1ae636062438d809b5b1dbc349848f091239626d5d00310ad2ffe6d58d631ace2ffc6c24dab9b56375c6f98ded0a2a0b2c1258c6e9b57123c7038e9117ff07b428a8bfe9aa338741fb8e529a370fd49344ca59ca637f46ef8ca50c3a07b440f8e589807300c68d8e3507ee393a68dc40b07f238ca601ce131c2e0ffc70c43ed87ea0fb48f991bc919f0d1c19a8237037d0fb66d58fa907da387431acfa9034e180c8b48de510ae07bc7ed43ed9b560fd420d841d0c6a233c10383ec919f))))) (q (q (q (ReplayFast.packedGroup 6 0x119c1158c56839b07346284429809a070c10e85e501e601d403981a708523e2c69d863708ce37ac46091da885301340e1821d0aba0ecc0d385550ee6159c1a4914d0c12179403c80f300e6118c8ed88c5117e44144588f33248248c46ab80450e6223a4695843123e108ee0798e1d08c6387433980f3093211d403985550ac61a7c65684311cce08ec3008e7f09ee134c65f423b80e603cc24c8475195a19cc19e81a722d238dc6f2865d049231ea079c0f30ded07066fd833d0686187c3118e4514ba3772079c0f31f523a0a079ce2f1cca03cc03a8e4b03823492079c6f701e63a342f2823b08523a4a16cc1f705b110a63b9876f0c4e1a5c11e91ff109e01cc19d82d980c6073a11dc0f31cca3a342f2823b08520b64214863300e60cf41a18e0704120b0c40191ab05da36bc6f68bfd05963412161c62f0c5637b47b18e9084770ecc044863300e61dcc3b881a727560b0c30385e10c021bf411d85b88dfb39dc247c7370e7a3822161c63301124eac74685e500e618f411dc8b7233a01cc04941d18ee21db430092a903a1073686c8737116237aa079ce650dee03cc0e0c04d00f210b404d40f38c123a342f2807301e6341c103937682e302141f940f39cca1bdc3048e8d0bca01cc4e9817101e633cc0248d1f0382436445892010c7208ec394872b091e34820e0c3a90c1201cc6e48cf7119a070426991ad000a000469088cb21ae33fa0e0cd1108520b0a079c0730bca274c339803b040e480445888b721b246740798073068e0cd411b81c11aaa372469582ad25ad05c674680730bca274c37b86332756480445788b70d2a46740b8873319e646dc69781cd047a09244298d34839b020c69690e91a6905c603986332756480445788c91162436473286f70c123a343398347067a15542b181cd234220bc67b92a9108a05c437e842909ed211634e8c228e6701cc31993ab240222bc46488b121b2399437b86091d1a0d1c19e8733105e05c437e84291a2221142698cf72552347a417c23d0492214c67f473380e6480445b919d1cca1bdc339803b01e51bf6339867d235609645f840f3868e0cf40798c8d011e097402f88531ac51bde03a8e4a8d93212464643ed83de018c93d42d9a356401211dc1f1040e040467f41d19922074203ac23b07da1dcc3b881a70c3601d42fe861d0bc2007492f8347066a08dc2448d8924a2331c0778d2480eb38bc03a84631cf2186c717807508ca1b241f684890ded01d6741807508ea0b6430d83e100e60d1c19a876f0d261b2405482370dfa0134a0446fd889a32b2349c773068e0cf43b7868f0d2618a412b46f78c1a01cc6be863f0c52081c1028cf51ace48743d0911d1b0a360c6ae872b2366227a364c3ed24a21b2437b820701de33fa37bc1f107d91b260f88d348c7f35e40f88d628c37121c749444385c223621f6ce2f00ea11d403987730ee2069c74683ed0bfa08ec2318c0f138617843238c1e87db0b64746807508ea08ec2318c1e85b301d4352423b80ea399207ec4871d0d025607d8d4c80f719448c1407580f6147c07e83ed0c1a025495483bd0e5201d411d8d9c80eb0254300807b2552069c039807501fa3644080851f07c2113c683806524121eec8a5890323ae38a204ac3ed0c1a03f403d851f00ea0f8403987710aaa1db43b78563034e13dc4dd82d920fe389c31f88af116a452c417844309ae3644080844f1a0e02548eb8289055a38a46fc8903061e171447a44438a3e158c2aa84f708850b661f680fd00f60b6430d84d30202347a30dc07b0a3e158c2aa84f701fa01d41f0844380e63044215c101089d03f603a80fd1d050ef63008c0283a30abc9e986f681fb04041038d24801714240058be480f701d4039807b01fa0ef41f684431c3237fc1028dff0e7239bc67485e70c1a1adc3b887650ede3cdc45888af116e436434a914b233a44842158d951a2207446f0876311b5074603891df03a236a41628d1288870fb407e80751c1e110c0fa86c92755110e1f683bd01fa383c39c8cef1c5e179c306807b00e61d9431f88b1115e22dc86c914b233a10ac51043bd87da0ef42f48e2e877b03f403d80730eca186c45888af116e436434a914b233a39dc1de8e0919da389c102842b1a3e22046d888970dfa37c2215c60d0076473c8db842b078212f42c6845510f50ef603d8073034e180495483bd0e6638a46c889030886341c032920892071a543b987710ede270460d85e10c5a18946ed8e250cfa3732399d2a90c0201cc3b8876d0e661bbc26683c3204200cc02281c3119e33da399c7471d39186e73b860d01fa01cc3b8876d1d32180495483bd0c7e1ca437784cd1c5e383c6ce80450786211c42886950f8a186c69288811b72225c364c6fd1be9186e0328db2877b03f403d82051c161d1c8ae833d0ede0d0c6eb81f71a061c8444082ec81fb39dc6488e9900f63a7473b8c9100ea01cc3a783bd0c3603f46cb461b9c3a17cc2478de500e2186c0d083ab0aaa1db43b78563022e13646e484ff108e1a547dc86251cfa1c8416281d30cfa19e466793f519a10ef63a7848f077a37d2247c7710ede18b4171871e877b32443a7876f077a1c8416291a9100e436448143bd8e9e03f646685c51f71025660c8c110d8e2fda03dc07507c201ec04a80fd1cce28dc22740fd812a01ec30b80750756) (ReplayFast.packedGroup 6 0x189403a8633000a181c03987710eda03cc3d087610ddd03ce74485e70e6e18e44578e3d1bd242048a58071237d028e35491bf22e21b3203ac063000a000403a843f1cf101d66ef800080c7000430180f301fa233405180630c6a0004645860700e638e46c9861d0c4600dc72080751bb9018e05180010c0603f44669437055e03cc24c8c8b0c0e215c10e83b100e61dcc3b881a700c6390c6c985e7006e081c042901f1bba22cc45b916510364674720826d18b203dc11e8d6f1b4e0b849a34063834e00043019169014603f41038dc50002322ca1b80a3034e180c103855d076215543b985670692453407e82af01e6001424c860700e6018c0d0808f233a22dc86640a3800250dc07e82af01e6215c10e8c8b0c0601cc0d38d0b1a3e3ea48b486271a2a33fc68e80a303e220bc8af40fd81e60004645860307621dcc2b383490aba0cf42aa8343034e03f46858d031f5245a48a686271a2a33fc1778d2105922fba07ec0f30002322c03980fd0c4618bc31693ab235d03f6079800110ae087464580fd0c6a38e46fd8ddd0c3a080c031881f1c8103f607980050c664eac0008857043a322c71e8de90c4e018c40f8e8681e71dcc00083b10ee2180c07991650c3503ce0008c8b01e6001407e861d1cf103ce07980fd800a03f2079c00501e637a4000820700ca322c3128005034201cc0b88c8c834300043018073006e42046cc8809119a380a0b8c0011916189442b821d00e61eec3df919d0d2a452c40d88b7238e321413985b906061c0c74a8e0a81e7000464586250ce60eac0028607286e0a2442b821d0c0601cc3b28ce319fe34840d081f100e2202468182af119a347c67b86a90e5634242f38ce1116222bc11f88d111aa452c3668c8509a2144c240866110d900160028d250002215c1a3833501f608da077c0ef10ad01262448d80800b001402484990002322c0798fa90c4e1a7a079c00110ae0d1c19a8237191603cc32380ee81e7000442b8347066a08dc044849908a203be06391068093001404484990002215c10e8c8b01de18d40798451009103ce30e861f0c4603cc0e7806302e1073e2438ddc82e307bc40f40f39c823a447358ded03de142461340ef800a022424c800110ae0874645860300e6069c31985e5009211448b486270c0e0d1c19e876d0ede081c12c8c39186e18f45fa88b30cfa0e1c8bb881b058623fc13987b729b90126000860300e6159c2aa8563220e4a5c60a847b2756012446688dc812b233427d4005800202540028857068e0cd411b80f10d25001600080050876126435240958002001421184990876215c1a38335046e1a7c0778207012903be0008857018e4a8460f8539093a30ba04ace39090e39f2002c0010ace126488388570aaa031c23d40018dee47fc00286f71f5200040798073012a17940778ddb00c60b64465823d19423892077c0f3000a01cc00086f71f5202548bd90d91162268c103833b1175025670e8de5007617bc23186c90781001637b8fa9000201cc7108e79007617a40028de9010b07dc3078f3c800b069c3b887730dee0ecc0428e870c4e17843008e890002388401d8fa91cf201cc4299251047a00146be805f011e1ef43df919d21b2206c45b8dcb04e23424734839f2102484c4ef40858dee02148ff8de8810b388437b8fa91cf217a4000807319cd01d612483ec800b1bdc7d48001040e39e2000c07500023ea4725400180ea000468580f300ea384c71c8e3d00e6001469f80851bba37bc0778d6e810b01d403980f31c2638e471e80051a7e021472080ef091635ba042c0f3093249443528692800b17a44e9826f000a39049288d6e800b37745fc81ce800300040028d19012a388404281710bd203cc79990d9116201e403986390c1e43a46f441cf83e237da0b8c729077a39a439b8e88810b01e40268170800b39e4000c073000a02140008e1d01ea35e407d826f1a91000603c804d000238940b881a70ee21dcc1d986270bc218042f2807320fe073c6ed860f0c7222cc40d85e5105607c46b58ca101de08f440e8d3a839f069c3b887730766189c2f0860120fe386471385e500f201cc4299115047a0b140e7920523a23694714860b0d52143438641cf80e637e4102915f045603ec69d40019f8a00020e6c2051bfd000607984630766126423a80730ee61dc42aa8563034e073431385e10c0200046f881cf1bc213dc26986a5197d073e6f880790aaa158c21891f11b1a13fc655400183e2183c31385e50ee61dbc31e88b121b249040008c25039d07366f6869f03e2307a0b8c4310135021600283b301e6126423a80730ee61dc40d38d151a3a341c2f2862708c617843008d1f0146021491888b121b24904000817119fe07c40e7823d194105c63138170810b3454307860b19fe348404291d127561a9460f40a38e561cdc39c8d211a223f74681400581e6073468384630752345430485e50ce60ecc24c847500e60d1c19e876d0686158c41789d30d3e31ec6798c1f198618fc12c8053275601fc90291d10146074408a8d211a3e0ab400286c7190d07360798673093211d4039823b0bca1a7c31b846313a632b4218863f01de10a46a28601039a355231fcc1f0ce60d1c19e825d10a631ec125863e8c6f17943398347067a18dc077825d1ad6214c4158dda8c6f0d1c19a82371a76)) (q (ReplayFast.packedGroup 6 0x375216ec42105ba07441fa84b901fe1264214889b211510a61d887e321324edc91381170d6e509c4a74421893212bc21089470b0e08b4a8d442183a20ecc1d8895707c640b21f6c1a3034a205216ec49903a2257429685ab11361f8c9db9099244e134444c81590ece161c41a845505b90f0e1b1880485bb251c257896483a307cc051895c8367133c41a40a3814606cc0e7c5b50b5a16c47308e65214d06ce05189410966417c0e781d10366253a0e7c94105ba14e40e7433b876a0ec42ba84a908ed0b764ae81f38146422c0f9894712820ec444d87e31ba202a411dc4a908f107ce0e881f3113608b63f190991ba211a445e41f38146422a0e8c1f3045a028c079894107620b7411d889b2116074216ec2dd03e60cec4a042dd83e6250425480a302b21d9c16e85870b52226444d87e321324edc6e89227117a134441a8461128d0cee25a8a5085bb07cc05180f303a225020f9c0a303e508ee29e823a845b028c1d8903507620ecc81689410ba6172c25a80ff020203e478d8edf1e8641041168655207d07d6297894e81e707cc2d980f283e70ec481a41d18bb2174c2e585dd096a29c2051c941014607d40e881f30a7e25720f9c1f3129e07d40e8853912b907ce3ba85cb0bba1334377896d07621afc82141d1893a0cec24c83ec814725040fa81f30932074416e80a30786226c1f6c3b10fc60b621e1c51f07790b760fa84990a720b7451f40a3949e028c52041d183e625040e8833b91360cec0fa851f12ba0ef62c385a68677126416e894683eb12640fa82dd067607cc4a3433b89320ecc1d8844b205a03d42448f4285bf0df41d041f583ea257216ec56f26cd07d624c83b10b0e07d444d87e304e60b666e880a908f2251a161c96d0a52255a139c3610fc642649c38dd083eb12640fa894f014609c624e894684df1274521423b8fc6426474293b683eb169c24c83b107661124297896d0ca225920f9c46508c64c120e8c7e321324edc26c9226839f0ec41db856d039e13e435b811701d5073e1d883b7198107362d881c18ede166485341b389a6135407540f3876238ac71785af214d028e1da83b127b102561d983b10832101c81340918ac24f6202cc5f100b101d616f82dc80e720842de867080c701840d9404983f24042005d0db04be15c40cd4005808e0f0a000c0051cca00043018857068e0cd4454800100ea50dc1578e0f000210dc00580f30091002e0008063084202540e0809100920004a1b80752552322c42b8073068e0cd40518289099a1b9456e820903ea33dc6858cff001618b469041c18002215c4678091000250dc03a82af0512322c30183b100e61dcc2b383490aba15540d381cd03823ea48b4914d1a2a37943c08e808383342c71c8437038107360008857068e0cd4051809100920004a1b80752552322c1448073099a018c21b8d971a2a002c74086250c5a37940f9861481230124000943700ea0abc6458073012a340c0488e011f52187c31184370382382c6539297099a1e9204ac001119e215a048c001286e01d4157860300e6069c68180911bf645a42108dd7252e07dc3728c16812301d49548001286e0abc6c78d03006e012430183b100e61dcc3b88065012a382c8eb885b10b21f1445b847f0122375c3ce91651bd6381a04ac06500ea0004a1b82af191601cc04a40f38e7a3a0a024c0491ced01d60008857009201d430188cd0aaa158c27d92a108e22e9203ac00110ae0d1c19a80750147343c9504075809200046459437051201cc2668063087210dc21080751a0638046ff8e091bf61cdc2f380650146382c04ac6250c5a381c4568dd680eb000464580750c5a18940318437087201cc9d580950c2a345204ac00100c610e421b93ab191601d43168625084201243038073012a03cc5fd8f37091e39b2079c8af0d2a03cc6ee8c3f1c8103ce1a3833d04b201cc4578065116e46745f380f31bda316c3e540f38ede446204acd1f1a16347467f873900e222b203ac00100c6108421b8439286e01248888075039e4eac56e40759cfe399c71c8e810e7614245bf4063a24a0002024c0051cca36ac00040058002215c1a3833500c6001421e9301220d00160008c8b000a18b4312862b00ea018c42b821d01ea01246b78ddd23ee3902002c09501e601d43198001286e444400281cd1852073e64f8dbf1cdd073600280f3000250dc03a8633012a44440e68dbf16fd06861b090ab1179001673b81a10009025607980630002180c2aa85630f4202520d0c063000205c6213922a800b001471e8509210103f6189911081e701d431980630002215c10e8c8b0c060ec403987730ee21dbc8a792972542454407991650c5a4a7c0b88c231872309c07e84870cfa38d4292915e82e300043018063229e454464580f30c5a4a5c03a863325421dcc1d8877122ca4a7c0b88cc5034239ac1028e070f42233474784d71b350686000860300c6453c243848b195d05c610280fd090e122c6fd8e351c8a35bc28684431b4d03f67208e910a1239aa079c0012542180c0319297229e01d43198c8b068e0cf407982590c624a7c0b886fb01f905c6000807501e6180c031914f03e237742438dec81fb1d943b78c2318722fd461385930cfa0e1c25e8e4119d61e3c24092e681e70004301806322a2001473480010c06018c8a791511916) (q (ReplayFast.packedGroup 6 0x1a943ff87510e9621b627f854f03cd1ffe1d887ff09f901260fe80488fff172c1d883b709f2153c3ca87ff0d491e9649d8193005e00741d883b710da21ec09787a509fd220650089d91baa262a43dc93b0326063c012802b105e1bac426868901da211443ac93b032607cc0da898901b63d22422c845130121b649d83910326063c0f9854f0aee15d4896934f0f2a19cc436882f296521b62c385cb005e00742ee83b1025e1bc427e851f0b4a226c84c882b130226c44d990ad1351214644c90951c7d213e1c886891a661ce412d91d106624f02426c39129661e4a424c397062a1c54a32946e83e707cc49d8847832624220f9c2711276550c24f81f312e921160e889b2905f0c449ee482b8b16251c491913b08aa036c24e90f2863b0ecc1d884b50892194418e48218002495a40fc0c3216520763b793d090371bac09784fe901312bc2bd936689bf510c43a84de9007152423047cb876a0ec42be84af018a11da3d6c0c521a91e962e585dd0de21bd43cec57726911ce6344825c8e674afc0cd470da136278237ec3b1076e15e4a8646f78afa03140b9465d86fa1972366c3b1076e52a2364c37502e51a4e2bf80ff02e519e6188924c8ce3070c15f46618af64fda32ec34f28ea51e216ac27705fe1c0c16a461b8eda05742bf90a68c2b42a484e46098be624222fbd03508d23c822f9c5770369178e1c582ec8bb312749a845678ca21a9226cc947015e246a23ac89b07790e9e1b9877e800b001485383330f0a057414bc909036b07444ba419f81e614e42de400588ea0ec47178001066a1db43b783430ba600bc00e85dd000a133426c82971b3a04c409a82bb033e1c742a18e9d036a1afc54386ff14d506d63b785dd0ba61c7474e83b31c9600bc0128a650a2a36e40c6814c833f00046e983b31c960ec471785d3004a1ca418987571d0607842b385f6808f0df46a3400588ea18240028a550ede296c2e985dd149a1c747d940058c120ec471780011ba6011c2f983b31c960cd43b783430ba600bc01285dd076e13fc0cf8289057604ac1d383f5000a1c74423884d10a23a748a588d30f5a1aa444f81b50d9a36e42f1815105c2111c6fa81e91a490e9e3b685bd0766392c1d88025003a026c50e419f833e1dbc5088a0d0ba6177438e8fb31415067e0008dd3033e0ec471785f30766392c3b785d90ba60e9c01780250bba0a4c707861507ea001438e8847220a3a7434a914b0c2e1aa444f888d1b72054417082c51bea01c40e9823d0cf21a5c74946158eda185451d86c114711826304853d128218561d98e4b076238bc1fb8d23143918260008dd3066a0d0c2e98025052e281415d83130eae3a0c4e281e10acf07ac6fa42978002374c017801d05120a5c09a8d9c88eb0ec471783b709ee11d473b4557876a0edc74b8e990ad511b6337846c8aab226c26ad0992655123e1cb92f888570c5c1d24429a246168a0d9c1b31131028e0ca80a3033224ea051c607085212c424785990b6e15b49df863f0856194423084d5014625d2247c39f0c0e0ec4214842b0ca2172c2ee848f0a260df42b385550aae15c42b6856f0dde4efc26a81d114fe273452c8a47061a312c6cf831f13d6428419044d58bba172c37783b12a4e264c821907709aa3dda2b3c37d0852181c21586510ace266c4c1830d0c1223fc3db83a106aa0d444ce9327130d182621584290c0e19444cd837d261626522b3c4290c0e0df4215865103a20d4c2b38a7f139a0c341d0883b11e64c2c53545678852181c21586510b9600bc00e85dd21b61df41b786f5025e159a289c9a113a20744543932704d227b2247c607085212c421586510bb2174c24785710a2616dc34b85830c120d4c4be8025005603b430a89b113f219f406d8f508c2b0df430a88ff0f6e0e8418689148c2b4c2c3c6867d13e5123e24786099306099c4c4448f83a2273413389fc8853118401283b507620edc30a876d0ae2144c30d848f0bea157c0e0856b0b0610a40ca894126ba03ec872897d1222255c3b48909129e24ac25e815b28861fac6a089468853009430a85710852157e2af86090b6d186e30d842a8a2715c43b683b5076e144a214c76d085118fe2b886378b3216da31ac15d0ae6070230dc5cb0ba6195230ac46114f6028c0ca899888570ec41d9860708561122304c0ff0011181e23089408b7b28ec0e8898e8a27057c28945b9a17634da2d9c1d11459158e1c6915288c311842b1456787620edc89a456387620ecc02545138b3615aa230c10108c1134e1138f2289a31d3495f44cfa9fe101c20e8413205512e61fc84051db9123e36e83b1076e5282240c4d9052e281223ac4d3129d11861d883b3007d110e2088ee488530ed41db84288873162c1c09518886f1a244d9913b13f907460e8809501e703cc1d983b5076e10dc0e785ad0b620fdc7238e4b0ad510de07983b3087210dc73983f91c8d10e607983b31cee0fe4725443787660ed41d883b7009610a62d985af0ad503ce1d983b101e6126402582dd876216b42d88e2f1c56429a116c415276902560e883f5004a007404d82dd03a2025411642d988160fe4770422d9de20ecc11683f71dd108b61d88ede812b0b740e883b307622574116889b012a16ac2078403205902562098094845b0ec43f182d9076209cc116903485bb0b744ae4421a17e) (ReplayFast.packedGroup 6 0x70c7e5802b019e09bc790407584a201d20e7c19904e225720e6c7af0ef5065e200841b1dad06364368a1915061c245324005865225740e68197039e0634194895d039a15cc0ae8557214e143c3ba80a30b960ecc2ee83b1000a38bc7258e6507ee16cc511418d865225740e6818d0902155c2878775065225740e685730c6a028c2e585dd01e628f400285b38a7214fc377448186fa143c2ab832912ba07342b98673000a1adc9c088e711e612022abc32912ba16b4051450f92ea0ca44ae81cd014616b430d4005800a155a0e6c9651166073216ec1fb03ca07f476241cd839a0ca444b41cf8652257425b8964839b07344c6832912ba25940e7868913e206444d5913b0fde1f8c4549327145a494c28741cf839a0b744d58a2f065225744c68159144a073c45493270b65073e1c485970ed219cc3f087eb212a23cc0bc878f08aa15342888a2a839b0ca44ae80a3039a073a16ec329032225720e6c1cd05b9144e000823085bb0ca44ae8191014619cc16e851306fa120447b87e30be611944a345f3aa0a2422240d3450f1a163c4d741cd8be60ca44ae93270902232c46480a308c63a2c0e648cb9322074452348c981460ec471581cc909f3e8c0f78eb48f1307f480e45f38652257400e802b019e143e42780a289030ca44ae81cf01450ca619487890a1e19cc24043298be61e242878589065216a2462c49d093e28c23c4c5f304e1143e4b2812912f90ca63b486731132226c47990e10f1a1e24194837d144a28ac22a850f092119e61b186788903229c1c48480918308a478948bb9fb207c47d648b58b121e222f9c5f312ca22ce4048296913f3b7c44f8ee89163486c9a243b5876a0ec4a7a47498e921e520e0c57103820ccc86d48ad9baa251a454c98d13b63754512489f87f63bea44bc19912b917de2fb895c9103030c0b941c18ae2070243ac2a10749213e2cc876f004a0024427486d94321c043818a6e909f16c4853484d8dd62202422c35d045605aa415ca8703a2268240fc5890b1626da40ec001068e0cd4119481b8af23352408c9331256255c17d834f212e38fa2fbc12912c917ce1da83b1018a15f423e45bd86c610aa148c2911fa911861c081451a9510de1b8881e838b26240e889fc8367102476c412982520ecc1d881b30be6071423085bd101210dc2fb898e838b17cc09485a1076600bc01283b10a82194425a844d038a16741ce94a501ea061a0e2c5a1038a06cc399c39f033517ce09481c503660e7c2d088030b7a17cc3a387328b7b0ecc1d88461086e16f22f9c1b30252200c29e85bd1212147c0e283b1076e161c24f85a511361f8c84481170be613fa401c02f003a0ec41db85770dba206a2fbd529146a28cc5188585093a169444d87e3288634f44ff41b38f9606cc30d85f7031224422fbc58b0bed1e960d88642836716742c187cb038a06cc35b8dc10bee244237ec3e3092117de0e28947093a25d4a6285a901a2036c44d892321321a249928893123506ce3e589470b0612740d985a8886f194425a84488367226c84c938104be25d2094c1b304be04a2137c227123504a60d987cb128e07140d9815d0ede200c0948579214e160c24e85a904de22642fb90950d122112137c49d0ede05748538583038a10dc2d441298ede06cc0ae8129214e160c0e2849d08aa16a4137843791321bf43d29095086d09be53f8a55136229943b3815b097a148492541298a9e161c9a781b3093a09bc2d481291089200e0c481b28fff0fd4401473987361ce23d2c15d103a12742c381c50b52226484a86fd1366531489d80d113fa4c944f5826913991bf62c3849d0b52226c84c845507620edc3b383551a6e4e043bd877911261adc35c86690dfa26b44d4812b09fd1bf62c385a911461edc1638899212a20e40ad837b298a05e489d89e1106a0354186810904da20644098811065517de24e858714fe26c4a6285a901a2036c44d89f92132224c99289e684df15e424e8587038a16a444d909912ea34dc4a741f5a2620e820f9c49d0b5106ce14b81c5073e16840cd815f103a15dc9df880903e612d41d8826f133626444c9858708aa07d424e85a71ee2398c72f81b3206909be2bb85f70fc6226c13781f5077909be137908a8bef07141a9816b128e02a41d8849d0bee419a0f9c9410b4211843048548838b07140f984b50b42151c3034481831e24420f9c1f312750c7609586fc83e707140f985d3004a0e440808193063a118424080f9109e077c48a8ec10d321d2c3c94481805e00741d883b7062e1d543a7812f10d90c760e281ff896a25020f9c1c5096a16842a08606838b24ec24087a503e6174c2e58025003a07fc18a831703c207147e5831d0eae3fbc48a431d803a172c0e285d3004a0784230831d01362704a948eba83ff24ec24087a503e616842e58025003a4f041b28363038e3f2c48a80490ca2150404d952903fd120649d81930f4a4efc0f987ff2a86063c43a89110902213433986891055120641794b1090121d63d285a10a8521164d8913b13f11ffe3d285a10a861e942e585dd0dde24ec0c993bf03e612040c787fe8903172c00e83b1105e07141618fcb205e3dbc240905c8fff24ec0c98845004a00ac426868901da21d23d2c93b0f4a1ffc43dc363062e4f023ffc93b0f4a00bc1c8949b032600741d883b7025e)))) (q (q (ReplayFast.packedGroup 6 0x42544798873077616dc31f858312f205e40bd895307e6142c2868f6b09161e3a1ddc5710eda176c01485af247612b425986b708b6250c49e856b077612ec27044e3823a15c42ea80230332510c49b87e10fca0dec84a887309c616dc7b7858302f60fcc2448f6c89c748ec25684b30d6e250c271893c92830644486493b894a16da258c4b10b6d24ce2b88d6d09564c82495c92705f624da491c01b005a06b40d382bb05721b94098491b82ba1db41ba90b4922b17540d485df035a0bb417983970e3924464f289d70d8227a2484c969124e1b044b849038b324d3a47ac2fb2945154e2a987970a9e156c86d83310ccd154e196833921b6154c33348e989b2445a14ec2fb05392396344879891b7127456948d98b424a9c5b348d58f82226a16cc4cf2a6a0b64469c4b91dad233e12e941301d1232e24089b8919314949e648ab915605e2462c767104522ce10c928091531c4c3469540911f19cc9b74885a6161fa440f47af8b121ebc99541e78b32079a30ac3530c2a207a436c7e321324edc85190ae89bf047426f484d8c3e1acc14b481b99ca1d348b64813880a1cc48d891be9023173c189827b0ba217141db480990ae11e2401c857284d200638a8d708fff01fc87d47d580be00d404547cb88f2368c7e5470f8a7e19443ac46e182f61b569db87d51ba10b2680d907905923fda368c4bd0b0a1462366c58b29b61692349c723247e1c72049c40301250016002916a8c6b0014761461b800a4ce2304c00523e9181e00292868bef001436845f3800a50022f0c005280917760028fd08ba7001437040e9800a03a22e5c00521c516ce00292228a1f001469844f9800a4df226cc0051e690efe002870e876f001471143b3800a38121d8c0051c3d0cf600293648247001409140b7800a02da19dc00522dd0c7600291648587001436a4297800a1782018c0050061018e01d83fd00c509be1898884839b16240e641db911e0bc40ed4251821648320e8c2fb287d073e311939082c700141c9821104f642849518163068a334c01894cf28b5071602d885724ca49520e0c1fd044e200205ec005017253b205ac005017a02d20dacacf15ba0c24565419f95aa450c56c418d9f4e2d1a0c2c03b077e023a0c1c019232d04a658f8c0d164103ce8bb90932275025617c944e80f7204c418402f86a60b1a015c6ff265d009641d89e0803b3594898881e800b00ac002826f004a06440c4801d005e039c1cc90ed0252025403d8803145901ee012819112ba0624137801d0b0e01ec28f802f01ce00141cc90ed0252169c44d87e301e60ec41db9089022e13fc36e81b4825300ac4c6898704d2260a017c07b0a3e00940c8895d0b0e4d84017407b80f60072017c025031209bc00e85b31006071200ec025032225742d985870586169c44c886d000a0094079815f02521db48538185030643b413781910b6606044ae85870312172c1d9802f003a0ec41db889b11461f8c3db818d0dd604bc14b84f90a8e067c19d84a904b603ec9dd844c833f00ac45481cf109a0df41a783a0831b228c3db889b0fc62264479800521da174c2ee871d0056202445481cf04ba0df4997833f031a0bc417c83a1103e0d444c340f3804a09bc0c486088147039c1cc90ec804b009405186350bed028e012826f0056066c05181c1033d0096488826f0056001401284d90a3e03cc4ae819b0b3e05742bc90a703a20cf41a380d101b609744f940f38a7203cc51a402589b209bc012895d0a7203cc4a040258b22136428f802f004a0534137802b0b42066c2cf815d0af2186c85385f3063a14f44b287cb118a169c44c88f3119225f4128850f21ee20422f9c5d30766177438e8e4b1b72145474e44d984de00ac2e585dd0146066c2cf86cd1036186c09586f100f7259403d860684df259413784b5128204a41378965096a22cc3ff869312ba161c24c85f30b4a232426c89088d2704a4137802f003a0dd49bf81350d2515ce18992d4825322cc4ae89650252161c13784af093212d42f985a5113223cc07f80f90ae6094400290b3065a43b22b9c95d0b0e17cc28744d986a6259440488b312ba04a444c889b11e61f8c2b9816b1256094405484d906de42ca464c02b127509be13789649167259400280a30b6a1a82456c39925b5225e9ac824b1f4920ae2cc8790838b0714415407b896a01ea40fc35305bd16ce002913e852f00ac49d896d061224aa135c3970f2d07168bb81c483ff0e2c2d9402b805625920f1c0c3046100ae0ff819912ba0014012801d0d4e211c04d881f118a00942e9802b06ca51bc14b81e3043a0e7c00283b31de241248348ff303de09aa40fc1ff03322574094818f103e0a5c24c85a9113221b64798250908f12d48cd42dda70a0b741038fd8852f00ac1b2946f000a174c1c68211239507fe0c98297033200149a486a10aee1ffc0ff402b908e06644ae802b12ca161c257849910da169444d87e3115a246a436c02b12ca12d42f9c51f0c0d16ce188927e8ae7510c4a745578aae3edc1018ebc8aaf07e40fd8ed08a1f251c48d935112e9120647281f903fa07947f243b58ca21d82194c7790a524c0a138c3910f2509464be917712450746a7d8a6e805700ac128890903a225d42bd9367005509be00286a084a30ed401541cf934229246ea89ec8057073c0c9801d0b96) (q (ReplayFast.packedGroup 6 0x2322015c58900551d1e0af93888973101c25c422d881a08b2173c33705cd080600082008e67000468646f1800249620d6c1ad10991ad61b293c284a30e6c472405180a2094211fc339047d0a661ae8298876f0e4c1db42d385f60b4a2f0c359288916ce1c985e08ad7163c41b4563869e4dca27cc31309f10a4e64592ac84970c54847423f868e16ca0fac2830d6906ae91280cd23ce06a69548234833b084472b412f83ea169a00dc91700360d94a81402384963d441238ffc803704bc48b81ab034e540c11a908d069a0dcc1b88937124e02a4482801b06f24b1c4b88159015206a40d387671ba21f843f588f1244e0a341498831047e09040788f2c8037008c48281a713f627d40ce8dd113de1fac00d88f10ef227da118c76d292104be0978917035206ac0d3893706ca08c42b1412f922e06ac0d381e3120a0d4c4608913025e2432118c0f1046106761a9856a825f069c0d581e3035206b41bd86f10ede04bc1cd899704ae1654068817b212a067441d8a7907420dcc0f681f91b760d2a378c6f1034e1ccc4cf89e105b220f4a578a8483c70dc40f147338352069c18081ed03f20c1c50f8dbd1b76428450746f18352069c37081ed03f23eb2370c96d13c1176e6c389d48bab02a496345cd83ca07f47fd412f835206ac09742d986e6384212cc52126ad04be1cd8258805b1b1435e85c28037006c01187328037249c16c890506a6006c0168395025e4e342e685d50df625e41be947d2a2117560d481ad05de0be440f89788b9b20f442087e3213220e46e88953015216146a985a90a3e149c24c9387127a511c4a143bb8a4e354a179c8f32a210b664828971124e52044a5419da95e1fba011c97105b224140c8802d004605341a9819d12d224044a9890d06f616441dd82f313c253244558289107620f409f8143212a1f8c37043bb92d20be41818915125d0bce1a982f311e2242485742f386a61edc4f0890c85b3258417985990776006c01681a70de20cb43ca82d90a7604c42ed42d9804617541f984b70b32173400d802d034e16dc2b6917902621d1c15f874d22560b623a3c7450d491bc625b83bb0b3217542e6801b004600b40d681a712461bc42db856d22f204c4160875322560fcc16cc09b05b224f2378c923003600b40d681a70a761d5462a45df85821d5415c45db8e9e1d1c15f44e3897a137a179c5db07760bcc17c892306d6245c134891285e7176c1dd85d50352008c01685df035a0bcc393831312460cb4176819102990bce2ed83bb05e624141a989530322138c4bc83a1107623cc37842f383520c4c17945db920a25f44b485df0baa1c740d4888505f20bce2ed82f2910b25e41be8985110a299a4c2c97906fa177c2ea871d06a606a40d681a71306250430a86b70d82045c50382c1065a0644a53498386fa22124c0c7b7103d25f6482897d14da287c540802f1076425471f8191136925f61be8981103e20ec479897d26164bb450a498192d20c0c18689be92fb29846bb8a1a92eb16646b6496d90764254479892a92cb0bec4aec3551e6242ba46fc6bf0a4a237a386c35506121c343bc4957a702253e868953a928f14a49ab4941a7be0e82464c145119124ae4ea941d2689247e3f08dd4923715ec3be49118a5e169a465c499020509663448258918306a40d58399109d1d962c4878c8e3f1d3c95f46f19aee24ba364c4ab0d49178e1be921728f1157e2bf86c88a6b4f8440f402980520e34489891f04c6245a121c8f31062090c3c6442b8cfa036c0be424b8496092479f43a38ce61a8210fc4a7221900a6014821f07461db448483a30b9a177c014876d043e1bc474c421f8052087c29a89b8843f00a41d1842b062a14d43b2876d0ede069c4de89cb139e26fc1ad8277070633bc6e9821f045220c49f9442b80520cd41d243a380520cd42158029066a0e9401483a3005214d60d481a71bea07946e943a3862227244df85df0ede175438f89cf0e023a72014c01b0356008c0d6802907460da448d834b001204e406743a38a6a178c0d58023035a0e8c46045358bc624ac2af89e311960d8c4f485cd0bbe250437889110a6925063288940919706a40d388ca8a6b0d8c4eb8367130a069c07590231fbe045c29a49418036008c04d492b8356008c0d688c198a60d2a2afc5e30abe03ec0d3822b1181178e2f181a9035606b40d3834b19fa244a2afce8b0abe42d2427c0e704ad16be7db82271e29157e1b181a90036008c0d389130746120449385e3031e040407a809b086616bc17e855f125d16be2d781a71f963cbc2448fb08bc70d8c4898927074606a40d385af109e07b41018eb28bb706a4011802d035a05349f681508abf008c016814d0abd16be0d889168ad70beca5794408abf06a40d685e289c70dec1be89b4877700b40ca819103320eec0118927120a24dc486835906f605344a9859109c62004497892b028a22aa271c937121a0dec4828971124e06a40d6897928fa4e8c6bf892f0df60bdc1c980f3123d13862b6853b0b6d0eee2ea85cd0036008c01683bb0a7614fc09a83dd21f2138449e8927032a16d4482811d0136138c2af8f6b081e3d922afc3fd08063d9a271cead1d560fdc75744e1877614ec4a543bb832a249c00d802d025e2504a3189051296138c2b880230abe04742ea8199288624dc3f087e506f6) (ReplayFast.packedGroup 6 0x24c618893da852b14ac0ac83af075a0a52490c5770ef9247e1a981450b2222aa3ccc3970e321e6248bc6810aa51cb639690ae920f0deca64488186e22202295c87f0a56241a42fc3c70952555423b452b90be14aa43cc52912a921be4a6852112a9217e43c885f0ece147c1d783ad02b6162c41a883b11ce247c046938110de0be435b896312d61d8c48b8651127d247e0c9893892332464531852f14952466294852114a52316328954889bb0ea41d784dc91130dd409c4879920e21e44b9825f120d17662c385d8910f0ddc097487990fe21e442f487f801a256a43ec3af075a056c2c5924a90f3162c43c40df81c6037c018487982b60eb41d787672495217e0c4890e8a57097c4b94517929e1de224bc3af075652d48698d5285af072c16b400d83320032235d34509162752006c00d1271107e22b8296852b469c9db400d801a24fc0c8890f083e0a542958954883f258c20f897b120625542ca83af07560eb4490913b01b61fcc3f887b32196125c28b86730df620aa20fc37b052a11ac4aa429592d6107c4a2856f095a217c28f8637052a25ea42fc3af07560644487829512f6200449889550f07164443f45198f06146214ac195120e064448789630b2e1da420f8945095a05641d783ad01e6248442f8973106620d447788410fc20a5440f485fa8e248ec42ec6a10d9e0eca14ac8bd276e3744913822b052a02a448c926512511c3e02a88428d8714346bf43db87d643ec2e2801507b5107e4b18191083e16649a788870e1e243c490849b0d8511ae2958878883f258c0c8897b001a24fc24d859310fa217c42e83a9075a11ac0548195096e107c0ac815b12fd107e3b483af075a20cc41188fd0fde243c4ea80d107520eac9a286730d3e040c3198089083d21f63b483af075a21f43b483af075a164c0ca883502b225fa443c37906f6269a43ec15b0b2e20d2387c00d127d1b0e06d870e801b064400644df8d86137a43cc3af0756163c37f887d261518fe1e381e7130d12ce054944683cf1adc71d400d921e00344cb81e7096618fa387c3ab075a165487a817a83cf079c4bd4537a10a0a5a0f3c997001a079c4a2876902b60ebc1d68597106a1f844b1813912660d34054816b10f1079e00685970ed2056c1d783ad10f24c9c41a891f123102361aa89e0801b16544b981e70ece056c006808d133e0dec0bc89a110de25aa006c97303ce267c4bd800d133a25aa006c99f0e1e0fd42d087290a6e222444387c5116e0032046c9890fdd00364b1872907ea0ea400680070b7e16ec1d586510c7240fc8278427011a3bea387c37b06aa1d9c0ad83af075a1654462883511ee1fbc47381791a6e25ac4d0897b265e42bc4b186fb0d6e1c3a4d0c801126205144aa493b8ade24ea4cfc199127126763b3815b075e0eb441a882311ce23dc9c0872d1afd21be1aa876702b60ebc1d688351076239c4f0873b8e764e020f3c95503ce25cc3b38591132e056c1d783ab075a153443788330fee432c4778e3f0a2e24c437d89630ca21c3c3b086b7062a4e0449c41e783ce25aa4ccc3af075621fe0a2851910fe1fdc71f41e783ce25ca43cc195120d079e0ad85910ece0ebc1d583ad104620cc41e887911de145c37d86ff12f6079c49c835506f655124cbc51f0a7e14e44aa896b129a20dc498859102b60ebc1d589990a2e265c43c499b86ea4c5a4ccc6fb0dfe35c44bd4997875a0ebc46289730ae221c41d484db0d6e1b0ca178928932b1fbc89d413582de526409a40e981d2061a117d0d502560db4a07822f0571264e4c9903f07fa413a4c9c415081240b244ac8950369264684a88f30bb5263e1089184931b084439c898b81e208da4c4c3ad075e208a4c3c57501d6489c08b88ef273a3f324c2c651094e114a17fc30305fe2c5a4becb2505f62d2a4bccc89191e332c3638cde8413179c104473586fa0d543fc83a10e6a1cec974951092e3243417a45098a1a14247c1496d9fee0b3c7cb4969842e029a4b0c27b29c5254e1808b3e9297039c12d49439f063e242848f8491832c6454b811d16a5006e00d88c09213006c48448e9803623a2408c01b1021058e00d8162816b006c05a40bd803602f231ac01b0c69181e00d86068bef006c2fb45f3803617ca2d9c01b0b65177600d85dc8ba7006c2e940e9803603a2287c01b0a1d13e600d84f889b3006c26c43bf80360efa1dbc01b076d0ece00d83b28763006c1d847fd80361ff219ec01b0679048e00d8122816f006c05b42c380360b0a14bc01b052d00c600d803080db01b48e4493d96562b9c1328afe926f087c2b0941a922707ec763402983de3afa00dc01b127a00a200dc937122609a400d493d843a006a0f5d04f03d63faa0f4c1cb1f01049e0938fe91f7607a476a44b18ada12c2497d3032655249e1b5923e86774ba4a9e41df873208c20eed31503ba1e420d3c1a70062085c19d926703bd1e6e08280670f35233630188cc92471c4414182f0922f1d740018762922b17e43be44b18a7212c2486c019002a0542484c161016e0d12482c37d0b125222480c6b7284d239611a88c9a86e11e2024c0491f9523061c9821104ae07543b68373110a02dc0b09458910b0dcc859484d861204ba0d4c1a924490f1625783c48413082495242d3869e0b4a2d9c3130b65087e2ba821e8da3148436848378702))) (q (ReplayFast.packedGroup 6 0x12562c3849490eb20741b28874939b0854119477fa1b61dfc2bb935e93972a2c56f92eb15a927262a791b8938f4a846944059955a35fc5894039807201620b0d457046d04360b0810c8e9b1d3435249c59dee07bc7fb41ed83da3b1a4e1cff303de3bc24e0c35b06b22ed2208c41d08223b6214ecb3d16f20a74553444586c223dc22288fc937f11240278450937b0d544be49bb842a0a5a4dcc30d025d2676376899c9223191434f454b8a9624424dbc2f913c1077e10881de936b0fc4027804a9367226c45187b712a926c62f6800e837706ec3024239852e06e411c43df88a2112c2fd83de935f03443e142ff935e0bfc59549af85fe2ce41848b14935b49444d449ab891616a24bec37d11324b0c451420f849a028410742ff85fe25f24d4c27b05ed269e22c812293475154a1b844e93434b8c00242b18eb20ac43b042a580020a920d9d355045a06cc813499f967a0bec594499386f25322327c6490c9e0a5a074c39901d1227e4c9889e933b0f44ab341d1869e07424ccc587093a4cf24cbc6c10d8e2dd2489c9131f59263e26c8d3284e30efc342827093134b7c5994987a9a62dea4c2c3b30d41260648a86a492ff12941e38539089525ee5bf8309163d170e48c85c292e7044412b496b86e6263c1d345538d12154c9a7854f28d6051a3eec6db077d051e1df95408027051c3ee801292c74f84017495b99b24bdc64a495586aa4c644f0494d9136228c98c8980928b0d640b546138eba184c3b1493f89564bfa3d3c7a7111924e62d490d1112524ce3f1951e91171fb489d420f841e222a494c59328291e6e1be8377192d001e003879a805b001c01646d5800e1b5248cc00728b9004e00380128f57001c3d5400f800e003a445c00711152236003888c8b87001c2e147a7800e1e9a487c2130be5235e84a913a91a342541d548cf87860d9410890c928ae1a92065c39902be0dac1088e1524ca463440e80cb07664a8c46748838ade129429f863690ff1124315912a90fb0f1c29e898490f314f471d4871819a5122437cb55108314b45b7482b819a08d23edc3c70f6b151ca8a4693a31a1a4a3cfc63f296d079e0f390ae8e7709ec6bd470b8afe4d2230fc61f0d451b2e389882a85a31fbc3f8881510520b422ffc589093a115489d80db0cfa43ca088c1110b7517069648fa48b7f4bbc86889108b7702040a8454d87660972295c49d0cfa542226ec0db0f85136e41d889911ce0e8439d85a6892f224c86881f287af0e1489d87ef212a0ed6147947a859b0e243b4815b212a23cc1668830875f0d5497087e9058d0eb640e90a087571f84473884511790c961c492c71ad25412075c0070d82019c85680eb11de041408d87b5028e37443cf87da86471fbc47b8d7f28521bec09d81fe852b0f2c9ae400d8aea02f41e98fcc800f001c43c800c80ff18ac03f400d801a25aa003c87f0b0e0c8c003852b10fe05641d783ab075a492c89f92bf1c92189403f400d86460a54006887f07ae136c37d83b5064a289c24b8a28876b21fc5098497142d0c962958353076a136c37d8295064a21fca1f82fb09ba125c5018d3d14ad125e290849689bb0ed45348d3d14110ed614a887f0b0e14ac3b383b489b74afc00343d7a71a001a1dac87f02b20ebc1d6886f24950a5614a946312e50ea63f0889911ce37449c385a8852b14ac1b0876710fe05641d783ad12aa16149258835052a147c29387e11132239c08b893f1ba216a40548499270e511c4a243258a5621fc0ac83af075a20ec1d49463108220e419243a992e61d9c2c38834864b21fc4378d5312a9001e003890e801b001c0c7890e800f21fc003800d075221f2006c32500190ea63b38972864b0c943b383b4864b14ac0ac83ad075e21fc2c5883311de0ea419286b7244e0ed60038972875321fc2c58007022e0a544b943258a56001c1da852b10fe162c1d683af02b215343f5816b0152147ca8a8989113616a424c883311de001c8898325117a07cc52243258a5621fc2c583ad075e05642a687eb02d6262444d85a908ce2512191c32312f500461b9883f07ae17fc3bf400d90de21fa003c87f000e00344374007800e0036441817512d614ac0b2800d2936066a003c52b10fe21f4192858b0b4e226c3f1909d10e2226443b88830eea0c8c2e083af0b7e0eac26e8999296a1c2c46b87d311a2001ca21894c800f17041d48011000e0ebc2dd811f0d96136a26ec4dd1a7a298a441c87f0e52220c48c887d001a150c73a488382ea14ac43f8165001a21e443e8883033521e643c887e910715dc1d488831c5a13b473a4323927214ac4ad8323293625fc1dac36112e50c8e1d783ad10fe14ac9b588f70b120c8c3c586fb12b624e43b481592496147c49987eb129a510c2968929127e0c5c1da8962864714ac43f83af075a1da40ac858924960c8c437897f8a5621fc49987eb02d602a484e811712b624e42c483af075a4dac44d85a909321da40ac924b0a3e20cc477949b12e6489c9c386b7263a25124adc52b10fe0ebc1d6936b113625aca9d8954927324e443f85890a560ebc1d6936b113616a424c88f706fa1e3433986a112c5253e32686a4858715dc161877c926714ac43f8159075e0eb43b485890a9901fe1f9912900fe19fa439c5f70eb6192ca29829689bb292c504852b288604743f2887309b9) (q (ReplayFast.packedGroup 6 0x30c86a8b7124ba532261fcb47187309945854c3785aa20dc59086eb16e108c64b9823082c7058c5c24a6186e6002a0b1c19902c6298252fca5f15e930d60c88a88985f0c2457b4013a85227546bf810501ae1c040094c2783222b02612c0f31601258e3808962984740c482c84131dd9307e1908a57063d305e3ff8c169837227c56848d3aa02133c4694c19952a2d0c08e8b16982f189c8d5825a94b329645ca4c1388a618842254a019602280458741b5836a22548c3830b1695304600a80ec82c74c9c0b14c0f8842064c54f4163970a06640b14c0995f610845534bf995ce072c5634bbda2762c3248fc1951529058e5c78b8502c62d9a31ac1050da9058e31a8b49123e058c54245d58d820c244a04163977a20040ca8bf906f61dbc5c68aa10e1a2c8c8508163068a0be42ea491f9692247c5424bbd95ea10840ca8aa0923f2cdc0ca8aa116fa2ef448f4c0383222ab25ffc30115512ff671f8a9c8c6b18d40ca8b848c6b18d45c84bfb83222b0a4aac191156518d631a8b67170a2554542c191157d25565c78aa108422bd45a4895516462a145fccbf1161925565fc8b0d12aa264441d495586fa51f49a289550fde54725fcd0f710762b6c5fac30701192fc61338ada950b43dc41d8adb069202341868b8c8c6b18d40c88b848c6b18d455f4a7b970226664cc8b968c6b2cdc31a8b9093334e8c59d4635a7462df2052d2bf014a1c8a125d18f0d0a1a24424929504950f9e48b8635045f17141f340b5a1aa03c412d81d5045e02d41708f3a8f4f266426c43e78d0a23a21f2c3e507ce1e9a53ac27b03720dac53d4a2d91361e463f188448e77085c01846b386261cea1a5c91726520e9c36d87dd0a9e1e4210dd13f0d0a1a0495f83a70c120b0c3568a2d0de9029689f86811a9e4afc1ce815f0ede1ab435983a70696086c0528a84931f09ec1cb8715231e4a141898d330d021a14439854114e9245648b8689269e263c2a789150d392fbe9a7854f21b505fe0bf8102921f0dac0af8395062609ec991942b05764bcc97182a50762243a5f3c7f511fa501a5f2c6e528bd2ede9f884d8976b19cc502849084a31674128868901ce252c175867e975b0e744b9867e8b770e740af876f04224a8c07390a10cfe16ec12b47918d9e1e445d2c685052d28b630085f9145929e653c84909737143c32586a501fe455a5b7c689231e4cda543c68901452a168a3867e95074bcc26c4a0587ce0f945024a818b0e125a53fc1fb1fa91bb60dc86ec8c130e9c48b92bf227e189419e41578ede0e6c951821106d61ce498980e1121202dc0ab860894fb0e9c9a48917067a153c342912c89bb127426e498d86ca263253dd0990fc64792376c76f06d63944109839704f6057c97989ad05821b64376800509b21a1487849ad825a04942f980df0cfd06e63b7836b1ca2084c1cb827b02be4bcc0dc81b709b217cc87889ad0cfd144e1b582110a261d1a53cc3e707ca12fc502490f921e386a53bc097020529d63b082f105de191494a4a71896a151a526c6ff2735291618895208e6b0eac1aa92c5059a088c45e472d95da15e61348ad2869313e41a48a4482e70d541be85890ff21cd426d883d11e6426439695108247085c198857902e62934072812294df159c5a840eba15a239c84a942901d62752536c4bb106929ae5558a6984d22aa2533c4370335299657b8dd51545298e17c944f15cd298657a8b4914bf09a456d4a5d92fa2cda52dcaf51baa2a8252cc30d15c1295e1c9916694ab12d434393ca83b3076412d41e38422078a529c8e7112529460ae8375072609ec8b0857f03ae18d2527c3a3282929361c9825b26d207540914a4b9ab20a940f14a4981862212523c31324d92916189816294870d541a98b9a940f281c5db4a41a98e1fba51fc36927860e3410883a7278e461251ec01b01e222121d4c36107510f361e684fc9477521ca1e492f8a5a24ba299c5330b4528e68488dd0946f1274aa84a3586be16fa519c67d093e229a518c58710ca07ca517cac311262aaa516c235145703fc3524a298dda04b4a0b4a2795ea224c5c74a258b562264511c8f322ed28865d68dd5188d287e1c38aac943b226450dc58703e51f7e3ef8b5b0a5e2d4a48fc381123d217e2ba885e892b1d9c6a042b3893a1252152c2b3054909c62e78270912b0e7c44a422f867e08ba4e0c34f138125ae69e896a90230e4c408494186a62502455c37b1155058e1b58162810b106c0424a19893e2d4250bc0db1abd28561aa812e93e327c45824a1386f20df463e4a1186a604ba507c49d093e3272506c89315d1282e24e8b4094132a9c6ea8afa940f37546274a059ba222f405680ab0cd219b43d34a0381864352500c30d159127fe1338aa893fb099455549fb8b4227da4fcc36b063e24ca4fbc25f033513761c284dc93eb099457c49f384ca2bd24f8c26715a527be5718a8f08422c424f6c2f9126527ae2c381f311361f8c4f4cae31baa2a3a4f3c26515f527961338ae093330dbc9de4567896a159a214cd3721a226620e3c42922ed015e0e3805700a6157a143c28727f5278e1b085be93bf3fdc0f28fd483db07b47f481ef1da907b610181ec93b710f423c49d98bee1d7a40ec20703de3fea150c81d0541275e10381fb1fb1274e778904920c2081c95b49d18d020a5a4e7c9cb15b9) (ReplayFast.packedGroup 6 0x53244a092c707421ae4056883d046e1f8c4fc820b21120b14083427984f22c3c1338adc84f34c9c0ca891f06f6303c13c80a92a0a4b1c3f088d7140109e6386834514022bf404682790f5327e441e43458e1a0d5460b827913f220f41638267159909e68ab836b068a0b1413d827914b235c41cb8a8284f31c341aa876706f6056ca648941258e023435c80ad107a08dc3f1820b2112041e40a810704f21ea408f4c1784ce2b2a607ca8f1473099c545491f962223d61338ade80270df496380ad0156207c30a883b212a23cc9d080128beb13646b844bf8142058c25f85f50e5a2d021d1c3a3268917d62fa8ae911ea2d34210891e91eb240c5a781911566165c0ad876911ea065454a8dd5168a1faca31925b168523d60c88ab312062d3c25b8b4b032a2a546ea87e111e62d142cb83890dfe0e8c3c745f58322240c47a8afb155617d457c8a3915ee12dc2b38af115d60f8c24d90491493305c1f54a3986fa2b1c186808d107623cc9858af08beb23d40ca8a8d147217d45728af11492518c5774a4992062bec0c88aab0b2e056c3b484bd28861fac6a04a398ae2240c57d8af715e2197486e8ae491eb065451c88f5149210845304a498322292247ac1951472064447a8a690ed2165c5308dd50fd609a40ad946315ae496c56a48f5947223d45b2c26915b923d62b890dd11e929861348a8a91eb0df40c88a611baa367c3f0830911e92986548865d153929261be8aa5158637540578d9f064a1f8417c944f167528e6481899184d22b824aed485158123d617c82ff289e2aba365c6850d951fce1318ace897f02840c880a1032a1fcc24984bf16021fee5718269159112fe25f87a384ca1e8a3f9cb4115da099458247a384ce2b1a3bbc26515191c1e4c887e08e03099457b44bf95d22a5414cc2991ba9124e55982d395560994556412b95e2099458440a182c6028409582d3147e2e240c9818f153e2af44c6944d17150b4e050818f16162af45b282d317120284095836509262c8425f8b87032616f454f833922761fbc3f18a38897f2af459084bf166a25643838b8b263e1c0447b88fd1bce1f8c84c87f501ae50a409e8193153e1c2e97586d48e0f2af425f8b3506ca4f0417c8ad92276072c3f88829166a2dec6669472897f0d941888193105e2a7c5c589330645124e5858abd070a0d94249949f03262a7c55e8b3504ee0d6c0ad876716f638fc3f787e3102a2514105909089272e1c360815b0ece25640c98b7b153e164422a913b01b61fbc3f987e32132208c3d989450eee12fc26080ad0156119c336866907ca124a169cb0b0142058c095818f157a1c1c5908a7d1a7a19e45c58b8705a62cd2383c79d16e21c2c54f94430533235c3f0412b81422d94579812b05322c8438383c3170e063c33c8abd14c22cd214cc0a116ca0a643838af2853302840c7812b0142058c1b493c315e62af43d1946f0aa62cd45c58c9b04ee1da40c9949b16e20be414c8a9e8f4702845798b65170e064c54f8dd50fca209c56c954b26921adc2bb9461268504ae0958af28e0f303c5c442d38e021fea095cb0b04c62b62050cb6502c62d1c4ae8a49187e2cd4095896b16de08445c48b8b01422af40af83990b260b4c59086e19c2a0dac8c683b301450b4e0508abd06aa0bec62840a186aa08744ac92c5292e4e0433480a11642499405480c3064a2a7a050c355047a0bec0e886e11076072484a82cd05a6275405087070f4600b2095cc3f166a29244ae8b4716ca058c579812b11ea2c8469e8b890842311a47ac8f51712224c84d81d091eb09dc17d8d4f17161da41bb818911ea2a7a095caf3187e2cd44ae8b4716ca2af40958b8b18a62e246278d3d1641314e1a8952a989f30fc5a38af3157a04ac5c5895d189e097c54f4c4f966a09dc17d876906ee23d614c946316e104ae0ad8c3f166a29244ae8b4716ca058c344839b0aa64d3c3c98b7b171215642a785830df638fc3b3845511ea1fbc59087e32132208c6ea8dc7097a2a7c35b8b7102563584423874f29e530fe524895d168e058c99a8b8b187e057c56c8c4f12d613e45c48b2106aa164c1838c51a82a19cc0514c4f95b209a45794c3f82c62574524933517160e4c5a38abd186e25ac1088b8906920d54590948715b220ec18389e0986f2bcc5a3826915b1299e12682cc94932c2c5a3826715b127dea46948492bb058c5b28b4712ba27dc5248b8906aa299c0518a870ce6313c5c54a4993ee25745c38b471492221454f80a92a0a1f843f19095107a30dc55e8d4f01ce2e2c00d927d103d30de5248a9f06a630dc1638b34986f006c48a80d113aa2e2a4fbcb4715e627dc5c4842111262a7c47887b703122af492e808c93ef2d1c579895d13ee353c5c5837d170e062454f8b7b1baa4f5c9854a61986e2dea4aecb87168e2c2c1bc8a61187e2bcc6288b8906aa25740c48c53153e2e2c2ea8b2106d619f48bb8593189750544f688f692bb2e1c5a38b3524fa312c4ae86c11641314e5c38b4706aa062454f85d5164229d41b5827b0dda06e441e8b7107424cb417c93a698a32d1c5308c3f15e6086c5c58189153e0d4c585867d189f164c92e9414988f062454f4a61968e2c2c1bc8b87157a30fc5798a6117121c346238b2098972e1c5a38355166a49f416394c9107a2dc44fc8a03153d311e0cd8b87168e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4b52112c71b0e32107a0d0c7670756068411292c6947312bc8c548b18712165c0ad87670f1a22c447b82231029287e13b81cb1c7e0514a0643b591ee23cc1da441f88f2444c1e8841e93e327c4208ca1f0822308a50fc40b082e106476e44059dda53842028ee093e354cc77549cb9dea41bc0fb8ff492df474ca914961802e3042490c099012e00c248fc979204506ae0d5819a903f02fc88441db83b60bb23eecf811f363e5c0f8819e8f27189414b476da53a1a5c1d3869d0d4212d48cc42e986e61db41ce859d257e1f7410a898b05d11c962f981868c0308d411b860106721c923c7c3c724c51a16009883f103d02961f3836f227e1a1405245db91ee1fbc2ed46cf86ae08343c7461f8af61df43678139065a51c448b83bf27aa0a5a161c91702720b0c19686850c3e1e4a484c0e126d1207e40f8c3690bb15ec257947110ba1df237ec917045e1bf2474c0bd06e921b66d18478904f14f442f481faa86004a3f2d1c10af61e9e33f80f101f211ea373ce5512420b0c373868d11d11e661b781388aff47ac3cc437588f211ec1e984590061051e1cd9471028e04e419783750bba22cc14b43758d9e449a0a3c5cf0d1a051a02bc3750afe4cec02b4797822e18523c7c67d0ad51bf648b82c287cf245c1f387a702a51b2e35b92068d8f0e6c994854f269a1e5434587dc8b730c24a5f45938fda38fa0d2c4bd0a4a137a0d1c1a3034a20c228dc58f0dfe146c86792ee897f0e2450f433b8d820d6c19d449b9512051454943af8e122ce20b6c11702d90eb61b0835f15190d261ad836115210bde1be85b926150b2e4f98b488507163422a849b0df908ce48b821b0fba4afa0dbd44d1525058e57f87091611028654987091539004e00981990141041e57b86ff15e100965c986ff1701004e0508163097e004c0128b4112062d3c25b81911566041c59586a10ce61e5c5a24107a64e2d344818b4f03222acc0ca8a95020e12dc08783890b2e056c3b38349162e115435086730d060ecc1d8828328a22d0ca21811d0fc2473447988350f1e14445a241079696041c595931f25ea23dc4fc8b16820f08441c98a3b271e2c5c0ea890907590096481810716da4c9c5b58191156e165c0128b69075e21b4597411595160c1c5484107820e12dc0c886cb022a00942c981b704662abc1a48bff156108ce0db8307155100960ca84b70b2e009411982f9035e09cc1b5893311ee1fbc9a2932f125650a44ea867305961a8c56681cf0406122c778427384e60c048804273959a0c1c58a41af95260c04545402586aa043c1c9802505f21a8433983b326de04ec49141158d96041c25b81950322240c5628ae1022a2b8459e830104e62b1208ac59506f6056c22a8aa706aa1d9c087839306922ca418386a10d060ecc1d8828328a22de409994430d8e04743f087e5239a20d4413813b09760a7c17b8115035e07543fac0b7046909ce1bd8195154e12dc0d0808d107a159c13946cb820e12dc0c88903264e2e5c56186cb16761a843398b810f2f2f9c71f46cba64e0654552835303222b0c4818b970692207c012d0f70049041e4819327096e06440ca86cb0fea1e5c5608a8915520c340834797a64e240c0c881950d961fd425b859710da1e5c48f8b3927462dfa48fc3af020e0c34566486d872643dc9c7883b03aa023448483ad11291fd65ca8ac5154e0dec2ea8b2906d642f441e8a5901191b2e5cb8b9315862a94365837d06a643dc56f883b061a0e823cbcaa3075e2a4a365cb9717262a944b18b3a8027004c4f88b40821f192c35240138142058c25f8013021d0e5e0798b4e821f25540878345984a2d3a139c7e304e652bc6e8910708d240d20eec36110d9043e4aa8195096e043c2cc9327169a065454a84b716022d2c567913b0fde1f8c6e880a904f22cac18f81dd03960c147f184671fcd09e62cc84b7072e35c43cb87190e361a04352944b052d05861808b38802702840b184bf0026058413c8c0304ce0d1213cc195096e4c9c2cb86cb04f22c445648aff060206da13cd32704f20be43fa836b11ea1a84339934511ee24cc51c48f595be0c0459d46cb8b2e065425b93270d962c445478ac9036e0c1c57e836b0d660e8e47b83a28d97065425b93270d960be43fa836b11ea0d546c590af0e0e1adc9918117211228e247ad32711e91fd60ad837d0ed2207c1aa86a10ce64d1447b88fd11e61fd44ea824104ce2054545828f1595207e56f8307164d1b2e25b8279a64e23d4119c597036f0d5452741618026065425b8279021f1b2c35086a50d02192c1df8297257a0cdc196833928a208cc0b081b70da6481c0878551057a1d5c31b427993ca2c4a009c195096e4c9c13c801317f6309c0ca8c35020e0c341a2c1911551041e1be881f03424b1c41e80a908ce52bc0838321286e404a009c345002603cc587401386fa1c3446b801314022bf496380a9020d004e2cb83af06aa362c38390af21121adc08b801305f20c3444a89611599004e3838dd101521c341be8013020e249246bc0f3151d0d165888b9312de2a9456f830d002509e613c8c27264e09e45fd8195186a300c0ca932706f2175460b83450152541496387eb061a296418188f115522b3437689ca868b0de42ea8c1722ae041c1868a5906062aa456692bf227e1a0426c410786d617540ac83550ece) (ReplayFast.packedGroup 6 0x5b45a08b45093a11542d18445a6d6140c248416d800e11d40b6818f169a2d3c257836122ee23dc84c88fd1072161c2d4849f167e305c2228b4288eb063c5a444298a4e2d120b6c587031e2d2c5a68b4f06c245dc47b88fd0fc6426441c92eb215e2d0c35b8475167e2d240b68b4108522d120b6c575043e0f1ca24856102da13fa23ac587093e14ca214c49d0a52168a1bacb3925d62cc2141caef25de2bda140cd771655086e0c78b4e8373426460b417f8dca243a071c52116f102b628f85270c7e2d7a052c51f0f3d001e00380a515f9001e0528007164502ae18188de800f02940dc817f05061ca41bc80a502b20d4c2c3892501c62c6c58f8265093a115450d852915ca226444d8a11043621dc3f19099164e05ac84493810ece10a405680ab0e5e1ae441a84c1023e28143e887b9000e1472071c2c3095e0d4c1bc8729073e2c9c2df8b1d0aea2c7c4758d531422226c17f87e301c642244748117050205249874283814a05fc1ba8b2516362c8c58f913f0ce60624548826505062b941198b26850716141d490e10506159c58c42c3a57e15ec257861f12360b0c35689810de90dd60bf80a5164a1d94591417f82fe02940dcc189152105fe052817f165214ac58d417f814a06e40bf8b2906f219f47d295090a3e126424f8b270c7e2c620dcc265107e2b920bfcb290b0e45dc59384451639058e06394fd2ab10296052816302fe06e40b2847d16122c146a988991136228c47987e30f6e00ac4f4802f16262bfc53a8b110c122c320dcc18903722a3a071c0e3286506e61a9847506ea11f41de889b11461f8c3db816b005e02a4375857f15fe06e411a457f8af616041b7859d0ede057c57f857f247e1f948e08149274911f62948b0886eb11d41a987290dda0dd4a6983bd113642645888d3718fd0dd689f92bf0c4a16740af857506ea47ac34883bd0e46199433193711136249c3f1816b015211f427290730456310a376c7290dda534c1de889b21322c4469b8b068ddb11d4257835306ea0ef444d87e302d602a43768225257d1bb645187b7005e2bfa23acbfb161108e63f1909917fd058e0528239161e058c0bfc189151d058e582816316262c342c08b11084205fc57141639612059423a87a31aa6011c44d81630fc627a41b58d3d0d662c4223ac6e508ea1bac58844758b0a10841d48ae311e6243c6bb8afe847306240528a8f014a08e4586437597e212a45648b08847308e43b28b0e84732c3458784af06a6198411c83750f460ef444d87e316262c441be81cd186a2114571437586a615d45f883bd11361f8c0b580a9180611d4071837488eb300c2ba839525fe23a40a5818684730d4ca9b82390f461bb41de4239aa6e19841a986e517e20ef423a88a30fc61edc0b590890742045c17c8e31047231cc6388c6f039a293c1158c3c97e3147c5888b090c7e2b262938b0291bb3cec092811311b91ed694d83b08f472c1c2908b088ddb228c3db83a106032bfc11cc30115910296052823883e714a454e40a5814a2fc20d4cdd515e102961bc81a90e5202940f981890b0e2a9454e83550b7e14a40978a9b04ca0c0c54686ed152507ce39481a9014a0de41a9858703e604bc2d382f90606226c3f19089022e1e8c1b58933167606e492441f38e5202943da8587073e14a4a698c4f17022d8c3768c3703e51ed61a98729014a0de4257858711d604bc2d3826504ce0c0c44d87e3213205ac84480a9022e1ed4aac81b915991ed639485a115f216fc9c08aef0d6e51243da911291d71ca428f852911d6534c612c63f170127e61328aee83531ca462381a90dd6534c5c8939b0dfe2df20d4cc470e52062437581a929a630944fc8aa6984b1ca437594d306f227e45c1858514b228424fcd39b0dfe30920d4c9f9188e0de413381a915c127e63948c4f13f2279a627c72918970994a5d49f984ca27e2623c26715c21ca40b98b81004a14a49cd49f9820e4e6a11cc23913f234f45c685819a7a0292279c58109e527e64fc8bf0987f12a431f49f98f4605fe0c48b9b073e05fc5b48b931546161c24e85a91136207e53a89f882ff06245cd859d073a031caac84af103e06e42c380df02fe534c551839f0b4e2e4c61bc9f9113505fe01084af28923cec04d817e9807052479d400d825a00323b2c4af0b83043c28742398eca2fc46018d3d172a34f41bc81a90a562da20d4c81f0dd634f41b780c7244a5564257930124c6455c0d486d7055e08541ee82390c8e534c2e04c0393ce1c0433082650a562bb23b2c76513c9037e06f81032732061a3b2cc030eca062461b852b153130de550836b095e4c0410a8c278d4e1a5c30e86a48ecb300c613858906a60dac1bc867d0ec930d61a9858906d61a9c339876598961d92613cc270a562daa613c379018e2e0433e8fa50a3e3b3c2938b930dca217c5ae4c258a562d8a60bc53d03cd304628f85210a4e2a6c0f38a96980706243bb89f31806303e1328aed0a562bea601c379095e09942c38af915f645dc33e84451f4a229c577851f093e18fc5754bff908a525a5fdc5291aa62264479802b1625237e38188de97cf1bfc6a34a83954605cc5524a37946e3752527c36b126623dc44d8d77077631b251dcd7711e60ea2472c35115f11c6e25780c711c908860ad83810ece38fc3f787e3102a08846e8441fa556)) (q (ReplayFast.packedGroup 6 0x194461f94972a0a5524233879e90470dac1aa93a31c7e051455387ef13da22aa35dc00f02da0b5c13a84bb13ce4e8c49246358dca2e5c9d18b3b062615a455287072112045c991836b13e912ee0ff800b000e003c0b682d704ea237c2d0863502da001c00781ff05ae002c13a85a1131e237c375891d0d76147c0cd814f21aa358407884bb104624961328ae690471d9c0ad85851c7e05143f784391e561214411491d833609945018af891bf237c48780f301c5243e1bc889713c9237e2c285a11a7a263c46f83550d76147c290852716622d4c71f81450ca21fbc455909905f24fbc9c048df9d9e1aea13ac00f05ae001c4ff400b800e003c0b682d70016168446f890f04ea24740cd8a03189524764b384cd06f20c041328aa314062bda13ac3550ece13340ad83790b0a14a44ab953b142a4d649ab86b711360be4186824101ae04fc3f183ed102a1b5413a917d1515243e46f86eb00162e4c29486ba91bf002ca6986ba80171614560852911be2b0c375800a91bf0de450a830d1551002e5608ab9181a226c84c8d3715860dbc00546359406066a16bc00f000e2acc1c2893503fe05b42c285a1103e2d3446f86350a3e1484293818d167e194416b8b4f27462cac07e85690df62a543c591911bce0d849eb80c285af19443728ab3131e2cac3f28be50eb205143f882f90df620a416b8ace91bf0e142998a16903f34f440f482d96564e8c5a7481f9696207c3758b42903f20dc2958b2b07ce2d3a3f9c36d0ded1f6e1118bd883ff07fc0b6800f000e16843ed819a8fcb2acc71f8b2a8fb7280c55f838516e6148450b479f965e4e8c5b6476596624e8c5bc45dba6ae0a660a28b3683ff0b2c007416d800e003c0b68b7d05321f6c5ef876503260d8c55d81ff062e2e0454e8b831266176a0ffc38503261e7c5b18b81153a2dfc5c183a9212a23cc0bc8d7f263e04ec37d81ff16651e7e0c9879f01e62f1a3edc87b0b422aec31a8987296e1e8c3e8c4dd16c51e8e06394488ecb16843758d3d14fa19e45bf898717064d8c5994299801e001c0b68abb05320d8c3b287a30f3e0c5c2de833717021ee66bd89948f472d8c3c7c78f15e11e7e39786348ecb1d9454e478f88422e023b2c19302d90a66aa18b6315762bc40c9829915391cbe2d0851f130e52dc2548c248b4b31ac5d58c6913c63172281cec1090229cca1144db95562b0c55c8503158905b6007800709b605b2296c72f1789136e26e8aba82db05b45b1430186c2162c6af93570b4e2194061416d96fa003c003830102da2d142d2863504ce159c610416d86022df4007816d0f32136c296472f978605cc5e344db895e0e142c5872f06aa18d428f913b0fde425484c889909b6079c2d4849f19691cbe257838501b609946af8c610f1e53ba296c3850b1614b41aa913b212a099c26d8c288a5b0e1466d8cc90a5e285a0b4c52d02d22e8a385c0f3172d1aee06d935882db0c04007816d000e1692359c6730d4d18d61c28a16864b0ce419693008603003c00383008647001c921430f8d02043c14b430197b6099c5e642238f5a066a0b6c385297a285a0a0c6b3064501ee1bd83550b16056c3b38521181a28549ab8899113609a40a2813f21320c3c9c09497105a1aec111807a815f02bc19240c380ce18d484e40598b164254479817b09164d12007cafd001e05040038aad10f62c4c2c5831706c634f45888193151e16f419b8d7b11ee1fbc44d934513562752007c0070b42066c0038aad16020504586937f1622003c02c816d16250166580937f1622003c55685a1131e2bfc3d190d50f5a2c2458280c31c7e2904571400f86aa1d9c556858b02b60dec39485a10b4e28549ac93571132226c03388f32132525c9c085ed06022c4c02c8fa512fa1aa400786ed8a2212349254301931e0c020b6cb090f464e8c2b48afe8283001c5878141162612fc2958b088283001c0b68aad032620bc0a08aff160a1274584847d828a10e20a0cb0f08fa2a3c0038aad0b162c3c0b683630b4e226c0a08aff04f60c446bd8139162105060038aad0b16169c44d90990fc624741c093571abe04f40a095430e162c420b6c007161a2c045848aad161e16140b6837b26ae14ac0a28b1315fe0f9c5888a01142916963d6924282db11f45874007800e05b40c78b008a070d7c281416d831e05b40038b168b030f8c822421580fe4784878416d82da001c0c786ed03122a542c3876506d62d14299872f168212742d2889b042a160440f8b4c8e5f063c376876506d6161c0c48a95042a1604397836116991d962c386ed031e062454a8ae9168a14cc3b28a3716811d96574835d0b0e0b2c397cb45169616842c084af169a16fca9d8b430deb1a4c44d46ed831e1bb45cd8b488ddb063c3f98ae88d73193491a46938aea1f8c84c93b71ba2489c08b80a90d6e11ec332c5610cc91a4608094248ccb15d43ed84fe8c4b226c84c89ce8c13129c4a745a394b62d9a10ac39d02be44fc95f86910c4a0854349457f969a2d0c57493e7169514ce2948b4a8a5714a45f3451d8e124e6a0b6c00702da063c0c48a948a0716242df416d800e16842c3816d0a06063c5a7917711fa20e43308b410dd612740c685a2888b115422245038b0e063c5a7917711fa20e437594bd0b4d05b62c38007031e2d3c33e917711ee23ec47e87b31072) (q (ReplayFast.packedGroup 6 0x2f40e5800d0be51aee2a38575078e1a3426286d909fe045c8b986fb0b92300c25780cb031e06240738d4f073229cc35d81870ab644f405480fb017a0754043825b085e19cc16e8ba08d7743bc8ee86be8b4b00e43cc82890016032c0c781891a9e14b42c294d30b4e226444d889d11e642643d8857f0b4a1beca888b95172e29649998b788b4b534c2d3889b213216842a19079139e09a408385a4890b00e425782890016039c6a7852d0b421c8424291730d1a52dc2a38a490e05121639085850b42150ca698f4d1ce239d482f90790b4e226438186bb090a0fcc41a80830a223e5a0a8c9a923fe0542391ca7f1ded1a3625386091309189e3f182088a27013495744f194ca2da2275ca99276e2daa227c73b27f50c7610c825c805f2a645b48b2f005e2d020ecc68703b10a9e35c83b284132a2c5698dd5158d07fe2d0851282a316842a194d309e100e60c4803880d747fc313825a80730a2400580e7007219fc95f818f23ba0a24005913f0d161f3c346876f0e8e0e6487782570662085c035889103fd01ae03589ad176d01ae8b684eb0e4500e6144800b01ce063c29685850512002c1cc815f02a2061c3e6855d007223641ae821106d6028c850909f04ae463460f86292182420c18e93912166273407f82a7054a41ac778901520923dc4104906080730a24005839902a2061c2ad852d0f9a063c2d0806b089e00e4198825d1e7249d4289d4b70a8e13c67cb904d0a2a41e201ccf3b0732186403581870ab6153c3e6803911d2444c0ea80fb010d00e62ad85a1063e13c419f825704ba4fec03b90c1002a01740e19275296e151c7ea907307e200e477b44f189e247ec1e889c889e3156c4e4911309ea4ac2227c5a10a86534c38141518a5a1614227815106d60d720a8c44f0302063c144800b02a209ec0a5814909e202dc28944f1889e14b42c2835d91b216a40f6c1ed113507fe2968289001616842a194d303fe39dc44d874703db1f8c2d141518512002c1cc831f0dd213c40a8821127fd05462969147121a1614144800b073253c4a05827d01be045c6898151093202042d481ed11361f8c1ae44f187321ba40af85a10a86534c4118e77213d113e144800b073201ac227833104ae02049fd8149017a072c43d444f8512002c0c788910aea01ac227814b029223a2035c5a10952151c035444f8512002c3e6818f112218641cc831f121a451c374827d281600c49cc808103da096c860908323f613c427a806b0096113c60a48918c320e640af85a10a86534c4118e7700d6052c0a48a57017a085c43dc1030d2217ca411c31f0e5d1f3e19f827b1759186e30d942c8e5f2434a1686e9867e25ca296c18f0a590d76545909d06ba2b1a296c28900162df42968b631a9e2d145c1849d2a1219cc0518af104d22b5a296c28900162df407385a10312032c25786d71a9e161c296872f189a169c44d87e302d602a408186e91e9a417c38180790f1d1ba62a194490a8d14b62968bae8daf12bc1b793e30dd21b5c1d988b304b61a7c311833c8f9b039c1cc91ff1296189e12b90c32182189c11f478f8d760fca035c0e702ea08f42548a4900d518661b580c721650b268f0894a83a712a44e440699e9a3c9483c8ff70592027403486190f9e074a383cb630f1e2a72381cf4d209a122482f406b88ba12a4a5b8f4d209a01ac06ec0ff02023c9477b809d006a03743e687c7016641ca35fd21904ad085604182148d77122c24490750c4e41320e5c217241505b65c68b37106e2dca0a0c1451599002e005836302da161400381cb062e21ec0a08d3d0cf2064c2de83370d7630342d383750a3e149c37287630ca212ec55a46bb9132226c84a82491c7e26646bd8a92848b17242e287268283001c007816d0016072c43d8d3d048a064c0a0446796da02b4553414186c62afc5c78b9102822a82122c5850326119c55f8999048a2a8428f8527097630fc3cf83a9212a18d671f8b3689772d7c9d18b2c88cf0dd42908245157d072e0058679039505e644c889b212a4b543f181791cf625dc5538b97028604fc36a42d79f56169a14cca2716cd09265618d7b1511072e005816d001e001c0e5824908ce0e140c98299099a0b5c9d18145128e2e52233cac115622b141bf852a84931c840a785a10dd6150ca6983751f2e41e460685151132413447990e71fee25b41248b3d11222ce21bac765157109d659c93a3172909161c285da8397001c0b6814f00160d8c007839104ea064c1d2939705f209141ba8467070a0a6426682d7028a3e0421c81cb11b5119e2d08ac115622adc5548529093a072c7fb8a711fe50dd6003800f095e0dd42d08ac115622b0c54485290e0654ec9a0889b0d7e1a4c55c42458b421bac53e854329a63fdc5fc8245048e098c6af8aa884eb002c0b6800f000e09d455f838508ce13340c982d7028a3eac9ab446783260a621bac3850532133416b8e3f212a226405242d7925a2ce459d8a930a520c0214cd4d303fe4d5c44d849b028a42641ba8b3a84eb053c2d086eb0a86534c7cb8299157d029613a84990b0a54ec2d38b93014a2a8a13ac5850b5107fe2c294d30b4d002e16b81ff02da003c00385a1001609d446f84670ad2066a233c16d001e0b5c13a84bb001607fc46f86eb0c6a243c293851f0b0a1aec5018823167a2cb45498d8b0e0e) (ReplayFast.packedGroup 6 0x23cc134815081371614006828900160f0c6a783990d6e1b8c36f86d3076616a412e88991136228c108821911e642643db85b303fe05449c08351172e23d416f4069a0be3e4c2859048809b1b8c369823f076622b2017c18900d212bc144800b01ce032c0068399040200bc0f5831305c64e4c19f8331009a026ca188485058107ae0f5809b286253a49e441eb81821a42017c201001a01a40c484af0512002c07380cb1a9e0e643288099012e00bc1899393089e1a7c144800b05c60ad4198833f05f219441e185a10d0e478412986b90386190c160811722821f74381819f031a07ac28582f2856b1d3c142868c805f0a24005800d00d208043288189095e039c0658399056a00bc45693930d0603ec3da875a840301a425782890016039c065800d0b42040c06085670a822924309925f07e22d541008ad08c2701a42e5c4af0d491546201904a85c71b8c369875307661a8a017c33f066248643248857005d0ad6369868c8403011c391407f8aa24c6a034c069257e0a2400580e70cfe0e6400691f9227e17749c6890d0312450430c81370dc601fc3e793ff06620b0442b861b12e20b8a034c00d0b420a24005806910220c4c56d820104c20ad42a086570dc6184a15ac0e70626057c27c84a9056a172c223955d0c85172e07381030e46030405c874b0be6291a130c26116f90ad68d192cf0205080600682890016057c03484f90b420e6456d881104f60c4ca0c83f301ce080433886bb0a82184c7de86e30b960ad436c872781f61a4404d46bb8952186c32186d88ce307e43c4461b8952215c226848581f6202218bc751057d01a60c48068855f41f482785151f3501a6034800d090a1d5c157828900160c5c30c82f90c3619c407387cd0d761b840e785a1020602a4391818d04c22a743cd92c68dc3039c1cc894b04ae187410c868e8d7716840cf87028ce3215c8d184788c37039c25492d9115a096c19f83310c46447c0f094310581121615782890016003403486190c361d64122923d01ce22b412d833f0662474400a94310909186e144800b0b42003403483170c32039c330851f0a8212a433891150d76040c22680a910ae186c36cc9d7193119c6254851f0ce21aee07d89da8ce3039c30c81030a0602a430dcb9f0b0e31349ad816a809b0134a6f4503903a4eca157c2890016003403483170c320be433086b70eaa0abc3a9850320e241cc7ea822903fa2fb2281c5a1031a3b3c1308a9d0f362502130c52116e5072e05e81ca80d3062403441d3848a47ec19f827f26f209720d7c25b04ae187411f40698512002c30c800d0512002c1cc80e700d206bc0c3854f03a6110413084b5867e0cc435f41d38512002c0738399001a01a40d781870b0619842d087630eb6147c2a082450b4e226c25a862d03a6078442b9431057d06be0d7890d22821b42280c33f066250aa0d7c75b048a243433840698512002c073800d031e19843948399047a168435b85030e8a1d44034818d1d9e4e04477883916e630345be406982ea01a40c38583035d01a603480810a0101a603480fb0d75140e00686d30dc61684281851f033e1d84393862d09024b3476045038512002c07383990c36061c2c1800d0d6e063c33081af8b4e226c45190990f6e1b845d98a93175206bca1f44b58512002c12b833f0662140c25a461b801a1adc0c786610db2020487787610a3e24348a3861b069a1cbc44d90990dc242bc55246e1a44e1b82397c5a70b122e42370cb4d172e23d400e44b5896a2e7a36cc2890016039c1cc872f0512478c00544b59af62b7a130c261096a078400a94310da3497c15f46bfa9ee47ea220c61d25b248f4347875d088210ec8424671a28219c235dcef720f2406c3c08ff68c9350aca1642e38b4215041718b588a5b2b444a98b2c896b192496c862304c112160e182c085e72e0c30a8a9c85c75404293884085032a5c59f801d16bd07fe5738d7715f505461408b4e808f14842938b5280734fec227833f285500be4e48186801b0a2400580391a9e14b40c4818f001a011c37581510b4a00bc29494bb16d210845c9402f8a5a161401c82890016039c0c7800d008e353c0c4802f0dd605442d284850732169c44c889b11e61f8c10481ff05c6061c35f85590a9e0ada171c0e70296417c7a6878f0e0507fe25a810114923bdc4e282f303fe080c171901a890b168428f85470b4e219424245a58732057c10886e0890b12d43758c4d02d602a408184470d4905465538a831529011e144800b01ce14b401c8d4f0312063c006802f0b0a0e640af85a10a86534c73b85a72142226444d88770fc642641048485030e05442a786fb21ba15fc023826915f512160738f4d02760bcc080905f093a12243688b6085e73bdc4e2820305c2406a017c5850e42079c1d786eb005e41e4294853315462da45ca8b9305e60ea2017c7210b42147c2a385a7096a228c83687b7093a00ba1d7c5a10a86534c83c41e7a2ea0ebc5ca400d831e0624144800b01ce00e46a7852d0732032c3cc84af090a16942ba80a51132226c47990990d7600340c38559056e1afc2948533296e2e4c5d381e68d7f09ec35f86fb0db20b8c12d89df0ce622d457046d985da47fc38146bb8512002c24285a5007214b42c285a10a3e1aea35fcf9720f226a428a91ff2099003660180e70296)))) (q (q (ReplayFast.packedGroup 6 0x2e406f81bd0b8a04e2024c2890016161c2d094d30a86064c1c684a92a86169c44d9099139e06f48b683c9009106f69d480e120e105b639083af001a534c074816d12b504e60f882071fee4e4477b40e183fa081c7ea92cd1ded02e61b18138814f085c07084590172029a096c4a9227904962d38899113642543f1816717fa2cda088c587173e169c44c889b212a42645e79227185638fc60240e997c62f5c9b18be081bf2aa42c586250b4d032e05e8478817f0e0459e4091a696024204bc81b24f201264e487948073173445d402f84f6295c00082ba803f204437186d30b6608fc1d99280801b003400f8289001600bc01c839902be0dac10880e70b76028c85980bf0542057c27c839906d608448c693790dca4fec9ff802101d242342ac854f054a1d7429e94f280730a240058619003f00340888313005e00e437580490512002c1e18d4f0dca0e6407381890e0e161400f80cb042e126406f8f3b030e15640e98125019e113c0818097093a2862092c12d037a534206fc2170312039c18986e5073224340c080cf01be040c263812512e2074c29e83cc82230a2400580e7005e003401c86eb00920a240058d4f0dca0e640c487070b0a044413d8811180650640e58a471246061c1f986fb0ab6073c01882171212029c33983b301fe03ec15a82010c96542c2d3849d03b3149c5a841cf945214042a641cb822209ec144800b2832003401c802f180620443728399039600c410b890904ae1a0c1758872839728a4280825704ba0bac0e54111809200e4017800d0dd6062438385850512002c1e18d4f0dca0e6400f833f066212d415e81170221072e8b983b2809300e4144800b005e15d400686e50732057c024831301ce12bc0e781cb1e76061c22785590aba076403184fb133a0a8c155823f0e9a51420e5c15f07321b9418980e7095e02449ff834729a2344c081818100c607ac23784e880c71d5c352404980720a24005802f0aea00341e18d4f0dca0e640af80e7095e018c0e58215030e156410c899d2ace0adc1e39219149209749c98673076609fca28918d069a01242c3849f0a5a2cfca0a8b5e80931bec0248155000614b2024c04915a25384603852718c630b210cc289001600e4006802f01ce0e643728215030e12bc2ad89c92a4a4dea10ac289001600bc006803907321b940738063039612bc37493ff066212d490c827d057a215c7df844f273221e40408ec115a2127c0d9403980720862026d439113500e60068039009a1344144800b001a00bc073804d0cfe00e418986e50e3e23749cc839927fe44fc129868b042a026c12283bf0a060f4401f8ad0848b00bc144800b009a003401c871f0dca44fc8b985dd07a213f4156860481bb540446984cf0972110a04dc3c709521122026c00d00720c4c144800b005e039c1cc806b0136013437087570c46471432b81870ab22672026c28900160034017803906260e64073806b01361b940e7845d02ea08f402688dd0eb2113c91e824500ba252c0e180770db22b441f88ad70a4e03747a6404d8512002c006802f00720c4c1cc80e700d6026c0268971030e03ec08092fe809b0a24005800d005e00e4189839901ce01ac04d86e5009a126404886d9093e2b42048c575055a215c04884fe809b0a24005800d005e00e4189839901ce01ac04d804d01fe274a026c51f0b56226c3f18039001a1d3c144800b005e0c4c1cc80e700d6026c0c7804d0dca062411e82f305da1b645cf8c4d02d62b5c15781c11efa3f8428a8fc885e70a240058399005e0034372831327fe0bb4a6886d9221e46ec60d42ed855a200a0e7c57507a604b4486942109fd026e29e83c70952112422581cf0dc100e6144800b001a00bc0c4818f01ce1b941cc80630dd6072c04d867f0f9e0a2400593ff0662486425a827d00720af442b93990102045c7608b9f0b0e313484e87e31136169c2d4851f093207aeaaa93d881371b9403181cb0aea026a0e5c0e704f6300ca0c81cb0061026e0f588ad067e0cc404d41eb888207aa04dd1fb0d7e09148f7406387a604b49fe9426809b1bac017c28900160e640068063013622b469e802f01ce095c8ff86730b0e16941e18d4f03121c1c00f82e305da0ad4189804d0df6291a15ac587056a0802176c5a10ca21a642a080470e050b8e2d38c0d1d9e2d8454d842115dd0ad644c88f3116a12745b642018b52226447988b502a3080457d404d8512002c1cc800d00c6026c4568687009a039c12b90ef0eb5007e9fd93930196007c465409b831200bc144800b001a018c2d28d3d0b0e0f0c6a7870701360c4c15a85a71132226c47987e303fe05441348208856b16840cf818d0a4209a457741d38e9a481c1d98911047d032e2d48899113623cc3f181ff0196082204dc02f00c60a24005800d0b4a34f4383809b06620cfc1e18d4f01ce0e6425a8501285a0af408b811105da094c34e41118b0e0034144800b0732074c3af851f0b4e226444d88f30fc607fc10484eb093a032a04dc2890016039c00686e30da6013404d83b30c8a500a031c289001600bc00682b50732057c108836b231a039c05190b309f216ec9bc82570c5223648ff868f21824bcc9e29391022203fc778903520923e4c031906c856b00bc10cc58703120d72100cb6d12722e5a0f5d23d0eb5032e2c285a91132) (ReplayFast.packedGroup 6 0xc404385a711361f8c035805d0cf202441bd84f10a5628245b6401f80620a2400580c901ca00c4024845d003e1b943d6819f027a2e0c2338527094e2d7a09ec0310092039400f86e5001a0a2400583c30f5a067c2c3851f03aa07b409e839304f60c4c96a88990b5212640f583d102d21c44a28413d824a04f429381ce83db2aec2938ab483ab1b942538e3a833f147c3308289001600345618b8114f6149c189881103da2d720b4c3b304f60c4c40883b7017308fc940401f81ca0a240058169003e02e4023886e82d3038c5c1401f80620a240058049078603942d0818d001a072c3308ecf06aa161c28f81d5072609ec1898811003e4b540cf87e11132239c857826915de05a40f6c651094e1d7c38882a70d3d07560e581cf03a714841ba41cf953a2bc439a8b3283972ae42908aba83530f740b6c5fb0d4904f65758b2d0e6a2a5a072c0490b420034144800b0786088c018828900160324144800b001a01241e185870e52039409e816d16f22d3c5c1807b15f505b63b385a711324254144800b0712351ca1486fb0276291c092835512fa2ccc0b3c15b0b4e226484a83891f4a351c4ea86ed2851039602486610512002c00683c30b0e169c44c8ac3172e05b4072413d955629a455940e595862be45a68b9716760d4404bc97d1ac90126024851f0062025c37587ad296e129c0728b930c7e2a8a072c8eb03e502e605387f3018a181c07280b8812f534c024c5a10092003404b822282730eb43b3858b0b4e226c3f1815b26ae357c1f680c3152a2984546413795f22d3405dc26915bd025e01882890016025c05d8048812f1684024800d012e088a083cb97169e25dc553837b0601025e04b80490dd6042405f86eb099a0a240838b9312ce0c040c98aa282130c4413d828900160d8c2c585a71132226ca279099172e2beca988d7b0d6e45f455341078dd6133414481930b16169c44d87e3017e4d5c6af8067020e4d8c09e8b9712ee1b545534107925a2cec1808a92812f168401880490dd60034144800b1582025c562822301771a241b1912d105e4f042ad8d330d3a087c8b69236812f00345558ac306be16249b180970b4e2ac41b1889b04f60c4484c824924de42ba024c00d051201242c385a71136426408380e10afe02ec5ba8b7f172601ec57b40bb809200c4144800b001a00942c385a71136426408380e10afe4d64068837b11461edc344818502121fcc05d860703aa096a084c5a7113642645d489b9139d038600680310512002c01285870b4e226c84c8107113242542d0854306c620bc9e082f91a661bec8b680e116fe38fc59c40e18b4e22743d88899212a04e43a18e3f01c22b5a083cac115862aac9f38ab8804b04dc5ef815b0b4e059c44d8769071242647d28d4726ae357c3088025020e0d7c0e690af07da19ac2f686a9111a123492581090a221dac9778b7e830b162c09c8303058e02344724167972a2e5c57d8a3516f104e659d8b31146a2b9a09bc4db158102460068ab3168a207c1c48b4e809300c4144800b012201243f94091aa860242090c00d0335032634486a6812f16242d3889b213200342d087f917a20d7c97787da8093029c36b80e50c0d00c6006828900921ca409c803102ce2df45c78b67157e2d2457a8a27084201ec4738aa116e642542b48634806306140248729051206a40b387ad16922dcc0188af500f62df2018c18502ce1eb40d481390fe60484064836d02ba01245c08ecf012e0034144800b072609ec18991610b6600bc10b803103aa45fc247826f027622e437d83b1026e3b048c88c3a837b0dd412c80bf871202fa0d4c00d157d061600685a102ce066a0b6c39304f615ca0b3c28900160f0c024413980924dfc09c41658f3e2d8a09cc28900160034024924306de2012092c82d168902460069242809301240488b7d01be226c84c829882232cbc5738893167503a65178ab681bf161416b4091801a02444fd40978bb60dec1c08b2a8123012437594d3032607b41de408797be169c44c889b212a23cc3f1805d00d6079c3cf8e3f1afe2882035cb6303522a7202ecab7151237545554049809252dc144800b0b42012432d823d0a8e41c402e8ef701ea03ec08088090c860704792405d840e2b442048a4920990126144800b0b42003402487ad033624c405383c70952053c79d892100ba147c60984530caa17e471d405d80920034144800b0b421eb40cd8931071a0d8c1d2814f1e76029c49080b1017a017406084a9078e0fd4266845d00d63bdc81d80910e460612035c2890016012437585a1001a1eb40cd838d06c60e940538931029e3cec49080b1018203c405484a9078e01ac04b8587089a47fc12b8503173e044404880df0d6e045ca68406b80920034144800b0b421eb40cd8931071a0d8c1d2814f1e76029c49080b1017a03c405484a9078e01ac043844d19f617e493a8665022e2f7c09280e881bf4d6c0b340b1895249ca024c2890016029c00685a1009224c40cd816506da031437b860703aa039422e85a1017215243ef8f251e9a3fdc04e865b20e2370c52488070e061f1c08080b1006a3bda024c5a1001a0a2400580a70092066c1b686f70c0e039406280b90fbe16842a4831f0cb6406c838820515b502e62548a7680930034144800b0b420e340c9854329a605b4024865b20e2)) (q (ReplayFast.packedGroup 6 0x4d409942ad867603ae97a80ea85573c7c7e542a786b2047402642a5854a08ac40542a589a63f3a026c58b009a169a151d487249d0a862c58a3684eb0d5c0d8827484ff162413f42998b0a14a4426407b80f60a0e2aa8c0c84ff0df4097427d893e24ba13ac2fd2915096e1c4838518ed09664d98a1a84930ddc09e424587121da40ac88a70b521f0c44c889b091a29b40ee42238fc21f8c0ff951a82bb05642d4889b11461f8c3db908902ba541210fc27727d238fa10cc385227609dca4942158cde239c0d081cc804b00945188ca284030e1c51941ffa12a23cc23541f38ed2149c0b341d5893e16020e9ca311ba9073e1c280db093e1f0a0d3c7e10343425447986c32851067e1a9805983a2016441d413d86a609dc09e40b585f602d20c6c0a9128906162e9913e82f30f442ee4169a6320b7a0aec3570ed20df489982de82af18ac9014143893a0ca209fc585088904f617d81a0827305643674137a8861f8c44d852f0a96137a092cd770fd20742090c5331689044611f866682131f8c061d0950ece056c0bd81a30185038629480e0812b0dec1a8858b0b4e04bc0848095113104261a8858b14ba169a07ec3890a5501662c5897d0b520dec02c40e98d121a82070c381028a4d5a05ac145115500965038ca2803f303425e9210801b007c144800b001a1684012893103360e4c108815d1495009600f8289001610dc012403197be2adc55d8ac3158a2ac451d8a88804b16840128120805f4e8c5c84025803e0a240058211001a0f0c1c68193004a00c40ab802f0e42079c74d88748063007c144800b032600941b5800d0c3223642c385a91132226c84a80310c6a2afa018cb81217a2a72017cabb17022a74a268b82804b4f6c1c68211278d007e018801f001a0a2400585a1004a00bc37580b50a3e03841e1934f0ab235840cd40b5803e00c4012802f0dd60a2400585870d1200342d380af1132226c451827b105e42543f190990f6e03a405a80e5011a4e04843935905f21adc09d80d10e725044a758f3b243214040d340e5941a2d0205ac6eb0d12041c0ae836d016a48fa070c0910b0e52ec2948b69092e2e4a048c0e1170101265608529157500be012801f005e1bac048856900922db46048b96809300c400f8025005e1bac04885690e0e0124293851f001a03940ad831304f60a24005839317be13343b4838925aa05e43f088e70b52041c1d6877b2302194407e86fb232235fc6f381430a0e04fc47b88fd10660fb422f86d51531041e5b58af91baa2a92024c00d003e009401786eb012215a4072828900160f0c2668049020d039655b8ac3155610845444091804a00bc375828900160f0c00f800d01ca147c0488527021229ec0b281250976044457d8b3d0b26224a088c0310ca21274aa4410981d22b149d68ab081232aec5b18b83170202445a240e5805e00345ef80490b4e2b145c18851167900be00f800d004a0a24005802f2976039408481370a522b045b48b95172610844498111154504de08480e5004a007c006828900162aec3838b83026e044609e88e6821300bc00681090a5209d45604109803e03940068abb0e0e2dfc5c18b81032605cc092402f803e00345ef8025099a0a24005802f01ca169c44c889b11e61f8c84c80e90212044409b8139027a2db44498afa827b23cc84a8393290e24ac12980b482732e4ca9e8b96826f2d8c5c0889315e1044627887072a7a041a072c6eb004900be00f800d17be009437585a71132226c84a909901d2044405f8e3f027a2e0a012c031003e0034144800b0b4200942c3802f0aa6263c0578ecf01c214845b0849715dd03862c38b63092e2bc2057c5870b4e226444d9095213203a40888e3f015d00be00f8031004a161ca6985a711364264070802f07ce15fc05d8355292e0a0c3378578817702ec57c40af96c62e042ec8af0805f0384057800d0062007c0128289001600bc2c394d30b4e228c3db889b2132226484a80e50afe04440c28e3f16fd03961b68bee81c302bc1b680310512002c01294d317de0382057c00d0062007c0128289005e161ca6985a7113642643f18899212a13c40358e3f010e20bc1f3857f175204dc1bd85bf0271021e5978a931baa2b9a017c58729a616842a18ab715762ae425e84551ce239d49254025801a0a2400580250e520f0c0178ac5169e2e0c57d8b7900f634f45cb402f8512002c01283c3003e00345ef85a10092147c0c681cb010e05741b6937f1d9e02bc1c9827b0626458496a85b31132239c991802f0d7e16a4a4b89c70ebe1264250887f230102be0e5816503a602465788c531665021e006801f004a01240e5828900160f0c2d0818d17be021c1c9827b062634f496a870711320b8a043c1cb02ca074c54e8af1015e2cca024c28900160f0c00f800d17be169c44c889b11e64264024937f01d20e249ab8d7f02761bec5238125022226f453d4049803e00345ef85a711361f8c44c88f30512002c035805d27460e249ab8d7f02761bec5238a9302ca37540ff4025801a2f7c01894d3004a021c04885a711461edc0248ac515f60d4452c89e0809300c4144800b001a534c0128087012201245ef837d01ca04f45288fa51a8e357c66e9356827b169c6a3889903ce23cc4c48b7e81cb2b042958aba810f534c00680250326012600f800d17be) (q (ReplayFast.packedGroup 6 0xc1c569419fa7462cda09fc30715b500c605180ff001a004409f8b1f164e4e8c1aa8b150062072c5298ae4827f028c07f813f170202440cf84371539067e008858b033e069c1d441cb8342513c17c827e827f004424e813e806303fc21b8030834f43dc5994151a746068413f809514c504fe1c487690b16056c09f413d92d628f459c40ff802204f400880ff06890396574821501c903fe00880ff0022096c079801116121da42c5815b077a04fe2d48d4308aa226441a90950a22421a09ecb6d09ba2c4a07fc0f31609028e12f803080bb2a545748dd50093069c1504031a48a00460518abf01fe028c55b80110062064c4c68a3100b900c6008819301462b140068aaf15762adc0088a8900922b0c0188517084204f456040498146004407f8abb06d228fc02e87e10fc623cc44d8d771aa62ac4a37804881ff00440c980a3157e00340518aaf15120d6455b890b1576004407f8a1b11361f8c84c805d288654e44a28ab902321e7456185170ef642bca578ac108d21af41388567140a0faca1b902c81ff028c5448aad156e2aec0088ac5097e14ac56080ff158600c4210813da93e2aaa07fc0a315760044a4e949b1562072c28e40a3831e004605180ff155a2acc008843714d503fe05189ff1565028e0c48010804b2d0c1418b4c802316840cd800d002200945918b4914be0d3c073839902be028c3398aa101fe19fc2c382bb046216a444c889b21c21f8c84c909d02322d9c5be895f171e115424892270d7a281207fcb7d014619cc1a7813d01460e64073867302be00341b9801b04620f340c382bb0a9e542489787850d6e0a72012c011075e00941658b0c804b00945a48587057616a444d87e31542510c09f80ff16f904fe58681298b520de41b58b8e81ff003417480ff069e0d745c640ff960e00ae2bb9328804b0f9c5be4011801a16840088025162e2a4458d8b1f01fe2b942108dd5164e1f843f18d4f11e6226c594802b02522c94a318b1c81ff00340518a870ce62ca424e9508804b353c012813f138203fc383858503a604f40ac8151093a2db45768b6b0ed20df424183ab28fa0dac3c588350a0a169a0a8c1510b5205741be836b15f104fe01281df027d0a1e5788afb0cba2bda0efc1df093a1cb20efc1d30b0e16a444d87e300d6510c0ef8dd502ba2db20efcafb15de1974a318af683a72a645468a1b113609a43134025801a028c54385870ce600944e0813d168224d45a28a95169e2d3424e8a1b08aa0ea444d936b21c21f8c84c84c114f104f609e81d3093a2db44828b6a83a7161c2d495091132226c5b68b8312ee2e5c87087e321321154159816b213a1dec9138491013a00f408c86690cda1af41f2413d954e0edca8440258732039c16c801b03be2214029828680230ebc008802513821c1c2c280ff03a60db41bc835d0eee08cc0ac87010b524e3424e8aed16d604f4597436d93de2c120e9c02506d903fe5a08ae9152a10845a640258022009407f813f96822ba40e98a9481ff00fc1a7877701fe12641e4835d0b82110207fc3790b0e16a444d88a304ca1f8c3db944328ee2bbca318700807f27ac5824025807e00946078a0a804b161c2d4889b0fc601ac6078b41004a04fc54a403f8b0e2c045478ae316260ef40ae4011802203fc01f4409969a145c5a5432996122c4428b8b0e81ff270407f849908860ef207fc5870b52228c3db80ff06522d142088a9c8653161c2d4889b21321f8c44c90e1138208cc5a08935152a2d3484e8455244e046435e8bb5227d08ce45187b708220d740e88aa3271a2a4a07fcb01038e07449c68afe807f0db4008c233002212641e48375081211045b6865d168100462c38373046600342d083290b52518c1ba889b2652159c08080f901fe1f8c2a78541002208dc19c818725a200fc54b88c12a71110e1e485c10882145c1ae8b4c888312745b4441186f2099c1b7c36b15bd0db62c381690b520edc1de8a1b16da2d04509836d16d505a644c88f302d245dc5a78aa706de2e5a0b4c8a30f6e226c4e08b01151e2c4c0b48b1088131274194c5870b52228c3db83f106522d145c1948516fd0ca61948b4f154e2e541a9835c87e32c245808b130cba2c3a1f3cb0d07ce2e420e3c587077a071a1f3c58705762d9c09f8aa086532894194852915450f3618d82ff03ce40920a1c58715da2be40a18af68463084400d8230879312745b143bd893a2c121dbc49d15310ca651285870a5204fc5b441c796222c3c1948b08827f19f40e3813f22ed0ebe0058007155d0dd61b98d3d0d420e9c36d86a5236a461432289ba827f23dc47d87b3027d0dbe1bc836a86db51f48bb42438516090a1b5c35911363c9c451435d86f20a621a6c35905310c0e2c5837b0b710426084883c82a74ca42bb854f074e245c1b983e702a6180426c85f914550a8e2c482a28603123406c80d5106a1eac28886ab09850bce2578c2685db51dc84d877884870e1c3b4824285c7556430c82bc84831d9c1bd858b02b60d3ca6285a90482226c451881521321edc9c0828d13c1075629381d484fb161c13e401f8a42007a16bc4af02c50b0e3cc82c285a3147c20842bd8e3628e215dc8d900250ade3ef853084b70dec12d422f8b9e08ba0efc15f03bd09c62e2827080170a2400542b586f2225a143c33f050d0abe1bf82d0826b) (ReplayFast.packedGroup 6 0x44048898d01c10126035804916cd01ae02480310022162c0358193057616a444d87e3010e2a843e085a2810f00ac0248b8e80d7012409e405d8a2e2e32024c00d005e00ac018801102ea01244c6868900ba2c6c5b5851716d2092c42381d9015d01760178031009226340c9800d0056004450e90951c7e01ac02e8a91164e1084572406b805e01243448031131a00ac00881750496211c0578527165901760a18a81154a2e4c29482a08093003400880ff005600440248b0516d6145c0e78a6f16d10126017803100560044024824b09ba0ef423e8afe80931374194402f805600c4008802f17060124584819317021c1ca268a9c809300c4008802f00562e0c0c9858b001a2c7c5c0835b071225445b18707153a03ac1d48b7f212a23cca4f817b268a299c599402f805e2e440188049005e064c018802b00222d9c02e8b8f1542108457a405d971e51345504049805e0034591802f172200c4017802b00922c34ab78011274600ac018835916ce1da41c2858b02b62e3c59b83a907160c5484a88f3083e05ec12693448093003406f8b0d113223cc035803f165100be0068031002201740178b1b16520e249d1852b162a2c9418a944f143900be0188193006201740158011005e2db45538b970842286c46a8afa805f0e340178049010e1f8450e810715320eac5764087871a05d4a4381a1066251bc0574049a746527c0db8998805f00342c58049005e00fc10883890a56521c5c983a91545017600680310022017459483890a562c940c9808680bb00c40c9802b006200442c5805d010e2db45538b970752108484a8afb1c7e527c59e40878022162c04381f314dd021e018802b0022162c043838b293e51bc18a832f25aa1f84473810711260ea4546408780224e8c051405d801a162c194802f070a00fc2958b9312ce2a8c1a483a9212a23cc0d089d5268a35fc0e6804d01ae034c33d86770e0a19b42e1403f972e145c5ca402f96362db45b5833b16d100ae01f8b7d005600c40178193007e0da4008858b00ba1b1ca3782bb010e16a202ec03106d200ac897800d0326004407e805d02a5021e44c889b212a1f8c71f808682cb00345918b37154250d45b9405d80ba13740078a8f286a2bfa07ec02b293a00c2015c03f00562df2070c4dd161100ae070800d0062064c01f801101be226444d90950fc638fc0438b1515262ce409b802b1661038601f8b7d007e004406f80e1007e00c40c980df11361f8c51e85a281c3226484a8bbc805f00fc018801101c2526ca4e819316fa00340ba81bd0eca00bc24d8521054e2c52070c03f16fa00fc00880e1017e00bc0e340e181c200fc5c840e181fa0044018803f01be226487b80e081fb00fc0088b7d01fa00bc59b40fd806200fc5be949d02ca03f40084165807e04f600884dd161903860c9804880d74e845c6403f80620da40358bef00620da403593c10326004409e81a7001a03841a59463007e13740a9cb1b165e2a64a1a8b6081c300340a9803f09ba2cbc0708b6882a70e441b49349074e153c3bf8748827b00c403581930022162ca4e86fd29a6169c44c909502a644ec01f406b806200442c5813d032628fc0b28b83044601aa0b2c36902ea0124a37949b02ca06f43b28145093614841508ae6809303f40ef8b9515462bdc0248a6481fb2db407e8b6883bf14a4a9d889911e654f455382a115f504f600881a7027a00c4008817502ca077ca4d81bd028a028a0efc175029e02fc0f387211f4205140e3cb3d0a562ce209ec00d00620044a4e8193027a071c5878add04c62bda0e3d53b1132226c47987e32a7a0824589826315f504f61b4838b074a52743ce83a70efe1db2051cb3d0bfe2bfa018c0a3169200340518b17168a2d0401880110b1604f45808689038e2d3428b8b4b16de211c5748a0f1271071e051813d16022d140188011122a154c59580e1169504f60518b4109ba0042051c00d0022077c58d8b1f01462c540a2849d0871028e018813d03be00340518b27163600442c58b23163e0dec99a81c70a52225450a41df8022162c0ef834f057616a445187b7027e27820efc34f014604f4008837b0062162c10a8299016a077c5b49335165d08565c0870d16fe2dbc04841df806204f41a780a300220dec2c58299016a071c59d8b3916de125c57341c7806204f434480a30022162c99a8b93038e2bdc2208938838f00c409e839b00220dec8768441135d04f609e81c703a7003459141c7827a028c0088b0d09ba2dac15d8240827b00440d380a300220dec00680310b1604f45828b1b16d60d3c14c8283016a2da45b08b2f0e2a463c117868110e60be406d94be827b004409e84dd001d04f6008858b069e02d40518031027a0d3c1bd8299038e463c38a822f0d0213741a7837b0532071c2c583bd162216a414188a3160e1edc4db8872827b04f400841c79726071c2208240834f1f44584413d89ba2bfa07fc00f09ba2c6a02ec4dd160d00c607f8031169e0174072c99115f501760088b83001a2ca41a78b6d06f60a645ca896b086e2e5c12c8aa6806300340188b17168a2d04008805d169a0d6c072803100ba2d340088b4527462cac5a080ff0b1643dc21b83a915290176018801107122d045a2852b274603fc09e825f00b900c607f800d002200c458d8b6302ca0d3c0e5883b13c2))))) (q (q (q (ReplayFast.packedGroup 6 0x44ec0a282770fde4c64157404982b62a3c5468219152500fe141835b0ece00445448ab9155a2aac5588159041a0dfc13b88311132239c02b8d528063007c01780112a86064c0068aa516220564018871b15f2063c561824b22760e140a78b3b0fde051413b8db728f500c6008801f2a862e4ca9d8899212a44ec018402f8022007c0c99543095e00bc01f835b0506145c03d88cf00922a9c5bc8afb015a354c44d87e321323744115877a809300bc01f835b05060044257801f0326550c28b807b0092233c04380d30a4e068414786a10ace19cc4588aea810f034c0d088e7010d012600f818f0022064c5448ac51572012400884af003e233c0c78aab03262a240e68a2d1aa500fe00f802f071a00440c99543095e16145cb8aa50146063c561899904460c54a379443128a54e4a27833116ee02a408b889905460eec01f40a38022007caa18b930a560e24018c18f158500be008801f032612bc01782830062028c5898aa716f20e140568a168147004400684af003e064caa1871b06b6028c06981a10fc2239c3bd8845010d028e0798ae280630044006801f032600bc38d803115122b145568aab097e45dc048c1590ece0ed203dc0110b422a8c5ba86f5014900c60c7801e805f004400f95431622063c3858ac2803f003400884af005e2c5c00f8b290062097c0c48b27155e01ec06d80c9001d01ee1bd8355001a1614008817b26b21fbc29385290a42426458c80a31649007e006802f162e00442578585006202440ce8ae506a2062455793a3162a007c593817303e6072c592807b1632239c051cc171639007e00880c5001a0f146e0855f07721adc27a801f163902461d780f3001d00c6017800d00222c5c01882e3008f2b941348aca80630c8c017c00d002212bc023802f0062032430f871b01222ba45598b4d16020d5c141913b039e2d0c3f781b9167d0246008800d005e00c438d80c9008e12bc2c2834f0122031416980b5127a4bfc99f4057982e07b2018c02f008e004425785850062015c5a78ab3169a0d6c1418b4303e6034c59f81a111ce305a035c3451565015e018802f008e00440488057033a01ac072834f002212bc2c280a3015e07cc06981a11076239c046826927020a344588ad10ce6466a069c7670b0a059a057c125002206741a78ae703962b1c41d8bf4814700440ce8a6a80d7004402b819d0175015e006801100ae01ac589871b13cd01ae141806b014603cc58340a3869e004425780a30ff6362c15a8265182e149c575406b955a028c4fe405795861c2c58840498a3e30fc0f6403f8a3e511c5ae4031808e27ea017c04713f61024023802f13f600342c28011069e00c4062803f06520e6c34480490506145c5ba8ac106f602d4035812304ba034444a94be80930d3c2c28b93158614a4184837b025d00fe008804713f600c401f82830a2e2dd456081cf04ca2d6c4388af6807f0d3c5c98ac301b60c0a018c011006200fc141851716ea2b044d980a4807f2e4c561837b069900c65448aa50e1a2a8a017c047005e2d2c5a7853315661bfc1c48d46805f01240088057007e1974017819d16ca00c202bc047001a00442d081ab0062024406283c51b82015c2af87d709ea534c15240918b42011c0cd4049808e0fc40248397156501261f88047009200fc32e80f31581012602380110b4206ac0484047808e353c024406b9672145c59d40498022011c1718189095e1614035885d1382012454a8ae9169a0a0c5a180af0a3e149c06f40af801a00442d3889b0fc6426498c952f0bc2305c14080a9093e1f2a024c01110ba0b8c2578585009202bc5cb8afb05062de405685a70472226a057c1590022217417185850ed20df4069851f0a4e02bc2908b531d9e2bbc32883ab120a51f407e9548815f1614008885d01a6149c1be876902b20b8c00680af02ba03841d5890528fa03f6a888505090620d2070c85d01ce12bc5ae887d057a1e9456f40d386fa00742d3830706dd02be2c2801115f20dac2d383bb0a3e30fc57540498022217400684af0b0a2a9c1be8115074204bc069883c805f00fc008804906fa19745c9836b014a00ba035c011008e0b8c01880e7014e0e640c484af0b4201ac5a58a95169e14cc09b936316862cac0578a490a8e075459f406b81ce00440538399095e168402480e1172a01ac09b837716f22cf40578a490a8e07545af40e18b0a00441be865d024a057459c849f16b602bca698b750b4e3e9425e889b09064daa057c4af28920f1c06089c90e490126553865d1545011e00884af008e17040c48011008e0b0c4e0832908120044161823306ba30340528b74808f01240c4800d0b0a00440518047015e2a545a68283168605a42d383bb0a3e037e61f8b3e815f00340c480490146011c057877713ce099457c80d78cfa2412069d099010d011e00884af0b4215eca31913902661df43528541008e4b4c3a98f730522406a057c0a30b0a00445898a8f15c6057489c849f1605028e006871b0021021e0088c11154901260c483f1010e0124048c2650061021e5a58b4f0a662932024c01106f201ac32e804915462e4c359890480d72a9c1a68b94809300442579263077215ec85886b7003e19745ba82010f462d6a018c28715d100be14485a10de6534c2a1899720ed00460248b7d00922d8c017802b0062) (ReplayFast.packedGroup 6 0x3c008851f0a4e217c5ac40d7800e035c6b240ad80920044003802f0326003c0068007015a2dcc29080e5012a03fe1a78ae481cb001c60680d782a22262056c00f169101260058193169e0394003819d002100fe005825f0326003401f8b2716522c940b98b16807f00fc5bf8049007e02941be82ed170102960c98b44807f003c01f40498326002c5cb8b95169e1c340c48ac4800f01240038b088093006c07f4007800e063c07f4007825602b407f8007026a004405281070092035c3bb404981fe001c00585890eea05a42d484990092031c889845705e5041e05280ad001604ac07f8007026a012400882890e3604b2052c0ff000e02b40958135002216240528123025e359408389f50b120d3ca31867d04ca30bca0a4107820e1e8c09b820116b904de3d19463296d048e1a78aa528c619f42f18aa2814b03fc00380ad025604d40088137014a048c4fc40a5815a162407f8007025e16a424c800b22ee23dc47f87e30f6e510ca428b7716ea02945b94137825602b41c3800b154a2a84257867d04ca3e9454694d9014a2a8a09ac38705122a5433e91770022229c7d288f70402126428f87e3167e54e44a2811709663062097c159069e0e1c44c889b11461f8c3db953904860e82096d17704ca23dc26a8aee815b02b4005821b01fd02b6008800b01fe001c096812b154e52045bc837906d62e0c2c38d530b521264056412d801600445cb80ff031e2d3c132883f15f504ae0c480ff81fe04a655d800f157d048ea218a230fc103fe07f8122824b07fca664123961a003c584410d83fe231207fc0f30193032406fc00f00162e0a064c00b1721015e0058aa6806303fc557401f8fc60d64a9c83ed1231002e00680df001a2c8c02b80c900620a24005810d271a0044007801f0e362d145c08a9d16662bc40ac8248821b015c00d8b7c80af032402b40ffa9022ae2064c0ff0022043400780c905121c6c095410d83122df40868011018a03fc2c2812301622afc1bd8b590a4e04fc50a4123821a0a0c5b940e386e2038c440410d816a2e3a083c83f171d03fe07f800b001e2d1207fc00b1691038e108810d026901762398862806301740718189006200441618b7c81c7002c4fd805c816b222400840578016490a015c0c72191002e01580ff03a602d407f8b7d0326002c07f8057154102d602e80ff03a5017607f8b7d007f01745c7400b8056063c00580ff1619002e071800b007e0d9407f8b23157e041c5c6946f16fa02d459b410791161de2071c0ff171d00fe0c78123001a03fc55f8b0d171e2bd4106803f06be2df408380e3164500fe07f8aa1157e2c345c7803f15e9038e5c78767070a038c59b412381fe064c550800d16462afc586913b171a42e45c7410786ce51ba07fc00d01bf004400780c90e36037a015d543005503f6253847a81c7056c10f40e181ea190a06fcb0915ae098c57840a3971a06945b94057831e015ca4d949d01bd015e0c788a90512015c18a918f267e1c54a4f946f10921a2c2ac854f065e060c37c80a301c2174ca28817909fd03862d08b730a42138c35b81f50eb61d74327854081472d9c5c7846d15e9015e55f8b3706b2056413b94350702051471f8b8f16e61fbc3f1816b0152038402b80a316b1038671f87f110521fbc3f187f7028a0e042c28b670576168c24a86cd0d6a141485240b595b602d455f40df82ca2afa069c32f2a5902d617e8385143d02be18786a0814b25ac1ba40a38a4e127c366409b8ca212bc062887d078e14f489e809b00f2269c87e40878e264f5202bc12d078e14f422b85f72aa9006e00d800d001e2c8a00dc189010e01ec00d800f0022015c141851716e62e3452f818501ce19fc09d80a7073a031c876821104ae07242b18b370e2a17cc92383d30bba512c0dd405780361dd4007858500222a84586948106f204a45b9836b093e015c2d3407b8312003c03d8474810f003c23a407b8036003c5508283001e16140088b9116e60df41b585a70776015e28f8c3f16b101265508b9106fa51f48bb8b0c8037062400d8031001e2e3a018c59d02be003c008857b0062051ca31910b227e175c22b93710996044c3d34031801e3eac0089543001e2d240078aa11aa6226c45187e3104a1edc4a295392886045c05481d1069e003c0088b8d166e2dcc184834d06ba0c9c58680a701ce28f433f8af50be6089c1e98901053500be0638884803706240c7800f00622e3c14480110af6006c5a78aa70092147c29380e3005e2d7a024c0111aa6226c3f1944316f2520c072401b802215ec14480490a3e149c290801b1f4e2cfc017c6dd005d006e092800f00ae039c59b801b14bd015e007801116e62c34a4189f28093003c5a4837d069e1da40078049154205646a9801d1f4a226c41c86730fc622b4a9c820b05160caa024cd531132288c5864031801e2e440078b490cba2e32017c85f078e38c406092c109ed007e0089543058627ea007c011001a007c0c99543005e2a4459380310e362ca457280c9075e003c01fc8d1227500c6008801f0326550c017800d15222c9c2c2818f155e07cc0698b190a3e148461f8b1c805f0044257802f01d2007c01780110326550c00684af00621d9c141851700f61c6c0c7824b007e056c0248057010e0f5c57f408786b609dc110405782b60d6c3b38ae315ce)) (q (ReplayFast.packedGroup 6 0x6cc116819683eb02c40728615015907ce42993cf08a107b60d981ed081e0fdc77241ed9dba100c81541358ade04d20f3d4c903c70c3456d41df950a04920eccaa1032a04920eac37d1905074e86388ec839f068409041cd895a004a09ac4ad0b6d043608681b10269072e3758b2280bf017c0328f4483930d0c00082b8838f046c2928146837b054c06d81668157004c0908123025a04f4095811b01560d54163814703771a4c41e41b9818e12bc23c41b7887e013c1ee41ab881e0632003c00717a9069e0038c388343001c342419f800e25e20c6c007118506160038ccc8307001c5cc4179800e49f20b9c007270505a6003925c82cf001c55e4165800e2bca0aec0071881054e0038b0a82a3001c2514147800e2dc20a1c00718bd04fe0038cb0827b001c5a34137800e2c8209ac007191d04be0038958825b001c5bd412b800e2cd2094c007171504960038b848247001c54f4121800e2e2208dc007170d04660038b56822b001c624410d800e3192084c00715b1041e0038bf281ff001c5f540eb800e3002072c0071815038e0038c3081bf001c5d840d7800e2f2a064c007177502ee0038bc0816b001c5e440b1800e30ca056c007173902960038c1c8137001c63a4097800e32e204ac007195102160038c8080f7001c633405986fa4b1a02bc3b3047e0972026c7710ee60a5a009c007002501261cd92bc808f16bc114822b1e1d00fe01d85e9010900c62c7876902b20eac84a88f3285227546bf93450a22123441a402f86f60d4c47688ab021220ea012c91b13921c3c97f401d93e20b4400e8c23081e40da00ec41b2a0d006e00386f3123d004638881f4801f056c1ad876704ee4fa40bb400d9926001e006800680170a5c325869e800f002c0078007163d002e5918007803a0094003801b001600bc2c480110a3e30fc2ba800f06b22d5424f85a9048a226c4518abb26321edc0c782df085100be06f801a8017006c0088025000e52040058b790b1200bc16b8b5315de127c2d4889b0fc642644a2822b117900be0058025000e52045bc801b002200bc5a1817322722dd2017c00b004a001ca408b7900362524007818f006203ac2b38b74803700940038011003a147c00d8c3f16b2149c5be401b804a001ca408b72800f001c5c7800f1701001e00895430192007400380250022011c01f885d0dba2df400d8abf034200bc083403f808e00fc01280c9002200747d5800f0a3e52dc4bd8797126d011e0038011003a534c42e8260807f0094064801d1f4e048436e8b450022007400d852715662cfc0d08827005f1f840c64025814a009454e401d800e011c017803f0ed21624024815906b2169c44c804d003a015c1c182771f4a20c4339820b115a04a200ec5890b4e226c005809501624c6403d801d1689013600895430099015e0c78ab0809b012401f85890b4e228c3db889911e6011c0268d7703a22d12026c00700222cac00e82ff10ba2cda024c02f00b2015a01fc047005e00fc1ac800b167a2b140c78587169e267c443402f808e0324024802f00920e242c58025000e2a4c55285a71f4a357c1ad889912fa19cc06882cd152a082c97240498b16056c1ac82a7009a169c08d811901362262017c0c9008e00442bd8007005e00945498049004a001c008802f151a0d5c04b404781921624023815906b2169c44c889b0fc654e4a21811b0232026c05680b5031e04a205ac58902b20d6444c889b0fc6510ca9c811b0232026c00580b100f62d144a68b8081632acc4a68ac2815b001c0648589008e05641ac85a71132226c3f194432a72046c08c809b002202b442e800b157e01ec5be40ad8022550c0648589008e05641ac85a71132226c3f194432a72046c08c809b11461edc00580ad00f62d144bd801c815b2574559409b91e642543b4838913aa50a49a28d7f03460c02023c057008e0166012809a808f001c02b80c90b1202b4064804700b102b618a944f249d015e064802500ad0296012800f1541011e0648011004a011caa18a948137063c5444095969a2cec17d801c80b3162402c85a7113642643bc8025154501660128aa480af011c54a40498b12169c44d8825004a2a4c54a8a8d06d21e1454586b704e9011e1a78025022a09fa01fc057004b001c0128011014a06740c48aab031229a2012c0b5001a02940038011012a0674622803f008e026c0248589004a25f402c85a9093e2c62012c0b5001a02940038011012a0674622803f008e026c0ad804906fa00942c487690e5202b4058826915a2127c6a19509298a16a424680d91132226c41a909521321aaca14877b136242ba058c011000e06740128af0815b001c008819d014a02d405d4095804a2df2023c0a500220034003819d008e004402480b5014a001c04a819d007e02b41348adf15aa1ebc995851f1842043447340ad95f22bbc3d7932b04fa147c473810d15d502562c4800d16462e3c04a8b72814b00940524095a656239c09288ee804b006c0078abf012a003c0248011001a03140038025015a10dc62280b116b2149c06b40ad801e064c5a44025812a003c02480110afa00340c98007004a067c1c980ad188a03945b940ad83c600040714025801a009458b4095801e006c55f8011018a0124003802f015a00fc36e8193001e00340038b49020e025407f80d6820f) (q (ReplayFast.packedGroup 6 0x20c328853d13b1020e0c7819101ce05a40cf4081809605240a58191024a006c0c081890342039c1cc815f0be624841e7851302064d7405b80bd022629541f981190c9a029402b804d0052139c175924680970644092804b010207849fc8911001b063c0c8813f063e0032025c90d0732064409280e70dd2451c00d81810312057c4a5884f0d061a1c1a382110096025c96880ab0bee0bd408180cf0106192c0d784c528a211cc3a581ea810701740cb84ef09ca523a025c191024a0e64427833101ce1ba400d818f0342012c18f83190ca203bc0858d1327d6542a025c191024a0e64427821112961a1c3448189031e068400686510a7a44ac1e388570902029200dc191024a006c2a085670a85006e0c881250036025c968804b136a06a200dc191024a006c3948651014e053407d845123fe020c164414d921a06248a0818f032206840738399047a05cc9ff816b0422063418c81bf1eb23d7c0e08f08814f0644092801b0ca205e40eb91d30322049400d865102f20b84175875f03ae17cc053814c82f3064409283991296213c343821723a617ca00dc13b0312064409281a101ce0e6405582510296052400d80c9109e084410b85f31242144c14a80290149006e0c881a1031e05a40c481252036006c4c385a502f20482055c18f032206840c480aa82f304a41d6811b0a36051a006c179001a40920cfd0151e821224806416b8732039c092811b033e05ac19888ad27fe1a0c18985b3057e144c12085f2833f09ec374416b82360e640af916101de0c4c2d9932281df04942d2890d2816159c09280e707324ffc1a38331121a1ba48a385a525a225c407784af02260494257809702be06240c0816b0582441c92f889e82d71b9427940ef812e040c07785df05821d4c02e40ef81de468c08c413f9a9e049208cc44d032e025a06ec0dd012d04562ba83610fc607740b585612565025e04b8b3f0332046204bc13f039a067c04b811518f2099c60a4115827e2c0c08a837904ca099c0ea8b5c83cb1a0435041d595d62d6c08c8195152e17545df839f17ee075459687a9058d07562cc8279045e35c413580a90e321a0496386a5052e0be469c4097812e2d7c09f8b0316b207341328aeb0232166427082d70025067e09f819f04ca2c0a0cfc19f023107360e68118827f04fc08a419fa64e2baa09fc11912062d6208acb5f012f2d6404b802516b6004c5aa87990cba2c6204bc1150232065404b8b5d152e04645ac84b7027e2d640098b5505ae00c4575413f823215b4270853b0ab207741d141158232064455a40978f0e2d6c04b8ad081871174009409796be0c3404b8cb7027e067c5ee811506aa0df41d0883b0b2e22ac41e87e329921754061419f832204fa04bc30d0b1e1bfc0cf809706aa07520cfc6ff0b1e0c340ea8195177d00963ba8025039d06360918137023a051a0a6c96f225500960c6819f0ae219440a694630b6e0094009419f831a1d4491d418d8d4a05363ba81cf0956004a0a1d23b034100b632287170d0e075c318401f803e00b2097c83f002504560ca8bb88227116c331831c819347141708081029e4fe40c880bb8d3e049205ac4af002502b61aa835f022901ee8fc80ae80bb080410a820904363b8a028c1990cf204dc092805d00a20c54a4f8193031e043403d86790246059c09486fb0212004c0b28d7f057a06c447b87911f6d017602e818f02ce04340948679024a004c38d84af057a073c1ad819300f6014437d8d7f11ee23e441290990f624cac0898a8d015a02d405d81b10d820a7c7e587410e7e045c20b851f126e0322089c0510df635fc47b90990462073a086c12501f31a24071c6a7002501ee33c807b026e0424185811a80f719e40c78167039e014437d8715026e064c0918129263251a2028c19903420484071807b00a20c5433c818f023604bc09b8167055a04a2014c91303ca00a2071cd3302490146028824480f706640c9812280bb19e409b405180a20e4c1d2833125ca03e43504051833204240098393074a0cbc177825503ae0bc419a83330332063c35a824301c619e412286830d1212bc15e814d10e6044c081805100ba0fd41e3855700f607e41018fcb1d6e3a9c022818c80f701ec75a8fcb1f5e067c7ac407b821a07ec1148ed300f61bfc0a141138486038c07d94490e4d017602880bd0226167c2a3805c833f00dc0d5414d87260e9419786790486038c12282bd05e20da40cc818f029a159c0cc8393074a0cbc17882ef0cf2090c0718255048a063c1b482bd029a067c0c98133095e1f9c11987610c96093423c80fb049207e41018fcb1d4e2384460424d836e210c0608102849311e407d8249049a1224a7c8fca849b3ec40fd8eca84933cbc0fd8ea0846712bc3a886a4833f1d6c3ae86510a8105360cf86f3029a1a3411982b70a9207e47e9414d850a0532122c1990249038e1c9930c814b038c07f80ad08420292121c253242909060538012847f11947998fc102a108e611c809b070e025211cc37d06f20212119c549056e405a118d0ad023508b609b8307021108ae0638012844712a400942219722087e58680f3157d086e10a84011de5086677884891d4908561008209082e0ffc7724209883610642a84201880a538420e8407208d07fe218922a83db09cc8c48b1683671424805419783da) (ReplayFast.packedGroup 6 0x684090802f00560e1c0c98091024500be8bb802b80a2054a012c025002620fc090402586ca04b40098767004a04a40c980c7024605641b0802b025601440a99177070e23dc479823704162054522828f026d00ae00981290056054c215818f02cd009600f839106ca004c9e0802b02a6063c063871b095e4bfc188943b021204ac0c2814f03d1007e03d8abf048a2df400f815b009200bc5c68025166e20dc16a81cb16e500960098125048a00bc41f8af51692266c0538aa11646099405186e71619007e5be8087171a2afc0928195154200945c7801f00622bd2043cabf048a2d2437f81d903c614d2017c02f03bd01ee0c88124805f2e3c5a4878700922e341bd81d90baa01ec2668b7d0b22078c017407b96921e1c0248b8d03ce2dca024c15b015e003c00984ad00f6012437d801312061664400856f0c6e138428f8b37157e2df42308b7280f701ec0438801033224f42cc8013095a13840cc8883021a2d145808b4301b60282086c0130ade12b431b851f0b321384441810d16122c1c0258114821b036c1328af101422bba043c07b0332124a03dc599002612b4270888302c5003e057815b00f605940868153041a059c09681a10242021c1c885bd026e06f4007812b04960492043c1a7027901ee0ad8013064a004c09281b92ab2021c257807b286d02be0ad819100260e74092850f010e12bc2e480ae82b7004c0ad8afb025215bc25680c717221a9c364847b0c3a115c171869682b705144c88b4e828b06640944025834200940a281991692004c41f802517a505160128ada805b00b423c41318bea1a041354115897a1e0a045c08b22c601b206cc4a7002503568fe816a817f00541ee40a18b2a04c425e8145009614640bb408d9286023480485152031023628581b2803f004c0ba808d0512007c050819903561c6c10f90f70fc220ec47381d3276d02860ca801301e62a3c1718aa0811b06540468a910026031c93288d6811b004c04680a101e62bf41718b2281430d841c4859702ea0284a0a878d05f2548447b40a18026031c93287870ce61a9c110408d833205d43c38013018e01ac9328b16803f165c3c380bf002612b40ca808d125a2a4c156948116722cc40cc853b022a06ac47b87ef02f6036400f408d86b6165c0ad8767043a02340cc81ab03a24b1417d8965107622f4a0a85350d7a1b1484a81a3059a197c308820f02f502369d181951539007e0ca801f055a27dc549401f85124d146bf837d002612b40ca81af003e20f4139808c803f18440ad876721324cac0508a9b01aa19d400f92268143004c08a80a0835f004c09781af172614fc29d82d7171d06be00984ad032a06bc0db853f02c506de551948116e906be14480130a761c6c5c641ab835e2d2c0d58954835f065454a812f169a42b447388f3168a06bc5a7953d27422acc0018b00835f06440978b4d032a2a545a28013018e42b447390950fca09e45a441ab832a2a540978b4d02ea004c256856f29022d0c29d81150c6e23dc3f78b4f268a275433980d100d62d1487683930fc9067e56a8ad715ba2b845548adf25ba2a2a0cbc8571f8d06363398928830f45dc04a41818d5a1e4a047c3f5011d05e61fa863882d70fd431e415187ea05420b0c3f5078105761fa83e8812f104c04b4155882a025a0a6c40f012d05262068096827f106404b41318a46025a08bc407012d044e20180968217100404b40ff87fe025a077c3fd012d039e1fd809681c30fe404b40df87ee025a06bc41d012d033e20d8096801f0e0400740cb881a08fa05bc03b035502b608080e081570cd40e440a98bf606da053d0df034101361af88b0800b013400240a584e607b456740838816025a040c71b002501ce09e8063834e057413380fe804325840108130808f0874436804680bb08a42f8824704da206440b88bf0d2a01ca013c56f046a231c23d4021804e008407640598322068200ec01d08a6025a02bc7ed1cf5012e1f18096805b071411a400da9ae00340b08b4a801b0c341828b2a8007064409280b5031e06440738399000600b40b4804b001a0c8480a8f41091240348ff8fd7109d012e0c8818f0312039c001867f005a05a402580a900ad012e0c8802d031e039c001867f0236003409285a502d20e640c3855b0a9e15640c4810312d2012c1f792cf00b2045c0fa805d087e11dc009405d812e47c42a3935300ee277a02ccfb51242025c2a393530e05012e0c886a5024900b61cc80e70006061c01692ff002500b607380030cfe06240c78191015200b40258057827a04a402c8122809708b409e402d81f60e640738003030e160c2ac867f0312063c0c881250b4a012c341805702e600b202bc313276249b48ff83b10c9605b408c402d824a012c01681ce809709743518847067e0cc4322864b00ae1b4c90392370d7d00b605680a90d0e19cc0168dd10fd61a94478864b02aa489c36580568037114400d402d81be505406b401b80ba025a001c01b0096020496880830322049401680e7048217cc28980970292052c0c48399014e252c4278683042206844da806307620b9400183d50902032c052406380c64852053c2e705c20baca2888730b8e015a041c04b01024b4412085f3012e06442a389b48103012c0a58191024a006c07383990102242410b86830d0e478412b82e105d6)))) (q (q (ReplayFast.packedGroup 6 0x258c8ec402da0a2004c017800501221efc433845d012e0094008812f018e498c0168103087607cc00f865101ba05440cf81ef1fe1010e021802f004a007c15e8097018e00b445282131a02040a04bd1a310ae08ea021c0910f7e219c3de90d908ba019401795590056004400f864d0c8e05447e58dcf008607ec8199065158e2b3c56a8a8b0556089ca5c811d275e11bc02c8acb15be175c19e409180ca00dc4ee802e810f07ec04f402f810e00bc00380871dfe414408b9072810f021c77f80a3012e0242051c10d20cd02460039072810f021c04891ab208254fc7fc81ef021e4bec84091ab1ff24b447cc806d101a467405f84ef01ee3dd2048c0872a7e3be2043c087021e001c77787ff1d4648a42458efc810f021c06780d70c66028c82d91ab139646ac7fa92d125f60f6c3ff8f95210211c47a5806d01223c8a051c0cf000e46ac7f880bf017213b483287ff25a24bec9148f471f224204831824f059e1cac58780a3167102fe87d83eb0b8a02fa043c0cf0c66021c0039032825b001c054812b8d4a007a094cee704523ae2091d04f019e3ba2087c0130236048c07d92ff021d049603d941481e703cc55d41238236048c00d8121a4520482091c11b2a7e03fe07f905f1dee044c82641218d3e007a07fc0ff027e045c82440ff9dd203fc778407d9c9a07ec0f78fcb1fda01f4378411b816a007a088cf8d01be3e4a070c05708ee156c039408381c2020c07081111db6037c771411181c2044c0a6902880b30a5c1d9811080070164001410f826a000a084c1970005041e0988002820324fc0014027804e000a075c93b000503a6258800281cb4af400140dd92ea000a066d54f000502f6aad8002817735b400140b98a76000a058c5390005026e29f800281031664001407f8b36000a03cc4a5000501ce2db800280c716c400140578ade000a028c5ad000501365788aef151a2bdc0d28ae4804b06440014011832a000a007c07923c1001e2da8002800b25fc001c125000602040128007016a001400781e5021e0efc8b98138800700940398007016a000c074801100a20f0c0a281cf0256059c00981370d421c6c13b8673009a0592008c0b501d20012005c0b5001602f403f8010800f009409e81a10242004c1cf809b0252015c00380b5073e026c094800f02d203143d6819d00c6089418d804702c9018e04d81291a66001e1aa80b5073e026c094800f02d2000c00383a1107a004c3498123016a003c3d680bb00c5026e1cf87870009002e3258645076602e40054005827a0014094800302ce004c0798153033a05941348108812b21a40bc408582da539a017ceff20ce044c82840058336000e0c7802f000608e404a809b039e0624091800505f20d84042409b8006061c04d4095839e00140c4812306c200bc001823905f223fc3db83a102790216017800302c500160808005031e00bc00180b1012a099c04240b1819a00140c48123031e073c00180b1013645dc06e88f68163000c1338152800b00140e7818902460d840c7802f000603ac08380e5016250fc511883a8203063c002817281bb548403940cd824a0204001818f00e502ee41580cd1191020e09f80ff01063b5a024c0a1009102ae7c7850d20ad0166252856f087e111c2db80fb0ab64392018c84b10ce0542002c02f000a063c0c48169024604f4094812d1306046a002c02b000604f4031801f000a004c0bf871a800b007c0028189024601640188146800b003c0c78003047201640c4812306c2001417c8163027900160af839504f6063c00181590156052c05d826f0e2e1c4403992e3000902ee42989a511c6037408080ba81bb02ec06c84af0a820372055c18f0006056413d8189072a057c9d8927f03b6248c8ff862d272a0054a1880ab134205d43a286d082eb05d405a801a81bb0f6406e4175809615020acc16902b2150c80d405980b204820b1c3a1107623cc094917702a5003e007802b039e00bc0b4813d028e046c4838166801f1e1c0074159838e261a09ccba50d4100be0d0802e822b05447e0816081df370c0f8864081c303848178ed9022e409a070c0e1012e03bc82240e19dc20384775410d829a3bfa068c757062d02be8348f0120f6044ca9f905281474bec91492d1216d028605080df02263b7a050cee9029a40b2048d1630fa9021e043903901ae40f2043c155012e41ba03dc35306a22a3202bc1a1005e066a025c0d90d49012681a8ef101de4122017c02f003d00c6a408136805f00bc3c380490062051c00181530236063c0b48993027900c601780130312048c1b0800302a612bc3c38049031e05a409e837903760e82017c191024100ae0cc8025803e00ac095802502ca04b40258031005e054a025c02b02560684090812d0026046c02581530006059c41b8e3f032612bc0a387ef0d26048a025c02502ca098c0844031801e10ac0b3838f031616f40918139026d00be015812b071a16f409b8277025a003c384802502ca0684090835f0b1a064c001818302ce053c0c2802f0ce605f42b582db01a251b2017c013095e04dc0b2812d108e1a8c0258a4925a604240d88f7a80570684090802b06c60c4413d819300a2063c09181530f72059a015c1a1024204b409b802b0092046c360805102a6064c0c7812302ce06f4913838500ad00ae09b802502ca) (q (ReplayFast.packedGroup 6 0x7c00786a28043001c80a801d8e7a0066102801f0ace2b72003c019000e03ec04b4019800e01fc00f85cb0109005e7a6850b1e89001e0878007002e006431983eb0121006600b86330122043c001862f0c5600840aa80cf206a3fcc836801d03ee41ac2f3872b0031008631980910c5618bc2e88ef11d8e3c140a48edf003a3c0c2f3872b003202a488382dc803b17142e8800b09da4d7c05386ee802f005c77d801d2a7e3ba200ec0171df6043c005801d1de20f848ea80a0803b3bc430e86211e02121c7744017821e000c00b9061003a470c7b880132a7e4124014906d0042174431180a923263fca010c00b0042194a014c5fb1a2d0076087800b000640d4024803b0c4246ac97d8ff320da004c00e80290b92196200ec0610115005e00b801d2a7e012200ec10f003e1a84005861d23a9005e04887ff24523d3c24580ae8007000c08d8f928007004c0018f8d002e00740188f8f022601fc7584031803a005ca9f401d802e000c7c68f9b019e042c75881711f1d005e0018f8d002e3ac40b88f8f091203d4795401780063e3402580eb002e3e6c2ad80570932022400d91ff040e3e0423d860f0112000c7c6804b1f2e00fc7ce8f570bca035423f401780063e342128f8f009603ac24c92ff01e212247954003803a005c00980031d6202dc7ce401d802e0ee424c814d013e0fbc758400f803a003c2244017802e3e6c0658f0c802f03ec24c80171f363ac4009803b08ba00c48a2404b8026108c21e843b1d6201447c78f9b1b6a36e402584731e1a0d047ce404b8026012c26480808097158421d8f9b08463e3c306801308ba10d47c9805100c602c46da86b109963e843578f9f0bce1cac04a8150807f012c01f816f0c6600747cb8eb11f26033c00983c7286204cc87591e105623e8434d8731171900fe758803f23fe3e0201fcf93019e108c01f8f8c80973ac411180d7000e3e5a021c0a7036900860258043004100e6087802b00d601ec3ba8011156600e402c807880f700ac5598ac300f6023455c806b05ee2aea046c011021e004c61f8a8880f7043c03cc00d02b501ae0258ac080b302d40098ac30f322abc3508309031900e603d812f148500a600f8081013600e401480b501fd00a60408079010203742b3809b007202d400d864700ba17ec051846f00b20014015808d0f32535405d858301c619cc06280c7021201aca1889a5005101ae15f82f902b60494035408d813600e42b38081016a006c02e85fb0796268c01581b506420374323871d014611bc02c8127252a02340524081800e020409540a98102026c01c80908103007c04180b508760202052c15b01e62c2204dc01f0132172c08d807f0101026608780838016020a040c6470c9a026203fc43f0152010e021810e80f301fc0754039803e020401c80790136109421780e08147015c14b845701f9026e89b8038810303ec04091ff0051026602b85368103020442b80c7010200e4211807925fe03aa040c03900f2026411d8081086247fc281409980f2015c31084250bfa14da01cc03923e654fc8d58502807354fc8d580388107010c2a2408181f60072036c00b24ed0176225808280ab02ac826404b8ace002c08740218a8a043a006c02b0042009406c800d0132040c0608012801b0204025864d020e053c025800d008b000c009400d8096193406c80210102041c2b3800d063e03e443081030026117406381c3024e0114027cad702822aa2022cf871efe3de402e8f2880430204025864d020e159c18f80110c8e03a407c804501ca4afc19b832d067200844b080552406013a02ac02f1316502a022c0f9008a00944b040458096191c022815701b21a8432685d7035a0604040801101d203e4027802f260e0094010404f810203a406c80dd01ea0f7a023d0db028647b4069404581b21a94350864d13a10066305863b22b201b2005c00700161d5c04d80b9003207fc02290611de2055405f9034808b011c05f8044808f05340a48efa808b3b7c067903e8033002c04d80070eae024405c812d0089002e003812b0136004c005953f2ad2012200bcf9302923e6a005c013003e002c00380a3013602e40d4804f0121002e012809b01724ee402a80150032005c8e1929701a202a43a880070056040c07687f5003e002c052919f008e049c56340a38172026c05f409f82223e3a022c045013e037c0a4904e808b40d402290608123274c091809102263bea048c10b0245010e00980430121027e81a902d021640fa048c091012f004c08d84788123024408d80b12a7e0482048c0fb023602c402480430025021608d8084808b039c82440438086172c00f404387a2046c05c80b10cb6196430e86a0805f00bc016c01f008600b404d80b1023600ac00881330d4a0c840da843b085e01147ae9001200e00dc2f7806501862fa40b04045826602dc7ad8fff00ca030c01b815110d61f144ee4043805a026c058811b0056004409986a5064206d421d8ea91d9a3b2423185ef008a0452016c0b1005a0044099402d805e026c08d8013003e00ac2e5842f064206d40168f60805f10f407d823b002500b677f9051005e004c00280910f7a1eec3df90d90fb2219c021802d2ab21174032801f0ca205447e58f911b9e07ec8198ac715ba10ec15580250056037482d80c515522b3c0ad850b1516) (ReplayFast.packedGroup 5 0x1c77840018012000404480990236007c00980050d4a02640088025003e159c006811b0042000c8e289c28013002408d90148013004c00f802b0132159c0da879900220224002800d004a080c0cf40018002022404c8013000a002404c8011004a007c2b3800d0112046c01680a7033e080c80a400981320224009800500ae007c2b3800d000204ec08d801b00ba00941e580730022156c004925f1f9607ec0cf8047009d002606380268003022408d801903f63f2c000800f0016007400a805b0a26014c004811900560c7c19082a9138601d49e7401d801e046c00c81fb1f96026408d801f00261a9421d81b924bd003e08d801903f63f2c044800f0132006c02e8857004a007c009800d018e0b8c08180a50a1601f200cc089023600640199311006a00dc00e801b2516497c1158f0a803b026408d80b100224ae47b84019801e019404c808f0f76452c00c801c804300ac00983210f32067a00ec099003e00340ad82f9005600945548acf002214d454540198a2a185c0ae400f82364122003c031021e011400c811b006203ec087800720be4184790800f000600a4010806708924124034860d02ba21543e991030aca3f2c46694370f423dc4144906b007a041426b811e801f00c409d811b004a043c00f800d0d4600e4447815a800f0064003803f023600c4007810e800f046c018810f01ea001c00c800f021e00ac08d8489209a008c00e900c804741340648feb01de1ca439891dd20ad006608d803101ea3d24011800700323d3a011c0310045006608d803101ea3d2407d8025021e18cc02484271e8a0064020814e803318cc0878f41295a0062020cf4d01920b9479f8f5503e201c4409403181ea00c4041843d088e046c07d804b20c240d47a48f210186027402085e90236058442587c90166419a025c48900933d3c78380cb1e8500c60418431087a111c08d9049205a413c065803080470114087401781f603c410c8ee8800f00a402480170006001c7a28f4d1e7e01bc30681f11bc6204c42d88591eaa203c45b91df298246544508f4100460b149848f52800f00a40038049002e12247f5904d0c1e07c46e180ef0d2a1cdc39e88af20aa40340b587a10bd6190a024c0290091005e014801700933d3c01fc489209d005e0148007089201dc3fe8003007e01247a2801700de1834243815d1ea221543149103052615940564049807e00a4003844900ee1ff44df8025009212240258fc90c062084314848b20a5012e0fe81c101b62f32024c0770ffa00a424480550e664e54056823d038100fe01f80fb1e0d00fe0148489006303ec78e4029800e10b4219800f884e))) (q (ReplayFast.packedGroup 2 0x7ec049400b813204a40438fb08013000404c801f001a056c2b38011004a046c0cf92fd002e12240fd8fc8800b026400f86090006030406381c301e2172c08d8567001a1174008802500da00bc21d80010f3205440cf886b002e1f140fd805f13ba00ec7e140038b960264080823b087603aa000c0010236) (q (ReplayFast.packedGroup 1 0x159c22e802b0022009408d80070b96182430e800301e2031c06081c3000a033401c84250002054443587c500121e640218321009a002c2448ea11e5e) (ReplayFast.packedGroup 0 0x26046c00f86a10132000405883c7017900063398099003e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35765 : (runProg 6 (evenMask 217) (s35765,get4 s35765 0) p35765).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3899 := (m.poolC true [11] [16, 32] 1 0 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [12, 60] 1 0 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [63] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h24 h39 h46 h56 h64 h72 h76 h80 h84 h88 h103 h107 h118 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s35765 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3495,Z7689,(R u1 Z3 1)⟩,⟨Z1004,Z4436,Z1004,Z1004⟩,⟨Z1824,(R Z5358 u84 84),Z1824,Z1824⟩,⟨(R u113 Z2557 113),Z6512,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z128 65),Z3725,(R (R (R Z7848 u64 64) u118 118) u128 128),(R u65 Z128 65)⟩,⟨(R u93 Z1292 93),Z4726,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u39 Z1978 39),Z5580,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨Z2815,Z6668,Z2815,Z2815⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),(R (R Z3899 u12 12) u76 76),(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨Z1418,(R (R Z4968 u12 12) u76 76),Z1418,Z1418⟩,⟨Z2188,Z5986,Z2188,Z2188⟩,⟨Z3006,(R (R Z6880 u64 64) u128 128),Z3006,Z3006⟩⟩,⟨⟨(R u80 Z757 80),Z4124,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u29 Z1565 29),(R (R (R Z5045 u12 12) u76 76) u107 107),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2381,Z6156,Z2381,Z2381⟩,⟨(R Z3207 u128 128),(R (R Z7331 u64 64) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3555,(R (R Z7729 u64 64) u128 128),(R u65 Z25 65)⟩,⟨(R u24 Z1098 24),Z4512,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1845,(R (R Z5397 u84 84) u107 107),Z1845,Z1845⟩,⟨(R u113 Z2604 113),(R Z6552 u118 118),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3763,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1335,(R (R (R Z4917 u12 12) u56 56) u76 76),Z1335,Z1335⟩,⟨Z2041,(R Z5721 u56 56),Z2041,Z2041⟩,⟨(R (R (R Z2890 u88 88) u118 118) u128 128),Z6737,(R (R (R Z2890 u88 88) u118 118) u128 128),(R (R (R Z2890 u88 88) u118 118) u128 128)⟩⟩,⟨⟨Z491,(R (R Z4067 u12 12) u76 76),Z491,Z491⟩,⟨(R (R Z1465 u76 76) u84 84),(R (R Z4986 u12 12) u76 76),(R (R Z1465 u76 76) u84 84),(R (R Z1465 u76 76) u84 84)⟩,⟨Z2243,Z6024,Z2243,Z2243⟩,⟨(R Z3048 u107 107),(R (R Z7015 u64 64) u128 128),(R Z3048 u107 107),(R Z3048 u107 107)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4188,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5087 u84 84),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨Z2435,Z6244,Z2435,Z2435⟩,⟨Z3320,(R (R Z7397 u64 64) u128 128),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3618,(R (R (R Z7762 u64 64) u118 118) u128 128),(R u1 Z42 1)⟩,⟨(R u24 Z1151 24),Z4604,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z1861,Z5426,Z1861,Z1861⟩,⟨(R Z2653 u56 56),Z6588,(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨(R u72 Z286 72),Z3813,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1358,(R (R Z4934 u12 12) u76 76),Z1358,Z1358⟩,⟨(R u45 Z2096 45),(R Z5807 u56 56),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2959,Z6807,Z2959,Z2959⟩⟩,⟨⟨Z529,(R (R Z4084 u12 12) u76 76),Z529,Z529⟩,⟨(R u93 Z1494 93),(R (R Z5003 u12 12) u76 76),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R Z2290 u76 76) u107 107),Z6070,(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨(R Z3075 u64 64),(R (R Z7127 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R Z931 u84 84),(R Z4276 u84 84),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1735,Z5173,Z1735,Z1735⟩,⟨(R u49 Z2502 49),Z6362,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3355,Z7525,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3675,(R (R Z7807 u64 64) u128 128),(R u1 Z90 1)⟩,⟨Z1200,(R Z4682 u107 107),Z1200,Z1200⟩,⟨Z1934,(R Z5497 u107 107),Z1934,Z1934⟩,⟨Z2705,(R (R Z6626 u64 64) u128 128),Z2705,Z2705⟩⟩,⟨⟨(R u72 Z329 72),Z3861,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1394,(R (R (R Z4951 u12 12) u76 76) u84 84),Z1394,Z1394⟩,⟨(R Z2161 u46 46),Z5867,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z2986,Z6848,Z2986,Z2986⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R (R Z4106 u12 12) u56 56) u76 76),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1510 29),(R (R Z5022 u12 12) u76 76),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2322 109),Z6118,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3103 u128 128),(R Z7243 u118 118),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R Z986 u84 84),Z4336,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1765,(R Z5307 u56 56),Z1765,Z1765⟩,⟨(R u113 Z2521 113),Z6424,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3451,(R (R Z7566 u64 64) u128 128),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3501,Z7698,(R u1 Z8 1)⟩,⟨Z1009,(R Z4447 u107 107),Z1009,Z1009⟩,⟨Z1828,(R (R Z5367 u84 84) u107 107),Z1828,Z1828⟩,⟨(R u49 Z2576 49),Z6524,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z141,Z3732,Z141,Z141⟩,⟨Z1307,(R (R Z4904 u12 12) u76 76),Z1307,Z1307⟩,⟨(R u39 Z1984 39),Z5633,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z2822,(R Z6680 u118 118),Z2822,Z2822⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4052 u12 12) u76 76),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1426,(R (R (R Z4973 u12 12) u76 76) u107 107),Z1426,Z1426⟩,⟨Z2197,Z5994,Z2197,Z2197⟩,⟨Z3018,Z6906,Z3018,Z3018⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z4136,(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R u29 Z1569 29),(R (R Z5049 u12 12) u76 76),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2385 45),(R (R Z6168 u64 64) u128 128),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R Z3232 u64 64),Z7351,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3575,Z7734,(R u65 Z29 65)⟩,⟨(R u24 Z1108 24),(R Z4531 u107 107),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1849,(R (R Z5405 u84 84) u107 107),Z1849,Z1849⟩,⟨(R u113 Z2614 113),Z6564,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z247,Z3769,Z247,Z247⟩,⟨Z1344,(R (R (R Z4921 u12 12) u76 76) u84 84),Z1344,Z1344⟩,⟨(R u72 Z2069 72),Z5746,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R u49 Z2895 49),Z6753,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z503,(R (R Z4071 u12 12) u76 76),Z503,Z503⟩,⟨(R u29 Z1475 29),(R (R Z4990 u12 12) u76 76),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2248,Z6034,Z2248,Z2248⟩,⟨Z3052,Z7057,Z3052,Z3052⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4204,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5100,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),Z6268,(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨Z3326,Z7495,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3633,(R (R Z7775 u64 64) u128 128),(R u65 Z62 65)⟩,⟨(R u24 Z1155 24),Z4620,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1865,Z5459,Z1865,Z1865⟩,⟨Z2662,(R (R Z6599 u64 64) u128 128),Z2662,Z2662⟩⟩,⟨⟨Z291,Z3818,Z291,Z291⟩,⟨Z1369,(R (R (R Z4938 u12 12) u76 76) u84 84),Z1369,Z1369⟩,⟨(R u109 Z2128 109),(R Z5841 u107 107),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2967,Z6829,Z2967,Z2967⟩⟩,⟨⟨Z550,(R (R Z4093 u12 12) u76 76),Z550,Z550⟩,⟨(R u93 Z1498 93),(R (R (R Z5008 u12 12) u56 56) u76 76),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R Z2294 u76 76),Z6080,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3082,(R (R Z7151 u64 64) u128 128),Z3082,Z3082⟩⟩,⟨⟨Z936,(R Z4302 u84 84),Z936,Z936⟩,⟨Z1750,Z5184,Z1750,Z1750⟩,⟨(R u113 Z2508 113),Z6378,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3375,(R (R Z7538 u64 64) u128 128),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3694,(R (R Z7814 u64 64) u128 128),(R u1 Z100 1)⟩,⟨(R u24 Z1212 24),(R Z4687 u107 107),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z1943,Z5507,Z1943,Z1943⟩,⟨Z2742,(R Z6636 u118 118),Z2742,Z2742⟩⟩,⟨⟨Z340,Z3874,Z340,Z340⟩,⟨Z1402,(R (R Z4955 u12 12) u76 76),Z1402,Z1402⟩,⟨Z2171,Z5926,Z2171,Z2171⟩,⟨Z2990,(R (R Z6855 u64 64) u128 128),Z2990,Z2990⟩⟩,⟨⟨(R (R Z694 u16 16) u46 46),(R (R Z4110 u12 12) u76 76),(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R u93 Z1530 93),(R (R Z5026 u12 12) u76 76),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2326 109),Z6130,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7250,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z992,Z4362,Z992,Z992⟩,⟨Z1789,(R Z5318 u84 84),Z1789,Z1789⟩,⟨(R u49 Z2525 49),(R Z6432 u118 118),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3456,(R (R Z7587 u64 64) u128 128),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3519,Z7706,(R u1 Z16 1)⟩,⟨(R u93 Z1070 93),Z4468,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1832,(R Z5375 u84 84),Z1832,Z1832⟩,⟨(R u49 Z2586 49),Z6534,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z165 u12 12),Z3738,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1321,(R (R Z4908 u12 12) u76 76),Z1321,Z1321⟩,⟨(R u39 Z1998 39),Z5645,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R Z2836 u103 103),Z6696,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4056 u12 12) u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1440,(R (R Z4977 u12 12) u76 76),Z1440,Z1440⟩,⟨Z2205,Z6004,Z2205,Z2205⟩,⟨Z3029,Z6952,Z3029,Z3029⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z4156,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u93 Z1583 93),(R (R (R Z5053 u12 12) u56 56) u76 76),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2395 45),Z6196,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R Z3258 u128 128),(R Z7372 u118 118),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3589,Z7742,(R u65 Z34 65)⟩,⟨(R Z1142 u88 88),Z4556,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1853,(R Z5410 u84 84),Z1853,Z1853⟩,⟨Z2626,Z6570,Z2626,Z2626⟩⟩,⟨⟨(R Z269 u8 8),Z3794,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1349,(R (R Z4925 u12 12) u76 76),Z1349,Z1349⟩,⟨Z2073,(R Z5774 u107 107),Z2073,Z2073⟩,⟨(R u113 Z2933 113),(R (R Z6778 u64 64) u128 128),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z4075 u12 12) u76 76),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u93 Z1486 93),(R (R Z4995 u12 12) u76 76),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2256,Z6046,Z2256,Z2256⟩,⟨Z3060,Z7085,Z3060,Z3060⟩⟩,⟨⟨Z894,Z4244,Z894,Z894⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5143,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u80 Z2474 80),Z6284,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3333,Z7513,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3641,(R (R (R Z7790 u64 64) u118 118) u128 128),(R u65 Z66 65)⟩,⟨Z1186,(R Z4660 u56 56),Z1186,Z1186⟩,⟨Z1869,(R Z5469 u56 56),Z1869,Z1869⟩,⟨Z2671,Z6606,Z2671,Z2671⟩⟩,⟨⟨Z300,Z3843,Z300,Z300⟩,⟨Z1381,(R (R (R Z4942 u12 12) u76 76) u84 84),Z1381,Z1381⟩,⟨Z2146,Z5852,Z2146,Z2146⟩,⟨Z2975,(R Z6834 u118 118),Z2975,Z2975⟩⟩,⟨⟨(R (R Z562 u76 76) u107 107),(R (R (R Z4097 u12 12) u76 76) u107 107),(R (R Z562 u76 76) u107 107),(R (R Z562 u76 76) u107 107)⟩,⟨(R u29 Z1502 29),(R (R Z5012 u12 12) u76 76),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2314 109),Z6088,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3092,(R (R Z7169 u64 64) u128 128),Z3092,Z3092⟩⟩,⟨⟨Z960,(R Z4312 u84 84),Z960,Z960⟩,⟨Z1755,Z5211,Z1755,Z1755⟩,⟨(R u113 Z2512 113),(R (R Z6398 u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3412,Z7548,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3708,(R (R Z7822 u64 64) u128 128),(R u1 Z104 1)⟩,⟨(R (R u24 (R Z1226 u8 8) 24) u56 56),(R Z4694 u56 56),(R (R u24 (R Z1226 u8 8) 24) u56 56),(R (R u24 (R Z1226 u8 8) 24) u56 56)⟩,⟨Z1963,Z5530,Z1963,Z1963⟩,⟨(R Z2757 u56 56),(R (R Z6649 u64 64) u128 128),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z3879,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨Z1409,(R (R (R Z4960 u12 12) u76 76) u107 107),Z1409,Z1409⟩,⟨Z2178,Z5954,Z2178,Z2178⟩,⟨Z2994,(R (R Z6862 u64 64) u128 128),Z2994,Z2994⟩⟩,⟨⟨Z714,(R (R Z4114 u12 12) u76 76),Z714,Z714⟩,⟨(R u93 Z1534 93),(R (R Z5037 u12 12) u76 76),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2358 109),Z6138,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7271 u64 64) u128 128),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u24 Z996 24),Z4380,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R Z1815 u107 107),(R Z5330 u84 84),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u49 Z2529 49),Z6440,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3463,(R Z7607 u118 118),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3546,Z7716,(R u65 Z21 65)⟩,⟨(R u93 Z1083 93),(R Z4492 u107 107),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1836,(R Z5380 u84 84),Z1836,Z1836⟩,⟨(R u49 Z2590 49),Z6544,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u72 Z180 72),Z3758,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1328,(R (R Z4912 u12 12) u76 76),Z1328,Z1328⟩,⟨Z2030,Z5699,Z2030,Z2030⟩,⟨Z2872,(R (R Z6708 u64 64) u128 128),Z2872,Z2872⟩⟩,⟨⟨Z465,(R (R Z4063 u12 12) u76 76),Z465,Z465⟩,⟨(R (R Z1460 u76 76) u84 84),(R (R Z4981 u12 12) u76 76),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨Z2211,(R Z6012 u118 118),Z2211,Z2211⟩,⟨Z3038,Z6994,Z3038,Z3038⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R Z4176 u56 56),(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u93 Z1593 93),Z5068,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2411 109),(R Z6216 u118 118),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3263,(R Z7383 u118 118),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3613,(R Z7749 u118 118),(R u1 Z38 1)⟩,⟨(R Z1146 u118 118),Z4580,(R Z1146 u118 118),(R Z1146 u118 118)⟩,⟨Z1857,(R (R Z5414 u56 56) u84 84),Z1857,Z1857⟩,⟨(R Z2649 u56 56),Z6580,(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨(R u72 Z277 72),Z3800,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1354,(R (R Z4930 u12 12) u76 76),Z1354,Z1354⟩,⟨(R Z2077 u103 103),Z5781,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨Z2947,Z6797,Z2947,Z2947⟩⟩,⟨⟨(R Z511 u76 76),(R (R Z4079 u12 12) u76 76),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u93 Z1490 93),(R (R Z4999 u12 12) u76 76),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2279,Z6062,Z2279,Z2279⟩,⟨Z3067,Z7091,Z3067,Z3067⟩⟩,⟨⟨Z927,(R Z4254 u84 84),Z927,Z927⟩,⟨Z1712,(R Z5151 u107 107),Z1712,Z1712⟩,⟨(R u49 Z2490 49),(R (R Z6292 u64 64) u128 128),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3341,Z7519,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3649,Z7797,(R u65 Z70 65)⟩,⟨(R Z1196 u88 88),Z4668,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z1906 109),Z5480,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2678 u84 84),Z6616,(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨(R u39 Z318 39),Z3854,(R u39 Z318 39),(R u39 Z318 39)⟩,⟨Z1385,(R (R (R Z4947 u12 12) u76 76) u84 84),Z1385,Z1385⟩,⟨Z2156,(R (R Z5859 u56 56) u107 107),Z2156,Z2156⟩,⟨Z2982,Z6840,Z2982,Z2982⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4101 u12 12) u76 76),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1506 29),(R (R (R Z5017 u12 12) u56 56) u76 76),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2318 109),(R (R Z6098 u64 64) u128 128),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3099 u128 128),Z7204,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z981,Z4320,Z981,Z981⟩,⟨Z1760,Z5261,Z1760,Z1760⟩,⟨(R u113 Z2516 113),Z6410,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3422,(R (R Z7556 u64 64) u128 128),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3718,(R (R Z7832 u64 64) u128 128),(R u65 Z118 65)⟩,⟨Z1278,(R Z4714 u56 56),Z1278,Z1278⟩,⟨(R Z1973 u118 118),(R Z5547 u56 56),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u39 Z2803 39),(R Z6656 u118 118),(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z3883,(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨Z1413,(R (R Z4964 u12 12) u76 76),Z1413,Z1413⟩,⟨Z2184,Z5968,Z2184,Z2184⟩,⟨Z2998,(R Z6869 u118 118),Z2998,Z2998⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4118 u12 12) u76 76),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1555 29),(R (R Z5041 u12 12) u76 76),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2362 109),Z6148,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R (R Z3181 u46 46) u64 64),Z7309,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u24 Z1000 24),Z4412,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1820,(R Z5345 u84 84),Z1820,Z1820⟩,⟨(R u113 Z2550 113),Z6496,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3488,(R Z7618 u118 118),Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3496,Z7690,(R u1 Z5 1)⟩,⟨(R u24 Z1006 24),Z4443,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1825,(R Z5360 u84 84),Z1825,Z1825⟩,⟨(R u113 Z2558 113),(R Z6516 u118 118),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z129 65),Z3726,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1293 93),Z4728,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u39 Z1980 39),(R Z5604 u56 56),(R u39 Z1980 39),(R u39 Z1980 39)⟩,⟨Z2817,(R (R Z6672 u64 64) u128 128),Z2817,Z2817⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),(R Z3958 u56 56),(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨Z1420,(R (R Z4969 u12 12) u76 76),Z1420,Z1420⟩,⟨Z2191,Z5988,Z2191,Z2191⟩,⟨Z3009,(R (R Z6882 u64 64) u128 128),Z3009,Z3009⟩⟩,⟨⟨(R u80 Z759 80),(R Z4128 u84 84),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u29 Z1566 29),(R (R (R Z5046 u12 12) u76 76) u107 107),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2382,Z6160,Z2382,Z2382⟩,⟨(R (R Z3208 u118 118) u128 128),Z7344,(R (R Z3208 u118 118) u128 128),(R (R Z3208 u118 118) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3560,(R (R Z7731 u64 64) u128 128),(R u65 Z26 65)⟩,⟨(R u24 Z1099 24),Z4516,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1846,(R (R Z5399 u56 56) u84 84),Z1846,Z1846⟩,⟨(R u113 Z2605 113),Z6554,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3764,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1336,(R (R Z4918 u12 12) u76 76),Z1336,Z1336⟩,⟨(R (R Z2056 u8 8) u56 56),Z5724,(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨(R (R Z2891 u88 88) u128 128),(R Z6743 u118 118),(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨Z492,(R (R Z4068 u12 12) u76 76),Z492,Z492⟩,⟨(R u29 Z1468 29),(R (R (R Z4987 u12 12) u56 56) u76 76),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2244,(R (R Z6026 u64 64) u128 128),Z2244,Z2244⟩,⟨(R Z3049 u107 107),(R Z7017 u118 118),(R Z3049 u107 107),(R Z3049 u107 107)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4194,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u80 Z1644 80),Z5092,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R (R Z2456 u46 46) u64 64),Z6254,(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩,⟨Z3323,Z7490,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3619,(R (R Z7767 u64 64) u128 128),(R u1 Z43 1)⟩,⟨(R u24 Z1152 24),Z4612,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z1862,(R Z5427 u56 56),Z1862,Z1862⟩,⟨(R Z2654 u56 56),Z6592,(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨(R u72 Z287 72),Z3814,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1359,(R (R Z4935 u12 12) u76 76),Z1359,Z1359⟩,⟨Z2107,(R Z5812 u56 56),Z2107,Z2107⟩,⟨Z2962,Z6811,Z2962,Z2962⟩⟩,⟨⟨Z530,(R (R Z4086 u12 12) u76 76),Z530,Z530⟩,⟨(R u93 Z1495 93),(R (R Z5005 u12 12) u76 76),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2291 u76 76) u107 107),Z6074,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨(R Z3077 u64 64),(R (R Z7136 u64 64) u128 128),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R Z932 u84 84),(R Z4280 u84 84),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1736,(R Z5180 u107 107),Z1736,Z1736⟩,⟨(R u49 Z2505 49),Z6366,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3357,(R (R Z7530 u64 64) u128 128),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3680,(R Z7808 u118 118),(R u1 Z91 1)⟩,⟨(R u24 Z1202 24),(R Z4683 u107 107),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z1936,(R Z5499 u56 56),Z1936,Z1936⟩,⟨(R u113 Z2719 113),(R (R Z6627 u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u72 Z331 72),Z3866,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1395,(R (R Z4952 u12 12) u76 76),Z1395,Z1395⟩,⟨(R Z2162 u46 46),Z5874,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z2987,Z6849,Z2987,Z2987⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R (R Z4107 u12 12) u56 56) u76 76),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1527 93),(R (R (R Z5023 u12 12) u76 76) u107 107),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2323 109),Z6120,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3104 u128 128),(R (R Z7247 u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z988,(R Z4354 u56 56),Z988,Z988⟩,⟨(R u39 Z1770 39),(R Z5309 u56 56),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨Z2522,Z6426,Z2522,Z2522⟩,⟨Z3452,Z7580,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3503,Z7703,(R u1 Z9 1)⟩,⟨Z1042,(R Z4448 u107 107),Z1042,Z1042⟩,⟨Z1829,(R Z5368 u84 84),Z1829,Z1829⟩,⟨(R u49 Z2577 49),Z6528,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R (R Z162 u8 8) u12 12),Z3733,(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,⟨Z1310,(R (R (R Z4905 u12 12) u76 76) u84 84),Z1310,Z1310⟩,⟨(R u39 Z1987 39),(R Z5634 u56 56),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨Z2828,(R (R (R Z6686 u64 64) u118 118) u128 128),Z2828,Z2828⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4053 u12 12) u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1428,(R (R Z4974 u12 12) u76 76),Z1428,Z1428⟩,⟨Z2198,Z5996,Z2198,Z2198⟩,⟨Z3021,Z6909,Z3021,Z3021⟩⟩,⟨⟨(R u80 Z806 80),Z4140,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u93 Z1580 93),(R (R Z5050 u12 12) u76 76),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2386 45),Z6182,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R Z3234 u64 64),(R (R Z7352 u64 64) u128 128),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3581,Z7735,(R u65 Z30 65)⟩,⟨(R u24 Z1111 24),(R Z4532 u107 107),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1850,(R (R Z5406 u84 84) u107 107),Z1850,Z1850⟩,⟨(R u113 Z2615 113),(R (R Z6566 u64 64) u128 128),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z256,Z3773,Z256,Z256⟩,⟨Z1345,(R (R Z4922 u12 12) u76 76),Z1345,Z1345⟩,⟨Z2070,Z5754,Z2070,Z2070⟩,⟨(R u49 Z2907 49),Z6754,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z504,(R (R Z4072 u12 12) u76 76),Z504,Z504⟩,⟨(R u29 Z1483 29),(R (R Z4991 u12 12) u76 76),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2250,Z6036,Z2250,Z2250⟩,⟨Z3054,(R (R Z7067 u64 64) u128 128),Z3054,Z3054⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4212,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5101,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),Z6272,(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩,⟨Z3327,Z7497,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3635,Z7776,(R u65 Z63 65)⟩,⟨(R u24 Z1158 24),(R Z4651 u107 107),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1866,(R Z5460 u56 56),Z1866,Z1866⟩,⟨Z2665,(R (R Z6600 u64 64) u128 128),Z2665,Z2665⟩⟩,⟨⟨Z292,Z3823,Z292,Z292⟩,⟨Z1370,(R (R (R Z4939 u12 12) u76 76) u84 84),Z1370,Z1370⟩,⟨(R Z2133 u107 107),Z5844,(R Z2133 u107 107),(R Z2133 u107 107)⟩,⟨Z2968,Z6830,Z2968,Z2968⟩⟩,⟨⟨Z555,(R (R Z4094 u12 12) u76 76),Z555,Z555⟩,⟨(R u93 Z1499 93),(R (R Z5009 u12 12) u76 76),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2302 45),(R Z6082 u118 118),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3086,(R Z7153 u118 118),Z3086,Z3086⟩⟩,⟨⟨Z941,(R Z4306 u84 84),Z941,Z941⟩,⟨Z1751,Z5186,Z1751,Z1751⟩,⟨(R u113 Z2509 113),(R Z6382 u118 118),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3378,(R (R Z7545 u64 64) u128 128),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3696,(R (R Z7816 u64 64) u128 128),(R u1 Z101 1)⟩,⟨(R (R u24 Z1223 24) u56 56),(R Z4688 u107 107),(R (R u24 Z1223 24) u56 56),(R (R u24 Z1223 24) u56 56)⟩,⟨(R Z1946 u46 46),Z5508,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2743,Z6640,Z2743,Z2743⟩⟩,⟨⟨Z343,Z3875,Z343,Z343⟩,⟨Z1406,(R (R Z4956 u12 12) u76 76),Z1406,Z1406⟩,⟨Z2174,Z5938,Z2174,Z2174⟩,⟨Z2991,Z6856,Z2991,Z2991⟩⟩,⟨⟨(R (R Z695 u16 16) u46 46),(R (R Z4111 u12 12) u76 76),(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R u93 Z1531 93),(R (R Z5027 u12 12) u76 76),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2328 109),Z6132,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7257,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z993,Z4364,Z993,Z993⟩,⟨(R (R Z1812 u103 103) u107 107),(R Z5322 u84 84),(R (R Z1812 u103 103) u107 107),(R (R Z1812 u103 103) u107 107)⟩,⟨(R u49 Z2526 49),Z6434,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3458,(R (R Z7604 u64 64) u128 128),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3521,(R Z7707 u118 118),(R u1 Z18 1)⟩,⟨(R u93 Z1076 93),Z4487,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1833,(R (R Z5376 u84 84) u107 107),Z1833,Z1833⟩,⟨(R u49 Z2587 49),Z6536,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R (R Z166 u8 8) u12 12),Z3739,(R (R Z166 u8 8) u12 12),(R (R Z166 u8 8) u12 12)⟩,⟨Z1322,(R (R Z4909 u12 12) u76 76),Z1322,Z1322⟩,⟨(R u39 Z1999 39),(R Z5693 u107 107),(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R Z2837 u103 103),(R (R Z6700 u64 64) u128 128),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4058 u12 12) u76 76) u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1443,(R (R Z4978 u12 12) u76 76),Z1443,Z1443⟩,⟨Z2206,Z6006,Z2206,Z2206⟩,⟨Z3030,(R (R Z6958 u64 64) u128 128),Z3030,Z3030⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z4164,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R u93 Z1590 93),(R (R Z5054 u12 12) u76 76),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6200,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨(R Z3259 u128 128),(R (R Z7376 u64 64) u128 128),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨Z35,Z3591,(R Z7743 u118 118),Z35⟩,⟨(R (R Z1143 u88 88) u118 118),Z4564,(R (R Z1143 u88 88) u118 118),(R (R Z1143 u88 88) u118 118)⟩,⟨Z1854,(R Z5411 u84 84),Z1854,Z1854⟩,⟨Z2628,Z6572,Z2628,Z2628⟩⟩,⟨⟨(R Z270 u8 8),Z3795,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1350,(R (R Z4926 u12 12) u76 76),Z1350,Z1350⟩,⟨(R u72 Z2074 72),(R (R Z5775 u56 56) u107 107),(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R u113 Z2934 113),Z6793,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z508 u76 76),(R (R Z4076 u12 12) u76 76),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u93 Z1487 93),(R (R (R Z4996 u12 12) u76 76) u107 107),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2259,Z6050,Z2259,Z2259⟩,⟨Z3061,Z7086,Z3061,Z3061⟩⟩,⟨⟨Z906,Z4248,Z906,Z906⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5144 u56 56),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u80 Z2476 80),Z6288,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3335,Z7515,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3642,(R (R Z7793 u64 64) u128 128),(R u65 Z67 65)⟩,⟨Z1187,Z4663,Z1187,Z1187⟩,⟨Z1870,Z5474,Z1870,Z1870⟩,⟨Z2675,Z6608,Z2675,Z2675⟩⟩,⟨⟨Z314,Z3847,Z314,Z314⟩,⟨Z1382,(R (R (R Z4943 u12 12) u76 76) u84 84),Z1382,Z1382⟩,⟨Z2150,(R Z5854 u107 107),Z2150,Z2150⟩,⟨Z2976,Z6837,Z2976,Z2976⟩⟩,⟨⟨(R (R Z563 u76 76) u107 107),(R (R (R Z4098 u12 12) u76 76) u107 107),(R (R Z563 u76 76) u107 107),(R (R Z563 u76 76) u107 107)⟩,⟨(R u29 Z1503 29),(R (R Z5014 u12 12) u76 76),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2315 109),Z6090,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3093,(R (R Z7171 u64 64) u128 128),Z3093,Z3093⟩⟩,⟨⟨Z962,Z4314,Z962,Z962⟩,⟨Z1756,Z5213,Z1756,Z1756⟩,⟨(R u113 Z2513 113),(R (R Z6400 u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3413,Z7549,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3710,(R (R (R Z7826 u64 64) u118 118) u128 128),(R u65 Z115 65)⟩,⟨(R (R u24 (R Z1227 u8 8) 24) u56 56),(R Z4696 u56 56),(R (R u24 (R Z1227 u8 8) 24) u56 56),(R (R u24 (R Z1227 u8 8) 24) u56 56)⟩,⟨Z1968,Z5531,Z1968,Z1968⟩,⟨Z2787,(R (R Z6650 u64 64) u128 128),Z2787,Z2787⟩⟩,⟨⟨(R u72 Z383 72),Z3880,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1410,(R (R Z4961 u12 12) u76 76),Z1410,Z1410⟩,⟨Z2180,Z5956,Z2180,Z2180⟩,⟨Z2995,Z6863,Z2995,Z2995⟩⟩,⟨⟨Z722,(R (R Z4115 u12 12) u76 76),Z722,Z722⟩,⟨(R u93 Z1535 93),(R (R (R Z5038 u12 12) u56 56) u76 76),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2359 109),Z6140,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7277 u64 64) u128 128),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z997,(R Z4400 u107 107),Z997,Z997⟩,⟨(R (R Z1817 u103 103) u107 107),(R Z5335 u84 84),(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨(R u49 Z2530 49),Z6444,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3464,(R (R Z7611 u64 64) u128 128),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3547,(R (R Z7717 u64 64) u128 128),(R u65 Z22 65)⟩,⟨Z1091,Z4502,Z1091,Z1091⟩,⟨Z1837,(R Z5381 u84 84),Z1837,Z1837⟩,⟨(R u49 Z2591 49),Z6546,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3759,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1329,(R (R Z4914 u12 12) u76 76),Z1329,Z1329⟩,⟨(R u39 Z2031 39),Z5701,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R (R Z2887 u118 118) u128 128),(R (R Z6710 u64 64) u128 128),(R (R Z2887 u118 118) u128 128),(R (R Z2887 u118 118) u128 128)⟩⟩,⟨⟨Z476,(R (R Z4064 u12 12) u76 76),Z476,Z476⟩,⟨(R Z1462 u76 76),(R (R Z4982 u12 12) u76 76),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨Z2212,Z6014,Z2212,Z2212⟩,⟨Z3043,(R (R Z7000 u64 64) u128 128),Z3043,Z3043⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z4180,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u93 Z1594 93),Z5071,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2412 109),Z6220,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3317,(R (R Z7387 u64 64) u128 128),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3614,(R (R Z7753 u64 64) u128 128),(R u1 Z39 1)⟩,⟨(R (R Z1147 u88 88) u118 118),Z4584,(R (R Z1147 u88 88) u118 118),(R (R Z1147 u88 88) u118 118)⟩,⟨Z1858,(R Z5417 u84 84),Z1858,Z1858⟩,⟨(R Z2650 u56 56),(R Z6582 u118 118),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨Z282,Z3806,Z282,Z282⟩,⟨Z1355,(R (R (R Z4931 u12 12) u76 76) u107 107),Z1355,Z1355⟩,⟨Z2083,(R Z5783 u56 56),Z2083,Z2083⟩,⟨Z2952,Z6799,Z2952,Z2952⟩⟩,⟨⟨Z512,(R (R Z4080 u12 12) u76 76),Z512,Z512⟩,⟨(R u93 Z1491 93),(R (R Z5000 u12 12) u76 76),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2280,Z6064,Z2280,Z2280⟩,⟨Z3068,Z7092,Z3068,Z3068⟩⟩,⟨⟨Z928,(R Z4256 u84 84),Z928,Z928⟩,⟨Z1723,Z5152,Z1723,Z1723⟩,⟨(R u49 Z2493 49),Z6350,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3351,(R (R Z7521 u64 64) u128 128),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3651,(R Z7798 u118 118),(R u65 Z71 65)⟩,⟨(R Z1197 u88 88),Z4672,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z1920 u103 103),(R Z5490 u56 56),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R Z2679 u84 84),Z6620,(R Z2679 u84 84),(R Z2679 u84 84)⟩⟩,⟨⟨(R u39 Z320 39),Z3855,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1386,(R (R (R (R Z4948 u12 12) u56 56) u76 76) u84 84),Z1386,Z1386⟩,⟨(R Z2157 u46 46),(R Z5860 u107 107),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z2983,Z6841,Z2983,Z2983⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4103 u12 12) u76 76),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1507 29),(R (R Z5018 u12 12) u76 76),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2319 109),(R (R Z6100 u64 64) u128 128),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3100 u128 128),Z7238,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R Z983 u84 84),Z4328,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1761,(R Z5262 u107 107),Z1761,Z1761⟩,⟨(R u113 Z2517 113),Z6412,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3424,(R (R (R Z7560 u64 64) u118 118) u128 128),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3719,(R (R Z7839 u64 64) u128 128),(R u65 Z125 65)⟩,⟨(R u93 Z1281 93),(R Z4716 u56 56),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z1974 u118 118),(R Z5555 u56 56),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2805,Z6658,Z2805,Z2805⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z3884,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨Z1414,(R (R Z4965 u12 12) u76 76),Z1414,Z1414⟩,⟨Z2185,Z5974,Z2185,Z2185⟩,⟨Z2999,(R (R Z6873 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4119 u12 12) u76 76),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1556 29),(R (R (R Z5042 u12 12) u76 76) u107 107),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2363 109),(R Z6150 u118 118),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R (R Z3182 u46 46) u64 64),Z7311,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u24 Z1001 24),Z4414,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1821,(R (R Z5348 u56 56) u84 84),Z1821,Z1821⟩,⟨(R u113 Z2551 113),Z6500,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3489,(R (R Z7622 u64 64) u128 128),Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3498,(R (R Z7696 u64 64) u128 128),(R u1 Z6 1)⟩,⟨(R u24 Z1007 24),Z4444,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1826,(R Z5361 u84 84),Z1826,Z1826⟩,⟨(R Z2574 u118 118),Z6518,(R Z2574 u118 118),(R Z2574 u118 118)⟩⟩,⟨⟨(R u65 Z130 65),Z3729,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1299 93),Z4730,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u39 Z1981 39),(R Z5613 u56 56),(R u39 Z1981 39),(R u39 Z1981 39)⟩,⟨Z2818,(R Z6674 u118 118),Z2818,Z2818⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4050 u12 12) u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1422,(R (R Z4970 u12 12) u76 76),Z1422,Z1422⟩,⟨Z2192,Z5990,Z2192,Z2192⟩,⟨Z3011,(R (R Z6883 u64 64) u128 128),Z3011,Z3011⟩⟩,⟨⟨(R u80 Z760 80),Z4130,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u29 Z1567 29),(R (R (R Z5047 u12 12) u56 56) u76 76),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2383 45),Z6164,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R Z3209 u118 118),Z7346,(R Z3209 u118 118),(R Z3209 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3564,(R (R Z7732 u64 64) u128 128),(R u65 Z27 65)⟩,⟨Z1105,Z4520,Z1105,Z1105⟩,⟨Z1847,(R (R Z5403 u84 84) u107 107),Z1847,Z1847⟩,⟨(R u113 Z2612 113),Z6556,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3765,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1341,(R (R Z4919 u12 12) u76 76),Z1341,Z1341⟩,⟨Z2067,(R Z5734 u56 56),Z2067,Z2067⟩,⟨(R (R (R Z2892 u88 88) u118 118) u128 128),(R (R Z6747 u64 64) u128 128),(R (R (R Z2892 u88 88) u118 118) u128 128),(R (R (R Z2892 u88 88) u118 118) u128 128)⟩⟩,⟨⟨Z495,(R (R Z4069 u12 12) u76 76),Z495,Z495⟩,⟨(R u29 Z1472 29),(R (R Z4988 u12 12) u76 76),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2245,(R (R Z6028 u64 64) u128 128),Z2245,Z2245⟩,⟨(R Z3050 u107 107),(R (R Z7021 u64 64) u128 128),(R Z3050 u107 107),(R Z3050 u107 107)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4196,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1654 u88 88) u128 128),Z5093,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R (R Z2457 u16 16) u46 46),Z6256,(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩,⟨Z3324,Z7492,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3620,Z7769,(R u1 Z44 1)⟩,⟨(R u24 Z1153 24),Z4615,(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨Z1863,Z5441,Z1863,Z1863⟩,⟨Z2659,Z6596,Z2659,Z2659⟩⟩,⟨⟨(R u72 Z288 72),Z3816,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1360,(R (R Z4936 u12 12) u76 76),Z1360,Z1360⟩,⟨(R u109 Z2115 109),(R (R Z5839 u56 56) u107 107),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2964,Z6812,Z2964,Z2964⟩⟩,⟨⟨Z531,(R (R Z4087 u12 12) u76 76),Z531,Z531⟩,⟨(R u93 Z1496 93),(R (R (R Z5006 u12 12) u76 76) u107 107),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R Z2292 u76 76) u107 107),Z6076,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3080,(R (R Z7144 u64 64) u128 128),Z3080,Z3080⟩⟩,⟨⟨(R Z933 u84 84),(R Z4288 u84 84),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1737,(R Z5181 u107 107),Z1737,Z1737⟩,⟨(R u113 Z2506 113),Z6368,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3359,Z7532,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3684,(R Z7809 u118 118),(R u1 Z92 1)⟩,⟨(R u24 Z1203 24),(R Z4684 u107 107),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z1937,Z5500,Z1937,Z1937⟩,⟨(R u113 Z2720 113),(R (R Z6628 u64 64) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u72 Z332 72),Z3868,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1396,(R (R Z4953 u12 12) u76 76),Z1396,Z1396⟩,⟨Z2164,Z5875,Z2164,Z2164⟩,⟨Z2988,Z6850,Z2988,Z2988⟩⟩,⟨⟨Z671,(R (R (R Z4108 u12 12) u56 56) u76 76),Z671,Z671⟩,⟨(R u93 Z1528 93),(R (R Z5024 u12 12) u76 76),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2324 109),Z6126,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3105,Z7248,Z3105,Z3105⟩⟩,⟨⟨(R u24 Z990 24),Z4358,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u39 Z1782 39),(R Z5313 u84 84),(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u49 Z2523 49),Z6428,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3454,Z7582,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3505,(R (R Z7704 u64 64) u128 128),(R u1 Z11 1)⟩,⟨(R u29 Z1044 29),Z4460,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1830,(R (R Z5369 u56 56) u84 84),Z1830,Z1830⟩,⟨(R u49 Z2578 49),(R (R Z6530 u64 64) u128 128),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R (R Z163 u8 8) u12 12),Z3735,(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨Z1311,(R (R Z4906 u12 12) u76 76),Z1311,Z1311⟩,⟨(R u39 Z1993 39),(R Z5643 u56 56),(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨Z2831,(R (R (R Z6688 u64 64) u118 118) u128 128),Z2831,Z2831⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4054 u12 12) u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1431,(R (R (R Z4975 u12 12) u56 56) u76 76),Z1431,Z1431⟩,⟨Z2199,Z5998,Z2199,Z2199⟩,⟨Z3023,(R (R Z6931 u64 64) u128 128),Z3023,Z3023⟩⟩,⟨⟨(R u80 Z807 80),Z4148,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u93 Z1581 93),(R (R (R Z5051 u12 12) u56 56) u76 76),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6184,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨(R Z3235 u64 64),(R (R Z7361 u64 64) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3582,(R (R Z7740 u64 64) u128 128),(R u65 Z31 65)⟩,⟨Z1114,Z4548,Z1114,Z1114⟩,⟨Z1851,(R (R Z5407 u84 84) u107 107),Z1851,Z1851⟩,⟨(R u113 Z2616 113),(R (R Z6567 u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z265,Z3774,Z265,Z265⟩,⟨Z1347,(R (R Z4923 u12 12) u76 76),Z1347,Z1347⟩,⟨(R u72 Z2071 72),(R Z5757 u56 56),(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R u113 Z2921 113),Z6755,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z505,(R (R Z4073 u12 12) u76 76),Z505,Z505⟩,⟨(R u93 Z1484 93),(R (R Z4992 u12 12) u76 76),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2253,Z6038,Z2253,Z2253⟩,⟨Z3055,Z7082,Z3055,Z3055⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4228,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5137,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u80 Z2468 80),(R Z6276 u118 118),(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3328,(R (R Z7500 u64 64) u128 128),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3637,(R (R Z7781 u64 64) u128 128),(R u65 Z64 65)⟩,⟨Z1164,(R Z4652 u107 107),Z1164,Z1164⟩,⟨Z1867,Z5462,Z1867,Z1867⟩,⟨Z2666,Z6602,Z2666,Z2666⟩⟩,⟨⟨Z293,Z3830,Z293,Z293⟩,⟨Z1376,(R (R (R Z4940 u12 12) u76 76) u84 84),Z1376,Z1376⟩,⟨Z2136,Z5845,Z2136,Z2136⟩,⟨Z2970,Z6831,Z2970,Z2970⟩⟩,⟨⟨(R (R Z560 u76 76) u107 107),(R (R Z4095 u12 12) u76 76),(R (R Z560 u76 76) u107 107),(R (R Z560 u76 76) u107 107)⟩,⟨Z1500,(R (R Z5010 u12 12) u76 76),Z1500,Z1500⟩,⟨(R (R u45 Z2312 45) u46 46),(R Z6084 u118 118),(R (R u45 Z2312 45) u46 46),(R (R u45 Z2312 45) u46 46)⟩,⟨Z3087,(R (R Z7157 u64 64) u128 128),Z3087,Z3087⟩⟩,⟨⟨Z957,(R Z4308 u84 84),Z957,Z957⟩,⟨Z1752,(R (R Z5202 u84 84) u107 107),Z1752,Z1752⟩,⟨(R u113 Z2510 113),Z6386,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3384,Z7546,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3704,(R (R Z7817 u64 64) u128 128),(R u1 Z102 1)⟩,⟨(R (R u24 (R Z1224 u8 8) 24) u56 56),(R Z4690 u107 107),(R (R u24 (R Z1224 u8 8) 24) u56 56),(R (R u24 (R Z1224 u8 8) 24) u56 56)⟩,⟨(R Z1948 u46 46),Z5522,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2751,Z6644,Z2751,Z2751⟩⟩,⟨⟨(R Z352 u103 103),Z3876,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1407,(R (R Z4957 u12 12) u76 76),Z1407,Z1407⟩,⟨Z2176,Z5942,Z2176,Z2176⟩,⟨Z2992,Z6857,Z2992,Z2992⟩⟩,⟨⟨(R Z696 u46 46),(R (R Z4112 u12 12) u76 76),(R Z696 u46 46),(R Z696 u46 46)⟩,⟨(R u93 Z1532 93),(R (R Z5028 u12 12) u76 76),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2356 109),Z6134,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7258,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u24 Z994 24),Z4368,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R (R Z1813 u103 103) u107 107),(R (R Z5323 u56 56) u84 84),(R (R Z1813 u103 103) u107 107),(R (R Z1813 u103 103) u107 107)⟩,⟨(R u49 Z2527 49),Z6436,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3460,Z7605,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3525,(R (R Z7711 u64 64) u128 128),(R u65 Z19 65)⟩,⟨(R u93 Z1077 93),(R Z4490 u107 107),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1834,(R (R Z5378 u56 56) u84 84),Z1834,Z1834⟩,⟨(R u49 Z2588 49),Z6538,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R (R Z167 u8 8) u12 12),Z3741,(R (R Z167 u8 8) u12 12),(R (R Z167 u8 8) u12 12)⟩,⟨Z1323,(R (R Z4910 u12 12) u76 76),Z1323,Z1323⟩,⟨(R u39 Z2001 39),(R (R Z5694 u56 56) u107 107),(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R Z2838 u103 103),Z6704,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z455,(R (R (R Z4060 u12 12) u76 76) u84 84),Z455,Z455⟩,⟨Z1446,(R (R Z4979 u12 12) u76 76),Z1446,Z1446⟩,⟨Z2209,Z6008,Z2209,Z2209⟩,⟨Z3032,(R Z6987 u118 118),Z3032,Z3032⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),(R Z4168 u107 107),(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨(R u93 Z1591 93),(R (R Z5055 u12 12) u76 76),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z6208,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨(R Z3260 u128 128),(R Z7378 u118 118),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3595,(R (R Z7747 u64 64) u128 128),(R u1 Z36 1)⟩,⟨(R (R Z1144 u88 88) u118 118),(R Z4568 u107 107),(R (R Z1144 u88 88) u118 118),(R (R Z1144 u88 88) u118 118)⟩,⟨Z1855,(R (R Z5412 u56 56) u84 84),Z1855,Z1855⟩,⟨Z2642,Z6576,Z2642,Z2642⟩⟩,⟨⟨(R u72 Z275 72),Z3797,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1351,(R (R Z4927 u12 12) u76 76),Z1351,Z1351⟩,⟨(R u72 Z2075 72),(R Z5776 u107 107),(R u72 Z2075 72),(R u72 Z2075 72)⟩,⟨Z2942,Z6795,Z2942,Z2942⟩⟩,⟨⟨(R Z509 u76 76),(R (R Z4077 u12 12) u76 76),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u93 Z1488 93),(R (R Z4997 u12 12) u76 76),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R Z2266 u12 12),Z6052,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3062,Z7088,Z3062,Z3062⟩⟩,⟨⟨Z907,Z4250,Z907,Z907⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5146,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u80 Z2479 80),(R (R Z6290 u64 64) u128 128),(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3337,Z7516,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3644,(R (R Z7795 u64 64) u128 128),(R u65 Z68 65)⟩,⟨Z1193,Z4664,Z1193,Z1193⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z5475 u107 107),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R Z2676 u84 84),(R Z6610 u118 118),(R Z2676 u84 84),(R Z2676 u84 84)⟩⟩,⟨⟨(R u39 Z315 39),Z3848,(R u39 Z315 39),(R u39 Z315 39)⟩,⟨Z1383,(R (R (R Z4945 u12 12) u76 76) u84 84),Z1383,Z1383⟩,⟨Z2151,(R Z5856 u107 107),Z2151,Z2151⟩,⟨Z2978,(R (R Z6838 u64 64) u128 128),Z2978,Z2978⟩⟩,⟨⟨(R Z564 u107 107),(R (R (R Z4099 u12 12) u76 76) u107 107),(R Z564 u107 107),(R Z564 u107 107)⟩,⟨(R u29 Z1504 29),(R (R (R Z5015 u12 12) u76 76) u107 107),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2316 109),Z6092,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3094,(R (R Z7172 u64 64) u128 128),Z3094,Z3094⟩⟩,⟨⟨Z979,Z4316,Z979,Z979⟩,⟨Z1758,Z5230,Z1758,Z1758⟩,⟨(R u113 Z2514 113),Z6406,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3417,(R (R Z7551 u64 64) u128 128),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3715,(R (R Z7829 u64 64) u128 128),(R u65 Z116 65)⟩,⟨Z1254,(R Z4709 u56 56),Z1254,Z1254⟩,⟨(R Z1971 u118 118),Z5537,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u39 Z2801 39),(R (R Z6651 u64 64) u128 128),(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z3881,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨Z1411,(R (R (R Z4962 u12 12) u56 56) u76 76),Z1411,Z1411⟩,⟨Z2182,Z5960,Z2182,Z2182⟩,⟨Z2996,(R Z6864 u118 118),Z2996,Z2996⟩⟩,⟨⟨Z724,(R (R Z4116 u12 12) u76 76),Z724,Z724⟩,⟨(R u93 Z1536 93),(R (R Z5039 u12 12) u76 76),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2360 109),Z6144,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3158,(R Z7278 u118 118),Z3158,Z3158⟩⟩,⟨⟨Z998,Z4402,Z998,Z998⟩,⟨Z1818,(R (R Z5336 u56 56) u84 84),Z1818,Z1818⟩,⟨(R u49 Z2531 49),(R (R Z6448 u64 64) u128 128),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3465,(R Z7613 u118 118),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3550,(R (R Z7722 u64 64) u128 128),(R u65 Z23 65)⟩,⟨Z1095,Z4504,Z1095,Z1095⟩,⟨Z1838,(R Z5385 u84 84),Z1838,Z1838⟩,⟨(R u113 Z2602 113),Z6548,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3760,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1330,(R (R (R Z4915 u12 12) u76 76) u107 107),Z1330,Z1330⟩,⟨(R u39 Z2032 39),Z5708,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R (R (R Z2888 u88 88) u118 118) u128 128),(R (R Z6712 u64 64) u128 128),(R (R (R Z2888 u88 88) u118 118) u128 128),(R (R (R Z2888 u88 88) u118 118) u128 128)⟩⟩,⟨⟨Z478,(R (R Z4065 u12 12) u76 76),Z478,Z478⟩,⟨(R (R Z1463 u76 76) u84 84),(R (R Z4984 u12 12) u76 76),(R (R Z1463 u76 76) u84 84),(R (R Z1463 u76 76) u84 84)⟩,⟨Z2214,Z6016,Z2214,Z2214⟩,⟨(R Z3046 u107 107),(R (R Z7008 u64 64) u128 128),(R Z3046 u107 107),(R Z3046 u107 107)⟩⟩,⟨⟨Z830,Z4184,Z830,Z830⟩,⟨(R u93 Z1595 93),(R Z5083 u84 84),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2424 109),(R (R Z6232 u64 64) u128 128),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3318,(R (R (R Z7391 u64 64) u118 118) u128 128),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3615,(R Z7754 u118 118),(R u1 Z40 1)⟩,⟨Z1148,Z4588,Z1148,Z1148⟩,⟨Z1859,Z5419,Z1859,Z1859⟩,⟨(R Z2651 u56 56),(R Z6584 u118 118),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R u72 Z284 72),Z3810,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1356,(R (R Z4932 u12 12) u76 76),Z1356,Z1356⟩,⟨(R u45 Z2084 45),(R Z5785 u56 56),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2953,(R Z6801 u118 118),Z2953,Z2953⟩⟩,⟨⟨Z524,(R (R Z4082 u12 12) u76 76),Z524,Z524⟩,⟨(R u93 Z1492 93),(R (R Z5001 u12 12) u76 76),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2282,Z6066,Z2282,Z2282⟩,⟨Z3072,(R (R Z7094 u64 64) u128 128),Z3072,Z3072⟩⟩,⟨⟨Z929,(R Z4262 u84 84),Z929,Z929⟩,⟨Z1733,(R Z5153 u56 56),Z1733,Z1733⟩,⟨(R u49 Z2495 49),Z6352,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3352,Z7522,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z88,Z3652,Z7800,Z88⟩,⟨(R Z1198 u88 88),(R (R Z4677 u56 56) u107 107),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1924,Z5493,Z1924,Z1924⟩,⟨(R Z2680 u84 84),Z6624,(R Z2680 u84 84),(R Z2680 u84 84)⟩⟩,⟨⟨(R Z321 u8 8),Z3857,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1388,(R (R (R Z4949 u12 12) u76 76) u84 84),Z1388,Z1388⟩,⟨(R Z2158 u46 46),(R Z5864 u56 56),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨Z2984,Z6842,Z2984,Z2984⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4104 u12 12) u76 76),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1508 29),(R (R Z5019 u12 12) u76 76),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2320 109),Z6108,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3101 u128 128),Z7240,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R Z984 u84 84),Z4333,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1762,(R Z5271 u107 107),Z1762,Z1762⟩,⟨(R u113 Z2518 113),Z6416,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3427,Z7562,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3722,(R (R Z7842 u64 64) u128 128),(R u65 Z126 65)⟩,⟨(R u93 Z1286 93),(R Z4720 u56 56),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z1975 u118 118),Z5558,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u39 Z2807 39),Z6660,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R u72 Z392 72),Z3885,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1415,(R (R Z4966 u12 12) u76 76),Z1415,Z1415⟩,⟨Z2186,Z5978,Z2186,Z2186⟩,⟨Z3000,(R Z6874 u118 118),Z3000,Z3000⟩⟩,⟨⟨Z750,(R (R Z4120 u12 12) u76 76),Z750,Z750⟩,⟨(R u29 Z1557 29),(R (R (R (R Z5043 u12 12) u56 56) u76 76) u107 107),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2364 109),(R Z6152 u118 118),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R (R Z3205 u118 118) u128 128),(R (R Z7319 u64 64) u128 128),(R (R Z3205 u118 118) u128 128),(R (R Z3205 u118 118) u128 128)⟩⟩,⟨⟨(R u24 Z1002 24),Z4416,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1822,(R Z5353 u84 84),Z1822,Z1822⟩,⟨(R u113 Z2552 113),Z6504,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3491,(R (R Z7629 u64 64) u128 128),Z3491,Z3491⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3500,Z7697,(R u1 Z7 1)⟩,⟨(R u24 Z1008 24),(R Z4446 u107 107),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1827,(R Z5363 u84 84),Z1827,Z1827⟩,⟨Z2575,Z6520,Z2575,Z2575⟩⟩,⟨⟨Z139,Z3730,Z139,Z139⟩,⟨Z1304,Z4732,Z1304,Z1304⟩,⟨(R u39 Z1983 39),(R Z5621 u56 56),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z2820,(R Z6676 u118 118),Z2820,Z2820⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4051 u12 12) u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1424,(R (R Z4972 u12 12) u76 76),Z1424,Z1424⟩,⟨Z2193,Z5992,Z2193,Z2193⟩,⟨Z3017,(R (R Z6900 u64 64) u128 128),Z3017,Z3017⟩⟩,⟨⟨Z776,Z4132,Z776,Z776⟩,⟨(R u29 Z1568 29),(R (R Z5048 u12 12) u76 76),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R (R Z6166 u64 64) u128 128),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3211,(R Z7348 u118 118),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3566,Z7733,(R u65 Z28 65)⟩,⟨(R u24 Z1107 24),Z4527,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1848,(R (R (R Z5404 u56 56) u84 84) u107 107),Z1848,Z1848⟩,⟨(R u113 Z2613 113),Z6560,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z244,Z3767,Z244,Z244⟩,⟨Z1342,(R (R Z4920 u12 12) u76 76),Z1342,Z1342⟩,⟨Z2068,(R Z5743 u56 56),Z2068,Z2068⟩,⟨Z2893,Z6750,Z2893,Z2893⟩⟩,⟨⟨Z502,(R (R Z4070 u12 12) u76 76),Z502,Z502⟩,⟨(R u29 Z1473 29),(R (R Z4989 u12 12) u76 76),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2247,Z6030,Z2247,Z2247⟩,⟨(R Z3051 u107 107),Z7039,(R Z3051 u107 107),(R Z3051 u107 107)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4199,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1659,Z5099,Z1659,Z1659⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),Z6260,(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,⟨Z3325,Z7494,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3632,Z7770,(R u1 Z45 1)⟩,⟨(R u24 Z1154 24),Z4616,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1864,Z5453,Z1864,Z1864⟩,⟨Z2660,(R (R Z6598 u64 64) u128 128),Z2660,Z2660⟩⟩,⟨⟨(R u72 Z289 72),Z3817,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1368,(R (R (R Z4937 u12 12) u76 76) u84 84),Z1368,Z1368⟩,⟨(R u109 Z2116 109),(R Z5840 u107 107),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2965,(R (R Z6817 u64 64) u128 128),Z2965,Z2965⟩⟩,⟨⟨(R Z536 u12 12),(R (R Z4088 u12 12) u76 76),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1497 93),(R (R Z5007 u12 12) u76 76),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R Z2293 u76 76) u107 107),Z6078,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3081,(R Z7147 u118 118),Z3081,Z3081⟩⟩,⟨⟨Z934,(R (R Z4300 u56 56) u84 84),Z934,Z934⟩,⟨Z1749,(R Z5182 u107 107),Z1749,Z1749⟩,⟨(R u113 Z2507 113),Z6374,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3373,Z7533,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3691,(R (R (R Z7811 u64 64) u118 118) u128 128),(R u1 Z99 1)⟩,⟨(R u24 Z1206 24),(R Z4686 u107 107),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z1940,Z5502,Z1940,Z1940⟩,⟨(R Z2731 u118 118),Z6632,(R Z2731 u118 118),(R Z2731 u118 118)⟩⟩,⟨⟨(R u72 Z334 72),Z3873,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1400,(R (R Z4954 u12 12) u76 76),Z1400,Z1400⟩,⟨Z2165,Z5919,Z2165,Z2165⟩,⟨Z2989,(R Z6851 u118 118),Z2989,Z2989⟩⟩,⟨⟨(R (R Z693 u16 16) u46 46),(R (R Z4109 u12 12) u76 76),(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨(R u93 Z1529 93),(R (R (R Z5025 u12 12) u56 56) u76 76),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2325 109),Z6128,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7249,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z991,Z4360,Z991,Z991⟩,⟨(R u39 Z1783 39),(R Z5314 u84 84),(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u49 Z2524 49),(R Z6430 u118 118),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3455,(R Z7583 u118 118),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3506,Z7705,(R u1 Z15 1)⟩,⟨Z1065,Z4466,Z1065,Z1065⟩,⟨Z1831,(R Z5373 u84 84),Z1831,Z1831⟩,⟨(R u49 Z2579 49),(R (R Z6532 u64 64) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z164 u8 8),Z3737,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1317,(R (R Z4907 u12 12) u76 76),Z1317,Z1317⟩,⟨(R u39 Z1996 39),Z5644,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R Z2834 u103 103),Z6692,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4055 u12 12) u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1437 u12 12),(R (R Z4976 u12 12) u76 76),(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨Z2203,Z6000,Z2203,Z2203⟩,⟨Z3026,Z6948,Z3026,Z3026⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z4152,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u93 Z1582 93),(R (R (R Z5052 u12 12) u56 56) u76 76),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2394 45),Z6192,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3237,(R (R Z7369 u64 64) u128 128),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3585,Z7741,(R u65 Z32 65)⟩,⟨Z1127,Z4552,Z1127,Z1127⟩,⟨Z1852,(R (R Z5408 u56 56) u84 84),Z1852,Z1852⟩,⟨(R u113 Z2617 113),(R (R Z6568 u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z267,Z3793,Z267,Z267⟩,⟨Z1348,(R (R Z4924 u12 12) u76 76),Z1348,Z1348⟩,⟨(R u72 Z2072 72),(R Z5770 u56 56),(R u72 Z2072 72),(R u72 Z2072 72)⟩,⟨(R u113 Z2927 113),Z6756,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4074 u12 12) u76 76),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u93 Z1485 93),(R (R Z4993 u12 12) u76 76),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2254,Z6040,Z2254,Z2254⟩,⟨Z3056,Z7084,Z3056,Z3056⟩⟩,⟨⟨Z883,(R Z4232 u107 107),Z883,Z883⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5142 u107 107),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u80 Z2470 80),Z6280,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3331,Z7512,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3639,(R (R Z7786 u64 64) u128 128),(R u65 Z65 65)⟩,⟨Z1167,Z4656,Z1167,Z1167⟩,⟨Z1868,Z5463,Z1868,Z1868⟩,⟨Z2668,Z6604,Z2668,Z2668⟩⟩,⟨⟨Z298,Z3842,Z298,Z298⟩,⟨Z1380,(R (R (R Z4941 u12 12) u76 76) u84 84),Z1380,Z1380⟩,⟨Z2145,Z5851,Z2145,Z2145⟩,⟨Z2973,Z6833,Z2973,Z2973⟩⟩,⟨⟨(R (R Z561 u76 76) u107 107),(R (R Z4096 u12 12) u76 76),(R (R Z561 u76 76) u107 107),(R (R Z561 u76 76) u107 107)⟩,⟨(R u29 Z1501 29),(R (R Z5011 u12 12) u76 76),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2313 109),Z6086,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3088,(R (R Z7162 u64 64) u128 128),Z3088,Z3088⟩⟩,⟨⟨Z959,(R Z4310 u84 84),Z959,Z959⟩,⟨Z1753,(R (R Z5204 u56 56) u84 84),Z1753,Z1753⟩,⟨(R u113 Z2511 113),Z6394,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3385,(R Z7547 u118 118),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3706,(R Z7818 u118 118),(R u1 Z103 1)⟩,⟨(R (R u24 (R Z1225 u8 8) 24) u56 56),(R Z4692 u107 107),(R (R u24 (R Z1225 u8 8) 24) u56 56),(R (R u24 (R Z1225 u8 8) 24) u56 56)⟩,⟨Z1957,(R Z5526 u107 107),Z1957,Z1957⟩,⟨Z2754,Z6648,Z2754,Z2754⟩⟩,⟨⟨(R u72 Z380 72),Z3878,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1408,(R (R Z4959 u12 12) u76 76),Z1408,Z1408⟩,⟨Z2177,(R (R Z5950 u64 64) u128 128),Z2177,Z2177⟩,⟨Z2993,(R Z6858 u118 118),Z2993,Z2993⟩⟩,⟨⟨(R u80 Z708 80),(R (R Z4113 u12 12) u76 76),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1533 93),(R (R (R Z5036 u12 12) u76 76) u107 107),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2357 109),Z6136,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7265,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u24 Z995 24),Z4374,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R Z1814 u103 103),(R Z5328 u84 84),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2528 49),Z6438,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3462,Z7606,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3545,Z7715,(R u65 Z20 65)⟩,⟨(R u93 Z1082 93),(R Z4491 u107 107),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1835,(R Z5379 u84 84),Z1835,Z1835⟩,⟨(R u49 Z2589 49),Z6540,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u72 Z174 72),Z3756,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1327,(R (R Z4911 u12 12) u76 76),Z1327,Z1327⟩,⟨(R u39 Z2003 39),(R Z5697 u107 107),(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R Z2839 u103 103),(R (R Z6706 u64 64) u128 128),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z459,(R (R Z4062 u12 12) u76 76),Z459,Z459⟩,⟨Z1452,(R (R Z4980 u12 12) u76 76),Z1452,Z1452⟩,⟨Z2210,(R Z6010 u118 118),Z2210,Z2210⟩,⟨Z3034,(R (R Z6991 u64 64) u128 128),Z3034,Z3034⟩⟩,⟨⟨(R u80 Z819 80),(R Z4174 u56 56),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u93 Z1592 93),(R (R Z5056 u12 12) u76 76),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2398 45),Z6212,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R Z3261 u128 128),(R (R Z7382 u64 64) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3596,Z7748,(R u1 Z37 1)⟩,⟨(R (R Z1145 u88 88) u118 118),(R Z4576 u56 56),(R (R Z1145 u88 88) u118 118),(R (R Z1145 u88 88) u118 118)⟩,⟨Z1856,(R (R Z5413 u56 56) u84 84),Z1856,Z1856⟩,⟨Z2644,Z6578,Z2644,Z2644⟩⟩,⟨⟨(R u72 Z276 72),Z3799,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1353,(R (R Z4928 u12 12) u76 76),Z1353,Z1353⟩,⟨(R u72 Z2076 72),(R Z5777 u107 107),(R u72 Z2076 72),(R u72 Z2076 72)⟩,⟨Z2946,Z6796,Z2946,Z2946⟩⟩,⟨⟨Z510,(R (R Z4078 u12 12) u76 76),Z510,Z510⟩,⟨(R u93 Z1489 93),(R (R (R Z4998 u12 12) u56 56) u76 76),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R Z2268 u12 12),Z6058,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3066,Z7089,Z3066,Z3066⟩⟩,⟨⟨Z926,Z4252,Z926,Z926⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5147,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2482 u128 128),(R (R Z6291 u64 64) u128 128),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3339,(R Z7517 u118 118),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3647,(R (R Z7796 u64 64) u128 128),(R u65 Z69 65)⟩,⟨(R Z1195 u88 88),Z4667,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 Z1905 109),(R Z5477 u56 56),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2677 u84 84),Z6614,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z317,Z3852,Z317,Z317⟩,⟨Z1384,(R (R (R (R Z4946 u12 12) u76 76) u84 84) u107 107),Z1384,Z1384⟩,⟨Z2152,(R (R Z5857 u56 56) u107 107),Z2152,Z2152⟩,⟨Z2979,Z6839,Z2979,Z2979⟩⟩,⟨⟨Z618,(R (R (R Z4100 u12 12) u76 76) u107 107),Z618,Z618⟩,⟨(R u29 Z1505 29),(R (R Z5016 u12 12) u76 76),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2317 109),Z6096,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3098,(R (R Z7187 u64 64) u128 128),Z3098,Z3098⟩⟩,⟨⟨Z980,Z4318,Z980,Z980⟩,⟨Z1759,(R Z5254 u56 56),Z1759,Z1759⟩,⟨(R u113 Z2515 113),Z6408,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3418,Z7553,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3716,(R (R Z7831 u64 64) u128 128),(R u65 Z117 65)⟩,⟨(R u29 Z1255 29),(R Z4712 u56 56),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1972,Z5541,Z1972,Z1972⟩,⟨Z2802,(R (R Z6652 u64 64) u128 128),Z2802,Z2802⟩⟩,⟨⟨(R u72 Z386 72),Z3882,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1412,(R (R Z4963 u12 12) u76 76),Z1412,Z1412⟩,⟨Z2183,Z5964,Z2183,Z2183⟩,⟨Z2997,(R (R Z6868 u64 64) u128 128),Z2997,Z2997⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z4117 u12 12) u76 76),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1554 29),(R (R Z5040 u12 12) u76 76),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2361 109),Z6146,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3180 u64 64),(R (R Z7291 u64 64) u128 128),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z999,Z4410,Z999,Z999⟩,⟨Z1819,(R Z5342 u84 84),Z1819,Z1819⟩,⟨(R u49 Z2532 49),Z6494,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3467,(R (R Z7617 u64 64) u128 128),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3551,(R (R (R Z7726 u64 64) u118 118) u128 128),(R u65 Z24 65)⟩,⟨(R u24 Z1096 24),Z4510,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1841,(R (R Z5386 u56 56) u84 84),Z1841,Z1841⟩,⟨(R u113 Z2603 113),(R Z6550 u118 118),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3762,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1333,(R (R Z4916 u12 12) u76 76),Z1333,Z1333⟩,⟨(R u39 Z2035 39),(R Z5713 u56 56),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R (R Z2889 u88 88) u118 118),(R (R Z6730 u64 64) u128 128),(R (R Z2889 u88 88) u118 118),(R (R Z2889 u88 88) u118 118)⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4066 u12 12) u76 76),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R (R Z1464 u76 76) u84 84),(R (R (R Z4985 u12 12) u76 76) u107 107),(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨Z2242,Z6020,Z2242,Z2242⟩,⟨Z3047,(R Z7011 u118 118),Z3047,Z3047⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4186,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1606,(R (R Z5084 u56 56) u84 84),Z1606,Z1606⟩,⟨(R (R Z2433 u103 103) u107 107),Z6238,(R (R Z2433 u103 103) u107 107),(R (R Z2433 u103 103) u107 107)⟩,⟨Z3319,(R (R Z7396 u64 64) u128 128),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3616,(R (R Z7758 u64 64) u128 128),(R u1 Z41 1)⟩,⟨(R u24 Z1149 24),Z4596,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1860,Z5422,Z1860,Z1860⟩,⟨Z2652,Z6586,Z2652,Z2652⟩⟩,⟨⟨(R u72 Z285 72),Z3811,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1357,(R (R (R Z4933 u12 12) u56 56) u76 76),Z1357,Z1357⟩,⟨(R u45 Z2095 45),(R Z5798 u56 56),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2958,(R (R Z6805 u64 64) u128 128),Z2958,Z2958⟩⟩,⟨⟨Z525,(R (R Z4083 u12 12) u76 76),Z525,Z525⟩,⟨(R u93 Z1493 93),(R (R Z5002 u12 12) u76 76),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2285,Z6068,Z2285,Z2285⟩,⟨(R Z3074 u64 64),(R (R Z7106 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R Z930 u84 84),(R Z4266 u84 84),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1734,Z5155,Z1734,Z1734⟩,⟨(R u49 Z2497 49),Z6358,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3353,Z7524,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3671,(R (R Z7802 u64 64) u128 128),(R u1 Z89 1)⟩,⟨(R Z1199 u88 88),(R (R Z4680 u56 56) u107 107),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1927,(R Z5494 u107 107),Z1927,Z1927⟩,⟨(R u49 Z2682 49),(R (R Z6625 u64 64) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u72 Z328 72),Z3860,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1391,(R (R (R Z4950 u12 12) u76 76) u84 84),Z1391,Z1391⟩,⟨(R Z2159 u46 46),Z5866,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z2985,(R (R Z6847 u64 64) u128 128),Z2985,Z2985⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R (R Z4105 u12 12) u56 56) u76 76),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1509 29),(R (R Z5020 u12 12) u76 76),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2321 109),Z6114,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3102,Z7242,Z3102,Z3102⟩⟩,⟨⟨(R Z985 u84 84),Z4334,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1763,(R Z5302 u107 107),Z1763,Z1763⟩,⟨(R u113 Z2519 113),Z6420,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3430,(R (R Z7565 u64 64) u128 128),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3724,(R (R (R Z7847 u64 64) u118 118) u128 128),(R u65 Z127 65)⟩,⟨(R u93 Z1287 93),Z4724,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z1976 u118 118),(R Z5568 u56 56),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R Z2809 u56 56),Z6664,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z3886,(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨Z1417,(R (R Z4967 u12 12) u76 76),Z1417,Z1417⟩,⟨Z2187,Z5980,Z2187,Z2187⟩,⟨Z3005,(R (R (R Z6877 u64 64) u118 118) u128 128),Z3005,Z3005⟩⟩,⟨⟨(R u80 Z755 80),Z4123,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1564 29),(R (R (R Z5044 u12 12) u76 76) u107 107),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2365 109),Z6154,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R (R Z3206 u118 118) u128 128),Z7321,(R (R Z3206 u118 118) u128 128),(R (R Z3206 u118 118) u128 128)⟩⟩,⟨⟨Z1003,Z4432,Z1003,Z1003⟩,⟨Z1823,(R (R Z5357 u84 84) u107 107),Z1823,Z1823⟩,⟨(R u113 Z2556 113),Z6508,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3493,Z7688,Z3493,Z3493⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35765 ok35765)
