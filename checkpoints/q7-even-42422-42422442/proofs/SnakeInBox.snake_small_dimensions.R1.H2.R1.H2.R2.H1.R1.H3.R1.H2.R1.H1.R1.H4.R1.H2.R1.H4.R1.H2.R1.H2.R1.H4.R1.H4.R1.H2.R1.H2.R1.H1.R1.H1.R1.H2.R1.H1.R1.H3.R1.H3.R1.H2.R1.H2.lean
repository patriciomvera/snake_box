import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s32694 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 131952335257712) (lf 9445777883324803252246) (lf 57349)) (node (lf 3020251149) (lf 131948912164892) (lf 3020251149) (lf 3020251149)) (node (lf 1062970472097464460) (lf 9298240000213807661152) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 62129856700463) (lf 9002686722688942260232) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1138699) (lf 864786796906020910) (lf 8781541983078813581350) (lf 1138699)) (node (lf 101716973740181) (lf 9372026940224896368670) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804116066455) (lf 1153059502712422412) (lf 135804116066455) (lf 135804116066455)) (node (lf 1135041811574325428) (lf 9445831918823750402056) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 1946329107) (lf 1144030862041055299) (lf 8707836089169320017990) (lf 1946329107)) (node (lf 2056381) (lf 1080959575597367342) (lf 2056381) (lf 2056381)) (node (lf 15101321375) (lf 90170355908644) (lf 15101321375) (lf 15101321375)) (node (lf 141304358904033) (lf 8781397854696597929998) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 6509813789) (lf 13691387980) (lf 6509813789) (lf 6509813789)) (node (lf 97926681079912863791333380) (lf 9298167925027583557696) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577798375) (lf 135250333057092) (lf 16577798375) (lf 16577798375)) (node (lf 3342673) (lf 1062930883168206868) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1597579) (lf 109964249595932) (lf 9076545771971115532324) (lf 1597579)) (node (lf 1062952877763625100) (lf 6420241643651337650206) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1513262256589733960) (lf 1130493675550572552) (lf 1513262256589733960) (lf 1513262256589733960)) (node (lf 1144046262788341934) (lf 7305658325498614562824) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 95117487743115) (lf 918839882200670272) (lf 9445840942515679576102) (lf 95117487743115)) (node (lf 9002857885867424645268) (lf 8265006130714777223212) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311441764553) (lf 1130533258372415502) (lf 119311441764553) (lf 119311441764553)) (node (lf 1040507) (lf 9076545758776975998988) (lf 1040507) (lf 1040507))) (node (node (lf 5838921751) (lf 16913031292) (lf 9076861052532334362712) (lf 5838921751)) (node (lf 8389107757) (lf 105565196386356) (lf 8389107757) (lf 8389107757)) (node (lf 843877) (lf 1153059504323035172) (lf 843877) (lf 843877)) (node (lf 3178765) (lf 8560262105793049591822) (lf 3178765) (lf 3178765))) (node (node (lf 88255274414894044026257412) (lf 774706000279355420) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1035937878814244998) (lf 1144024264971239496) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 131957033582820) (lf 1130537661385048152) (lf 131957033582820) (lf 131957033582820)) (node (lf 3309923) (lf 9445795896623801139220) (lf 3309923) (lf 3309923)))) (node (node (node (lf 1105927) (lf 138546787147804) (lf 8560181053094384680996) (lf 1105927)) (node (lf 1071952929991475342) (lf 7084369466302363254814) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 64327403610133) (lf 1130534357481406472) (lf 64327403610133) (lf 64327403610133)) (node (lf 925801) (lf 9445561702846107680776) (lf 925801) (lf 925801))) (node (node (lf 9961593105863866925062) (lf 112161125417036) (lf 8560262128882793775160) (lf 9961593105863866925062)) (node (lf 135802102669479) (lf 8265105209906579554348) (lf 135802102669479) (lf 135802102669479)) (node (lf 1826971) (lf 1130531059751780372) (lf 1826971) (lf 1826971)) (node (lf 9445872513900345131196) (lf 9445624755439914237964) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1543675913) (lf 864777999537930270) (lf 1543675913) (lf 1543675913)) (node (lf 12953575599) (lf 7896071254737473241142) (lf 12953575599) (lf 12953575599)) (node (lf 1925283) (lf 1107976778201088038) (lf 1925283) (lf 1925283)) (node (lf 3326245) (lf 6789077440436839301140) (lf 3326245) (lf 3326245))) (node (node (lf 1035923583015338118) (lf 1135001672419213340) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 4899512329) (lf 8265096220299510841420) (lf 4899512329) (lf 4899512329)) (node (lf 68726792478765) (lf 1130537662861443182) (lf 68726792478765) (lf 68726792478765)) (node (lf 3309935) (lf 747680006079299606) (lf 3309935) (lf 3309935)))) (node (node (node (lf 13355835527) (lf 1134993975838007326) (lf 8781713118765142343716) (lf 13355835527)) (node (lf 12282405043) (lf 8265060166213724373022) (lf 12282405043) (lf 12282405043)) (node (lf 65426915254343) (lf 828747552983023628) (lf 65426915254343) (lf 65426915254343)) (node (lf 9224480056519836713138) (lf 8560262102494514708488) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 79724190736521) (lf 116561319460942) (lf 1107994367903711300) (lf 79724190736521)) (node (lf 466999) (lf 105564793733166) (lf 466999) (lf 466999)) (node (lf 15101305037) (lf 891797948437413910) (lf 15101305037) (lf 15101305037)) (node (lf 9445881521099197104318) (lf 7969669057857863204878) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1302683) (lf 1144009972528431150) (lf 1302683) (lf 1302683)) (node (lf 1153027620231151800) (lf 131953610063926) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16443613413) (lf 1130537659237564472) (lf 16443613413) (lf 16443613413)) (node (lf 3547567) (lf 9076536755975767752724) (lf 3547567) (lf 3547567))) (node (node (lf 3825508361) (lf 105558351282204) (lf 3825508361) (lf 3825508361)) (node (lf 127557845983368) (lf 1144031961552699470) (lf 127557845983368) (lf 127557845983368)) (node (lf 139104396091597) (lf 666607516205088776) (lf 139104396091597) (lf 139104396091597)) (node (lf 3506557) (lf 1062931982679834646) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 77978150488493595035746308) (lf 139648916652158) (lf 9076870023447705403414) (lf 77978150488493595035746308)) (node (lf 95119232770189) (lf 1008923970718318620) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449731143) (lf 9372081019704308629600) (lf 7449731143) (lf 7449731143)) (node (lf 110621361578709332299202606) (lf 6789140484234552836104) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 13624254603) (lf 11678277678) (lf 8781623047872106397734) (lf 13624254603)) (node (lf 103916265447589) (lf 783720898397323308) (lf 103916265447589) (lf 103916265447589)) (node (lf 9076770979996205891734) (lf 738675560569667598) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 140204310421719) (lf 6789077436038792790028) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 46732801187861) (lf 15033720928) (lf 8781695123058330501190) (lf 46732801187861)) (node (lf 2056383) (lf 116559910174766) (lf 2056383) (lf 2056383)) (node (lf 1843297) (lf 972867689868099620) (lf 1843297) (lf 1843297)) (node (lf 141304224686273) (lf 8707691943194918322190) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 532509) (lf 131951059927118) (lf 532509) (lf 532509)) (node (lf 47834058006599) (lf 9372026958916594040896) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040911047) (lf 1044943975603830854) (lf 16040911047) (lf 16040911047)) (node (lf 3359063) (lf 9002902902068126203924) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1089541) (lf 13086867484) (lf 7969822192339821985828) (lf 1089541)) (node (lf 7449468943) (lf 8264916051025648255006) (lf 7449468943) (lf 7449468943)) (node (lf 1513271053890715720) (lf 1130504670667014152) (lf 1513271053890715720) (lf 1513271053890715720)) (node (lf 7584211053) (lf 8781397851398063046664) (lf 7584211053) (lf 7584211053))) (node (node (lf 112711552868493) (lf 963877535526600768) (lf 1062950674377506872) (lf 112711552868493)) (node (lf 93694038668630720082395158) (lf 8855337969871575646252) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 119311374647496) (lf 1130538755930636302) (lf 119311374647496) (lf 119311374647496)) (node (lf 2056427) (lf 8707691942095406694412) (lf 2056427) (lf 2056427))) (node (node (lf 118209782145171) (lf 1144052852273938499) (lf 9003074085033454960744) (lf 118209782145171)) (node (lf 16980123837) (lf 8855355988668131672116) (lf 16980123837) (lf 16980123837)) (node (lf 106994141370981130044981282) (lf 137999849914406) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3211535) (lf 9445705821332718682126) (lf 3211535) (lf 3211535))) (node (node (lf 810742502000967812) (lf 918821190502694940) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 4899528773) (lf 117661166649416) (lf 4899528773) (lf 4899528773)) (node (lf 131957033566408) (lf 1071984265065775208) (lf 131957033566408) (lf 131957033566408)) (node (lf 3228009) (lf 9076897043945958047764) (lf 3228009) (lf 3228009)))) (node (node (node (lf 1543626759) (lf 878307491057238046) (lf 9076689887159191650340) (lf 1543626759)) (node (lf 4362461229) (lf 100066161770526) (lf 4362461229) (lf 4362461229)) (node (lf 102762974726248130400632852) (lf 1130538755527983112) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 141303419363561) (lf 1062924286098440200) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 96216999387275) (lf 954875276826345539) (lf 9076770962947600744504) (lf 96216999387275)) (node (lf 105015642742935) (lf 131952938975276) (lf 105015642742935) (lf 105015642742935)) (node (lf 2056395) (lf 1130534358286712852) (lf 2056395) (lf 2056395)) (node (lf 70927023792239) (lf 9076842996352382992396) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 729111) (lf 783720902826508332) (lf 729111) (lf 729111)) (node (lf 12819292319) (lf 8265042165009354391606) (lf 12819292319) (lf 12819292319)) (node (lf 1876069) (lf 101165472186424) (lf 1876069) (lf 1876069)) (node (lf 3326247) (lf 8781325800401094754324) (lf 3326247) (lf 3326247))) (node (node (lf 3825524773) (lf 954858784151683100) (lf 3825524773) (lf 3825524773)) (node (lf 7047159881) (lf 9371900864724097204300) (lf 7047159881) (lf 7047159881)) (node (lf 68726792233005) (lf 1153059509825962102) (lf 68726792233005) (lf 68726792233005)) (node (lf 3309941) (lf 9076545764274534137878) (lf 3309941) (lf 3309941)))) (node (node (node (lf 7305658333200028598407) (lf 918828892922937388) (lf 7305739406784581795878) (lf 7305658333200028598407)) (node (lf 16308953267) (lf 963857187447881758) (lf 16308953267) (lf 16308953267)) (node (lf 65426780905495) (lf 891797947766325260) (lf 65426780905495) (lf 65426780905495)) (node (lf 68727329169461) (lf 9445705818034183798792) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 9731948684) (lf 1597518) (lf 1108004263508508740) (lf 9731948684)) (node (lf 532537) (lf 7822320302841473335342) (lf 532537) (lf 532537)) (node (lf 16980353229) (lf 1130531059885998102) (lf 16980353229) (lf 16980353229)) (node (lf 70927023841377) (lf 9445408583757311688718) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 85837127663780156267462668) (lf 12214992950) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 140750441906360) (lf 918839882334961728) (lf 140750441906360) (lf 140750441906360)) (node (lf 1892455) (lf 108862053597252) (lf 1892455) (lf 1892455)) (node (lf 3260741) (lf 8560036929110215540756) (lf 3260741) (lf 3260741))) (node (node (lf 860217) (lf 12885426204) (lf 860217) (lf 860217)) (node (lf 15772246155) (lf 16107044942) (lf 15772246155) (lf 15772246155)) (node (lf 139104127590573) (lf 8707529810309797806088) (lf 139104127590573) (lf 139104127590573)) (node (lf 3408255) (lf 8560181045397803286550) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 1335429) (lf 107214061027356) (lf 6789149506826970382372) (lf 1335429)) (node (lf 130304812884133) (lf 15033171996) (lf 130304812884133) (lf 130304812884133)) (node (lf 100949364644899552838074382) (lf 139654889193596) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132507192058031) (lf 8560027915313891016712) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 7453250302387237781643) (lf 1080962877555081268) (lf 9003056034351061729318) (lf 7453250302387237781643)) (node (lf 134702591025317) (lf 8264952087519248678956) (lf 134702591025317) (lf 134702591025317)) (node (lf 48934106603593) (lf 1130504671069667342) (lf 48934106603593) (lf 48934106603593)) (node (lf 140204310192311) (lf 738667309266403340) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 116558232961156) (lf 1135030264486920288) (lf 9003074066341757288518) (lf 116558232961156)) (node (lf 1400987) (lf 8855446057362144362542) (lf 1400987) (lf 1400987)) (node (lf 141302345490649) (lf 1062939682415673380) (lf 141302345490649) (lf 141302345490649)) (node (lf 1157564759124345024) (lf 891790796243107854) (lf 1157564759124345024) (lf 1157564759124345024))) (node (node (lf 303139) (lf 1008923973939626070) (lf 303139) (lf 303139)) (node (lf 98531217821732469624815622) (lf 918844280381472840) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15503777959) (lf 1071965573368102982) (lf 15503777959) (lf 15503777959)) (node (lf 3391835) (lf 8707836061681529323540) (lf 3391835) (lf 3391835)))) (node (node (node (lf 4630683653) (lf 123158389325852) (lf 9002839860469435924516) (lf 4630683653)) (node (lf 131403384971431) (lf 7084333437505344225310) (lf 131403384971431) (lf 131403384971431)) (node (lf 14295916691) (lf 1130512367248523272) (lf 14295916691) (lf 14295916691)) (node (lf 8657969263) (lf 828737102790721544) (lf 8657969263) (lf 8657969263))) (node (node (lf 7527046280383705464964) (lf 12886237248) (lf 1153022668267094072) (lf 7527046280383705464964)) (node (lf 93696104730989123407757334) (lf 8265060173910305767468) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1827037) (lf 747682760227078164) (lf 1827037) (lf 1827037)) (node (lf 114852675792889672658419772) (lf 972854491232108556) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 118209782145159) (lf 105562780467228) (lf 9076870068527682142312) (lf 118209782145159)) (node (lf 1564735) (lf 116560312827956) (lf 1564735) (lf 1564735)) (node (lf 1876163) (lf 1130522264866586662) (lf 1876163) (lf 1876163)) (node (lf 3424537) (lf 9445777878926756741134) (lf 3424537) (lf 3424537))) (node (node (lf 8412526040113556504708) (lf 1134993975837704220) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5973286983) (lf 9371954905720602493000) (lf 5973286983) (lf 5973286983)) (node (lf 15906726091) (lf 1130538761970434152) (lf 15906726091) (lf 15906726091)) (node (lf 3178861) (lf 738672806824542230) (lf 3178861) (lf 3178861)))) (node (node (node (lf 4764917767) (lf 954870333990141982) (lf 8781623046772594769956) (lf 4764917767)) (node (lf 7583834159) (lf 7896071241543333707806) (lf 7583834159) (lf 7583834159)) (node (lf 121510599237781) (lf 1130481581190922252) (lf 121510599237781) (lf 121510599237781)) (node (lf 140753663541480) (lf 1152996279988027400) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 96217938911371) (lf 1080976073842098252) (lf 9445777902016500924472) (lf 96217938911371)) (node (lf 9076653869361651925142) (lf 98967723868206) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8389402717) (lf 1153002877058244628) (lf 8389402717) (lf 8389402717)) (node (lf 115457101795695841518534718) (lf 9076861010750892507148) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 3825377289) (lf 1080958478233501740) (lf 3825377289) (lf 3825377289)) (node (lf 17114325151) (lf 112162400469046) (lf 17114325151) (lf 17114325151)) (node (lf 7852630117) (lf 972878684984377400) (lf 7852630117) (lf 7852630117)) (node (lf 3424565) (lf 6125057704176870785044) (lf 3424565) (lf 3424565))) (node (node (lf 319497) (lf 918833285130780700) (lf 319497) (lf 319497)) (node (lf 128107668906183) (lf 9298239989218691383372) (lf 128107668906183) (lf 128107668906183)) (node (lf 132507057873101) (lf 6789041405042750504968) (lf 132507057873101) (lf 132507057873101)) (node (lf 3309943) (lf 7969822184643240591382) (lf 3309943) (lf 3309943)))) (node (node (node (lf 110510650499207) (lf 1008900885470511148) (lf 8781478932684030279718) (lf 110510650499207)) (node (lf 31339638464533) (lf 1144001175227056158) (lf 31339638464533) (lf 31339638464533)) (node (lf 103367511405016791359471638) (lf 1044920335097200652) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 134706483601589) (lf 9076842994153359736840) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 10134659219) (lf 963886874261880899) (lf 1099005860212703300) (lf 10134659219)) (node (lf 12886417590) (lf 7896125293534955274286) (lf 12886417590) (lf 12886417590)) (node (lf 6376054863) (lf 1098963531296833558) (lf 6376054863) (lf 6376054863)) (node (lf 70927023611969) (lf 7305649321597894688782) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 105014031999119) (lf 1080969473349779520) (lf 105014031999119) (lf 105014031999119)) (node (lf 614467) (lf 1080969471202017344) (lf 614467) (lf 614467)) (node (lf 7047274535) (lf 127553751547972) (lf 7047274535) (lf 7047274535)) (node (lf 3227975) (lf 828743699860488212) (lf 3227975) (lf 3227975))) (node (node (lf 3154485291) (lf 13422362652) (lf 3154485291) (lf 3154485291)) (node (lf 5167947789) (lf 117661971955796) (lf 5167947789) (lf 5167947789)) (node (lf 9298240007368016167084) (lf 9445399573259522048008) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 10939924508) (lf 9445624760937472376854) (lf 10939924508) (lf 10939924508))))) (node (node (node (node (lf 1335431) (lf 105564055535644) (lf 8560036937906308562980) (lf 1335431)) (node (lf 1062952877763674276) (lf 1144046255204073500) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 6510207049) (lf 1130481580922486792) (lf 6510207049) (lf 6510207049)) (node (lf 1144046262788374758) (lf 9076536749378697986056) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 9887797112474035109892) (lf 1135006073083625524) (lf 9076861025044543668262) (lf 9887797112474035109892)) (node (lf 9002857885867424759972) (lf 8264961094718503436332) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6510288981) (lf 1130512367651176462) (lf 6510288981) (lf 6510288981)) (node (lf 1144050111280234678) (lf 8707601870102859120652) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 116560313360516) (lf 1135039055815114819) (lf 8707908156658962727000) (lf 116560313360516)) (node (lf 4094074925) (lf 138550143057966) (lf 4094074925) (lf 4094074925)) (node (lf 1153045214564942040) (lf 1130537657895387172) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3318163) (lf 7969885230639977381902) (lf 3318163) (lf 3318163))) (node (node (lf 1400995) (lf 16107307120) (lf 1400995) (lf 1400995)) (node (lf 127007083520135) (lf 9371864833728054919240) (lf 127007083520135) (lf 127007083520135)) (node (lf 13282160193960349040712) (lf 1153030366660919366) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3514795) (lf 9076843000750429503508) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11074084997) (lf 1335324) (lf 1044925280483311652) (lf 11074084997)) (node (lf 131403384938639) (lf 9371729702649489375262) (lf 131403384938639) (lf 131403384938639)) (node (lf 1744981) (lf 1130531058946473992) (lf 1744981) (lf 1744981)) (node (lf 7584194665) (lf 8707691939896383438856) (lf 7584194665) (lf 7584194665))) (node (node (lf 1171471) (lf 109956397858883) (lf 8781541992974418231352) (lf 1171471)) (node (lf 105015777091751) (lf 1008900880974069804) (lf 105015777091751) (lf 105015777091751)) (node (lf 1810587) (lf 85222083821588) (lf 1810587) (lf 1810587)) (node (lf 141304224719085) (lf 1107962482066489356) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 963870385950048390) (lf 123154966773788) (lf 9076870070726705397868) (lf 963870385950048390)) (node (lf 4228243487) (lf 9371954894725486215220) (lf 4228243487) (lf 4228243487)) (node (lf 1892547) (lf 1130533259983028262) (lf 1892547) (lf 1892547)) (node (lf 3522845) (lf 9076870019049658892302) (lf 3522845) (lf 3522845))) (node (node (lf 100617059360903) (lf 963864884028997660) (lf 100617059360903) (lf 100617059360903)) (node (lf 48933166964745) (lf 9372081006510169096264) (lf 48933166964745) (lf 48933166964745)) (node (lf 15772246187) (lf 1130537662727225452) (lf 15772246187) (lf 15772246187)) (node (lf 3342701) (lf 8707601875600417259542) (lf 3342701) (lf 3342701)))) (node (node (node (lf 11208302727) (lf 10940039198) (lf 8781695104366632828964) (lf 11208302727)) (node (lf 925761) (lf 109961766567966) (lf 925761) (lf 925761)) (node (lf 1098997070630109332) (lf 738675560435449868) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 16577896691) (lf 8781541966586139164680) (lf 16577896691) (lf 16577896691))) (node (node (lf 783705509597364358) (lf 1135019264605519939) (lf 972886377069330500) (lf 783705509597364358)) (node (lf 1515577) (lf 100067235512366) (lf 1515577) (lf 1515577)) (node (lf 8389369933) (lf 747682760361295894) (lf 8389369933) (lf 8389369933)) (node (lf 140204310388927) (lf 6051207674188580175886) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 729145) (lf 95667175931950) (lf 729145) (lf 729145)) (node (lf 1056833) (lf 8855401025763917086774) (lf 1056833) (lf 1056833)) (node (lf 6778560549) (lf 1062950677531951160) (lf 6778560549) (lf 6778560549)) (node (lf 3424567) (lf 8560027921910960783380) (lf 3424567) (lf 3424567))) (node (node (lf 7046750217) (lf 1008906378532012060) (lf 7046750217) (lf 7046750217)) (node (lf 127557845983430) (lf 14227767374) (lf 127557845983430) (lf 127557845983430)) (node (lf 130307900154029) (lf 5534689829625983565832) (lf 130307900154029) (lf 130307900154029)) (node (lf 3375485) (lf 9076626829067826954262) (lf 3375485) (lf 3375485)))) (node (node (node (lf 900799099506311300) (lf 11544059948) (lf 972868784883269670) (lf 900799099506311300)) (node (lf 93089501971846011145191444) (lf 117658348077086) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 122610110881943) (lf 1071941932861472780) (lf 122610110881943) (lf 122610110881943)) (node (lf 1135041812513980628) (lf 9076861008551869251592) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 14161207443) (lf 14227767363) (lf 1099008059235991620) (lf 14161207443)) (node (lf 1564861) (lf 9298077843139431333934) (lf 1564861) (lf 1564861)) (node (lf 6375989279) (lf 747687708499165220) (lf 6375989279) (lf 6375989279)) (node (lf 70926084087873) (lf 8781388847497343172622) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 999903581552459918) (lf 13422952520) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1728707) (lf 117660629778496) (lf 1728707) (lf 1728707)) (node (lf 7986798663) (lf 130852286480452) (lf 7986798663) (lf 7986798663)) (node (lf 3457359) (lf 9002839851673342902292) (lf 3457359) (lf 3457359))) (node (node (lf 11745452171) (lf 13690830876) (lf 11745452171) (lf 11745452171)) (node (lf 129757137707210) (lf 131955757547606) (lf 129757137707210) (lf 129757137707210)) (node (lf 9298240007367613317292) (lf 7969669054559328321544) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 105564056191040) (lf 9445705825730765193238) (lf 105564056191040) (lf 105564056191040)))))) (node (node (node (node (node (lf 90117) (lf 1335440) (lf 8781713111068560949270) (lf 90117)) (node (lf 3020201997) (lf 639004) (lf 3020201997) (lf 3020201997)) (node (lf 129757137707148) (lf 9372026976508780085344) (lf 129757137707148) (lf 129757137707148)) (node (lf 61030076637231) (lf 9076473698983914684424) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 1006739467) (lf 918841538044854318) (lf 9076689888258703278118) (lf 1006739467)) (node (lf 134702591025331) (lf 138549069316126) (lf 134702591025331) (lf 134702591025331)) (node (lf 9076798002144061571270) (lf 698139315632504846) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2023543) (lf 8707529812508821061644) (lf 2023543) (lf 2023543))) (node (node (lf 3557007381) (lf 14362001475) (lf 8781623065464292442182) (lf 3557007381)) (node (lf 1564851) (lf 11677581358) (lf 1564851) (lf 1564851)) (node (lf 17114587351) (lf 137999715696676) (lf 17114587351) (lf 17114587351)) (node (lf 141304358904001) (lf 9445480641351349747726) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 532511) (lf 1135019265948090444) (lf 532511) (lf 532511)) (node (lf 97926681115941660810297348) (lf 9371954901322555981888) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638257863) (lf 138005219033156) (lf 15638257863) (lf 15638257863)) (node (lf 3375445) (lf 1098959680724041748) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1335443) (lf 112155286855708) (lf 9445480653445977653284) (lf 1335443)) (node (lf 1433647) (lf 6715389548831227346974) (lf 1433647) (lf 1433647)) (node (lf 1513271052682756168) (lf 747682759421771784) (lf 1513271052682756168) (lf 1513271052682756168)) (node (lf 1144045712696983726) (lf 7969741112153366380552) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 112709673787531) (lf 918841539252813888) (lf 891813885987291192) (lf 112709673787531)) (node (lf 1499191) (lf 8855301941074556616748) (lf 1499191) (lf 1499191)) (node (lf 123709622509769) (lf 1071941932995690510) (lf 123709622509769) (lf 123709622509769)) (node (lf 2072827) (lf 828739301813977100) (lf 2072827) (lf 2072827))) (node (node (lf 47832447049751) (lf 17046986878) (lf 9076870059731589120088) (lf 47832447049751)) (node (lf 8389107741) (lf 7527172400960118521908) (lf 8389107741) (lf 8389107741)) (node (lf 876645) (lf 828753601303609382) (lf 876645) (lf 876645)) (node (lf 3195149) (lf 8707836058382994440206) (lf 3195149) (lf 3195149))) (node (node (lf 99517413499013) (lf 783713199668314140) (lf 99517413499013) (lf 99517413499013)) (node (lf 8486466154191170060422) (lf 7896161336625625464904) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1080992019110461640) (lf 1153059507812696152) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3342691) (lf 9003083046053221351444) (lf 3342691) (lf 3342691)))) (node (node (node (lf 1543577607) (lf 138551552344092) (lf 8707755005684329529380) (lf 1543577607)) (node (lf 1071961176664260750) (lf 7527091324072197799966) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 64327135043605) (lf 1098963530357309448) (lf 64327135043605) (lf 64327135043605)) (node (lf 1056881) (lf 891787497708224520) (lf 1056881) (lf 1056881))) (node (node (lf 9961593105864873598986) (lf 112155421147203) (lf 8707836081472738623544) (lf 9961593105864873598986)) (node (lf 135802102669463) (lf 8855401020266358947884) (lf 135802102669463) (lf 135802102669463)) (node (lf 1728715) (lf 1062934734143586324) (lf 1728715) (lf 1728715)) (node (lf 9445872513900345000124) (lf 8707836057283482812428) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 5972877333) (lf 86871082909726) (lf 5972877333) (lf 5972877333)) (node (lf 12953575583) (lf 8265006136212335362102) (lf 12953575583) (lf 12953575583)) (node (lf 1990851) (lf 1130538757541249062) (lf 1990851) (lf 1990851)) (node (lf 3162407) (lf 7305586274501646270484) (lf 3162407) (lf 3162407))) (node (node (lf 1035927981061849222) (lf 810743593928343580) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 57730333745221) (lf 8855392030659290234956) (lf 57730333745221) (lf 57730333745221)) (node (lf 68727060930637) (lf 1153059509289091182) (lf 68727060930637) (lf 68727060930637)) (node (lf 3482023) (lf 7305658333195195957270) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11208417415) (lf 783720904101576748) (lf 9076861023945032040484) (lf 11208417415)) (node (lf 12148170899) (lf 8855355976573503766558) (lf 12148170899) (lf 12148170899)) (node (lf 48934106488855) (lf 1130504670935449612) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007157) (lf 8707836055084459556872) (lf 2007157) (lf 2007157))) (node (node (lf 79724123619464) (lf 131954482479182) (lf 1153030364848504900) (lf 79724123619464)) (node (lf 4362543157) (lf 9371810776238875213870) (lf 4362543157) (lf 4362543157)) (node (lf 16980386013) (lf 1130512368188047382) (lf 16980386013) (lf 16980386013)) (node (lf 9408965512754617893054) (lf 8707538820807587446798) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1269907) (lf 954862086713409588) (lf 1269907) (lf 1269907)) (node (lf 1153027620231151800) (lf 138550679928886) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15906676901) (lf 1107986673805738040) (lf 15906676901) (lf 15906676901)) (node (lf 3178821) (lf 6789149498030877360148) (lf 3178821) (lf 3178821))) (node (node (lf 7046897701) (lf 954868679756480540) (lf 7046897701) (lf 7046897701)) (node (lf 5302231115) (lf 1080987063388209230) (lf 5302231115) (lf 5302231115)) (node (lf 139104396091565) (lf 7305577260705321746440) (lf 139104396091565) (lf 139104396091565)) (node (lf 3539325) (lf 1107967979624628246) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1106053) (lf 107212987154460) (lf 9445804904922567524374) (lf 1106053)) (node (lf 130303739125925) (lf 1080981565829988380) (lf 130303739125925) (lf 130303739125925)) (node (lf 5302181903) (lf 138554572243056) (lf 5302181903) (lf 5302181903)) (node (lf 140203907735787) (lf 738665110243147784) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 11476787339) (lf 1135002774548742190) (lf 9076770953051996094502) (lf 11476787339)) (node (lf 103916265447573) (lf 8264925065921484406828) (lf 103916265447573) (lf 103916265447573)) (node (lf 9076798002144061472918) (lf 747682759824424974) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 140204310421687) (lf 8559964867118130970636) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 117110136283283) (lf 15033172035) (lf 9003056051943247773766) (lf 117110136283283)) (node (lf 1466539) (lf 8855401021365870575662) (lf 1466539) (lf 1466539)) (node (lf 8657838169) (lf 1130522264732368932) (lf 8657838169) (lf 8657838169)) (node (lf 141304224555201) (lf 8781478919489890746382) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 794653) (lf 1179726) (lf 794653) (lf 794653)) (node (lf 98531217821735768226848834) (lf 138551351017536) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16040911015) (lf 1130531063107223622) (lf 16040911015) (lf 16040911015)) (node (lf 3408215) (lf 9076689878363098628116) (lf 3408215) (lf 3408215)))) (node (node (node (lf 872488965) (lf 116561319460892) (lf 8560118002699601379364) (lf 872488965)) (node (lf 61026049777679) (lf 8855211861385427648542) (lf 61026049777679) (lf 61026049777679)) (node (lf 5839167571) (lf 85221278515208) (lf 5839167571) (lf 5839167571)) (node (lf 7584211053) (lf 9002758780282980319240) (lf 7584211053) (lf 7584211053))) (node (node (lf 112711552835717) (lf 1008911880586788928) (lf 1071957873766465592) (lf 112711552835717)) (node (lf 93696104730989123407855654) (lf 109962706092076) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 123159866687688) (lf 698140415546802196) (lf 123159866687688) (lf 123159866687688)) (node (lf 2072701) (lf 9002839847275296391180) (lf 2072701) (lf 2072701))) (node (node (lf 100615985488007) (lf 86871082516508) (lf 9076861061328427384936) (lf 100615985488007)) (node (lf 12685058221) (lf 112162266251316) (lf 12685058221) (lf 12685058221)) (node (lf 1892581) (lf 891803996086911014) (lf 1892581) (lf 1892581)) (node (lf 3244303) (lf 8707908115977032499214) (lf 3244303) (lf 3244303))) (node (node (lf 1026919682631049378) (lf 86866653331484) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 48933166964805) (lf 8855446071655795523656) (lf 48933166964805) (lf 48933166964805)) (node (lf 1925227) (lf 1130534363923857512) (lf 1925227) (lf 1925227)) (node (lf 3260777) (lf 9445840932620074926100) (lf 3260777) (lf 3260777)))) (node (node (node (lf 2617368583) (lf 918821190502998046) (lf 9445624768634053771300) (lf 2617368583)) (node (lf 7583686701) (lf 9297978755151535980574) (lf 7583686701) (lf 7583686701)) (node (lf 134704738771155) (lf 1153006725885853704) (lf 134704738771155) (lf 134704738771155)) (node (lf 141303419347177) (lf 1071931485487398920) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 87420906365063) (lf 954875284275494988) (lf 8707908139066776682552) (lf 87420906365063)) (node (lf 135801968320663) (lf 9372026947921477763116) (lf 135801968320663) (lf 135801968320663)) (node (lf 1663131) (lf 1098963531162615828) (lf 1663131) (lf 1663131)) (node (lf 115457138711704186634747998) (lf 9445777877827245113356) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 172041) (lf 864785696119324716) (lf 172041) (lf 172041)) (node (lf 17114325175) (lf 109963377180726) (lf 17114325175) (lf 17114325175)) (node (lf 7315726437) (lf 138001057873976) (lf 7315726437) (lf 7315726437)) (node (lf 3457327) (lf 9002686729286012026900) (lf 3457327) (lf 3457327))) (node (node (lf 2617548809) (lf 1080959575597105180) (lf 2617548809) (lf 2617548809)) (node (lf 5973286921) (lf 117661435084876) (lf 5973286921) (lf 5973286921)) (node (lf 110016824881924623630630988) (lf 6789032397843495747592) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3162487) (lf 9445480645749396258838) (lf 3162487) (lf 3162487)))) (node (node (node (lf 1122313) (lf 918841537910636588) (lf 7969822193439333613606) (lf 1122313)) (node (lf 16308920467) (lf 1008893184392675358) (lf 16308920467) (lf 16308920467)) (node (lf 103367511432038939215151174) (lf 1130512367516958732) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 13724936101522781798484) (lf 8707908112678497615880) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 9731948680) (lf 138546787237955) (lf 1153040260453302340) (lf 9731948680)) (node (lf 106115288719541) (lf 109962840309806) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510338135) (lf 1062934734277804054) (lf 6510338135) (lf 6510338135)) (node (lf 70927023841345) (lf 6125057700878335901710) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 1302559) (lf 900825488254632000) (lf 1302559) (lf 1302559)) (node (lf 1597507) (lf 8265060184905422045248) (lf 1597507) (lf 1597507)) (node (lf 7449944167) (lf 138001997414468) (lf 7449944167) (lf 7449944167)) (node (lf 3293509) (lf 8781397857995132813332) (lf 3293509) (lf 3293509))) (node (node (lf 860169) (lf 1144019866924613660) (lf 860169) (lf 860169)) (node (lf 1053954476615417994) (lf 1135039055815114830) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 130307497500845) (lf 8781316786604770230280) (lf 130307497500845) (lf 130307497500845)) (node (lf 3441023) (lf 8707754997987748134934) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 1597573) (lf 98966985670684) (lf 747687702660694052) (lf 1597573)) (node (lf 130303739076749) (lf 1144037459110920220) (lf 130303739076749) (lf 130303739076749)) (node (lf 5302231113) (lf 698134917183275016) (lf 5302231113) (lf 5302231113)) (node (lf 140203907735727) (lf 8707601867903835865096) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1155085) (lf 12080930868) (lf 9076843010646034153510) (lf 1155085)) (node (lf 134702591025301) (lf 8855247897879028072492) (lf 134702591025301) (lf 134702591025301)) (node (lf 5973401685) (lf 85221681168398) (lf 5973401685) (lf 5973401685)) (node (lf 135805189939383) (lf 7305649320498383061004) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 116560313360530) (lf 16107462768) (lf 9076861042636729712710) (lf 116560313360530)) (node (lf 2056363) (lf 123156980039726) (lf 2056363) (lf 2056363)) (node (lf 141302345474265) (lf 1130533259848810532) (lf 141302345474265) (lf 141302345474265)) (node (lf 1157564759124213952) (lf 972855590743736334) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 319523) (lf 14362476630) (lf 319523) (lf 319523)) (node (lf 98531217821735768159698950) (lf 7822338331533634011208) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9076870068535266164902) (lf 1130534361642156102) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3440987) (lf 8707908119275567382548) (lf 3440987) (lf 3440987)))) (node (node (node (lf 4630814725) (lf 131952334995484) (lf 9076626836764408348708) (lf 4630814725)) (node (lf 131403384971407) (lf 783713201815928862) (lf 131403384971407) (lf 131403384971407)) (node (lf 14430134419) (lf 972862740790706184) (lf 14430134419) (lf 14430134419)) (node (lf 925807) (lf 7305739390291907379208) (lf 925807) (lf 925807))) (node (node (lf 918828891648401546) (lf 12885450816) (lf 7969885253729721565240) (lf 918828891648401546)) (node (lf 101717107957927) (lf 8855355984270085161004) (lf 101717107957927) (lf 101717107957927)) (node (lf 1810643) (lf 1130494775867523092) (lf 1810643) (lf 1810643)) (node (lf 114852675792889672658288700) (lf 1044912086343778316) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 819742003734659206) (lf 109960827043868) (lf 9445804950002544263272) (lf 819742003734659206)) (node (lf 8523358271) (lf 9298113875234985246772) (lf 8523358271) (lf 8523358271)) (node (lf 1876131) (lf 1044926383417786406) (lf 1876131) (lf 1876131)) (node (lf 3375389) (lf 9003074035555431710734) (lf 3375389) (lf 3375389))) (node (node (lf 1368103) (lf 783720896249823260) (lf 1368103) (lf 1368103)) (node (lf 7047028807) (lf 131954818023496) (lf 7047028807) (lf 7047028807)) (node (lf 15906726059) (lf 1153059508886437992) (lf 15906726059) (lf 15906726059)) (node (lf 3195245) (lf 7305649325995941199894) (lf 3195245) (lf 3195245)))) (node (node (node (lf 4765048839) (lf 963877533244899358) (lf 9002983975657512042532) (lf 4765048839)) (node (lf 532525) (lf 8855301933377975222302) (lf 532525) (lf 532525)) (node (lf 134704738771093) (lf 698139315498287116) (lf 134704738771093) (lf 134704738771093)) (node (lf 140753663525096) (lf 7969885227341442498568) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 96217938911367) (lf 13690830883) (lf 9076861034940148318264) (lf 96217938911367)) (node (lf 9076626847213796245654) (lf 819750794927980590) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6241820749) (lf 1153059503249293332) (lf 6241820749) (lf 6241820749)) (node (lf 141304358953199) (lf 9445795892225754628108) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 5972860937) (lf 11543904300) (lf 5972860937) (lf 5972860937)) (node (lf 1581121) (lf 963870381587415094) (lf 1581121) (lf 1581121)) (node (lf 7315693637) (lf 1130522266074546232) (lf 7315693637) (lf 7315693637)) (node (lf 3506485) (lf 6789140490831622602772) (lf 3506485) (lf 3506485))) (node (node (lf 860199) (lf 1008905279020367900) (lf 860199) (lf 860199)) (node (lf 119310502125705) (lf 138552156323916) (lf 119310502125705) (lf 119310502125705)) (node (lf 132507057873069) (lf 8559928836122088685576) (lf 132507057873069) (lf 132507057873069)) (node (lf 3449251) (lf 8560117995003019984918) (lf 3449251) (lf 3449251)))) (node (node (node (lf 110510650499205) (lf 1008913530458210348) (lf 9076626837863919976486) (lf 110510650499205)) (node (lf 64325255864357) (lf 8855392005370522796062) (lf 64325255864357) (lf 64325255864357)) (node (lf 119311441748167) (lf 1130531059214909452) (lf 119311441748167) (lf 119311441748167)) (node (lf 139104664461493) (lf 9445777875628221857800) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 12013707411) (lf 1008922877850550356) (lf 1108013059601662020) (lf 12013707411)) (node (lf 12886417588) (lf 8265060175009817395246) (lf 12886417588) (lf 12886417588)) (node (lf 8523604055) (lf 1130537656955863062) (lf 8523604055) (lf 8523604055)) (node (lf 70926889525345) (lf 7969732108252646506510) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 855771350710796430) (lf 12886081600) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 680003) (lf 12885540928) (lf 680003) (lf 680003)) (node (lf 7986864231) (lf 138004279394372) (lf 7986864231) (lf 7986864231)) (node (lf 3293511) (lf 7969822183543728963604) (lf 3293511) (lf 3293511))) (node (node (lf 11745468587) (lf 112155421147164) (lf 11745468587) (lf 11745468587)) (node (lf 7315496973) (lf 123159530176596) (lf 7315496973) (lf 7315496973)) (node (lf 8855504637150434525356) (lf 6789077433839769534472) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 13087408156) (lf 8560262110191096102934) (lf 13087408156) (lf 13087408156))))) (node (node (node (node (lf 1597575) (lf 105557613084700) (lf 8707610890496253411364) (lf 1597575)) (node (lf 1062944631225090188) (lf 16912449564) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 7583948873) (lf 698139315229851656) (lf 7583948873) (lf 7583948873)) (node (lf 9372026984762366017710) (lf 9445471630853560107016) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 9887797121270128132100) (lf 12214362166) (lf 9003083055948826001446) (lf 9887797121270128132100)) (node (lf 9002857885867424759956) (lf 8855256905078282829868) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5973385289) (lf 1044920335231418382) (lf 5973385289) (lf 5973385289)) (node (lf 1112522164304265398) (lf 9445471633052583362572) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1237015) (lf 1135039060579942512) (lf 8781695132953935151192) (lf 1237015)) (node (lf 4094074909) (lf 139649654702126) (lf 4094074909) (lf 4094074909)) (node (lf 140752589668572) (lf 1107975678689460260) (lf 140752589668572) (lf 140752589668572)) (node (lf 3350935) (lf 8560181040999756775438) (lf 3350935) (lf 3350935))) (node (node (lf 1466531) (lf 1135039057157390448) (lf 1466531) (lf 1466531)) (node (lf 127008023044231) (lf 963880277192065096) (lf 127008023044231) (lf 127008023044231)) (node (lf 132506789404873) (lf 1153059506604736582) (lf 132506789404873) (lf 132506789404873)) (node (lf 3162467) (lf 9445777882225291624468) (lf 3162467) (lf 3162467)))) (node (node (node (lf 10000375941) (lf 548892) (lf 1062939679261229092) (lf 10000375941)) (node (lf 131404458745999) (lf 8264952079822667284510) (lf 131404458745999) (lf 131404458745999)) (node (lf 64327135158341) (lf 1062934733338279944) (lf 64327135158341) (lf 64327135158341)) (node (lf 925805) (lf 8781478916191355863048) (lf 925805) (lf 925805))) (node (node (lf 43433863667727) (lf 109964249645128) (lf 9002902921859335503928) (lf 43433863667727)) (node (lf 105015777091735) (lf 1080958476085739564) (lf 105015777091735) (lf 105015777091735)) (node (lf 1827027) (lf 891797948303196180) (lf 1827027) (lf 1827027)) (node (lf 141304224653533) (lf 1152998479011282956) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 963870386419851398) (lf 1179676) (lf 9076897092324469669996) (lf 963870386419851398)) (node (lf 8523341871) (lf 131953475846196) (lf 8523341871) (lf 8523341871)) (node (lf 1892515) (lf 1071947981182058534) (lf 1892515) (lf 1892515)) (node (lf 3490079) (lf 9445804900524521013262) (lf 3490079) (lf 3490079))) (node (node (lf 127005875364007) (lf 1008900880973791260) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729259986953) (lf 1080976068271784012) (lf 57729259986953) (lf 57729259986953)) (node (lf 9224444023324234301610) (lf 1108015261108060268) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3162479) (lf 8781388851895389683734) (lf 3162479) (lf 3162479)))) (node (node (node (lf 13355786375) (lf 10603749406) (lf 9003056033251550101540) (lf 13355786375)) (node (lf 1369155863667130412) (lf 9298059819944828796958) (lf 1369155863667130412) (lf 1369155863667130412)) (node (lf 1098999269653364884) (lf 1130493675819008012) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16443662547) (lf 9002902895471056437256) (lf 16443662547) (lf 16443662547))) (node (node (lf 783713206245908618) (lf 1135019269370642508) (lf 1044943972181000260) (lf 783713206245908618)) (node (lf 3825655861) (lf 864786791201767470) (lf 3825655861) (lf 3825655861)) (node (lf 6241755165) (lf 828747553654112278) (lf 6241755165) (lf 6241755165)) (node (lf 9445881521099734106334) (lf 6124994650483552600078) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 10330573028832359645192) (lf 1008901983707070510) (lf 10330573028832359645192) (lf 10330573028832359645192)) (node (lf 141300197744825) (lf 117659958689846) (lf 141300197744825) (lf 141300197744825)) (node (lf 15906709733) (lf 1130533261190987832) (lf 15906709733) (lf 15906709733)) (node (lf 3359035) (lf 8707601874500905631764) (lf 3359035) (lf 3359035))) (node (node (lf 466981) (lf 12214255644) (lf 466981) (lf 466981)) (node (lf 118760746303624) (lf 1008923970718318670) (lf 118760746303624) (lf 118760746303624)) (node (lf 139104396091621) (lf 6051198663690790535176) (lf 139104396091621) (lf 139104396091621)) (node (lf 3391869) (lf 891795194289618966) (lf 3391869) (lf 3391869)))) (node (node (node (lf 109960357789828) (lf 13087637548) (lf 1044926379994939430) (lf 109960357789828)) (node (lf 93091568025198314593337364) (lf 123155906297886) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135804250415303) (lf 1130534357749841932) (lf 135804250415303) (lf 135804250415303)) (node (lf 1135041812513980596) (lf 9445795890026731372552) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 14161436819) (lf 14228676692) (lf 1108015258624950340) (lf 14161436819)) (node (lf 1548467) (lf 954858784151945262) (lf 1548467) (lf 1548467)) (node (lf 8523603999) (lf 1130494776941264932) (lf 8523603999) (lf 8523603999)) (node (lf 141304359002353) (lf 9076536752677232869390) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 8191210140077751713934) (lf 112159850348620) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 46734412161093) (lf 9371909865326282195008) (lf 46734412161093) (lf 46734412161093)) (node (lf 7986798631) (lf 138004682096708) (lf 7986798631) (lf 7986798631)) (node (lf 3178833) (lf 9076626827968315326484) (lf 3178833) (lf 3178833))) (node (node (lf 15772016811) (lf 1135019264605519900) (lf 15772016811) (lf 15772016811)) (node (lf 120960038027404) (lf 9372026971011221946454) (lf 120960038027404) (lf 120960038027404)) (node (lf 1957999) (lf 8559964864919107715080) (lf 1957999) (lf 1957999)) (node (lf 112163273441356) (lf 8707908120375079010326) (lf 112163273441356) (lf 112163273441356)))))) (node (node (node (node (node (lf 286725) (lf 1597584) (lf 9076861016248450646038) (lf 286725)) (node (lf 7315234853) (lf 1080980466318344220) (lf 7315234853) (lf 7315234853)) (node (lf 5302214727) (lf 138553498501216) (lf 5302214727) (lf 5302214727)) (node (lf 69826438094895) (lf 9445408580458776805384) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 9597722763) (lf 107214061289518) (lf 9445624769733565399078) (lf 9597722763)) (node (lf 134702322573477) (lf 139648580960286) (lf 134702322573477) (lf 134702322573477)) (node (lf 8191327264458147414166) (lf 698140415144149006) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 69826975031351) (lf 9445399575458545303564) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 5704491029) (lf 14362894422) (lf 9445705852119044259910) (lf 5704491029)) (node (lf 1564843) (lf 1135002771931119662) (lf 1564843) (lf 1564843)) (node (lf 14967038111) (lf 891802896575283236) (lf 14967038111) (lf 14967038111)) (node (lf 141304358772929) (lf 7305739393590442262542) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 794655) (lf 117657408553038) (lf 794655) (lf 794655)) (node (lf 97926681115943859833552900) (lf 131954281152576) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638257831) (lf 140754333728836) (lf 15638257831) (lf 15638257831)) (node (lf 3391829) (lf 1153002877057794068) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1597587) (lf 112163272884252) (lf 828752495953510436) (lf 1597587)) (node (lf 3154436111) (lf 7084324430306089467934) (lf 3154436111) (lf 3154436111)) (node (lf 1513271053890732108) (lf 1130494775062216712) (lf 1513271053890732108) (lf 1513271053890732108)) (node (lf 1974385) (lf 8560036922513145774088) (lf 1974385) (lf 1974385))) (node (node (lf 95117487743109) (lf 107215269249088) (lf 972878680487919672) (lf 95117487743109)) (node (lf 65424767508503) (lf 105564659515436) (lf 65424767508503) (lf 65424767508503)) (node (lf 123709622493385) (lf 1130534357884059662) (lf 123709622493385) (lf 123709622493385)) (node (lf 2089211) (lf 7969822179145682452492) (lf 2089211) (lf 2089211))) (node (node (lf 100615985488019) (lf 17046683715) (lf 9445840970003470270552) (lf 100615985488019)) (node (lf 12953559221) (lf 109963242962996) (lf 12953559221) (lf 12953559221)) (node (lf 876647) (lf 1130504672680280102) (lf 876647) (lf 876647)) (node (lf 3244301) (lf 8781623034677966864398) (lf 3244301) (lf 3244301))) (node (node (lf 125906229502117) (lf 810734797835190300) (lf 125906229502117) (lf 125906229502117)) (node (lf 1035945575395639430) (lf 116561655005256) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 128108541542600) (lf 1062977065811017832) (lf 128108541542600) (lf 128108541542600)) (node (lf 3178857) (lf 9076870022348193775636) (lf 3178857) (lf 3178857)))) (node (node (node (lf 2617319431) (lf 139651063988252) (lf 8781541981979301953572) (lf 2617319431)) (node (lf 1071961176664227982) (lf 819741998834958366) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 102762974726248130400632900) (lf 1130537656016338952) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507192107241) (lf 972852292208853000) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 9961593105864873598982) (lf 112163272900684) (lf 8781623057767711047736) (lf 9961593105864873598982)) (node (lf 100617327796375) (lf 123156845821996) (lf 100617327796375) (lf 100617327796375)) (node (lf 2056403) (lf 1130533258775068692) (lf 2056403) (lf 2056403)) (node (lf 9445872513899808129212) (lf 8707908114877520871436) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 188425) (lf 1008893187614048286) (lf 188425) (lf 188425)) (node (lf 17114341567) (lf 105565330604086) (lf 17114341567) (lf 17114341567)) (node (lf 1990819) (lf 1153012774474874918) (lf 1990819) (lf 1990819)) (node (lf 3227943) (lf 7969669061156398088212) (lf 3227943) (lf 3227943))) (node (node (lf 8486322024707295297670) (lf 918829986595848220) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933166948361) (lf 116561923440716) (lf 48933166948361) (lf 48933166948361)) (node (lf 68727060930605) (lf 1153055655428358260) (lf 68727060930605) (lf 68727060930605)) (node (lf 3195253) (lf 8560036930209727168534) (lf 3195253) (lf 3195253)))) (node (node (node (lf 13355901063) (lf 864785697394393132) (lf 9076870031144286797860) (lf 13355901063)) (node (lf 16308936883) (lf 112160789856286) (lf 16308936883) (lf 16308936883)) (node (lf 65426915254295) (lf 85221546950668) (lf 65426915254295) (lf 65426915254295)) (node (lf 68727329415253) (lf 8781623031379431981064) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 79724123619464) (lf 1335374) (lf 1044953867785797700) (lf 79724123619464)) (node (lf 4362543157) (lf 7527172397661583638574) (lf 4362543157) (lf 4362543157)) (node (lf 14832804045) (lf 972862741730230294) (lf 14832804045) (lf 14832804045)) (node (lf 2105473) (lf 8781325797102559870990) (lf 2105473) (lf 2105473))) (node (node (lf 1269899) (lf 12080775220) (lf 1269899) (lf 1269899)) (node (lf 140750441922748) (lf 8265042170506912530496) (lf 140750441922748) (lf 140750441922748)) (node (lf 16443547813) (lf 1153022670079524920) (lf 16443547813) (lf 16443547813)) (node (lf 3195205) (lf 747678906567671828) (lf 3195205) (lf 3195205))) (node (node (lf 7046733833) (lf 1008911876090232860) (lf 7046733833) (lf 7046733833)) (node (lf 15772262603) (lf 15033172046) (lf 15772262603) (lf 15772262603)) (node (lf 132507057627309) (lf 7969660047360073564168) (lf 132507057627309) (lf 132507057627309)) (node (lf 3359103) (lf 1153003976569421846) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1138821) (lf 94568939094044) (lf 9076897045045469675542) (lf 1138821)) (node (lf 130303739125901) (lf 14362001436) (lf 130303739125901) (lf 130303739125901)) (node (lf 7449731087) (lf 139654083887216) (lf 7449731087) (lf 7449731087)) (node (lf 132507192090799) (lf 7305649318299359805448) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 13624270987) (lf 1144009973803499566) (lf 8707908129171172032550) (lf 13624270987)) (node (lf 134702859493557) (lf 9297942734051098345516) (lf 134702859493557) (lf 134702859493557)) (node (lf 9076798001593970114710) (lf 1130494775464869902) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140204310323415) (lf 9445408582657800060940) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 117110136283269) (lf 15033983072) (lf 9076843028238220197958) (lf 117110136283269)) (node (lf 1466523) (lf 117659421818926) (lf 1466523) (lf 1466523)) (node (lf 794713) (lf 1044925283906158628) (lf 794713) (lf 794713)) (node (lf 141303419248833) (lf 9002839848374808018958) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 6510092317) (lf 139647641436238) (lf 6510092317) (lf 6510092317)) (node (lf 98530627489893313900199942) (lf 139650862661696) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16577781959) (lf 1062958374113345606) (lf 16577781959) (lf 16577781959)) (node (lf 3490135) (lf 9445624759837960749076) (lf 3490135) (lf 3490135)))) (node (node (node (lf 4630585349) (lf 117660831105052) (lf 8707691955289546227748) (lf 4630585349)) (node (lf 91277957943849737030778894) (lf 94568603549726) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14430150867) (lf 137997836648456) (lf 14430150867) (lf 14430150867)) (node (lf 7584211049) (lf 9076545756577952743432) (lf 7584211049) (lf 7584211049))) (node (node (lf 774698310208405636) (lf 1008913531800387648) (lf 1098979471933341752) (lf 774698310208405636)) (node (lf 93696104730989123407855638) (lf 918828887218683948) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123159866671304) (lf 738675560972320788) (lf 123159866671304) (lf 123159866671304)) (node (lf 70926889558125) (lf 9076626823570268815372) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 118208171532423) (lf 95667175669788) (lf 9445795942803289505896) (lf 118208171532423)) (node (lf 16980091061) (lf 9298077846437966217268) (lf 16980091061) (lf 16980091061)) (node (lf 1925349) (lf 1130512369261789222) (lf 1925349) (lf 1925349)) (node (lf 3293455) (lf 8781695092272004923406) (lf 3293455) (lf 3293455))) (node (node (lf 1026915284114751620) (lf 1080950779503951900) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729259987013) (lf 123158724870216) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449976939) (lf 1130537662458789992) (lf 7449976939) (lf 7449976939)) (node (lf 3309929) (lf 6125057705276382412822) (lf 3309929) (lf 3309929)))) (node (node (node (lf 4764852231) (lf 918841536971112478) (lf 8560262117887677497380) (lf 4764852231)) (node (lf 532527) (lf 7527136360068471586846) (lf 532527) (lf 532527)) (node (lf 119311307530389) (lf 1153059502443986952) (lf 119311307530389) (lf 119311307530389)) (node (lf 132507124990184) (lf 1098953083654275080) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 96216999387271) (lf 1008918479804039244) (lf 8781695115361749106744) (lf 96216999387271)) (node (lf 7010591510958326464662) (lf 138550008840236) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956932425629850) (lf 1130537656821645332) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 115457138711704186634616894) (lf 8781713105571002810380) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 466965) (lf 918828891647868972) (lf 466965) (lf 466965)) (node (lf 12819226783) (lf 7822338321638029361206) (lf 12819226783) (lf 12819226783)) (node (lf 7852597349) (lf 891813891691561016) (lf 7852597349) (lf 7852597349)) (node (lf 3326257) (lf 9076473705580984451092) (lf 3326257) (lf 3326257))) (node (node (lf 7046750245) (lf 11677319196) (lf 7046750245) (lf 7046750245)) (node (lf 7047028745) (lf 123158993305676) (lf 7047028745) (lf 7047028745)) (node (lf 110016382146554406048989228) (lf 6051171642093026263048) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3252619) (lf 828744799372115990) (lf 3252619) (lf 3252619)))) (node (node (node (lf 73735) (lf 107213927071788) (lf 8560118003799113007142) (lf 73735)) (node (lf 8929043885775664726162) (lf 1080950779504345118) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 103366625961301253300994070) (lf 972862741059141644) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 13724904574675183108148) (lf 8781695088973470040072) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 9731932296) (lf 138551552344142) (lf 1062977062656868420) (lf 9731932296)) (node (lf 105565532897460) (lf 918829986730311726) (lf 105565532897460) (lf 105565532897460)) (node (lf 6510338127) (lf 1071941933532561430) (lf 6510338127) (lf 6510338127)) (node (lf 70927023743073) (lf 6789140487533087719438) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 2080563215) (lf 105562780581952) (lf 2080563215) (lf 2080563215)) (node (lf 565315) (lf 112163071557696) (lf 565315) (lf 565315)) (node (lf 7986815079) (lf 118757658394692) (lf 7986815079) (lf 7986815079)) (node (lf 3162439) (lf 9002758786880050085908) (lf 3162439) (lf 3162439))) (node (node (lf 7046897673) (lf 918844280247222300) (lf 7046897673) (lf 7046897673)) (node (lf 1679437) (lf 16912449614) (lf 1679437) (lf 1679437)) (node (lf 139104127393965) (lf 9002677715489687502856) (lf 139104127393965) (lf 139104127393965)) (node (lf 3473791) (lf 8781541974282720559126) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 1138823) (lf 107214463729692) (lf 7305658340891777351716) (lf 1138823)) (node (lf 130304812884109) (lf 16107044892) (lf 130304812884109) (lf 130304812884109)) (node (lf 6510207053) (lf 1130480481410842632) (lf 6510207053) (lf 6510207053)) (node (lf 140203773485231) (lf 8781388844198808289288) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 24740957888523) (lf 12080144436) (lf 9445777892120896274470) (lf 24740957888523)) (node (lf 134702322458773) (lf 98967589650476) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510288983) (lf 137998239301646) (lf 6510288983) (lf 6510288983)) (node (lf 1144050111280365782) (lf 7969732107153134878732) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 954862087049461892) (lf 16107044931) (lf 9445831952908610863174) (lf 954862087049461892)) (node (lf 9224227824150015983770) (lf 9371954891426951331886) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1153045214564942040) (lf 1071946881670430756) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3162371) (lf 1044913185855406094) (lf 3162371) (lf 3162371))) (node (node (lf 1351843) (lf 15033565280) (lf 1351843) (lf 1351843)) (node (lf 127008023060679) (lf 8855355999663247949896) (lf 127008023060679) (lf 127008023060679)) (node (lf 1908841) (lf 1130537660177088582) (lf 1908841) (lf 1908841)) (node (lf 3490139) (lf 8781695095570539806740) (lf 3490139) (lf 3490139)))) (node (node (node (lf 9463472261) (lf 131948912074780) (lf 891802890871013412) (lf 9463472261)) (node (lf 105015105872015) (lf 8855220868584682405918) (lf 105015105872015) (lf 105015105872015)) (node (lf 16309182611) (lf 1130522262853320712) (lf 16309182611) (lf 16309182611)) (node (lf 70926084186217) (lf 7969822176946659196936) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 918828891447050372) (lf 13087801408) (lf 8560181064089500958776) (lf 918828891447050372)) (node (lf 101717107957911) (lf 112161729380396) (lf 101717107957911) (lf 101717107957911)) (node (lf 1810635) (lf 828747553519894548) (lf 1810635) (lf 1810635)) (node (lf 114852675792889672121417788) (lf 1062926485121695756) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 963857191810515078) (lf 9664315420) (lf 9445831971600308535400) (lf 963857191810515078)) (node (lf 4228309039) (lf 117659824472116) (lf 4228309039) (lf 4228309039)) (node (lf 1925351) (lf 1130531060959739942) (lf 1925351) (lf 1925351)) (node (lf 3440925) (lf 9076861011850404134926) (lf 3440925) (lf 3440925))) (node (node (lf 3691372583) (lf 819749693805658140) (lf 3691372583) (lf 3691372583)) (node (lf 4899528713) (lf 138551887888456) (lf 4899528713) (lf 4899528713)) (node (lf 16040943819) (lf 1071986464089030764) (lf 16040943819) (lf 16040943819)) (node (lf 3244397) (lf 7969732112650693017622) (lf 3244397) (lf 3244397)))) (node (node (node (lf 9597689991) (lf 1008913529518686238) (lf 9076770951952484466724) (lf 9597689991)) (node (lf 925741) (lf 105563719991326) (lf 925741) (lf 925741)) (node (lf 1098999269854716114) (lf 1130484879725854732) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1990771) (lf 8560181037701221892104) (lf 1990771) (lf 1990771))) (node (node (lf 6420178585566483398790) (lf 13690830915) (lf 9076870042139403075640) (lf 6420178585566483398790)) (node (lf 9076653869361651826838) (lf 7896026214343152943150) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8389369941) (lf 738675561106538518) (lf 8389369941) (lf 8389369941)) (node (lf 141304358887647) (lf 9445804899425009385484) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 466953) (lf 1135001673762045996) (lf 466953) (lf 466953)) (node (lf 532537) (lf 1008906378532208694) (lf 532537) (lf 532537)) (node (lf 7315693605) (lf 1044936279022436408) (lf 7315693605) (lf 7315693605)) (node (lf 3359031) (lf 7305649324896429572116) (lf 3359031) (lf 3359031))) (node (node (lf 3825524745) (lf 12080021532) (lf 3825524745) (lf 3825524745)) (node (lf 128106595147913) (lf 139651667968076) (lf 128106595147913) (lf 128106595147913)) (node (lf 139104127639757) (lf 8707502788712033533960) (lf 139104127639757) (lf 139104127639757)) (node (lf 3187075) (lf 8707691947592964833302) (lf 3187075) (lf 3187075)))) (node (node (node (lf 79174032212100) (lf 1080958479508570156) (lf 9445561719338782097446) (lf 79174032212100)) (node (lf 64325255864341) (lf 116558836432926) (lf 64325255864341) (lf 64325255864341)) (node (lf 119311441748119) (lf 1062934733606715404) (lf 119311441748119) (lf 119311441748119)) (node (lf 139104664330421) (lf 8781713103371979554824) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 14161191059) (lf 1080980466318344259) (lf 1153049056546455620) (lf 14161191059)) (node (lf 516147) (lf 8855355985369596788782) (lf 516147) (lf 516147)) (node (lf 6376054815) (lf 1130538756467507222) (lf 6376054815) (lf 6376054815)) (node (lf 70926889525313) (lf 8560027918612425900046) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 999886538786652302) (lf 1144019868133081152) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1630403) (lf 1144019866924728384) (lf 1630403) (lf 1630403)) (node (lf 7449927751) (lf 129752774836292) (lf 7449927751) (lf 7449927751)) (node (lf 3342663) (lf 8560117993903508357140) (lf 3342663) (lf 3342663))) (node (node (lf 11611234443) (lf 954875276826345500) (lf 11611234443) (lf 11611234443)) (node (lf 59928551661581) (lf 131955623329876) (lf 59928551661581) (lf 59928551661581)) (node (lf 9298240007368015970476) (lf 675614715459846152) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 107212988088350) (lf 8781623039076013375510) (lf 107212988088350) (lf 107212988088350))))) (node (node (node (node (lf 1204363) (lf 107215269134364) (lf 8781397866791225835556) (lf 1204363)) (node (lf 1062952877763674252) (lf 17046683676) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 7584096335) (lf 698140414741495816) (lf 7584096335) (lf 7584096335)) (node (lf 1080995317913796782) (lf 6789149491433807593480) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 9887797121271134789642) (lf 13087719478) (lf 9076870032243798425638) (lf 9887797121271134789642)) (node (lf 9002839869819446395028) (lf 7527136367765052981292) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6510288969) (lf 1130531059349127182) (lf 6510288969) (lf 6510288969)) (node (lf 1144050110474928310) (lf 747674508521160716) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 3691241495) (lf 16912769148) (lf 9076843038133824847960) (lf 3691241495)) (node (lf 8389107765) (lf 100067638165556) (lf 8389107765) (lf 8389107765)) (node (lf 140752589668568) (lf 1130538757407031332) (lf 140752589668568) (lf 140752589668568)) (node (lf 3482023) (lf 9076689875064563744782) (lf 3482023) (lf 3482023))) (node (node (lf 1351717) (lf 16912613500) (lf 1351717) (lf 1351717)) (node (lf 1035945575462789314) (lf 1080973869248528456) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 132506789388489) (lf 1130531064315183192) (lf 132506789388489) (lf 132506789388489)) (node (lf 3195235) (lf 9003074038853966594068) (lf 3195235) (lf 3195235)))) (node (node (node (lf 11074117765) (lf 1597468) (lf 1153011673150816292) (lf 11074117765)) (node (lf 855780147877691534) (lf 98966650126366) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 64327403610181) (lf 1130533257969762312) (lf 64327403610181) (lf 64327403610181)) (node (lf 8657969257) (lf 9002839845076273135624) (lf 8657969257) (lf 8657969257))) (node (node (lf 9961448981879698046982) (lf 13422362691) (lf 9076689898154307928120) (lf 9961448981879698046982)) (node (lf 135802505339063) (lf 11543363628) (lf 135802505339063) (lf 135802505339063)) (node (lf 1827019) (lf 1130522263658627092) (lf 1827019) (lf 1827019)) (node (lf 141304224653501) (lf 8560181039900245147660) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 7896026205551422750854) (lf 783713206245113886) (lf 9445831974898843418734) (lf 7896026205551422750854)) (node (lf 8523341855) (lf 9298239976024551850036) (lf 8523341855) (lf 8523341855)) (node (lf 1990891) (lf 1130534359494672422) (lf 1990891) (lf 1990891)) (node (lf 3195173) (lf 9445840929321540042766) (lf 3195173) (lf 3195173))) (node (node (lf 819750800901554310) (lf 1080958476085461020) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 5973286981) (lf 13690847308) (lf 5973286981) (lf 5973286981)) (node (lf 1941613) (lf 1130538762238869612) (lf 1941613) (lf 1941613)) (node (lf 3244399) (lf 9076536757075279380502) (lf 3244399) (lf 3244399)))) (node (node (node (lf 10134610055) (lf 13087522846) (lf 9076843009546522525732) (lf 10134610055)) (node (lf 1466419) (lf 918821190637289502) (lf 1466419) (lf 1466419)) (node (lf 1098999269854716052) (lf 747682759690207244) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 16443662515) (lf 9076689871766028861448) (lf 16443662515) (lf 16443662515))) (node (node (lf 783713206245908614) (lf 1144026463994478659) (lf 1062958370958917700) (lf 783713206245908614)) (node (lf 3825655861) (lf 8265006131814288850990) (lf 3825655861) (lf 3825655861)) (node (lf 8389369885) (lf 85222218039318) (lf 8389369885) (lf 8389369885)) (node (lf 9445881521099734106302) (lf 6789077437138304417806) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 237595) (lf 1080959577745129518) (lf 237595) (lf 237595)) (node (lf 141300197728441) (lf 123157516910646) (lf 141300197728441) (lf 141300197728441)) (node (lf 16443580645) (lf 1071957876786708536) (lf 16443580645) (lf 16443580645)) (node (lf 3391803) (lf 8781388850795878055956) (lf 3391803) (lf 3391803))) (node (node (lf 303113) (lf 1135007169977434140) (lf 303113) (lf 303113)) (node (lf 127556839325832) (lf 1080981565829988430) (lf 127556839325832) (lf 127556839325832)) (node (lf 132507057823949) (lf 6124985639985762959368) (lf 132507057823949) (lf 132507057823949)) (node (lf 3416479) (lf 972859988790247446) (lf 3416479) (lf 3416479)))) (node (node (node (lf 109960827576454) (lf 1135014320024813612) (lf 1153012772662444070) (lf 109960827576454)) (node (lf 93091568025198314593222676) (lf 131951999451166) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 119311441649815) (lf 1130537656284774412) (lf 119311441649815) (lf 119311441649815)) (node (lf 1135041812513849524) (lf 9076870015751124008968) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 7748434236364146507923) (lf 1135023662652096579) (lf 1153051255569743940) (lf 7748434236364146507923)) (node (lf 1548459) (lf 963865983540903982) (lf 1548459) (lf 1548459)) (node (lf 15101321431) (lf 828752501791981604) (lf 15101321431) (lf 15101321431)) (node (lf 141304359002337) (lf 7305658328797149446158) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 253981) (lf 954875280852942924) (lf 253981) (lf 253981)) (node (lf 97926681115943860034904130) (lf 8855446067257749012544) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 6912794663) (lf 134150821412932) (lf 6912794663) (lf 6912794663)) (node (lf 3211601) (lf 891794094777991188) (lf 3211601) (lf 3211601))) (node (node (lf 8633859947400709554314) (lf 117653516173340) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 129756131049612) (lf 139652339056726) (lf 129756131049612) (lf 129756131049612)) (node (lf 69826572574799) (lf 8707538817509052563464) (lf 69826572574799) (lf 69826572574799)) (node (lf 10939924558) (lf 8781695096670051434518) (lf 10939924558) (lf 10939924558)))))) (node (node (node (node (node (lf 90119) (lf 138549405024380) (lf 9445795897723312766998) (lf 90119)) (node (lf 7315234829) (lf 14227767324) (lf 7315234829) (lf 7315234829)) (node (lf 6375989319) (lf 139653010145376) (lf 6375989319) (lf 6375989319)) (node (lf 110620845065368920025317422) (lf 6125057697579801018376) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 11476770955) (lf 1080959579020197934) (lf 8560262118987189125158) (lf 11476770955)) (node (lf 134702322573461) (lf 7527055302971760164908) (lf 134702322573461) (lf 134702322573461)) (node (lf 9076798002144061571222) (lf 1130485979371716622) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 13798700558169410289718) (lf 6124994649384040972300) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 5704687637) (lf 1135024762163740739) (lf 8707908146763358076998) (lf 5704687637)) (node (lf 1564827) (lf 1144009971320078382) (lf 1564827) (lf 1564827)) (node (lf 17114587295) (lf 1130512369127571492) (lf 17114587295) (lf 17114587295)) (node (lf 141304224686305) (lf 8560117990604973473806) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 6510092319) (lf 123154966773838) (lf 6510092319) (lf 6510092319)) (node (lf 1630279) (lf 9298239982621621616704) (lf 1630279) (lf 1630279)) (node (lf 16577847527) (lf 1130522267014070342) (lf 16577847527) (lf 16577847527)) (node (lf 3424597) (lf 8560181044298291658772) (lf 3424597) (lf 3424597)))) (node (node (node (lf 7158066364012550996100) (lf 5235040284) (lf 7305739405685070168100) (lf 7158066364012550996100)) (node (lf 7449468967) (lf 7527046288075924013086) (lf 7449468967) (lf 7449468967)) (node (lf 1513271053890732104) (lf 828747552714588168) (lf 1513271053890732104) (lf 1513271053890732104)) (node (lf 62129856946281) (lf 8707610875103090622472) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 112709673787525) (lf 954870336271843392) (lf 1044936275599589432) (lf 112709673787525)) (node (lf 65424633159703) (lf 7527172396562072010796) (lf 65424633159703) (lf 65424633159703)) (node (lf 123159866687700) (lf 1130537656418992142) (lf 123159866687700) (lf 123159866687700)) (node (lf 2056435) (lf 8560117989505461846028) (lf 2056435) (lf 2056435))) (node (node (lf 118208171532435) (lf 17047249022) (lf 8781713156148537688168) (lf 118208171532435)) (node (lf 12953559213) (lf 7822338320538517733428) (lf 12953559213) (lf 12953559213)) (node (lf 942187) (lf 91269867536422) (lf 942187) (lf 942187)) (node (lf 3162383) (lf 9076770939857856561166) (lf 3162383) (lf 3162383))) (node (node (lf 125906229436549) (lf 864777994168942620) (lf 125906229436549) (lf 125906229436549)) (node (lf 1646665) (lf 8265105225299742343240) (lf 1646665) (lf 1646665)) (node (lf 131957033582792) (lf 1130533264412213352) (lf 131957033582792) (lf 131957033582792)) (node (lf 3211625) (lf 9445804903823055896596) (lf 3211625) (lf 3211625)))) (node (node (node (lf 4764803079) (lf 864780749256523806) (lf 9002902910864219226148) (lf 4764803079)) (node (lf 385069) (lf 8855256897381701435422) (lf 385069) (lf 385069)) (node (lf 102762089264516544363790356) (lf 1107970729612066824) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 141303419363565) (lf 1044909887320522760) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 87420906365067) (lf 954875276826345507) (lf 9002983986652628320312) (lf 87420906365067)) (node (lf 135801968418967) (lf 9371954890327439704108) (lf 135801968418967) (lf 135801968418967)) (node (lf 1728667) (lf 1071941933398343700) (lf 1728667) (lf 1728667)) (node (lf 9335178535360133824700) (lf 8781695091172493295628) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 466967) (lf 10604380190) (lf 466967) (lf 466967)) (node (lf 12819292335) (lf 900819986267308086) (lf 12819292335) (lf 12819292335)) (node (lf 8929278100447367282850) (lf 1153059504457252902) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3309863) (lf 8707538824106122330132) (lf 3309863) (lf 3309863))) (node (node (lf 319525) (lf 95662746484764) (lf 319525) (lf 319525)) (node (lf 57729259970569) (lf 9298113888429124780108) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129722466349) (lf 1153059509691744372) (lf 62129722466349) (lf 62129722466349)) (node (lf 3277173) (lf 8781397859094644441110) (lf 3277173) (lf 3277173)))) (node (node (node (lf 13356032135) (lf 918828887084204067) (lf 828753595465138214) (lf 13356032135)) (node (lf 12282388627) (lf 9298077834343338311710) (lf 12282388627) (lf 12282388627)) (node (lf 47834326425623) (lf 137998105083916) (lf 47834326425623) (lf 47834326425623)) (node (lf 68727329300565) (lf 9076770936559321677832) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 79724123619464) (lf 639043) (lf 1062968266563715140) (lf 79724123619464)) (node (lf 466997) (lf 900815588220796974) (lf 466997) (lf 466997)) (node (lf 16980353237) (lf 1044920335768289302) (lf 16980353237) (lf 16980353237)) (node (lf 70927023841393) (lf 9076473702282449567758) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 1946329101) (lf 1008906381753581622) (lf 1946329101) (lf 1946329101)) (node (lf 140750441922744) (lf 109964048269376) (lf 140750441922744) (lf 140750441922744)) (node (lf 1099008067021611172) (lf 1153059505665212472) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3227973) (lf 7969741118750436147220) (lf 3227973) (lf 3227973))) (node (node (lf 466953) (lf 1080969471201902620) (lf 466953) (lf 466953)) (node (lf 13758980235) (lf 1144037459110920270) (lf 13758980235) (lf 13758980235)) (node (lf 139104127590605) (lf 8559955857719852957704) (lf 139104127590605) (lf 139104127590605)) (node (lf 3383707) (lf 7969885235038023893014) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1204357) (lf 107213926793244) (lf 9445840933719586553878) (lf 1204357)) (node (lf 103915460010125) (lf 1135024762163740700) (lf 103915460010125) (lf 103915460010125)) (node (lf 61028197523471) (lf 9372081028500401651824) (lf 61028197523471) (lf 61028197523471)) (node (lf 140203907735783) (lf 7969732104954111623176) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 13624500363) (lf 1008905283517022260) (lf 8781695105466144456742) (lf 13624500363)) (node (lf 101716973625493) (lf 7527082324569524437036) (lf 101716973625493) (lf 101716973625493)) (node (lf 1777753) (lf 828747553117241358) (lf 1777753) (lf 1777753)) (node (lf 140204310323383) (lf 6789140486433576091660) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 98966046916740) (lf 1135030262339436640) (lf 9445777909713082318918) (lf 98966046916740)) (node (lf 2056371) (lf 9371909855430677545006) (lf 2056371) (lf 2056371)) (node (lf 1056865) (lf 1130531060825522212) (lf 1056865) (lf 1056865)) (node (lf 1157564759124345056) (lf 9445561706144642564110) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 794689) (lf 14228258900) (lf 794689) (lf 794689)) (node (lf 98531217785703672605851654) (lf 9372081002112122585152) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16577781927) (lf 1130533262130511942) (lf 16577781927) (lf 16577781927)) (node (lf 3359067) (lf 8560262109091584475156) (lf 3359067) (lf 3359067)))) (node (node (node (lf 4630618117) (lf 123156241842204) (lf 8781478931584518651940) (lf 4630618117)) (node (lf 96218744414351) (lf 9297933719155262193694) (lf 96218744414351) (lf 96218744414351)) (node (lf 16309199059) (lf 891797947497889800) (lf 16309199059) (lf 16309199059)) (node (lf 7584211049) (lf 9445480638052814864392) (lf 7584211049) (lf 7584211049))) (node (node (lf 918813498284261508) (lf 1080969474624847936) (lf 1107986671322300472) (lf 918813498284261508)) (node (lf 93696104703966975552176150) (lf 7896125292435443646508) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 104576584825608356753915930) (lf 1130493676355878932) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 70926889558077) (lf 9445561705045130936332) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 118209782210711) (lf 98965710602268) (lf 9003083092232709718120) (lf 118209782210711)) (node (lf 16980091053) (lf 12080234548) (lf 16980091053) (lf 16980091053)) (node (lf 1990885) (lf 972868789379727398) (lf 1990885) (lf 1990885)) (node (lf 3326223) (lf 9003056021156922195982) (lf 3326223) (lf 3326223))) (node (node (lf 1026919682161262724) (lf 10603446300) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 40136939708425) (lf 9298167929425630068808) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040960235) (lf 1108013062084804712) (lf 16040960235) (lf 16040960235)) (node (lf 3342697) (lf 6789140491931134230550) (lf 3342697) (lf 3342697)))) (node (node (node (lf 2617434119) (lf 107212987547678) (lf 8707836070477622345764) (lf 2617434119)) (node (lf 925743) (lf 864777995108745246) (lf 925743) (lf 925743)) (node (lf 134705007239381) (lf 698136016963354636) (lf 134705007239381) (lf 134705007239381)) (node (lf 140753663541484) (lf 1107960283043233800) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 96217938927759) (lf 1080976068271767587) (lf 9003056044246666379320) (lf 96217938927759)) (node (lf 9076653869361651925158) (lf 8264952088618760306734) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810525) (lf 1153002877057458196) (lf 1810525) (lf 1810525)) (node (lf 115457138711704186097745982) (lf 9003074034455920082956) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 729109) (lf 94567664304172) (lf 729109) (lf 729109)) (node (lf 17114325167) (lf 7896125297933001785398) (lf 17114325167) (lf 17114325167)) (node (lf 7047258181) (lf 1130512370469748792) (lf 7047258181) (lf 7047258181)) (node (lf 3375413) (lf 9445408587055846572052) (lf 3375413) (lf 3375413))) (node (node (lf 466983) (lf 864790088797028380) (lf 466983) (lf 466983)) (node (lf 57730333745161) (lf 131955086458956) (lf 57730333745161) (lf 57730333745161)) (node (lf 139104396091627) (lf 6124958618387998687240) (lf 139104396091627) (lf 139104396091627)) (node (lf 3277175) (lf 7305739397988488773654) (lf 3277175) (lf 3277175)))) (node (node (node (lf 598025) (lf 954870334929666092) (lf 8707691956389057855526) (lf 598025)) (node (lf 1482805) (lf 10603839518) (lf 1482805) (lf 1482805)) (node (lf 103367511432038939215151126) (lf 1130522263121756172) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139104664576181) (lf 9003056017858387312648) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1543675923) (lf 139651063988302) (lf 1071984262045827140) (lf 1543675923)) (node (lf 12416630964) (lf 7822338317239982850094) (lf 12416630964) (lf 12416630964)) (node (lf 8523620447) (lf 1130534358420930582) (lf 8523620447) (lf 8523620447)) (node (lf 70927023743041) (lf 738668408778031118) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 86441664369572064459407374) (lf 1008911879311720512) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 581699) (lf 1008911876090347584) (lf 581699) (lf 581699)) (node (lf 7047274567) (lf 138003205521476) (lf 7047274567) (lf 7047274567)) (node (lf 3211591) (lf 9076545763175022510100) (lf 3211591) (lf 3211591))) (node (node (lf 1400875) (lf 1008916274136809500) (lf 1400875) (lf 1400875)) (node (lf 7315497029) (lf 17046683726) (lf 7315497029) (lf 7315497029)) (node (lf 9298240007368016167116) (lf 9076464691784659927048) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3506559) (lf 9076689879462610255894) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 1204359) (lf 107214597963804) (lf 7969741127546529169444) (lf 1204359)) (node (lf 846771849111306380) (lf 1135039055815114780) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 7583948877) (lf 698136016694919176) (lf 7583948877) (lf 7583948877)) (node (lf 140203773452463) (lf 9002749773083725561864) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 42334217805837) (lf 13087703092) (lf 8781713119864653971494) (lf 42334217805837)) (node (lf 6936804533563976614036) (lf 9297969755648862617644) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5973401673) (lf 891797947900542990) (lf 5973401673) (lf 5973401673)) (node (lf 1144050111280365750) (lf 8560027917512914272268) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 954862087049461892) (lf 16107724912) (lf 9445840960107865620550) (lf 954862087049461892)) (node (lf 1548349) (lf 131953073193006) (lf 1548349) (lf 1548349)) (node (lf 123709958095064) (lf 1130534359360454692) (lf 123709958095064) (lf 123709958095064)) (node (lf 3187075) (lf 1152999578522910734) (lf 3187075) (lf 3187075))) (node (node (lf 1368227) (lf 1144037460319125600) (lf 1368227) (lf 1368227)) (node (lf 118210990497927) (lf 112163608428616) (lf 118210990497927) (lf 118210990497927)) (node (lf 7584161865) (lf 1130538759688732742) (lf 7584161865) (lf 7584161865)) (node (lf 3318163) (lf 9003056024455457079316) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10000343173) (lf 131954482479132) (lf 972867685371641892) (lf 10000343173)) (node (lf 131404458746023) (lf 95668115193886) (lf 131404458746023) (lf 131404458746023)) (node (lf 8929188018558074372242) (lf 1044920334828765192) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7584194665) (lf 8560117987306438590472) (lf 7584194665) (lf 7584194665))) (node (node (lf 918828891648401540) (lf 918844288233209928) (lf 8707755016679445807160) (lf 918828891648401540)) (node (lf 135802102669491) (lf 9371864818334892130348) (lf 135802102669491) (lf 135802102669491)) (node (lf 2056413) (lf 1130504671472320532) (lf 2056413) (lf 2056413)) (node (lf 114852565098911132447113276) (lf 1098955282677530636) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 963870386419851410) (lf 116557896908828) (lf 9445840978799563292776) (lf 963870386419851410)) (node (lf 8523341879) (lf 123157382692916) (lf 8523341879) (lf 8523341879)) (node (lf 1990887) (lf 1062940781927301158) (lf 1990887) (lf 1990887)) (node (lf 3490077) (lf 9445795893325266255886) (lf 3490077) (lf 3490077))) (node (node (lf 88859811120685952352403462) (lf 918828887084204060) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57730333745223) (lf 139651399532616) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040943787) (lf 1130534364192292972) (lf 16040943787) (lf 16040943787)) (node (lf 3309933) (lf 8560027923010472411158) (lf 3309933) (lf 3309933)))) (node (node (node (lf 10134560903) (lf 1080971123556745246) (lf 8707908128071660404772) (lf 10134560903)) (node (lf 7583834157) (lf 900806792127774750) (lf 7583834157) (lf 7583834157)) (node (lf 990910679573217428) (lf 698140415009931276) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 7986913395) (lf 8707754990291166740488) (lf 7986913395) (lf 7986913395))) (node (node (lf 711647915559436422) (lf 13691805772) (lf 9076897063737167347768) (lf 711647915559436422)) (node (lf 9076653868811560468630) (lf 8264961095818015064110) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6241820701) (lf 1130493676490096662) (lf 6241820701) (lf 6241820701)) (node (lf 140204310388959) (lf 9445399576558056931342) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 729097) (lf 864786795630952494) (lf 729097) (lf 729097)) (node (lf 8657575993) (lf 12214452278) (lf 8657575993) (lf 8657575993)) (node (lf 7852564549) (lf 1130531062167699512) (lf 7852564549) (lf 7852564549)) (node (lf 3408183) (lf 7969732111551181389844) (lf 3408183) (lf 3408183))) (node (node (lf 7046897703) (lf 1135006070465789980) (lf 7046897703) (lf 7046897703)) (node (lf 128107668906121) (lf 1080980466318344270) (lf 128107668906121) (lf 128107668906121)) (node (lf 139104127639725) (lf 9445372551661757775880) (lf 139104127639725) (lf 139104127639725)) (node (lf 3219847) (lf 8781478923887937257494) (lf 3219847) (lf 3219847)))) (node (node (node (lf 900799099506311300) (lf 1080971124496269356) (lf 891803990382641190) (lf 900799099506311300)) (node (lf 64324987297813) (lf 8855401012569777553438) (lf 64324987297813) (lf 64324987297813)) (node (lf 122610110881991) (lf 1130533258238197772) (lf 122610110881991) (lf 122610110881991)) (node (lf 134705544077493) (lf 9003074032256896827400) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 12013723795) (lf 14228414548) (lf 1071986461069115460) (lf 12013723795)) (node (lf 94905178124558540946620442) (lf 112161863598126) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 8523604047) (lf 1153059503383511062) (lf 8523604047) (lf 8523604047)) (node (lf 70926889394241) (lf 8707601871202370748430) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 999903581552459926) (lf 1008916277358231624) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1663171) (lf 116561118134336) (lf 1663171) (lf 1663171)) (node (lf 7449927719) (lf 138004547862596) (lf 7449927719) (lf 7449927719)) (node (lf 3408207) (lf 8707691946493453205524) (lf 3408207) (lf 3408207))) (node (node (lf 15772000427) (lf 1080976068271767580) (lf 15772000427) (lf 15772000427)) (node (lf 130305886871693) (lf 123159664394326) (lf 130305886871693) (lf 130305886871693)) (node (lf 9298226494919463764140) (lf 7305586267904576503816) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 95668451541038) (lf 9076770944255903072278) (lf 95668451541038) (lf 95668451541038))))) (node (node (node (node (lf 1335435) (lf 109955995164700) (lf 9002758795676143108132) (lf 1335435)) (node (lf 8707709974640019669132) (lf 1144052852273938460) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7583932489) (lf 738675560167014408) (lf 7583932489) (lf 7583932489)) (node (lf 1144046262788374702) (lf 747672309497905160) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 9887797121271134789636) (lf 900827140743299136) (lf 9445831935316424818726) (lf 9887797121271134789636)) (node (lf 9002857884217955877012) (lf 864785691690139692) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123709622509781) (lf 1062934733740933134) (lf 123709622509781) (lf 123709622509781)) (node (lf 1024123) (lf 8560036924712169029644) (lf 1024123) (lf 1024123))) (node (node (lf 5838725143) (lf 16912449603) (lf 8781713147352444665944) (lf 5838725143)) (node (lf 4094009373) (lf 7822284277342989189172) (lf 4094009373) (lf 4094009373)) (node (lf 140752589652184) (lf 1153011674963247140) (lf 140752589652184) (lf 140752589652184)) (node (lf 3514795) (lf 9445624756539425865742) (lf 3514795) (lf 3514795))) (node (node (lf 3557138469) (lf 17046831230) (lf 3557138469) (lf 3557138469)) (node (lf 963880284776317062) (lf 13422411848) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1080992019110461640) (lf 1130533263338471512) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3228003) (lf 9076861015148939018260) (lf 3228003) (lf 3228003)))) (node (node (node (lf 11074183301) (lf 138549404860444) (lf 7969885242734605287460) (lf 11074183301)) (node (lf 1071961176664260774) (lf 9371756724247253647390) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 48933972254741) (lf 1071941932593037320) (lf 48933972254741) (lf 48933972254741)) (node (lf 8657969257) (lf 9076626821371245559816) (lf 8657969257) (lf 8657969257))) (node (node (lf 9961593097067773902854) (lf 13423370312) (lf 9445624779629170049080) (lf 9961593097067773902854)) (node (lf 101717107859607) (lf 8855392013067104190508) (lf 101717107859607) (lf 101717107859607)) (node (lf 2056415) (lf 1044920335634071572) (lf 2056415) (lf 2056415)) (node (lf 9445872513900345131228) (lf 8707754992490189996044) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 188437) (lf 819742003264143390) (lf 9445840982098098176110) (lf 188437)) (node (lf 12953575607) (lf 138550545711156) (lf 12953575607) (lf 12953575607)) (node (lf 1925315) (lf 1130537658029604902) (lf 1925315) (lf 1925315)) (node (lf 3309861) (lf 6051207677487115059220) (lf 3309861) (lf 3309861))) (node (node (lf 1035927981531652258) (lf 11543085084) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 7047028805) (lf 7896161338824648720460) (lf 7047028805) (lf 7047028805)) (node (lf 68726792478797) (lf 1153059509154873452) (lf 68726792478797) (lf 68726792478797)) (node (lf 3285391) (lf 6789149499130388987926) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11208351879) (lf 1134996726899245086) (lf 9445777891021384646692) (lf 11208351879)) (node (lf 3691421747) (lf 7896125284738862252062) (lf 3691421747) (lf 3691421747)) (node (lf 1761367) (lf 1130494775330652172) (lf 1761367) (lf 1761367)) (node (lf 16577880243) (lf 9445624753240890982408) (lf 16577880243) (lf 16577880243))) (node (node (lf 783713206178758790) (lf 116553870327875) (lf 1098987168514752580) (lf 783713206178758790)) (node (lf 4362543159) (lf 8855301942174068244526) (lf 4362543159) (lf 4362543159)) (node (lf 15101305045) (lf 137998776172566) (lf 15101305045) (lf 15101305045)) (node (lf 9445881521099733975230) (lf 7305586271203111387150) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 253979) (lf 11678122030) (lf 253979) (lf 253979)) (node (lf 106115624304824) (lf 9371954895824997842998) (lf 106115624304824) (lf 106115624304824)) (node (lf 15638241445) (lf 1130534360702631992) (lf 15638241445) (lf 15638241445)) (node (lf 3350935) (lf 9002749779680795328532) (lf 3350935) (lf 3350935))) (node (node (lf 860197) (lf 918839882200645660) (lf 860197) (lf 860197)) (node (lf 1044953874296258696) (lf 14362001486) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 132507057823917) (lf 6789068426640514777096) (lf 132507057823917) (lf 132507057823917)) (node (lf 3441021) (lf 1044917583901917206) (lf 3441021) (lf 3441021)))) (node (node (node (lf 109960827576452) (lf 1144008874291871788) (lf 8560181054193896308774) (lf 109960827576452)) (node (lf 101716973740197) (lf 9298239963929923944478) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804250415255) (lf 1130538755796418572) (lf 135804250415255) (lf 135804250415255)) (node (lf 1103514964915290292) (lf 9445804897225986129928) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1220629) (lf 1135023667417153620) (lf 8560262136579375169606) (lf 1220629)) (node (lf 1548443) (lf 1008901980485697582) (lf 1548443) (lf 1548443)) (node (lf 17114603743) (lf 1130504672546062372) (lf 17114603743) (lf 17114603743)) (node (lf 141304359002305) (lf 8560036925811680657422) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 4362330141) (lf 1080976070419546188) (lf 4362330141) (lf 4362330141)) (node (lf 97926090784102505085681668) (lf 123158187999296) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16040927463) (lf 138005084799044) (lf 16040927463) (lf 16040927463)) (node (lf 3244369) (lf 1044916484390289428) (lf 3244369) (lf 3244369))) (node (node (lf 1417261) (lf 123151745400860) (lf 1417261) (lf 1417261)) (node (lf 1062970472097464460) (lf 131956428636256) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 69826572574767) (lf 8781325793804024987656) (lf 69826572574767) (lf 69826572574767)) (node (lf 13087408206) (lf 9076843001849941131286) (lf 13087408206) (lf 13087408206)))))))
set_option maxRecDepth 524288 in
private def p32694 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ab4605522180ca488294fc44d099912061ba806509020e8a94ec58307430dd402d83a08f671f5c3d9529b8aae110c33647278faa1c9a3dec7cd0f794a66103855307ea49a294bc01d01bd4a5601b807aa5271c04948c4ff0a351d6e3f3875b05ed4a3e1a2870306c94a36195829ea517196434a52898ab616bc32285f2a50f15d4207838ea50b14f430e5283806e01da940c3750b060f541d0527f832e1e2222ec03700e9116622c84b308b949f61c7927b818249e63958770a4ef168493ac52d0c3949ce2c085a0a4e30c2c11e526f8b42151c0fd860d048549b601a807aa4d70bf411e428b88fe0b0c09b428185160a0418a52698b5a1732910c58306ea0f44910526788621332932c5390a76009a931c2b506291d1e3a38772a4c311fc09c51b386ea16041e891b2a4bf011c920525d8cba0c5292dc6b90e211e763eb879d0a511dae3008c0c8e331c643b547cb8faa1f2a92cc01d0169495e1138606a4ab0b040e1525386da00b41c152518b5e1872927c6450afe1872926c645232d48b691685eea49718942d052498b0a46da923c585248b065c0e152438102009a920c36f0af211841c8523f86a248f62838176a4771d943b752398d321a6c2c38c008e8f1e5c3a352318ee648c42cc5237897a0fe291ac53d0c3548ce29e862288f311e423a84cca4631e5c3d6522f8be248b629e8678a4570db42ab843d0705122e35e83148913122425d848aa327019c8c95229887e0e0a913c57908d20e42912c05700f50b562c6805b07450b4e169830305a902c601a80e10161488e2ae85a48e571f34395522188fa0e8a90fc00f001604ca90ec00b02690e761ba839c854301841d0429d85420bec14e521b89be486627e85168f13019c3c4521788f60e7209dc4b709620d2c36f41378276005c09b42e385c6484a90ac195007a06a2909c2e916411a063348a068cfb137c25285168bf31a04297867c8beb17e429685f4a423138c383851aa41f196433d520d8c4619320bcc2ff05f214040bc520b84ee2cea0e2c349069a0712904c545004d481e0788134a40b14ac296861aa40716bc2fb40b1810a02c234ec6a50d461c4a34cc6990a6e1a728aac16122aa1332900c58f0389147e1a091868a3b147c258851ca3ff0ab43e9c7eb0eb31f4c3ac51fd8b0e1b4c34b51fb8a02145a8fcc165015d47de21786608f8b1f5c3e251f5810a035a8f9c19903ea009a8f8c34106bd47be00c8546a3db15f41c7c36f071d47ae1b7805307211f1e3df87c6a3d3098418a51e7832e162c2a351e581f211d421b51e381d201f28f0c58b00b207028efc22512b147763b6877aa3b707cc11e42719ac209c466647c9864e1f22222c44523b31f7c3c3c7d30f0d475e2bf85a0a3ab064439f81a087030db41c0438b86de0e2a3b6c7d50ed9474e25c84cb07f51ac634f86b0a3a3015c03b51cf829605140aa8f40a39b123425451cb997e052c09f8c3700ae339a8e4d1c9183a04fc60d51c98296051465551c78afe167a32dc6a70cb547161b6854f077e0e028e1c1f30629196e32d84cca38319d436151bf81e2044205bc50706a21b82059c0b3001a02da8dec4e507f546ee35285030d221b7a604c3210b921ad20bbc16102ed1b16352834509fe1c1436f85870652138c36285af0231300627f86a50e0a0d143704b8198022e0c5be86e7170130066048c030dd63002604c6ef0dea30221b4c4e90d89046635186c30d8a19642b085468227044c007811886cf065401c8565052206ba03fc36905f20d9a03ec07f001601f28dcc05700f90e9603283a48e631f4c39843a586ea12042c683a4a36f065c15f81c2a36b0d2c36e51b388f60e8a8d8c55d0b4146be32c82c30d3546b61348314a357098416751a9803a04d28d3c0f102711b8e35286e2a34b03e409c47c983e6085a3ddc7d50f751c6638c87c89947329465184cca3471e5c3b5473d8fae1cf28d0c58323391d0607983148e371c6c3a0409182ca02428cfc08d01ad0e7e1ba839ea33b0dd41d0519b8b12164411f519386ea464a8ccc22f0629465e2d78618a32b1a940e2858b0b1e1b8a8c9c591074146462c781c2a31f065c0e2518d81ee04ca8c5c0f10265462629e867aa30f07cc121518589ca115a8c1c375074946061ba8591074945fe0cb8591038945f63b387258f9a1c928bdc32906c91ed63e687b4a2f3196433c517789c20fea8bac4e3065a45ce35186c48ecb1f5c3b247898b22070a3bcc7e70f111c7638e87788f1b1e643c6473f8ed61e5c39f5171864e456a36ec6a50db945be3b287d70f4d45b60b0816501ad45ae2d785f08ea31d443e987dea2d307cc11f45a98a561a5a2d3c5a70a5616a28b3c5370a7a18628b2c52b0a5a18628b1c5870d2d24ce18f8932a2c31f943ec46cb8d4213dc2fe86caa2bf0c9c1af515d8332066c18a515b83e608728acc3e70999455e351832f0bda1b1a310c69f0c41455607c8176a2a70ddc1bc84cca2a310ac237493389ba171435a47c384c21e6e0f9832b06291d0e0c489328c431374359461f8faa1d0a06ec61f0a6a188206dc0db002a037238bc7170f3614a23a5c7c30e95453e0788026a29b05840bc47db8fba1f6a8a5c05501ad45263f7873b8f321cea3f2c7e70fc9451e192835e8e6f0cac10c471f8e3e1cda8a2c953012e26028a1c3e507f145062dd83110999) (ReplayFast.packedGroup 6 0x4b962868426a3c715a48c1514186a2411e283914c981313841fc4b47881a460c2c4901c94b710348c1858920b11e063c08f5702b23d4a3c0c14d029e40a2212c7810849295e01a80e89267042c07e47af805e4b9a212c425260630249868a571de21ebc9138eeb0afa3b640278a5b072205243b88ef30efe24cc77785a70c4a191421483ef1ded296e2bf846908c63bec77993330a5e12ac2548695256a137c36b851a8f5f295c604930d1de23bac9818ed9084a47b43b8877f02921ebc7794a57884a4c0c52d840b168e295c7d64b4794b64c0c2128c09168e102c52b4b9b8aae0e0a5a3d2d50ee21dfc20592f50f5f169c25586250f5d296e981842518124c345a393110afe3ecc0b692230292411c81f85a7095612a43248645262a137c82590430d7e1ab452d4b4798124c3498184251f66295e5cd8121023e2d1c9938a56981330247758fb183a63bd2604d303084a4c3c994804925fa102c0b681491f62406460490169f63102c02492d50ee21cac11280c48f5f1424213472f8e5e1eba212c42525e24c3497f4425884a1e0602c91e300f510969879303084a0ea47d890130afa0134396c40b02da0894062872b0ee21d141c98121036d10968a092e5095612a426f9303262a169c9878fb3202a05b4112842508264c4496f857f0c8a412c28d9223208612f482386bf07f21ab4533442582da01242d386250956142421280c50e5a1f0481a83ef2086156c322864b26661e04822904b20921b243045337897a146a972d30f25c94cd602c807aa66716042d247818ad21692212c0c5084a1cbc3c05331829240fa997c34302e54bd62058fb51f5a143497a92d4a65b11a482a532b9f6a11847de53299f5a074c7db5327869205ca992cafd02462b4a991c96702462642990c26701f947068e0902b03a6404298fc44317253ec67d983a91f614c7626183faa63713841fd9319897a145a98bc46308ca412297dc77f0ecd45068a0805b0fba4bec81b83bf20994c562808174a627143481f5311881a102c822530f80b60e7a986c05b0fb94c2e283817aa613341468384cca60f05b47db530582da3eb2981d22523c700d48f15301870214841c752ff9de20ea477752dda5ba409a97ed04103a64052972d2e520820efc81a52fb87920ef481c52f58b4e1dc431292f4a5f34bac8f652f78ade0e3a97ac77f084d4bce2c483a2a5e33bd41df8eeea5df15bc32092ed871e4bae8ee8426a5d319043199058a5cf0fc48e252e587660ea481c4c098ade190460452e38c8218ec82b52e1a55a169a96fc6490b4d4b760f49040a5b7489c778840d20894b660a68f58a58f459c34a52ad8e1a01fa94cc0f1240e04e491ac349245314048a652278816102477c51c183d2073c80c51958b1607028a0d141207e0ea481b5141877a0ec481a4c09871e1dc43bf84271267142425547e7854604da3eec58307451f5e8a992ac8fab018c96347cf80aa46723e6c58724691efe0cb91948f471aa48a047a18c564a623cfc36f244d0b8e1a982e28f331a7c60447978d464702362c6c518011ade34f86b6834306440d0416982ba05a21bec36d06f90dfe1b6837e870b0db41c2416f82be05ba0dbc193036d0e461b783908da31a8436846cd8d421b323b0c69f12651ace34f86b2871b0dbc1c6439386de0e4a35ac69f0d691b3e35086ce8ebf0f0c91447398ec21ce23aec7990eb91d363af874c8e5f1d7c39747738f2e1dca396c7970e591c563ee871485ef1f7417b478f8fce1e3a3aac7e70ea91e563df87ce8eff1f343bf47238fae1c8a004c7d5001114a63d185288f271e8429447918f3e14a2257c793095d1e3e3c784ae8ebb1e5425747158f2212ba17bc75d05ed002638a8008a45f1ae42b0922ea5af14f42f852d58afa014c205838ea5a716241ce5287809a4a1a90dc49f2435497e1dc925e85430dd415041c5832e07128f0c19723c147de35391f6a3cb0de48f251ed80a647b21b4c6a306d14b461a0915e81fb058c07e46618d4e19820fec19903f91b6e35286da8dbf1a9436f46e18d4a1b820e0c197038106fe0cb81be87d70ddc1f541b1832a06c20d7c195035d06ae0ca81aa835b06540d641bd832e06f22ddc6a90b751b0e35186c28d831a8c36046bf8d461afa1d1c375074509b60cd826c886f0de421b41a9832a06a20bac16102e905ee0b0817a82e705840b946c78d461b1a310c3230c414646031919089031634240524980c649228ddc34b237502de35280b6a2ff019c8bf515789d2455a967c04d00a63baa966c30b060a0b3a965c2ef064a0bc2964c0270a720702963c197026e033c0de52c5818e009a110c5230c0d086e10d82fd04414b0e02d9182a583189c2cc52bf842a0c52914c03124514af602d92bb8b12467216ac3d306ea11ec16a52b98b5e17ba3e1c1b513b508de1a387c2838701640cb91e10b1608c411b81c2a56f016492a47498ebe1d220e1c1c305660c5204cc16701314ad62c392a6a567023406c52b180ea003406c5191832e0b2c8c852af832e0b042c781bea4ab065c92a52178b1a485a3c2c7dd0f0948a61b6854f24514a961b792a4a55b196c26680f9086d4aae0339180a46b48d434a438386da0e0a954c32d06294a9e3698694a403018c0cb82cb24011e260cb8788a54b118c1c84789857e1e22951c061230549562c79254a543)) (q (ReplayFast.packedGroup 6 0x15bc2a78ef91dda4adc77d879f0eda1e943974ef98102148c0a38ed88a4702043a28ef1017e01642128fbd1de60f5c77a85230b16491415f81e91dd9148e0408425017e1d147788fbd1de60f5c77a8eef23223bec1d38ef9244e18b42a785790b321e9c3d287a90eca1db43bf838f084e00042914fbd874e3ef477a924920253ef68c88efb08c214342bc80591f7a162c92282bf202705647764fbd9df2489c31692eb07153ee610685b31f593ed619f836097bf00bc1f88bdb88461df43bd87650eda4c025a3c04d250e08a493d47ab84c20a5a3cac58f03811e062cc86870f2a1eaa062c1fb0a8d030e06280070185148e9a38382859705b42348a68810302fc16592b70a460204026840b00b210941d3878107ae1614924905503823ed41118b468f0302fc16592b7010201342058059084a0e9c3c08bdb0b1647849228223057e4bbc82e8fb7168f2d1c93c879e97b701342058bdf25d215bc97647818102102c3c04985a4620e3a3c0c18b14050b2e2918081081602fc02c8425074e0b2c1eb85852052070492283470f020d544c28bdb0a3a01fc5b74bdb8b0a07041189245068e088c6858d09009a102c3248bdb20aa15e41c787710e561dfc5a3842708423ed431d83ed058a413c18a855b0b5e1af42f74781817e016416585850382088c291842507ae40a4040804d08160e9c7dc87710e561e027dcc04d08160e3c2bc905517b746440a38fb4930b090c17e835f16e5182601a807485970204026840b017e016421283a70c12343c686902b0596261403a80e917be162c0e09245068e08c45ed9191058a417418a8579071e1dc43bf842708421894971864307da085482f8faf8d7a17d25efc40b20b24ba49759286930b00dc96c42cb8102013420580bf00b210941d38985071e15a42bc924520ba0b2c5edc1471f6d2616026840b017e01643b8872b130a162c0e082230f012616026840b20b208a43c0c18501891826040804d081610941d3856f071e1db43d286090a9e1cbe32085988c1307a48124523817e02041c38425091e0f642919249256e016420585850382088c02683a70a1a05247de92410ee21cac3bf80c51f72109a291c0bf00b20204205850d0292148c8c886088a47148c0a4860982b23eba291c52302b240ca291c48f08c21e0494c8bda817b14d42f74081884a148c81b89850e5e341c68286410a9e02fc02c83a720264adc824856d0b321e9c3d287650e4e1eec3d78e93006a18242c591e10386491411182bf1f6601240b680bd0102000c8e283ed07de410c10a80b48c134c4482282290c122d1c7d982bf17be2d5e3428b56a027165496e4fb18b6e3eb604381fc8e5f02fc02c842507a641442c883d30c82153c02c83a703d240a43c492b71f6a070482a82230ada2d1c39785988a4702fc291874520824bf492493308a47109405f86410e8a01641d392fd256e41242b685232622162c92282bf2661148e2479313084e4cc43bd877f057e1eec3d49245037a16642c582230a46181c8224ef7a62e3eca5a3c049269526164c2904107ae40fa4c2c3d307aa4132472d16f0b311d1605f8059230102fe05f8eeb084a1d1477983d71f611f9e1a183648e8b10941d380bf1dd61d1477887e70afa4b3c28692f9244e074c77a8eef269a3bdc1f7855308521df43bd87650eda0df424983908fcf190431d86331dea3bdc9a68ef88eeb161c963474587aa3ec205fc745009a102c21283a70eea1f9c80c83d7202e404c2868b47084e1df43bd87650e4e1db41c7838d2482148481084631f5a015c4c28073202e01348f1816b017e000c1c1843f11ca3d428f1c137240e0b0c3c04b478c7618cc80d934d20391f9e026840b074e15bc320838f0ede1dc43b2872b0efe109c284850d202e404c2a784a708720e0c0018031017e3d440b5930326091dd63a2804d081610941d3857d25aa1dc43ba872b0e922d1c1eb8225018a1f9c8f1816d1f69478e02692d50eea1d242be822508161dc439587e7018a1dfc9728fb98c7618cc8f1816d269a3ee28f1c16d1f752d1e21283a70e8a4b543ba87490ee21cac2be804d0816089406287e703a64c1a3f3c7e70189239690380f102d623a4472924294b74bec3d747298aa6020c0178207013645f41c0404b844a012c041802f07e2030439487270e461dec04d825508451d1621283a70e8a40549a1850d07aa016c5a390192026153c32084270efe1ea48f185988e8b109452d83d707aa40fc998842514b60f5c1ea9339044a40fc989804b00ae053c7aa80372532481c07891a702d60a8c16190490af606dc3a2872b017a02044868909004d4ce681f92fd82b2409a97ad16523ad296e2128a5b26920f4c97e4a5ba5fa296c0e992f494b7015c99c81d314b54ce602b850d2672074c9a747e782d61f9c0db534f829e3d629a6c57f0ab619142d0534b82da03129a4c1d320994d1e21c8509094d4d161f791c4a68740541e99016a06f40dc1e99034813300c404183f101314d062ad85a0930b015c4c2533f89c2145299ec34b06292d4e534811d16a54cee2a5863724614cc624793311f65490e92180bea6734a645f253278a9618dc2cc530380ae481a15ac2b50271414620691830b12414297fc29308a9261603a800f026a04e41a4914d130a140424a8986a5eb05247db52f18b12460a973c4df08ad) (ReplayFast.packedGroup 6 0x4eb6194870b06c9048e27d833d0d0a048a9d5c05f03791f7e7fd816d1e551e1e3c387dea7370cf427d86cea277158c0d6431f8d0a44ea18cc31f063219a439c87e3273543ee38586c322e6158487d85f2a7531c2c8b953a789b21ad28a4c1b905dd048e09186d102df45240b753a58e0a4a429d1c06303794e862b181aaa73f138494944d389be134a9cec71f02d14e6e2e484d90d6d1e6626c879884f719a413d539989fa146a9cbc4ff0dc51e1e3c38448a72b1a2c34793938bbe4e462e98546a71f15842f7537789ee4dda9c6c31d0cd21aca9afd35f14b14e2e3c6846ea6c30cbc9b0538989c2145a9c3c0a5270d13e627c833d26ed4e1e0508026a70b02a407653838e02147213dc31d04f61aca9b0c4e326c14e06309834f047e4dfe02f8242a6fb10c407e537b8372033411e53618e0e4d829bcc7070a394dde2fe86cea6eb13e405d816ea6e7085c9b8c563035d4dbe1939330a6db0d1419386ff06c94dae1939316a6d310b424242ab836a0aaa9b3d31907fd4d9602f8026a5b314bc96c536380aa037a9b0c5e322e54d7e0be89f0a6bb03a4076821726b7015495253598bca02a410e5357852617e29aac06523154d4e1949316a61b0d3498653518b1a0e729a7c70b18154d2e30286cea68f1a145fc513b8c0a02ec804913b1e7109ee3a8827aa6870c2c10c533986be0c1410c5331868a1c141b2532d81fe115a995c5c9142d1d763ae87eea62f0d041b253138682090a225c44b09994c4634286cca60b12ec22a44d389fa4c1218cc31909a6025c0848168a61b033c914530789be1462982c49f0a314c0606782428f1b1e343f752fd8b1a0e82977c56503554bb6790816d1fe54ba61f584cca5c7285496ec17d14f94b6629e85eea5ab0cfc1759146a58f172476952a98abe06aa94bc17d14294a1e032839ea50b157c913c039035946de1ea930ca29f01748a7516f8cfe19e413092a891cb017c472513b80ba4a5c09e51398a0a05da895c4ff0dbd448603092baa2270a3c0894b9b88862e6a397c05f0e5d43ee29e867ea1a714dc9424efb807e3bea84cc5052299418e2af91d68cbb197413641178076045a11bc1c1046e4912828c063236d412601f8565052a06ba235c78b08d540162db81fc9f3f14f4296867e9e6b11dc23984cc9df7157c768c28f035d39e603291a09b7b15641c04dbb87ca16ea201c26105a103be2c182a08093012407740c38abe1692024c4032256012473c81d103ce077484c90d320c6492401f80c320091cb62c1872b87a21692201c04903d639e2107c591038103be0248e7901de077483140ef809239e410790d301de074484c420f8092079c73c40ef809239e40f5912b0abe49240d79005051e030e0a08f9e809336f46dd820f0806434c024803501de0f5c89581df03a6418c84c87210386030a390c2892091030e10780ef07a6444c1d38049006a0f5c89581d32132016403a80e11e6a01342b7840b071e1dc43959279227208a40c280c281df012401a807b244a010402d805900aa401488990991e6a15f4396404b87a601ea024ced120a2401487d836d005e0fc477d91211e6a020c02480ef00b6016488990990752102c02540efa0a24014768929500f63e7c01c80ef20c6064410180090e42026a890d051200a015494a813f1f3d3bee10783a707a60f5c889912b00a219040e98bdb1df64262828ced10806434c107805721f641441d383d307ae444c89583f10f5e19043b3877f03a6108c84c840908160afc89c88e51e694146912803920a2418a822c0552067038403b4fbd87ae00e491244038806073c84c4efb80b2102420591390e5e3cd2257c787095d168e2b281ae8807100c0ed9062880736ec6de903303d244aa107d2872256489c2d191211f7a418c107904521320a3c3c48efa841f411484c92872256168c87d805b1f7a418c01c8dbd1b7606a40ff913b0c9a1cbc79a81e921a6070c10784031da144ee943912b208a426489d9226a08b4a1c822513b8b46016c7de9063007206bc295918321f644842b2913b087a45bc0d491e3250e44ac3208dbd1b761e2493f81c105660ae40f98315041e3b441f88bc3085a1154962c4b1090d4a9601c807aa53f14ac0d652998656456a943ceed0b45478e05483fc8b47168c89591e31f7a418c01c933503a642622d1d11322420ec47de90630072478c2d18f352503015403d45a39b7636f47de9063206642642af91e322264484205850d25f2189431985a30afe44e2819c03900b240ca93dc55f0359489e0f490d2a3c73ef4831803922420f642af81af244e3ef48319121051e478a93cc40b25dd3ef68288fbca48712ec28b522782b2434a903c3d500f5478e0a78f9ea2df45bc7de517d887e0e0a8b7d05120c600e4778505183be071c0ed912b213249248695049841e06a2822c1d3225540de01c821a9df73bec80250338b0a157c809d245038206bc11b81ac9f7b40140a491209df7050c7cf4ef9864e0d7c779c30504393bc602b80749ddf00e40d44eed80b64a0276cc0e100e9100e017808307e21ebc8be809a87fb0ff425a840291cb08e42c5918e8e8b03c496292068e5f08e48ca4523a656118c996445188a24a7a212c54f11ca1eba05fc0512549020604085231db202fc0a48ef2817f109405f80810e8a3bc42918ed900a20e9c1eb8ef51dde))) (q (q (ReplayFast.packedGroup 6 0xb463253ef8b0a16828c4d1890be14f8e0ee81e719f9091601f8244a7c315fc30c522b907a060442e40bf817e0f341df8c2a817f07ac05f504987ba4d7a621c53d0bed02fe05f8c3f0c5e30ac60987af07e21d9c3bf8423081a305c076916c968f020c2078b46817f00a405f864703a6308c3978c131856132c25c83fb01ce19041f8897e817f304c61580bf1866312c31f854f0f5e1d943d385990ad215b42b78c47185e11ec8c140bf817e055c6154391808e0e4205fc157017d1d7e0b1803f022102fe0f4854f1826309c01781df03a6307c61180bf0ebe48ac60d9049188502fe92a8c470ada123c26084c70ec61d943b687a70b3218bc61f858b20a2307424380bf230630ba9efc5af23cd4bfe0b184b9098e044497f810ea4df068c10b520982c605942a19208a4cb0fc446b518182c60594932450b8a162f325ccc6c917312e4e2ad84b9098e2e4c591845b0cea488c6acc5350bed1d36014825b8ab61692014d3e105fe0c4410e84cb097200a463a84011aea096c61d803927be1d345438d8d07e20ea4553474d80520bfc188821d27c235d412d8c3b00724f7c25c84cb080231d43a692bb150f01cc433c3f112991d3601493e104b630ec01c8d1106220c1c0e381df1a6e36942c281c107aa1f3c121425b80520bfc188821d27c20044009825b03d6369212dc1dd1a22157c2658311060e07440f38d371ab216140e0825b0a8e16ec397926e8cab020c04d402985fe0c4410e93e10052195410384cb09721d341ff83f310cd1e8e1d48c2e8e9b195401b874d27de32e40e381db03be04fc6938d491ae2492466e474d8972132c20082070f45195626584b927f2304a014ca87005246040f58c710afe31c49f0801100260bfc188821d060e07440ee81e718ba316432a81c10abe1d328c0c16502c2037c11c81d118b92a1e1f984cb09720ffc103806b05fe0c4410e886781da25323d1c3f515691d3629e926e8e530fd4394425b861a131c92a93fa80534f84008801305fe0c4410e84cb09820c1c25c830d098e1e8c543823f0e9a07740f581e70caa00a468a8da904b6357232ac30d098e31646388c6104b7157c2c2925527f900a625c84cb27c2130426387a306220c1c543823f0e9a07740f581e7080200a4008801305fe0874103865510ce4f8c26084c704b634046a48d690abe1e2492a91810e5a121a12dc20702c2289c4db862b0f42096c3dc48679a1a35c401f83f527ea32fa32ac6551ae2154c3d083f5075e1ec63db91a3070119562ba836f040e16b42c293f319fa35242af85530f420fd42a387b110ce195438b53f38b0a0c34263924924aa4fcc2af93fd8a8e4fee0d58660a7e713041c384c7091a340466a8d1b07ea11a4557474da7f6304c10382ff062208749f08a8727e618ac26584b902c2100461587a107ea1ee44db8a2704b71d34111817f04b54fee17f8311043a4f8426584b927f3058401c840127be4f8c9fbc9b702fa289a9f9c4cb097231e461f8207006e10046bc8cc707ea4fd29f7cc2b0072340262bc2bf243d314e65d81511a992a1e9f78a8718a6307c9f381eb038216146864c53950e4fbc9f381dd03be07042c28c36956f314c0a08c56950f4fbc5438c5903be071c63893f118b92a1e25c84cb27c2100417f8311043a4fbc9f993df27ee34041fa8a87044e2adc67c53f783be071c9fb83f51ae24fc469353f7838e155401b862b0b5a00a44db85cd0f721c6c55b81a1020632c29f9cd1503be071c9f953efa7c20bfc188821d099612e401f840127de35e463c8cc707ea081c9fac167136d4fce69d8da927e316140e053ef8972132c20093e100720bfc188821d27de304c0e88c5d038216140f58c70a7df05940b0820727de0fd45438ab701be4fb255bca8709820c1c0e0858f0dc62adc3028aaca7df30ac0e88d27038216140f58d70a593065c96453dfa7de4f7c63a53ef8406081c68853eda7da08a41128d3aa7db132c26084b9098e322c1138ca2a7d705940b080dea7d3058c0b293e8a7c34f8417f8311043a058c0b293eb040a081c9f48c58a7d74f8417f8311043a132c25c840127c621a29f4c1ad032a14c4013486982c60594434886b004d4f9e9f381c703ba308a9f3ccf903a2307a9f2d3e503be074c67c53e59a1a071c69953e185fe0c4410e93e102c6059469b93e5004e06549f353e585fe0c4410e93e11a6e4f949f3c1c71a214f9629881aca7c3132c0b184b902ca065c013853108024f8463a93e5035a34429f2cd7504060fc443553e18972132c20093e10972132c200820510d64f8e1f983ef18c94f8629893e1040e0fcc43553e1835a31629efc20518b14f764a3817d12751e5e273832d0f2d06ae14881aaa7b717442ee8546a7b3158422a53d7824e04b40134245852a09129eac1f904854f4e1bb83f8a7a3176c2e78546a79f19bc3398546a79b0d24282812f02ed4f2e29b852b0cfd4f261f083db0b06460a9e3c349025605ca9e2c931030225029e1c3a9078238ca9e0c3c1077e39ca9dfce51079a43d29dec52b0a6a17dc32651d989aa19a435b91d908911d462d883ea889310ac249844882df0cf40b7427d8ea209f2122c56503610906122830504814eee2f083f8a77310ac3c753b78e024ece30993b2a76b4b3411f53b3869e1b829d8c4e309fe1bf428d53a989c64ea29d7c341047d) (ReplayFast.packedGroup 6 0xa418882ff042e0dfc3dd85910e462154433807323391eee26584b907f61eec556885507e21c8a42acd7103be34023ddc02b0a160fc44338073154e0ea41df8d888a1735a42048d7886ff058c0b2802710d214c429f85f70be621b432884150e0e21ca1abc1ff01360d5c1bf83bf18e2080c686437f8982131c285837f0b221c8c1018d0d03d233f43c49255230646741e984868a170d5c285872398b2077c638450b84060fc46868d1514b6142a1abc35718c914861888307017e161400481c1048600a425c819702c613040b2816101ae148403983d7004e145c3dd81818e4606240c0400787e2001a0c0c72302c221240c088ac8f77156c17f830706ca1d3632585a08e4705844058831030e2072290c0bf0b0a1d321c8c10723b10dfe26584c10972131c6348203261108862d7924e817f088405f837f074e4f9426584c10972131c8d0839086ff0dfc188822105fe02fc10b80090996130425c84c707f64f9429083d507230e446954521a7ca132c26084b9098e46849fd8391838e4c221bfc0bf0721088605f8391060e0c441bf823d0996088417f80bf042e002425c872307f614841f887bb10aa080c5438aa690ab33e49678c890afa102c041822524f91eee0b18165004e21a4460820308163222391c3a90a4334046498d270406102c1128a8888830ea46b8439198ba071c62c422184420dfe17f8311017e085c01484cb09720fec18393eb06fe08fa1abc2031a01088617f8311017e085c01484cb09720fec183823d04420d5c9f6837fa5124f921abc883110a0fc42058c928443317462781018816089444240bf82ca058c26584b907f606540048039004e04040148161017e319462e83a926be08841eb81d318e1088626084b902c231b428b850d02a320c40be8854817f05940b181950072009c8c08563017e349c01c84b9098e05441b38d7d035e0a3c65c845b02ce20ac0e984411ae235b40a9c3d70b49054617f830702c20d7c6a48355109205f440e40bf82c202fa080c37502c231a46b480bf87e220940be884c813700e49f4402b805631a2004c09b02a2002405f835703a207740f38c5d18b2318477d9249156d002604d8009017e05441ab83f103a207740f38d271a02352477d924902a5026e0048c1307e230aa004c029017e05441ab8009182630ac9a68100800f0ea4017842317be1df400387230135040661783a9005e05940b08c3f0c6610242ba8b470a16305c3be877b01be1d943dd822304420e02021c55b008500260a88009012b0ed41e08d68808719148e34009805202fc0a883570ab60024634804703a231749f793f318ca18943228bdb0057102463c400983ba002405f815106ae132c18882ff098212e4263802b042e4c249f393e32492495466a848d1a3611a48e98aae805702fc0a88357005607440f381011a5500ae004802b017e05441ab80430ede1dc43b287230efe195404f81d103ce0e44204804506fe10e4082875f012901166bc80451925025604a8cb10e5e320a1c8c18b0841010e00480bf02a20d5c01481e7008501163978d26808700ac022804282a732e40a08cdc808b3bec02381d102a6492492a804519ba1e7c6c0415382c60584658814102a63364697828b026a350422f857907210116023855b0b0a4924022840927de19149fe8094808b492c5ed4043808e00ac6a481d11a46010c3be80450ece1c9432a8c8f0e5e3574285c6330812108a022c1631a9205841c0837f0a4210e41c8875f08be32d409a814119b5010e3b28723070219542908c8f071e1cbc2048d5c8013080c0ff80bf02a20d5c0048047008a010c6958d0519c24fa4924803f18a5002610180bf02a20d5c0e881e7001234ac68281019a9a492477d8ce1028232ea004c25504a6091c0f3836f0202108c3bd876d071e15d4004410186de0954129824703ce1024004c20303fe02fc0a883570052132c25c83fb251235e400480959a2a357477d8cc6801307fc015831105fe0c1c0a0850b07b600244e289df13ee192c3228361047e4924676400982c6058404a810502020dfc3b18009118e233c2508645026a33b2285c0ff13da04140818b9286af132c0b184b902ca05846388c371b120ed41ab850b040634340ca83fb07ba22dc013803f197e07440f381411a66315c6aa450b98e230dc6c48357076a132c0b184b902ca0774686819507f60f744f68aa7116e009c01f81a3197e040c591435787e235c20a8c0bf06ae30dc0b2816306ea25f40cb802703ba343401f8cbf0a1605940b18375032e009c0ee8d0d007e32fc3c481511aa9142e0a08ce686af00a49a680290ab625f426084c706ae1e243969255090e4f243ee4357805246841e8835727f2192c28581e718c1142e26584b907f6079c25c84c10a2a35246b28d5107e2142a9fcc97d0b224d040144357899612e41fd8029182630fc615863307e20d5c5e74c1b842e17d21abcc2705fe0c1c3258c4b06c20d5c5b6497d92fa308c60993f90052156c2658311060e12e426381cf27ce309c77d872d07f630ac60d845718660fc421f934d047e30fc1138aee92fb00a49fc855b099612e426381d103ce4f9c62e8d231df61cb41fd8d2708ae32c469783f1087e03b44be53fd828233b29fdcd2719f20fc41018aa6a7f302fc61b81d11a654fd60f38d5498af315c67353f38056)) (q (ReplayFast.packedGroup 6 0x12e426381010286015402c805b00ae08f466c8c8519c2074c0e3822519ce33549a68efb06ce33b46558cf108b6103c66e844315f5050e080816302c2002401a807b2302026c4a283d725fe25bc09a81330586050a4b7cce5029e32aa4a2d3e520a233540ef8ce68137084c04d494382fa271a220c4411b11050e26084c707aa0f5c24141018202002c01a80088203050c08d82ff060e0c344a1805500b2016c9f2855b02020f5c99985a705ae192c1b282f08203046c26084c70201250e0a1811b0982131c03d8075001203844a193e507aa0f5c080c48525fe04040e380809287460408d831102c6130418384c702ca065c92a81c1004e090c1ba848d0102077c9a684c10236131c24681611b12326c6d7840b059523062348afc8287158c0d78143035921562c3861c8287084c004805500b60c1c1888059047a0a3c42a934d02864fb403887ff12b121560048059239604fc0e98cb082870c4417f935d00f904066978143196100a60808d11005231d426584b907f221540ee8c3a90ab0c4417f8165006a086405a484f87f202d2290c4cb09720fe40594101805231d426584b9007a148469b83f923f204040708944820300a463a8165007a058c4278195004e0dd46c685211a6e0c441838c9f047a0402427c84f128633aa427c8551b1a213c2908d3706220c1c08d896f193e102c11e88c123bd25be02a81451875250e2908d3700ae2512460c311060e02e4205822500d208f40388ae690ab148469b805b1289213e460885500b6213a42ac02918ea00f40ca816302ca009c1ba884f9aea0ea46c645218a42017c02c802918ea132c01e84b907f203ac8fc45218a4205940b18195005231d401e802706ea05846c68c9f0816213c4148531230206bc922817f25aa2292290c02918ea059401e8163032a009c1ba8d8d0a6246040b0872f035e36d4922840910524b542904029812600a464f894310aa25160e88c3a928734dc02f8008918325bc61d48558052327c04989428053058c0b28855187600a469b88c1081a102c6da8d8d06ea162402d919d07aa36944ba8027032a25124bac0391289230642a8c3b099612e404983ff1182016c6c68d7507e20ea44bd80711721230642a8c3b099612e404983ff02c605946ba83f1118225d2014c8551876024c02c802892eb23144f98027006e059c66148558172132c25c809307fe0c4417f806b12ea002410e80e700ce21546c6497d80c60afc0de497583a234da4b7c3c11ae925b60b08967929e256e4f081831355253e0c4817d149d21562058854928b0734688494380aa00a24a0c00b01bd24f697d8380926b017c06f492d80c2037a442c94502fa24e20c6c99f0de225ca041c18d01062212467c4dd06461ad2285c1d10a15231e20492f8916f07446a248a383a234ea442c311060e002402f823f00aa0584441c0ed01b51ffe3ff840d08163642436c16302ca05849af8073004e05844368819031e20ba436c18910d305f4423420f80ce083a433d255090d215649a894f012e25ea426d14512751ffe26584c10972131c6518409192d063604184c106220c1c0b0800904861ffc02c92af01ce1b8c426818d0996130425c84c702c209344a0897501761814651484d92b209344b6431f928a256c4c389671322265c991831e8fff0c4404183070486058407493ed031b255c0c1893c81071ffc0748082830f0ecc93c40838c8e130425c851b02c2020c0c6892b030e24e20c6c18d02fe2512041c16101051ffe322800900be015404c87bb83a207ac699450b881234aa05fc1e71a45026617f8311013208746098c3b040e132c25c83ff07e62ad204cc099017e18cc61f40bfa69a142a04cc50b0012026460b806100be01742ad8c23185e002c18884c1060e4f9c0d6934d187e08fc11380bf0b024ccc2d083a70c96178c62586e108122c1c97c86e91609142e0048099182e017c1bfcc2303a630da05fcc1d184630bc2608307061a131c62382d7091a11a41538ad48133002404c8c2f00ca30740338c23044a0c1c05c8311047a02fa04cc0090132018c60e80b902c2039c205835782da250a05fc0b902c2038c0b6893c813302e41888307184608f4112816101c624b40be893c81074f144b74045887a23ea004c37f01320024015c3b3077e35a2004c09906fe02fc015858b0382088c1ab85fb036600246b480450ade0134041840b24f900260b28163017e065c004802700561cbc1ab84cb09720fec1f880e90ff5002604c837f0c8200a405f800900564d3439783570072142c1f887af0ece1dfc21181df1912102c682409986fe00a405f8009032e00ac9a6872f06ae058c0b28375004e00e401b850b0f5e1d9c39281df19120264656450b807221521bfc029017e132c25c8009032e0fec015934d0e5e0d5c188816305fe05946b883f106fe0dd40138039042e34341018ab486ff326c6b8816302ca36241d4840b118a2e444bd8073004d0d5e015802906ae4d346384357817e00ac3978c4f0012065c0b1816506ae00e4013837518d2102c07487fe86af077c62c402b801202fc0cb802902c605940b083570ac600e40d79181004e49141ba92d506fe142c1f8802b0e45142e1ba81610a161c8e4148521909e05fc452437f899612e41fd8161104a21340bf88a286af002405f852106ae132c25c819707f6) (q (ReplayFast.packedGroup 6 0x133266dc5810d36336629785a097c718145f14be78c022f9a66ac6ad1e95331e02a92b09987015c09c4cbf8eb20aba65dc035042d1e5602c87949973090c11e858b196b01649224c57869e315a658c34d0f35293e2ef8a4e995b124c8a84cab89b20fcc35a4ca382421a14157412d825a05d23dfc50706a21efa64fc26301e20a5a64dc6910dc5087e195821f052d315e30b861518ad325e2f2821a86d317841b44c9389ee4d2a647c19b18b1322e30980b699131aa40fb831481a7058c131879a81a3034c06847198cae1c62642c0630381320e5fb849317e531e633c829a98eb13941fc4c71a7ae05da636c5af04311efe3df805f208d31a629592748ebf0a6c14c875f0629031618582fd06220312632c30b05fa0a62068c0d1004d31860bb91550271265e13286608e331c644cb4c5d807e06b262cc263004d315e195879b22ba09942a34afb8d1e2bea629c23f1876090a627c3e507ce07f2625c4b9099614841ff40c5a2ba031418a4c47807a49ea61fc05f24a930ee02f9244986f099418a4c3386ea0f62617c52f0a561a6a613c31522ba07dc2a34b9386562e4a611c1a50435307e0bb914d00ba036260ec01d0271305e1f092c307b1304e02c81bc97fb022c0fe4bdf916e215405b4b9b8346086a5c9c219168f09fc18a4b238a0e0d443714b078c2e151a57dc68b0a8d2b9e0fb8dba956f0d2418a4aaf83ee16ea556c4c307f12a262e193a6950f06b401c83e0843f0c2c10f4a5b8cca1e72527c32b034a07cc10c460d8c1a18442a3488387522f7a220c56b110500ae0158440928b017c4a24391863a0e424f6c03122f90ad607b82b48d9b13ec366497b866e25ea4e2c0331b7906ae2b281aa935713549c6499780622e6a390c03d0e4126461ba92168f3f01443cf440f868648a2143c40f0c5615d411485ad0c0d03ce14380f2930f0ca49d446cd867a1b324bdc4f3262125d627f834b0dbd25be6378c6d099925b6182893985f20862497c70922f52306280870d0a3522de28383510dbd228e8a6935e8cbb08fc121808526c90bd62308ee085630d4498542af85620bd415741c5838a05da08bc03b24b2045a079c0f30cb9220e2a592c090db015c8d347ff8ffe07ac0e88efe8fff373c0e98dd28f8f047c0908a48831b058c0b2818c8cdb1584916450b82fa061449c44c780ba037a115c05504550e5e05485ee86c31794057431f803647ba186c64b245d06fe0838105125d06360ca803d004d02fe10980b4813300a4041c06901321eec0c6872d0012019c0348099031a1cb400480830f76017c031831109820c1c26381eb1b12339c64d81bf017e1f1c1218da9091a36bc11488c0837f102c6c4418d83d60774686409980d2026c04c8c370e5a077c60f40bf80d21eec2c5808320a207ac0ee8ce71a1a158c3968009001606bc1478141197d020e0f593f480d34d34336872d01360264034808303ce3572041c09b0cda1cb404c8069001202fc03381bf00be06342078082837f079c6a6418d83ce323a041c66d0e5a002404d809900d202fc02f80e7131501a603485810ab619b43968009001606bc020809b01321304183934d24e64ccc3a687c71146189404183a70dc20bac34c83970a16074462e8d2b17be349a034c1bf0cda1cb4004800b24f6156c0d7801b013602640ca830d098e01a40f381d11ac6350414885850cc206320dfc09b0cda1cb404c800900c6019402e934d11460c7c0df81d11a550c7e0e88c8a837f002402e830700c60c4411e840f27da038c4ac418d8ab61ffa034c66d0e5a002404d8311060e05840c685830b0a15fc034823f11050636336872d0012002c93d855b035e006c0ca830d098e06fc436818c817f074405f418d860e0c3416884c1098e121c336872d0012156c04d809906220bfc25c81610b424d342d2864b0dc214541b083db00ce0184075823f116e063418f41bf8cda1cb4004800b24f6156c0d7801b013602642608307061a25b416881bf0b424d342d2864b0dc2228c1e888b70d92142c5f741bf86220c1c02f81bf269a090a4b6c1950ab60c34263886d852219843ffd3910b411cb601e886c8cdb156c04d84c1060e131c9f3858512da307c0ed8c2724921d3460e8c4b269a30fc3e386e1188e1b24336872d185e12343ff466d988e307426084c7090e19b4619496d81364f9c0ee93e30b0a1d3468f924919aa156c2608307098e4d343e38d150dc2346c364896d0e5a121c3368d0892db346c68a8cd50996130425c84c7091a4c243ffc46908122f823a6c55b0e991f1e1888307255e4dfc92a466d88ca1b245fe43578f8e19b20c0c40d06ad04060c08101186d1c6638c929a8303060469981cb1a1906060ec81e519f1040661181cd183d026e183809b00aa0c4402c823d00b6002c08082ff06be25b40c0807d01d221b49f282210ffd21b62b182130359060604d816100e24f7204dc96f060e040417f835f0622130425c830d001200d404d9181241201ec03a83a70456060428d851707ae128c9f2924503820b44953824283030604436496f860e040417f835f02c6059402b8009006a026c4b793e5032e4644013837500ae058c26084c702c204d403d8483094606024b7c057001200d4183810105fe0d7c03a920704564d343ff896c928b45b4115c0e10011050e115840f264a28ca080c311060e) (ReplayFast.packedGroup 6 0x16403c499b840a3a524c1c2bf038925fe4c1899b0b9225fa4c1c5c70b8a260a000c3a907de154c1c7800107014c76272931d08b5315e3528c56a89b05dc9af52098a020d0c0bb51d58ab247528f5c29124111ec602b92948f4315f48f543f587ea00bc3d887a0a89738d4a24c1491be5511e01981a0a88b4c3430e41e183c2384c71c81c91c4d0786a2281e103aa406aa22d02d039641baa21c4e508a947568ea8384a88301640e051d9802e4762a1fc0a904350d8e192942106c550f625d851898e30d0c638543b8e161b0a97cc25f25f150e6194870906d11b761a786dca86f160c1ce4dbb8baa36ea3c3c9ab0cd21e1a9c6c05f27e1061e026818699270cec649426b84d64e32a1ac311013216f417f821ca1f7138c87d465d9b5e19725edc3a917b51d1602e8744a85311f4a145431a86202d2730ce45077e3982a19c18b135d50c600e8110a85f07a40f381db1c2150b617c82d0a857005400580b49a13342483381d11c6134260f38d08a85301941d140ad802a002c05654278b22151aa12d19109050eb61d78e45075a3982a11c32d0d8d508618182f90531507e07a8110a83b0654a0e450b8a12142a499c431126533b60c587f2893b099424e4ab782c22ada1ddcced03ce07ac6ab43af877643941d790fea83b066410c43ad875a394a1ddc3bb078e4362a0dc5630bed50662ae855f053124ae3428b788a17142c0c5892a850b0cac1425417865a4f3c3634d0d9a1a505c0e981e91c39505e6868e25039e38da711c4e907f1310e2978c429c1f505c71181c71c1d505e0ee81d1202d19c61478670a82b163c90081c4a827029c013493384c624ca8fbc563244d35662958d588ce30a4422d449d8ce247da24ac495093a2ea2227c457052a1152225c44f089512065918351090205daa08c29d05360cac0d64c278656309aa07c30301f9503605a80eca8170d2c37149a7830a063c0c589a6a8130c0c17c829ea67b098c14f4d4d806e0a7a512cd4d14492d1e17c82968513016c01c807883db0a245a341e38d4a098499e41d7a812075ca0581cd03ca078a0ebd40903da075c0f1540b9c1207648085409a812502c0e481e103c5502e83681cb1c6d5026815901903aa3842826d04d281207340f28e22a813383c0ec9016a09b413473081cb210d24c60c7818b1261252e18582fd053d25264a4894a98b3457462c8314a80f016c075494b9296255a518c5370a5619e2512ca31048e28926a6c24d04a6288263ccd4d18f1126624a849917e1252612682531291307600a8c1ca80b150c29c869a9297091c4a54f759d4e059c7ba540382fa28429d0d3a1242a0ff2a00c17d14514ffe8b086b4a7fb0c54159823ca7f7159433d40d580aa035403b53f985860bb29fac00d0016035a7b1d22d19851f4e01c80748da33d8c7ba81cd1ea50aae19b86850da21f4c15553f3867e0d92638c50518e14fb668f8074a7d70cdc3684dcba42a06a401c8dcaa7d314dc919534ba2d616bc9a553e5865e0c529f1c5630bdd4f1600e801701b14ea61a29322a74f0b741565391868e45a29c6c4350cc147fe19b86d10d0a04848ff537f869a14ec2a086191b5d4d9629d85410c312f9e00e80ae84f30b7413c46d189e61b425f1cbe317ce2c525f1cbe3162217f457f4be38bfe2f8a9aec035015d4d2e295861aa5f3048497c532586864c8e1938364a623178435f4c9b8696326a601c5830a8d2f9e5f38c029a5f0d24697530b868624ba6b6c2331ad94c2617e835ea5ff041c7bc52f9866e1a148ff897aa59f0b745ae51898ac24622961c56325114b061338314a56307cc8ad92af84324a9e01e929b8abe06ba944c039035d49f62ae85a10a6e19ea93cc55f043530ee2c28c3a84f71374084827aa4eb00dc087524f8a5619ea925c33726ed09b607b826ca45f157433d522d801e005c03a5217843a0864904c03d0b45481e5ae91f9980e1a145fb51f5868224ba583c615160d47be2d7858b0c31477e8fa806100aa0f728ecc00b0221474e121823f00be47d28e5c021002602b28e3c32d0cea139c363517d9b4a00e414b5151874e27128a3c55d0cf214dc2d05145864a47c2823c39507bd40162af855d05393b862b085f69b7b14f429a869a9b6b15842f84daf8332065c11f4da5852e35340d64d9180aa47d26c6c5630be11b4634286d09b13156c2d08d818a6a17c2095c12b024a009a6becd7500c608f261bc6a7186d35e601d803d053935d6121823d1ae3162c9224d6d811640126b4cc05180e1bac5bf4d658cb216a433c4d63885a116a6aec43309991d7e13083490ebd355629686789aa313cc342897b092610ac090938a9a9b0a5c2b2829a956f098455b4d49989e0c526a2c0370221350627485e10d8d34ee02e81329a6f015403a4d3386864532697c505025e05ea695c343228d2d7e19a833b16bd078e70e8e0703c63892673c57f19cd349e2cd864c9a471ed43d44d1f80aa016411e428586160a1410c4d1b8b0e123267ec32b04fe33f268ac5390a7e186265dc32b034632ea688c013004a044266cc58119b21a5a686c1e703d607448364d09839e387a682d051187605ca680ce2f03a639ca67ec20b06290d861b0821699f305dc02e914c99e31f643f2897a99db30a40f48c3899d7015c0994ce78b021b8a672c30b042d33862c0869681ab003406a4cdd886e))))) (q (q (q (ReplayFast.packedGroup 6 0x874211803922ca06b2211cd4307ba18dc5ca40c18d520c4c18486a50c3203742c5823c8003001c14382a50c4a12bc000872d18e62c045ce8c50800312bc3128007050e0a944708da718e6000464e872f1a6a07443b88c388003154c026840b08462f6c3be877b00061ecc3b2876d0e4e00040608525048e1732470c007095e189414382a50ade153c5ce88e1173f15bc1528ca10e32162c0f581e91832324495b90511952321c99d879e973b1cbc5c881d303d61dc46124b9183a6317a580c54f0ade23869188d9e918b162c31144af895e0a1c3128885054a10960498313060208742128da71107081c55a44af850e1894441802f000e0a942b18647084a36cc2578c9d0e5e34d2257c287110a0a9425b86a30d4a13140e881cf1872355c1b38731095e36b422d8cc10702110c3b38bc9178e1dfc37484289107013420588828e3332740e98c8c800f0a1c44282a50d521a8c0ca80070e3218944628db70e5a158c2fb8c7b07e223846d584258ade1092470c6a711ae4e4c2cd8b96918b001c14382a50aa60fbc4628c41005a0e043b287a711c2079c0e88d5f1a7a3bec9248cc9028233ba470cdab0ade4c9a462c28707de16f438c8007110a193431282a50d520c4c3538301032a157c942838d0816329410e877180aa1eb238cc007050e22142a68db707170fbc31d8bce800f0a1c44284090716001c3e0854d1b4e18b45dd8885050e0e1c1c58409000e0a943e0854d1b4e18b45ce83dd07e231dc38c852b06260c243b880590382090c45dc0e10c111c6614383f1110a153463b84b7098a07a46ad873123d6116c6628db908862f5a2a6c6a90d464f8a003c885050e0e1c1c58409054a1aa435384b70d4613140ca86250a9a1cb42b185f703fe001c38c9393117623141ee83f103d2318c398836708b6331463e844311c11c6614384090e5a221435486a30ac617dc0ff8007054a14e458083f103d207ac0e98c63182a317c39883670072163c6628c7d035e31fc137871896030a1c204872d110a1aa435185630bee07fc003854f054a2e445cf83810eca2c02003c00718e52e7e2b1872d006200bc62a8ed10e6207a46314b0188120a943be84228a9b2214143864d0717102435486a7032a157c2a6855f08121aa43518585071617bc3e0877186260c2411f87708f830fbc3148bba8ee334e4319822716010e2e152859b173d0a1e44282a50d521a9c35186a5032a0e2c6b9855f050e35dc2f786450c9635ec6c2840911d2151c2c0859b1b061b245d04287871635cc35486a5050e189431493e11af50a1e7788d7b08123bc46bd8575050e0e2c6b9855f110a0a9435486a7032a0e343b883f30f82319c3b9838f0082011c64a4ef1850e16f41c58d730abe1aa418986a7060206542bf8547002606b410e838b1ae6157c35386a90afe1cbc694831f03a2325661687ad81c21f4a3b8c38b1ae6157c0ca87710ad215fc2c28d7b1a5216b492b47718d521a9c2a6c8e90a8d0e365dd8b91118a166c2a34287871635cc2af82a5032a3254205838d050e1dc21c6c04d0d4e1a941c7838d0ad215e422f86951b050a1e20586a90d4e1a8c352877f0f7a109c1438d7b0afe18642a3864911da23bc3748d8487170a942b7838b192a367c3b987ad054a07a40f586411a9630b41b3854d0b310e2e8e6856f054a07a40f581d30c82352c6168d29007201541b392550a9a360c2cc87a50eda0e2c3cf845f19be3bc415f87d4a39b10242058d7b192a1cbc3e24d9f809a102c97b496f9b3e1cb44b74ed18d521a9c35181950e5a158c63985470b3617ba257c54f0aae36b2224c42b095e1122662c3ef07e233143968c549a8707ac61e4d2583a607a469247c583a634a2335c6a70d4a163c16086968b7f153c32b85990f4e1d943e2925307060df433585bf187926163d384408e9332846bb804d0a9e2612398c03f1da1056e398815a854b0a943a48ad5876a0ea46164749854a1d24569cc31078235aa442c4c9096e0fec39683f88ce3142c44242a58e9200e4152929b0ce251446c54671854a00e494d874928a25162152d45b00aa1d2402b805900360e9c35483130d4e0c241878195047a51441528c991a5a338c6c582250abe4ccc2a382d71b2e15fc1538ad31b250a96a2d874928a2361c02b805900aa006c1d386a90d4e12fc25b84c5032a51642af854715aa19c41524ad58a564ccc8e642a58a5651441848313047a12fc0bd83a7061e131416683a91ae6337c999857f091a0a9464681cf19210a96a2e8d251a8634f423482a504522b52a2ec143039e357aa2dc039074e01eaa2cc3a91ae5361ea2c83bd0752361aa2ccd6b076235ba3a4c3a70e92509ca2c47498e92300c1e68d7286af195c1ab46278b5a189c2e65459985a1d261df94588a53064c32b82a70a521d240db545998060f0461c83a7284f016c9524c03832a157c6014a5b8d521a9c1ba94268b971ecc52d85ca8b7f16fc002879ca7f71a9c352858d08f61a52929c54f078e494a674c6a70d460a449fd44fb87c211f40a28ce882df13ec0b7545788fe1a52601c6a90d4e0dd46014ce18d4e1a94670545588a619e24d3c9a72807500c53d545388fa4a1aa28c3b3077e35aa569c40d15a5513e28b869ca87714ac34a45518aa210f41f7837c8a9b153c2a68d7e927b0fbc2a9893d08513a56194943a80f3) (ReplayFast.packedGroup 6 0x14e42988375078a17342d290fe8b9b0dd41e283bf21b10f161d385390a6216941e245cb84063b0a1e2c3b3075243921dcc3a70a7214c42d243af875e0ee41e783c521b50ede1d583b71c8d16fe01991d487271d1c1c945998b86235a2b8c34d229915b627093d28ad730cc45f45518a2614448a9454d86a21c0c2a5c32506c9149e46b841511d1149635284ff22a5143601a83e089f714ac29a85f28883016494a44238c9a086c55443f58b2e29f21c6c38d07ea0f247f4816d1e350fd67f3816d1e310e361d883b325d90e1e26f8516870701fc1af83290e1d0c7e0198382854b138c74a42878c6a4a82107c2bf2755075620584091949012e25f84b7289d001638684aa8003000402580670b22300c002806b03aa464c27d9182809700140008c0303d6074469a40018002012c6c581d583d60012025c005000235ac0168885054a06542af820f1b1e154c1f783810ece1ed402581ff03260a1c6c941938c5249a2025c0011ad6083c6c783ef000a00b4152855307021d8c2af836d0d521a9c0ca92a924f6004c2a38585032634b46ca81d50522353a002c88500020a9435483130d4e0c040ca80050abe300c6b58c31250a012c1078d8f043a0fbc1438d93071a1dc41be42878d521a9c2bf88d70a8d083e0008c031ad6157c44282a50d521a9c35281950e5a15341c38c6b0c96364c1f88d9b11ae151c2c0859b1732365a025c001000a300c44286250c7615346c740058002001461880011b16012c00082a51ad6362c1078d8f050e31ac4428059063e364c32687ad0f820df62068c98863f00046c5872f0b160c7c0f48d4e863f00046b5820f1b1e0fbc44284bf0612131495b905119c612340bd8a65023e2f2a143c54f07ea1ca40258d930e5e3262107c0011ad6153c44282a50e5a15341438c6b0c4a07fc01783f10f5e1d9c3b287250f4e195464c804b0e5e364c2b585988097074c6964005832a0014025820f187a158c52d8440841f016c1be820f063e36dc2c481d31a7207a46ad8423182e4bca257c3f117890c7e1ba86a90d4e06542b18a5b0a8e162418f437d832a0df46bb856314b61f121bec56b0c5a0a942a7820f0b321e9c3b287af06fa132425f84b7098a25ba1bec2a50ad618b42a785990f4e1d943d787a90efe016c01c819506fa1cb42b18a5b17210df663b8ed919421034972420f80720a9425f830907a64894a26404b800a0dd444282a50d520c4c3538309096e13140ca8da71ae630e4396856318e6296c2a383f11a6a16246d5823f044e2b941e98395039e36745788d57092633a422a8aee800b0dd444282a50d521a9c25b84c5032a083c002804b1ae636ac1f785890a8e15946d6837d1b3a115421e8d9d097e12dc28b850d17810df625f8309095d012e15284bf0612012c6bd837d095f0f4c89088a286fb1f140ca86a70d520dd42c485470aca35bc6bf86370a96016c152927f05460df43c4925519be360c2b6865708ca1e021bec1e91a95012e01c837d00b6012a1bec19506fa296c2b283ef095e3704397819514b615946538da1110a12fc18484b70a2e45342868a6103d205b46b0878919e512be0ca837d14b6159426284b708aa0fbc4428bc5088610f465e911303d2354a211c4bf098a1e24433437d87de0dd444282a50d521a9c25b84c5032a0c7c2c485470aca074c69f837d0a4a34c21becd3f00b612dc26283d3252a32cc22d931e863f074c69e4005841e0dd415286a90d4e065461c8c41185a152c31b858906da0fbc2a38565188a0c7c99387a70f4a1d943e593450aa20df40028c350b96149c211844183a63092211c58924fe019c151918308be11ec3438c48863f30e42b8856d184a312403392550775083e2118c2d07de0db461c856b0a9618a42fd85bd06ea2214152831306121a8c18784c5063e0fd43268af5182a2f44107823f007a0eec030878924aa197467480fd1892311414785bf0cd22ca2211c6290bf616f444282a50072016c257854b0c9a17341f783f5172a0f4c1078ed9088231bc2b2842318f9083e2fd83130612090c1078af504521c622e6c05b0c5217ec18983090b9a3b64121820f0f8917362de83130602087463383f3040e2aca211c4230aa1110601c81ad03fe152c15285cd18ce0fcc2208d230c4d173601c81ad03fe15ac2a582a507de189c3d987a7264d12be31485bd1ae60fbc257452588aa10f45e244af9ae617ec44282a5096e13143268b9507a6367425785651b5a115421e8bc2895f0a944428b950bf60c240ca8a5b150e34d48b4822715e9064e2b4857f0b0216146c98d971a5a16b432b81930e2d108e3b28984863f088c113820f18490a1e35486a32835001e2e185c51569000614388850d521a9c0ca80070002157c2bf831f0a8e004c93d838706260c0410e8423084b0fbc46b442388461cbc69c81d1117630f2211cca1081623a21c3c6a90d4619142f74001850e00041f783f1070e369c3968c72870f001c143800107de0fc41c386a90d4e1a8c3528b9d08461cb42b18647172231448f38c81030e102c47686e911dd108e003828700020fc45ce856f07de0e1c31282a5173e102c3a44387910a15346d38b9d018100060038287110a0e1c15280010a9a108c6d380c10c762e541ee80550fa603842128c7288472214000854d000e0e1c152831306021a940608b9d0126)) (q (ReplayFast.packedGroup 6 0x20239ec5310a8619ec39e419d82a20ccc486819d0e1a14fc29c87c526d64ea4311481d83ba071c0ef8e248f8b1f140ce853f0a62004c01080b50bee20140a88333121a1c341dc85390a6203b40a986528f8b0544199890d033a1c3429f853906524c5c9478622833b22d4402819d0ebf1d24199890d0a7e14e4986862286d7006c004915306020c4c163c001042d0676402819d11ae23a420988be833b1f14199890d07721294688819d0e920544309801b004a004c01092c9066624341dc84a3094a0e9c9b0870109fe189429883750a860d4445b914102ee5014070836b058e0f7468486450ebe06bc17181e1102e00cc49e4817a0220744704475f865631e20cec151066624349b0870109fe184c35283b90a62009400d80130a860084074800901be14940768351116e137c0bb94151a2211fc1b58cc30cf212a41eb8653033a470410582110ebe06ba0cec5310a8619e40ce829d05c60d640ef90d08f8b0544199890d0e0213fc30983b90a7e14c400d8013004202d4074800901be1f1429280ed06a222dc2fb84df02ee194c23f83d7095120561f88ec4902319241b241c3864e070a293c0cf1a5d0cce1998526901f515414b480b864a1f9a202c32508091fee82f81d320451d1e00d801300f50cce0a887470a7e14e41bb833307f212c46768623245615c606785708667054421d874703160ccc42286e910850cce199818b02a217942de843b0e8e17ec4228843101e202c26883210d9f4ffc9cd43338316054432286470bca16f421d87470bf614fc29c8375004a33b44228843101e188c41484ef0dd2134419080cf069a106435a88210fb20f743f286cf066620740b9862d00fe4c5c66187d185fa0afc11e47cb805614920a8c53f0a7205443e5944510091f2e41e817d10b91dee41b817d10ad05460a88ced121905463bd81508ad715ac48d887d0b8e236a3bdcd150a7e14e43bd47298e5224823e2c4e30a491f0600082188b33166449047b3a7824efa0e1c3c503864b423d4c00106260c0410c4793868a1bfc8bd477b8c3a1dce0679140878f0dd48708e5d078e44323b8c19f01011d1e0c78746884b0d3c212476fa3764b2c1b24747916a1d1c9154769912e067c43d47478e06153433282ef00fd1cf61bc868789ca116a332c34b0a0e05dc45b82c300fd187e0c5883c8c07000480945c1821e116a237c32f0bc61b0221dc4e90ef510963098242880f37dc1d48df4880b0bac7da436b804a006c161926086af407c0e88e168547011405784df09ce139425b84b906ee114429f8531002600841ab82a306d6059c30180b50bee3b4c0c589110b9221ca1b5c831082a20a2151c3570a7e14c41b58843054617dc40785c91f410dae301818b08490d5e466818b10490a8e0a88603264a170441840af808a133c29c8375004a006c009854302220a8c7c68f8506d60d5c21d883d0c0613841d480af26be128c09a8f4f080a0c9c99883650d2a0cfc7d58469113a047442944058e8e062442440af815e180c66783751f1a3344247853f0a724c949868727080a101c20487151f4e1e2c31188b706a21a0c0bb811b08fe11bc3b888a8815f3e140098021015e3a141f887fa8c0705440c58189264a22b21b5c2a3107a0094009811106d6062c486442590e6004c01088cd016a025c742436b9f0a14fc29884e309c217dc2128fa0854714fc298801300420dac30181670546110c437818b11e6138c27085f711fe232c05a92c68547180c0b3801300423aec05a84e103160a8a301c53f0a6220ac4078443029a041c85888150c0620740c7883109c6138442185f7104a172487e46038a72006c192931705d620449228817036a41f21b5c36b107917060c7881c86d704141abc82b031205f4453932510a10a8e08288f2808b01141519152863f20b408f880a8547058428d8150808b011418f84390546146c25342a388be0c04000830f063e10e401280131b0a110c669811505321ea4022855706ea366c351853900360de43d683a709462434490866506ae12346e4857905460dac3b787a1248a351a1b5cd850002348401981910d4614fc298836b0eca1cf43ce89c5034217041f681ff0bee36fa151c57905460afc3438d470fa21dcc3d043578d4a14e42a1869705d6063c45a431f808a23ec6c280011a42155c35285390a86180c13787ad074e128418f86950ed20d5c6e44603912e000469081911b0a155c1ba8d9b0d4a14fc29c836b004a006c2a182731ace1eb41d384a1063e1a543b191a31b92187c3b685790cae1e7c3c98cf702720afc1518d4700a606dc8f682230c06188c6e147ad917e0dd46cd83a91b091ea60008d21004a004c1378277022a334a022cd8506f211540228da28f4f0ddc1bc8dc51b8e13323d2c32510291e0649386eb12411dee1bb93ba87730ee428e870d116a062441e4771831220b23a4c747109206244054747830622d2394c6f51169173627186a306ee0de42e647198812102c78043b98e320ee2393c18911491c6629885390b411c5e27e84828b9b05842e646558dce249a2ccc599122d15ae2b588d10b9221da2b5c5c30b8a21aa1dcc3b90ad518de0ef81c7210d18d627e84848c5b0d0c84c4629864e4ce21e2c34123b50ee61e283b9077a0dd41d883c921b5189e27184fd0a29173628084cc82a348ac0a843c5874e) (ReplayFast.packedGroup 6 0x14c3d0924108be15446e44045887614e46cd853f1b6615ac6d183b919a600046908d850ab20eac4f687630eda15b4626843f098a12dc22b92490a864adc67b8045174515b60008d210396497c6a3866b1b9115ae29f8db308760ee429c80011a4212dc26281c71a8e16142a1922308b612a22a8c6a70d4a160434a4543897e1314924866b091914fe00081df1a4114e60008d210a7e36cc0e685388a7f0ee466980011a420c0425b830f098a160c9118dc7053e09dc6c2845b08862cc229cd1931a8d14c635383090d4a0c3c16782cd0b02515a292c0010d4e0c04351830f0aba203c917443b800234840ed8d668773000469081dd038e31342208d4686ef1b5c34a437586160bf414b436b8d461a9438843638026028ca0942a3a39e377c09f8df283ab004c2b193de833b004c0c6800882a3003c90e414382860fcc1f78eb082873b0c1f890e6815f06140c589a08027004c4024095819e0d348c3404588d23722012c34d260100862828570803713fc36d401383aa22fc30f890d004a1734009802500361ca448b401b802614e40ea85310b3e187c48680450772150c00d84a90cf213f40104045877200941ba85130f961c42010c04509c2008420d80948037187c48681d50026009426f86310a4a1c4435b801a812b104c468401b8c62137c3d691528027050c0ea83b9002602bc3a3801b012a1542057c025113e06244104021804a1c9c414401b86ea0d8a009c19d06d6189400980210546006c21d93610169006e0a883b90a12075401285390a620dd400d85430e924c34280851b09be12a433c93cd015e463c740913d222a427c1da88c685470dac076419d86d6004c01082a309fe067421d936128190a8e15180ea86d707543a342a382a2006c010851b09c606749d980b701bd0756151856d02860ee41eb81510ca205441dc86310aa20c241b5922903aa15aa1b5c7070772144428983d702a214fc298837701c219341b591770bed0a8e0a182a30772009428987230e2218c42924723804a17322b6c143004a15b42e6c5cd0e9115b61ba83dd0ada0a8e1dc802505461d2235bc5010e91195625b84bf0a3515b61dc80250026008428986310aa2149418087110c9603b4015856d016918c601281610e9116660ee8c408ad70094391443d86961b82151c151016e009429883750a86129428085cd0cf220f4393819d054644f42049114833b00940ce43c7864605a218fc33f063d0de617591aa86670d048b4431f85d6100a18bc317205a079c709431783b6077471c4307a382076c0ef81c720d9009601281438c3e243209ec0011a16340c21e8d18804b054429f853106ea0ee409e870d0e16144c28880250be215b42b5802922a6363c6db84090c66238a012c805064e0ee409e85110a261c2c386853f0a620dac05485ef005615440b08307004a0d7a015c3130f81009609e835b0e1a1c2c29f85310772144c288836b015217bc0a88375004a1ea48b4851f0aa24fbc4a2802b209100961dc801b0026008406f80eb004a128c03d4025877204f400d802102a214441ad870d0e1614fc298851306d602a42f78327180214e401280130a861a5409a814306660bac96481af26860b5a0a1c5390a861a5429f85310bde1664024413d82a230041dc853906ea009400d854306f2008409e84b109c620140a1832726d64c941b280df067e1a5c0998787091a19543c04143827a138c298815109c2300429f8013004217dc05a864f0caa15ac769926521f904f61dc83170b9a14e4298801b004204f42d085a523ea0f5c06f80eb100904f60a88c010a3613f418f8333004a0c5c2e6801b027a14e42a1869507720dd40098021078e0f7403a935301be050c3c3877b0c7a18c489843c782a2300428d84fd063e0ccc29c85430d2a0c5c2e6801b00264d7c03d83c7076a0ea41d98e46863f0c7c18b437d87660f34721431f867e4eb218bc31f11820ee418b878706fa1fca18bc151063e230429f8531004a006c00983770042037c9b593170c9e17dc18b83250b7a0fec087873d01261e8c41e88fb09ae05a439c87e31242135c35b8669112d1e8e3d1882b020e1e923d1c10511f51e1e0a8801b002603ac328876987ae01ea1bec17d0fe907560ea815106ea0df46c9409586ea02543d18c2a86c72b54569431f82a2300432a83630a7e14c4012801b0026008428d84fd0a0204d43b485ef0f0202d42b58ed31f42401c0b3831e8f0314e42a18695064e4dac1b2833f0666050a3b4c53f0a620ddc2b683fb0be202a4402475f81520fea32ac655122d0d8e29f85310ed217c43af815118020ee429c80250026150c088810f093e1a540d6836305d60ccc024856d0ad51da61dc80250036004c010936b0ed24c9406f8111094a01ec075476982a230043af83b90a7214c4012801b0026044425292830b3e245c32a80450a021ecc9af46558caa24823afc3b90a62150ca2a4143803614e48c7802101be05441ba913f222e403c79e814321410cce44e89270d0a24120d8c4d50856041c3c34045808a1e9a0cec781116905460d88151033a0ccc486856d0bca0ddc27083fb239616f404c85250ebd06c6199890d033a054421d856d0c8e17941bb84e107f6472c29c853f0b7a02642928623262e0c940128013021e1cf429881b10a3613f432283b906ea12a41ee80e10ed2))) (q (q (ReplayFast.packedGroup 6 0x3df2410cde307523782291c5231dee40fa407c7f902fe1fc2402c8990b8a22422e7c25f274d16ee2e788050dc212c425e917305fa16ea402c2f9060a45cc25a85ba8feb18348da468d8d1a1b6a2a3c6130dc50ede4bf894d12a2170c4aa43af8486151c11e43ad875e0eb41de83b71c8500ae00083130056085c32385948fe70d0c9d647cf89be45dc25284c308ad1f2e28087228f8b0d3491447c183f636ea3d9c34d019e05ca3c3c34d0f0d1eb62ae91788f4f031c00947a58d1a1a2413a47a3a4121d1c20741d583e607523d0c1f3230e075611e915b03aa085a3c4c4ff0e0a0d1436f46db8a061b6a3c3c5012452004c0bb4781865a1b0a08cc4ff09c61b7c08c86e08ef749243c483d88edb0afc60942118416084418a47638b02197c13a474989fe03723a3c0850076004a3a2c6751ac51d0e8fb83fc8233161c8b985af02311cf60f9893922d11ca6030839e8e4f1a941a891548e47138428d46d78d36078c34a40898b6202241f540138026453a362c01318e11ade0098c268d3b004ca0b466b8026323a32ec01318b104ae009812a8c63004c58340d18026034230fc01318ad031600980c48c1b004c57d45cd80264e522cac0130cb90636009818c8a8f004c9ef453f80264e4a298c0130c19149600993d6898b004c9e8442380264f6a1ddc013279d0eae009938686d7004c3a2430f802647ca166c0130d890466009811884eb004c2a340278026009a138d19d0a6a0faa107c3b325d6367a025c04b1e4a102c881404b8812103478c40458e8625aa002c00500963494138820f008a012c25f8309289a09d402c81c1244a00d418983010002085c2ca84c9096e1a8c1fd8d59009e19042114277a79a12a2107c20f009509d635486a51189011602282718096165400283ba808b0114002804b06020c24107835f0d3a01f4986935e841f464ca2840b18162083c54785c31525083e2e485c5165102c65968a970b8e2cf2025c005009600040588c2903b63082058c00103ba079c67f404b841e0014022800106020c24187835f01620a64292804a81630114002820f04e20c24180835f00020c4c058836b0c9608649128035075502c60228309000a0c041af836b253a02c42c2827481630114002827106120c041af836b0c9612dc26483f90c924a74000831304320c3c13b82cd00b24fc412180b10757013c54a4277996a09d6324831300020c0432582190a7e0eaa138c30906020d7c00083130d4e12fc35186a5098a09bc917827104ea11041b587130a62192c670821904ee187c02d8055091a1734040461fa52a09c213bc03700ae03c409c921b022909d6184830106be012a138c00104e233fc68c8275195d09c6138827304ee32da30dc55b0a5116662c28cb48a53192c2f8420f800a000468781db1aad04f652385c5149502be0579401137503060ef80c080f34484075404f8002013c09e8d12809f08141018c76800b001400085291a1e013c03c80d583ba30e203cc3130602000410b8d0f00f203060e38d34809f00142948d730002343c0278045099212fc18484b70d461a9410783a907820ef46c58c391b3a016c06085990c3e186ca14817701aa038463983fb04060fc49fb461b899212dc3518d590c360fea30fcdab097e0c2464e914d081a08a44a18a328b33191c9a540c186260c242cc82430c8e03022ccc3130612448411f85910f9d083e00280010a52343c25f8309038e077469a8c3900fa4d7c451944d0ae2083a060c0c10ad7000418984c9060212dc35185988a53013c294856b0aa116661fd8c1a81831664060861b806a40ca2ccc055018115ae1df80010626132418084bf061212dc35181df03a633ec2b583fb042e4d7ca268d59057e34122b5c035097e0c2482288a28aa307ac00081df1841150e00081d303be33ea03cc013006a0c3c26281970882016403c922501fa4e1a027c005009e35cc294c00103be340a027c005009e12dc26483f90a5200041898301043200142cc8d0e8a5312dc26483f900020c4c1808219077e00040ef83ef154e081c62d81eb03a6308467d805924d9013e0008d1303be369a002c04500020c4c18084bf0612013c2c292490e9a0864002944d096e13241fc85431aee1544058852907e6319a2a8cad5232635aa2a1c4b709920fe41d483c10a8630f43e78d8e8a870fbc2949193186114a600080b1156a081409ec20718b500160278585008a169c18986490612090c9f880592326150c00083010e9a086409e80eb000a252209ec309097e361c451404f808a1aa418983090d4a154402785832242192411e861a809f160c0279223253a0c4c184823f0ad610ec09e83bd078230d209ec539098a12dc22a800119f604f41138ae8809f4fec910858300020c4c180874d2446169410c85490b9a345c67d8d131a3a335c6818d19044e15dc2d6804f06da14a22e6c4b709920fe40e38d391a521666102856d87de2ad22b5cd2903a230b22a8c04500020c4c18083ab0b4e192432582190a7f14fc0e38d3d1a7210241028abc8a7f00041898309047e345c67d8409044e2c0a29cc1c703ba309221dc0010b32345a1dcc3b908762c2c2fe8b0e887718143008bfa87732f8457e85ff17b90eae6968001038e341a022c0011a4214e46cd853f1b660ee46698d850ab215ac6d183ab13da1d8c3b680451a8e) (ReplayFast.packedGroup 6 0x74470d41ff821e21940158871049a1bc4431880510fd008e0ff8875021e0c9ca0e85bd0132221c01182728a8b077c7b4402390ea043c193941d0b7a026444381ff118e216440085410a7614cc28e8365067e0bbc01184a50b4a22fa011c5330022008c2a287f8900321cc43d824f1001231e03f887483ff21d408781ff005523160e781db1c0d212612988b0905f114425447f982222122294c10f1161020e041810f0ff220bc40c930d115e14a245fc6230ca122d626f84a8915f140490848ad87ae1472455c40b1e7517062e089089153137c2528514909319e442448a78656078a452c5011026307a44fd1e50999227605d898a88b30d34442403f807e116244cd27f2849225e32885af0ca5224e25192188593068c33542c585920b1418a479f87e20ea44e2923b0f3d224635c866c8be714f42f9488f85260bba35fc55d0ab61afa2d1c2910b452236007800b0271222e01c933491030afc15980fc8f43058c1d594348e8b0d1c0f9823d03721a8c19787450756058c9604745865e1a8c1a381f3286a46b43d0421180020842393c5070e4d139e273874490d70584658476385ba4be22ddc6fb0b75066e0cd87628a8f0d3c2a34379867e0de2220c3d70881213e2ac9446908f157490740c5860a0312044c3f7011120f62af9288901f17645734809800233ea403c0011a25200e0008c208fef000468747f199f231823d3c34727f91bf62af93ee8cf70ca487d4481800233f21fcc507090107b600081ec818b0c4c0624361867e24ba134c2690cc1078691e87a72281046637e8118805721e401580838bc6020a015c1e110f20d8440188750022008c4449317068200ac435436183c221e4401887307f20d843fb43f987f21fc433d937e90070c9c43a43f9909e2202041c32f01060fe22f1c32f0bc51ff60548c9683c3078443c47f1901e213c42343f98332066c401888483c321d4193941d0b7a02643f883f90c96065c0cc819b032a078418a835b060d0fe699283f88fe30c9ca0e85bd0132221c41e8873100e1fc446787d90fca202464987fc910f06640cd86a5068a0c52442c6a327c90d860cb833310d60d84352936490fb0d3c18a487b9116221c373888c90eb213c45848738a8214cc0cc8195042e0e5ca0e4869832e21cc41bc1c703be4252401c803107a0bc41a48819906e21a440c486f832e065440bc817038e077470e48439086043a41ec83d07f1178e2f1941c900b065c0cc880490d70d044214867868e0b5a41ec1610d4620f242fc9230dde244a402c34f10092176a0e874d03c12166193819706660d04a0e8843269a078241cc701116d20de41b8838841f102c107484f831220e2424c19b032a4a32041c083283920fe2808176906f05fc42c483389c247ea409c4ff276d20460e381df21212036251851c870f0e1c26f93048cf7058433d48058c2608fa33dc6a506a245722e0c6f9122514a629488631102095c44345298a52219412888748a53092412588ae821f043c1a08889048e21e21fcc3f910b109ce48e827312110fe60be883884e71ba4491410f84e614ec29985a1021e21e418081970332091c4448811047d09ce08781e1832e06542a180c11a1d043e0878011003e00640cc819b06520c5400480b5013216f42658e22821f14cc2a281e107f214a443c8837064a0d7433d810f0a7614cc13985c10b4a0f5c28e8813032a067c7af814f20a517062de81970ca621744028103101a20ca139c10f0b7a09cc2e085c51226194c29d85330b4a0f5c22c45c1907e170426f817d10be140428d483783c216f400881990032066c00f83150972132c4278008821f0044011810e8a5314a443c4803832a065c183853b0a6616822e0c83f0316243a294c1e1123a171448992ad10d50fe60f083f90a520c942e08533032e15140ca867b06ad17060cb819510f217041028e1b03a2408a2e0c6ad123914a61b283f983c206640cd83f9062a06540cb93e687f30d7419285bd032e15140ca8307245e06540cb83570022007c40180ed016a0fe4139c27312390fe6008802309ca0fe426185c084e7212444941e181324574139886706ba15042998197032a0c1c29481e086af20dc1ab48679072004400f880310ce503242bc0cf047909ce04c915d064a14ec299827306ba215c2d283d70a3a21ae484818b1071204e437881290af02648ae832510d6215c43c4877a692405a42bc0110046043c0cf8857032e06547a881d31eb121ce0cb81950ff521be0c5888e90d70c94449486782fa062c42c87cb121121767cb81d31ed9215e081883890a7416c0e9901e90a340b41018ea884e709cc03f85410a66065c0ca83070a5240b40e3906e84e7065c0ca830700fe150429985450a5248bc29d85330022008c0ca810f029a09cc428881307ae062c2cf92ad111d21460ac8f90909319a447b42739eee3e741398f5a908b376c0e38ddc908706640cd8327283a020c18a483d86860ca48ae483783ba071c715482f905e063c0c58818905f20bc0c488aa906320c40a7815702b2377a418c8311c6a05346f2483182aa052c7b9482d905a20c40a2814b1e8920c64168de5027e37e2416c14f02ae05246ec482b82aa05147e84361864e00440cc8195003e0d84a0e48299f120ea47c1482589c24d9a406c83f0b8a20322e7c6850b9d208641083b50782)) (q (ReplayFast.packedGroup 6 0x219a40dc4a507b506a60d4823c8f7b17a42eb802a8eeb1dd411f47b5997e1faa3cec52f25ad1e3e3c78b348eef1ddc9344791a2c226aa3c7c66917e1181e03e81d6863f181c3de831e8f0b1a9c8d6478396b6047453c4779831228323bbc7b5063f0c7c3c8475d863e1e72346c341064e07cc93192d08bab0f642c68c168b7730dc36b44ed89da2f8227bd3ab037a018c99744cf86921cf404292288923138446041a981ee018c09c403f83524bbc01f43a58b1a0e9218fc83b03160c7a238c59d0ca50e968c183a508db0184158446b86da4532223c34b0d161b8a222c60b0b750dbe1a1850506de18b21b9c46521c107861a881e086e3183c346436f8a6605da1b6c0cb018e009a198c0cb278d0c7e485887306e20c7c26a83730e16247a18fc87306e61c1449288730e1a1c2c372833112060dc41988471063e124445e431f89e61a84439837108e222f448f8915088a106c44a84cf06da0dbc3ae811b0d060c7c44d43738a3a0dc421c833110d10dc63bc88b306e223e4492870509be4a421b7c37306de11aa1b8c83b10e60574350833108e222f4481886509e605f442d92090fe6046c48f84dd08d90db635084f308d90cc6198849f11f221cc19885d5241211fc3c4877709ee136c247836d06e604142238783124a05741b983710d4221843c745d58baa216a27bc77702ba21cc198849f091e13f41b6837306e213dc39188c909ae041422387830baa212c904847f11861e2446e86a110e117560be877689ef0cc424f88f90eee0cc424f88730e161e14382815d091e0dcc1b8881b0baa24a43c186a10f1e13dc475481b82ba0dcc1b8869f10921e0c3c7886112491dde43984fd08e21ddc411881f0e461c3441a841b104d1dde238881f0826209a2eac4d70662123c42143318ef222cc19889250a331c1428e43318ef222cc198851d0e1a2452198c4fd10ea0cc443a84711186107c45c44cf82ba209a198c4cf10be11c44318330899f133c40d8518866317f427b86a106de0dc42ea885d0eee0cc420880b90836228a40dc77910821c2c40d84db1141210642c884109b6236243ac4fd271121ce3bc88b290e313dc3c7446d86e60dbc23643f9a28244841fc486988e212a2432c497120511161b68373135619a422244918922240a235c5d508d51d76350837306e213cc3ae897a90bb1a841b9837109ee217242fc15d082e208a3c5c4e30e2111c62388779831220ea238c47110c220ec45988690fe614042388779091e4e2428e86e50e1a2194191867d0f0a1e2a3bcc47110d21404459920902361fcc41d8779094620349c4870d10be219647588d9082e246242fc83b116621a43f99209023611c43bc885f10c313dc473485f90760c8c459880d0e1a1b94434850109464e243f9867d0f0a11c43c5c6a102ba0dcc1b8878f10ca1f6442f478589ba135c47e47798d4205741b9836f123e239c48184dd09ee11b62ea878b08d911c645988692412046c41d837306de1e1443089250e0a1e2428e880d0d06123c48188490ef211c2430c83b0f0a137434f88690a0222cc33e9209023605741b9836f1202237c38287890a3a2034341848f11e211c427888708f0b22cc43487f310761e14494484989ba210e1b6837310911e163c486830e0a020c27f884306da0dcc1b7886124124e9433e851d0236133c47e848f0946241c23881050f161e1422348718baa1e2a437c70d26451de63bc878290d3210c42d485f90be2a2447a48659192208c191885e90c71b9428e485f8d3e0dcc1b884d50f1e1f6448a8a8911a921763ae937690b3137426c882290930414223484382fa20ea40cc3d701d504661a58118900b0c948f447a39ad21e8c37b86f118211e8e6b487a3171518de31b88768feb08240f647a58b0a00aa068c0d102f51e8e3748b8c8bab0dc41b9871485bf175401542dd85ba0b7c59047a180c21f723c3c4e30d8d1d1e59b8bf30cd230123a2c03b17ce044239ec5010d8b04ac0bb469d83a207748104631911a4892306c46508c23f3a2f1c5e317621bcc5dc45e38dda1b9c5d745cd819e09022e0cfcf1fb211847e8454185860bba29fc5610b6200aa008c0110e8914ee00887a083c300440f0453380221d1a298c0110fe914a600887a48a4b00443c3411980220462262c0110f450d8e008836280270044009442380221b121ddc0110d3904ae008812a8757004431840d1802203421b5c0110c190b3600885cc84eb004429f4211802214c20ffc0110a49066600884c4832f0044211419580220eea0a9c0110755043e008836a81070044166402b802209d2013c011004d008e10881ac8033497436140118022006443a4011832e065418380110a7614cc2d080230c9619246d7873d0682212443c40239112004437282470055007e0e381df21250066008853b021e0c9c42e801106b6210a008c01906a60044011853b0a66065c0cc81950b420c1c43482f305e2217c2e0832d03c6138c8b9809b27cd006604180228023008c2f1810f1162008c2f181ff00224de401140118046178c087852902a6065c0ca830705e20664179832d0ca6026c0f186510a8214ec00886a30032007c32e83470c45054e29d853302a507fe12981fe8a53008c2f18529100a0ba4437480580461a8c2f1810f05e60cb40cc82f1156e2062400c4e926211fe60ee8e2e84e7) (q (ReplayFast.packedGroup 6 0x77c0ee908f1c52169c01b83d72112108c641478d96ba06d4589437186e21e349f54709814a2e6a30bc587005509b61368259049a2c42136cadd049e2df2008c8d10c3e185c8fa940303e6058401280cf08b21dcc3d99167002209b230bc61f14862cdc30b88d10c3e0cbc9678709117e500a384ca870c2e2c4c5ae8bff180e2fdc12f85ff23fd185e468861f067e185c3849322950f23449b6861e94ff23a42664a6185220e0a4acc5ed0152086c8ab8ef906ce03b237dc52b22ca314a237c0a701d90dc6279895882771bec09d832d016e0dc4307846e94b725548ce4a4b81924f52468c8d10c3e290e985940291cf0d8c1fe417386920cc4473817291a323445ff4a41a42a3bbc0714a39a5ea49242e64a33946605540a38dfe946738ec0a28fd686f30bac13094190b424fbc2c0837891cf04941b180e891a30954562468f86860ca445c461f8c3e2dfa223d0d3088d185e30b8bcc89d3179c27446178c2e2ffa30fc1891421176e93882d68a630c0c132c30b04ca0eba222c0cf01d50dc637d83710bb504ee22286fb0a6204ec34788e68c2f105c5f2461591a2169a1ddc32f03e608648ad834f0d4a034c0d285950c2e185430f84b9077523fe9e591b088070d2c8d5840311fe1b8a10fc29d0d72087a233c52d0b4910462338410945f138c385851a93db021406f49eb82a640dc076487d907221f49c149e190e62c8a4e8c4f12771238628288e0938b02e407549bb8e1a4c9212dcd5904b526860a9821a931b13fc380834b12ea1b84166868b0d1e182c32988c700550dae1b58974833319bc0cc496b92d60e724c4c261053d26163859352850b0a1490b497f865e17a42ae86c692df4674150940692470bcc49182f092d71ca44aa485b83e60d1c42d49558b12464c12041c38386147a237c46f116d23b6090811f148514c637d844511da14ac29848e78d160dac0cc88e692a325444e8810713e925460818105164d14c630785308d3725ec09089508b9f1d542e7465f807650c2237c69b016e182c64588b706a2058435286590cbe11bc18a81fd17fa25524b1c121023e29024acc1210d0a32b2309c1f91229151e12889bc8563141c06786130a8e0ac48c8824092ab3074158493f8242047c49f484b866a212a212c6a5069e034c0f9832b084a4e04064853b02a649bc32e486b8d4a0cac55b81f5069609840b08c89034a068c1b5812b164621c415845bb8b0e16ea163c32b03e60b1c435484b85c2212a4a8c685271525360da8ca2925f24bc4e64945831627aa4a1d2d515a124ae4958b449273061453c4937819e35f43d9492f9926280a494c7b30ae212fc067834d02c20f148c3868d00c6184492244ed8fca2b845c68c9316e513ae27584ec924f171c5c349259456172453f4923868e47a2490c1bb05dd23de30888f6923f03240668026923b2cfc3cc8a949237062c4f4491985ce484a48bc19f1459245607480eb006a02d2489c185146d10560c5841513f124463879324921f0d7418a441583161054501490d830a50ca485c5c7265524261a2890786ca4b2c03f49058e0646ea481c0c7084524062ef8c2291e723cc1f548ff8b16321247ed42b01c523ee2e185c7145d23e60c589cc916722cc24148f78b36194247ac195132d23ce2dc831491e328cc2fe8a388047158c01148a586a22292402c33f10091cf61a4873c8363124c0d845cf866e173a1bbc58706ed1ba63748b809177015445d48c9a5a207cc1a09435064e2322477c7a91725173e09085ce8d83029407645db8df6111419688ed032a12cc36085db033214a44cb48ed865a065436148eb93ce10744f048e983ea07dc1f5487f814a028443f48e7865a19cc36048e3820a2c7a470c1ff02ed237e4c489590bfe263246ec5ff16e1232e4658622913b22744a348db807200dc1ba8cba913b22744af46f78dee41d40e88e408def079c37b48d983d6074484a48d78c1600aa46acbe9162e181460648d189121682187c30f042d23368b185872465232e0fb8c6c8f0b0cfc3c246bb8d76175c97448c983da085a463c55b24f112261ca85810911230e25892368a07140c64d48bf86864f3445cc2ef06bd16a629785a880ef10b445e88b900ed22f601b84569173015c02d93689167480424248b1843a1bc42f748a3a55e087244bc1f3064e4dcc8b840bd8a5602f23a0c1630e811be632888970c4515462a88c388def073c71746f3896621949aa84828de308742b182168ddb04244e646e98dd21be437886f7181d1ba637986e90dda2e1a379cb890de62e3a450c4b31559226e43e88b68db714a436d489582164612444c6772885221e164821690ff07fc91f44e989d20eea421c843150511660f9845890fb11fc91f487b81560ff243cc1631ab906fe0df89370206258a43bc6a503e621f2439c5b505bb02341f5413182620b745a2485590aa1b82098c2dd10e504a60988129004d21ce1728b1c90e31cbc430486996422e2c3348b7690cf319410b486589664b12431c98f133a19a44b2486184c20b5a2ecc5eb0bb200aa068c34d01a1217e00e843325d121762f4867e90b7099c4424859860a33e4187484b836a0aa2424cce70e99210e53a86691479210624292fd090d1fe63fc90229077062c49d4835867e4c8a2f9c52f0be5209e9f982ee822b005c005811490470844327481f8376) (ReplayFast.packedGroup 6 0x24c651d899e925f015c09a48e3868644e2362d3cb244517b617d942c8bd31394471444f889e2e322b8c1d120291396081810713c5117e4e0819f13ad107620e845e89a317b48f1445f8316061450a44198e4e10da0f7c0a90bda0cbc8ad41a9819e05ca0c2c41903de06140c584150a12269c4d281a90de507be20a841903de17a40ca89b48833105420c8571036224340c5845f124e13945034419830a50cc0c584150d8a1064067817313b510662b8818b0d8a249c0d8841913b6134450346c58ec62872268c4150686062c18e84d102e6031c36280a7025605dc46185bd0d6a1f643f2892f14391066501841913e115c60c584150ae2249e0c5818f13d106a60d480a911911396381807f122648fc13e80b7116e139430791ae8d8b03b48de8073097a1b12489c0cb265e23f602b80ea90ef29c443b8a348ffb1d2c52145e98bca1ff447a80a925310eee352834f11e2034c1dd891f0b7a17a429880990f350aae12f82aa89d31a1427441098636042247cc34727690de619283788d3713cc34d444f88be24aa01fc44f007d11c62ee84708933126464148f591a24e8233bc53711e9043633b810c91e30294553485b82c6216a42fc913159d1bce1378a8e8d771a8c35d409f89621bca04ec16310bd006635380188007027c001809c91bb485477780ec912b0bf4989487794e223c22e5c5cb040e266a2e5c5cb209d20ee85290c708863dca41bc917021229d23dac5c9124d1c4e3348bd28b1b0fd452c4571a872286a16dc58d25450aae16d82aa89d7237c30285fd12b908b61168a1c892b093412989b28493092447c4195835224c420a826f151e06a428489a70ee600843d980cf0ae205cc34c819509d6127431c84ab092a4a1c8928a97031e24ac5ba40e5814e01cc07245718352063c46e44eb8d321c4c0c7892b128906a61378a8f1076243401092d50f66033c3b98c1d02360c948f882d90ae212f42759317035203ac66189150f6a062c50e8a0d045a20dc63a8647048206cc27489da906f276c34d842b140d1ed62478895093113a63da897a835309bc547883b25aa0d0448680210f6622343b98699019e0c9498b91f102c214245568a390e1e06a441b8415031613a40d68a1d141a08b488e81df20a920de1ec8494835306a44468c1d094e12ac33a91c700460a7c085886d234e20dc47e46f189962562132c6a5069e034c19580a904ca50d443b4265865607cc0548ad1154e08743788265004d2b561a381b910c12b4e0dd8860912b10c444a4ad183f203241f380a3012120de06880eb01da03341b14265819a09923fdccb901d513a6295852d09d118668a1861889df047c4a341a7906e1fea086c10d034e252a275c4ef09d52ace8cd92a2955322ec1fe48d9a26e443c2349000904700e46a647c191b23402389c509094e1264892463991ee065c23888228563016403a4195819e065415887128c5f4aac554824089cb469c272462b8c7218ac31791188c73447c31c911a8ce743a42348fdc83530c2c0d44195865a17846a086730cde08443e082410c9a16140ca4aad819e0d3495585cd155308f48b391650b120312553c1f3065649ba54bcf2908164412549c06507492a3e0c28a9294e329c43028601150129c65478a70952707bca194a8f8bfe29b2459d17f11652a260768a87a50203a2514c6230afe194a4dcc0e926c603b2489c1ef122523e64d9825713951fc6105820907f907be0f788f88f8714dc92744e58a0e0d4435284e50f861fc248ec91d165507be0f789b5831627524a6c68516390c861908a9492370c1c7778d0c874b0e949788b2283df07bc0c7894d12351e8e283835119b61e8c591494d8a9a062c475ca03083a285246ec18b11d5202e2ce8c168f87130c34347a399ce49da3a5c60511b907be0c7818b107627a40f7880b0f4507be50e841513d20d0c28481ef287228a419dc247137d07be192850903de1c3c3f3422d8d0a276a0f7c415064a4b54501860519261fb43a581ef129a091c4e041ef864a4b5419d9359015207bc07480b90f8608b24a6cc930fd61d643f487db06860d7c16c8415150e091c4dc894d13692a1e26883430a0a05dc67c812706c60ff42de86b514c30c844df4a438c022dd251dc68512d1202e19686e50fcd1e8e372850910161e8a514d1570bda2984a1f4959899235222a3c15301d9092612485469283032c473490386c603b2438c1251265140e1a88d2f0a061a4409788708ed71dac5f747778b5a1dda468c0a90bca0ff219cc33926e909f63818664821326ac334810904f922fe0ec8eea8f7b0d24362478d8c3e398237fce3902963dda30fc3bd07920f2c72344e780ba46a426344599452067c51d4285801a2502068c07300e2009a008c8d10022256430f401191a20cbc35180112806058427381f3004a033c1a68459186e075411e80d3014a054c2c580630f7a034414284b12845139ea01816100222344197861f06864c2c992835f0dfe037496a8b5d17c622fc27b878d0cea471c240829f0616098c10b80a509ce0db434c91f9162642741128f388f1b13dc5f180dd0f1a3dac0a5814f1c52422425684a700e6240c31648bf91a20cbc30f940306860d7c00892d5264a1bfc98581610d460a0414781f5117e471c085810d041a0db421180e310da4cba45fcbe301ba47640de878d203a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x98417848a785e2229c179460d8c1a42f2584cf6902ce3a7a571c46108c63ffa1f4c3e926bd0df657183bf06f92c1e1748926960b3fa41d48fde87d30fd40c183e8960737841df8de695f72bec1f983ef1d452c069af841f14a726540c4817d14a52be657c844e95ff0ba41708b4483930fcc1f78e9d1d2207247514afba1520fc47544af583062bd252fc8ed023a297a57cc18904590a5e178829695ef3ab41f890ae95eb05f44ef4af3977e2d343428bc894bb106c20f8a5c95df2c0c2fe8b1a95d728345bc817f14f12b8e57183c107523952571ce47076a436a00dc99125a6006a3fec1a90ffa2b8a53fc36d26290c461888a7e896b12d499b4ae9896a4c62458c3f307de3aca1f4c597170902460fa80a101220fa44584ae7a44a03aa42ac4ff060a07cc0fb8855225528160c18a7c93ff2cec0838a048f03138c3c0492b82a6231a3e8c011031d1dae49586250ed600843d9870f111a4894222876a8e1f1ecc067834300220e0e38783830fa20d923b5c62500221c3c4959325049e1daa495cadd083624aa136c62504d924ae0ca818913fd1dae12a8a8a8bff17fc3b5444f9256113c5bd4ae58836107c5b44ae1831227c256ecad711d51e2e28e878b0a2d2b6e55e841715692b5e1278943a61a250c56f8ae11605250e4a187cb261a2b5a4a1d30d12862b5e56b8adc92874c3458184e114ce1c149868b1b12862c344498ae09287299c98687f312861b9437387cb160a105c57c494395b610ac249869b14ce1fcc9868b1915b206c44a14ae188362baa56fc5010cf92b6e9868b0894cf299c9868ada95bb4c345814adb8312273256bc41715ed2b4e215869a94cf4c345704a6389fa1c343914a278e96067c34749fb937a305a4fbcc75097a19f24dec52b1b0126de53e8a830b86299230cd1970c3124964db85c513f523ee47d8a270b8a299a338c92514c50ede4de890b13ed0dfe08f8121148d06760b182ff02c20d040ce891f019a08ac004835f0076472469d82eb057e0dfa0cec2ff06820d7c04c85bd06220bfc1db9435043222ec0ce805d00be0dfc14791c8876f02642de82ff0ce2261c3dd80990b7a312c1db467182c219c21bfd3e706fe002c0ce47bb8e1a4c5a290c009033a0c4417f80990b7a0864290437fa7ce4a6c3dd837e86c30d841774a11836a143a37fc6991c7d055637f8155029a37a213cc25f020609e249ecc9314210b2619583150cba0b2405284f08faf28c491146a19d920fc487946938c7618cc32091268b7340640e88e108187030c32644f185f6339226bc3c112790466351832d156e0d2428081610232138c29e85350b6616e434a9423238e13343eb843710c2005c0e04449868e1a4c5694083865a1b0c3319399170a2fd45f480830fe628540ae84d7020a05f453b8a63150213c41f186a1089106160c2940284db06141364011830a00423a3c1850e8d083e0c2820e927b061449e4acf830a2d7a0c3c185030d2a2e0c28a8a884306142104ac7830a2f32214c1850851109e0c28426958b061456b49d9830a2762560c18516912ae60c28b42956306145604aad830a2e9a504c18514112a9e0c28bf6954306145b54a9d830a2d92548c18515212a660c28b38952f061454c4a8f830a2ae253dc185156129c60c28aa093cb06144f24a13830a284a4f7c18513dd274e0c289d293ff06144ff4a6b830a2d52521c18515e528ee0c28afe947306145ff4a23830a29aa508c18517c927ce0c28b8293cf061458a49c1830a2b1a4dac185175526ce0c28bb092ef06144bb49b19f1e3d9c0e68f5680cb019402b83dc934f43040e6906a81ab077c06a499b883e106c4f9494f831205f44a78a4d082e294a4cac9e7030626b24bdc189127525c63758a1c921b25c40c4890c92e327a40c189ae92bb25cc0c18946916b13fc28e88b50a35256604280e126b9249e4f4890d82fa295243acb8b030606244d848518e0246ea3f7c00d001623c406f47ed894621d23afc0c504851cee2ad92b88e3b4c345ef46a78d4e1aa40154715849e09344b844f585f23bca103c1851421057e4288205040e3a3a05dc4d90d3e13d40af83e319261fa43f687ef0e2a1c7439d80ba8c0b2a0c532831914e913ce26e80970f321f8438f932d02d1104603092f0867313843af40bb89e60ce430280bb08211e3663a86b908a904f609e8a228c3f1e3430f83cd0782439222cc18508b123ae0c28bac8f231e443664887830a2d72377c6ef110e1bd43758c0c910f2e143738b8c8ddf302c60886ef17151d2e0c28ac48de7061453d46b399e21aca347c185166d13b627687d88be717cc21b450f830a2c4a285c185240d14262e285c3153910760c28bf2882b06144ca433b830a2dfa0cac18516dd063e0c28c048317301c0c2c18f031606544f4833b12762434010850f082a06145064415819e1ecc1a086ab0a1614243878383262e0bf4012823d0b16414219dc93b082a23ac468833b13990aae2de8c7483df181415541a98e96249a0caca1b13d224ec20e893b0a1e10540f78195065247c4177890d0352105220ec41d121a1bcc347441d921a4f34506850f083a280a163c1f30656221c1634945815245c249cc5fd1405249e56f85fd15b51dbe8d0864c8a17249c0c588eb0e060d14285827d120d142e38183450a1e142c0c289390ede01fa116c22d1419) (ReplayFast.packedGroup 6 0xb64190936b02fa20da057c4f302de4c3496e80af09e505be27c84f306824eb498680250d06286c4d78a1d0d9a1fa43ed89ab140e05bc50a80af815e4ab20b7c4f306824eb450d92d50c4a05ba293ca850a4e0d0427993ad261a2a0c3128761119e28b42de8945136d149e98687d90fca149a309c07f255a4d3c6068a7d0f222fd2302c113106117f63e1928a8a4f1b2c53744f989f24b544ea44f989e64c3496a827a815f009416084f325aa0d04437870d015e237490d86f30a3a161c0d3869507ae14bc99944f3830a0e0e1c180250682181498487b32322215a1c8c7990e950e0e10383830e1e13e21c1c773030909a6173868e848720240e88802804b00940088383031d070e0be8a82804b00941a093ad261a2a0c084c17d143502be1a087a6804b4b54134810909ba0c8c3c4930d015e17ec012809303862a1451e810302d21ce43f18243019a29bc35585fd0d6a29f42de870d0c9d090e98692d50682090c120851f05fa06e451687bb0d561d8453e41c382fa09a2057c391004b4b541348109004a070c05780ed254a1f243fc4391804a16f496a8269021213741918789261a024c2e180af0d561ad436787e1147a1c7c4ef41c38b7a1374191930d094a147437286b50fc21c7c0e1809302d20ca60be81031479070e252851d0e1a19f425e84bb09be0d049d680ed237a22f444b85f4804b0094134810909be0c8c986852713ee19f425284bb0a3a02bc372870d06ba070c8ad8329159213cc5e741c3894a14741ae867d09fa130425f84bb13ee137c9e488bd01c2070c1c880b48a4f4b541348109068202bc35580050c2645c419381f30a76149a309d2d504d20424057921b12d64c3446e8612815f033447e80ae8ff3042490d896b25aa09a498686130016033457380ae8f4f1eec386864f05fa1474328855b047e129449085a48ee3138c00846ab8dca4dac269930d0a3a2374252896b0c2709ec081817d122e29e45378a5900de0e247aa92951c19170e0be8a848707009413485c3070613e4302c0cf0c0a24a40b9861287071aac1a3838309f11bce3e092a904e71fe40e382728b871dcc27c82688213009408485c3068e0d9417e81850c0b0d1c067932f057e215a2e1c10925aa1aac1348113261a4dac2e1827b020605f42fc8a2d0c0a245c9d08f5e8b874c3413492d50d560cf60be884282130094134833d0dca4b541ae811305b20422293c31504ce054a26cc165033a24521c8c1f90f4d042635585f9068e1a3c20e81b10212149c553433d804a09a4190d30d06ba1b9496a82d9068e0c840be8a7486434c3435585f90226042413dc17d147904260828669021209ec6668ccb02fa09748e1891684d3081c134870d0dca1e2496a816e863b0c74190416fa61a28744ea89af142a0c7419e839114064ddc3f487db1356281c90d8a0d023e05bc05c80e901d602a490a8771137d0e464fc85c309b224e43674269a6d626fc1348255142909a696a89d5040e4dac28e8269137e280c4fc85c9082627c425184a5141a0e445034269840e14741a3836505fa29349b589bf261a1aac96a88f509c21c8c9cc84bb04d225ac4f889af140628340378389033e047c7068fb308b3054403d42698c7212942fc826885a31f0c91140af804a4b548a480cd0bb500961a380af00fe47c417d82fd05a20094989811b0172116410386e50e1a1c1450a8a1d135e05bc501445988b202bc8f882fd004a01fc379870d25b91bce05791f105fa009427cc17d0de5116605792d123e20bf4012832982fa0954516416f82de13e2057c07f068e4b548f882fb064e0b3c16881bb04720ca456889f3148205cc07580e9006a04a40408459015e067c0be89d293e71c3427087050c310ca696a834723e20bec1678239064e290419489f3144e1c343828aa125ea29c2550d1f106520c9c513870d261a001e003867102fa0eda003c007159a171c5e94a7194e2076c0f49056944f47c419392d5068e0bec16782391482289c0754a71a196077c8164a2794e2289c0404a719a5e0612526c34726f527fe11892cc93e7191c2fa45db868e176a3d7c3f10f5e4bec21449e58b5e356431149cf8b064ef24a0c14b028a3d3a2f4cdf1027e3812272c5e909ca273a083c103020e281a42ecb3b020627fa3b5c18912e51ba67c5814b1cb9179e2f383b3075243ca2f3d0e1077e44320dfc5f9022606fc4318f7880331b0c8b9801910b90b7e008841484db179c16f41958312081a095c189137d025604a891104d903960928940812b096448880e514e202541a681f310ae162c3128773032a465c8f184171541039648880110c4a1dcc37480cf0f661dac12b89f3032a279455c841715422b44072812a93cb1f44488924b0fd21f6c3b089e4922309544884383819e0e0c3d94911949a18943a580111221293612787730a1d277e0818168936b26d40e58fc702823daa4dacfbb02823d7210fc7970cea087c45fc98905e11bd637a8bd283cb0ba45c241cd839a374c77f81cb1de907360f28dcf039a37320f2c1e5117d26a656e89b4932b2bd44d481891499253e4a7899512b6105c4d4818313bd2c4609f8ffc8ffb0f4c98741a98ffa06a45c449b1936205640a38ff4936343140a48fd6934f12cc92146d18da2053c0a689a720511b464d881590da12c3e48c82a293130cac4c44b0d853e)) (q (ReplayFast.packedGroup 6 0x48fc02e9140827b0b7c0c7408f811e0c52096c505019604b2079c349156e05dc0928858816304f407980ed03f601ec09e82d501da03cc0fd8341275a02bc38685f5004a00e42d382ef123629c46b880b10d260b9c57d8bce83f700941a08d1f05fa22e209ec341275a0b5407980af0e1a17d4076930d004a03a446e82ef027a1b2c56d92e2827b0bbc1eb92e30bea1a4c472830681e703b4057803f05aa1c1438686e506824eb49868025064a03cc26c813d026e487c2519224827b03a4066930d027a07ec2d39295046609ec4cd935e84672f3c5d9929714e60fd44d6810506f63dfa0fdc48f0bea4c3425183d70d264a5c5398a77148e2b4c540413d81d20334064848f0bea4c34119813d03f6128c039865d009e2b6c55f8acb15362b4c56141fba5ea4a540fd92e284f74d7c0be8a5c83f74d7c27c899a827b0f4c27940f3864a45140578341275a0b5438685f501da00fc382930d004a03a426c89a70192033407980d100e6098c09e84bf09fa197409b823301fa0a3c0fd8eed04f507ee2fa81fa827b098c4d385f50a2e12dc32e8233027a0bec07e8485051e07ee0fd8699056e1b3c56d85cb029205f447d8a7908c23faa17dd18b026e120c2d48d65244e252a09eceed027909ee34981fb979e050c94b8a73092629da09ec5f5021b1a4c97140f3934e169c03d9295243e03cc27e884081e71a644b58670815f4b440f982d50e0a1c341a093ad004a1bec17780af11921aa41cb87a8815f0d0401281f305aa1c1438686fb25a200fc9d682ef01a623c44648111123e02a42ca8cb91afa4ae48e488ee807f0b543728025068200fc0f992d1015e0e9c00282ef01a623c448f87fa815f00fc0f9832706824c34012935f09be129433e89a7097e130418a845701e60e1a01fd30d007e12949af803f094a486c09e930f05aa1c341a080af05fa0d7c01f84a50b4e486c012930d0e0a1b94086813703f60c843e3816d14f107ee0fd8f1507523c6a0fdc3bf07663c42086c4a50b4e08cc117921b0d3207ec986859304f6247c177849d021a00aa13dd21b026e1a64499827b0bcd04f601f84a524360b544b5837d0e1a169a01fd21b05aa1c34986803f01d6033409e896b26be169c1d6413da4364f2201fc9a709be486c012930d05aa1c141a080af05fa0d7c0fc81fb0e1a4eb445e813705de00fc499891f004e034448a862f00b2169c44485f126be1a641c683f50c6e0ec483f910d220e3fa4153813c815f486c0578341261a009409b83a312660bea22acc0d268e2d821d1d21b004a4c3409b83a306824eb416a870d0e0a1a64057845501da03a40648ab301a2169c338d35f0bce08b427cc5f502fa0c841fa8a5d027e19c47c94455a4360094986813707460d0416a870d015e50ac6ba8ab301c220b425284f88747009416a870524361a64057870d06824eb498683a3093a04dc4998455014e0d8c48f85279a3e03aa22ac4df01da347c47383fb263a26f429f43a385aa02bc3868341275a11543e780ed1a3e0e8c007807a88ab02bc16a870d06824eb40538455123e0e8c0754455a43600949868137015e0d0417dd37d05f622e21d1cd1f06c6239c8c4931c84f7486c37940af89be0b54382870d0dca0d049d6930d004a1aac568921b0a4e00dc68f802702c6042c07a86cd137a462422a8511094a00141d1845107ca186c34c935f0bce08b40be80af04f51b361a08d1f006e27dc03d45278d5603b416a86cd01d61b942528005019a0d8c1a0874106ba486c559930d25c2149a379c22d02fa29e4057894d147d1b3e31d80488d9b1aac07580cd01da0d8c07a810b0682137c16a870d275a4e24461918908a91aae1a086ab0d9a033468f80e28d9b1aac1a093ad05aa1c342fa8705004a03a437d8c5d01da00dc48f807b0216129417786cb15b62b22365c5cb02b2057a355c341004a00eca1580b5019235d227cc5a70a4d13ce8cd919c88bf041c54a4321960a0efc1d98fda8243047c0908a4485ff297c4768b4e85ab0d04012890684f71a649af85e704f608b215bc6250d3208b44df8049121624920b7ca850dce2a0a057ca4914f21d8c542402586824b5401284f3261a4eb427c80af0dca4dac03f836505820b0c15b82fd05fe0c0411f823d149a161c190816f097612c427e85fd0c262acc28e82d50226129494a85a50a4d0b56064930d01fa116c08384a90d02034435a416f847a032411f86e5261a1c8c439816f08be147428d82d50966137c07e85f9020e03449af88290d03210c0be847b8d02286a22fc6e5047e08f4391887302de161c986882d08be17d43228c4308f61a5222fc6e5047e08f4391887302de20b498686ab0ca6237428d88472366137c083882126be203435a884302fa1a0422f8a0f023e3cfa35acf4b028a37b2355c23f261a1dd497a847b894611ec293c37d26bd0c861a084f3015e1b941b282fd004a01fc160823d019208fc18082ff056e0b0c9b593ad261a4b54348881309fe1c8c439816f0dca4e9446e88b50966137c07e85f901a20d5c4218643252d070e7a381451bd105be0898451260d02be279802525aa02bc382869100fe0b049b787050de63bbc0d3851907ae22d2057c4f306824eb4986816f03860094279816f261a1a0c05783210a4d184e297943a864305f40b740af89f205bc18d802509e64c3434180af0c26) (ReplayFast.packedGroup 6 0x2bfc079891886770bcc07982f0861f18cc86642958042243210fc4d1043e00449b08771052a294c1a9870b0b2a4eb4041829b867e0bba14ac0110fe6116a11dc153061d087e268821f00224d8411d84a50b4d08ee00893610ee247ec28e870b14a5087e008921b00264d843b8832f052a1c2c14d86c7067612941dd930f089a08ec00884a50ee20cbc363870b002611445438039043d114610988bf0539113600885110b7a0264351844d08a21aec0448407811a03a219dc77100224d8414a870b06750a6e008921b0ee219d426a829b067747ec529429b894a114c1dd930f06750a56008921b00264d843b8832f0d8614743cb8453094a0eec987823b89aa0cea067c0110a3a1c2c48640c991aa17fc577401380261dc41f0897f00224d8406485830b410326009801126c20f6c27c4013802603aa00cc5910b0a0df2009c6c10026101c06680c9002202bc010802710b6006417681310bc604dc251847d013b033c1dd4019880e0334064802710b6004c00c853b00220cbc05781f3004213443b886a30cba19ac11d8295013a04dc17882970b9a0a6a14ac40710b6167c06481f3004213440089361065e14b429a85d70f0e08645578295026e168424140138032167c20380cd0a7603240f9802109a200443b8832f0d46044c3f7866b004e004ca0f84cd07d616c43c38295043100662cf8407019a14ec008832f015e07cc01093610ee2144436180ed014a054c00c8885046a13a45294019865e0c0c13180188b3f101c0089361093e12944b585658b4e0df2203c4d100224d843b886a30aca127c252872906fa25fc2cf8535080e01742738501018e05c407683eb22aa054a203c0110aca12941dd85e7054a114c410813f0296101a2f3c77106fa25fc0088565094a4d842cf853509a21a8c2f3853b129e1404063817701da0fac181815308a24df22f3c01126c21344065894e8b5321dc08f83b88acb15942d4801126c213449d6894e8b5316a405080ec8b53159414284d100224d843b889350b5224342ca833f0e160d4c17784e9010516a6268801126c20a944a745a3803a005c06f456589a200443b8832f0d4605843f98501018e032c076851b02a6029439e85a30b520c0c0b885650d8e084c35d80f5053e0bb42f1c131054515963b8832f0d461ae410c8565052a133432d80f50cfe17361488aff05450a5626183eb01fa0a547cf45a982c2004444280f7107d168e18288e922a91656008870b00fd1516008870b0a390f8630f83e10775149e0e3854487070e0c5bc44f98776169c30f441f883e0eea274c4e90c8609ca274c5a30c861bda271cbf5020a285226cc3d70b4d135659d81031429120e23e837c88b728540c48b8488af10c422d439787760e5c3ee8820888b1dc42718414885b0624503438987120eea212cf79029638f21cfd2bb0edd0b26164839e87eb1c3416a438389262dda1b4c93113250b269788d27230507ee2168686819f4f0c71883b5214501be196870706d1011603783ba80434c3404a8a39069a1ecc01083f512520e0c0fd80cf088a129c4468631008a241c2e686110c92202c0d684990c6d033e06780eb03f60b64986809507ea0e0c09e8021019e450451c8929069a453425e84bb0f66046c4368c1d122a241c63a86e50c8e1a1c12086630366109419184dd0591109650989d909d228220fdd30d07ea0e0c1a6835f05fa07ea1fad30d03290f8e623837d87ba0df41dd437b86f60eea1efc5e50ca50eee1dd8ae116cd0eee4bc83bb26be2ecc475870d06864c2c3e589bb1182152c4f88bb5172e2aac26f8b2506322e921d6c4ff07590eee56e935e875b1c1439143a3896650f21cbcb0307820f347bf433b86763e1c1d48f7e86770ecc1df8f7c80c73b747e781871fa5011615f8063008a4912190c76b12750c76320912c808b0c740229249057e018c82385910b1e162c1d683210a0a049c24184b3067634cc4d3841506da03b400889a9014a029c9de433b8a0a145c54e818913dd0c8609980f9090613f4475431d808a0afc18e88990a0a487c3bd9224863b0afc03180450eda03e4099877b004201f2022d2ab24920afc0d9811b05b20c8419d83df063a01141cb8aad158226cc27485e3002225da1cbc045063a492419d83df06420afc031839702c22b7428e91fb096e0e8c207834306ba04e415a919927890e8e28086250f150e5e924833b07be0c849af4045863a492419d83df064223ac9af8add0a3201121c6c0631ae2464436e93a2863b0afc924833b07be0c840d9811b11d60c7428e434f869e4e5a18ec2d906390cee92482bf07b218c2190d249057e0e9c31883ac863b1b945d988eb17522d2c38084e9176d0bee32090d084fb09f44888a388593221c0c586b3154d0ade383862684f72cc413d8b2f16622754082815d167e0adc35786e50592135434f87470a3a05f4421849113762cac54a83e3012e05a439989d10f1e104c2518b24856f275419e82b705922cfc59884d50e8e12444dd8b2b152a0c7448e89d50fc2041404b939c85930bec1648842856f0adc4ea42fb96761d1c56b8964859305f44ea42b7831221a213dc86904f619a4132427b83122752132c1891435034e59d8c0b0cd22fd2048c8f10d4a0d3c069891f03e60eec132832b084a024429382338a760b220fdc341126d06560ca833a831f))) (q (q (ReplayFast.packedGroup 6 0x10cc31a441f883e26622e5c95304aa266226dc3cb077a382c0e38e1e82d3172c0a18ab482b70f2c1d883bd1c85025e04b87db13320c8c0be84150e1a260426d894712d20d0c4dd854b109a259408186b102d2134c39985cf1325025e04b817d128d025e20a87db13321c3420283231302136c280920913764f3403f811b12a6264c16c809712ca1ac408188a902d2125c022815b0e691f6e4c0841713151f46562825f10bd1d2e51d802114451a3e1238a7a89ef008427b427d8042143a0c5c18b032a09f420a418b882a065401092d50a1e081c424874b0fa21a3c08187e503160c8c49e87e90fb632ac563474b8042143c37293250e95212604a8a390042143c468874b848e1d2a3f2c4dd078e1ccc3f2893d0315178638385e082e70d241988173107e031c09280d1120517862f084b51811211e20889cf2545120e3e780ea811f023c2414841882e2662283c6a50a0e133241bc1551c7214cc0a28fd490632bec55a482d9c62052c7b8482985e61eea410c9c1033e2a62338c67104b2266240ac815077a0ec486e4815a1ce0ea488048119e460524771480b9fd605248804809902a43b2401c64d0d2628e23fcc7f9077e0ea488347f9a1da0ecc86e46cd82fa26fa200c4e10d9a023404284008f0f103c8a081790f0e1c4223bc477073915ee2bd85730af24202281c18914050eee42e80d31f390e961d283a9076a39221d2d0dd0782395a0f1c091065650d407680e903c601540fa83a510d6037a1d2c32b286a078c0fa80ed01d20154130834b19122634048936f09fe086c3fc923f0e7a140c38e83a500e6236c424897d08b60eec3fdc421075218c23fcc32b286a078c0fa80ed01d2015404880de8fdf294408e8b408fbb038478647cf8ca210441be47c9961a0bca3e1c3f321f91eee3dd83c1077e38da3ddce31079a429a3dac3c11fbd1ece0a28ffa8f5f3fb47fa846120111e9e7db8dfb03963f123c8c7910f330ea41da8e508f23397c1e090e28f1f0f04735477b8ef62e2a2e4cbcf17d6172455d408f811e133221ec43d21be0ed4726443d878210f23c0c4e5022621a47bc477b96da17245524775a50e0df23b9cc1d111a02d236fc189143903962808349245203940bb45c79cfa05140a590091f4a47648d345c58836107c5b443b7876e26fc2e389248a132e2c28485c51545070e0e1814b027e37f22e2c5c50f6a2f3a2ddc5bb0dbd1dc6599810513ad1dbe3b790eb078239a23b7c3bd079639423b5c2f92355167e2cf8b6c8ec729d40be818313c51d86493818912e1112622480de8e8f160c4b74741a00a169226ac3e1254a135222cc0e108b11cee0a6814f027e3f4238ac3e7137111b6549846d074914e627380ea848714e4121431d8c760c72387c2f924d51bee204840b1e151bde31d802c8de715d42048633084d1bae29e8fad186d1b861a381f31a3d0bd637082f508ca11a478c42f585ea3b7a370cf1d1e4e118c77346dda6460c9c18288a28c03393c1d48e5c887b0ea472d4199833218021b5c36b0c1610f2213c38f23ba109a366c0db01b2017490446cba3ba0e9a363d30f0e5203aa35dc3bb0d75183651b817d139908a63068229044a3f1a306cedb044e3b922e0c5c10c1a42cc23490c88c1b118c30646c384c20caca1a81f311e24a641a38023042d1b063608ff7028a399a360c1570292380a35dc0451cd91ade209898087ff313c7d683fe8d673024396917683e307c43a546b1933a260449d898f0632254a357ca7902fa283215bc4a3056d1aae2e4874a8d4f0c8c53046178cb2185a343c49b16ed19fe1dd8bf88b7716ec37046779efe059c759467589da1ac2339c67321b119c638a89568cb7184c9994631a0fe071c82045979022214a26ac63707920ef4210d07b038e40e21d3c3a7084110a61d38428884f0e9c2134381874e0e021c7c3a7071d0eee2cb83ba87870f0c1dd441b88360eea209c41307750f061e083ba877f0efc1dd43cb87960eea24bc49707750ed61da83ba87670ecc1dd43b187620eea1d4c3a907750f3e1e783ba879b0f341dd43c987920eea268c4d509a10c3e320830e8bd30cac43344d7928217a2188c3130621046608c82de836f15f40db431b877e1eba13cc31b04f100b601684d68c5f299c04a46278c8a1cea30fc53d0ced0046908801080df01bc16f461195ae0252300c78105bd17fe4a180948bcf261400845d7915e00422e6c44528450e4e35386b6836f014c1c981b68b3f2f543758bd28a774c3ca1b83e089f312944d3918489d7113493a43bd877a0eea274c2850b46044224dc49b077513565718ff308d24472268cfe921fe1194886432f865e2662241c8f30999019e2c8806709fa460a22cc533106111461be91210ca10cee4b982e512c90cbe27588df0c02258210fc05708b103ce02b8cc3246a04d2071c08907d6023407140cf819e055c0a48dfe819f3fd40a28e6480270044079801309a2087c06784a506750a6e0a9836d01d103ce00880130e1616549d687970535004e009877100220cbc07987f30e160a945178595275a14749cc836709760c0c182833f0952085c09b807102a6223c07e40f381e6033e008877123f6033a226c00f002e01ea079c32f09a20044351936100264ec410f80f309460cee1dd8ae50312266a079c4a900e60f5c14a864101ba253c280833b061e) (ReplayFast.packedGroup 6 0x1c0400f449989fe007a23dc501003d10ce386801e88471c2c00f441f8e0a007a20ec51d003d105628d801e8807145c00f43c78a2a007a1c9c513003d0e46270801e86df17145e7841316e10d3e27d80130179038e2d880e2866f16f404c81a70f8200e49b8826100450cd63fe841101d50c8e48c82f3061d0bee57f82f10c860bea18ac34f003d04a600f812908650bde2048575071d0b8601388e103fe503a16fd177003d0abe00f84e10afe08848a1861c855b007c270857f0c310aa600f80ed07ae4c6a13ec717003d09e67f781871dcd09a6608868516c5097e9d8801e84bb007c01d853301e203cc90d91be840f053c0a58e6284033d6c0ee8de883f711ec13d41f58d521a8c77041f1803e0014372865483df007c27e858f0b2212320f6c993126224fc7ec41b5883e26020cfc81b003d061636a86d30805007e00f8184832b30ec075418b864a0a7a0aec5b3047d04f640b81e71189048e18392c31a19046e3968c470ca5042e70981d12035040e514864e818327140914095982623dc65a401f882a025451c818b032a0d0c3f28415003e07d40c5813d040e1374191815d0d3e00840608ac50fa2217c54589e7033e040c19b82790e9e1d4c3ad871f04020f1a060c18b159e042c0da801f03ea0b84060825f048e2a42060c1950182238c08d81f5027a081c191815d0d3e0aa43ab81f105ed030620a8195012a28e40c580c10d06142c38188b6818307bc0f6810b0182105401083350a1d07be00f826883db046c91f801f03ea042c0f6824715222a3c55881ef1381042e20a81f50316008408540c1882a07d40c580210182042e5628247152d030608580c083eb007c3f481948217042c0f687590fd6007c0c58415032a13dc1a1809514721fa446e890705de1b943819011127a20820f6c27d0829042e20a80211421030600f818b082a008415782ad036a1f4200fc415032a34ac04a8a390a9a062c27b8343122605840fd80c1061607d40f687090536108c34c850b003e042c3fa869d04ba0a0e70c81c71c5909760b081fb082a06546958343012a28e448980c1061607b4384829b031615340fa84230d32007c08587f50a1613dc03d83d701c216742cd80810726071c24e84992115042e38480ed1202086c03d82910b3609ac1c9401f882a025451c81950a9a062c0fd80c103ea07b438484230a161a6469584f70686081c0b0801f0fea0a3c13a401f803e105404a8a39032a15340c581fb018207d40f687090846142c34c8913053613dc12e8636803f07ec06081f5032a10540f687090846244c14d84a7021610540ca81ed012a28e448981fb018207d43848423059215340c5850b0d3234ac27b834302c20df414187f501c2007c0404283831610540ca84f7040e09d613a81671d42074c76442759f32074c7b741ed81820c4c18581fb032a0d0c20a854b012a28e4192818b09ee244c0b0864b0bca083447480ed03da208c03984d5095612b4282844a83db105404a8a39018207ec10680ed041606541a1854b0c8e192c0fa854d031613dc489829b084601ec34c850b04ba18dc1e981ec84bb053c24c810b0a4e3d820f6c3d90b26129c24e8274818307ec0ca8343082a152c6958325031613dc04a8a39122605840f688ef042e192c05280a1018219720fdc195068610542a58325031613dc04a8a39122600840b082df03f603b40758243018e09743258fb90cba0a0c053884706f9097620a8095147207ec07580c71006062c0ca84f7048603b42a683250686244c0b0825d0cba029c34782830d32142c024869d07de393a141c18b082a065427b81fb10060584695824306860a0407680eb018e244c192865d014e0a0c707816b0d561a3c20984a1082a062c0ca84f703f60d0c0b08325048603b407580c712261974053868f0126152c372813d040e137418a83c7020a107218ac13d0e721f8c1c84283829e055c422425d882a025451c81fb01d6065419280210686058407686eb0126200c2a586e5031613dc09e820709ba0b7c1858bfd1ada14b429a864d0b4a09741b7829f0cc619e431084a10fc2383c38f814f078d09760c58195064a1054010834302c2025451c81fb01da1bac2a680eb17fa14d434b8d6d100613dc0b586ab1226142c164869d1cfa102472e41fb832a0d0c20a83250316244c010816103f6038401a862d265e34cc60e8773096212fc32e81fd1f72450a0fdc16b082a065435583430a9634ac04a8a39064a062c27b891302c203a4063884904ba192c060865d062a0a04039828309aa104c25584ad03f61a3a060c54301821fda355c4150e96091c547425d9092105404a8a3901d2031c0ca83430a961b94192818b09ee244c103816b027a058455486ab119e1f643aa868f100e197418a807304ba0e7c40a84ab11c6104c08d874b109629aa403c807038e34e2355c68f0d5604f2424c415012a28e407480c7032a15340c5802117fa35b429e852d0a6a16cc32685a50d2e0ff403984230a160124347882b87de0fcc75c468f882a00843478a42900710540ca8d2b068600840b081ed100603a40768bfd0a5a489a401c41500421cb46238fb110051fa60c5834305de457a3f2c703120d1f6e45d821682df05bc53e473581ba03244d8473380c2467a365c15710551ac628f91ef07890e3e365838e8b9f023404291768867)) (q (ReplayFast.packedGroup 6 0x15920dac46b036a05d4230846b0896108c05e94290b4e17d427680af00725104124c2490ff513b6235817508c20d3c3fe942906f9112e225846b02ea1184a298564889711ac2d3846b02ea11841c986e5000a13b424f8151111a06d42de8099006e00e4255834f00424944203844b08b60c8c13089891f5e208a276c5bd01320034254875108f111ae0ba8461072616f437280050c96026435e846b08f20df420391d1001a1d42235c6bd0b7a0264250849d0c9610cc0ba846109560e4c372800506fa205c23584ed104a03e420384cc904b03cc1b6892e89db12a441085bd013200140a8888d0072101c010844b131220940c48b8b09da233a412c9bf04a627a2235c37d08d62086981886d006e0492235c37d00ae16f404c8005121a101c23584cd024a4692235c37d00722082092c349024a11aa410c37d02a200d41798919004220840c4824d139920864f482491ee9205e21983208d7b05d4a29846082eb05d421986bd16da05d421986bd08262dca3f1c7e3077e0ea488547e3a1be0ecc87846bd8312280c20989f88d731b1c1be46b19fb60ecc7ef445788662572217cdf5077e37ea1cece6f077e39321b7c14b027e3802124c3b3077e077c81a41758b4e05d41ce807d06f905d61ce846109560e4c37280050ffa0df4203842f10f2127c6a28461085e0e4c25586e5000a101c43c87fd073a0df412480e902ea205c21185f502a6084c02c87fb07660efc7ed813f1ef909263fe839d08c20df402a8393085e12ac3728005080e21e422b802701c21f8c40b836f004248fc0c487110026092222bc7fd073a0df402a800d00f510be23084070b7a026425586e5000a20bc21744078112101c3a8442f8ffa0e74230837d069e12ac1c9842f0bea097c21186b90d7a465c22b841b92ce106c529445789fa05dc18183490d320384254845706da00e441183230f922bfc5e7845515ed10be009842f0a9a48fc388442f902e10bc3fe839d08c212ac1c986e5000a02bc1be84a90d6203a4142807a8d6316f404c808924ce054a217c7fd073a11841be85bd01320d3c25583930dca001400a80170016015402c87510ea603a425484cd085e50ac40b841f0d62465c34a87d10cfe0ee440dd109075243ba3e8c72910ee1634898910908d23ff2394c17d023e08a44e3841b13950e763e8846109560e4c37280050e52208440d839c90431b940028461072612ac394849f1042005402d87511e6a47648e44821a33a206e05e842312b91ca60b084fd02ee0184394834d25663cd2231c63321dd11862308433084602f42d3846307420f82231c4610866169c1fd446188c2169c231867380fa0f82230c46300fa1182231c4630c96128423083fb00b614ec39e896f0d8e464c97e8d59095a121c33986d192ce104c4ca4673824e4f346a2829b05e200e43684463869e1ff44b783fa88c3192c1f0441989864b6420c871086e719cc1b9846108c63f8a1b9c3731fb5205e5808994902b1a7440e8e188ffb192c2d345cf892e012a03bc4ad094e01da1fdc7fd0b9d0f1e1c883fd07f6192c25e83c68d0f126c216868682b7056c406c80d1c8a0ea472947a1a36e1e84075453b89ee14ea409cfc908c6420a406c3b507824362403c0c91e59200e320863b223105a610d81688ffb0f241d883bd21b51fce1de83c921da0fcc75947ed88524bec8a8456d83ba071c102856d1c3d042e08581dd038e389a26dc4db1c1d1fae20d899882cb0e440b291588fd322443368445078d1f962b091788913122482347e38a9a02c414247e1912a47c20bfca2502fe1f6612989be865b004c1968da48fa30d3c4b745cf8b9e43641d990e48b9f0ea41df90fe882f2bf420b8af0803f173c00f47cb915a007a072c0e5003d1006200801e8f0f1e1c00f47c5a2ea007a0f1c1e3003d05ce0b9801e8f83214400f45e18bc2007a359c6b3003d0dae1b5801e856f0adc00f46358c6a007a3c5d2e7003d019e033801e89f313e400f47898fda007a1fac3f5003d1d6e531801e81e703cc00f47599812007a1d6c3ad003d0e8e1d1801e815f02bc00f40b18162007a01fc03f003d1d5e3f9801e8037006c00f4755a732007a3a9ca7f003d1d3e98d801e8e97203400f44b5896a007a3a4c855003d020e041801e8e7b269c00f473995d2007a391cadf003d1c7e3c5801e8e3b20fc00f4717916a007a28cc519003d1c3638e801e8e1720cc00f43398672007a384ca2f003d1c1e43e801e8e0b26ec00f44918922007a381c86f003d133e267801e8e031cf400f46d5a712007a369c8a5003d1aae449801e8d5322a400f469fa256007a347c825003d19f6409801e8cf720e400f4387870e007a32ac789003d18b63a4801e8a4b149400f44c5898a007a310c7cb003d1866391801e8b8b1f1400f45b38caa007a2d8d36f003d1536904801e854b0a9400f4543a75a007a207c40f003d149e99f801e8a3b25d400f451b9182007a28bc987003d14569d2801e8a274a4c00f4511a6c2007a287d229003d142e9cf801e89a7134c00f4505a706007a280c67b003d13fe998801e89fb4c5400f44fba55a007a27bd21b003d138691c801e82f305e400f44dfa3f6007a26ed211003d135633e801e8963300400f44ad89fa007a255c511003d127e24f801e894b129400f44a38946007a253c4df003d1286383801e893b) (q (ReplayFast.packedGroup 6 0x21740f381dd020e145c00982f311ba3d4a08bc63b000501760168003094a045c31d885d00ba17e40698dec822f1294089410790ba17e406986f71f05017628b845a805b03ac076805d0c4a000c25184a5005a041c27d8919028a20b47e6803b021d041e07580ed05e60bbc219833f0c9e12d4381872f0eb2045c0a581d11ec901763128003094a03b4075805d07ea145c21985f90ca612d4953938d0dba1d6408b810702a23932083c2730d5a05446f081070ee105461f787ed12a2376a07fc3ef0fd90176252811305e603b400184a500ba029c48c8ddf105a0fbc4a8405d85e62c3c17980ed01d60214252805d004e08042fc80ff10d205440c1864d10864a9c010938d02790546179815084031784202415181d6128c20884a50bf203fc434815106b23904324837c82a30b9413d40ff884a05346f64003894a044c00180ed01fe08040a8433d8d3e1bbc73d814b1f4108061008003094612941de83bb03860b5429c42018006054421984b50ca603ac36e80850eb202d20a8c003040103fe001803d02a203fc100c2f302a903fe219865301fe08020a8c0a50006128c252833d0776054219ec4a5067a17e400184a304ae3e74069886904a217fc0a8c1510385095e272885d04ae117a19ec51700060bcc48c802981da20dc075400387a60f5c001851700260bcc48c8eef216e42a4865902d0c82061c3f68f0901c22bea001c4a507ae000c1e985f9089601c403984a3067a441c795804d081600a431286430d0e0c72014c02901a6109c32985690af215f424e84330092423417986130c0629c219ec5f9089607a419e80d30ca610cc179860c867b189431f842b0639000e07085f90e2e1e5c87688091d8a00bc2ab83810ece1c943bf842904aa093c00185ff06791e5e0f481d30f2e190406947978c9a194c397843305e641ba38bd12921f23b3c34dc64106351a1e215844b0bf2108c17989192196183685b81871e11112e8889129030e3cca215c42b0846004c1798eef14e110ae331878701a6210c21581370c821f7a215c0d30d260964434841f004a478490281af0102077c0e3908c877b129407680eb077a044c0aa842b03d6112a1ddc5170bf2131430883ba88971ecc299814b1f2510ae07580ed254e0bbc012938d02150ef628b85f91cee034c20f86410c6639ac97a8e74874b2fe45fa8c0b181a10ac0d8869b16764b545b040ff81fe055407f81c32492042a0c0cc4707f902e605c83a482af055c7c840b98172112c30640b98c1a160c73c82a101720ef496f84fd01d60f046fe81811ce90ef61e08dd4817350dc26984ad0c1a10541c883c10c1a0ef473192211bfa02e46ea912106f7193c2d340b9817205b427e8a7506f618ae07589808c1b18ac8768e790c1918ae1e68e488c1b3f840a28e488c0318041d983bf1ef918067c383a91efd0fee1fd83bf076643822e7cfa9027e4032235c4ab06510fee88683a921e50f2e0a1807c879318041e083b521c10ec672b82051c190e860be8876844b0bcc43082f0836f10240db41b3886610720b4c1c71c19050e0b485a7036605a41f083fb02860ef41e48f1501c2448420e874f08c600143f98bce82870f840d98169044a038420e874f0285089679083bf1e25050e0028803028506ce23583fb07421b1c25683cb036602e423583fb0b1209041d8822502d21b541a7862b162d0e8623589c507420fea0a1c143179d0ec605c80eb077a0ec42e7860d1dda05243d88fda8c1b173c01b83c9077a0fec3068149094e46fc7ef45cf87920ef4235814f1efd0f2e05c85cf0d0e0f2c1de83c9076241ec776907687970ef41e58e1e8d0f03ac52b93348b9f173c34383bf0e2e464c84347178172173c77680ea8d0f173c8c990788b9f0fec235c1690b4d0e7e1cf92bb08d6194229dc391230a22f4078802682d3173c20e864b08661a1c253853b09ee137c0ad8aeb092e05a2343c41d0c9610cc34381690e8e20322e7c3fb0b9e183620184ad0d8d173e20e83e107f6016c1c88005073d05a639c8759083a10cc39e86491dda173c0b4935b01d1173e01a80e1089a48943a9863512ce173c575424b84962a922b2c14f1f2911d623a80f901e513b60c1845382fa27a2202c00f003a004c05a43898352060c43b4329883a129426987170aca10142a1833f0d320a94229879708c213b436386af0f8e1834116832907122d5c5f7432986523d0a202c4d3083a129423086af09a610742528461080a29bc202817d14051836269841d094a11842b284ed0d8e3fbc20e84a50752134c20e84a508c215942768fe2880b134c20e84a508c2159427687170d8e0e24202811f02fa0b5440b833f06ca0c9c4df82470c19205e34c822d1fdd101620e84a50712134c230856509da1c5c3638a85080a05bc40b86990f8e29243428fee902f159416a841d094a134c2308a37067e1c0c1238a2c880b134c20e84a508c2159427686c71fe21f1c0a2813f080a397c2758f8c8acb134c20e84a50aca1184493478f87523f923a8ca6902fa27f235ecaeb0712259a2b2c461030606244d744ed85aa139c10f80ea88c311ec20e8415094e12a2225c3bf0f1d06d648c882882eb003c4f540058dca00142de8461072612ac0ba846b036a112c1a787fd013250a41be840708f3133423c80f91049112e0ba846128a606d40ba91d108d6) (ReplayFast.packedGroup 6 0x6244b98057093e4f742a68757094a01f44cf899d012e12442d3877482eb11ec20a405782ea127c252832905ce015c07580e9006a01ec054805902fe44ec04081930866169c10f419381d603a401a913b01021134079875300f6016420d8647048207220bfc175094a015c074849f01520b9c0bf80e901d600d422680f30ea601ec02c832903264b7c62382410102072657586bd144a071c08f8fc28327129c07480eb006a1134079875302fe106c289807b00b2089c16981c907f6184c91382d082ff03a40758035089a03cc3a9807b00b20ca420f803f086603742d3869302fe064c2d4881a82ff08a458587291469015e0ba805709960aac04c405782ea1294173832900ae108c01f84330b4e09940768a89006e00e4554828505be4c742a6834307ca36d48af811592fa092202bc057094a0b9c24f81150b4e09940768a8900aa00dc0bf818904b228520bfc5a70c0204fc0bf83e90d7a04d47f4426581c20df20bfcb85049e18ba08ac175094a0ca4372846b094e144c008811501c201541fe92950b7a179498e8663121a00841008b8b0d4e19d208ac05702ea240c06580cd05ce12940ba80ed0152029c2538513093e0df432d83c902fe0c7a02bc2e7065212940f8817508d6127c2538439001e11342188a89099a02a41f183f706fa169c21985130cb60f2418f8057078209941378114863f113c267892685cf129424f86c685cb03ac171c0e900b649b20c9c67f023e16320bac4a5093e1b1c252832902ea10cc2d3841f000a127c3fc819325aa1a641fd82058c7611520c9c1750326129419484330b4e0df401a807b002a02d41938059089a127c07080f3081e00fc20f80050a2e13ac300814d027e0544177835b040a06bc90286130d2608a43e88b0a840b0df4040821906160b5c2fe87cd0fc61a4c9054175894a05d41029225089a1d4c36842d385e624640a842d1843e02020e4c6830392249a102c4a5093e1b1c2528329000a02e40ba8193093e129c1be85a70a26196c1e48205013a0bc42678995124e0fbc02b420595fe133c5834175832612941948005093e10e40058175006a00ec01e8397017208143d0814b029a04fc04e82f304de09946fa8e0b249215b2132c0b907520fbc1d885bf1c190816252849f0d71064e2528329000a127c07680e91512015401c8175040a0b4413282d30d8e064a169c0050a2e10cc0038611179e104c2e44265894a096c13242d18652001436387f884cb3a5c1df8e90840b1294194800501da03a402a8a8902ea00e424f85a70f4210cc0c9820504b63a441d48e9284b70fcc4414205a0760ea4821419381da0ca400280e900aa05d40c9820304b5064e0c9820504b72ad44df841303122a7a113c2f115fe054210fc1df0ff5064e75a83a91d7d0646328825b0c9d05a61268253151905460a883a9077e42d2095c00d002a007403d8902822b0b8c1a982f30b4e18940b4883d022a129c24f83290a261e8432592df0942196c0c883a905a204aa0c8c057215d04ae85190bd2172409c85d90b70ae606442ac865707de08143bb411586a60bcc1718169107a12a43628eed022a16942c2812b075241a40e39026825740940e39066822b20f4171835305e604ac08a812d0b4e12b400882e306a60bcc0c1c3530312060c3b1884325fe2692095c55b089a01ec495803502be04aa0b4c09d0f42160c24f85a50ab601e202bc5a70d060d4c25487a10652192c96f819300ae0bcc0b4868303920084198807b02ea08060c484948393087c126825303922b5403d8175025507260c48183134505a61a982f306524b7c2d387a101d60724129820102d2161402f81c10b4a293c095420186a607447218e4b081206244ad41c981d6032c4388547036f06243ec405789520ca496f85a70c960d4c1aa8056834311042c2874080af1e8404e90a300ae1614a2080210d79015e85590a90f42428c204809d089a0b4c47c906700ae20947de822711ce00d40e48aec83270d4c1788aff013a16642268cc306aa3f3485190ab20ce09341538469036d05a670f83b520ed054685383b32145042622284a10d7d03be0f381db1c15030e06186851636008454240c395b200845244079800602e425480c301de4f3403c87910eaa11142fc843d0d5a042442140ef8006030c03c82ef00fe04c404e40798186000c2d380790c9d030e00180eb01de000c07592df0172054406183a9076a392c2d684090aea05a470581910aaa169c36284a1086610f443481db038e09347188e1f063e30fc32b83c882d34a9c07640c381da030c72181dd254e40d2061c0ed25be02e42a983c107de39642d384a10bf210f40b480c3076238340c980330f6e1ee48d1871b070a0684334871323c62b320b4c5851c424a9c0b441518006054431d80b882a318ec00181510ff24af434941518c4a000c2d341178c860c7202ec4a90007000c31d802d07ae0f4c25184a500ba194c37284a1086617e41798919022e09ec85690cf21760c6c0c387dd1d55045e0a88117085a2dda0a8ca0d03122de208bc1b104ca2e2a02ecb3b05ce1294016845b0a2e034c2fc8071000601741778107179e044c42e83ef1f05041e012833f07220ff48f187592286230c1b1861907fe132c2648267121d017685680ff07de40c45e791e311b900b6252811300ba00b400184a5022e))))) (q (q (q (ReplayFast.packedGroup 6 0x4964099415f82be20c2170c50903120eda166c145027e37ba15bce0302963d32126c0b5285646a2105c4330e96120a0dfc81d1c21060e48682f308f6135426e8183067606fa0c1c47b09ba13542fc818305e604ec0768073004203a448c8113018e1e043de81890d3208b47bd824d13921bb44e1418385e6128c15b84f70e7a18140898183279a04c40df807300e203a406382e0830713dc08982b70bf20bcc48c81830f01066e6ac8c430d2904ee1a2813b05e6066c105867d02760d1424e84990d520b342888948859b036c48c85f9113a0f8a0cdc49d09321aa409d8345033616741b582f30226082c166841c8793103478242cd89460f5c09b85e283370b3433e849d03360d1409d86510c1e128c19a837d258651041798306859b1274328860f093204ec1a2819b0cfa0e8c60b83e10f8222cc96182ed060d082e09d83450336127424c867d016e19ec1a886450e3a33e4a0a93f9024504ee0cd849d09321aa428284a307f202dc33d8351027611b432287e504160dac2b1837d059a0a74161871c859b0d4401b91bf0e39082e105849d03360fe433d80b70c1614142518c2f0791082e24e84990d52066c1fc813b0cf61f9428284a306a205841a2867d06560b342dd8fb904160bc42f443f9868a24321f4c359124d0f26285825f0bed0e5e3e38782868b127432a841d094612c42d887930336126430c9203185e199427d82c10ac61aa41a2854b0fca1914151c0c10b2d066e24e849907d216741b5890903360fa41e488190a09066e24e849907d216741b58aff05e21aa433e819b116e13a42d18d3b0a0a0f5c151419b893a193c1f4859b072e12642ce836b0cfa1a2436c819b111a1c74142419b87d2166c1e48397093a193c36c859d0a7a066c30b84990d5219f42828003282246fc38e84e887930fa424e84990b3a0dac1fc80b70cf6182c29483c887f3257424e849907d216741b5890887d3127432943e390c63c321e4d23f183a1b4a1dec281022508168268205079e1e9a1ddc4330ca10ee6362806f0fad0ec62198652874322740e64397893a194c327859d11ad0e1635b898a833306643e2437f930221044c54355843e04fc3004353877e387a18fce51079a43d2182c1470f750b9e1bf8b59023a29da148c82b009109ee1df9000843f087c35842698afe4932114c349024a05da110c78f1fe1087e1df83a91fd108661a18136842735e407642059bf237d41e18dfa83ef4d0405e93cb054904a602593dc812f025c4cf404b802a0c9c2d880af01d603a401a80a1009600042af872d254e0824094841d07ae13642d28535020504a696a8eed086649cc97a85a70b420f5c03891810e7a09f432e813706b602360c589b08097005407580e90152028401a80af002616c4193808d03ee084c21985a7040a136403880d104324fc4185812904ba012c93e83870225012e0758eed0e7a18d496a8cd90316087c0258229082e2c2a025c14900961d4210fc7c70f5d062e43b8633252d04a626c873d0f1604a48a3818a8253136439e878b1dda49f417781290102030406481c72135084e20e832906ca0f5c03d87d723b20cfca0482ee840b156c219826483ef0c9c27d835f12da156c13240c18d0209ea045cdff02963d2200ac015010a022c06f80610082036c07085b1126a131c14281f725aa0814060855b0442084c9a085a5036610cc251801b09d2087c34c84d704d21bcc3744269845a1b242e1421f936a37fc082c13f1bd50306102808b01b600541428085098e24d407080df00c207dc96a80a9002616c42d183270f52087c0d984fb08660d9410e801b020625b42fd88cd09d214b414881c30b4a128c0608a7509ae04142e786ad150504161168a79020a1f1c66a82688183135c0be822d0b9e1ab45078a1f0182277210fd2f50b4e168410f852f0a5a0fac15583da840b022c06d8015050a0214263893501c2037c03081f725aa02a400985b10b4614dc29585350b0215fc1f582050f5208742d3821f0556185436080cf074208b2155c01b09560e4c25191d92392337210fc21d065247640e1863b09ae05be94b816e843b10cc32742058152004c1938213069e06cc21983650b36006c18187d723b2062a0fbc0a9064e4a6c0fb82051146087c1a7420583ee160419385b1011a0c2c1828fb905ae1c0c2d380030912042c102821d0772148c70781c71025087683281c7213907de05481f7060a3ee438185a700060f6a0fbc1f700260c9c45185bd0ab602642f7802b09f61e1417741f7864e07dc45185d3268102362bf88ca8117005419380af068206740f991d301164d34958408b83e60d048a2934d11dd005600a80af27ea232444b4015864e036c14289b9118e03b400a808d0116087419c82650ed206ca132c34f0b41035e8a8873f109d017e02f80d68393006c254415193c2450208ac1c904ca48943d8803905560084a298601029a04540a842d189ca0d640d342ab889a33ac3d8922528a600e4300814d02a20afc1244277803609dc1784265a37207220bfc17f18720efc616417f879a0f046b94057885e0f343da401b894a015c03e826506fa05fc24f84a50556107c00d42ab894a015c0bf83f912b909960bf84a5094e144c2d3421f89f610cc41341c9a8a60df20c9c47b0a9a05dc1a482f115fe1bfa04bc93b012e26720bfc0571276) (ReplayFast.packedGroup 6 0x156c06d40ab808a02ac2c185d907a2036a055c0a90156016c30440db91861b52055c0a9004e01141c883e10036128c95580db228602b409d85110156162401586230ace293c2fc40ab83ae02a405583bb12ba133c17840db81521794056c2f51331009e022812f01b602b4295839507321cc40b285bd0e5a026416f84c307ce009c1f0803900ea489c06892c30e16098c07e8481034b0aec09b40278a560e541cc81650e5a1cc42c8858902120f4c01381ab03460a941dd8d8c834703b4129418d81da172a013c72d05be0f9c26185bd0132063417982f10346120415d9321004d06369c2833301b21ffc207889c82cb1cc41fe8759114200f40c683e7035e06b4013827f0fea03f415d821905e102b60228109025e036c00083910056158c1fe88c30eb21c84265840307a6128c8c192a302ca4aac05687f1078a248a056c563015a0ff20b2c045072204bc06d81090056158c1fe88c30806128c951918307a60594056c0eb015905962b183fd021202a40d282f3039a1874349899882130e44084412f8722160c2af802b02130f948a1872d05bd036e02280db07a6128c9558d0c81b71ce43594045a326042402294271a1a04bc02294270212036c01e80ed00164aec1dd816527ea1534a29835282cb4aec2588a5b0409036e0978045284e04248c98165039616c406d83c5039a0374102c32f0d7626620e6c43307bd036e8c982a100c245b4890852b066606bc06d8401068612020e5c04502ca06b489d852b233a02b41fe4165a84e4e1494f896e825f0114a1380010212464c0978143022a0724256847302ca34340da82f1279a0732097c0450212464c1448d0d008a0a24084812f03920f82097c2f1039604bc4ae41cb808a0a2408483e105e20a248c98991044a08141a480db113a1ffa022c1092326072c1b8899128a60114132807d0c0e0bc4112820506920c62132c47328a626442569193060e0bc41798225279a0c240b281cd85ca05fe15080610891011608481cb06e211cca298991003612b48c9854d02fe1864183835b08660d74211896f03e20b941cd8a3102ca011406f84f3004a0c2c177829f252a205402b881d04ca38420bfc37128a615344c886550212072c8c9839100fa04040bf8f350e66073444e834106de25540cb83b086e304241a9436fa3262554120823d22ca03121a9c1430ce50c6606d83a0840b0d1c11241cba3264c3c9a892870392050c4c98205209a072c23283c3079e393a084c5830b4a157c3a391a10b0639e477694372326136c00d872b244626442d3855b06ae0424431875b027a0bc41128ad512da2522129c95304a625ca17ac81d0c8216e2166c16300120d8c29040d581aa15440f587f6856f50bc15b8e0903d640aa15bc1dd03be38da15ac2a506ae0ad406941f783ee4d049c289bc856b03043088862854f03041b786b484d30b3415b4265828a0d4c2c682a702fa276a059c0b305aa00640e0415b87b6056a016c02d0c862f3a016c237043a0494016820b130100b610e823704ca1c1437283430a964aa423d86a9022625440928625005a37843f68dda805b0874372826508f61aa411b83430a9617e4092807f0a9a492438292a906ae16742cd851b096610742a0874b19f20ad4330802b0b5648843128981085200b43be86270d3a195c2bd8bd311a62f14333875c848b09e47ff4125843a091411b86e5130206cc194807309460f5c1dd85fb178a2f545e5826506e211ec2a6812516a1066e34c8835033509964fc817d14c908761328245046e1b944c081b306520874254896f07360e7a132c245046e1b941c281b307ea0ca42548755095a12cc10e86f90776045468d421d843a189c0c89325009508761fa821d020615fc2334245846e1b9409d81590d6e04ec0d984fb065212a49478905259508de2cf82370dca04ec4ca870708c108de5e786f516d907862b08616839741343d384651ce2424c0e5905c82ef227417a412182422d4a0acc50316e60564501817d131629bc2eb87e7065218849928bed064a2f645de8abd06322cba0acc4330a062dca03bc1490e763d0403b8269048a26041db874507e23a2203bc269048a1b2ca24807700e21cf40ac84ad0d56121477684b709720e5439d81491e823f347e981130c820c6c744865f046e05da0acc2690d9651240f08265092617048db815914ea047c7e992ab02ef074c7df41598d96512413481e104ca124c122847b09fa05dc91f80e1069205240ac8e891f9a0fc4579426584d21abc2a68a0d03120e0a0f0c6cb289201dc03982690e7605247a082651a8a0074357847b03c21ef434c426582921074134824509260e1c7e68bc507de3f542ad864b04c90e1e2ea807684d301dc13484d50932129c26f8245070e253c01f8734870f13ec4864269894e137c9ee424580ee1e2420e86cb28921b5425e83e3072212ec3c68c7527b20fe48de847b1b2213e41c3849902923f3413483ed13321fb42f28245010109a632086331fa609a47eb43f9a37a31d43c483ed06720384396808102923f343f686250c6645ac7eb43e380ee1e2436a847b0d5e1b5423d849314ea05f45034077892e1b2ca2483e3028601dc24d898e87c7050c4c943b782923f320accfd902b23fda03bc49f00ed0dae1eb86d4843712a40a1415f8436057a1a2d06903a238ca19dd42b243e)) (q (ReplayFast.packedGroup 6 0x144c26f817307ae304c17888d1060e042491391f70a564832032c4a507b101669ee801f00b222ec04d405980b20234032806f003e243431283ed077610cc8f081cd08e2489c055808080cb0164046802700ea0f649ee8059011a01d400f802707da035c3ca80db256a026c45d80a901ce1a4c39680650101036e00f80da81af007c06b80db813601640468071059a007c00d807507220fb445d80a906c610542d984b50976230c3598fb90102036c0558a5300fe1db40de82b905660ef407e40e781ce091c3668a2a81cf28d40be89ca81b7095412789bf02fa288206bc059011a01d400f802707da026c45d80a9121a0eb421180dd014e1cb44de8081288202ac032c10122a21d9c3bf8065074d029e001869325aa115417381370489026e38a82de811b07241e540758b4e0f5c3a7807507ae007c02c8027072222ec201873d083a12fc26088c324e61cb47dc8081013601c405480a306c64fc40468137260614ec07b830d01ae0b3c053833f15d5035e3a682bb091626f2053c2cf067e076c3b184931075023600f82af07ae0e442018499011a009c00f805907ae22ec20e8391080601d4939809b0152230c396808107da1d344de842305e609bc575837301ce1fb204dd22d132624bc0bb407587ae036a02cc391095a0164201406f8b3616740b2405980b212b400f802707220f5c03e85a702b22344942841502564b7c4dc803511764cd4032d2db038e1c6477e840d2101018e6a2811506a9017e3498a5280b3016400d84a3089a351408a802706a9016625686d4808b3b2474584691d7900ae31986411ff9007e013802b014e0f6425180d7003e016402f88bb033a01141fe856b0a9a3d8c34685ca80bf029c00f805901ae172c1a081f30a3e0c9c68f860903a901662198638803f035c053802700560f642518391003e230c1fe8035117618242e282b10482019402c85db256a105202cc2f115fe264c2778062803f035c053802b00b2017c03a88bb00aa007c022834d058e01bc17e823f0b96191c31c406f804e00ac05383d900b2035c03a80550fa60c1c45d801f00be0114163845d00361f242b0867900de172a03ac02b00b2017c06b870f0482026c178834704c208f40f9810700ea208c2b082110b95041e053802700560f64251805901360bc4120805f0722019456a92b506ee105204dc05904821c3c06b80a7004e00ac1ec84a3060e47dc39685630fa61b840ea83ab00ca2bfc34c834d03d9017e179812280b3026c06b80590c120b7c25e805f034606ac08382fd075e17742f585ca820f029c013802b07b2035c02c81ab05e6128c30482df099212f44ae817b020e3d8c8c889ff058906ae1a6895c8347016422e87d303460a741ba8561075e14c45a341a385e20d1c15f817b12b9017e06b80590c120b7c25e82b1001a11743e9809b014e009c01583d90036017c397822f046a041c0d182f10376260a0d1c4c9053a15848b7867915fe01bc1878998820f0c8c0c1899881af029c013802b07b2128c0108107026e01c41668ad101a201cc00d83ed052a0eb41a083f509c2068c177826f0cd606ac45083fd0eb203f445d84c9051e0ef404080d704621a4c1738455048906ae013802b014e0f6408384a303460bbc13780af07ea179c010813700e60fb489d89bd196a0e5c99480d781ae02aa0d1c0af07ea179c00d914500ba246c4de8cb4825f2bfc178813714a604bc4b187ee825f19047e940d783be071c12a80d720f5041e012829481cf095406b40ad94a62c1c18740a7804e00ac03e844d028604540e484ad014e222c02c8363252a0ff416f84c3091a07bc95b853f196a0a7401282d2814f01f40a1801b004e00ac08a8249007201ec8ec8354805700ac05380ad01ce09042cc8585068e1d7a073c39111760ff416f84bd06d603563fe8414814f0e442ad88c307fa22ec05380590482035496f841481ab167403885ca814f00d41b5807a805700ac0f980a70ab621eca1f896d27d9029e01580ad101e1e9405340ad84220eac15640a783e645a412082f90fb500ae01c855f021200ac2bf8585048222ec69b8055055201ea033c99904b225ca022c01f2295009e0228067014e035401382df01ce1ce42c883d301da02b2073c04500ce029c06a8027020e1d3c1e984a32546039c05641078f124aaa080c64108c503562c1934107f9029e0338045014e0f441e340a7808a072c03383fd0bca068c16f83d30e71019e013804507da04bc0d58625014e0f4c45d86d50f12020403380ab8fda077c21040a7814e041c0558252814f04bc1f080450356041c0978027056e0bc417982610036128c06a92ab0202029c051839101d60cd4380806125460b6c3e780df0c9a207c25583f7113d06ae083812f0156009c02281d7056e06ac25182f1255602b417a80a3014e1c0452941ab808a009c055812f020e06aa0ebc3d303570e44385841d0daa1e2439c873d00ce230c60b8637137a2bac3c684930ec5041e09780ab008a072c083805b07a618242a286d50f1227ec4614107808a04bc0e580ab004e06ac25192ab03ae081420f842305ea02b4075806125460b6c4de8815020e1152102c4a3255602b405180eb0c420b5449641cb82760eec21985890c721be20d5c12f07c105961c88164825f01142c18391025e059601591430ba21682097c3d101b7) (q (ReplayFast.packedGroup 6 0x1a40448067016e1f2c7028053008e074402e8ff0808f011c03383ed05ed019e033808900da02dc051805507ae0e8c7fc845d0c123d3c3c58e8d087e12ba05bc06d00fa019a051cee907aa3fc4205815906fd022605b80a3011102de800869b1d19028e32090008133102c1c7408984f64004033808912b20262044c0672002153c13d83ed08521df43b2838100623d3c800808901333ba41078ff107a61072044c03501c2015404291df0a4a036203cd1c525f610a2036c41d00ce01b413d8eed044101b61e983d71fe240040c386411dd20c6c0708e8c80cf38141e086f7200e1074251806707a23fc403686f300d34d3480540679c0a40041be92ab03b23f2a02ed2ab1f950166372832900ba016410d82d90dca01fc57f82e900ce166c0348a550042005c19881c1001e01cc09e8547023603b2034c07f08a5019e03f8651124e005c20e833500e60df202ec2d900b2019c372807f0dde243424c821b116e02dc010870d21a614b42d78dbd0452107433c805d00e6084a033c01305b21b9403f81e505d20954552405985b21b9403f8059279a2432031c41302b1016616c86e500fe2bfa029c4ad0946149a01bc2d9007200dc03f811515fe24640d0876b0f55010e2d781e08083196427040338652086a013c9af0366062452a4019808207742b8400b80b2002c013815a8017009c02c800b06f9005e23d82288017002c03781c90eb6002c03781c900360ee40348059004e006496f80430afe200405c85a50a5a10f43c880170d5a0bc417987c10c46293c0db8b8a8033002c03781c9095a05640348059004e00cc00c81970172228400b82f105824924246403380660ed41e081d120ed00ce01980419c1a071c710403388120ea47254017813a014c07781db07523832005c069003601642d384a300c6002c17982f1008201e404c82430066019c2ad9273011221841a48017072203b4075841501460fdc06f85a3055502268f2808908f614e2044c391099a0224076409b8932502a04cc5a700c6002c178924905721c744938259140901e62d380630082002c178805900f2266407982c100324d0436740798b4e018c00582f100821a0c03c84990696339c37182af006606e492481c512b901e64cc92f50b4e018c020800b05e601642e586330ce20cac0f9843b1245018e2d384a300d2016403c837909c21954031809900324d041b486cf133102661b4809880c7169c251807906f2138432a806900b24e140758c3b013211540318d890c86108c13940998d3a0a0a031c05900c501e62d3801b00b223fc152807903ee000a03cc079003623fc152806900b2044c15a92490a9a0a9a03cc06900b204f400c93410c52172a034c55f018a169c8eb86fd0136016404c806907fa01e40058c47049e0ccc9c2895e8133157c06285a723ae1bf404d80590e5a035c076809901ca03ce019867081cb0ccc4cc824f12bd035e39680c50b96016407640c5813601641c8806f017207243258754813716f4013809b0c7601e204dc55f00de072499985a5095a0ff43ac88a10afe00f462383e7091a193c0ff88d108ad01e61fe8c4701522662034c55f0002016404c80b9094601bc1fe86fd23ae49cc9538c4700920824054806906d2201403340698962229a033c02700b20df4020803300160bc433880e523c606040334041899601a43ac403380160bc402c802705e600cc1fe804100420d1c12182610f360df4623806794a6018e31d810a8083016400582f305e20d1c12182610f36172a019c00b05e60bc41a38059048609843cd818d00b2009c0cf815b00160bc41798261068e0df42ad927305ae4794121879b0722311c1fb84cd08f6005e25582730c86294a005c03300820164013800b00ce005c0dd837d0dfa4d04031406780b2009c1be8067269a1bf4031c31700a707740f386f72049005e1a38d0d027a23e411f855f0b020312005c0590016035c019802703ce0d14029809a80170164013819f00c64fbc2ad93f1002e002c079867100f2056a079c1112009035e02c802718d2475c1be403380820164019891903ca035c033858b01e631a406e925123ae061408b40f380b200cc06b80670e5e03ac2e2895c81af079431981db03d2073c70a8e6d0dfa38a2019c059004e0fb471980331c7610243198be8806738cc033872f1ba2102c02681871c6e4d3437e8e391c62382431d803317b5019e68690630279010657f8059004e019c06b80411c660d140f581dd216a1bf481340d780b2009c0cf83db00c64d348eb80030aba157c6349421200a319409e91d9047235d2031c059004e0df2020c0630136014c020830f17d1014e379806d00a63872020d24700821bca04dce3b03d607740e890cd205e1bf48384063881238ec0f581d10df6433461d907080b30e4402c806300fa48b400f8cc70d5603cc27e406380b211ec00f80270722137c04d8063094601cc1eb80d5003a1ef460980d701ee036c17892cb0a2a103c1a184e101ba22ec2c983fd05be176437840db8722137c251807301aa03dc23d882107ae0c1c06d88bb015205e48be891a81b7058407483fd02e2008a06bc6210a9a48fc27e871105e222ec0098743060d0356412875280c7006c22685a700c5026e1c8805909be11ec00f8027092201d422681c9279a04b41b183fd01aa089a03ac4910722) (ReplayFast.packedGroup 6 0x77c016402f883a0f5c02286530ca2189401784a300e6002425a80e905be049439780130bae44ec02e4045805e00b400484b505be18f45e7402f80e6011c017801707d20022017c047083a0bc401680090c7e00bc1f684a300b20d64026847b08b6137409d8045089e2bda026c00906b21074178802d09460f5c02c8137025e2bac04a81d312c63efa023c047005a002420e84a305aa4b542a580e927560d0c09b863f072e074c743831b1f81011e01680090c7e0fb420e84a5008e004c026807f06c21402023c02d001218fc023804d8306116a023c41d005e0fb41eb807f05aa0bbc018833f0276194438189e480870bc400b876110e900c617982ef067e0d942a183270be900be016841d094a0f5c00481170ca6000c3e2805915f60fb4017869b07e600c414784e31f0100c60ef903a805f00bc1c581df1d320a3c2718e82805f3ad41438eb706ce077c748402d883a0f5c018804d005a0ff43298bcf11622022016c04d006200bc20e84a307ae01cc25a80e905be014409d86510e5e00b42eb80132276010c023805d932a0b542a184e7067e0bfc0559328808f00c420e84a509460f5c00486a106b2011a021c5870086066415282f2808f03a449382d50a8613a419f822d08422c241f881c71d2d00b60188051096a0b7c017807300120d64022802d008d011609d841d094601cc004819b0d322e2c00b8760805b107401884b505be002401683d70ca204ec1e984a509460b544f286a105aa03a43829323067e04dc11684e902fa19dc53c83f10089014601884b505be0134017800900a217d402e93250b6205ba02ec2f305e2078c3774051883a1294004844500a20d6404140518026140422d404d8c860022018c0090c8600c201bc5af05aa18b463486190e1217ba018c0e1083a0f5c01b803105aa103c02680510b62039a028c0dd100d013601882d5083a0f5c07080370ca2194c8f0872d1dfe071c77a404785e2005c493403781c2107401784a307ae00c416a840f006e01342058159084e2f7453685690afa15e408f944121260a2c7e2403780620b5420e83d3096a0f5c86d8037008e1cb43ac838b220d011e82086310fda03fca2083ed069e441a01bc41d07a60f5c16a86510ca647843968630806300bc039800905e2005c1f4402f883a0f4c1eb800900b2190c03f90b5005e03841ac8f07081605645b8402f883a0f5c0048059214e01fc32180731d4e0fc401787ed085240ac3be8765096a0e0416f8549046e004c0d64009883a011c02e8037094a128c1eb80730012038412e8825003a014401881871e2d00c602e803700e60f5c25280470012038412e84a3104a0074028856f00d2014c76b8641006201e2034c03700e60f5c252805d008e0024070825d0946209400e805107de061c79b872d00cf077c04040519e623e6c026840b029a1bcc0ac90d122660144029842707da0c74396834f232e414492880b50b62024416840518ad215f48289094801300dc0388009008e129425183d700e612d4074882505be043c033805121ea3b2c7cd83f1029a059c4fa90d1088601a489a8367034d0146074810f01ee014434d8f85029a42c403481d320f901a607c88810fa90146074810f1d0a053475781df1d36008c0b881a4808f017401b83d7008e014403480e1096a0b7c03380b70de604fc0a38ed50132028c75740b7816e12d416f80670d3604fc0a38099216202240ef903c816f12d416f806700a21bcc09f814722663e6c86880a38e5e02240d340678ca60c745e780a307e2019c87a40a39d760fbc76940999f0a3e6c34d8e848113158c3984069808e017401b84a307ae13f403480890146102c0ac82cb02da29b432091368113022404c80a39e62074c78140998816056409082bd02da29b419b831c80d300dc1eb84a300ba011c27e83d3011201c495b806881130224205816d14dd02260a38f0e80d313f4023806911b211a40c38f3c80d301a4575875105aa19542d480dd115501a6328919507ea2baa02ec03707a612941eb80711b32366c871910f0d36190476080e11e3e074c842805d008e13f409f814702da3e3485f8a7d0ca202548ca82b904620ef202ec03707a60f5c88790e30d363b0407081d3210a1904251807304ba11d441291911f1a445c0a690bf11020e3404a8454806f015401b847d006500de1948055095211fc02e83bf0752443c034814d006e46fc7c6405d86520154254847f00ba053401b91bf1f09017602a90e3076643d47de903d00ba49240e3907c80d310741eb805500ba0ea47de9249210a071c825406787fa2f3c18d87c280bb42fc1d490b080ab019c02e805501124484034805d00aa016c02385a7027e4a547c283bf1f35022602e82e300a901a6776865080ab00cc02e804709a6015409f80691f190156269805d008e04fc02a860100d3476494a40558b4e01a402a83a9252a3e12034c1590752102c78b406780fa017602e83cd077e394202ec05d1ce6019c2c1879080cf01743cc8e5f0542017473985a700d2191473f80671bad01b601e80be80d3017403487991cbe394405c83ef00da4484315406d80ba0dec73940698f221dbc1c8806880bb011c02e879107824684a1b84d3028247647c2406988ee1052033c40d02b101761e0831e808f011c7f24053809a0262023c0b701121f2c70286f7200e)))) (q (q (ReplayFast.packedGroup 6 0x1e0457c818903f6435a006c4df000a1aac00780170002000c20387270d321c8c089817511220034009842305da04c412b802995f23dea006c699000a1c8c089861110ba034c22a8fa8800305d423d8161009a00740078263000203b405a80130656003439380290e220d0c69584c522aa32243fa928d271e1ea2014c00d009a003c00e800101da02d4195801702ea10cc014806d05e2327c027402988f605843d484cd01f2013a006c04d001e007400080ed016a0cac00980eb002e098c0ba80050d5611ec0b084c30992038c1f5887311d2023c39b853506860d440b8803325462bfc3888a33005205642048e330dee428a000c04d001e005c00e84df000a1aac1eb8001080e0fac2da8dbd001a19343498b2301c211541488bce8003003c26f847b02c2013c23c800106120384287404f801e005c13180050e4611ec0b0871d0a9a0be418482f1099a507c21a832d18f1000626f80050d56003c00b87270d32008460983d704c605d423d816101e211e4180831300020a7c10b829703ea10cc308804f08aa09d44df404d800a1aac026807301a901360ba804d094200143558047008a008407580ed01960db40a9803d05920df49f880570ef6042a02bc0210401013600286ab008e01140ba8723009a015c388818f247e45040a88139018e0db416e82c30d16034429686790425015e00286ab008e011402684df00421c8c009825f01ba0034063836d05ba034408c80ed111a197c0e180518c76116a026c0050d56011c0ba872308f6058402687110d461734266866f086d013600286ab09be0084391847b02c2063c91f850723ca111c09c404582ea00143558723080e010400980430089011e2a692d5122604e2022c1610e221064283404389be05d400286ab0c8e003406380cb01a2151a020c40709be05d400286ab0e4611ec0b080410942192c3238d59001a031c95180d106f901062fa86a30be6133201cc391000a1aac29c8025026d00de00e89b8806b00340028035069e305a01ac03500260014075802d0d262f3c01b87112282294a01bc693000a03ac009802d0dca107c057840f25ba280450c8a0b142e272c05d89ac806b003407580e9006a245400e808701aa00dc3498a532626039a01bc5f50a8a253a006c0e901d600d4002802d07ae0f4c255800d003a028406a803708661c242fa8038806f03ac006801d01d200d406a890c801b0014075802d09560e4c1e984a507ae03a401a80d1016a058c01b864d0776177c3968407042a003426683090a1e0102006c01301f610d407a8679251a1f240064041800a03ac1eb80370776243201bc0e901d600d405a8013000a034425283d7005a00dc05e872d25b2101c448820d042a010420f80af081e1a54a2082a3081e02bc00280eb005a107c068816309560e4c1e984a507ae01c407480350cd64a3496a825d283e1334021845505ce09e46d840438c8200ac2d48daa8083004c0b1800501d600b4255839307ae1c4445386a50e4e133452980fb05320c8a01bc0eb000a03441e983d7005a1a4c01b80f909fa294c01cc0050006107c023403781d203ac01a80b5000a000c19587a907ae1a4c00980d102c600b4255839307a61294266831107d614f429685350cf21b5c3c38a53083e029a019c27f051e03f2008c00908661924179800d92320112002c011000a169c0068009005f10cc4864011828600142d3800d001210cc32581c9279a04b413b8aff00f600e401a802e801b00340a1801b000a00cc2d380110fae072407680eb087a00dc324857f0c8a18643c885a501721ab41ac852d17160fd4020889b0c4501060428285025202d201bc0eb01da050c00280330b4e004400681c9006e186432787910322156c02c85d3014a085404e86db00861f9c00a4037800a169c0068433121a050c00285a7086607249e6827715fe0272006c747000b050c0028041072607c408a81c9006600dc006821e806f050c020839303e207240198037001b0b9402d8473045601ec8ce84cd001a14dc0058270806f04fc0a1844d0036351430040058286045400d803300ae03ac1be9121000a0514182813f006e1c240268de71cda4d5c319839d01a64b54147927f037d01360a18115006e1534019870900ae04fc18281450036163408e83bf0c8237845b0935705d6034c1ce40378286045402b830503920df407680eb010a06d417893cd02fd00161be80eb224203b40a181c908a219341dd80050e5a0992019c143095a11ac10d4009806e0022017c3fd02bd00260178033005a0024256861900c60872022c1590df60f2485c4033805a00ca020c329005e1074016844d1a8a0454328835522420b92017c02d083a023400d844d0b4e04546a2804100fe0b54471802f022e0d5402d94271342039a020c02d011a10742d38009006e1bbc02091bb05f50106377889b14a500de222802d0eaa00ca017c41d003600b4226808d095a35142d381150e1218641aa866d0bea00c402d942702a613c4946402d805a002431e8045083a00bc22d84b109fe00dc1928002805f0104022802f01c210741e9802d09460f5c00486ef05aa103c06e80670e5a000c023c0a725aa1a62020c045005e038420e83d3005a128c004844504be05d431e845b0a860a9419f8041026e0b9c22a8278808b1074251802f01c20f5c329872d0102) (ReplayFast.packedGroup 6 0x44002802d0846107c1dd80030002007401480af031600c42fc80c10c8221747d1403180ca0012014c01d0022001401684230776000c7778065000217e4060864110ba077c7af401d800a019408940038022000c8848633000a00b400083bb083e0074012818a803b04dc1738fe8800700140398003003a00a40188035211e3ff40a38149027e433488d8f95094a3514a0f81130066071c82c4035800a00b4211841f0dca10240008751031600fc012869902422b8c01583a48063001401680290846000c00e8001026e009496a84e7006a0fb403280c10bf23cbc848912f0aee014a014c003003a0014038800100524c0c09b813501f200dc204840b1f2a15940188f2d029a446c27390cd0516253c9c8801f001e187c3ce40378002259a018cf95029a0bcc86640298006007401480010646294a014c01d0002294c4b3802b081200a409f908f1f2a071c1479058803b0014039802d02b21934219803d0812102c8478da91e5a03840c18261038e073c82c90cd0046022415d8b111f29000e002802d000200c43ca800302b210cc204840b22623cb42738ffd08d22baa001c005006251042958071037a1e5401680730082108c96a81af003a010c1ae80370d26000c2688bf8806f14d4295800500e601c400085f1069e02a401b823a80870cfc2f6835e803b0014a208071037a0cfc29b800109ce04d415f801d22be002c48a4041800a01c40de8795013600045758389226211a47fe9303057e3e540a690cc806300040188cb50b1e00f402082f1062a04dc2f380af137a1a4c17384551ffd010600280110b2a02bc3f09145137a0384001868f016100f6002802d02b210cc178840915fe4332018c00500e600941a38a4b01a2058c133803102b21934204840b004636ac82c8f2d01c208bc0c18ec70d86080c4df81db02ce43341408f9480630094000805f004a00a40028347149603440dd8025005a000495b83150e22496c135826d129d00a600080ac8043005c9a04019800203ac4f680ec802f14dc005834e802b17bc19c85f08027156c00082d507ea179c00a834122d6057430d401180022432007c05f000300043108005001e04ec20f8011170a18bc00980a90495004e002800f0002003400b8621083e48fc01087bf01da0bc406d40118002003c0028621083e04ec22d82510c5d003e0078001000a003400b86210dca1c8c00881890dbe276c6a88a068023000400780050f121de2007c0010e1600143c486210042003c06e8649066a00441ee8004801f0004310870b091e1b9400287890e46003c21184910c220e92007c00f000200143c4800d002e1a6401081a9089e004407580cb037a2bfc1788e3f03a241ca008c02100ea0012007c001000a1e2400680170d32003c2278aff05e24352007c0010e1600143c4800d002e1a6401087230922184422a85c718260f5c84e81d322610036002807308dd00060008445004200341a1800f0022037420f86550a32226c38686651b790046002813b036610cc99189e50a96000a007c00d0962103c4898001000a00a401e80ed0026010400780a50086128c1c9804700fe02cc001803102b2004420480188087003401081b301910106006803d01da103c0638343004202d438180c8807b00340108005005a10cc0644029801a12c420780c70c22153400080050e4600a40168073072610cc00b81ff237e115434c8fa5029e448a014c9130a9a0084009804312fa4fc415b401381da103c0638913068615340028161007a1cb40ff80b52792000c3fa915e801b00042228021000a00341c9800901d603b40098029002e00f405280410bea356409d815900222794642804580321024021c04303a2077480e40439c2a071c7144041800200341c9800901da00a400b80a5007a004c00284450042000c0208d79057e042c004835704e61ab40b48b8a8083003400280030052000425b81610e4600842228393001203b407580c7002605c42998017007a02940208ab7094628c414692a302aa0df480287ad0cf2147429e810305c1010617e81fd12961bac6aa4029800200341c9800901d603b4009853302e2032c06380050946111425b802102c21dcc09c80f70052000c11980410e921a64028833c8083001409d864f0b6e040a014cfb9257d004e38e834905e20004006839300120014251923f0e3a0d2457f80130d322be40a28fd880272be40c940118012001425183d10f9d0036008800d00260bc43658aff2895004e23d800d247e1c7c31284fd0e3a004420e80e115fe0bc403b8ea50026192c852831b2181004e75284f504b6430a006c01100420014006813b2282031c009807303fe11b43d183d8802700440069141000a04ec000844502b603b4236853310fe17d400982e10296055a009c001088a17d417082071bd100460028331002e4f3403993c8801b11ec38f8001096600840028723001a049c09688b305e22bfc009806b00e635141b6829b01d2143c0bc8093060645f46e583071dda0042009c0eb08b203b2006c0050e4622348df82f115f21a6457f800d029e4322006c6990051000626f8175000a1c8c23d81610002000c0898407001a0104022804300261534308889125b2479442e80d3199a1332006c4df000a000400184070e4605d4355800f0e4e005c34c800d0866128417681310bf2)) (q (ReplayFast.packedGroup 5 0x1e0018005000e03b40168011083e03748b3801f0161001e0088003001a03748b38341004a02bc00380e1197207e400f8914800f000c002800d01ba009416a916723fa02bc1118001000e1cf400584ad0f120cec243400b800204dc00786c0800f000c006916501ba179c057916b000a00948b3803f0002128c09b800b000d003600080050932097c20f85190caa16c41d684d50bea002403f828b000d000e00180eb01da0214000800d01be01841be800301d60004006828501da021426385a3000a00540678013094a044200ac015002212c400680c8802b000c07680010022012c219811b02b203ac042800d01be018449a80448027022c0a28104801b0044111800300020b5420f803f004a02bc0068015026e1a64007801304d24514089401581d603b4042800509461e2428680b48027000c0768001026e1a64007826902260a4c01d941f003a197a007c001045a05f40618a78801b02bc012803f05aa000c07580cd002a004c9d7830b05fa47c42198423083e001400180ed0002003c0038789001a0d8c34c801702260a4ca0f801d932e002a00bc8a101f9001e003865f038500560128194801f00e419d4003800a000c1eb8739001e0004025802b005a108c6c4875900e649ec20f83d50e7a001c00a858104fa012400b80e90162139c0c5880b1d9a418487b879f2005005e002800f00060004025802b005a108c6c483d70e721d6400380150b02012439e83d504fa161420f807301c20934120880b1022062c20582cb20050056002800307ae00ac007800100961ce401684231b121d64003807324f6107c00b80e901624e340c58014802f001400183d70056003c000804b0e7200b42118d890eb2001c039927b083e038405a80872626062ca208015a12e071c830400f8056000c010802b000a000c1eb873900021d644a74003800a00b40138003000a01c400e9183002e003c001800500e200748c185350a560f4c39c802d0002108c00a810c803b001400183d300021e2435584f7072a0074015802f021a4b541928005005a107c22284b9095a01cc03892d90fd21a5c432809f0266463463c933d06b6008a017c02b000a1e24000894e80570014014c02d004f0004017401d800a000c1e9802d0002007421984ed004d00760028789005a00044a784f7000a1aac22287890002107c06085f925c6000434985f5015e062c320912e8007001400184a307b1000e0028011005a107c00e92d50d32000409b83250776000c039807100520d0452580d10cd6058c01582e708aa074c13c8cf523323f22015c137005500a60c58c13005200ae1cb802a80530b9c0e98fc6803b) (q (ReplayFast.packedGroup 3 0x2400d898f03624b544b2400382d6000a004c0090da9001e003800b00020e4428a899e801b0014000800d1331001e00280011332000c0058757000e0036373899c800f00044b4800900020e4400386ab09aa264c6a8898e800f001c00280010fd5002e00089728013000423d93dc800f00044c5400580020c8400080070dca000c2488757083a001404b4007800600242488757000e000404b400980020c82003c0010276127433d807d0ede015423f81c8800b10cc03f813b09fe19540e486912595000e9ee80018006000400280070276002c00883f508664fa4004820b0032012c037942a8017001c002802901d9) (ReplayFast.packedGroup 1 0x898b000a000400188411301000e000897b0002001c4b983ad0002000c4a38757133a267c00693cd1326)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32694 : (runProg 6 (evenMask 217) (s32694,get4 s32694 0) p32694).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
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
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6229 := (m.poolC false [9, 63] [12] 0 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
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
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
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
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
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
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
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
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h12 h16 h20 h24 h40 h60 h76 h78 h80 h84 h88 h98 h103 h104 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u40 (R u24 (R u16 Z373 16) 24) 40)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s32694 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4034 u8 8),Z7387,(R u1 Z3 1)⟩,⟨(R u24 Z1098 24),(R (R Z5168 u78 78) u103 103),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨(R Z1975 u98 98),Z5864,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z2797,Z6776,Z2797,Z2797⟩⟩,⟨⟨Z194,Z4378,Z7601,Z194⟩,⟨Z1336,Z5309,Z1336,Z1336⟩,⟨Z2235,Z6100,Z2235,Z2235⟩,⟨(R Z2998 u124 124),Z6882,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u12 Z460 12),Z4671,Z7777,(R u12 Z460 12)⟩,⟨(R u93 Z1488 93),(R Z5562 u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2412 109),(R Z6362 u98 98),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3298,Z7103,Z3298,Z3298⟩⟩,⟨⟨(R u16 Z781 16),(R (R (R Z4873 u8 8) u60 60) u124 124),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1735,Z5745,Z1735,Z1735⟩,⟨(R u113 Z2603 113),(R Z6562 u98 98),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3696,(R Z7252 u98 98),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4152 u78 78),Z7499,(R u65 Z30 65)⟩,⟨(R Z1147 u88 88),Z5208,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u40 (R Z2052 u8 8) 40),Z5976,(R u40 (R Z2052 u8 8) 40),(R u40 (R Z2052 u8 8) 40)⟩,⟨(R Z2838 u103 103),Z6809,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z276,Z4519,Z7632,Z276⟩,⟨Z1359,Z5459,Z1359,Z1359⟩,⟨Z2270,Z6152,Z2270,Z2270⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6969,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u12 Z522 12),(R (R Z4724 u60 60) u124 124),Z7825,(R u12 Z522 12)⟩,⟨(R u29 Z1509 29),(R (R Z5605 u60 60) u124 124),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2490 49),Z6400,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3372,Z7152,Z3372,Z3372⟩⟩,⟨⟨Z908,(R Z5058 u78 78),Z908,Z908⟩,⟨(R Z1814 u103 103),(R Z5767 u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R (R Z2676 u84 84) u124 124),Z6644,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩,⟨Z3773,Z7286,Z3773,Z3773⟩⟩⟩,⟨⟨⟨Z88,(R Z4183 u78 78),Z7533,Z88⟩,⟨(R Z1197 u88 88),Z5247,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2152,Z6016,Z2152,Z2152⟩,⟨(R u40 (R u24 Z2859 24) 40),Z6838,(R u40 (R u24 Z2859 24) 40),(R u40 (R u24 Z2859 24) 40)⟩⟩,⟨⟨(R Z323 u8 8),(R Z4590 u103 103),Z7712,(R Z323 u8 8)⟩,⟨Z1395,Z5494,Z1395,Z1395⟩,⟨(R u109 Z2321 109),Z6212,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3206,Z7008,Z3206,Z3206⟩⟩,⟨⟨(R u12 Z567 12),(R Z4773 u8 8),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1581 93),Z5657,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2517 113),Z6442,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3496,Z7177,Z3496,Z3496⟩⟩,⟨⟨(R Z985 u84 84),(R Z5100 u78 78),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u40 Z1831 40),Z5797,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨Z2743,Z6692,Z2743,Z2743⟩,⟨Z3824,(R Z7322 u98 98),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4247,Z7557,(R u65 Z127 65)⟩,⟨(R u93 Z1281 93),Z5280,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2197,Z6058,Z2197,Z2197⟩,⟨Z2942,Z6863,Z2942,Z2942⟩⟩,⟨⟨Z380,(R Z4624 u103 103),(R Z7739 u98 98),Z380⟩,⟨(R u20 (R u12 Z1421 12) 20),(R (R Z5539 u60 60) u124 124),(R u20 (R u12 Z1421 12) 20),(R u20 (R u12 Z1421 12) 20)⟩,⟨(R u109 Z2357 109),Z6258,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3261,Z7061,Z3261,Z3261⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4825 u8 8),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1654 u88 88),(R (R Z5702 u60 60) u124 124),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2553 113),Z6524,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3620,Z7213,Z3620,Z3620⟩⟩,⟨⟨(R u20 Z1003 20),(R (R Z5140 u78 78) u103 103),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R (R Z1870 u98 98) u104 104),(R Z5827 u103 103),(R (R Z1870 u98 98) u104 104),(R (R Z1870 u98 98) u104 104)⟩,⟨Z2774,(R Z6754 u98 98),Z2774,Z2774⟩,⟨Z3878,(R Z7357 u98 98),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4046 u8 8),Z7393,(R u1 Z18 1)⟩,⟨Z1127,(R Z5178 u78 78),Z1127,Z1127⟩,⟨(R u40 Z1983 40),Z5868,(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨Z2812,Z6795,Z2812,Z2812⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4410 u60 60) u124 124),Z7614,(R u65 Z227 65)⟩,⟨Z1344,(R Z5423 u103 103),Z1344,Z1344⟩,⟨Z2239,Z6114,Z2239,Z2239⟩,⟨Z3037,Z6921,Z3037,Z3037⟩⟩,⟨⟨Z478,(R (R Z4698 u60 60) u124 124),Z7783,Z478⟩,⟨(R u93 Z1492 93),(R (R Z5569 u60 60) u124 124),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2435,Z6374,Z2435,Z2435⟩,⟨Z3305,Z7123,Z3305,Z3305⟩⟩,⟨⟨(R u16 (R u12 Z789 12) 16),(R (R Z4879 u8 8) u103 103),(R u16 (R u12 Z789 12) 16),(R u16 (R u12 Z789 12) 16)⟩,⟨Z1770,Z5749,Z1770,Z1770⟩,⟨(R u113 Z2613 113),Z6578,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3716,Z7262,Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4160 u78 78) u103 103),Z7515,Z35⟩,⟨(R u24 Z1158 24),Z5217,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u40 (R Z2056 u8 8) 40),Z5988,(R u40 (R Z2056 u8 8) 40),(R u40 (R Z2056 u8 8) 40)⟩,⟨(R u40 Z2843 40),Z6814,(R u40 Z2843 40),(R u40 Z2843 40)⟩⟩,⟨⟨Z289,Z4532,(R Z7692 u98 98),Z289⟩,⟨Z1381,Z5469,Z1381,Z1381⟩,⟨(R (R Z2292 u76 76) u124 124),Z6164,(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6987,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z554,Z4731,Z7834,Z554⟩,⟨(R u93 Z1530 93),Z5621,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2505 49),(R Z6412 u98 98),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3384,Z7157,Z3384,Z3384⟩⟩,⟨⟨(R Z930 u84 84),(R Z5064 u78 78),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u40 Z1819 40),(R (R Z5776 u60 60) u124 124),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R (R Z2680 u84 84) u124 124),Z6658,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩,⟨Z3795,Z7290,Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4212,Z7537,(R u1 Z99 1)⟩,⟨(R u24 Z1203 24),(R (R Z5255 u60 60) u124 124),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2159,Z6024,Z2159,Z2159⟩,⟨Z2871,(R Z6843 u98 98),Z2871,Z2871⟩⟩,⟨⟨Z329,Z4595,Z7716,Z329⟩,⟨Z1403,(R (R Z5503 u60 60) u124 124),Z1403,Z1403⟩,⟨(R u109 Z2325 109),Z6220,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3216,Z7025,Z3216,Z3216⟩⟩,⟨⟨(R u16 (R u12 Z572 12) 16),(R Z4799 u8 8),(R u16 (R u12 Z572 12) 16),(R u16 (R u12 Z572 12) 16)⟩,⟨(R u93 Z1591 93),Z5667,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2522,(R Z6494 u98 98),Z2522,Z2522⟩,⟨Z3506,Z7184,Z3506,Z3506⟩⟩,⟨⟨(R u20 Z991 20),(R Z5108 u78 78),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R u40 Z1835 40),Z5801,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨Z2754,Z6712,Z2754,Z2754⟩,⟨Z3848,Z7330,Z3848,Z3848⟩⟩⟩,⟨⟨⟨Z139,Z4334,Z7579,Z139⟩,⟨(R u93 Z1293 93),(R Z5286 u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2209,Z6066,Z2209,Z2209⟩,⟨Z2965,Z6868,Z2965,Z2965⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z4640 u60 60) u103 103) u124 124),(R Z7752 u98 98),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R u20 (R u12 Z1430 12) 20),Z5544,(R u20 (R u12 Z1430 12) 20),(R u20 (R u12 Z1430 12) 20)⟩,⟨(R u109 Z2363 109),Z6272,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3267,Z7067,Z3267,Z3267⟩⟩,⟨⟨Z696,(R (R (R Z4846 u8 8) u60 60) u124 124),Z696,Z696⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5717 u103 103),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨Z2575,(R Z6534 u98 98),Z2575,Z2575⟩,⟨Z3637,Z7221,Z3637,Z3637⟩⟩,⟨⟨(R u24 (R u20 Z1007 20) 24),(R (R (R Z5145 u60 60) u78 78) u124 124),(R u24 (R u20 Z1007 20) 24),(R u24 (R u20 Z1007 20) 24)⟩,⟨(R u109 Z1917 109),(R (R (R Z5832 u60 60) u103 103) u124 124),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2778,Z6759,Z2778,Z2778⟩,⟨Z3882,Z7364,Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4136 u78 78),Z7490,(R u65 Z22 65)⟩,⟨Z1139,(R (R (R Z5184 u60 60) u78 78) u124 124),Z1139,Z1139⟩,⟨Z2003,(R (R Z5872 u60 60) u124 124),Z2003,Z2003⟩,⟨Z2820,Z6800,Z2820,Z2820⟩⟩,⟨⟨Z244,Z4454,Z7620,Z244⟩,⟨Z1348,Z5438,Z1348,Z1348⟩,⟨Z2244,Z6128,Z2244,Z2244⟩,⟨Z3044,(R Z6949 u98 98),Z3044,Z3044⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z4704,Z7788,(R (R Z507 u76 76) u78 78)⟩,⟨(R u93 Z1496 93),Z5577,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2467,Z6382,Z2467,Z2467⟩,⟨(R Z3312 u124 124),(R Z7128 u98 98),(R Z3312 u124 124),(R Z3312 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4889 u8 8),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1789,(R Z5753 u103 103),Z1789,Z1789⟩,⟨(R u113 Z2617 113),Z6586,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3735,Z7273,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4172 u78 78),Z7519,(R u1 Z44 1)⟩,⟨Z1187,Z5224,Z1187,Z1187⟩,⟨(R u109 Z2116 109),Z5996,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u40 Z2848 40),(R Z6829 u98 98),(R u40 Z2848 40),(R u40 Z2848 40)⟩⟩,⟨⟨Z296,(R (R Z4542 u60 60) u124 124),(R Z7696 u98 98),Z296⟩,⟨Z1385,Z5476,Z1385,Z1385⟩,⟨(R u109 Z2313 109),Z6182,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3180,(R Z6994 u98 98),Z3180,Z3180⟩⟩,⟨⟨Z558,(R (R Z4757 u8 8) u78 78),Z7838,Z558⟩,⟨Z1553,(R (R Z5635 u60 60) u124 124),Z1553,Z1553⟩,⟨(R u113 Z2509 113),Z6424,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3434,Z7162,Z3434,Z3434⟩⟩,⟨⟨Z934,(R Z5071 u78 78),Z934,Z934⟩,⟨(R u40 Z1823 40),Z5782,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u113 Z2713 113),Z6668,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3810,(R Z7310 u98 98),Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4228,Z7548,(R u1 Z103 1)⟩,⟨(R u24 Z1210 24),Z5262,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z2175,Z6032,Z2175,Z2175⟩,⟨(R (R Z2891 u88 88) u104 104),(R Z6847 u98 98),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨Z340,Z4608,Z7722,Z340⟩,⟨Z1409,(R (R Z5518 u60 60) u124 124),Z1409,Z1409⟩,⟨(R u45 Z2332 45),Z6231,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3237,Z7029,Z3237,Z3237⟩⟩,⟨⟨(R u12 Z579 12),(R Z4809 u8 8),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u93 Z1595 93),(R (R Z5677 u60 60) u124 124),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2527 49),Z6506,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3566,Z7202,Z3566,Z3566⟩⟩,⟨⟨(R u24 (R u20 Z995 20) 24),(R Z5118 u78 78),(R u24 (R u20 Z995 20) 24),(R u24 (R u20 Z995 20) 24)⟩,⟨Z1852,Z5812,Z1852,Z1852⟩,⟨Z2763,Z6737,Z2763,Z2763⟩,⟨Z3856,Z7346,Z3856,Z3856⟩⟩⟩,⟨⟨⟨Z174,Z4350,Z7584,Z174⟩,⟨Z1321,(R Z5291 u103 103),Z1321,Z1321⟩,⟨Z2213,Z6078,Z2213,Z2213⟩,⟨Z2982,Z6872,Z2982,Z2982⟩⟩,⟨⟨(R u65 Z434 65),Z4651,(R Z7756 u98 98),(R u65 Z434 65)⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),Z5553,(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124)⟩,⟨(R u45 Z2393 45),Z6282,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3274,Z7086,Z3274,Z3274⟩⟩,⟨⟨Z767,(R Z4855 u8 8),Z767,Z767⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5728 u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2579 49),(R Z6546 u98 98),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3645,(R Z7238 u98 98),Z3645,Z3645⟩⟩,⟨⟨(R u29 Z1044 29),(R (R (R Z5154 u60 60) u78 78) u124 124),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u40 Z1937 40),(R (R Z5840 u60 60) u124 124),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨Z2782,Z6763,Z2782,Z2782⟩,⟨(R (R Z3978 u8 8) u78 78),Z7369,(R (R Z3978 u8 8) u78 78),(R (R Z3978 u8 8) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4146 u78 78),Z7495,(R u65 Z26 65)⟩,⟨(R Z1143 u88 88),(R Z5189 u78 78),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u40 Z2035 40),Z5960,(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨(R Z2834 u103 103),Z6804,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R Z269 u8 8),Z4462,Z7625,(R Z269 u8 8)⟩,⟨Z1355,Z5449,Z1355,Z1355⟩,⟨(R u12 Z2255 12),Z6136,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R Z3048 u124 124),Z6954,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z4715,Z7818,(R (R Z511 u76 76) u78 78)⟩,⟨(R u29 Z1505 29),(R (R Z5584 u60 60) u124 124),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R Z2484 u80 80),Z6392,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3326,Z7138,Z3326,Z3326⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z4898 u8 8) u60 60) u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1801,Z5760,Z1801,Z1801⟩,⟨(R Z2649 u60 60),Z6598,(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3763,Z7281,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4178 u60 60) u78 78) u124 124),(R Z7525 u98 98),(R u65 Z64 65)⟩,⟨Z1193,Z5234,Z1193,Z1193⟩,⟨Z2136,Z6008,Z2136,Z2136⟩,⟨(R u24 Z2853 24),Z6834,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨Z300,(R Z4559 u103 103),Z7701,Z300⟩,⟨Z1391,(R Z5483 u103 103),Z1391,Z1391⟩,⟨(R u109 Z2317 109),(R Z6194 u98 98),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3195,(R Z6999 u98 98),Z3195,Z3195⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4763 u8 8) u78 78),Z7844,(R Z562 u76 76)⟩,⟨(R u29 Z1567 29),Z5646,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2513 113),Z6432,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3458,Z7168,Z3458,Z3458⟩⟩,⟨⟨Z979,(R Z5096 u78 78),Z979,Z979⟩,⟨Z1827,Z5788,Z1827,Z1827⟩,⟨(R u113 Z2726 113),Z6680,(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3817,Z7315,Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4242 u60 60) u124 124),Z7553,(R u65 Z117 65)⟩,⟨(R u24 (R u20 Z1219 20) 24),(R (R Z5274 u60 60) u124 124),(R u24 (R u20 Z1219 20) 24),(R u24 (R u20 Z1219 20) 24)⟩,⟨(R Z2186 u98 98),Z6046,(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨(R u113 Z2921 113),Z6852,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z349 u103 103),Z4615,(R Z7734 u98 98),(R Z349 u103 103)⟩,⟨Z1413,(R (R Z5529 u60 60) u124 124),Z1413,Z1413⟩,⟨(R u45 Z2337 45),Z6242,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3255,Z7054,Z3255,Z3255⟩⟩,⟨⟨(R u16 (R u12 Z584 12) 16),(R (R Z4818 u8 8) u103 103),(R u16 (R u12 Z584 12) 16),(R u16 (R u12 Z584 12) 16)⟩,⟨(R u24 (R u16 Z1626 16) 24),Z5694,(R u24 (R u16 Z1626 16) 24),(R u24 (R u16 Z1626 16) 24)⟩,⟨(R u49 Z2532 49),Z6514,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3575,Z7209,Z3575,Z3575⟩⟩,⟨⟨(R u20 Z999 20),(R Z5133 u78 78),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R (R Z1865 u98 98) u104 104),(R (R (R Z5820 u60 60) u103 103) u124 124),(R (R Z1865 u98 98) u104 104),(R (R Z1865 u98 98) u104 104)⟩,⟨Z2770,Z6748,Z2770,Z2770⟩,⟨Z3873,Z7351,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4358 u60 60) u124 124),(R Z7590 u98 98),(R Z190 u84 84)⟩,⟨Z1328,(R (R Z5300 u60 60) u124 124),Z1328,Z1328⟩,⟨Z2222,Z6086,Z2222,Z2222⟩,⟨(R Z2993 u124 124),Z6876,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4663 u60 60) u124 124),(R Z7760 u98 98),(R u65 Z447 65)⟩,⟨(R u93 Z1484 93),Z5557,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2397 45),Z6350,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3284,Z7091,Z3284,Z3284⟩⟩,⟨⟨(R Z774 u80 80),(R (R (R Z4865 u8 8) u60 60) u124 124),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5740 u60 60) u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2589 49),(R Z6554 u98 98),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3684,Z7245,Z3684,Z3684⟩⟩,⟨⟨(R u93 Z1082 93),(R (R (R Z5162 u60 60) u78 78) u124 124),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R Z1971 u98 98) u104 104),(R (R Z5857 u60 60) u124 124),(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,⟨Z2786,Z6772,Z2786,Z2786⟩,⟨(R Z4006 u8 8),Z7382,(R Z4006 u8 8),(R Z4006 u8 8)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4038 u8 8) u60 60) u124 124),Z7388,(R u1 Z4 1)⟩,⟨(R u24 Z1107 24),(R (R (R (R Z5169 u60 60) u78 78) u103 103) u124 124),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R (R Z1976 u98 98) u104 104),Z5865,(R (R Z1976 u98 98) u104 104),(R (R Z1976 u98 98) u104 104)⟩,⟨Z2803,Z6777,Z2803,Z2803⟩⟩,⟨⟨(R u1 Z195 1),Z4388,Z7603,(R u1 Z195 1)⟩,⟨Z1337,(R (R Z5310 u60 60) u124 124),Z1337,Z1337⟩,⟨Z2236,Z6102,Z2236,Z2236⟩,⟨Z2999,Z6912,Z2999,Z2999⟩⟩,⟨⟨(R u12 Z471 12),(R (R Z4683 u60 60) u124 124),Z7778,(R u12 Z471 12)⟩,⟨(R u93 Z1489 93),(R (R (R Z5563 u60 60) u103 103) u124 124),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2420 109),(R Z6364 u98 98),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3299,Z7106,Z3299,Z3299⟩⟩,⟨⟨(R u16 (R u12 Z783 12) 16),(R Z4874 u8 8),(R u16 (R u12 Z783 12) 16),(R u16 (R u12 Z783 12) 16)⟩,⟨Z1736,Z5746,Z1736,Z1736⟩,⟨(R u113 Z2604 113),(R Z6564 u98 98),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3707,(R Z7254 u98 98),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4155 u78 78),Z7500,(R u65 Z31 65)⟩,⟨Z1148,Z5210,Z1148,Z1148⟩,⟨(R u40 (R Z2053 u8 8) 40),Z5978,(R u40 (R Z2053 u8 8) 40),(R u40 (R Z2053 u8 8) 40)⟩,⟨(R Z2839 u103 103),Z6811,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z277,Z4520,(R Z7688 u98 98),Z277⟩,⟨Z1360,Z5460,Z1360,Z1360⟩,⟨Z2273,Z6154,Z2273,Z2273⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6982 u98 98),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z531,(R (R Z4726 u60 60) u124 124),Z7828,Z531⟩,⟨(R u29 Z1510 29),Z5608,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2491 49),Z6406,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3373,Z7153,Z3373,Z3373⟩⟩,⟨⟨Z926,(R Z5059 u78 78),Z926,Z926⟩,⟨Z1815,Z5768,Z1815,Z1815⟩,⟨(R Z2677 u84 84),Z6652,(R Z2677 u84 84),(R Z2677 u84 84)⟩,⟨Z3774,Z7287,Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4184 u78 78),Z7534,(R u1 Z90 1)⟩,⟨(R Z1198 u88 88),Z5249,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2156,Z6018,Z2156,Z2156⟩,⟨(R u40 (R u24 Z2860 24) 40),(R Z6839 u98 98),(R u40 (R u24 Z2860 24) 40),(R u40 (R u24 Z2860 24) 40)⟩⟩,⟨⟨(R Z324 u8 8),(R Z4591 u103 103),Z7713,(R Z324 u8 8)⟩,⟨Z1396,Z5495,Z1396,Z1396⟩,⟨(R u109 Z2322 109),Z6214,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3207,Z7017,Z3207,Z3207⟩⟩,⟨⟨(R u12 Z569 12),(R (R Z4776 u8 8) u103 103),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u93 Z1582 93),Z5658,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2518 113),Z6444,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3498,Z7179,Z3498,Z3498⟩⟩,⟨⟨(R Z986 u84 84),(R Z5102 u78 78),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1832,Z5798,Z1832,Z1832⟩,⟨Z2748,Z6700,Z2748,Z2748⟩,⟨Z3830,Z7323,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4314,Z7559,(R u65 Z128 65)⟩,⟨(R u93 Z1286 93),Z5281,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2198,Z6060,Z2198,Z2198⟩,⟨Z2946,Z6864,Z2946,Z2946⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z4636 u103 103),(R Z7740 u98 98),(R (R Z400 u80 80) u88 88)⟩,⟨(R u20 Z1424 20),Z5541,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u109 Z2358 109),Z6260,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3263,Z7063,Z3263,Z3263⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4831 u8 8),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1655 u80 80),(R (R Z5705 u60 60) u124 124),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2555 113),Z6526,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3632,Z7216,Z3632,Z3632⟩⟩,⟨⟨(R u20 Z1004 20),(R Z5141 u78 78),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R u45 Z1873 45),(R Z5828 u103 103),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2775,Z6755,Z2775,Z2775⟩,⟨Z3879,(R Z7360 u98 98),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4124 u78 78),Z7394,(R u65 Z19 65)⟩,⟨Z1128,(R Z5179 u78 78),Z1128,Z1128⟩,⟨(R u40 Z1984 40),(R (R Z5869 u60 60) u124 124),(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨Z2815,(R Z6796 u98 98),Z2815,Z2815⟩⟩,⟨⟨(R u65 Z232 65),Z4414,Z7616,(R u65 Z232 65)⟩,⟨Z1345,Z5426,Z1345,Z1345⟩,⟨Z2240,Z6118,Z2240,Z2240⟩,⟨Z3038,Z6926,Z3038,Z3038⟩⟩,⟨⟨Z495,(R (R Z4699 u60 60) u124 124),Z7784,Z495⟩,⟨(R u93 Z1493 93),Z5573,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u40 Z2452 40),Z6376,(R u40 Z2452 40),(R u40 Z2452 40)⟩,⟨Z3306,Z7124,Z3306,Z3306⟩⟩,⟨⟨(R u16 (R u12 Z790 12) 16),(R (R (R (R Z4880 u8 8) u60 60) u103 103) u124 124),(R u16 (R u12 Z790 12) 16),(R u16 (R u12 Z790 12) 16)⟩,⟨Z1786,(R (R Z5750 u60 60) u124 124),Z1786,Z1786⟩,⟨(R u113 Z2614 113),Z6580,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3718,Z7263,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4164 u78 78),Z7516,(R u1 Z36 1)⟩,⟨Z1167,Z5218,Z1167,Z1167⟩,⟨(R u45 Z2084 45),(R Z5990 u98 98),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u24 Z2844 24),Z6815,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨Z292,Z4534,(R Z7693 u98 98),Z292⟩,⟨Z1382,(R (R Z5470 u60 60) u124 124),Z1382,Z1382⟩,⟨(R (R Z2293 u76 76) u124 124),Z6170,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨Z3158,Z6989,Z3158,Z3158⟩⟩,⟨⟨Z555,(R (R Z4751 u8 8) u78 78),Z7835,Z555⟩,⟨(R u93 Z1531 93),(R (R Z5622 u60 60) u124 124),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2506 113),Z6414,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3385,Z7158,Z3385,Z3385⟩⟩,⟨⟨(R Z931 u84 84),(R (R Z5065 u78 78) u103 103),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1820,Z5779,Z1820,Z1820⟩,⟨Z2681,Z6660,Z2681,Z2681⟩,⟨Z3797,Z7292,Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4219,Z7538,(R u1 Z100 1)⟩,⟨(R u24 Z1205 24),Z5256,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2165,Z6026,Z2165,Z2165⟩,⟨Z2877,(R Z6844 u98 98),Z2877,Z2877⟩⟩,⟨⟨Z331,Z4596,Z7718,Z331⟩,⟨Z1406,Z5505,Z1406,Z1406⟩,⟨(R u109 Z2326 109),Z6222,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3232,Z7026,Z3232,Z3232⟩⟩,⟨⟨(R u16 (R u12 Z576 12) 16),(R Z4802 u8 8),(R u16 (R u12 Z576 12) 16),(R u16 (R u12 Z576 12) 16)⟩,⟨(R u93 Z1592 93),(R (R Z5669 u60 60) u124 124),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2523 49),(R Z6496 u98 98),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3540,Z7185,Z3540,Z3540⟩⟩,⟨⟨(R u20 Z992 20),(R Z5111 u78 78),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u40 Z1836 40),(R (R Z5804 u60 60) u124 124),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨Z2755,Z6720,Z2755,Z2755⟩,⟨Z3850,Z7331,Z3850,Z3850⟩⟩⟩,⟨⟨⟨Z141,Z4336,Z7581,Z141⟩,⟨(R u93 Z1299 93),(R Z5287 u103 103),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2210,Z6068,Z2210,Z2210⟩,⟨(R Z2967 u60 60),Z6869,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R Z4643 u103 103),(R Z7753 u98 98),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1440,(R (R Z5548 u60 60) u124 124),Z1440,Z1440⟩,⟨(R u45 Z2383 45),Z6274,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3268,Z7082,Z3268,Z3268⟩⟩,⟨⟨Z724,(R Z4849 u8 8),Z724,Z724⟩,⟨Z1659,Z5720,Z1659,Z1659⟩,⟨(R u49 Z2576 49),(R Z6536 u98 98),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3639,Z7223,Z3639,Z3639⟩⟩,⟨⟨(R u24 (R u20 Z1008 20) 24),(R Z5147 u78 78),(R u24 (R u20 Z1008 20) 24),(R u24 (R u20 Z1008 20) 24)⟩,⟨(R Z1920 u103 103),(R Z5833 u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2779,Z6760,Z2779,Z2779⟩,⟨Z3883,Z7365,Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4138 u78 78),(R Z7491 u98 98),(R u65 Z23 65)⟩,⟨Z1140,(R Z5186 u78 78),Z1140,Z1140⟩,⟨(R u40 Z2031 40),Z5954,(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨Z2822,Z6801,Z2822,Z2822⟩⟩,⟨⟨Z247,(R (R Z4458 u60 60) u124 124),Z7621,Z247⟩,⟨Z1349,Z5439,Z1349,Z1349⟩,⟨(R u12 Z2246 12),(R Z6130 u98 98),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3045,Z6950,Z3045,Z3045⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),(R (R Z4710 u60 60) u124 124),Z7789,(R (R Z508 u76 76) u78 78)⟩,⟨(R u93 Z1497 93),(R (R Z5578 u60 60) u124 124),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2473,Z6384,Z2473,Z2473⟩,⟨(R Z3313 u124 124),(R Z7130 u98 98),(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4891 u8 8) u60 60) u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1791,Z5754,Z1791,Z1791⟩,⟨Z2626,Z6588,Z2626,Z2626⟩,⟨Z3737,Z7278,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4174 u78 78),Z7520,(R u1 Z45 1)⟩,⟨Z1190,(R Z5227 u103 103),Z1190,Z1190⟩,⟨(R u109 Z2122 109),Z6002,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u40 (R u24 Z2850 24) 40),Z6830,(R u40 (R u24 Z2850 24) 40),(R u40 (R u24 Z2850 24) 40)⟩⟩,⟨⟨(R Z297 u78 78),(R (R Z4543 u60 60) u124 124),Z7698,(R Z297 u78 78)⟩,⟨Z1388,Z5477,Z1388,Z1388⟩,⟨(R u109 Z2314 109),Z6184,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3181,(R Z6995 u98 98),Z3181,Z3181⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z4758 u8 8) u78 78),Z7839,(R Z559 u76 76)⟩,⟨(R u29 Z1557 29),Z5636,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2510 113),Z6426,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3451,Z7164,Z3451,Z3451⟩⟩,⟨⟨Z936,(R Z5088 u78 78),Z936,Z936⟩,⟨(R u40 Z1824 40),(R (R Z5783 u60 60) u124 124),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u113 Z2714 113),Z6672,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3811,Z7311,Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4232,Z7549,(R u1 Z104 1)⟩,⟨(R u24 (R u20 Z1212 20) 24),Z5264,(R u24 (R u20 Z1212 20) 24),(R u24 (R u20 Z1212 20) 24)⟩,⟨Z2178,Z6034,Z2178,Z2178⟩,⟨(R (R Z2892 u88 88) u104 104),Z6849,(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨Z343,(R (R Z4609 u60 60) u124 124),Z7725,Z343⟩,⟨Z1410,(R Z5524 u103 103),Z1410,Z1410⟩,⟨(R u45 Z2334 45),Z6232,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3242,Z7030,Z3242,Z3242⟩⟩,⟨⟨(R u12 Z580 12),(R (R (R Z4810 u8 8) u60 60) u124 124),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨Z1606,(R Z5681 u103 103),Z1606,Z1606⟩,⟨(R u49 Z2528 49),Z6508,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3569,Z7204,Z3569,Z3569⟩⟩,⟨⟨(R u24 (R u20 Z996 20) 24),(R Z5122 u78 78),(R u24 (R u20 Z996 20) 24),(R u24 (R u20 Z996 20) 24)⟩,⟨Z1853,(R (R Z5814 u60 60) u124 124),Z1853,Z1853⟩,⟨Z2764,Z6742,Z2764,Z2764⟩,⟨Z3861,Z7347,Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z180,Z4352,Z7586,Z180⟩,⟨Z1322,Z5294,Z1322,Z1322⟩,⟨Z2217,Z6080,Z2217,Z2217⟩,⟨Z2990,Z6873,Z2990,Z2990⟩⟩,⟨⟨(R u65 Z440 65),Z4656,(R Z7757 u98 98),(R u65 Z440 65)⟩,⟨(R (R (R Z1465 u76 76) u84 84) u124 124),Z5554,(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124)⟩,⟨(R u45 Z2394 45),Z6284,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3278,Z7088,Z3278,Z3278⟩⟩,⟨⟨(R Z771 u80 80),(R (R (R Z4856 u8 8) u60 60) u124 124),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5729 u60 60) u103 103) u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2586 49),(R Z6548 u98 98),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3649,Z7241,Z3649,Z3649⟩⟩,⟨⟨(R u93 Z1070 93),(R (R Z5157 u78 78) u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u40 Z1940 40),(R (R Z5844 u60 60) u124 124),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨Z2783,Z6768,Z2783,Z2783⟩,⟨(R (R Z3980 u8 8) u78 78),Z7377,(R (R Z3980 u8 8) u78 78),(R (R Z3980 u8 8) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4147 u78 78),Z7496,(R u65 Z27 65)⟩,⟨(R Z1144 u88 88),(R (R (R Z5190 u60 60) u78 78) u124 124),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u40 Z2036 40),Z5962,(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨Z2835,Z6805,Z2835,Z2835⟩⟩,⟨⟨(R Z270 u8 8),(R (R Z4503 u60 60) u124 124),Z7627,(R Z270 u8 8)⟩,⟨Z1356,Z5450,Z1356,Z1356⟩,⟨(R u12 Z2257 12),Z6146,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R Z3049 u124 124),Z6958,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z512,Z4716,Z7819,Z512⟩,⟨(R u29 Z1506 29),(R (R Z5585 u60 60) u124 124),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R Z2485 u80 80) u104 104),Z6394,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3328,Z7139,Z3328,Z3328⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4899 u8 8),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1811,(R Z5762 u103 103),Z1811,Z1811⟩,⟨Z2660,Z6600,Z2660,Z2660⟩,⟨Z3765,Z7282,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4179 u60 60) u78 78) u124 124),(R Z7526 u98 98),(R u65 Z66 65)⟩,⟨Z1194,Z5242,Z1194,Z1194⟩,⟨Z2144,Z6010,Z2144,Z2144⟩,⟨(R u40 (R u24 Z2856 24) 40),Z6835,(R u40 (R u24 Z2856 24) 40),(R u40 (R u24 Z2856 24) 40)⟩⟩,⟨⟨Z320,(R Z4560 u103 103),Z7702,Z320⟩,⟨Z1392,(R Z5484 u103 103),Z1392,Z1392⟩,⟨(R u109 Z2318 109),Z6198,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3198,(R Z7000 u98 98),Z3198,Z3198⟩⟩,⟨⟨(R Z563 u76 76),(R (R (R (R Z4765 u8 8) u60 60) u78 78) u124 124),Z7846,(R Z563 u76 76)⟩,⟨(R u29 Z1568 29),(R (R Z5647 u60 60) u124 124),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2514 113),Z6434,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3465,Z7169,Z3465,Z3465⟩⟩,⟨⟨Z980,(R Z5097 u78 78),Z980,Z980⟩,⟨Z1828,(R Z5792 u103 103),Z1828,Z1828⟩,⟨Z2731,Z6682,Z2731,Z2731⟩,⟨Z3818,Z7316,Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4243 u60 60) u124 124),Z7554,(R u65 Z118 65)⟩,⟨(R u24 (R Z1225 u8 8) 24),Z5275,(R u24 (R Z1225 u8 8) 24),(R u24 (R Z1225 u8 8) 24)⟩,⟨(R Z2187 u98 98),Z6048,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R u113 Z2927 113),Z6853,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z350 u103 103),Z4616,(R Z7735 u98 98),(R Z350 u103 103)⟩,⟨(R u20 Z1415 20),(R Z5534 u103 103),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u45 Z2338 45),Z6250,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3258,Z7055,Z3258,Z3258⟩⟩,⟨⟨(R u12 Z589 12),(R Z4821 u8 8),(R u12 Z589 12),(R u12 Z589 12)⟩,⟨Z1639,(R (R Z5695 u60 60) u124 124),Z1639,Z1639⟩,⟨(R u113 Z2549 113),Z6516,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3589,Z7210,Z3589,Z3589⟩⟩,⟨⟨(R u24 (R u20 Z1000 20) 24),(R (R (R Z5135 u60 60) u78 78) u124 124),(R u24 (R u20 Z1000 20) 24),(R u24 (R u20 Z1000 20) 24)⟩,⟨(R (R Z1866 u98 98) u104 104),(R Z5823 u103 103),(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,⟨Z2771,Z6750,Z2771,Z2771⟩,⟨Z3874,(R Z7353 u98 98),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4360 u60 60) u124 124),(R Z7591 u98 98),(R (R Z191 u76 76) u84 84)⟩,⟨Z1330,(R (R Z5304 u60 60) u124 124),Z1330,Z1330⟩,⟨Z2223,Z6088,Z2223,Z2223⟩,⟨(R Z2994 u124 124),Z6877,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4664 u60 60) u124 124),(R Z7761 u98 98),(R u65 Z452 65)⟩,⟨(R u93 Z1485 93),(R Z5559 u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2398 45),Z6352,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3292,Z7093,Z3292,Z3292⟩⟩,⟨⟨Z776,(R (R Z4868 u8 8) u103 103),Z776,Z776⟩,⟨Z1723,Z5742,Z1723,Z1723⟩,⟨(R u49 Z2590 49),(R Z6556 u98 98),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3689,Z7246,Z3689,Z3689⟩⟩,⟨⟨(R u93 Z1083 93),(R Z5163 u78 78),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R Z1972 u98 98) u104 104),Z5859,(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨Z2787,Z6773,Z2787,Z2787⟩,⟨(R Z4016 u8 8),Z7383,(R Z4016 u8 8),(R Z4016 u8 8)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4040 u8 8) u60 60) u124 124),Z7390,(R u1 Z6 1)⟩,⟨(R u24 Z1108 24),(R Z5174 u78 78),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u40 Z1978 40),(R (R Z5866 u60 60) u124 124),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨Z2807,Z6778,Z2807,Z2807⟩⟩,⟨⟨(R u65 Z221 65),(R Z4392 u103 103),Z7604,(R u65 Z221 65)⟩,⟨Z1342,(R (R Z5311 u60 60) u124 124),Z1342,Z1342⟩,⟨Z2237,Z6106,Z2237,Z2237⟩,⟨Z3018,Z6916,Z3018,Z3018⟩⟩,⟨⟨(R u12 Z472 12),(R (R Z4684 u60 60) u124 124),Z7781,(R u12 Z472 12)⟩,⟨(R u93 Z1490 93),(R Z5564 u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2421 109),Z6366,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3300,Z7119,Z3300,Z3300⟩⟩,⟨⟨(R u16 (R u12 Z784 12) 16),(R (R Z4877 u8 8) u103 103),(R u16 (R u12 Z784 12) 16),(R u16 (R u12 Z784 12) 16)⟩,⟨Z1737,(R (R Z5747 u60 60) u124 124),Z1737,Z1737⟩,⟨(R u113 Z2605 113),(R Z6568 u98 98),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3708,(R Z7256 u98 98),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4156 u78 78),(R Z7512 u98 98),(R u65 Z32 65)⟩,⟨(R u24 Z1154 24),Z5211,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u40 (R Z2054 u8 8) 40),Z5980,(R u40 (R Z2054 u8 8) 40),(R u40 (R Z2054 u8 8) 40)⟩,⟨Z2840,Z6812,Z2840,Z2840⟩⟩,⟨⟨Z285,(R Z4524 u103 103),(R Z7690 u98 98),Z285⟩,⟨Z1370,(R (R Z5461 u60 60) u124 124),Z1370,Z1370⟩,⟨Z2279,Z6156,Z2279,Z2279⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6985,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z550,(R (R Z4727 u60 60) u124 124),Z7832,Z550⟩,⟨(R u93 Z1527 93),(R (R Z5614 u60 60) u124 124),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2495 49),Z6408,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3375,Z7154,Z3375,Z3375⟩⟩,⟨⟨Z927,(R Z5060 u78 78),Z927,Z927⟩,⟨(R Z1817 u103 103),(R (R Z5771 u60 60) u124 124),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R (R Z2678 u84 84) u124 124),Z6654,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩,⟨Z3793,Z7288,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4188 u78 78),Z7535,(R u1 Z91 1)⟩,⟨(R Z1199 u88 88),(R Z5250 u103 103),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2157,Z6020,Z2157,Z2157⟩,⟨Z2867,(R Z6841 u98 98),Z2867,Z2867⟩⟩,⟨⟨(R Z325 u8 8),(R Z4592 u103 103),Z7714,(R Z325 u8 8)⟩,⟨Z1400,(R (R Z5500 u60 60) u124 124),Z1400,Z1400⟩,⟨(R u109 Z2323 109),Z6216,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3208,Z7022,Z3208,Z3208⟩⟩,⟨⟨(R u16 (R u12 Z570 12) 16),(R Z4779 u8 8),(R u16 (R u12 Z570 12) 16),(R u16 (R u12 Z570 12) 16)⟩,⟨(R u93 Z1583 93),(R (R Z5660 u60 60) u124 124),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2519 113),Z6446,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3501,Z7181,Z3501,Z3501⟩⟩,⟨⟨Z988,(R Z5106 u78 78),Z988,Z988⟩,⟨Z1833,(R (R Z5799 u60 60) u124 124),Z1833,Z1833⟩,⟨Z2749,Z6706,Z2749,Z2749⟩,⟨Z3843,Z7326,Z3843,Z3843⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4326,Z7562,(R u65 Z129 65)⟩,⟨(R u93 Z1287 93),(R (R Z5282 u60 60) u124 124),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2199,(R Z6062 u98 98),Z2199,Z2199⟩,⟨Z2952,Z6865,Z2952,Z2952⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R (R (R Z4638 u60 60) u103 103) u124 124),(R Z7748 u98 98),(R (R Z401 u80 80) u104 104)⟩,⟨(R u12 Z1425 12),Z5542,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u109 Z2360 109),Z6266,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3264,Z7064,Z3264,Z3264⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R (R Z4835 u8 8) u60 60) u124 124),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5712,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2557 113),Z6530,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3633,(R Z7217 u98 98),Z3633,Z3633⟩⟩,⟨⟨(R u20 Z1005 20),(R Z5143 u78 78),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R u109 Z1905 109),(R (R (R Z5829 u60 60) u103 103) u124 124),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2776,Z6757,Z2776,Z2776⟩,⟨Z3880,(R Z7361 u98 98),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4130 u78 78),Z7395,(R u65 Z20 65)⟩,⟨Z1131,(R (R (R Z5180 u60 60) u78 78) u124 124),Z1131,Z1131⟩,⟨(R u40 Z1987 40),(R (R Z5870 u60 60) u124 124),(R u40 Z1987 40),(R u40 Z1987 40)⟩,⟨Z2817,Z6797,Z2817,Z2817⟩⟩,⟨⟨(R u65 Z233 65),Z4418,Z7618,(R u65 Z233 65)⟩,⟨Z1346,Z5429,Z1346,Z1346⟩,⟨Z2241,Z6120,Z2241,Z2241⟩,⟨Z3042,Z6931,Z3042,Z3042⟩⟩,⟨⟨Z505,(R (R Z4700 u60 60) u124 124),Z7785,Z505⟩,⟨(R u93 Z1494 93),(R (R Z5574 u60 60) u124 124),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u40 (R u16 Z2453 16) 40),Z6378,(R u40 (R u16 Z2453 16) 40),(R u40 (R u16 Z2453 16) 40)⟩,⟨Z3310,Z7125,Z3310,Z3310⟩⟩,⟨⟨(R u16 Z793 16),(R (R Z4882 u8 8) u103 103),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1787,(R (R Z5751 u60 60) u124 124),Z1787,Z1787⟩,⟨(R u113 Z2615 113),Z6582,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3722,Z7264,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4168 u78 78),Z7517,(R u1 Z39 1)⟩,⟨Z1174,(R (R Z5219 u60 60) u124 124),Z1174,Z1174⟩,⟨(R u109 Z2110 109),(R Z5992 u98 98),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u40 Z2846 40),Z6816,(R u40 Z2846 40),(R u40 Z2846 40)⟩⟩,⟨⟨(R Z294 u78 78),Z4536,(R Z7694 u98 98),(R Z294 u78 78)⟩,⟨Z1383,(R Z5473 u103 103),Z1383,Z1383⟩,⟨(R (R Z2294 u76 76) u124 124),Z6178,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨Z3169,Z6990,Z3169,Z3169⟩⟩,⟨⟨Z556,(R (R Z4754 u8 8) u78 78),Z7836,Z556⟩,⟨(R u93 Z1533 93),Z5623,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2507 113),Z6416,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3388,Z7159,Z3388,Z3388⟩⟩,⟨⟨(R Z932 u84 84),(R Z5069 u78 78),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1821,(R (R Z5780 u60 60) u124 124),Z1821,Z1821⟩,⟨(R u49 Z2682 49),Z6664,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3799,Z7307,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4220,Z7546,(R u1 Z101 1)⟩,⟨(R u24 (R u20 Z1206 20) 24),Z5259,(R u24 (R u20 Z1206 20) 24),(R u24 (R u20 Z1206 20) 24)⟩,⟨Z2166,Z6028,Z2166,Z2166⟩,⟨(R (R Z2889 u88 88) u104 104),(R Z6845 u98 98),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z332,Z4604,Z7719,Z332⟩,⟨Z1407,(R (R Z5506 u60 60) u124 124),Z1407,Z1407⟩,⟨(R u109 Z2328 109),Z6224,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3234,Z7027,Z3234,Z3234⟩⟩,⟨⟨(R u16 (R u12 Z577 12) 16),(R Z4804 u8 8),(R u16 (R u12 Z577 12) 16),(R u16 (R u12 Z577 12) 16)⟩,⟨(R u93 Z1593 93),Z5673,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2524 49),Z6498,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3551,Z7186,Z3551,Z3551⟩⟩,⟨⟨(R u20 Z993 20),(R (R (R Z5112 u60 60) u78 78) u124 124),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R u40 Z1837 40),(R (R Z5808 u60 60) u124 124),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨Z2757,Z6734,Z2757,Z2757⟩,⟨Z3854,(R Z7343 u98 98),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z149 12) 20),(R Z4340 u103 103),Z7582,(R u20 (R u12 Z149 12) 20)⟩,⟨Z1304,(R Z5288 u103 103),Z1304,Z1304⟩,⟨Z2211,Z6074,Z2211,Z2211⟩,⟨(R Z2970 u60 60),Z6870,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R Z4644 u103 103),(R Z7754 u98 98),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨(R (R Z1462 u76 76) u124 124),(R Z5551 u103 103),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u45 Z2384 45),Z6278,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3272,Z7084,Z3272,Z3272⟩⟩,⟨⟨(R u16 Z729 16),(R (R Z4851 u8 8) u103 103),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5722 u60 60) u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2577 49),(R Z6542 u98 98),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3642,Z7224,Z3642,Z3642⟩⟩,⟨⟨(R u20 Z1009 20),(R Z5148 u78 78),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1924,(R (R (R Z5835 u60 60) u103 103) u124 124),Z1924,Z1924⟩,⟨Z2780,Z6761,Z2780,Z2780⟩,⟨Z3884,Z7366,Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4140 u78 78),Z7492,(R u65 Z24 65)⟩,⟨Z1141,(R (R (R Z5187 u60 60) u78 78) u124 124),Z1141,Z1141⟩,⟨(R u40 Z2032 40),Z5956,(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨Z2828,Z6802,Z2828,Z2828⟩⟩,⟨⟨Z255,(R (R Z4459 u60 60) u124 124),Z7622,Z255⟩,⟨Z1353,(R (R Z5440 u60 60) u124 124),Z1353,Z1353⟩,⟨(R u12 Z2249 12),(R Z6132 u98 98),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R Z3046 u124 124),Z6952,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R Z509 u76 76),(R (R Z4711 u60 60) u124 124),Z7795,(R Z509 u76 76)⟩,⟨(R u93 Z1499 93),Z5580,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R Z2482 u104 104),Z6386,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3317,(R Z7131 u98 98),Z3317,Z3317⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z4895 u8 8) u60 60) u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1799,Z5757,Z1799,Z1799⟩,⟨Z2628,Z6592,Z2628,Z2628⟩,⟨Z3739,Z7279,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4175 u78 78),(R Z7522 u98 98),(R u65 Z62 65)⟩,⟨Z1191,Z5231,Z1191,Z1191⟩,⟨(R u109 Z2128 109),Z6004,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2851,Z6832,Z2851,Z2851⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4544 u60 60) u124 124),Z7699,(R Z298 u78 78)⟩,⟨Z1389,(R (R Z5478 u60 60) u124 124),Z1389,Z1389⟩,⟨(R u109 Z2315 109),Z6190,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3182,(R Z6996 u98 98),Z3182,Z3182⟩⟩,⟨⟨(R Z560 u76 76),(R (R (R Z4760 u8 8) u78 78) u103 103),Z7841,(R Z560 u76 76)⟩,⟨(R u29 Z1564 29),(R (R Z5640 u60 60) u124 124),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2511 113),Z6428,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3454,Z7165,Z3454,Z3454⟩⟩,⟨⟨(R u20 Z941 20),(R Z5090 u78 78),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u40 Z1825 40),(R (R Z5786 u60 60) u124 124),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u113 Z2719 113),Z6674,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3813,Z7313,Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4236,Z7550,(R u65 Z115 65)⟩,⟨(R u24 (R u20 Z1214 20) 24),(R (R Z5265 u60 60) u124 124),(R u24 (R u20 Z1214 20) 24),(R u24 (R u20 Z1214 20) 24)⟩,⟨(R Z2183 u98 98),Z6036,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z2893,Z6850,Z2893,Z2893⟩⟩,⟨⟨Z347,(R (R Z4611 u60 60) u124 124),Z7728,Z347⟩,⟨Z1411,Z5526,Z1411,Z1411⟩,⟨(R u45 Z2335 45),Z6238,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3245,Z7033,Z3245,Z3245⟩⟩,⟨⟨(R u16 (R u12 Z582 12) 16),(R Z4811 u8 8),(R u16 (R u12 Z582 12) 16),(R u16 (R u12 Z582 12) 16)⟩,⟨(R u24 (R u16 Z1623 16) 24),(R Z5682 u103 103),(R u24 (R u16 Z1623 16) 24),(R u24 (R u16 Z1623 16) 24)⟩,⟨(R u49 Z2529 49),Z6510,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3572,Z7206,Z3572,Z3572⟩⟩,⟨⟨(R u20 Z997 20),(R (R (R Z5124 u60 60) u78 78) u124 124),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1854,(R (R Z5815 u60 60) u124 124),Z1854,Z1854⟩,⟨Z2768,Z6743,Z2768,Z2768⟩,⟨Z3866,Z7348,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4354,Z7587,(R (R Z188 u76 76) u84 84)⟩,⟨Z1323,(R (R Z5295 u60 60) u124 124),Z1323,Z1323⟩,⟨Z2219,Z6082,Z2219,Z2219⟩,⟨Z2991,Z6874,Z2991,Z2991⟩⟩,⟨⟨(R u65 Z441 65),Z4659,(R Z7758 u98 98),(R u65 Z441 65)⟩,⟨(R u29 Z1473 29),Z5555,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2395 45),Z6288,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3279,Z7089,Z3279,Z3279⟩⟩,⟨⟨(R Z772 u80 80),(R Z4858 u8 8),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5731 u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2587 49),(R Z6550 u98 98),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3651,Z7242,Z3651,Z3651⟩⟩,⟨⟨(R u93 Z1076 93),(R Z5158 u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1943,(R (R Z5847 u60 60) u124 124),Z1943,Z1943⟩,⟨Z2784,(R Z6769 u98 98),Z2784,Z2784⟩,⟨(R Z3984 u8 8),Z7379,(R Z3984 u8 8),(R Z3984 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4148 u78 78),Z7497,(R u65 Z28 65)⟩,⟨(R Z1145 u88 88),(R (R (R Z5191 u60 60) u78 78) u124 124),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u40 Z2038 40),Z5966,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R Z2836 u103 103),Z6807,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R Z271 u8 8),(R (R Z4504 u60 60) u124 124),Z7628,(R Z271 u8 8)⟩,⟨Z1357,Z5455,Z1357,Z1357⟩,⟨(R u12 Z2260 12),Z6148,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R Z3050 u124 124),(R Z6961 u98 98),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u12 Z518 12),(R (R Z4722 u60 60) u124 124),Z7821,(R u12 Z518 12)⟩,⟨(R u29 Z1507 29),(R (R Z5595 u60 60) u124 124),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R Z2486 u80 80) u104 104),Z6396,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3335,Z7143,Z3335,Z3335⟩⟩,⟨⟨Z883,(R (R (R Z4901 u8 8) u60 60) u124 124),Z883,Z883⟩,⟨(R Z1812 u103 103),(R Z5764 u103 103),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2666,Z6632,Z2666,Z2666⟩,⟨Z3767,Z7284,Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4180 u60 60) u78 78) u124 124),(R Z7530 u98 98),(R u65 Z67 65)⟩,⟨(R Z1195 u88 88),(R (R Z5244 u60 60) u124 124),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2150,Z6012,Z2150,Z2150⟩,⟨(R u40 Z2857 40),Z6836,(R u40 Z2857 40),(R u40 Z2857 40)⟩⟩,⟨⟨(R Z321 u8 8),(R (R Z4579 u60 60) u124 124),Z7703,(R Z321 u8 8)⟩,⟨Z1393,(R (R (R Z5485 u60 60) u103 103) u124 124),Z1393,Z1393⟩,⟨(R u109 Z2319 109),Z6208,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3199,Z7003,Z3199,Z3199⟩⟩,⟨⟨Z564,(R Z4770 u8 8),Z7850,Z564⟩,⟨(R u29 Z1569 29),Z5648,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2515 113),Z6436,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3489,Z7172,Z3489,Z3489⟩⟩,⟨⟨(R Z983 u84 84),(R Z5098 u78 78),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u40 Z1829 40),(R (R (R Z5793 u60 60) u103 103) u124 124),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨Z2734,Z6684,Z2734,Z2734⟩,⟨Z3821,Z7318,Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4244 u60 60) u124 124),Z7555,(R u65 Z125 65)⟩,⟨Z1254,(R Z5277 u103 103),Z1254,Z1254⟩,⟨(R Z2188 u98 98),Z6050,(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨(R u113 Z2928 113),Z6854,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z351 u103 103),Z4619,(R Z7736 u98 98),(R Z351 u103 103)⟩,⟨(R u12 Z1416 12),Z5537,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u45 Z2339 45),(R Z6254 u98 98),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3259,Z7057,Z3259,Z3259⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4822 u8 8),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1645,(R (R Z5699 u60 60) u124 124),Z1645,Z1645⟩,⟨(R u113 Z2550 113),Z6518,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3591,Z7211,Z3591,Z3591⟩⟩,⟨⟨(R u24 (R u20 Z1001 20) 24),(R Z5136 u78 78),(R u24 (R u20 Z1001 20) 24),(R u24 (R u20 Z1001 20) 24)⟩,⟨(R (R Z1867 u98 98) u104 104),(R Z5824 u103 103),(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨Z2772,Z6751,Z2772,Z2772⟩,⟨Z3875,(R Z7355 u98 98),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z4364,(R Z7596 u98 98),(R (R Z192 u76 76) u84 84)⟩,⟨Z1333,(R (R Z5307 u60 60) u124 124),Z1333,Z1333⟩,⟨Z2224,Z6092,Z2224,Z2224⟩,⟨(R Z2995 u124 124),Z6879,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z455,Z4667,(R Z7762 u98 98),Z455⟩,⟨(R u93 Z1486 93),(R Z5560 u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2409 109),Z6358,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3293,Z7098,Z3293,Z3293⟩⟩,⟨⟨(R u16 (R u12 Z778 12) 16),(R Z4869 u8 8),(R u16 (R u12 Z778 12) 16),(R u16 (R u12 Z778 12) 16)⟩,⟨Z1733,Z5743,Z1733,Z1733⟩,⟨(R u49 Z2591 49),(R Z6558 u98 98),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3690,(R Z7248 u98 98),Z3690,Z3690⟩⟩,⟨⟨Z1091,(R (R Z5166 u78 78) u103 103),Z1091,Z1091⟩,⟨(R (R Z1973 u98 98) u104 104),(R (R Z5861 u60 60) u124 124),(R (R Z1973 u98 98) u104 104),(R (R Z1973 u98 98) u104 104)⟩,⟨Z2795,Z6774,Z2795,Z2795⟩,⟨(R (R Z4018 u8 8) u103 103),Z7384,(R (R Z4018 u8 8) u103 103),(R (R Z4018 u8 8) u103 103)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4042 u8 8),Z7391,(R u1 Z8 1)⟩,⟨(R u24 Z1111 24),(R (R (R Z5175 u60 60) u78 78) u124 124),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u40 Z1982 40),(R (R Z5867 u60 60) u124 124),(R u40 Z1982 40),(R u40 Z1982 40)⟩,⟨Z2810,Z6793,Z2810,Z2810⟩⟩,⟨⟨(R u65 Z226 65),Z4406,Z7612,(R u65 Z226 65)⟩,⟨Z1343,Z5422,Z1343,Z1343⟩,⟨Z2238,Z6108,Z2238,Z2238⟩,⟨(R Z3023 u60 60),Z6919,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u12 Z475 12),Z4687,Z7782,(R u12 Z475 12)⟩,⟨(R u93 Z1491 93),(R Z5565 u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2424 109),Z6368,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3304,Z7122,Z3304,Z3304⟩⟩,⟨⟨(R u16 Z787 16),(R (R Z4878 u8 8) u103 103),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1765,Z5748,Z1765,Z1765⟩,⟨(R u113 Z2612 113),Z6576,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3710,Z7259,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4159 u78 78) u103 103),Z7513,(R u65 Z34 65)⟩,⟨(R u24 Z1155 24),Z5213,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u40 (R Z2055 u8 8) 40),Z5986,(R u40 (R Z2055 u8 8) 40),(R u40 (R Z2055 u8 8) 40)⟩,⟨Z2841,Z6813,Z2841,Z2841⟩⟩,⟨⟨Z286,Z4528,(R Z7691 u98 98),Z286⟩,⟨Z1380,Z5464,Z1380,Z1380⟩,⟨(R (R Z2291 u76 76) u124 124),Z6160,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6986,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z551,(R (R Z4728 u60 60) u124 124),Z7833,Z551⟩,⟨(R u93 Z1528 93),Z5618,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2499 49),(R Z6410 u98 98),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3382,Z7156,Z3382,Z3382⟩⟩,⟨⟨Z929,(R Z5062 u78 78),Z929,Z929⟩,⟨Z1818,Z5774,Z1818,Z1818⟩,⟨(R (R Z2679 u84 84) u124 124),Z6656,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩,⟨Z3794,Z7289,Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4210,Z7536,(R u1 Z92 1)⟩,⟨(R u24 (R u20 Z1202 20) 24),Z5254,(R u24 (R u20 Z1202 20) 24),(R u24 (R u20 Z1202 20) 24)⟩,⟨Z2158,Z6022,Z2158,Z2158⟩,⟨Z2868,(R Z6842 u98 98),Z2868,Z2868⟩⟩,⟨⟨Z328,Z4593,Z7715,Z328⟩,⟨Z1402,Z5502,Z1402,Z1402⟩,⟨(R u109 Z2324 109),Z6218,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3209,Z7023,Z3209,Z3209⟩⟩,⟨⟨(R u16 (R u12 Z571 12) 16),(R (R (R Z4781 u8 8) u60 60) u124 124),(R u16 (R u12 Z571 12) 16),(R u16 (R u12 Z571 12) 16)⟩,⟨(R u93 Z1590 93),(R Z5664 u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2521 113),Z6448,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3505,Z7183,Z3505,Z3505⟩⟩,⟨⟨(R u24 (R u20 Z990 20) 24),(R (R Z5107 u78 78) u103 103),(R u24 (R u20 Z990 20) 24),(R u24 (R u20 Z990 20) 24)⟩,⟨Z1834,Z5800,Z1834,Z1834⟩,⟨Z2750,Z6708,Z2750,Z2750⟩,⟨Z3847,Z7328,Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4333,(R Z7578 u98 98),(R u65 Z130 65)⟩,⟨(R u93 Z1292 93),Z5283,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2204,(R Z6064 u98 98),Z2204,Z2204⟩,⟨Z2963,Z6867,Z2963,Z2963⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R (R Z4639 u60 60) u103 103) u124 124),(R Z7749 u98 98),(R (R Z402 u88 88) u104 104)⟩,⟨(R u20 (R u12 Z1427 12) 20),(R Z5543 u103 103),(R u20 (R u12 Z1427 12) 20),(R u20 (R u12 Z1427 12) 20)⟩,⟨(R u109 Z2361 109),Z6270,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3266,Z7066,Z3266,Z3266⟩⟩,⟨⟨(R u16 Z682 16),(R Z4844 u8 8),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z5714 u60 60) u124 124),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R Z2574 u98 98),Z6532,(R Z2574 u98 98),(R Z2574 u98 98)⟩,⟨Z3635,Z7220,Z3635,Z3635⟩⟩,⟨⟨(R u24 (R u20 Z1006 20) 24),(R Z5144 u78 78),(R u24 (R u20 Z1006 20) 24),(R u24 (R u20 Z1006 20) 24)⟩,⟨(R u109 Z1906 109),(R Z5831 u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2777,Z6758,Z2777,Z2777⟩,⟨Z3881,Z7363,Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4132 u78 78),Z7397,(R u65 Z21 65)⟩,⟨Z1138,(R Z5181 u78 78),Z1138,Z1138⟩,⟨Z1996,Z5871,Z1996,Z1996⟩,⟨Z2818,Z6799,Z2818,Z2818⟩⟩,⟨⟨(R u65 Z239 65),Z4450,Z7619,(R u65 Z239 65)⟩,⟨Z1347,Z5434,Z1347,Z1347⟩,⟨Z2242,Z6126,Z2242,Z2242⟩,⟨Z3043,Z6948,Z3043,Z3043⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4702,Z7786,(R (R Z506 u76 76) u78 78)⟩,⟨(R u93 Z1495 93),Z5576,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u40 (R u16 Z2455 16) 40),Z6380,(R u40 (R u16 Z2455 16) 40),(R u40 (R u16 Z2455 16) 40)⟩,⟨(R Z3311 u124 124),Z7127,(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩,⟨⟨(R u16 (R u12 Z796 12) 16),(R (R (R Z4886 u8 8) u60 60) u124 124),(R u16 (R u12 Z796 12) 16),(R u16 (R u12 Z796 12) 16)⟩,⟨Z1788,Z5752,Z1788,Z1788⟩,⟨(R u113 Z2616 113),Z6584,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3733,Z7272,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4170 u78 78),Z7518,(R u1 Z42 1)⟩,⟨Z1186,Z5220,Z1186,Z1186⟩,⟨(R u109 Z2115 109),Z5994,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u24 Z2847 24),Z6817,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R Z295 u78 78),Z4538,(R Z7695 u98 98),(R Z295 u78 78)⟩,⟨Z1384,Z5475,Z1384,Z1384⟩,⟨(R u45 Z2312 45),Z6180,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3171,Z6991,Z3171,Z3171⟩⟩,⟨⟨Z557,(R (R Z4755 u8 8) u78 78),Z7837,Z557⟩,⟨(R u93 Z1535 93),(R (R (R Z5629 u60 60) u103 103) u124 124),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2508 113),Z6422,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3390,Z7160,Z3390,Z3390⟩⟩,⟨⟨(R Z933 u84 84),(R (R (R Z5070 u60 60) u78 78) u124 124),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1822,Z5781,Z1822,Z1822⟩,⟨(R u113 Z2708 113),Z6666,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3800,Z7309,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4224 u103 103),Z7547,(R u1 Z102 1)⟩,⟨(R u24 (R u20 Z1208 20) 24),(R Z5260 u103 103),(R u24 (R u20 Z1208 20) 24),(R u24 (R u20 Z1208 20) 24)⟩,⟨Z2174,Z6030,Z2174,Z2174⟩,⟨(R (R Z2890 u88 88) u104 104),(R Z6846 u98 98),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨Z334,Z4605,Z7720,Z334⟩,⟨Z1408,Z5516,Z1408,Z1408⟩,⟨Z2329,Z6229,Z2329,Z2329⟩,⟨Z3235,Z7028,Z3235,Z3235⟩⟩,⟨⟨(R u16 (R u12 Z578 12) 16),(R (R Z4805 u8 8) u103 103),(R u16 (R u12 Z578 12) 16),(R u16 (R u12 Z578 12) 16)⟩,⟨(R u93 Z1594 93),Z5674,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2525 49),Z6500,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3563,Z7187,Z3563,Z3563⟩⟩,⟨⟨(R u24 (R u20 Z994 20) 24),(R Z5116 u78 78),(R u24 (R u20 Z994 20) 24),(R u24 (R u20 Z994 20) 24)⟩,⟨Z1838,(R (R Z5811 u60 60) u124 124),Z1838,Z1838⟩,⟨Z2762,Z6735,Z2762,Z2762⟩,⟨Z3855,Z7344,Z3855,Z3855⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),Z4344,Z7583,(R u20 (R u12 Z161 12) 20)⟩,⟨Z1307,(R (R (R Z5289 u60 60) u103 103) u124 124),Z1307,Z1307⟩,⟨Z2212,Z6076,Z2212,Z2212⟩,⟨Z2979,Z6871,Z2979,Z2979⟩⟩,⟨⟨(R u1 Z408 1),(R Z4648 u103 103),(R Z7755 u98 98),(R u1 Z408 1)⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),Z5552,(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,⟨(R u45 Z2385 45),Z6280,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3273,(R Z7085 u98 98),Z3273,Z3273⟩⟩,⟨⟨Z750,(R Z4854 u8 8),Z750,Z750⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5727 u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2578 49),(R Z6544 u98 98),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3644,Z7225,Z3644,Z3644⟩⟩,⟨⟨Z1042,(R Z5152 u78 78),Z1042,Z1042⟩,⟨(R u40 Z1936 40),(R (R (R Z5836 u60 60) u103 103) u124 124),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨Z2781,Z6762,Z2781,Z2781⟩,⟨Z3885,Z7368,Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4144 u78 78),Z7494,(R u65 Z25 65)⟩,⟨(R Z1142 u88 88),(R Z5188 u78 78),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u40 Z2033 40),Z5958,(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨Z2831,Z6803,Z2831,Z2831⟩⟩,⟨⟨Z267,(R (R Z4460 u60 60) u124 124),Z7623,Z267⟩,⟨Z1354,Z5441,Z1354,Z1354⟩,⟨(R u12 Z2251 12),Z6134,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R Z3047 u124 124),Z6953,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4712 u60 60) u124 124),Z7796,(R Z510 u78 78)⟩,⟨Z1500,(R (R Z5581 u60 60) u124 124),Z1500,Z1500⟩,⟨(R (R Z2483 u80 80) u104 104),Z6388,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3318,(R Z7136 u98 98),Z3318,Z3318⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4897 u8 8),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1800,(R (R Z5758 u60 60) u124 124),Z1800,Z1800⟩,⟨(R u20 Z2647 20),Z6596,(R u20 Z2647 20),(R u20 Z2647 20)⟩,⟨Z3756,Z7280,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4176 u78 78),(R Z7524 u98 98),(R u65 Z63 65)⟩,⟨Z1192,(R (R Z5232 u60 60) u124 124),Z1192,Z1192⟩,⟨Z2133,Z6006,Z2133,Z2133⟩,⟨(R u40 Z2852 40),Z6833,(R u40 Z2852 40),(R u40 Z2852 40)⟩⟩,⟨⟨(R Z299 u78 78),Z4556,Z7700,(R Z299 u78 78)⟩,⟨Z1390,Z5480,Z1390,Z1390⟩,⟨(R u109 Z2316 109),Z6192,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3183,(R Z6998 u98 98),Z3183,Z3183⟩⟩,⟨⟨(R Z561 u76 76),(R (R Z4761 u8 8) u78 78),Z7842,(R Z561 u76 76)⟩,⟨(R u29 Z1566 29),(R (R Z5644 u60 60) u124 124),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2512 113),Z6430,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3456,Z7166,Z3456,Z3456⟩⟩,⟨⟨Z962,(R Z5093 u78 78),Z962,Z962⟩,⟨Z1826,(R (R Z5787 u60 60) u124 124),Z1826,Z1826⟩,⟨(R u113 Z2720 113),Z6676,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3816,Z7314,Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4240,Z7552,(R u65 Z116 65)⟩,⟨(R u24 Z1216 24),(R Z5269 u103 103),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R Z2184 u98 98),Z6038,(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨(R u49 Z2895 49),Z6851,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z348 u103 103),(R (R Z4612 u60 60) u124 124),Z7730,(R Z348 u103 103)⟩,⟨Z1412,Z5527,Z1412,Z1412⟩,⟨(R u45 Z2336 45),Z6240,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3254,Z7052,Z3254,Z3254⟩⟩,⟨⟨(R u16 (R u12 Z583 12) 16),(R Z4815 u8 8),(R u16 (R u12 Z583 12) 16),(R u16 (R u12 Z583 12) 16)⟩,⟨(R u24 Z1624 24),(R (R (R Z5684 u60 60) u103 103) u124 124),(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨(R u49 Z2530 49),Z6512,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3574,Z7208,Z3574,Z3574⟩⟩,⟨⟨(R u20 Z998 20),(R Z5125 u78 78),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1864,(R Z5819 u103 103),Z1864,Z1864⟩,⟨Z2769,Z6747,Z2769,Z2769⟩,⟨Z3868,Z7349,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4356,(R Z7588 u98 98),(R Z189 u76 76)⟩,⟨Z1327,Z5299,Z1327,Z1327⟩,⟨Z2220,Z6084,Z2220,Z2220⟩,⟨Z2992,Z6875,Z2992,Z2992⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4662 u60 60) u124 124),(R Z7759 u98 98),(R u65 Z446 65)⟩,⟨(R u29 Z1483 29),(R (R Z5556 u60 60) u124 124),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2396 45),Z6292,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3280,Z7090,Z3280,Z3280⟩⟩,⟨⟨(R Z773 u80 80),(R Z4863 u8 8),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5735 u60 60) u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2588 49),(R Z6552 u98 98),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3682,Z7243,Z3682,Z3682⟩⟩,⟨⟨(R u93 Z1077 93),(R Z5161 u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1960,(R (R Z5854 u60 60) u124 124),Z1960,Z1960⟩,⟨Z2785,Z6770,Z2785,Z2785⟩,⟨(R Z3994 u8 8),Z7381,(R Z3994 u8 8),(R Z3994 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4151 u78 78),Z7498,(R u65 Z29 65)⟩,⟨Z1146,(R Z5192 u78 78),Z1146,Z1146⟩,⟨(R u40 Z2042 40),Z5974,(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R Z2837 u103 103),(R Z6808 u98 98),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R Z273 u8 8),Z4516,Z7631,(R Z273 u8 8)⟩,⟨Z1358,(R Z5456 u103 103),Z1358,Z1358⟩,⟨Z2269,Z6150,Z2269,Z2269⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6965,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u12 Z519 12),(R (R Z4723 u60 60) u124 124),Z7823,(R u12 Z519 12)⟩,⟨(R u29 Z1508 29),Z5601,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R Z2487 u80 80) u104 104),Z6398,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3337,Z7144,Z3337,Z3337⟩⟩,⟨⟨(R u20 Z894 20),(R (R (R Z4902 u8 8) u60 60) u124 124),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R Z1813 u103 103),(R (R (R Z5765 u60 60) u103 103) u124 124),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R Z2675 u124 124),Z6636,(R Z2675 u124 124),(R Z2675 u124 124)⟩,⟨Z3769,Z7285,Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4182 u78 78),Z7532,(R u65 Z69 65)⟩,⟨(R Z1196 u88 88),Z5246,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2151,Z6014,Z2151,Z2151⟩,⟨(R u24 Z2858 24),Z6837,(R u24 Z2858 24),(R u24 Z2858 24)⟩⟩,⟨⟨(R Z322 u8 8),(R (R Z4580 u60 60) u124 124),Z7704,(R Z322 u8 8)⟩,⟨Z1394,Z5490,Z1394,Z1394⟩,⟨(R u109 Z2320 109),Z6210,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3205,Z7004,Z3205,Z3205⟩⟩,⟨⟨(R u16 (R u12 Z566 12) 16),(R Z4772 u8 8),Z7851,(R u16 (R u12 Z566 12) 16)⟩,⟨(R u93 Z1580 93),(R (R Z5650 u60 60) u124 124),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2516 113),Z6440,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3495,Z7174,Z3495,Z3495⟩⟩,⟨⟨(R Z984 u84 84),(R (R (R Z5099 u60 60) u78 78) u124 124),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u40 Z1830 40),Z5796,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨Z2742,Z6688,Z2742,Z2742⟩,⟨Z3823,Z7321,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4246,Z7556,(R u65 Z126 65)⟩,⟨(R u29 Z1255 29),Z5279,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2189,Z6052,Z2189,Z2189⟩,⟨(R u113 Z2934 113),Z6855,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z352 u103 103),(R Z4623 u103 103),(R Z7738 u98 98),(R Z352 u103 103)⟩,⟨(R u12 Z1419 12),Z5538,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u109 Z2356 109),(R Z6256 u98 98),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3260,Z7059,Z3260,Z3260⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R (R Z4823 u8 8) u60 60) u124 124),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5701,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2552 113),Z6520,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3613,Z7212,Z3613,Z3613⟩⟩,⟨⟨(R u24 (R u20 Z1002 20) 24),(R Z5139 u78 78),(R u24 (R u20 Z1002 20) 24),(R u24 (R u20 Z1002 20) 24)⟩,⟨(R Z1869 u104 104),(R (R (R Z5825 u60 60) u103 103) u124 124),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2773,Z6753,Z2773,Z2773⟩,⟨Z3876,(R Z7356 u98 98),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z4366,Z7599,(R (R Z193 u76 76) u84 84)⟩,⟨Z1335,Z5308,Z1335,Z1335⟩,⟨Z2225,Z6096,Z2225,Z2225⟩,⟨(R Z2996 u124 124),Z6880,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z459,Z4668,Z7776,Z459⟩,⟨(R u93 Z1487 93),(R Z5561 u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2411 109),Z6360,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3294,Z7101,Z3294,Z3294⟩⟩,⟨⟨(R u16 Z780 16),(R Z4872 u8 8),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1734,(R (R Z5744 u60 60) u124 124),Z1734,Z1734⟩,⟨(R u113 Z2602 113),(R Z6560 u98 98),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3691,(R Z7251 u98 98),Z3691,Z3691⟩⟩,⟨⟨Z1095,(R (R Z5167 u78 78) u103 103),Z1095,Z1095⟩,⟨(R Z1974 u104 104),(R (R Z5863 u60 60) u124 124),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2796,Z6775,Z2796,Z2796⟩,⟨(R (R Z4020 u8 8) u103 103),Z7386,(R (R Z4020 u8 8) u103 103),(R (R Z4020 u8 8) u103 103)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32694 ok32694)
