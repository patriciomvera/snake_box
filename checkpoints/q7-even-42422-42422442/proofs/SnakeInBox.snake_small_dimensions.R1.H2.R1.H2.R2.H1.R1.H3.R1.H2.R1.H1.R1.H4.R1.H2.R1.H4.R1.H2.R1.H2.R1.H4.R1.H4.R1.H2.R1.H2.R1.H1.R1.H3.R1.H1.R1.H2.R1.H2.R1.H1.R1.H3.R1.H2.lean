import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s21489 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 7084324427007554584600) (lf 286739) (lf 286739)) (node (lf 90673421238059478307651596) (lf 109963242962996) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 5436448841) (lf 2007225)) (node (node (lf 24740957888523) (lf 94568469331996) (lf 24740957888523) (lf 24740957888523)) (node (lf 131954281685166) (lf 131955623329876) (lf 131954281685166) (lf 131954281685166)) (lf 1843401) (lf 3391803)) (node (node (lf 46732801187861) (lf 7084333437505344225310) (lf 46732801187861) (lf 46732801187861)) (node (lf 1564851) (lf 9076734907762302648328) (lf 1564851) (lf 1564851)) (lf 7986864231) (lf 3506557)) (node (node (lf 157232243326990) (lf 105564659515436) (lf 157232243326990) (lf 157232243326990)) (node (lf 117111747322053) (lf 129754184122416) (lf 117111747322053) (lf 117111747322053)) (lf 9372026984762366017710) (lf 12080021539))) (node (node (node (lf 7158066364012550996100) (lf 7379508360984463310872) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8707709974640019669132) (lf 9371909858729212428340) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 131956429430984) (lf 1148553160883421374)) (node (node (lf 918828891447050372) (lf 7527082315773431414812) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 31339638464533) (lf 7674476113383164837896) (lf 31339638464533) (lf 31339638464533)) (lf 14832738461) (lf 3244363)) (node (node (lf 6641530511650192507012) (lf 9371756724247253647390) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12953559213) (lf 90169483231246) (lf 12953559213) (lf 12953559213)) (lf 16175145189) (lf 13087473688)) (node (node (lf 3557138469) (lf 7896161321232462676012) (lf 3557138469) (lf 3557138469)) (node (lf 1646665) (lf 127556637229126) (lf 1646665) (lf 1646665)) (lf 132507192074449) (lf 1144024269602144328))) (node (node (node (lf 4765048839) (lf 112160387203096) (lf 4765048839) (lf 4765048839)) (node (lf 8781505959783715651750) (lf 8855392024062220468288) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 117112149942421) (lf 3277077)) (node (node (lf 783713206178758790) (lf 8265042150715703230492) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 16577405095) (lf 8559964864919107715080) (lf 16577405095) (lf 16577405095)) (lf 123709958095056) (lf 3490145)) (node (node (lf 10268893319) (lf 8855355976573503766558) (lf 10268893319) (lf 10268893319)) (node (lf 1564847) (lf 114359142055956) (lf 1564847) (lf 1564847)) (lf 7584194637) (lf 954870333855924252)) (node (node (lf 7046750245) (lf 7896071250339426730030) (lf 7046750245) (lf 7046750245)) (node (lf 114912455598217) (lf 129753378816036) (lf 114912455598217) (lf 114912455598217)) (lf 16443662547) (lf 17046986878))) (node (node (node (lf 83572078723204) (lf 9372026936926361485336) (lf 83572078723204) (lf 83572078723204)) (node (lf 401453) (lf 117661435084876) (lf 401453) (lf 401453)) (lf 135804116164759) (lf 3473695)) (node (node (lf 1204243) (lf 8855401011470265925660) (lf 1204243) (lf 1204243)) (node (lf 12953526425) (lf 6789194527430081380360) (lf 12953526425) (lf 12953526425)) (lf 1597603) (lf 3375473)) (node (node (lf 1261038683667202056) (lf 7527055302971760164908) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 869299194305118384) (lf 8560181045397803286550) (lf 869299194305118384) (lf 869299194305118384)) (lf 1067481769849749676) (lf 918841537910636588)) (node (node (lf 90068884478223274941366282) (lf 139649654702126) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 59928551661581) (lf 114362363281476) (lf 59928551661581) (lf 59928551661581)) (lf 69826975260759) (lf 8264843990133075312664)))) (node (node (node (node (lf 1204357) (lf 7895981166252251250712) (lf 1204357) (lf 1204357)) (node (lf 130304007577771) (lf 7896125296833490157620) (lf 130304007577771) (lf 130304007577771)) (lf 62128917192777) (lf 208914994790460)) (node (node (lf 5167620109) (lf 9371720694350722990108) (lf 5167620109) (lf 5167620109)) (node (lf 11289920812058490978322) (lf 139652339056726) (lf 11289920812058490978322) (lf 11289920812058490978322)) (lf 1008923978503880856) (lf 3350935)) (node (node (lf 117108257235091) (lf 7895990176750040891422) (lf 117108257235091) (lf 117108257235091)) (node (lf 1548349) (lf 78074720927756) (lf 1548349) (lf 1548349)) (lf 15638257831) (lf 3408255)) (node (node (lf 122056462221454) (lf 7896107278036934131756) (lf 122056462221454) (lf 122056462221454)) (node (lf 117111747289221) (lf 108863999754296) (lf 117111747289221) (lf 117111747289221)) (lf 1144045712696983726) (lf 900827140743299136))) (node (node (node (lf 9463472261) (lf 8855247886883911794712) (lf 9463472261) (lf 9463472261)) (node (lf 61026184060943) (lf 109964048269376) (lf 61026184060943) (lf 61026184060943)) (lf 16309199059) (lf 3293443)) (node (node (lf 2080497675) (lf 9371756723147742019612) (lf 2080497675) (lf 2080497675)) (node (lf 93091568025198314593337364) (lf 78074452492296) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 17114587351) (lf 3391829)) (node (node (lf 7822230220957885309060) (lf 7822284265248361283614) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12684992669) (lf 108861181181966) (lf 12684992669) (lf 12684992669)) (lf 7449976939) (lf 1144003925751349272)) (node (node (lf 810742502000967812) (lf 8855401020266358947884) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 57729796874311) (lf 129756331606096) (lf 57729796874311) (lf 57729796874311)) (lf 132507057856689) (lf 1008918479804039244))) (node (node (node (lf 13355786375) (lf 9371864807339775852568) (lf 13355786375) (lf 13355786375)) (node (lf 8781505959233624260750) (lf 9371909865326282195008) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 134704470204565) (lf 3408153)) (node (node (lf 3288457225) (lf 8265060165114212745244) (lf 3288457225) (lf 3288457225)) (node (lf 1107989974287270038) (lf 96766150443016) (lf 1107989974287270038) (lf 1107989974287270038)) (lf 1990885) (lf 3195235)) (node (node (lf 10671546503) (lf 123155906297886) (lf 10671546503) (lf 10671546503)) (node (lf 17114325167) (lf 7674674278363839266836) (lf 17114325167) (lf 17114325167)) (lf 7315693613) (lf 878300893987373086)) (node (node (lf 3825606693) (lf 7527172397661583638574) (lf 3825606693) (lf 3825606693)) (node (lf 14027399305) (lf 101166881374256) (lf 14027399305) (lf 14027399305)) (lf 2007157) (lf 1008923977362178134))) (node (node (node (lf 109961364447364) (lf 7084261378811794538524) (lf 109961364447364) (lf 109961364447364)) (node (lf 7583703085) (lf 7896161338824648720460) (lf 7583703085) (lf 7583703085)) (lf 14430150857) (lf 3309867)) (node (node (lf 10109185075051545919507) (lf 9372026939125384740892) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 12953526453) (lf 8560117987306438590472) (lf 12953526453) (lf 12953526453)) (lf 7852564549) (lf 3228023)) (node (node (lf 12416393353) (lf 8855220876281263800364) (lf 12416393353) (lf 12416393353)) (node (lf 106115490054320) (lf 101166076067876) (lf 106115490054320) (lf 106115490054320)) (lf 69826572574823) (lf 1080971124496269356)) (node (node (lf 11745452171) (lf 8855401021365870575662) (lf 11745452171) (lf 11745452171)) (node (lf 121510062301381) (lf 9076734941847163109446) (lf 121510062301381) (lf 121510062301381)) (lf 16577880279) (lf 6420178589958019465240)))) (node (node (node (node (lf 1204359) (lf 6641611576436974796824) (lf 1204359) (lf 1204359)) (node (lf 130304007577765) (lf 116560312827956) (lf 130304007577765) (lf 130304007577765)) (lf 12396716473473078755400) (lf 2089087)) (node (node (lf 112710479093899) (lf 95667980976156) (lf 112710479093899) (lf 112710479093899)) (node (lf 1466515) (lf 8855401042256591503444) (lf 1466515) (lf 1466515)) (lf 1827027) (lf 3473729)) (node (node (lf 86321931657349) (lf 7084360459103108497438) (lf 86321931657349) (lf 86321931657349)) (node (lf 532541) (lf 96766418878476) (lf 532541) (lf 532541)) (lf 16577781959) (lf 774708756306296856)) (node (node (lf 303139) (lf 7896125292435443646508) (lf 303139) (lf 303139)) (node (lf 8412670170696942895236) (lf 130854232637496) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 62129856946225) (lf 13087801408))) (node (node (node (lf 10000375941) (lf 7822284261949826400280) (lf 10000375941) (lf 10000375941)) (node (lf 97318524510375) (lf 8265060184905422045248) (lf 97318524510375) (lf 97318524510375)) (lf 8929188018558074372242) (lf 3482023)) (node (node (lf 25840603750407) (lf 7896071240443822080028) (lf 25840603750407) (lf 25840603750407)) (node (lf 9002857885867424759972) (lf 7674512142180183867400) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 1843297) (lf 3408215)) (node (node (lf 47830836371475) (lf 9371810767442782191646) (lf 47830836371475) (lf 47830836371475)) (node (lf 8523358271) (lf 1163278) (lf 8523358271) (lf 8523358271)) (lf 16040943819) (lf 878297595318222876)) (node (node (lf 8412526040113556504708) (lf 7527082325669036064814) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535120437257) (lf 1933420) (lf 44535120437257) (lf 44535120437257)) (lf 1085498367919587504) (lf 14228676692))) (node (node (node (lf 11208417415) (lf 131951596797976) (lf 11208417415) (lf 11208417415)) (node (lf 3288719405) (lf 7822338331533634011208) (lf 3288719405) (lf 3288719405)) (lf 65426780905495) (lf 3391773)) (node (node (lf 5435924489) (lf 117658213859356) (lf 5435924489) (lf 5435924489)) (node (lf 1515577) (lf 127552476479496) (lf 1515577) (lf 1515577)) (lf 1990887) (lf 3342691)) (node (node (lf 1253401) (lf 8855392005370522796062) (lf 1253401) (lf 1253401)) (node (lf 11806208975238779568176) (lf 107762206408726) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 132507057873069) (lf 10940039198)) (node (node (lf 7046733833) (lf 7896125293534955274286) (lf 7046733833) (lf 7046733833)) (node (lf 15772262603) (lf 129754184122416) (lf 15772262603) (lf 15772262603)) (lf 7852433461) (lf 6420169582758764707864))) (node (node (node (lf 9597722763) (lf 7822131141761518780444) (lf 9597722763) (lf 9597722763)) (node (lf 7583834161) (lf 8265105227498765598796) (lf 7583834161) (lf 7583834161)) (lf 15101255833) (lf 3457325)) (node (node (lf 14161207443) (lf 7527046288075924013086) (lf 14161207443) (lf 14161207443)) (node (lf 499755) (lf 8560172030501967134728) (lf 499755) (lf 499755)) (lf 15638241445) (lf 3449251)) (node (node (lf 1279055281468375052) (lf 7527082324569524437036) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 680003) (lf 1343524) (lf 680003) (lf 680003)) (lf 13503521126143666995246) (lf 11677319203)) (node (node (lf 24741897609229) (lf 9372026949020989390894) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854109071898132676) (lf 9076843033735778336848) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 2089207) (lf 7526983234382605828120)))) (node (node (node (node (lf 1335435) (lf 7822203197156533583896) (lf 1335435) (lf 1335435)) (node (lf 6936768500368374268044) (lf 139650057355316) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 132506252353737) (lf 140204243271902)) (node (node (lf 112711552835717) (lf 8855220867485170778140) (lf 112711552835717) (lf 112711552835717)) (node (lf 31339638579237) (lf 9372026971011221946454) (lf 31339638579237) (lf 31339638579237)) (lf 15101305037) (lf 3178821)) (node (node (lf 99516339626117) (lf 7822230222052832739358) (lf 99516339626117) (lf 99516339626117)) (node (lf 4094009373) (lf 129751768203276) (lf 4094009373) (lf 4094009373)) (lf 7584161865) (lf 900809545872900120)) (node (node (lf 1368227) (lf 116559775957036) (lf 1368227) (lf 1368227)) (node (lf 963880284776317062) (lf 127556503011396) (lf 963880284776317062) (lf 963880284776317062)) (lf 13577312605488510795824) (lf 13422362691))) (node (node (node (lf 13221666949) (lf 109961363914776) (lf 13221666949) (lf 13221666949)) (node (lf 131403519221903) (lf 117660629778496) (lf 131403519221903) (lf 131403519221903)) (lf 1531270608053633044) (lf 3440913)) (node (node (lf 86871016292486) (lf 7527172387765978988572) (lf 86871016292486) (lf 86871016292486)) (node (lf 12416606375) (lf 81372987424776) (lf 12416606375) (lf 12416606375)) (lf 23623114832) (lf 3375457)) (node (node (lf 10268893331) (lf 112160789856286) (lf 10268893331) (lf 10268893331)) (node (lf 1581247) (lf 82473304375316) (lf 1581247) (lf 1581247)) (lf 7584194667) (lf 900827138327379996)) (node (node (lf 1035923583015338118) (lf 7379562416274619760686) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12101532530700077006856) (lf 6789194542823244169252) (lf 12101532530700077006856) (lf 12101532530700077006856)) (lf 1085497268139327664) (lf 15033983072))) (node (node (node (lf 204809) (lf 9371900836136794882072) (lf 204809) (lf 204809)) (node (lf 4362477615) (lf 131954818023496) (lf 4362477615) (lf 4362477615)) (lf 16577650899) (lf 3522845)) (node (node (lf 10035389090457404407816) (lf 8265096193911231774748) (lf 10035389090457404407816) (lf 10035389090457404407816)) (node (lf 4362543129) (lf 1114120) (lf 4362543129) (lf 4362543129)) (lf 1925315) (lf 3211631)) (node (node (lf 31337759285257) (lf 9371909846634584522782) (lf 31337759285257) (lf 31337759285257)) (node (lf 1441187618913452080) (lf 7305739397988488773654) (lf 1441187618913452080) (lf 1441187618913452080)) (lf 1080994218402152652) (lf 1080971123556745246)) (node (node (lf 10920724719606016802824) (lf 116559910174766) (lf 10920724719606016802824) (lf 10920724719606016802824)) (node (lf 59928551710789) (lf 8560181070686570725444) (lf 59928551710789) (lf 59928551710789)) (lf 16443547829) (lf 7526974227183351070744))) (node (node (node (lf 13624270987) (lf 9371657643955939688476) (lf 13624270987) (lf 13624270987)) (node (lf 132504104607917) (lf 9371954907919625748556) (lf 132504104607917) (lf 132504104607917)) (lf 1843413) (lf 3195187)) (node (node (lf 46731190509587) (lf 8264916051025648255006) (lf 46731190509587) (lf 46731190509587)) (node (lf 1414164371881738282) (lf 9076689871766028861448) (lf 1414164371881738282) (lf 1414164371881738282)) (lf 16443547813) (lf 3391869)) (node (node (lf 120958896808084) (lf 8264952087519248678956) (lf 120958896808084) (lf 120958896808084)) (node (lf 1728707) (lf 1359910) (lf 1728707) (lf 1728707)) (lf 132507192058031) (lf 878307492533633076)) (node (node (lf 59926403915789) (lf 8265006135112823734324) (lf 59926403915789) (lf 59926403915789)) (node (lf 8707854107422429315212) (lf 129757942218856) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2023669) (lf 8855148807692109463576))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 7527046284777389129752) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90673421238059478307602444) (lf 7822320306140008218676) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 62128917192781) (lf 1908921)) (node (node (lf 1946263557) (lf 7822194192156302082076) (lf 1946263557) (lf 1946263557)) (node (lf 131954281685164) (lf 139652204838996) (lf 131954281685164) (lf 131954281685164)) (lf 15101141145) (lf 3473723)) (node (node (lf 83418980840614172431630340) (lf 7527055295275178770462) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1564843) (lf 114358336749576) (lf 1564843) (lf 1564843)) (lf 6912794663) (lf 3539325)) (node (node (lf 157234323775510) (lf 7822284272944942678060) (lf 157234323775510) (lf 157234323775510)) (node (lf 125907840344261) (lf 130853695766576) (lf 125907840344261) (lf 125907840344261)) (lf 1080995317913796782) (lf 13087703092))) (node (node (node (lf 1409392645) (lf 7527082313574408159256) (lf 1409392645) (lf 1409392645)) (node (lf 8707709976289488437388) (lf 8855446060660679245876) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 1728595) (lf 3187075)) (node (node (lf 918828892453707914) (lf 98966515908636) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 64325255864357) (lf 76974940848136) (lf 64325255864357) (lf 64325255864357)) (lf 15101321431) (lf 3293515)) (node (node (lf 7822122132367603810436) (lf 7379562407478526738462) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12953559197) (lf 91268994875406) (lf 12953559197) (lf 12953559197)) (lf 132506789388489) (lf 1008913529116033048)) (node (node (lf 99517413499013) (lf 8265096202707324796972) (lf 99517413499013) (lf 99517413499013)) (node (lf 44535120453701) (lf 129755660517446) (lf 44535120453701) (lf 44535120453701)) (lf 132507192074417) (lf 13690830915))) (node (node (node (lf 9597689991) (lf 7822338305145354944536) (lf 9597689991) (lf 9597689991)) (node (lf 8781442908838841073806) (lf 9371900858127027437632) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 14832803989) (lf 3211543)) (node (node (lf 1006739465) (lf 112160655638556) (lf 1006739465) (lf 1006739465)) (node (lf 16577257623) (lf 82472499068936) (lf 16577257623) (lf 16577257623)) (lf 106994141370981130044981282) (lf 3514795)) (node (node (lf 14429659287) (lf 9371864810638310735902) (lf 14429659287) (lf 14429659287)) (node (lf 1564831) (lf 130851816718356) (lf 1564831) (lf 1564831)) (lf 7584194605) (lf 1080971123422527516)) (node (node (lf 3825524745) (lf 8265006131814288850990) (lf 3825524745) (lf 3825524745)) (node (lf 15638012101) (lf 114360350015526) (lf 15638012101) (lf 15638012101)) (lf 16577880275) (lf 17047249022))) (node (node (node (lf 900803497552822404) (lf 6346391615862070296604) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 7583703085) (lf 123158993305676) (lf 7583703085) (lf 7583703085)) (lf 135804116066455) (lf 3490079)) (node (node (lf 1543675923) (lf 9371909845535072895004) (lf 1543675923) (lf 1543675923)) (node (lf 1581241) (lf 96766150443016) (lf 1581241) (lf 1581241)) (lf 8929278100447367282850) (lf 3408241)) (node (node (lf 84122774184073) (lf 95669054717996) (lf 84122774184073) (lf 84122774184073)) (node (lf 106115624304824) (lf 8560226081394077073430) (lf 106115624304824) (lf 106115624304824)) (lf 1080994217999302828) (lf 11544059948)) (node (node (lf 11745468587) (lf 7896161322331974303790) (lf 11745468587) (lf 11745468587)) (node (lf 114912724082885) (lf 127556503011396) (lf 114912724082885) (lf 114912724082885)) (lf 69826975162455) (lf 8855139800492854706200)))) (node (node (node (node (lf 1335429) (lf 8264916047727113371672) (lf 1335429) (lf 1335429)) (node (lf 130303739125925) (lf 8265060178308352278580) (lf 130303739125925) (lf 130303739125925)) (lf 6510223433) (lf 25502318652)) (node (node (lf 5167751181) (lf 6641611578635998052380) (lf 5167751181) (lf 5167751181)) (node (lf 1482931) (lf 131956428636256) (lf 1482931) (lf 1482931)) (lf 23220338762) (lf 3375425)) (node (node (lf 99516339626131) (lf 8264925058224903012382) (lf 99516339626131) (lf 99516339626131)) (node (lf 4362575925) (lf 81373255860236) (lf 4362575925) (lf 4362575925)) (lf 16577847527) (lf 3506559)) (node (node (lf 122058542669974) (lf 8265042159511796252716) (lf 122058542669974) (lf 122058542669974)) (node (lf 8412670172896167502018) (lf 114361557975096) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1974385) (lf 12885426211))) (node (node (node (lf 10000343173) (lf 9371756720948718764056) (lf 10000343173) (lf 10000343173)) (node (lf 61026049777679) (lf 112163071557696) (lf 61026049777679) (lf 61026049777679)) (lf 14295916691) (lf 3326211)) (node (node (lf 2080497671) (lf 7527136358968959959068) (lf 2080497671) (lf 2080497671)) (node (lf 99517816152213) (lf 81372987424776) (lf 99517816152213) (lf 99517816152213)) (lf 14967038111) (lf 3424597)) (node (node (lf 1237015) (lf 7896071241543333707806) (lf 1237015) (lf 1237015)) (node (lf 1564735) (lf 114358739402766) (lf 1564735) (lf 1564735)) (lf 7315742763) (lf 1144021517937393688)) (node (node (lf 1026919682631049378) (lf 9371909854331165917228) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 44535120453641) (lf 130855843250256) (lf 44535120453641) (lf 44535120453641)) (lf 132507057660081) (lf 1080976068271767587))) (node (node (node (lf 10134610055) (lf 116558433779736) (lf 10134610055) (lf 10134610055)) (node (lf 1450033) (lf 8855446067257749012544) (lf 1450033) (lf 1450033)) (lf 9003002017000365523092) (lf 3424537)) (node (node (lf 5435940873) (lf 8855355975473992138780) (lf 5435940873) (lf 5435940873)) (node (lf 1107986675349635222) (lf 101164197019656) (lf 1107986675349635222) (lf 1107986675349635222)) (lf 1876163) (lf 3228003)) (node (node (lf 14429708439) (lf 131951999451166) (lf 14429708439) (lf 14429708439)) (node (lf 17114325151) (lf 7674737328758622568468) (lf 17114325151) (lf 17114325151)) (lf 7315497005) (lf 878307491057238046)) (node (node (lf 7046832165) (lf 109962840309806) (lf 7046832165) (lf 7046832165)) (node (lf 128107132035209) (lf 107763951239216) (lf 128107132035209) (lf 128107132035209)) (lf 7852679221) (lf 1144046259834699888))) (node (node (node (lf 1006739467) (lf 7379409283991684235292) (lf 1006739467) (lf 1006739467)) (node (lf 532529) (lf 8265096220299510841420) (lf 532529) (lf 532529)) (lf 1761493) (lf 3326251)) (node (node (lf 10134659219) (lf 6420241643651337650206) (lf 10134659219) (lf 10134659219)) (node (lf 12416622745) (lf 101164197019656) (lf 12416622745) (lf 12416622745)) (lf 6778560549) (lf 3252619)) (node (node (lf 828746454143238280) (lf 9371729710346070769708) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 565315) (lf 114360215797796) (lf 565315) (lf 565315)) (lf 69826572574767) (lf 1144008874291871788)) (node (node (lf 15772016811) (lf 9371909855430677545006) (lf 15772016811) (lf 15772016811)) (node (lf 114912724033677) (lf 114362497499206) (lf 114912724033677) (lf 114912724033677)) (lf 2023667) (lf 6641539518842936737816)))) (node (node (node (node (lf 1335431) (lf 7379481339386699038744) (lf 1335431) (lf 1335431)) (node (lf 103915728511117) (lf 117659824472116) (lf 103915728511117) (lf 103915728511117)) (lf 123709085556937) (lf 210015244697710)) (node (node (lf 112711552835723) (lf 7822203199355556839452) (lf 112711552835723) (lf 112711552835723)) (node (lf 1990835) (lf 9372026969911710318676) (lf 1990835) (lf 1990835)) (lf 1827019) (lf 3506497)) (node (node (lf 99516339658901) (lf 7379508364282998194206) (lf 99516339658901) (lf 99516339658901)) (node (lf 4094074925) (lf 101164465455116) (lf 4094074925) (lf 4094074925)) (lf 16577781927) (lf 783709901133471768)) (node (node (lf 352291) (lf 8265060173910305767468) (lf 352291) (lf 352291)) (node (lf 47833655336967) (lf 1507384) (lf 47833655336967) (lf 47833655336967)) (lf 62129856913489) (lf 954868679756480547))) (node (node (node (lf 11074117765) (lf 8265006119719660945432) (lf 11074117765) (lf 11074117765)) (node (lf 105015240155303) (lf 8855355995265201438784) (lf 105015240155303) (lf 105015240155303)) (lf 1744981) (lf 3514795)) (node (node (lf 96217938911371) (lf 8265006121918684200988) (lf 96217938911371) (lf 96217938911371)) (node (lf 9002857885867424759956) (lf 8559955857719852957704) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 23623114832) (lf 3424599)) (node (node (lf 47830836371463) (lf 7527172388865490616350) (lf 47830836371463) (lf 47830836371463)) (node (lf 4228243487) (lf 96766553096206) (lf 4228243487) (lf 4228243487)) (lf 16040943787) (lf 810733698323603484)) (node (node (lf 1368103) (lf 98967723868206) (lf 1368103) (lf 1368103)) (node (lf 57729259970569) (lf 1949806) (lf 57729259970569) (lf 57729259970569)) (lf 8892402629997261095088) (lf 14362001475))) (node (node (node (lf 13355901063) (lf 139648178307096) (lf 13355901063) (lf 13355901063)) (node (lf 62125695688749) (lf 116561655005256) (lf 62125695688749) (lf 62125695688749)) (lf 1540295949585891398) (lf 3440925)) (node (node (lf 5436219405) (lf 123155772080156) (lf 5436219405) (lf 5436219405)) (node (lf 4362543157) (lf 129751499767816) (lf 4362543157) (lf 4362543157)) (lf 1892547) (lf 3228009)) (node (node (lf 13745439023113) (lf 9371900839435329765406) (lf 13745439023113) (lf 13745439023113)) (node (lf 1441187619047702584) (lf 127553416003606) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 132507057823949) (lf 10603749406)) (node (node (lf 3825606665) (lf 8265060175009817395246) (lf 3825606665) (lf 3825606665)) (node (lf 13758980235) (lf 114361557975096) (lf 13758980235) (lf 13758980235)) (lf 16443662549) (lf 6641530511643681980440))) (node (node (node (lf 11476770955) (lf 7895918118056491204636) (lf 11476770955) (lf 11476770955)) (node (lf 106114751783085) (lf 8855401037858544992332) (lf 106114751783085) (lf 106114751783085)) (lf 1761481) (lf 3359023)) (node (node (lf 945853788350218387) (lf 94568603549726) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 516147) (lf 107761266884616) (lf 516147) (lf 516147)) (lf 15906676933) (lf 3187075)) (node (node (lf 103914386137229) (lf 98967589650476) (lf 103914386137229) (lf 103914386137229)) (node (lf 1614019) (lf 96768163708966) (lf 1614019) (lf 1614019)) (lf 140203907735787) (lf 11678277678)) (node (node (lf 26941055082509) (lf 7379562419573154644020) (lf 26941055082509) (lf 26941055082509)) (node (lf 8117504253868195217548) (lf 127557308317776) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 2023655) (lf 86871619387416)))) (node (node (node (node (lf 1597579) (lf 7895990173451506008088) (lf 1597579) (lf 1597579)) (node (lf 8707709976289488486564) (lf 7896161325630509187124) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 123159329734856) (lf 140204243271870)) (node (node (lf 112711552966797) (lf 9371729701549977747484) (lf 112711552966797) (lf 112711552966797)) (node (lf 31339638579221) (lf 9372026976508780085344) (lf 31339638579221) (lf 31339638579221)) (lf 15101304989) (lf 3162439)) (node (node (lf 117108525670533) (lf 7896017198347805163550) (lf 117108525670533) (lf 117108525670533)) (node (lf 499757) (lf 1146892) (lf 499757) (lf 499757)) (lf 13282160193960349040712) (lf 918841536568459288)) (node (node (lf 1400995) (lf 117659287601196) (lf 1400995) (lf 1400995)) (node (lf 1035937878814244998) (lf 129755526299716) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 132507192107241) (lf 13423370312))) (node (node (node (lf 13221798021) (lf 7822320290746845429784) (lf 13221798021) (lf 13221798021)) (node (lf 96218744414351) (lf 123158187999296) (lf 96218744414351) (lf 96218744414351)) (lf 1531287650685304852) (lf 3457297)) (node (node (lf 95667109314694) (lf 109961632350236) (lf 95667109314694) (lf 95667109314694)) (node (lf 12416606359) (lf 82472499068936) (lf 12416606359) (lf 12416606359)) (lf 23623114832) (lf 3408225)) (node (node (lf 87421443301511) (lf 7822338308443889827870) (lf 87421443301511) (lf 87421443301511)) (node (lf 12953575599) (lf 90169885884436) (lf 12953575599) (lf 12953575599)) (lf 7315742797) (lf 10940022812)) (node (node (lf 3288653861) (lf 7527136368864564609070) (lf 3288653861) (lf 3288653861)) (node (lf 13490512009) (lf 96768029491236) (lf 13490512009) (lf 13490512009)) (lf 7986913395) (lf 16107462768))) (node (node (node (lf 4899151881) (lf 8855401009271242670104) (lf 4899151881) (lf 4899151881)) (node (lf 62126769446959) (lf 139651399532616) (lf 62126769446959) (lf 62126769446959)) (lf 14430134423) (lf 3359007)) (node (node (lf 1225023082331226124) (lf 8855392004271011168284) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 12953526453) (lf 6789140484234552836104) (lf 12953526453) (lf 12953526453)) (lf 1925283) (lf 3244399)) (node (node (lf 10330428896601853558792) (lf 8855446048566051340318) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 106115691389105) (lf 7674674279463350894614) (lf 106115691389105) (lf 106115691389105)) (lf 1080994218402152620) (lf 1144003926154002462)) (node (node (lf 10920940896786848202760) (lf 117659421818926) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 59928820162629) (lf 108864805060676) (lf 59928820162629) (lf 59928820162629)) (lf 16443416757) (lf 85772107743256))) (node (node (node (lf 909820592747806859) (lf 6641602571436743295004) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 105564995961004) (lf 9372026965513663807564) (lf 105564995961004) (lf 105564995961004)) (lf 1745097) (lf 3277107)) (node (node (lf 29139004497941) (lf 8855211861385427648542) (lf 29139004497941) (lf 29139004497941)) (node (lf 1564861) (lf 108860778528776) (lf 1564861) (lf 1564861)) (lf 15369543845) (lf 3416479)) (node (node (lf 120958896808076) (lf 8855247897879028072492) (lf 120958896808076) (lf 120958896808076)) (node (lf 1613893) (lf 101166881374256) (lf 1613893) (lf 1613893)) (lf 140203907735727) (lf 900818886352863267)) (node (node (lf 90671650296583557193433100) (lf 8855301945472603127860) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 8707854109071898083468) (lf 130857453863016) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 2023657) (lf 9371657641756916432920))))) (node (node (node (node (node (lf 1106053) (lf 94568200896536) (lf 1106053) (lf 1106053)) (node (lf 97318390292645) (lf 8265042163909842763828) (lf 97318390292645) (lf 97318390292645)) (lf 6510223437) (lf 135256306679992)) (node (node (lf 3020005381) (lf 7895981168451274506268) (lf 3020005381) (lf 3020005381)) (node (lf 1466419) (lf 123159664394326) (lf 1466419) (lf 1466419)) (lf 1843353) (lf 3506491)) (node (node (lf 86321931657363) (lf 95668115193886) (lf 86321931657363) (lf 86321931657363)) (node (lf 1466539) (lf 9076842994153359736840) (lf 1466539) (lf 1466539)) (lf 16040927463) (lf 3359103)) (node (node (lf 157234323775502) (lf 8265006130714777223212) (lf 157234323775502) (lf 157234323775502)) (node (lf 112713432342661) (lf 1441840) (lf 112713432342661) (lf 112713432342661)) (lf 1144046262788374702) (lf 954862087988478004))) (node (node (node (lf 4630683653) (lf 98966247473176) (lf 4630683653) (lf 4630683653)) (node (lf 1433647) (lf 9371954894725486215220) (lf 1433647) (lf 1433647)) (lf 5839167571) (lf 3227907)) (node (node (lf 918828892453707908) (lf 8264952078723155656732) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 64325255864341) (lf 5460875831733246869512) (lf 64325255864341) (lf 64325255864341)) (lf 17114603743) (lf 3178833)) (node (node (lf 7822230220957885309074) (lf 7527136360068471586846) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12685058221) (lf 96766553096206) (lf 12685058221) (lf 12685058221)) (lf 16175145161) (lf 1080947480969109528)) (node (node (lf 125906229502117) (lf 9371900847131911159852) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729259987013) (lf 1622086) (lf 57729259987013) (lf 57729259987013)) (lf 132507191877809) (lf 13691805772))) (node (node (node (lf 10134560903) (lf 8265060162915189489688) (lf 10134560903) (lf 10134560903)) (node (lf 8781505959783715651726) (lf 8265105220901695832128) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 16443416773) (lf 3277079)) (node (node (lf 3288457229) (lf 7822338307344378200092) (lf 3288457229) (lf 3288457229)) (node (lf 855785096216887446) (lf 90169080578056) (lf 855785096216887446) (lf 855785096216887446)) (lf 1892581) (lf 3539297)) (node (node (lf 10671546515) (lf 116558836432926) (lf 10671546515) (lf 10671546515)) (node (lf 2089151) (lf 134150351650836) (lf 2089151) (lf 2089151)) (lf 62129722466349) (lf 1144021518205829148)) (node (node (lf 7046897703) (lf 8855301942174068244526) (lf 7046897703) (lf 7046897703)) (node (lf 13490495625) (lf 127554489745446) (lf 13490495625) (lf 13490495625)) (lf 16577880243) (lf 1008922877850550356))) (node (node (node (lf 109960357789828) (lf 6420178592157042720796) (lf 109960357789828) (lf 109960357789828)) (node (lf 4362477613) (lf 131955086458956) (lf 4362477613) (lf 4362477613)) (lf 9076798001593970114710) (lf 3522847)) (node (node (lf 3422724115) (lf 8855446047466539712540) (lf 3422724115) (lf 3422724115)) (node (lf 1515673) (lf 7305739390291907379208) (lf 1515673) (lf 1515673)) (lf 7047258149) (lf 3482023)) (node (node (lf 101715094462601) (lf 7895990184446622285868) (lf 101715094462601) (lf 101715094462601)) (node (lf 106115624304816) (lf 91270471270436) (lf 106115624304816) (lf 106115624304816)) (lf 1957999) (lf 11543273516)) (node (node (lf 11611234443) (lf 9371900848231422787630) (lf 11611234443) (lf 11611234443)) (node (lf 130306155323595) (lf 8560226107782356140102) (lf 130306155323595) (lf 130306155323595)) (lf 1684411689229664342) (lf 9371648634557661675544)))) (node (node (node (node (lf 1597573) (lf 8855211858086892765208) (lf 1597573) (lf 1597573)) (node (lf 103915728511141) (lf 8855355988668131672116) (lf 103915728511141) (lf 103915728511141)) (lf 7583965257) (lf 25502253116)) (node (node (lf 42334217805837) (lf 7084333436405832597532) (lf 42334217805837) (lf 42334217805837)) (node (lf 12148170899) (lf 139653010145376) (lf 12148170899) (lf 12148170899)) (lf 1827037) (lf 3408193)) (node (node (lf 117108525670547) (lf 8855220868584682405918) (lf 117108525670547) (lf 117108525670547)) (node (lf 4362575917) (lf 90169349013516) (lf 4362575917) (lf 4362575917)) (lf 16040911047) (lf 3539327)) (node (node (lf 122058542669966) (lf 9371846803936382615596) (lf 122058542669966) (lf 122058542669966)) (node (lf 7822338331541218279556) (lf 127555697705016) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 62129856946281) (lf 12886237248))) (node (node (node (lf 11074084997) (lf 7527136356769936703512) (lf 11074084997) (lf 11074084997)) (node (lf 91276186993368266130636814) (lf 7822338327135587500096) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (lf 16309215443) (lf 3416479)) (node (node (lf 3154239495) (lf 105563585773596) (lf 3154239495) (lf 3154239495)) (node (lf 103915996881045) (lf 7231790284410349322248) (lf 103915996881045) (lf 103915996881045)) (lf 17114587295) (lf 3539285)) (node (node (lf 47830433718291) (lf 8265006123018195828766) (lf 47830433718291) (lf 47830433718291)) (node (lf 4362592303) (lf 127552879132686) (lf 4362592303) (lf 4362592303)) (lf 7449960523) (lf 878288799225069596)) (node (node (lf 1026915284114751620) (lf 8855446056262632734764) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729259986953) (lf 1704016) (lf 57729259986953) (lf 57729259986953)) (lf 132506789224625) (lf 1080976073842098252))) (node (node (node (lf 11208351879) (lf 117657945423896) (lf 11208351879) (lf 11208351879)) (node (lf 3288719405) (lf 9371954901322555981888) (lf 3288719405) (lf 3288719405)) (lf 1761367) (lf 3473689)) (node (node (lf 5436219407) (lf 9371864809538799108124) (lf 5436219407) (lf 5436219407)) (node (lf 1107989974287171734) (lf 107761266884616) (lf 1107989974287171734) (lf 1107989974287171734)) (lf 1876131) (lf 3260771)) (node (node (lf 14429642887) (lf 139648580960286) (lf 14429642887) (lf 14429642887)) (node (lf 1581121) (lf 8560181044298291658772) (lf 1581121) (lf 1581121)) (lf 110016382146554406048989228) (lf 900827138461597726)) (node (node (lf 3825508361) (lf 7896107279136445759534) (lf 3825508361) (lf 3825508361)) (node (lf 8560226109437932765320) (lf 108863462883376) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 7852564565) (lf 5829873772398985314328))) (node (node (node (lf 2885787659) (lf 7526983236581629083676) (lf 2885787659) (lf 2885787659)) (node (lf 7583834161) (lf 8855392030659290234956) (lf 7583834161) (lf 7583834161)) (lf 14430150809) (lf 3375405)) (node (node (lf 12013707411) (lf 6641602572536254922782) (lf 12013707411) (lf 12013707411)) (node (lf 12953526425) (lf 7305793433487435923464) (lf 12953526425) (lf 12953526425)) (lf 15906709733) (lf 3277175)) (node (node (lf 156134677913620) (lf 7084360466799689891884) (lf 156134677913620) (lf 156134677913620)) (node (lf 581699) (lf 127554355527716) (lf 581699) (lf 581699)) (lf 69826438324271) (lf 1144021519279570988)) (node (node (lf 8633859947400709554314) (lf 8855446057362144362542) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 121510062301325) (lf 9076843028238220197958) (lf 121510062301325) (lf 121510062301325)) (lf 17114783975) (lf 7084261376612771282968)))) (node (node (node (node (lf 1597575) (lf 7527055291976643887128) (lf 1597575) (lf 1597575)) (node (lf 130304812884133) (lf 123157382692916) (lf 130304812884133) (lf 130304812884133)) (lf 132505178579145) (lf 210015244697662)) (node (node (lf 95118293049477) (lf 7895990175650529263644) (lf 95118293049477) (lf 95118293049477)) (node (lf 16308920467) (lf 8855446079352376918102) (lf 16308920467) (lf 16308920467)) (lf 1728715) (lf 3522881)) (node (node (lf 117108525703317) (lf 7527082316872943042590) (lf 117108525703317) (lf 117108525703317)) (node (lf 4094074909) (lf 114358605185036) (lf 4094074909) (lf 4094074909)) (lf 15503777959) (lf 810737553325326360)) (node (node (lf 417827) (lf 8855355984270085161004) (lf 417827) (lf 417827)) (node (lf 12027736542807803314182) (lf 108864805060676) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 62129722695761) (lf 954870336271843392))) (node (node (node (lf 13221601413) (lf 8855301930079440338968) (lf 13221601413) (lf 13221601413)) (node (lf 97318524477583) (lf 9371864829330008408128) (lf 97318524477583) (lf 97318524477583)) (lf 64327135043605) (lf 3547567)) (node (node (lf 96217938911367) (lf 8855301932278463594524) (lf 96217938911367) (lf 96217938911367)) (node (lf 9002839869819446395028) (lf 8781316786604770230280) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 23623114832) (lf 3391835)) (node (node (lf 10256777027746147745798) (lf 109961766567966) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 8523341871) (lf 114358739402766) (lf 8523341871) (lf 8523341871)) (lf 1071986469458493610) (lf 878300893853155356)) (node (node (lf 11745419399) (lf 7896017207143898185774) (lf 11745419399) (lf 11745419399)) (node (lf 57729796874249) (lf 1998964) (lf 57729796874249) (lf 57729796874249)) (lf 1085498367919390896) (lf 14362894422))) (node (node (node (lf 13356032135) (lf 8265096191712208519192) (lf 13356032135) (lf 13356032135)) (node (lf 4362477615) (lf 117661166649416) (lf 4362477615) (lf 4362477615)) (lf 1540278906820018198) (lf 3473693)) (node (node (lf 1225005487863463944) (lf 131951865233436) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 35737953542169) (lf 130851011411976) (lf 35737953542169) (lf 35737953542169)) (lf 1892515) (lf 3244397)) (node (node (lf 31337759301653) (lf 8265105202209998159902) (lf 31337759301653) (lf 31337759301653)) (node (lf 1441187619047702576) (lf 130851950936086) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 132507057823917) (lf 13087522846)) (node (node (lf 7046897713) (lf 8855355985369596788782) (lf 7046897713) (lf 7046897713)) (node (lf 1053954476615417994) (lf 129754720993336) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 16443662517) (lf 7084252369413516525592))) (node (node (node (lf 13624254603) (lf 8264852999531353325596) (lf 13624254603) (lf 13624254603)) (node (lf 132503030849709) (lf 9371909871923351961676) (lf 132503030849709) (lf 132503030849709)) (lf 1761433) (lf 3457327)) (node (node (lf 1220629) (lf 7822194193255813709854) (lf 1220629) (lf 1220629)) (node (lf 516139) (lf 7674737322161552801800) (lf 516139) (lf 516139)) (lf 15906676901) (lf 3219847)) (node (node (lf 103364630315148) (lf 7822230229749414133804) (lf 103364630315148) (lf 103364630315148)) (node (lf 1630403) (lf 101166210285606) (lf 1630403) (lf 1630403)) (lf 132507192090799) (lf 13087653934)) (node (node (lf 59926672416805) (lf 7527136372163099492404) (lf 59926672416805) (lf 59926672416805)) (node (lf 8707800064226900869260) (lf 129756331606096) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 2023639) (lf 7822131139562495524888)))) (node (node (node (node (lf 1335443) (lf 9371729699350954491928) (lf 1335443) (lf 1335443)) (node (lf 8707655931444491223180) (lf 8265105214304626065460) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 131955422757064) (lf 140204243140798)) (node (node (lf 774704907278172292) (lf 7084360458003596869660) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 64325255864371) (lf 5460866824533992112136) (lf 64325255864371) (lf 64325255864371)) (lf 14832804045) (lf 3293511)) (node (node (lf 117110136348821) (lf 8264952079822667284510) (lf 117110136348821) (lf 117110136348821)) (node (lf 499741) (lf 8707800028486463782924) (lf 499741) (lf 499741)) (lf 16175145191) (lf 10200834072)) (node (node (lf 1466531) (lf 123156845821996) (lf 1466531) (lf 1466531)) (node (lf 8486466154191170060422) (lf 1605700) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 132507192107217) (lf 954873083104755784))) (node (node (node (lf 4764803079) (lf 8265042148516679974936) (lf 4764803079) (lf 4764803079)) (node (lf 131403384938639) (lf 131954281152576) (lf 131403384938639) (lf 131403384938639)) (lf 14295916741) (lf 3522833)) (node (node (lf 95668115988618) (lf 7822320292945868685340) (lf 95668115988618) (lf 95668115988618)) (node (lf 12819308711) (lf 7305586267904576503816) (lf 12819308711) (lf 12819308711)) (lf 15101321425) (lf 3440993)) (node (node (lf 10671562903) (lf 7896125284738862252062) (lf 10671562903) (lf 10671562903)) (node (lf 12953575583) (lf 96766955749396) (lf 12953575583) (lf 12953575583)) (lf 7315742765) (lf 10469531676)) (node (node (lf 3825524773) (lf 105564793733166) (lf 3825524773) (lf 3825524773)) (node (lf 128106595147913) (lf 101166076067876) (lf 128106595147913) (lf 128106595147913)) (lf 7852679219) (lf 16107044931))) (node (node (node (lf 598025) (lf 9371909843336049639448) (lf 598025) (lf 598025)) (node (lf 7583703087) (lf 8855401035659521736776) (lf 7583703087) (lf 7583703087)) (lf 14967038151) (lf 3408159)) (node (node (lf 1225023082331226120) (lf 9371900838335818137628) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 12416622745) (lf 90169080578056) (lf 12416622745) (lf 12416622745)) (lf 1990851) (lf 3285391)) (node (node (lf 1261021641035644936) (lf 9371954882630858309662) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 106115557171377) (lf 101165136543766) (lf 106115557171377) (lf 106115557171377)) (lf 8855504637150434525356) (lf 878307491996762156)) (node (node (lf 1400875) (lf 123156980039726) (lf 1400875) (lf 1400875)) (node (lf 44535388872717) (lf 8560226106682844512324) (lf 44535388872717) (lf 44535388872717)) (lf 1103514964915290292) (lf 7822122132363240767512))) (node (node (node (lf 1155085) (lf 7084324429206577840156) (lf 1155085) (lf 1155085)) (node (lf 131953275027628) (lf 117661971955796) (lf 131953275027628) (lf 131953275027628)) (lf 14295834777) (lf 3424565)) (node (node (lf 46731190542357) (lf 9371720695450234617886) (lf 46731190542357) (lf 46731190542357)) (node (lf 1548467) (lf 8560226073697495678984) (lf 1548467) (lf 1548467)) (lf 9003074085041038983332) (lf 3441021)) (node (node (lf 990895282651824268) (lf 9371756731943835041836) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 97926681079912863791333380) (lf 107763951239216) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 140203773485231) (lf 900818892459933748)) (node (node (lf 90673421238059478307651620) (lf 9371810779537410097204) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1712209) (lf 130857722298476) (lf 1712209) (lf 1712209)) (lf 2023609) (lf 6420241640352802766872))))) (node (node (node (node (node (lf 1138821) (lf 7822194189957278826520) (lf 1138821) (lf 1138821)) (node (lf 97318390292621) (lf 112162266251316) (lf 97318390292621) (lf 97318390292621)) (lf 7583965261) (lf 25502318700)) (node (node (lf 3020136461) (lf 8855211860285916020764) (lf 3020136461) (lf 3020136461)) (node (lf 3557187603) (lf 131955757547606) (lf 3557187603) (lf 3557187603)) (lf 1646745) (lf 3522875)) (node (node (lf 99516071190675) (lf 7822203200455068467230) (lf 99516071190675) (lf 99516071190675)) (node (lf 104466222563498) (lf 127552476479496) (lf 104466222563498) (lf 104466222563498)) (lf 15638257863) (lf 3383707)) (node (node (lf 104464276177038) (lf 109962706092076) (lf 104464276177038) (lf 104464276177038)) (node (lf 125908377247941) (lf 107764488110136) (lf 125908377247941) (lf 125908377247941)) (lf 1144046262788341934) (lf 1008913530995081268))) (node (node (node (lf 4630814725) (lf 8264952076524132401176) (lf 4630814725) (lf 4630814725)) (node (lf 26941189349391) (lf 9372026952319524274228) (lf 26941189349391) (lf 26941189349391)) (lf 5839151123) (lf 3260675)) (node (node (lf 1171471) (lf 8855247889082935050268) (lf 1171471) (lf 1171471)) (node (lf 64324987297813) (lf 78074452492296) (lf 64324987297813) (lf 64324987297813)) (lf 15101321375) (lf 3244369)) (node (node (lf 7822230218758660702340) (lf 105563719991326) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12685058205) (lf 101164599672846) (lf 12685058205) (lf 12685058205)) (lf 1080992019110461640) (lf 1143997876691820568)) (node (node (lf 125906229436549) (lf 8265105209906579554348) (lf 125906229436549) (lf 125906229436549)) (node (lf 40136939708425) (lf 127557308317776) (lf 40136939708425) (lf 40136939708425)) (lf 132507057856721) (lf 954875284275494988))) (node (node (node (lf 11208302727) (lf 8855355973274968883224) (lf 11208302727) (lf 11208302727)) (node (lf 8781505959783715618958) (lf 8855401031261475225664) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 14295802005) (lf 3326231)) (node (node (lf 5435940877) (lf 7896125283639350624284) (lf 5435940877) (lf 5435940877)) (node (lf 1107989974287270054) (lf 91268592222216) (lf 1107989974287270054) (lf 1107989974287270054)) (lf 1925349) (lf 3162467)) (node (node (lf 14429642899) (lf 117658348077086) (lf 14429642899) (lf 14429642899)) (node (lf 12819226783) (lf 1212436) (lf 12819226783) (lf 12819226783)) (lf 7315693645) (lf 878296495940796446)) (node (node (lf 7046750217) (lf 9371810776238875213870) (lf 7046750217) (lf 7046750217)) (node (lf 128106595131529) (lf 129753513033766) (lf 128106595131529) (lf 128106595131529)) (lf 1108019665060905138) (lf 1144030866671910996))) (node (node (node (lf 109961364447366) (lf 6641539521041959993372) (lf 109961364447366) (lf 109961364447366)) (node (lf 62126769446957) (lf 139651667968076) (lf 62126769446957) (lf 62126769446957)) (lf 15101255893) (lf 3457321)) (node (node (lf 3422740499) (lf 9371954881531346681884) (lf 3422740499) (lf 3422740499)) (node (lf 106115288703129) (lf 7674674271766769500168) (lf 106115288703129) (lf 106115288703129)) (lf 7852630117) (lf 3211639)) (node (node (lf 10268893321) (lf 8264925065921484406828) (lf 10268893321) (lf 10268893321)) (node (lf 106115624272048) (lf 96768029491236) (lf 106115624272048) (lf 106115624272048)) (lf 69826572574827) (lf 13087637548)) (node (node (lf 15772000427) (lf 8265105211006091182126) (lf 15772000427) (lf 15772000427)) (node (lf 114912724082829) (lf 8707800060372300988486) (lf 114912724082829) (lf 114912724082829)) (lf 17114783987) (lf 6346391613663047041048)))) (node (node (node (node (lf 1138823) (lf 9371720692151699734552) (lf 1138823) (lf 1138823)) (node (lf 97318390243469) (lf 9371864822732938641460) (lf 97318390243469) (lf 97318390243469)) (lf 7584096337) (lf 208914994790460)) (node (node (lf 95118293049483) (lf 7527055294175667142684) (lf 95118293049483) (lf 95118293049483)) (node (lf 16308936883) (lf 8265105231896812109908) (lf 16308936883) (lf 16308936883)) (lf 1810635) (lf 3440961)) (node (node (lf 117110136283283) (lf 9371729702649489375262) (lf 117110136283283) (lf 117110136283283)) (node (lf 4362575901) (lf 91268860657676) (lf 4362575901) (lf 4362575901)) (lf 16040911015) (lf 878288798956634136)) (node (node (lf 999903581552427150) (lf 112161729380396) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 8412634141899923931268) (lf 129754720993336) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 62129856946257) (lf 12885450816))) (node (node (node (lf 13221568645) (lf 105563317338136) (lf 13221568645) (lf 13221568645)) (node (lf 91277957943850287122169870) (lf 7896125303430559924288) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 16309182611) (lf 3449251)) (node (node (lf 3154370575) (lf 7822284264148849655836) (lf 3154370575) (lf 3154370575)) (node (lf 6936804533563976614036) (lf 7305577260705321746440) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 1144037465621446814) (lf 3359063)) (node (node (lf 47830836387863) (lf 8855301933377975222302) (lf 47830836387863) (lf 47830836387863)) (node (lf 4362592287) (lf 130851414065166) (lf 4362592287) (lf 4362592287)) (lf 16040960235) (lf 878296495806578716)) (node (node (lf 1026919682161262724) (lf 9371954890327439704108) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 57729796874309) (lf 1900648) (lf 57729796874309) (lf 57729796874309)) (lf 1085498367919587536) (lf 1144026468625399884))) (node (node (node (lf 13355835527) (lf 123155503644696) (lf 13355835527) (lf 13355835527)) (node (lf 35737416622125) (lf 112163608428616) (lf 35737416622125) (lf 35737416622125)) (lf 65426781003799) (lf 3375389)) (node (node (lf 3288440841) (lf 116558702215196) (lf 3288440841) (lf 3288440841)) (node (lf 1107989973884518550) (lf 114358336749576) (lf 1107989973884518550) (lf 1107989973884518550)) (lf 1925351) (lf 3309923)) (node (node (lf 7895918115861830975622) (lf 8265096195010743402526) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11806208975238779568176) (lf 8560226080294565445652) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 132507057873101) (lf 918841536971112478)) (node (node (lf 7046897701) (lf 112161863598126) (lf 7046897701) (lf 7046897701)) (node (lf 12175328511995280900106) (lf 114361021104176) (lf 12175328511995280900106) (lf 12175328511995280900106)) (lf 7852564533) (lf 6346382606463792283672))) (node (node (node (lf 5033287691) (lf 86871887822876) (lf 5033287691) (lf 5033287691)) (node (lf 925745) (lf 9371900864724097204300) (lf 925745) (lf 925745)) (lf 1843415) (lf 3391789)) (node (node (lf 14161191059) (lf 7084324430306089467934) (lf 14161191059) (lf 14161191059)) (node (lf 516157) (lf 7674728314962298044424) (lf 516157) (lf 516157)) (lf 15638241477) (lf 3342711)) (node (node (lf 156134677913612) (lf 7379508371979579588652) (lf 156134677913612) (lf 156134677913612)) (node (lf 614467) (lf 129753378816036) (lf 614467) (lf 614467)) (lf 69826438291503) (lf 900815587817930787)) (node (node (lf 1417261) (lf 9371954891426951331886) (lf 1417261) (lf 1417261)) (node (lf 130306960629957) (lf 127556637229126) (lf 130306960629957) (lf 130306960629957)) (lf 17114783959) (lf 7379409281792660979736)))) (node (node (node (node (lf 1204363) (lf 95667712540696) (lf 1204363) (lf 1204363)) (node (lf 130303739076749) (lf 131953475846196) (lf 130303739076749) (lf 130303739076749)) (lf 132506252353741) (lf 210015244632126)) (node (node (lf 112710479093893) (lf 8264925057125391384604) (lf 112710479093893) (lf 112710479093893)) (node (lf 1482805) (lf 9371954913417183887446) (lf 1482805) (lf 1482805)) (lf 122060556353738) (lf 3547567)) (node (node (lf 99516071190661) (lf 98966650126366) (lf 99516071190661) (lf 99516071190661)) (node (lf 499765) (lf 127552744914956) (lf 499765) (lf 499765)) (lf 9076870068535266164902) (lf 878307490654584856)) (node (node (lf 1351843) (lf 9371864818334892130348) (lf 1351843) (lf 1351843)) (node (lf 1035945575462789314) (lf 114362363281476) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 62129722499121) (lf 918844288233209928))) (node (node (node (lf 11074183301) (lf 9371810764144247308312) (lf 11074183301) (lf 11074183301)) (node (lf 131403519221927) (lf 116561118134336) (lf 131403519221927) (lf 131403519221927)) (lf 1531287650685304900) (lf 3408145)) (node (node (lf 783713206178758790) (lf 9371810766343270563868) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 9002857885867424645268) (lf 9076464691784659927048) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 2883681) (lf 3318163)) (node (node (lf 87421443301523) (lf 7896107270340352737310) (lf 87421443301523) (lf 87421443301523)) (node (lf 8523341855) (lf 7674521155976508391444) (lf 8523341855) (lf 8523341855)) (lf 1941613) (lf 878307490923020316)) (node (node (lf 15503581351) (lf 8264952088618760306734) (lf 15503581351) (lf 15503581351)) (node (lf 99135754491495030974873608) (lf 2015350) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (lf 1085498367650955440) (lf 15033172035))) (node (node (node (lf 1677795335) (lf 8855392002071987912728) (lf 1677795335) (lf 1677795335)) (node (lf 401455) (lf 123158724870216) (lf 401455) (lf 401455)) (lf 14430134471) (lf 3490077)) (node (node (lf 1225023080049508360) (lf 139648446742556) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 3825639449) (lf 134149546344456) (lf 3825639449) (lf 3825639449)) (lf 1990891) (lf 3342701)) (node (node (lf 31337759301641) (lf 8855401012569777553438) (lf 31337759301641) (lf 31337759301641)) (node (lf 1441187619047669808) (lf 1228822) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 132507057627309) (lf 954870333990141982)) (node (node (lf 7046897673) (lf 9371864819434403758126) (lf 7046897673) (lf 7046897673)) (node (lf 1679437) (lf 7674737355146901635140) (lf 1679437) (lf 1679437)) (lf 16443547861) (lf 7379400274593406222360))) (node (node (node (lf 11476787339) (lf 8855148809891132719132) (lf 11476787339) (lf 11476787339)) (node (lf 132504104607919) (lf 8855446073854818779212) (lf 132504104607919) (lf 132504104607919)) (lf 15101239497) (lf 3506479)) (node (node (lf 29138736029715) (lf 7895981169550786134046) (lf 29138736029715) (lf 29138736029715)) (node (lf 417835) (lf 8560181037701221892104) (lf 417835) (lf 417835)) (lf 16443547845) (lf 3375485)) (node (node (lf 120956816359564) (lf 7896017206044386557996) (lf 120956816359564) (lf 120956816359564)) (node (lf 1663171) (lf 127554489745446) (lf 1663171) (lf 1663171)) (lf 140203907735783) (lf 1144009973803499566)) (node (node (lf 59926672416781) (lf 105565196386356) (lf 59926672416781) (lf 59926672416781)) (node (lf 8707854109071898132620) (lf 130855843250256) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 17114783959) (lf 7895918115857467949080)))) (node (node (node (node (lf 1597587) (lf 7084360455804573614104) (lf 1597587) (lf 1597587)) (node (lf 8707709976289488486540) (lf 8855401024664405458996) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 131956429430988) (lf 140203706269886)) (node (node (lf 918820095354028164) (lf 7379508363183486566428) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 64324987412501) (lf 76974940848136) (lf 64324987412501) (lf 64324987412501)) (lf 14832803997) (lf 3457353)) (node (node (lf 117110136283269) (lf 8855247890182446678046) (lf 117110136283269) (lf 117110136283269)) (node (lf 12953559221) (lf 82472901722126) (lf 12953559221) (lf 12953559221)) (lf 132506789404873) (lf 10201096216)) (node (node (lf 1351717) (lf 131952938975276) (lf 1351717) (lf 1351717)) (node (lf 1035945575395639430) (lf 114362497499206) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 132507192107185) (lf 1080973874818842696))) (node (node (node (lf 1543626759) (lf 8855337958876459368472) (lf 1543626759) (lf 1543626759)) (node (lf 7010555477762724118670) (lf 139650862661696) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 14295916693) (lf 3358995)) (node (node (lf 95668115988614) (lf 7896107269240841109532) (lf 95668115988614) (lf 95668115988614)) (node (lf 12416508055) (lf 7674521149379438624776) (lf 12416508055) (lf 12416508055)) (lf 15101305041) (lf 3473761)) (node (node (lf 118208171548823) (lf 8265060166213724373022) (lf 118208171548823) (lf 118208171548823)) (node (lf 17114341567) (lf 101165002326036) (lf 17114341567) (lf 17114341567)) (lf 7584194661) (lf 13087506460)) (node (node (lf 2617548809) (lf 7822284274044454305838) (lf 2617548809) (lf 2617548809)) (node (lf 14027399365) (lf 127554355527716) (lf 14027399365) (lf 14027399365)) (lf 7718199347) (lf 16107724912))) (node (node (node (lf 4899151881) (lf 9371954879332323426328) (lf 4899151881) (lf 4899151881)) (node (lf 4362477613) (lf 116561923440716) (lf 4362477613) (lf 4362477613)) (lf 14430036119) (lf 3440927)) (node (node (lf 1225023082331209736) (lf 8265105201110486532124) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 1515701) (lf 91268592222216) (lf 1515701) (lf 1515701)) (lf 1990819) (lf 3309935)) (node (node (lf 1261038683667218440) (lf 7084333445201925619756) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 869299194305118384) (lf 7674737329858134196246) (lf 869299194305118384) (lf 869299194305118384)) (lf 1080994218401956012) (lf 900827139401121836)) (node (node (lf 3154485291) (lf 131953073193006) (lf 3154485291) (lf 3154485291)) (node (lf 59928820162573) (lf 8707800059272789360708) (lf 59928820162573) (lf 59928820162573)) (lf 2023543) (lf 7895909108658213191704))) (node (node (node (lf 3020005387) (lf 7527046286976412385308) (lf 3020005387) (lf 3020005387)) (node (lf 1080969475564880044) (lf 123159530176596) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 1745049) (lf 3359035)) (node (node (lf 46732801155093) (lf 6641611579735509680158) (lf 46732801155093) (lf 46732801155093)) (node (lf 1548459) (lf 8707800026287440527368) (lf 1548459) (lf 1548459)) (lf 7047274567) (lf 3473789)) (node (node (lf 1302559) (lf 7527136367765052981292) (lf 1302559) (lf 1302559)) (node (lf 97926681115943859833552900) (lf 114361021104176) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 1144046262788374758) (lf 900827139937992756)) (node (node (lf 90673421184014633310388236) (lf 7527172400960118521908) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (lf 53331750395977) (lf 2007273) (lf 6641602569237720039448))))))
set_option maxRecDepth 524288 in
private def p21489 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x182350c4a118810dfe1b5837e8d2f0d1c61b46598d2e196231ec6970c791a2636186c08c4f1a2431345038d12140a335c6b70cd518a635b86288d3b1adc34e469f8dca1a7a333c6e50ccd18ee372863a89171bec245463f8df618fa074c70701d118ae36e862a8d0b1b7437643cf8dd60f3a341c6eb0d4d0a2637a828889871b4426146818d9e130a33dc6cd098519e636584c289171ad424543cf8d420f3a335c6a3079d0be634282f88cd31a0c17c463f8d020be2144c679051118ae33d828883c319a40f046278cd60782074c63f01d1000e31380028c4b189400146298c52000a281c62b0005135e26b855a88b714341cb41b1832e06c21bcc37908b5010602085028a630ddc2984c8b86e6322a622c33b18890fbe1b983ee98ff0dcc63f41ed833607b21eac37707a906be0cb81ae8357065c0d541ad832e06b21c6c37307190e761ba839c88630de421841a9832e06a2682c31d0c150e3e1b9838e87170dcc1c544638a22118a681c345193534061828303058d06e601084d3037133fe09b80208447127c093421d843a0bfc1114cfd802e027267dc50d073530be1a08c2e8caf195c17c86c30d090ae615c8306859b00bc1e282cc990312a46404cf980f202ea67bc061000e02ea2b1c4a10ac510de21b86bb0d531bec3544ca198760d3a630cca1092e03c421846ef80aa3182364c4ff072910fe21f849688c70dd402984630739191e2b884c30db21bd436440018a0214a42f286e70dde1bd434486c90c8e130c00081348db71bac36d43c389de0f0a67ac4a509810f0e22383c28cff1c1c33f82f899e70cfc1b24cf18bea0b2a677c02b00c10e461b9839099db127c0bb4ceb898e160a674c5290a99179e2f384e299cf1bd436484c299cb14bc2c143c386e60f0a671c6510cb933860f58306878700e41e1839082d305a40334ca389260fc2332c0550cc9161e1b98586859b059c65142cb85960c041664645800a053a1cbc375072d0ade36e8644856b0adc17e82b499bf185460b818299bb0c4418d896c99b7123466cc3450c3931e62f88c7899af335c66c8b6d039a2e3266cc1d103ae2da266bcad11596073c5624cd5976a2dc41538b4699a72aac56b82a7158933460cb80330351333e1978c908ac7005c0488c248abf158c263855e999b022c64b854b0402332e37f86718dca19c2664c851080e21020d8c4fb0361331e17d8cc5894e063258ec08b1639330e1a082c4998303ac0a74cbf881e101c5314cbd81d6049a65dc071017532e603880a0821b043465c46e386761b8a343c2f90d2e1a1a65cc49f02f132de038809e996b10a42e34cb380e202e2658c19b03ca0082657c33b06bd32b600984e28a07140c1cac36d072932ae11b858299530a2c1834ca78072048a652c1990a1e138a22dc0f108b610c2352c69b0d491bc60f1823e8d571bc435546f986e60f14017839086a30cb41a8462d8df218b4379c6bb096d0df61b5837c8d371bcc34d4ca3808a018a304c3170c1132862e08496993f03ac09140a5895a0d2c30f40a38146001c0524c9d880a036a363c3430d8d324664884b6993712a42fb861c9933149420a85b898db0cb46364c978636152c3064c958622324e25c8c9186aa323e36086c30d25323625283688dc7078c13982448c5f15043714369867e187a1b3c62f0cbd04a613b85b0824b0494004812880d30da417d836680cf01a40028066991700e41c645318a620f52644c5e70c3a12442e34c878972321630b8c83982a1ae2622c2731889192e378864a99030d243104c7f89de0e2a63ec199037131ee0cc8515037131e61a2861a98ef066428481b898eb0a4c1834c7385160b1a638c039024d31b6188835487df13cc1f7838a81db03b41834233846608c4183439986ea0e621cdc3750735319e2868515048119961ba8c6c8c6b199425c86350d89196e633865a98df15941224c6d8a2a0e6a635c49b180d31a6194835898cf1c1c35c4c65823604340104359893e0d621cfc375073d318e35984b898c30dd428a839e98bf126420983f298bb0c841b146418dba190236ac6eb0da9316e24c83f28d5f1c1c3574c598ca21aea337c6fb0cdd1ace61086ba8c5f18bc3594c5789423156191817a98a70c8461e4c0989423022628c52f0ab51b8637085988cfb19f437886fc989f078c1204c4d898a131c2bf4c4b8c661c02382c07d0a6e30f2370c7050e0e1b82624c0591591311e18c8c30988b0c841af4c43859e0c141244c41812e05ea61fc19b033a0c1a61ec1e3043d18c6318863b01b530ee34686518df6194261ccc2b06a130de05a818c986b0ddc1bc8496986709c41aa4c318a861832617c28b185b078c1928306985730843464c29864e044c0bc4c278502087a612c17b02ee0c9c09346c7827a062a2c3c4f7072116162c284cf0b0d02fe0578b24817b02f400780be8d2b18d434a46238c461b1c26146758dca19d2339c22f0dc21c1c3394c2381d60082371c5990c1a1b8c610c6fb0df1307e1978355183b061460dc68b18331c1c32d4c178e16198e3618662982b1c1c3824c1380fa087a608c2fd058d303e18f835e981b0d54605c7050e0e1a2a604c09b180f0ca40bd4c05865a0c3c1278355010e1a4c0b786338c66195a601c0db0c6f194437d863686b304540bc435786b20bbc1ab4c01861e05b25ffc32f0305) (q (ReplayFast.packedGroup 6 0x1dc2718e55851e0c1a729c0af030939464ee80af1291393e0c5818d009602ea726c0610799392e60d834e9c93107c5d64e478a822ec2722cd7f06ad390e610860c9c8309fc5c24e3f85062e1271ec27104ca26b271dc1a3043938e665f8bac823b04740be4e3784b231b2706c49f1c1938762a58e1c9c6b1a541a94e33865e0612718c3290136087a2bec281170914d62be85349c5f389c47346a78622325c353870305ea1a541aa4e2d86860c1a715c3271ac138a62a0860c9c4f311c6258dc49c4b0b641ab4e2389c6387c0db82c69c43150c5d84e1f8bd617cc2714e1d81160802221c28b0885386e19381789c330c9413a81a503c6086a70bc08b1bad361e2ba857909c532761998c9c8ac7001c2b14395866a361a01ec03d072936be1a28dae9af30c9c6bc467d862a19f2315c1950c550a260ca828883c3064c0f046278326189a1e7c36f079d19ae1b7866a8aa70c642a94e15863a05ba1bec02706f9058e02281629b330c6c6cc4d61893e358268ec33d19890d661918358873b00ec68e405580aa0e720d8c03b0361384e19e813e9c23100c25c4e0f86a630ec2a94e0d82f205ec0388c649c17046c0be4e09866e18526bac31d0ca230840b68d751a09381e07e8e05863a05b2701c5eb0be6153a66cc4a519b138061a1828b027a0b746ffc5f1059137f62bd80a49a8b06146a280dc820701ac01181029bf704bc0c14df98972321c35c856518321b8c05381849bef12dc6facc830c2937ce256834b0c3937c664784b89bdf04f41a182c49bdb02240b74deb869215ec30d45e78bda179a368c34b0da1169e27685a6996701346594cad802a32b26f4cc630c19085e01982169bc716a42848de2842f13d410b81ac8a17142c2c14de7899e156a1cac3a70729379618e860c98f7306c1a9464180aa31ea081c6410205378e27685269bc314bc65245a78b4e149a6efc32f06a5060609781808aa702340b7454f8a9e154c2714ddd893e01e424b4ddb83d209126ecc37306ee0fc26ebc26100b2037a6eac3430956052c0c54dd3868604f40c3413f895604fc0c54dd1868605240c34dcf9b8a373662c84b69b97371462c84b88c7b18f43624dc9812e05f26e3c1850407196c25b41ff84060bc40ff4dc58632021c0b74bdd88420fd257ecbdd15fa0e9c5f2445988b2125a6e1c4250875370608982b4848f0d2464d4243848e0c0c1214da7864e369a6dfcc63192d36f62bd8dbc9b5f17dc6d74dbd8692187a614c49b1851302e60586149b77077c12886a69b730cfc1af4db7867636d61768d9c9b67092c6b74db1863e0b9c1b14d9588c60e7416346fd9b2a1bf26d7c143059136b619b86169b570cfc1b14da980fa07ea6d3c11302e935d607a8d749a7b077c69e4da581de368e2e1843098df029c637466d8cfe19b40fe46778cee08ba5e8c2e906c52eee5dd8bd1035713d40d54da18be2187233bc6630ced367e1918d668d87105c3614d9d86460d8a6cdc33b04ee0d926ccc54b0c1d365e2bd8c789b2b1aac21d4d93836a330a6c8c6290d0115462aa855109c5363e198861486a30b4c1a84d8d8672345a6c5c3170ba2182a6c4c27919e5361e2b586169b0b0a2c1594d839856182a279c4f30721360661c860a9aff30ac30642a9862e0aa43054d7d885603ca356c6590d5935ee18e85370c1935e608982b29aef0c846afc2731abd35d62e482b29ae709e46b74d7181ea0ad2370c56b0dc135be17680689adb101c31746e18dc2185a6b5c33905c60d7a6b4c4a70d8d359e19c82e306c5359619b8615182e0612288c511072d358e29b821e8cfb03ec0b642a98cfa0aa26b0c11d02f1357e19d83649abb126c62044fb989a13ea1eac3d5092d192632886489ab70ce4607c2db181d356601b81a89aaf0b8c0344d558256354e2ef82c89aa313c40d54d4f893631526a6c1ab035213140028c7c9a97126c0bd4d4980a60e626a3c33905c20d8a64ec08b015e09440c28c9d1a8b18ec330416382c633026a1c4f11a8300b40d64c238096308a69acd35060d34fe252861c847b013411e4d3d8cfe19b41004d3b806606b269cc4f9035513ee282852688bb13ec22e4d3789560632229c6b108a534d629981ec9a6708d413e445d80760e4222bc45d08ae125a645c44719151b9601c86e486fb13ac1be453587a214d2698c28b059134be2d682829a5b34340324d2b85160d041644d29898a06b2693c3251879349627881ac9a47058c0304d2189f606ba68fc3cb0b5a149a68ec4fb03590596022816500c1346e01681a89a33011c03043bd80920ef403243c7805e0f1c03246b782260fee19384a102f10fd61fa848f07f508f611e86b688870d0c164443f888610fa68bc2e106bd19a633886689a2b12dc24586ba9a270a2c1574d118a2631f2687c1eb09c5343624380609a17103c54340738a6601cc0f64d09867a0d9234dc345060d14363288c00873f14341cf40418d321a6c0204d07869612b40c64ccd89320fc2630c10f01e5310e24984c098830c8c0bc4c37867a061a383c29101e51bee25081768deb011c36046ed85ca0b2a375c4a703111b9622485868dbb01241cc46d1895a063a367c3d300f51b361a08c428d97126c0bb46c3894a126426046c1846e1ade2878c7c8c83190400145158db615c21cec51507391ad661a8c608d4f0c6c66646a38052) (ReplayFast.packedGroup 6 0x3abe0218047047d3ab60a08d929d5709ac12b89c282b70c940d1815a9cd70cf41b14cdf866e0a2c1638ea70bbe04ac66f407b8926023c03d45e9863a37b2216c0bd163d01de03b8e6b14750a3e21685e90baa0a3a735c3391cd53aa61d28af48a570c742954ea785160b12752c7030c1d3a8e0c5804b03193a8603086a3005605d265dccbb030d2b7e0148062907b20f456f4e6b85be39aa6d7c5131b5d3a7e0218cba982f385431b80d4958f0ccc60b41cd958e07340e18b64958f2b1c0de8ac49cef39dc0e281c315a139de5bb81d7158d39ae7358e7685570aac1834cf7808633da748c1cf16c93a1619281a302320aba740c28b0be20b1a73bc077147539d619c83629ce706dc1204e6b864a0d8a728c00f013d386601582b4982f15ac7298c171b5901de1a680768afb016456c4077985e01dc2be4c2d868e30b20cfc5551c3101de135807300ed056e04a8218829717d40a582c880ef01b4135807705be0c94188833106aa1a3c32586910cce1a34610868b182a0a2c73a82b10566067c07a884f00b20b640ec815b036604ac73582ca823b127c08e43df87be183241ecadd03822c1a03bca8d00da01dc14b8e6100ce02f47288aa700b2017441e4e2f80b22b2a700c28d05611886188860a8bef17dc3104d798ce21982599c0c3166532fe1ce82b4984f101c5384a9b9d2237b24adc19f05611b461878dec80db0bac036407384ea2e12036c6d100da01cc71e831112b60cc454d495b852e3984368806d00e60a0c210895a95370d543468c21133a325c35b8a6292b738f435b8e77197e2dfa368c06d00e638f41888c2700da01cc14182971cc201b40398e3d084235e4368895b1c0238bc54d495b92b6389c43a46d186220cbc3684d79935a262c2068b7e984f0cc43684073984e01cc198828b1af21724188826b1b05397e71a870c9aab1bfc6cc4cff9c1235540c14c2780da01cc1358331184d31be3288265164b1a341aa49ed833a39ca473cdad18de061211cc349095a029411c818c912f312c70a406d985e01b233bc12b059114ae61086511c2a183403e85371a4d01ce5468d9700db01b47428e4100da3a14188832500e60cc41aa868d1842239c4f68e2913a619dc29588968cef308432883251aea385430683050ced239e0368e85062201cc19883550d1a308467f8da7170a083c73a8dc08a57044c36b407380e62a32036c07300da397c14583110a560cc41aa868d0ca2239c72f831106620d543468c2105162c941988e5f06220d543458c191ca61a3432888c11cbe0c4419883550d1630541458343027a0b24735c5df0c2936be0268c7c8a57397c18889ef135e31b435381df0d1a29e4328866f0a560c9c0898ea280db0a2c039806d1af2172413583111b5e0cc46c1cd8306a936be18889ef1b0631b2036c58b00e60c4467f89ef112e0cc403641e783ce0c1a0d2c325034a17641584cff865a0964192828b06220d54740868c91cf259c3538dc513a61adc44b454d8aca16ca295c9af1b8a239a09dc13b19fd01b6036826b06a901b619281ef0d1a3a7c3288c211c2a37b4682860d00da139c295407380e615341458e8506223a5474683550d1a3084592868d0ca23a846d789671c4e225a6d7c9ad1b8a2392613c3110da31b441aa454d80e63a14752828b1d1a0c9418883550d161a3460c8c211aea1534592ce751af115362a688968daf026c735467780fa14dc61346279d2205b2039c9dd18f20a5c3088e610cee1b5c05e8e510aee0a2c6d78397068a397c2b98627064e044c6bc8307187e0abc03981ed09f205f400d85e719b5189e5928b290b4a168c4a48b2b165a3a641d486270cb91b5e1a2828b027a37fa313c6510c4d1b4634686510dad19de63c8565064a0a2c1a286d11d1a39444ee8259060e25240ee86771d313a86345868d183219447504ea5864a0a2c3684ea3855e12846d4c19f1b5205f2318c6310cc13a8674c88c191f2371443a46d7933a37144694627918237144c5454d9d3221d2295c52b0c4e1b5c2a64e9f8d1a1a2c6ba8e9d850a19fa74dc28d185939f605a8e7c9b9304646e44e99815e0ccc0c246d1868a37bc09e83070da2079402680ba9d2f19c432a4e7b9d2e369a72bc205056101de052834b095a01dc72b4e61951a28547308e6d1cf53a5e0c680711c9d395e2bb8573064a0d2c256818d1c9e395c03883250aaa06941104e95895a1b1a733ce670cb901de0c680771c9d3a4e0858119004139b61a2828b0a4a322463c85f11cda340c2b985771be60b1c1648487195a329400f814e9d2330ec1aa4e8f98360d52746c32d065e242a1e9c3d31c9d15f62be8e8584b209c44f64ceb898a33aa73dce7b1d093a2e03e8e149d13143c743c05118f93a161408e709d0717c46f94e7b9cf62852740cd7511a539fe18282ff1a1d39f605980209cf730bc71e8e3e851f0a3c2e34e798a86264a73bce3d14ee1a9c4d64c89851e17546444e758b92182a124c2c3049132062f78c809ce70a340104e7184d62e1271cc41f1c722a2a737cbaf039e2dc2736c5d90c0939ae250817c9cd31a34733c6511b89358625083271ac21a840bc86970ac6399608580209cc70f441e981ec9a1f30fc68783069cc30b7c50a4e5f84b209944b34e5d82f605e40188cb89cb730ec1ab4e5984ca1a9a72bc4ad069606347278c3f0036))) (q (ReplayFast.packedGroup 6 0x2a7a79ac02d00c903465958b0901a22a9a101c20303051a6e145869a9e5f3ca47974f3389a210c24afc26b04ae09844af4d838622360a798c26b04ae2402797c901049a23ba796c32f0cb712e432d81849e570984477474f8666371a3a3c74f192e1d1a794c25504be23aa793c32f1b8d175e12c82650ff9174e2e985d692bb0cc4197895c83570e740d58cd107e93c960d089f8828305040da82ca9e4333446ac81749e2704540be40b79e2602dc2714d35802e0a4469a4f03812a04440ba4b3396222ccc5644967800e259a69bc33f1a6d3b960038005017132b60168060816f32b400d80b69d8b068456e4e3f8942044479042f7805205aa0fdc2f703f605c236bc3290dad38e6190833b04e63c0a472c06d142a239471c8e3e9d73362c53f4e3f9c7e234c6258ec49c7f239471c8e3e9c17127c19480951c1538fe71f8eb91476234c72d884e9ca70b5c5754e3f9e1a23926d7c0af1a8934e619a8e5291b303ec46c48e591ca3b941a68e3e97770d0478249ad834226b253bcd39035633440d88d5900ed23964728e68949706845b848e59dca01b44728a770506292c4c281a10a862eea53bc99d00da0684792807d18ae29da0f8c31303e20a8c14c8dae91cb267447281a100da2dc40d58e2091cb01b447289ad010e0684792cb1b19a22dc2791c1a116cd3c8604b81769e3f0c2c18689789c73302471c4f1d862218321e9c49307a53c6e20080de9e330c8c6844e318aae38c2769c007002e049a73cc65d0cc218fc33a82851da608b253bc55f176229dc2a08e7894ef29dc4d64e5b85aa396c33e4ef59dea05b278bc3d10a153c3e24e83f91e1e0fda78acce31d313c4e00c8013016d3c4600b801101753c3e1c084209e1b0c846b34ec9863a3b2272fc3311cbd10be21785c69e1710845d648e79832305447342a98ba203fc1544a9b861e2a6a46cc0ff11b1312e7718c4b1b153c2616a8ebd0cf93c1e6f78e349df30cf462e4d17867a345a2c0c4c50b013a9614882c89a6f0c841b2466982022c2a2fbc3450bed0a8617e82c885370d0c69b41fb85420a6c33481fa85ef0c4c17b4def863a3be217bc64f0caa19fc33882f7053207ea6d7c6871d4934066e9813d1b5e37ba278c5c90c0906be27881ae996b0a4c2e98cb4846308c46804f059832305467f830511cd3c0e0f187050e1219744734efd84c2305a77dc58f0c193be63288c2102da0a946824ef5854e3412771c315020205b2382c31d0ca2308438248e7866e239a090c02b02413b262f48c4b1c511c1670a87050c193b1623f8a7e9d6f00ec6904eb184ee32ba734c06d1429399602180ba9cc3002400880608baf175c2714e3d863a3b1470a4cdf9d622e32659c03300620aba545c005024524b664f8eec91830acc01b82b0908b091465982408d4f003c00280a0892b0cdc0c14233866e0612036c2df00d907761a3823280ef12741fc8495089501b603681dd00ee0a5c77d88451c7a1a9c3088d07125a398421088c116fe2a2c2068a5691830d1c11a8e80908b01b40ee8dfd0d4f01b414581dd1dde0d1c4608ec919be0c9c49682651d4230fc353884505b238ba66fcec911823bec49682651cd2256e16c8b92925b3bec51d48458e46399442248c19df63ada119cea1016a01140c341dd9e063be416f806d1b2e3c14781806d06820a2c03b8ef5151a2304193823311f224b418d8ed50d4e1a343378c21060e07744ad423380da0a2c1a08a8d00ee3bd4783831b064e01dc77a806d06820a2c66f8cff036a1a2c7508ed51dc608cc56448c19e1223e449688c106363bf2784cf0719fe0c6c327868b1b8a3b544594f07930a26bc188832f06aa33fc3454f059d6e3c0e03683411e030c7c5e84eff822634ec6d34ef980ee0a0c77c4efd98763b52734c31b10661f8442f8e691da93bee036831f06760d8a77cce3d170929de2a58a768d9f07a404886ce9ae317246b84ef788f6108271ece3d130a09a45254ef584d63bce13089849de303d40be4eef8292364a0d3c119034e0ad275fc51d1d7d397e72f86168337066c0cc82409ddb0abc27c81ac9dd70a2c2ec85d51c453ba60a4814500413b9e018803305693b96130826f1359259e00280ba80db01b403b896704f62e12771c05910653b863518029001e0272036c2e900d9372625083271b9139d618683549ccb38ac19384a10d6e1a842b18e651c35052e1a1814a9a7713e469d82ae92b70c9c49f84a10c1605ec2e4807d12b533fe19b8c19182a33fa6d0c3451b4113e615784f9056530162008a5680db301473a806d17260b644274e75980a28ea716c28b1c59301660283271ce907fe045854b03fd3b7e33886ff0c1d398e73183069dbb016406e4edb882a16ba76cc05901a9332e0ef8cca9daf3a5c1004ed383660b1a602c8d31da627746028ec89dab0cc41aa4ed39d9e28ea768c1df03f5256e4ad81fa9d9f0c7c6b34ecd985634121bec3db06f93b2e19e818c9b3312741f84ccb863636646658e1c9d9301dc4ce4ec79d2e07ea762c6591d49305e0438c169b5f36bc1644ec38c9e0cd460c8e529cef39dc5658b75038e2e324b3c25704c2259a760c63b01bd3afe28986049d7b30ec1a946e1880e097419a86e08c9319240b04ebb861e05ba75cc26b04de292a728c6a30052394275bc06d14753ad61878eb381fa05b2758c1c116e9) (q (ReplayFast.packedGroup 6 0x1c3c00f8015175a0dfc3a68473079212ec0a78ad90d8a2d5c0ab8e808e5b02e43ac840f017e1c3c19f8b1f0e5a13847808748963f02fc00f8015067e326c0a780b906462bbe26c84d30be231e41718d6b19560b2a3dac28b1dd90f661ec8d148f070cfc6da44ad81721efa1a5c3db0e6102fe05f8783069612b424380b9096210841ba83730316059c3df879b081e1ed457e83a50f630eb457747838bf637ca05fc0bf017211fc3aa87bf0f221ec4207833f1b6a1cfc25a86b90d7630643288e991dc637143ba8783185e1d9a05fc75501720cbc3df82710406333c095830b0f060b941a240b9977202e405f8755065e2c7c20584b50d7230646cb8faa963f121c3cd47b586ea0dcc5eb87a717c9166e1bb83730b42166c1f840b99d061d54741801b002a02e4681801f029e1ed458f80af1b2e1dd23dac7b5025e1c8264ec3491f450e0e6478352845b0d2c64d40bf87062ee43c887550996003405f8279035a09dc13c824b0eea1d9c057833303be32747d58d450f4a198402e86750f3608b420a81bf16d502fe00d80150172090c3ba8257017d090e19f857b1bd63e8c12182c105fe36e25dcc01b1771138625a8c590cf90e0e7d683fd09c213642698375002a003426e840b0f3614946868382986b128461a4fb186663daa7d7c5250d460f327d6c4050f4936be1998dae9f5706147d4c0af0ee93e9e35b80a11b4d393e1a1813d1a612ee62568e4e8d5b068412f8bb888773b8c356843a968b17445a24f0585063c127d2c41f17512eae20f8baa9f4715ec1224dff863e3e8a1a2c28b068a37fa727cdfd0696393a6c0c3111b0130e618b8c391b1530ee61d816c9f470a2c16d82b2858b0a2c16d833905893e8619e8bd09f3f14942dc4f9d95b206fc5bc4f9b881e12e27ccc6530f711d161ed87449f2f0c7c7c9c2e91b553e4613583569f1709ac76a4e6d868a39b2629c40509711eb66b787908edb09cc62947698f5e325c3b647618ec21eb42a587688ec315042a187608de30cec3784ea989a63aa209fc347027d3dfe24681789b130c846c44ea98996149a6ecc33906c20c7c6c587348f530f6c39f46538ca612043cd46538f52194a1edc3db06ff0dd45d2837f0742005400683a700ca2b623e4c7a907b51f161ba83730f8a2e541d48b988f8b0e8c1d78ba08f530dd41b98b9d07462e923d3c3b31d511e1e0c981950c7d1c8e1998f7e8e3709d469346ab863e3e2a1eec25b18d90f6e1ee87b907b6194e7c88bac88ef0c7c1efc28b05b635d21eec3db09720f7c1ee837f06e61aec3288c211f26381470a8d051bca03d403e85c90a6e01dc3d843df86fe0f7c35d8651184238541f08de487bf0f6c25c43dd87b612e41bf879b0d763e4c3c343db8f360c741ed83dd08e61204243847b0f921c8c3e284251d6603f432986ab08710f761ef83dd0de50f7e37983fd06e6194470a807d1842379429b83f50f0e381c243871a87b71e6c1ed83fd07be11dc3d484b70d7630846f283730ca2385403e853707ea1e1e23d87a688ef0ff423b87870f4d1ea63e287a9093a37621efc79b18963e4c35d8481096e0f7a7cac33106a5225e16c83528f0f12646ec43df80da1e1a1eec31d0ca230841ef8e1487b70f741ed88969f2719446108e05086a34127c8c4bd097e30d26ecc37706e637641f9853700fa225e44b8de486ff0dcc5ce42bd886a0dfa15cc2bd057130c61918d9a86fb0c6c6184041874601041be45818a5e16042ac4f8f8b1e33a2691c0451a453e3673081268dd3296c2b58a588a2b179429485150dd1117e22f8d489e6b011c79a4f8b85d23ac27c4c4030a8237a27c3c32302e93e1641e81d1038e2d927c1c32104f20d927c0c56b190d3dfe20780af0cb53df61978c929ef70c6c2a18de89ef30c843824f778d261a2425b4f7581fa3734702461d867e18727b9c4a7067a062a7b8c95f17093dbe0e68b7596d22dd40df8aca9edb07e456946278622189a605c33118163b52511c6511c0926b64d68a22990712e46418e08978f39ac034832104f92f065ea8bc1037a2f1a545c0111515338e7028ce303053dae33e8ce31bf53da61338e749ecf0c4413385431afe39d27b2c3490c351bf66c585d10df93d8e18a816c9ec30cd46fb4e818d2a0d5a736c2df1d0130162028c049bf30b7c7364535864639aa217c1eb0a690a5614a842e9b2b0cdc6fc405380a636527adc30f1eb5321664284b69ebf0c6c3054f5d863205ba721c3111c8506e60cc81b89eb73af40b74f59888e36623a7c0af0e9d3d5e1978dfa9eab01446604c139aea38541828c129ea717a44444f51801e001404e4b338c9e194460c86bb030a033425c4aa799fe1bda064cb3301922a9c0678b089e9f0cdc6434df59bea12e27a6c25904ca25aa7a5c30105f60ac27a4c4bb191e0d5a7a3c017001202827a2c0ef02450e0e1e683730706138a7a1c331190d32de7738cb6995f0c7c657411d864e0472146c42b05193d0674981789e5709ac7954ed586223b5279fcee719713cf627783909e7722dc0448a349e730cc46c14e0f8632383a79bc1231dd9350619389ed05660ac40cb8e9287e312841f84cdf8622377a630c08910c50a361468c60996713d46a04b159966027a4dcccdf16d1034613582571371032e3288552819303240628a9e818703440658b1501862b3a065c0c70196) (ReplayFast.packedGroup 6 0x347014551801a154239cc00d1c451cc60068d868e5f003470f454f801a153a395c00d18c91c860068cb08e2f003465244e3801a138a010c00d004117de25485f68e130b7c63946e9805e0e32329cd110591191654489db0ad62a1a30dc6e9139516ce17d81788b370cbc187816f0ca22ccc592457f85aa1d222b0ce37183634e2286c271081e324a01dc03b073a349c69044f582a62cfa275c00d09ea378226ec0090c890dfe169825f06ad064616e8d2a801b0034243837f0f35009e0c884eb004e364226cc2651ce9134e1a08f0489970d0c09e82dd1a6100360068f98895f09ac64940bf881e09c47a4400d801a0f2c05f872b095b09ac25b86c50d2a3892210c31107ff12dc1edc6c50d2a225a1e5c26b07930cc43a54377896e323c00f43758a1a1aea1a5c30b06950dce125824486970b541a942bb85be33fa151c311199d08a67938ccf045232120e5c4a50c31028629285b2803f0c3c7ca400d8f22194c3dc80bf001a028432984ad0f71003600f800d01421364265855905462ec2006c00d18121d1200fc01f001a30240e5800d1aee0aea0e5c0a10e85007e00f80a10f7d007e00f87170142194c0e58baa803f007c00642bb8ca61ee4207874503720d2a00fc273003d0a8e3e585410f5d07b61378edc802b0ce400a41cd85b631ca0dcc3351f0102e619e8f8281430034032c32104f235aa00fc731001b00343d4401b86323aca00ac2db1a61003632987b906ea0ff400a8c63001900560dc832306ea00542d58d6a802b12841bb837307f201f403283750ca61ee41fe84b90e421afc31d8dd70ecd003626c84cb0ac206e432987b901720054032837507fa072c006801b0142007c3a384b90d7230643b48337083614940948faa803f0c8c00f800d1f42049c7c341b9839a0cec0dc8065002a1284191801f001a05e45e88126839b06e41ba865300ca005461a842109420c8c26c801f001a006c0f68179024e38b43dc80bf08e612ba0dcc653083e0dd20d6c3371bf500561ba8653002a3bda05bcf9d16e10056191849f18aa136400a801b1b3607b405b8323067a14d465d82bb060d01961518065014e374a032c00d099606b415181b91ba6019411a8d6e80cb0bb400684cb035a0dd400a800d07922da45b281c5039a01945b643c9802a00341e489b916ea01961e58064879306f426984cb039e07240e68b771a3e2dca0dcc01f002a003400d81b901762c8c59081bd05da2c9a151c2a31ade09dc05b42a385460dd41fe86530f720f243a142a3801a132c0d6835909ba0f6c2ee82ed090e2ed45b8837f17260a8c3bf43db801a006c7d343c987b60f2205bc4d309b2137426580b70e122cc21f8c33f0c350dd61ba84870afd0dd61b983ff06ea0fc42cd83f50afe005400687390b5239321f8c57f07e20dd400a83731f5d0fc61ff800d003602741bb83730f8e0fc22cdc3730f8e0fd22bfc79b0ca61ee400a800d081601941ba83730afd15761918d8c87ff194c3dc855d07fe15741ba8015001a0dcc2cd874117ce2f7c032872f074e2bfa3a0c4d909961582397c7970ebe003400d80a11639166e3a0855d039614dc2d7872f0b351d0629b81cb0e8216d42ae8ea88e83157426984cb0a4e003426581ad16d600542ae80650ea9166e3af87970a8a1e7a2aec4d90996166c2ae87410ec11d5613b8c77160606fc5e147418ca63eb43dc47398a4a072c2db47378c5a183239ac3a9076a2bb238bc56b0ee91c267d4875487e7109407f86fc83973e640e583f285c30b8462243ff8f4a0ffc3cd41cb83963eb22cdc375002a00341b9859a8b13392c7ab457f97c22fac1d38b0287e72eb42bf80b90f860fcc1fe85651e861e421f9c3f3063e15fc05c84d909a6366c2c443f38afe16941f987090f590fce1f987098afe0ff405c85651e861f0a1f9c57f0b4a0fcc6ab871687e70f6c384873507e61de2384c1cb09621c2423d841a87e715fc05c83f28e630c846b547098afe16941fe80b90aca132c00f800d09ba1774093859f0e821e5478c87568b3f03fc5a2459b8a4a34b41e643f389b2134c618858883971c242bf837706e61cc42cd84a10e6e0fc41f9859f179e2fcc0e5821716d51cde398857f0e1210542bf84d309b202e42c48c310afe02e42b2873706fe1e8239bcc8706620dfc3c4473187b61ce42bf80b90e8a1c242b2837706e6321c25c82ef06620cd435d87370e62308413b860d0a6e36643a082e31bb11ce62bf841507b60dfc39c473f95e62bbc57d470986ee0dcc1fe870907e21ea2384c73f0afe155c29b80b90f861d743848c210c1a0c6c3b3475d8aca36b43aa473f8afe14dc2ab87c90e7e167c78c8bb90eba18325dcc57f0f921cfc2cf8f1901721bdc60a87c30aca185c19887908ebb0c4418d875c963f0cbc7b44aef874a2c1a3e3c4d90996156a3b0c76117511d0e1ed87428f8b0cb41aa4759863207dc0b747578f8e3d3c3ab457f89b2134c3ac857e8de309cc378435f86460d7a3acc653017e1ee23a6c32f061e30ca05fce83017d1d2e1888c908e933d5c60d8dde8e5f1f141ba8373172e2e7c1d28ba687933dec39740bf8e920f2405f80b9003e00543c8833f1936053c19f85f105c60b2417e8aee8e9302e4256c40f0f7d0f261e484ac8e5b0c3c7be43c9879209c4387c3111ef90f2605c8759081e1cb43a58271017e)))) (q (q (ReplayFast.packedGroup 6 0x1d921b5c36b06da1a4434f8519076d1d363a68752954710343cc47ad8d2a007a005c32918d6023c0bc80950015114e3d68452887b11e423783d709020dac1b68ba5087a2e721b3caa306ce3d5a21ec43d07192db618782d5194219f25b2c6511d1516be29b85ae8d630a2c0a544558f5a1ac422a4b5b8ca217a25a4c49916212d16253849b09812cfe1388b338a821ea2591c25915352c7629b876c963315046f24aa386e20db4097845482c3016416b8160940b0c7c6544a0393be02bc4a5418f8c62063a45ec1e305fa0a4410d83e900660082410c82117c60e9c5f7482187660eb45ed47a78f4e219a3ddcc5318b21c623d6c36f06e2122a3c8c31d1bd11da625387638e5e062a3afc25919251d7618687288eb701b450244df8d261a243458c150662137c3d44757881e372a3aac7550eae1f5c080883a8eaf03ec07f88bc8eab227c41080fd1405002e00587ac801b002c006473980161ce23a1c00b0e851d2600587908e83002c3b4473180161d7a2e9c00b0ba51cbe005875c8277002c09d472d80161d5a395c00b0ea918c600587488bcf002c2f3455b80161d022a8c00b0aa1153e00587308a9b002c39744e38016153a26dc00b0e55133600584e28043002c01041bb8a6e1532005c00b03750f1e1858728877b0684763422385a6383a0e0c22302e906f65d781c116f106660de8bc4832f3db45514041866a18c200cc40f1ef5004e6318d8a801700640cb8b7103322de40058013016e2cfc0e08bad175e16a41de83c717622e940208b9c86b7306474c401980321eea1a9c379092d00762a083310f5100661a98019003a23942078b3f175900661ad832900321d6c61f435b85060d4e1a9832106ba136c266855b0332065c5e085430ec50d4e61f835b06a6065c3968b929623129c20b84c09557146402e83b8907b068c3b047c1832e00840f487211a5231f22f5cf7f031514c62f58293059110f6002839880eb01d41f3853087d309d461e438f871e0e441f483e3087a125a133c31b04ce39123d3cd8b10e11e866e6867c8f3f087475b83f48f3b0c3c648478d819a3b523c2c57718f1165e188865d1832308434586b91e3a0d542cb84b88eaf0b7c3ab457f861615fa15ec31f1f41009601282bc8efb0ebc3d347458056348a00bc009002d073619c81cc868b0b7c1a241f986061d120f8c1f903e107ee18c81fa8eab1adc3aa475786821d5a3b4c3270ed11dde18d8e1c8b8f0a4c2e34773822a1b5a3b5c32f09b11d4619f8c9a89ab078c7184383870612da060c2d11c690296721868c8033162c052817f03322de411284db09aa004c00c858301822ecc1158b30814b162c11284db09aa160c5d9856b0ea202943e0475b86821dca396c1bd16e106ee0cb8b7103322de40dd8b84818f0c3c197872d06aa031c60e473b815e2cc2394c33119251c6618a8dec8e2b10c41ea4711887a0de2318c40f1f0117e674c80af0c61007600e878c86a706645bc419d865e3d9a00ec6430039048e2fe85f9056900761a9801d033a0b442428123064a1cec0cb871505b2097c38847159e723b542e4868d0f3e0ad21a9c19d090a0b64394419d8e761c5400e82eb033a065c6b48b3306a61d6c38c812b0306338c32e80f50ca20abc1928dc50ed51c660cb801d05d60d4c0cc819d1d4e330c17d8777055e03d478a8e048e2b007439d800b00320b7c09183250e2a1dac0438b228e2b007439d819706a70cc418783531ae21e82179c4a51b7907d636c857083e707cc58c8b1d161a07d458842a9964a0bcc15443539d9a0d4a2cfc30f1d7a3ad226fc6170b1e12e200ec481099a002c24284790722007409384df0bba004c03181970b3e1c6402d8cd50e291c660cb8acd1556334c56b84350f09167e005801d024e133426f85dd0e321df42cf879c837f3e1441e8b77037e2db259fc4d5099a06640cb8b7116f207040dd81bf175e2e1468f8ad8966f308432883171bde3bd45de4b33865e0cc43ad4b2786622c966c58c2b0695048e005801d033a065c15882af0bb6048a591c09d162507ce58e8b6f03e62e0258ec1f903ee2d9a57fc40f133d2bbe207885095db214420188409447288c55f8b5b02b22cda511ca231562055c5a44a2382aa054c57349ed881e252a44bc0dd0c7a12e20cdc24503361d2204fc00f000a027a3e5cc7b03051f2614582dd05651f1e19782591d1e3a623e1c34719891efe20584ba8f7304bc10147af8a961ea23d6c34700191e46191849b1a961e440bc4743831a3a8c3a14017802e00443b347919ee61e4468e47a9862235fc1aa47a5861e021c6378f5c8c5b18b46c544eb83c608fc61e84eb04311876252861c8f430c3c61d801e8f3f03d4511479b894e1a5a3cbc2651da91e5619886c986163c22006c4a7198a00340c5443b866237da10ac1010875082e1058215060d1a961d484110d4a1b223c8c071006200323c4c18d05f605ea39cc4cf05be0a2c26884c50e711dfe1ce8cb307e91de615a839d00ed190e2f88cd88c6f013c1cc428981aa18dc0b740e781ce0a243218134820738140818e148eeb109422a400d801a308a3b4c00d1e811d9e0068d408ec300344f6475f801a3a4a2e9c00d0ba51d760068ee88277003409d4757801a3baa3aac00d1ac11d260068e7c8e8f00346874745801a39fa3a1c00d1c19179e00685e68e83) (q (ReplayFast.packedGroup 6 0x2bc4ed4b73953229d42038a9913d609742fc4a49864e00c200ac015150926d61e48a8889ab09d426a49779eee38da133c2d904cd246e16a8a2090bb09c426f485b865a27aa0adc27503c60ca41a3819f1caa056c0cdc54f1d36066a00bcdc9064e0a2c16f8d851dde005c39886cf8c621b3a40dc6bb0d8a37bc7404809985e284a2e2c40f0b89077652489c10082291a00ac1dd002a3a0c51c83cb1511198619887a488a70c44198845283bb0774542459b80b209bc571422f89c223420eec84d002a08bc2cd86610646077402c8d0b1012206c25c824b18ae1afc03e8ec09037107c02c8ace90133c6400a459b845e0054382859a8fef1014530470584ee3c62086cc570d420434048872f06dd16be6e285e91321166e355859b081623445098a55189611ec53e459b8d5609dc25c86bb0ca223446e5867d1ef225da117c0151d0608ba270ca871c4e266a117c015109a08bc2cd85af09c230243828799881e101453947058e0a27ac54c8a2114ea097418b86451ad91c1638289e9136a27443c6c3171f111c160dc8a8689c31384207840b143e238452e8c4b08f62a42270c70511c61384510470589721aec328870503723032382ca1f0cfa23822d7c0650b3716bc5d5859b081e26a22d7c22f0b5e0c8c7908b71133619d60d08a128b5f08bc544867507fa102c4688dcf12ca0cd42d7467589721aec32888d11b8a19f44bb422f867a19d42078705045e2a1a382c675081e2a1c33a840b07fa0ba429a8705112a373c4b247058e0a2a2419a8dcf0b5f0c744c485250b5d1c1647188bf110a0cd4292831b0b5f12dc35c86bb182a308430b860d0aca16ba33ac2e90a6a0ba418f88d109721aec1458d748b3726ac4b281b9135108be13c8c0e802b2a1400a822f0cea251c2cd832f062214346cb8a868ceb251c2cd8a890c8e12dc35c86c518321a543c682328c8f09ac387459b802a28e2275c36706360cdc25c8c870d721aec60a8c211c123d7c30685bb0a02139c29e8646845f251c51c83110f8e276a105c9c10e46291a069c3110f8d03162cd80c7008f03140698f2c802b2a1400a8047058235dc2758a86808f08bc00a8371008e216c42e840f003236544044047802a08bc1b886610646082c19b8a87081e196c6418c87014e177c2b2805915b23a8402280470d9919866bb899b0032373c470437184ee355a117c22f00290b0619d857b04ee3d94679806905fe0b04120422f845e255c5bb840f06421e6413984b910e60da638286ba845f35dc6188be6802b08bc00a836906e20c8c33089e9081e2f8c25c8c090d76274461085411f12181c18b85c9136a356c16d828b1cae1a6a330c723150d0dc65ef866113d22254207831d09721aec3288c2102da19f468280f506e226d2330c7231d32238432e86511b8a19f44d48a1f06423e4a1b4c95706d2367c43943698fee0c7420784b90d761944610816d0cfa341407a8371123500561b4830917a22e046048bc10d72306460a8d39092a38244f489d10256177c7c48015062e26d21b4c30917a22f0c1b489e9112a103c64184b90bbe1ae435d8c190ca2125433e812b17710da65638a8686132ef44ac422f909a0c246c4881b128e266c4ed832319e6092c74c80af0666077c330863b0cea08bc2b28369091a315403e8ed8903736244a3899b13b63a6432e87df8ca2371446843099b3e355c13c8be706121f7c40d885d10123b0c6e243099aae09e45f3824b061227ac47189ab015e016460b430986720b8c6b38b7505fa0c2418f8cff16e6193c606c8950cfa26d25f3c8731b9e23da371c257170913ae00c899a84170cec191885d1532103c00c84b913561afc0f182730c7609bc02c80dd01be029c03e86e3187a0864275829304152f8e391801912c92f7e40d872310b52f464f5872315312f162ab8c988f3309cc4ab8bc10d7630845e283170f32246a5e2ce29181224f25e1c81b158e216a5e0cd0b09712ef6484804112ad2ee600a89b497032ddc5c08bab80322a1a5c0c965158e26a25bbc8f70032255a5bac33712ca02bc6e34b73866e34e405781df1aca177c73c4b23864635aa21ecd5d1a9e126c2528c8d0c3a33d403a843d1b4a125a551c0151eaa0732018c49b1a9605e4018807186861da40388cc485930d1c09e82e50a6206dc164860f8aa222f2278c4f10c1d1ef6198825b181a0e522e2c31d0f221ca42c88f428a27078c1a4857b04ea37ac62788450b8a144c2a883e88f6f02f459847b38c9e1bdc3ac8de489bf137c76a47a384e61e661748cae8f1f177c09580148ecb17d400a45238a4616e23a9c5db1bfd1d3630285210b8e13322e9c5d30c0a148465a84cc8e870cb459140a5814a0d2a39ecf6909a7134c345471f8122025c01042678a86099a26dc311065e12e41aa80cd030911566c5870306ff1a541bf445384ca32421b8c5c91bfd0dbe1a38631030d0d9e1b3837106de34521dbc6bd0c9605821b6c4db19d90dae191833d0e850d9e3db83b706ce0db41b5833905c6359c2ef812b05410db61b8836d08a510f625e849b1882353c6468075087d0ede23787b286cf0d9c3c7436b86e20db422a4367887a1e8c1b58499162211bc24287b30ea60d9c38f436b8f7a121438f836b094e12041b68dd506863a8c1cc8ba486d712043cc805b087a1e8c551875306d61d3458f873d1812) (ReplayFast.packedGroup 6 0x16be19789468a8f151c685870e8a8f255c7b388f6877b2a1451c8015077a3a543a5833110b514d674a80148a570ca478143bd862226ac1aa868b1832251c74c89da86cb1b54674422f85da14d2025c015009628e4117836184ee35ba1adc32105da3ac2117c01505c236dc11742f98cd61a02105c6290d01073e2508c571c7e3104048810502760dba025c04b039e082c51c42398ca2304a105c01505da082c4f3823912aa0be44d38309041a237a184c3231a8d0be6190855704f230241b08db911be0c0c54b821f0dce34e211cc06d143a0c5c05c8535134e237c0ef8dc5010e0ef2105c01503b6082c032823912ca372c2058487139908e617c840b04710be617c8e990cba19446e2848713110be62438936847312e46e586b906b623da105cd9f10e6225474c8c190d7212e42058487117d076e19e82ed1cd60bf468041cf9472073c00a81db041608e419b82f90c8a342c64342f993ce2b1c54a41db85da0cfc3c188e503b631745bb8be313d226a4106ce671d31076e0ed88e0839f00541768bc6836708141068306809700540258a3905da0be40e783090366279c53888df134e16bc74b819e836706cc4a38b750fee17e45dc889486130c8413c83651b720c0418489e714e2237c4aa8a9706cf3b0c2f4430986122744463893d1d3219745e48d751bde2822184cc530d721aec60c86510bd2225474c8872839f0bb41ac83231b6a35bc18082791dfe3c840e789e714e228744d38a8f0ba2332a0e7cb9316e2073c2028991034228220e7cbad0b5a073c5d742f985da02e429a81dd81462c6c0d9c1b30116022444241b39322021c463404b950e00540258015036607741058b8104730c244aa420b952e2f444ac41dd8f0623940ed87770e4619ca0edc8950e4621ca0d9c1dd0366157c0ed8fa483bb103c61341db8a82150c4c841b3802a0bb477c404b948a082c0ee8e951255005600a884c803b0cbc59f83110f52360c1aa85470a761a2c60a8d8f1b5a14042dd862e802b1a1400e83670096005411c8643133609942f28e750d1614ac2b28c1915121a443338c1505f22a1c20b8947030608cc704812b014e177c366848100ce06cc02a8a5500b20b6458181db07522bea17cc2650bca39d43468c210db508e600a8685003a0d9c025823913360be430487df0d1918261328e2485f3129c24c872b0d2e1f0c05380b31622099417c86910c761a34610860900fa0db436d8a1f15322c9c54846db8a863c72304c0d501b6016c240860914b908e64cd826504711a1600e8909009518be2b886db0cf10be61ab8ed512350076025836705f20072295cc15151236b44a342f9981223441358e5b10110076025801d002a0d9c17c852b04ea39c2295c5e504d614aa2f2c331065e25622cfc5e50d0a19ea17cc2f305f114ae18883550d1a30845438e2914c10be62528a8705f2298200ec3670096005400e800b04d609d417988d11cb614ac1988c2f144114ae1888a9b06aa2824295868c803b00541b3800b0096190c135801d16e60cc454d8a608017126c005423984722e1200ec8c711c200744714367809600541b3859f13c6276c3618a1b1c6e1a34328841708f22d1431788d093c7276c2cf804b04b20d34720459f86ce012c00a8c0914fa225432189eb0662167a36ac6d50cf1167e23c89e305b2167a53ecc091c6e1a3432888d11d6a11e453e4a1b951215844a34609881a29521b3c0150c12012a081c3670205009e1b380268c4b0d9c312400386ce000a281c3670a0500061b380008cf30d9c33c468186ce1a02509c36719cd130e1b384c28cf70d9c33d462386ce188a314c3670c511826304890994c239644cd46098c12298436886510d1a276c12c8ed50c862a2233ac1e50e5d182633a80bd0c1224245ba8b308c1338dc3458c190c86251c5ba86088ceb298433a82591c6e1a4431d88d118d6120403e8bbd14a926ae197832d121119d644a861f865200c217cc271062215046b687a90aca0cac30f404b909a2eac51c804b06e20be22dcccfd029d13c62dc85370ab613c217cc01511a20be433a804a8dcf2d9432e4675969201944a38b750c86182432e86511b8a381c23c89a08c5f371470389a089c309e45e2404b802a2344025847909c229f43d18c4b1425012e17c80150096190c05e85850c8a2cbc4a3460984662a22025c499094e34747b982bd0c86012c23c84c10176161432281250826001c5a180630eaa016c56a42f994c20be400a88d10c121aac2f486550ce201944cd867504c207fa304ca610bd202243278655183219c43048643128e0194317819f13d62dd4119462f92ca34e44d54609867a0af47c18479014604943048b0a85f3234400a8a1b0c5e19cc17c864316e50be61b3831d1c720cdc2d7864f0cb218cc60a87031c1236b46828de50a0214a427385bb0bca1b9c6738193032a0be250dc8d1002a1ddc50d8b5b0c5e19ca5adcd39158e19745ad8a729437234450d801496e72a647648a74943718bc339864316e6022453a477793d23b244e8467392ae3b2449e462f857a11e40928b470c1303ec07e8a1a8b33174430442f18a82101c12e862f0b320bc417786728e3710647cf419f84a2077c3bb419b868e155c19281e304ea067c38d8e550132066a5dec05b1e352ee66018e149757367c51c4b81958e276a597cb2f16eb))) (q (ReplayFast.packedGroup 6 0xce41718d6b05fa33fa4c4c62d128925a664b899e8fef0c743fb451f8a3e16da468c089011622021bac15506e908061348200917f103455542a985aa0aa2156c8bf11a10aae15682aa87e3133c1f84959867228123b4c3430ed11f2e0e280148e73010c35144e986821ce2012c4e900491cae19787ca84530cbc10140b1865a0cc4197890e808f011c05889cf10820cb439589390622080c1c1822902560b545338345140d1cae02380b1139e08b453381bb84aa0f22052c2d5037602922dec32d0662275a1edc30f0705011e202804681631a5c023c047089a340c05885bd0e5625641ed49658a823c721edc90f06620c441ed84b88e57207439587e892b312e4362869501cd255e1368e248b7b26f4058c5bd016223dc25c45bd8bca011c49340b1808e20bc22680b10fe5039e16c8cde81630cbc25c86b91832060c36286950d76308479680b10e1e0c443058cdf044e1a1c2de829d01cd23de362869511ed1ebe19687ae92ab04ac1a2493793ae39644b5492b905a36fc40048df8a962ec210fc24f1019011e46f8047045a087c4eb8815066212e4362869506961ac44d8421f94ce0954359404791be011c10f891b9b7e258a10fc21f09711ebe12787ae92130c9411c48ff849608e247bc2551c49238e196824f1ce9237e5158dbf008e2602468c98104a209a44e241bb8376397a45fc27104b209944b4429383c60a4a11ccc2104711a163428604847335ec11c460f83c60ae227ac4f516b90a4e0da8307052606dc3074895836a1bc231ec48d1945035e25d863d01ad216e42d8a6e90e71014503485b8c5a283a0e2cf0d008d06664dc8199038a3a420ccc199177d1fde18b88a68f8b134429341e5860a079458a47b1902e02bc3f9476582561d9233bcc0909621ec20a6c1b5029a33c230cc40f080a27522d7ca2b13ee1c644564303916e3cec70a421d89623922023c0470439070e0e18b78843b0c0c10e85a1817a0acc598459d881628a2257c0bd16560ace44a892682870a2c2fa834105be050c69882b31182327a1f6c28b05be35d2181c303008f30bc0234303843a0c0c062830f1eee086c4824303896e1ae460c8047095e087410f889110de2ffc14585f506820b7c33b421f8d8a1a5471b421d8d62011a10dc2590f89011e239846b008d033e13583c6808f12bc43984af1baa216c23a84bb0d76194410d8bad008e28dc4568ee313ed011e25d86c50d2a1aec6108651043e0cc47a183c90aca033c0238ebb0fb60d2c45140cf84b2092c258841b0aae1e9c75d8c0100fa033c10e830307d20bec6278f3515b10c0e47f80fb0fd1087e25d86c50d2a1aec4048a190b5e004c467421b895e11d409284b1095217bc64d87f70c322d1c17d8303083616942ce85a10eaa086c10f8baf08ba0f9c1f68b9d08ae0e945d24895815e26f2439c40b117628046258a528bf330842fc484d909a216e2588f0a909b102c2078a588fef04945d687f7168d211620285e490571aec36286950b5d2086488862d125120264a9862d12411e7e04c879e8fef102c3aa47df97e616345fa47b1883e1e0c5d644af9a0612ba3d6c27104b224323ccc40f080a28ca358c2df0d611e4e198834a8f07103c2028a648ebf2bf43be87b117ad1cfe0a980671605063e1a3818e8def208439f4685898a17722fcc68513ed050e0a1819089b71bdc380870318321a2434a84da8a770c2c3af4515881e2832257c4af181211d428a8a3f0a7638ac429832f14ce28642028df1069514ee25784750a2a28fc29d84b70d72306474c8c2f13c114ee604832f0a762a0c5928a188a77212441585f910b1145629d84af066e113479384b71bee321405786bb1842140418886211e3a14342dd85148a7711ac29d477798a628aa29dc4af181212dc35c8c191d32167c25b86b9182a36b470485010d763084226853b13ed167e61789bc8a770c5c6c5860b0c1a28b43c984e70b9614ec2cf4767880a299a395cf4309723cb4000c6b90d7602ac6108c151c1230645ff86211e3a16ec27380008e5328b46c589f48db7101442044af8db611d46ea894d181212bc383872b122a12dc61787288e57314c39484051e86314c36286950d7630842b2832903c63c7476a8537049630f41a088448e531b1434a8f311da91c1e198830b0dcf0b541c144af86621fc42028311095d1b6e6ea89268d670c44394421983c609d410c4697880a28aa342cd8b146d19ce20289388c6b17446c145f99b161acc62945eb8af632022f2c6351d31170e0088005024d0fc62f3857707e100ae0158f8c856f153c2da4135826a0adc001454583d23bbc3b342018116151410040f18b8603c4218453585be34aa025c05905ae057a00ac535002a36cc02545af862237bc6ef451383c60d2428983068a6b14d4025454789ce0d9229ac26b147114ae35d86c51bde1eb226bc5e918b2314a03dc34703c60ca4295840706de18c409d807b0319101e09b81050bd50ef618a816e8417132426b40c78b76082a025c04b090a0052039c4070bf1012e039834d009501ce5428a39062214d403985e5192101ce29a8a39077a151c33980730b5e234418883550d1a19443d28e15018e23da339c53514720c4468586728a8f14d451c83bd1b2e1a1460485468d0b0c443cc86739efa251a29aca390a6a26d2304c36f0922041438345478a8e) (q (ReplayFast.packedGroup 6 0x3d842ef85e31a621a04095869d0eea00f40ae414d8292367c51540cb8196052418881f7029a23320fbc4b70d761b143288c210d2a3aec33e8377141e3c741ff899703ee38921bbc2d906ed13e61988c91096e1cdc35d86510eb1032e2cf814901960af45154197866a3d8434385e10bc613e2065c4b70d76308432886b9182a052425885a30ba62334450862d062e231439b860b00ca0b8c29b85c9043a065c2ef8f610c26223c2b280ca832f028c302847b1aa222e4033805b032e2b722e9c0651b8a08722d1c7d91155167e33a8149096e160c35c86bb1832194433e859f0b4611dc49245a3896e1ae460c81ad045a28d435589d68b3f08ec0d68a0e8b072334123886c8aef31e47368e890689143e25884ae89ef0c8c19f85f118f20b8c03284f719b615cc2bb8d350ba613740a781270d4e05f227bc33f0be231e46d082e31aae15cc2bb85a30b4a124416585310ba61d3432086f50e2e122427b83cc8a170bf474382c685430cfc2f88d6705c60a82257c5f118f237e416f85730aee174c244424d849a3b42149c27506860ca40f1829287d30c941a182df0516361446082b103ce0694155854d07d10526256814885670cb41c141d98a16160c28781cc8293052474181d8840b0b6c68941d9856608140ec42b3840a19d40a482b3080a12c420f84af044a167c4e8432b80b62b62159c405096a1aec32886b918320acc2f488690652144c2d042b38f72060419580a70566078c13a8fa28ceb011c00a42058cea08142af8047002a101425a86bb184212c420f867b133615045d4467b880a12d435d8c210f720bbc7c48968840b19d40a48d97080a19ec4d482048cf7101425a86b918323a6448d4675829210142588d891c91199e0f4830282930524202822b845612ea2d7c30d061625f22aac8f7096d13e6315867a87d319d4221422b8d8a1a5416c8f9083bb0cc4210414983ba28fc0ee814903b3314c35d8c210b5d052602381dd002a091c11581d9080a0fa419482df051630bc74281a5029213e40dc890087d308ac0ee89d103b3076402380150652091c16f828b1d0a069449381498686079c2a68443029205143908e2c83b3011c62986bd0c960fa4194834303b2078c13a8293852631d42aa85510a9e39ca0ecc1d9137903b6076812683b30cd4642840503b227da1f4c329002a091c4888821093e05e4157c0f502c10a4e13a81e306860ca41f4808f05260c1c11f80b5117908ae02381dd045612dc35e864b0cce0d0c16f828b034a0c940f3854d1a6205140a4812b18e601640ae80f5055e068c3e08e2c8ccf199c3dd88ac8ccf135c44e43ff864a0fb2115c4d707fd07760ee8d9f045516d63288e148457101425a86bb0ca217a446b41dd9b3e0772102cdbf11d5076625b86bb18420c5c0ec41e584e62c8a0eec40503ba135c6df8880819709dc065405180a231da0eec4050642357c2da84b303ba135c11582e30d7a192c190833d051606940f3854d0ab2110c0958149028a079410280f500b20572102c28b05c60c8415782051c59079671681e51c761c82115c4b30d763084115888b113108ae25986bb18421ae460a83350082185c45387f703b3182c25986bd0c961afc333805904ae058416b8897054e08ac0ec45b584f20c8468481dd808e07741238f0d0146269a0eec7cb03b913e64978247148d0ffe45b88b110d2091e19b87b8845b0ccc3dc41a78d161ecc73a404780022104023824708d600042da81c5008e08b40a3892b10b6053619883fe828f17d41a0832705be13a4145828f0a6a053467084cd028e1cb427c81a700420ac44acc1e9055524ae186830b12e108b600088c3000216d41ba8939125608b4533492b800216d419887a513990dd6187832f096e0e0c1ba82028b6b16d40008a2a8fb319f44fa40a18a6e02822dac00113aa29943c18f7b13990dae6e2899484c7098c791423b90da19f448a421d86d621fa094c8031b961f62073c95904760b12065c5b50252149420d40019baa000406587f28003039c202821d019627540e28001106e196e72c880e800307142268405066e12e4643865b000224aa4eac371008d26ae2028dbe8197032c073c247008d032e0658783043a032e62980e70196071402386bb184230c464b86bb184226ac20288ef04d61aca073cc530196071402386bb0d8a308434a8c3101ce16be64b898086070d0465440cb838a028c4d38c53008e071406586b90d8a1a5435d86510b5e0c0c72c8f528b5f306460a83371c12177c2d783111bbe0d544c8c2d104962eea2d7c495025614d42d740cb84ee1aac06589908a3f15e428f49d1947a1e344fb49b98c5a28da065c6bb019626e24c8c751096e1ae435d8c21192e264444449b98d721aec328867d132225f2201c4031b7d26d62a9808d1dad195e3a8894c8537195c6e240478536011c4e7436b8cfa25c2023c29b136a24e40e2804706d626e24e6c1c5131d26e64c78dcf118526d60bf873b817a1cea4d8c9b10cfa223a14dc405038a0a6c62986bb1842325c4b1436b86460cf4255836a934f26d458d429b808e314c0e289a9067a12ac14d832306d70dac765896719720af40c58cbd02e90a6e4d380a7053526d60458c609357325c47e49a98bca36ec47949a78d7e18ec35d865111a2036c12885e91101266e64b88fa91172c643c6888a9323) (ReplayFast.packedGroup 6 0xcce5a3843517390ab62288ba484870ab472041e792ee090c4d98333034b0c9417583430516393c0d281e70a990cce7418333126e25ac35b8dcf11350cce17583311c9e177c6fb42f39b061ea476a86b309ce1a2c2058c150c2e363c29485010b7615c424386d90ede284a177c6bb11fe32420c4c1131b4e386c04a808f091a04ec0c48e6502d50aae196874a85331234363425d85b202fa121c4ad1d0625dc408881d096e1aec3628c210d2a188476a85c907d2175a09ac313066604d211dc32f0b1108c62ad860483fb33942628c5083e304e4752413583be150c0fe829903e204d210fc3430ec507f6336829d1dbe07f210ec6711aa9082617e80f2832b23e40d0891c82130a440848d7c826b094c69e41178022001479b40f981f204d2083c107022e00820c9c193032a19fa0dec31d06361f3a0d1c1a30041067e0cf821f1069067e12d8253100101ce03981bd00ca06f4427807306e2210411d80a303ee067c118821d04121f443f4854b057a38f423c88110ba2206210ec7cf0fce0af423c8125043908262408067153e152c104805d0fad08c640b823106ce1f3a11dc749033e20143f9823b102d082618c81df041108c61188e98833f067c03a8852833f07dc3ed8e150caa19c440b819f1009082612889b4837b213c0398243037a20bc420825d05560cc410482ee85e30b4c3e942ef8fb609ac54d42ab84ba089438e82aa837b21040de882e842b174410a41bd909e090c178833105de06f43f4826b1536187c3e841bd85e20bbc0de820986520822177c56105dd0bc6321885285df1c4c155c26b0039090e42780730486210441788050a960974198825f0f51097617988528487210440b882f0f5e201211dcd39046335e40cf408d811a3b1c2a9421d8ffe19a4403421183ee2c6a104c0310fe506f63a187da83031f544188101103d01ce427818100e6157c0de88471c42200a0dec18100e6157c0de41f7811602243e741bd9c8e237c4064073908221442a08d7700e606f43a480750fd21b843fd41bd9aee15040de81f7041215ac5d885811765082676487d0837b2ec41908c8d067e34dc2978363042208242ac82b916e213b40de40738a8235dc10e80751a9e01f40398bb10b022ecc2b5881680e7207412e8072843b08747648ac70fa1087676487e50fa23234057856505e107de76487e480eb18742528c8d0936353c21e8cf500ea11620c0c181109d040e07181028303190c0c041d9865e2cfa0c0c18103b2217c41b884910c20c4471487030d2a0f7440e8b3f065e1fec005865a83b320bc0ec88508303214c42881d9030220b20ecc84106622cfa0c0cec90fa9032e0258e830302032c0a481f703b224944a084b70d761b14610869506fa0f744788c2f120507660c080cb009605240238345025607643dc832f145507661148a2e8303012c0658181064e1a6c0fb82db0be235ac63c82310a6607620fbc23b0197011c0a4818103ee29846cf84b70d723064121821d122a032c492421d896e1ae460c81491eae28aa0fbc04b0292011c0fb82ab096e1ae460c85f11bd6087448a8903124a0ace18b82d505650aae517893d14120c4419786e683ef0604025804709620c8c1718eb109ed06060258149008e060453081f7115612dc35c8c191eae3a0c43641f780963a0c02381490302298425b86bb0ca219f461086b9183207dc6f2823b0486150c1f6832511e23d5c4bf424392823d5c519423b8096011c287421d9eae08b44dd41f793ea3d5c11d418180963a0c023814914c212dc35d8c2103020b6c14581f7043a21b41be822d10fe1e8c447421d85160b6c18f84b71aea1aea0fbc31f096e1aec6ba88cb10da3ac4116888e8303011c0a4804b14c212dc35d8c210ca21ae460c823b0f7208b40c082ef1362029c12181f7055605bc03e837d0c1a2c7410e42ab82920df4786887e83ef07dc33e8a0c848709dc12141f79b2e232a025c1490096299a0f2c1491455032e16a80be8097079406582ab06d6052425b86b9182a1aec61086c50d2a07dc1ca86bd0c960df41bb897f137630bc0a48799096227d4394841f08f6012c39f816083ef28cc1988311192210ec1c186210f26177c16885c903ee28321b5cd9f0557052406581e5096e1ae460a86bb05563084328836b072a0df41bb85a3137630bc4bf436b9466232c188879509f2188450689950b920fa2155c0cb029212dc35d8c210d723054155839506fa0b8c1b5831f07da21fc617888e86d730840a482ab06fa194410e8c4513610aae32888cb06d619f419083df141907960a480cb055619d412384b712821aec61081e5124a0dde19884df1e3a164464241e5848e052425b86b9182a0e5448186bb18420df40f288f08557032c0a482ab0b06091c25b89410d761944610823b188e0ffc47842ab8292011c463893d14e60c747ba837514d228bc0a6867d1c0a2824149c0f50ea5053632786510cb2305435d87031b5a3bec25c40cb81960524023814d06ee29d425b86b90d761b1460c8c210d2a3d5c31089430b920d0c149832705be0a2c1f48d8511820ac44cb82ab11c615144eb42938292032c50782d506960d5c2de829304ca265a1bbc1dd029907de19383430516110c1f48d8511820ac439782ab03d238dc1328960829b0534065403d884a12dc35d86a908721af432586b90d5e))))) (q (q (q (ReplayFast.packedGroup 6 0xa5c0608129064e093c08c8d848253032c09441d3802e0a5c06086ab1bfa032c2e481d3185e07220e9c4b90d7630847af41c990020f2c40740e7802e032c36d81c901cd067e108819e8393005c14b80c103860d1c0e481d3033e08fc14b80c1068e12c420d85250c0a0b0c0c3419f852e03041a3830505fe078c0f4819f125a061a0e9c1c91dce03220e4c29701820d1c2ec85d50a9e09140f5872c8387005c06584b115da3922073cb03179e074c5e9401785be0a5c06080e70336072400b8b930386019c7708525082a1dfc73741c3972612c456c81c3091214940eb8bae83872b645c983470956063411a81c283930a5c060801701ce0a5c060819b068e2e4c5c281d315b2019c770841503761dfc29885d50e8a0ad2073c297018230bc00b80e705be2e4c14181c91709005e1458347064e005c0eacce10e5907260ea81c903a62ebc5b88d4315b1093e19380b3016a1cc4256422d86be143a108c30505fe2302073c2df05160d1c18f8ce10e5a37fc4608c9f01ce061a030c061195a3862094c6db01460844094419f85160c9c777819e8377105428f84e308720ada0cfc7311dd905be57684b901cb1aec61080e482db2124201880e81833b3c114816f01a608a40b7816d007a03040dd87fa818312bc060416f905e05b60008229007a1554116892681830004114803d033e0304417816d04aa0a8a0b6c32d0ff2096c3a540c182da093c116832d096e1b1434a83dd18da21dc12580c082db032c127822d096e21a449786bb0d7e3dd418e865118421a7c494816d02de183430580f500fa14dc2e4807706f60e04491840900be14641dc424f9812032a0cfc001045200f4127822d033e093c15182bc85cf215c7b38806857b20d400c8800849f093c25b86bb0d8a308434a8c6d125e0df44774001802a0af4173803d045221140e2800109ae0bca000c1c507ae14f400042f39b76218a173c2f305cd05360a6816c86031cec11442e7857a08a401e830112721adc0e2875105ce0c7c47981df0636253419a84b70d723a74195423984722532221c94b003223ca180c2bd045200f418043db8a3a138a195c6bb1aea21ba180c2e9063e0f6c1b18301096e1aec2398d7510d6019c19587cc87b7195c02384b70d7630847b085df038a3724174831f11e63d7c2e48442847315ac4a54103863a371c10184b718b2040a060c32506221aec36280c104710bbe1ed82d105dd02067ba84b701021aea299c0d304510af615e82f38e9e08a215ec03d128e00f41148927038a3ca463686930d1212ec20584731269093e15e825b049e23ea15ec92f04a623ba114c1b3136502063288080836708a401e82f30a6615146b9890503660cdc2a341b38a8a243c4f881b30579151e101878f1bed15164b18dcf0a7a224215ec40f057a12e229ec31f05d6044c6da8f87060234ea299cf9705e726f429e8533007a08a44de80b1121e0c442868f3105e514ce01e85328a7b0c441358cce85df0c4419282ef096d03e618880f885f326ac19b84250e6e37dc6e38d150a9214f42f085e301520be2299c905137a0cbc4aa8202896b25545ff41b382260b9c18f8339051615740d98d12820700fc081816c81f30994667408186323d74040816d004603e2114c9b31d9e08a2257c4b10485110e2218362857b1aec35c82e9063e0ce414583ed19fe226a114c817007a12c411482bd120a12bc1ba824303ba226a257c4b1111a3dd412189bf138e091c23589c0857b032c6048905137a0c444af8cce8487340c2574229807a0af44828243064a1f2c0978229138a223420784b50a5f0fb435d42bd8196302412141e78ca60b1201ec1e7057a00f44d941e7807a079c4de45159052052450640b9880a145201ec0b903b600f205cce83017100f601e81e713ed13d643d8019114d06e66e78972817300f405c8445143206e450b4445881e285a1afc4f502b2055c59c41998e5e3a7c61b414b867a0d7a05cc1e7007a27dc05c81e7007a27dc171803d03ce27dc19e836305fa06640a58445009b01346e8452388162802222c1990dde31dc63e84d1098a3afc2ee844508f6019c37b8a008a1f2b0c57581551571066627b8d1b00ce14940cc44f79ede354473b44e79ef62202256c7611dd911de45a8f75148111667c4880288731054291436b95fe373c1b5403d9d0600f20d2ca3d031300644c0403d807a10e401e81e7034a06221ffc3351bee32142f085e30ada0ffa0d2c1a51b9e26020c4c2bd031110e619e8db0831322b40898e1b091a0c9c17581891cf60c0477f40e59082325c402403d83ce039415e882f057a10e445686b10079110e3028d251e9500f600a80cb0942372419384b71ec21aec2ef86a91c561e2c51b834305be110c397803d01223bc46e1403d866a32142b68f610bc217242e68d8501ea00f221ec39511a910ee520846b148d0fa66108651063a3854702860d00fa03d429b877881cb079c07282bd105d03960f38439057a10ec15e85db08d628e407283e9130110ee7ba8a3688730af451f443580b6102c06f43ff896e1aec3288dcf0bd212dc35d8c21190a0c7439b860b0f0e151a1efc4771301065e7ba89a481cb0cd40ef8319096e321439b86b90d761b142b685490cfe19443c3819701ca05b2146c40b1b9505160a2828c86ef103c4ef436b881e23521b3c24b1ac5) (q (ReplayFast.packedGroup 6 0x12441044013823e1d9c0098106823f039c08f8e13027e09ec7b8411f89420054212811f024600f451f8c4101ea1bf2091c1cf147d047e71f811d13c20cb400085af1e9a324208ec6c7027a1822073ce95023a039c08f8123007a04a45418999010e276419a81df04a20bb40fd8b92825300f418a8a43137e260c19a81df1b8a0a6c3278285182a185409e834305ca354a091c11f023a039c51b89990eae0d84540411f823a039c54186611331047646780e781ce312c00081b8820f000450c41038c5a00f2073c0010c5a228a072c1a1049900b621e88908003039c00080e5052e005c175802d007a06cc79781df002e12dc35d86c50cde308434a88e306363d7c64b8dcf0b9224944348dc109420c9c0898da88003039414b802d007a06cc00088ef1e5e0aaa000c0e5052e00b401e80011f2e23f2000c0e5052e005c0168001007a06cc020853d07fe218a073c31f1a8e005a072c297005a1d3c0d9402d802e00b4089832705160d040ea87c8805b0394440802d01ca12dc06283df0d75039601684b70d8a1a546e7876b01ca1aac45640e59b9e0dac27388d4813b006446d402d805a21bc016809d0d56110a04ecdcf005a23bc79583c911fa365c221408185163ab43338106805b005c145813d09960b7475686c71ba61244059810702d603cc1b7802d024500fe25b8425086d006e3f889650ff1005e00b8297185e030200bc0170196039200bc01b052e030401f8e2b013a0a5c060801700361aac073803f1c5610cc08f8143020500fe00d8297018212c401f8081069215ec0944081852e030400b801b0d56039c0408143106e03e4407406f896e1ae460c86bb066e32146fb8233092a1e1c29485010bc2113c33c8d1500de0f3a01fc0e700360a5c06086ab002e11342f58147007d02063f387fb08a61fb201fc1bd023e12dc35d86511842183401f87e5106e203c1978759192100fe25b86b918321aec0de8337023a12541198787100220c43ea803f0101047e0de87e70ff61fb427c87cc820720dc39387e5065e040a08ec4b70d720cdc188874b13220e0a04ec5db093a0d246de8deb1912124424985ed09c610bc2f38521070e112c1fc84fd023e256404e40e7823a039c197842081cf0514073801b052e03046cb8a3e828b04740a1c4b70d72306414b80c1066e37dc24a812b0bbe14d208ec11d01ce006c00b8297018212c40a1894d1bd617f44ad4143848624c2094cdeb191217b424485fb09c63b6a08ec0e7002e077449340e780360a5c35580c08037005c00d80cb023a039c3fc883501f22032073c0170036047406580e7057a0cbc1888f6708b1047600d80cb023a211c4068aed1b7d04767cb801b002e039c14b80c106760ba4065816d051633fc085c6b9096d039e06587f108061f9a00dc01700360fec073810b1b920c9c14b80c106820a2c16f830303d200840da8d930e12058c2fd8e76821f0c4428640e780360a5c0a380c08037005c14b80c101ce006c08e87f9101a1f8c41a832f034e30645ff812b021e0d14430410f865e043c0d3411d8036039c094811d0286238445a832f0f71050e1ba814508ed047600b801b10ee3dd425b811d12a104a600d80e7052e03040948143110e22d418d85f50a6a04ac16c872a828711341ba8f75087504a600b894a8037006c07380170fe620140ce882e8037039c00d8129029a050c43e8885065e165c7ab414d86ea3dd400c8983028b12dc08ec5db023a1aea094c0170032218c25b8f750d7623d42ed811d85be0fa200dc0e700360474094814310fa222419785970969050e1be87030d2a2c7c456412986ea3dd42358a36823b006c073811d0252217443e4129866e3d9c456411d852e03041ba8f7508d6260c1a0828b05be2a9c1be410f86820a2c15d401b802e11ac43788f306fa1c044a286330035039e073885101ce005c7cb831f023a050c094810f11d1050e0878876823b039c7cb811d11d23dd42358a92823b005c073811d066e1d94101411d90ee3dd4235895081cf3e5c073811980322012073c31f0232039c00c8143023a043c444411d848e2214149811c8287050c12381971111050e4428f75134104a619b87b90029047618e814c81cf0a3c14b80c106760c7c14584e901ce1d1a08cc31f002e0064431810f8a5e12da073c31f0bb211ac0a140c989ba3bb2030c4a10ac61d0200bc297018230bc16f80e70196056c14b80c10d5637f400b824b0392032c41786db0eba046200bc01701ce176c0308f3f023a04a2030c01701ce0a5c06085db051638ac77780a300c20322073c01702b60a5c060814505be176c1a3810f051613a477780e7004218c40c3818d03d2067c0e185a90461067e2d685a504921812087c49d0856043c0cf844a828b0b7c0ad82970182051400b41c3892618f47ac8cbe828b176c1a384e9028a039c318818d09220dbc1a3872f03d2376c11f857505861d32073c49d0712047c073844b0852138a0cfc39d088e0ad20adc01708f62132073c389023e3b9c03b4017802e032c073824b052e030436d81c31bfa1aac13a811903921d7441741198196046440740e581ca12da08cc0cb1b7e2122073c01701961b6c16f81c303a6039c14b80c1068e018405a819f1d5d039e16f80170386032c07386db03a60a5c0608119016a02cc192815b196e086441e8c2c8233) (ReplayFast.packedGroup 6 0x245a082c01b045204ec196803d017e1eb44f68c94817f04ec299801b817e041408a82d5003637ac2fe8b9280373a0c08287a1020a18b400d8115024e006c00a846b119d04ee0568e830b41049e2bf82b310c902fe74181050f42041408a801b017e0054235862d027621c205fc2d50afe02fa08ac1050f420452082ce830209047e135881a822b02b400d88ac820b0454082811f1b2e085208fc11f0c5a11fc4a2411f8036365c05e8b310c5a0314057847f11250456082801b022a2bbc08f84b90d8a1a54185829710560bc46ef4115824e056c08a81fc82b718b400d847f10e1049e185801b065e031428688d4823f1f343fc8115881e09c440d84b8820b02b40b1847f105d034e31688070032215a00dce830035023e63480128037006c08a811f011e08e416a84b717261b142fe86951bd63ca41ab408f823e004c00d8105022a023c0698d97102d047e00d8105022a0c2c6048d970196047c33984b90d8a1a5410d847f0fd1047e0828c090196006c6cb811501a611fc40b401b820a045400d811f047227b416a8f4904ca09c447d411f80260454047821915de1c3a047c57f0199006e082811506160ca46048e0b01961e0c25c86bb0d8a308434a81270036086c11381d5011e047a093c78309721b1434a830b02b5041614b8105095217bc0e28047002612842fb8c9b05f61a840bc85c3197a049c077846508e633ea09dc30b065e136c2868d8b1501041600a8115020a004c31689450afe212a082c115027630246cb830b0c5a041425c86c50d2a062410d89068313070c4ec413b802a045414b862d0cee062411c813b04ce23d20c4c0130afe0cbc17341159d0604520b1c0ad1371045605681150492365c51e4115815a162c08a824f1812069208ac0ad02c6127c00981150ee60ca4705817d011e047c0c4424f81961e3441641898f1a249439189ba82c702b40b18c09049206246cb818e849302b42d042439812004a0b1c0ad052e1ddc35d8c210e521a5c18b862d0f1a058c4948d970bca26fa10cc27104ca203205fc0bf10ed07a600987e6808f011c0e280128367004c0f440ad843202b209acd77002502b6741813502a203040d982290e9e245a02bc057015a225a0d9cf0d036508fe15786d6836704d43a8801507e606cc00c88f300321c8c4b141b3836608fc4a884b1017a280c4f68ef7166908fe25b86b918323a644ef41359e1a04d20fec29708fe04ea09ace830026000441281b3002608e411f824318f207f417181348487004c402413590a2150c129813517a908fe00988168473004c3f942158f621eda0d9c1b30582085211bcdfd007908c67a88ade844f127c789422388f62f7210cc33f05c631e42f88d571ace08dc60842158be20b8c19f82a10a16359a108c30b05a609ac1a74209872e14442688684840733446ac817683f7097c11181a105ea02320eec1dd03421f9a0f8c3991a92013c0c341eb884a08520f2c1e5105d07a6000882483bf005c41241dd818200f43f541d79502312c50b41d5921a3e2448141d3862a1aec78386c4839f24c449080b105dd0726185825506a1070e197830b1e5a3df425c82270d761b1431f8c210d2a188414e8dde81030b74040408d86320232030ce2b00c106f636d8072836713141f841b1845226da0d3c1ef0025067e0a8801681830a5c060419d852e06ca025c1510095032e0a880ca82930f5c0a4419784ea0b2209bc275117903e61df838e819b11ac00a401388fe03340098998819b004c0668d9f026e312c44040138026033400080f906463c845b881a1142103e600988cf1b96102c2438a528027121c00940e79b9e219a009c0cd0612004c23a8014802721346e784b70d76308400980010f4e18b4399831b0e9e0be41148d971151033606680e71301033607380cd01f21a5c6df418f8c5a29020b6c0190bca13aa07cc0e7019a28aa073c0e7019a263c629831101f2039c09b86c50d2a056e1698dde82772544316891e819b12dc35c8c1902da03340ad813b1d32365c4de416d819a004c000816b922218b423f892882c7182c2e88a4082b7033409d8001002612dc2c583d70d721aec60c8c15147e249c74c82331c1236b40548501029a17e42368c15183212547048015089e122a0a6c52d0ae219ac36f413b834a033623f80cc81f3039c09d40cd8026039c0a688f30002033407c865c819b12e40008311065e0614066835501f21a320a6c0e700021aec07ccc2112e6362c4cc40e781f2039a0a2c3310705039e0a28013029a039c205894508fa24d2073c0010026039c48b414d84ca000448b85d11b063ce4196894d1b2e24120a2c013028a006423f8950828b00040098455122d050e4838d8b045104e611c8904821304e40844141923e24841ca8228823f17c408f413b802623ca09bc00112e504a616986ac82473b8c51b411f85ca05041a081f10041047644f8dc512dd041e1c4818e820701dc0d88b3681cf12e41bf86c4802711fc74a810701ce040c01e8013045e266451b89d9062609441988c90820f004c5414105880a297a081c11101cd004e0818105002618b408341118d8e04f4172811d091a044417b8176820f039c1a3800110e612cc35d8c211b6a000466e81070e52325c4b64107866209ac648410581ce040c71f8105026e1b3c09d4105868e0dbc0c58105080e))) (q (ReplayFast.packedGroup 6 0x11fc0c7878d0e510106020801b0ece191a020c013005a006c51f803f84e6157201ec30b0ffd00b601f803d005a1e84066803f0082006c03f802c808300b4020803f007a020438389bc805b0104016881700af1f2c009402d808202440168143102d00b60208817010a00fc048833d008200f42588057011e0ddc176802d07a6033425c86bb0ca230841de807d1af63c3a016c04106ee00fc01e84b1083e02b45c586b90d7630546f7802c80af010401f803d003612c44f8889b00ae103c25c86bb0ca20ef438c807d13ae0f4c78785370f21024602088170102023c042803f008200f40488331019a074c3df847d139503360208890812301044de408f810a00fc020803d021e07ac4ec4085808202140478816810b010408240818082020202bc041007e00f400d89e503d6226a020c08500ae010401f803d012205443d082e308f622ec02d80671ca5024607384b6810b00fc02b801b008201fe02584a1064605ec3508091033215f202bc11302760454020803f007a0334159858b02a2052419a878b062e1cdc25b8c851ec21ae435f819d0ade15b42f0847b0c7609442a48a290b3a130c21a8057010a01fc2818287084e03dc09680e882270454020803f007a044c25b413b807e00f408a8041096e1ae43628c150d2a0e543c98a3c81cf1aec328867d01cd044e36286950f2626e2020c115007e00f4089813b03461f6c3dd8dcf100a1f2c020885110821c740f784e1033a1efc41c41a388fe004c01f813b022a00f46b980410c5a2a020a1cd73002504ee0898115066a050c417813b0fb5050e01f803d0286004c3e588ad03d611fc51b419d862e0cd435c86bb182a308430b86150c1618342b7856d0bc2173c1b24189945a1eec4574163827a1bb2089cd9f022a00fc01e8113048620bc12c81c90d1a30846c5884b0d66102c0adc47b1071044e01f803d02b607940de811282b700fc01e808f096e1b1434a81c91371045601f803d022a058c01f803d0036045402584a102b6310407a83b7096d058e00d87a111ad049e316801b15050456058847f007e056c19e812707a6004c190803d0c5a0c5c08a8297003623741768d731a2e2a4c20784b91bd21aec29b8b37041e3adc14c83f882b700fc01e804702870cb412c83171921049e01f803d022a049c01f803d0c5a11fc0a0c01b14de135c46e412780361f943dd8848822b045404780b0822b00fc01e801b022a090c3168858822b00fc01e801b0c5a21645378405022608bc5214113865a14ea073c62d119d030600d8a188163006c4294047803628fa01fc115120a045409380c1008e00fc058886f0286044c0a08a7716e207743d080e711d9050613c86e28227044c7ba87a1123102c609380c1022a058c058814102b502c6060801b0ff6248449880b10d91058e01f811510dd056e3f687a11221050e06587f10f761faa093c03f022a011c009812700ca21bc4938141866a04ee12c879c824f00fc08a801b10f2049c23f8952824f004c08a8047003612dc31686bb039e248413c82ed121100fe08a803f024e04ec060814111e6245c53b8a4a8283045401f80c1122e04544c4413b81961fc46dd81e8824f049c3f941138fea18b43f5403f822a011c23f80130f963024009813b096e1b1434a8e371ae612dc35d8c210c5a10940098329124a244417281131b0a172430383d9007d04ee49d8c530d8a1a5471b80651251049e00d813a822b045409381410e76050c3e580151122258c234828d1395050e0a18247102d050e114801b11361e8440e414188fe0452093c115008e162c39d8127028211ec4b187711396102c27541418e760202093c0470b16045439d847f0f96020460483370452032c40a812718a504ee604804a824f0c5c35c86bb182a064c61086170c2a1cdc30585e30bc214a42e7862e822b1d3c082c9d90c5a08a2023c047129604142078047024e045402082290fd21e8443284bb0d7a192c00c823f11d5045623f8114824f011c0934115808e04540ce8041024f006c4a64115808e045402082290c5a241a08ac01b1011041608a801b0196011c0828943121e1fec70886c50d2a3b241ee887906b224c2082c041019608a43f489030f76041443283591201045600d80471f361ae435d8c15184204540ce80411299045600d8141022a0e540a1411580361e344a14105803602c405f4047808e1d3c0ce40478e9e011c4ef406f866e10946fb8dc7190a34542f180a90299011e3a780470f9600644b14047881e04143a78229008e0f5c18b8de90a7e01ba087c2290c5a224a082c74f0103006c4f04047808e02041148619062e005425c86bb1842182c30685cf0b96041419b8df5190e1e1c280852900de284c3c681f4820b08a400d89d70f1a27c205fc30b0a19020602380cb00363a6442280af0cba198c610870b0e4600542f28a7b141a211c3d58d651b5a0c5c0d385e10bc615b4305860d0b9e1b547c7401b8102006c11b80bf00020c940408513017e005c00d822904920cb412c8105192a102c2438934820b006c18040bf803602fc11b8080817f02046cb801b017d02b63c184b881030414056800106923a6c00b832505ba199c040828b1a263ab40d140ad8036285c00d80ad088a12e4362869512ae006c4128e95021e006c48b410f815a0cbc08740ad803602b44fb40bf817e) (q (ReplayFast.packedGroup 6 0x6e00089dc80330004472401780022a32009ca3b0003004c0008c2f0059004e01e8013003206e2009c0370082005c00c8037007e00b43e58013003622a43e9804b048e155c0108866802700fc016801306b600de01b83cb008d00fe00c803f00b6015c6e7897a80af016c01f84d700ae006400b840f1c4e12e43c889710d761afc29b865118421a7c7028e151a0a03d403e85c900ee0dec1c088bf0239016e01f804100ae0064037807f00f60c7402d84b70e6e1aec29b86511842381470a8d0501ea01f42e480770702213203fc4b10036015c00c8a27081e3bdc5d6406f803201bc03f83cb13f501fe037807b09ae0c7402b8019081e17146f484b913ea14dc35d86bf0ca2308434f8e051c2a341407a807d0b9211f403b89f306f622fa03dc019002e229c42e889c80df015c00c8017005a006c25888a9144e27f426b840f0f22031450784b90a6e248435d86511842042409e8e051c2a341407a807d0b923c3c03b8493020d016e06585150b8a207a02bc03f0032015c02080131b9e25d47ba87fe80af00fc01b801903ae17144fb403f806e006400b802d114e13d420784b90d7e18ec42e889d064209cc6c687d3007e1bc405381ec808f00644fb403d802e006445140378036006450c401f862e0cc40524019803e005c01b803d00320c5417184b70d761944610867d077a3d8c03e80f500821cdc68281f70a6e17246e781031005010602d802c8033006c01b803d003e0c5c02084b70d76308400c804b05c6182c35e864b14ee0b5c02c8161054e11ec0338ada8033005c01687cf00320dc43f1404185c63114016403f8642183c6224037806e00f401f84b70a5612dc35d86510cfa20ba01fc03d006e015c01f4037803e00dc01e801b0f4212dc08f8836807b11fc00f4037802e006c45b847f00821f9200fc017005a049c25b86bb0d8a194434a803d062a19f41de8f631dc601f401b87371bde371429b801f100e1db40c04037824e12dc01e80370a5612dc35d8651024600f60938017005a011c02b803d0f9618b4457888306e2027201ec017024e011c02b84b70d72306401e802d0962113431687dd115e06b418b873710e214dc0108883013a09dc64c848880430d040f183210eda0c1c04c8093052218c444a8020808f011c0098017005a18b417088ae80b709cc1908369096d015e1858017028a0b54178403f802e22b201ec03d007e011e18582d3028900fe0238037007d011e06580170c5a1f743dd8842807f005c3168188807b005c3168140806f04d4016401780ae0f2c0168017007a1c1401f4017808e00dc00b819f088a08aa023c047007a005c00d804b005a020401f4057806e005c0cf80c0808f015c0238331096e1b1434a84d9002e1aec6108037033e25cc00b801b009600b419481e301360f241b38f1c80af011c00d8017006e067c12e8a26808f005c0cf8037007a00b41a3801b009612840a8803f064631042228c570d4201f465e8187014e016406b403f802e067c01b89f6807b00b400d80170096011c26a8037033e00f401f892108a623b201fc03d005a006c00b804b008e135401b819f096e1b1434a876b12e500f6016801b002e012c02384d5006e067c0a8803d122223b413b831b0e6e14dc64c8067007d00f6016801b002e012c02384d50b1600dc0cf8225007a0cdc4fb89730f0209dc18d84eb190a1cdc1fe85230aca028201ec03d0059011e01b8017033e011c02b82470f96285c00c897280af005c0cf80370036012c48f8019181223b2023c01b0096289c00c8c0912f900de00b803700830b5425b86c50d2a3e4201fc05904c22b8a01bc01b002e012c01b84b70d7a192c25082af188100de01b8017005a006c02584d5137211ec0cf89810036012c53b815100ce28a402d8ec4806f005c258802d0036012c0cf83170e6e14dc01b81a50652078c04d82211d6e088a01bc3170e6e14dc00b862d033e006c0258151005a290400c89830652078c04d86d7044200dc1a080ec807b30c4023401780de00fc0208017019e102c316815b1095005e00b802d1862015a00bc041007e005c03d8331010a01fc10c803d0d1a308404786b31b16102c42b847b107d023e26f8040810b005c42e882880f701fc0d9803f15de00fc020807f057a01ec01680850e4a20340b687f90102034a042c03f00fe0462040c323021901fe604807b808200fc00b8cc909721aec3628c210d2a020403d807e8103020401f816e810300fc6648041002e00b4040881f04e60b8c6ca814b0fd5020601681e3007e010466484b90d720d04040827305c6239c0a587f90f1a1fc2040c24f106901fe4148965104500f673a803d06a901ee198821080df00fc0ef4057807e20ba020c0b1007f010402b83cb005a004c03f807b03c60ca401f806e80ff0a5c009802d00f600fc0b5406f8606244202bc01b008200b4009807b129901061218013005a015c13a804103c60d04473810a80af01fc0208013005a015c0378c2f017101be01683410026078c7a18f2d0aca029c122824b0545015e020807f005a0d0419b80570026078c11280bf08fe0204202806f14d902060168f431e5a0f1c2b280a706e501fe0208337005a004c01f8799097237d435c85df18321254095819113ee00b40098041066e00fc3cc84b90d7237d460c84950bbe04ac0c886f31842) (ReplayFast.packedGroup 6 0x3940bd4025835e02c2011cd9f1452007603b864314b600ec00e80231c121c3434a876b130d008e00e802300ee24d40128986807700ec49a807700c222ec03685df00460cc42b080831cb21e5c345868d1072272c60c8c15036e08cc24a86170946029c054812b0aca1404366814d0cca1194211848a810700744c34061803a0cc43d28986807700744c3802300ee009672c8a591692293a00ec03b1176302403b803b11760ca4188802500c21dec4ff826b0062244c3e3801c80c300ec45d806d00ce01cc16c805905be2baa01dc03b064a0c44198834d07da1a341aa8c2f01a100ee5008025804a121403b40258616018401d88bb01060aa449a8077004a294a041c023107e01cc3f784d50f8e204a01dc331037200ea030c0770662187c45d847900771b24625883a804b15fc0b540238622009403b80230932162c1a68083117601b4604803b0f3601841018283130e098c500408384da0cc41aa868b182a009403b8147072a272c6b48c2f1072396c5004025804a22ec03680231812162c1a6828300ce166c41c4025926a09b4198830f06aa1a3461086510d16064c60a8c191c66060c7048dad015602a42b485671c2a38146f28d050106038c29f80c6804709b4198802311760c3c0998354804704c403b806d00e6008c4998ac7021627242338a51004a2c9c4ff4023826209b419881d9004504c6136858b00ee0d340e0813111750706036807300ce016456481bd8502002c141414786623d9c4c3403b981209c42c58611069a09fc01d4131828e04c20dcc47900ed06de0d68a5482d7119c00a41478ca21a347c541338d1a194445d81318da2293a096c0f51aba1d52085c2d9002a0cdc6fd8c190d16337a007c39709a2133c1cc800f00221c52083c2d905ae042a080c16b020e043c080812c80b714742f98579036e145a01ec26b03220b54185823b002a015c025832f069611ac01e40258b16051c16f8c2f00b60092011cb331265000e135832f0622307c59983550c4e1ea46c1868b0d1a14e460c81930ca2060c70a8133026201ac01180030c5218943e381e1079e18fc24585bf053e18aa012c643004a26320d9c28b0672079a0d7cd730031069e18f820480b70d342c5805a834b00b40738b088333012c074c1a1007d035e074810b061e035a074c30b062a03a20c4c111011a044a016c02d006d040e05180e7162501ee135807a81cf2344073810282e30624089416b82d6012a03cc079087d048656481211679058602b871902150526633839a821311e41c640ff81fe0582046c17103de01b40cc810b01ae154c7078261061a195417a832f06620cb4338808d023a04240d882011bfa05220ccc06d002607ec0494171811607bc02b806d03220c4c0cc808500f603a40d281710caa19c40ff41a5854a08740ff419985a6064602b804a81cf022c04380e6819b285c07d8190818b06643ef858f0b262fe205fc0bf019a0cd406240bf86620cb405f41a385a6043a0cfc3bb0db906760ce875f0efa1cd20cec75f033a0ec41d18af6833b2bc41d58bd883332ff45fd859517ed06562478c428323285c07f88da8077161430d8b82804b0094440803b064e00c400c403b804a22041888331069a267c01d810518521f9c3de88eb04e22cfc60588f10bbe372416f83410e120a0c68c805905b22b8201dc99f06221ef40128881069a0054036826d1daa1a2c60c81ad0ffa0b7c0c84025933e0cc40ca8015072a363c30b85e10bc6159c4b182df06220cc41a6828304da3b546c187a90d161a342e485370a8214fc0c986510c46381470a869901ea01f401282b500762df20cac31106621c3434a8c328323134c76a418f866e3daa0c4c881030303ec16b80590c923812064c33905c60c7c1458aa3019234c20bdc01b04ee00620b7cf6f18ee335a028c1af00a23dba090ce61024105b62628de680030004746416b80022362039c00100e5056e000875a829700043524149800226b20a2c0011d55050e000880a82830004485413b8002298a09ac00114d504b60008854824f00045424123800221d208fc001127d0476000891c823300044194115800228c2089c00112f104460008a0a821f0004413410d80022872085c00113f104260008a24820f00043f04105800223e2081c001132503de000898481db00044d140e9800222ca073c0011191035e00088a481a7000420840cf8002274a066c0011385032e000884e818b000452640c1800229e205fc00113dd02e600089ae816300044c540ad800a00440e08c06814b02cc3b440a186623d6a04ec54f03f2091204dc4a7198a37740064099869234fa049c00111a50246027839e811f00044bc8c39134502160008f2513090206000819480ff000478f407b80023bca03bc00114ad01b60008077185201b203bc4850002285418480210026006400081111b2e257423f8211007b000401e868c80df0e5c283820880b70cc439e4021890a00040108e6880af0004036404b80022852023c6eb03160bec72e4021890a00044ee802104b211fc0008a7f065a18d2020c00114fd00fe000899c80430004010822f147500f66108eb8806f00044a4402188fe00dc010848500023a344a7890b0ba209641698d808043121400089dd006e0c5c1698020806f12146cf8012805b000405789dc804309641968e4b1d31)))) (q (q (ReplayFast.packedGroup 6 0x1f6c09587f300062014043808b1b3e1f6c24a85b50cb9027e2408018813b13b4011400388de00547868073181221440f7882f0fe6000c3ed408b90a6190c0654089807e106a040cc05027500fe01f807b8042355a01fc07b007e2e1203fc07f013900fe01f841900ae1054044806d00e6041c03d801304ea16ac03f808b0bd637f46de8015091a08ec101811f020a02042a58b6e8117106402b841500f60224009803f04ea01fc0368073020e0ff40458691013b0d3c19880168117015c039863b00b2037c046808b0275023608980b9164e11ec076403f8832015c20a808900da01cc03d801307fa04ec025801b03920164348868f0c76192c70b80df007e01f419480ff0082127c157817c811302741728419082a04ec20c808d0112024a046c09d0832015c20a809f014203dc04681148143106402b8415013a027c0c482d30205027e20c807b082a0ff404f80930026015c050863b01b6029c01680a501561a3432880c7027502ae108804a814b341c05f40a18caa1a4406381110392033a04fc41900f60ff404f8bb90125027e13a81e30832105402b80a7193a024c04f81150222030416980a0813f106403d805701ae37b4328868d04ea078c0538c9d00263b5400b409d8832015c03d841500e6041c04e810316f609d42d58b8f014a2c4c728809f041e05ba052c07300b22b2c1e08b8707c204ea04ec419082a01ec292809d014a024c039805900ae064404480fb022a04843ca85a518f20302052c07316363944051c0591592083c1098207057206fa04ec419082a028c0738b1a80f71064052807b083235dc04e40a584ae006a04ec261007d01ee20c8100807b00f401b405b813a08641348800801709ac130898104d60404055800b115a02ac61780a50246381c32c870304d601ec02d85370b3227da02dc05b024610cc08080ab001604940528059049603f438d80671571029608080ab00b6045c0398417049609ac13088010aae066c3cf80a4824709ac009826b08f228da055c26b0155045e135826f10690406135801280770d040c28183014e04ac01d40e9974e00745cb40d1965204a459640ab84ae26f202dcd69049635bc0a2805b049635bc03dc26b01a1016e6b48dd3016602d409e813f068e092c6b7848705ca01ec0f885310156016c2fd85510b6204dc11e8cc281a309bc51e40c9800a0e42057cb9115aa055c5aa405188f21204279402182a2008420b849901a213040a180c9015e008413b84a509462784028801481a30324091815100422d2413b87b08193008423781511b3e050c09180e90042105c5a4827904ee058c19c816705160c7c16d8e6301920584080815b022e069c158844918b503266cf827904ee03447a880c882cf20443e9820d0ffd058e0a88015028604bc0108b4904ee10b40a88d9f0246008420b8b4904f209dc0ad8195017a316c16680c282b713747a885b88287367c0a181510042048c13b841704f20654080815b00ce3b841e28c5e82b7029c0618f5102de0d746b341439b3e056c0a880211692048c0a1886e82c3137466087b482b709e40a88021169223ca064c31f0246054401084171692126413c827706720a2c0648e630ab60fda0a1cefd00b21fca091c485004104061ce8ccd042e316a074c1510042105c0748279052e06ac52540e982a200842378015090a2d2413c82770c86367c44080e9020206043f341019f623a6432e86511dc611e440340e991d61ff40c7896a80430404010814304ee09e40a88191052e04040b0816301d20c5c0bd815b024602bc05e8b2082c706ac68d81a9082a259c02e802d15510086010817a82c309dc0ed40e984f203a40c8414384f200fa080cd9f0202064414b81a104f205c40a1410183220a5c0a88279020206ac5b8415b810e093474b8dc48203064414b815104f21054033805d158a29dc6ac8101157105460a8805704ee09e46cf80a302b6058c0a88161032223440d0816a82c305c40ed807282a3058c13c815b1b3e028c0b3815102c2234455084810271054620c815b04f2367c05188d102a2121403941679ee6347413b816719ed058e0b1827902b6367c46880a302c22a7c0b184850902019a0b5cb0d1a9a354468d8b0f162e071c54f416384f2367c13b80bd014606920b0c05900ba120c03940d980ba03620adc16300e6058413c8277049604ec4c780591b3e028c4618319010e056c49c8d1d19ee2a7a0b1c13b1ad209dc05e893904f2058401080a3015e230c4c780871611058613b89ce82b702bc144415182a2019c02f8a9e80a306b432f864b025e05fc0a8827904ee1204033805f1576057c26e82d11d9e06a40288cd6829b017c55d41478742146a069c3a101a500761d9801c80bb017400e413988020072099c40d003904c61d8801c825b0ebc00e4129875a007208dc3ab003904661d4801c821f0e9c00e410b874a0072078c3a3003903961c9801c81c70ed400e40d185b606ca063c6d102c1026e08d809a815b0ca405640a5814a1f0a010c225004102c623080f08157065c0b140a9821e04a40a1409d843220d2041c139025e191203bc0fb01fa25d202fc05f0039018608381a3023100ee298809c804b1bdc00e4023879a067400ec01d145201dc01280231d9e11e40968125168d00962428023117600946e286550ce2021c0ad83191ade) (q (ReplayFast.packedGroup 6 0x11419d8d9d06c6019c18f804e808b002c00b841d0056008c01d8021009a012402b8f97008a17b46d5812519ca33ac78b8321045a1be411883f8809300f40058049002e008c041803a809b012400b8023007a00ec005804d0107019c2c280af01060532038c22d08be0092036c07100d901f626e82c30b0e1812038c0711446054c0ac811b16b101ee5608119157d01c6036807d144605545608119157901b6038806d169a046c5a7401b80360b3403d802101130afc22e81be80f7006c166802108ba335a01fc073015600fc567405180a20fbc03d4087892e1ad4058860480db01c403680e31695007e00f8bf1160a046c5f6401b88be006a042c04101c60272040c11b02522d8a03fc08100cb019403f811b160d02065f98beb02522c0a03fc11900c901f65738ae502322ba203dc4dd006600b203cc029005900fe5a08159171500e60158043191600e422383eb07c603e424b84c900f203bc01f8430800f00ac021838d0716001c26484c70e220f5203cc03901de30947a2407787320e5c26280c880eb0e641cb80111e6501c60508ab0803f007c57c80e317d101b60948119156101965f780e315f5013e092822c808f011c0c5804f0c6e0d1c67c84568003024c000405180a20002001c00300010176084800080b30654000405780ea0002029ccf50001013630e800080971f0c00040499ee60002023c6eb000101166468000808712f4000403f88e2000201ec46f000100ce25380008063105c000402d89820002015c4bf000100a624c800080471214000402188f2000200fc11902522c02009c06700171204000c00b0026007c000803d01950066043806480030004005c07b0031000600580010025007e0368000802f0084034400d80aa00b2005c00d00ae00340058017007e006200bc06d00ce017456c400b802e12846048203001a01b4005806700ba0664562400b802e01b40058343094211ec2b1801f0df605e404b82fd0e5e087c24885fd01e60b3c026871e803f005c036800b0686007c23d8023030e030c04b8cbc8047005c006806d00160d0c23d856300460e14638872f1e220a442fe860100320b3c14a82350375008e00b800d00da002c6cf8343003e00cc6ea84a11812080c00c802304f608d40df401f802e00a437d808f008633ba005c017094230241018d9f001a002c03683d700620a0c2c58045020e011c292847b19ae398401586fb0e3e012400f404780ce01745654045801a02e2018cb7b16ce041c0548084803f2da45c58b89171a139427f8119028e1b4c34180d2801b01b4018801700f2129c17d818b002e1bec0758b45082e007c02280070019011600b83270df60bec253818b01d6026c7518cc701762d1420b84130942302410182ff008a129c7518149004a024412085090b4e07cc4cf80770132027a00bc06d002e015c52480168067149400c401f9b3e06f200bc073002e00cc00f8045094e367c005807d068600c430f8071198a062c17e8173006a029c09580d50c72192c0af82d1008d00ce0398d9f020e005c0198e2f0e72374435140338686367c005801700e600a40298059006601fc6688085158900ce6cf800b0066012c03fc6030145012e6688f4704f60dbc15f80b6806701646cf8095006609ec1418ac51b2e02245678081009606840464053802e0d0c0148d9f0016312403940298e7200a40b28186808f375424d85b31b3e12040298b45004a34bc56481591679005e00b86cb18d6011c253849b0f12029c09580f500e6367c005801f02ba193431d80dd07fa2d1200fc48100bd005e00c8017065205d4603849f1da602b47508089003e030c13a80ba802f367c039801f04f60d1c044808f002637f46cf800b020e01fc3468c21002d023e0c68187091a05dc3a280c2802f02cc05a836d002e012c1988b27011e325c09a401f9b3e01cc0058e8301122dfc04080170096004c292801e808f126c253804680f3025c038400d9a960bec253849b0f121b2c00680791849026e63884410135011605e80450e8a1a8c36540bd894e1bac0c5804305f63a8205cc06d01950246282852709f617ec04840ab826604e4532406580ca2f8204cc591176502460e5809919d5008e2db809100450296566812d15a102865598119155d02760988b98812712041fa8c5b02da082c1e88397013a1332043c08701e2046c579408795f604c45ed407795a62e6c0878ba280c32b645ce810f174901060748ace806f01dc440402d858a118c0e6401b810e006c5cc80f11741006e09681191729000600080170126015c02587950196312c23f8040800317c4681800105ca00643c28e831b4231e46cb84910ae6121c3a683970bfe02f4080802d165203445968119006e36bc00d40018002365c00c40018aee0184308808b1d06024c2bb80130002035c68180a116da029412a8140814b3dac09340a18362047408682550475027e5e58bcd021e2b8a043cb9f172e042c5d340659606043c5f5403b80e6032c04386c30196021c03984171692214c6cf87db00ca2014039831d0fe60cdc010820d1b8a205c327865918321c0c17184f10a3a148401d40878196021c7b9809f0006201204fcd9f0fb6389c4284087819602840438f0d1009021e6cf87db10a2150c6f28d9f0fb6021c42886ff04d218ec68e80a7013e04cc06c40a19b3e) (ReplayFast.packedGroup 4 0x62c00c800707c6021a00cc02b0086002c0108c7f09de00c41f184970f8a0de200bc0170066009c0058018804f002c010807918fd006601983430036062a00bc00b0042005c02c80190bfe17ec79e8c7f006a00a401683f70922171c1ed401980460034005806700fd005e00b8035005e3b940614017807a0054006800b00423cf41c884f3071a0f5c0148053189a2ebc5d28bad018a03940a5400d807a008400580768003002c01e80010042003403740018026009c005801900260004011803b002e0f0c11640178016008422e80130002009c011803b00da1b946cf8125194e0c7c70040138046004a000c0230016019c0118d9f004e002c01e802100b2005c7678125007e00a401680331ace0c840ad800100a20fda013c0230016005c03480671d9e359c190827d004e012c69984f6804f00f4022802309ba359c17d82fd1b3e008476781250016019c01580430076009c16385fb0162125c03883e300b9009e6b38321008a3b3c01e802309ba06a400b806904fa367c0ad801500420494005806708be00ec1618d33036a1b040a780e1009217fc79e8de3176200dc59d805f154a2b5c55a8aaf153a2adc55685bb0a0214a4072806b004d00de0668543006d0126022803d00460084005806708be01f40058024808b008c01d800b0042))) (q (q (ReplayFast.packedGroup 3 0xac004800f00ea0f9424b4009802600042fe8bb7007a002400a40138042002c0008603002602240124001802e002c01e80010a22015416540178016117c000c00b0002004c030400780f62af2001c08116c2038c5af4001801a002c01e80230042005c01c8015000e006400180010bf62edc004c2ad16ad000e03986e90459000600b802b008600f401083e3092e000400484311b4617043024001802e010c01583e3092e00c40108023007a002c0038019007200041c885870992181421885df0022018c116808b000620bc02d8c0a803300ac02184dd07220e3426483e306a5001e00b802b0086002c01e80210686) (ReplayFast.packedGroup 2 0x160008603001600f40118021008600ac004845b001e00c40098bb1000a21445d9858d175d001600580010c06008c004845f004200f40cf8399000a0e5c2628391003200440158043001e01d424b83e7184a2a2c00a8601008e005a00ccb5316a2007455d4017825e25141998bb48027008401e800b0086)) (q (ReplayFast.packedGroup 1 0x2c0b48003001a0192001c02100160004301800502d211742fe803d16d6003400f80150036000c2288af503a22f92003c041010a0292001c003000d) (ReplayFast.packedGroup 0 0xb00060014000860302d2001a001c0010c06))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21489 : (runProg 6 (evenMask 217) (s21489,get4 s21489 0) p21489).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4437 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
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
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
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
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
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
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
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
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h20 h39 h46 h47 h62 h64 h72 h80 h84 h91 h103 h108 h124 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := (R u91 Z1360 91)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u126 := (R u62 Z3158 62)
  have u13 := (R (R (R (R Z6345 u16 16) u64 64) u80 80) u128 128)
  have u77 := (R (R (R (R Z6346 u16 16) u64 64) u80 80) u128 128)
  have u125 := (R (R (R (R Z6348 u16 16) u64 64) u80 80) u128 128)
  have good : Claims4 f s21489 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4955,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1119,(R (R Z5609 u39 39) u103 103),Z1119,Z1119⟩,(R u8 Z2043 8),(R u124 (R u108 Z3094 108) 124)⟩,⟨⟨Z255,(R (R Z5094 u39 39) u103 103),Z255,Z255⟩,⟨(R (R Z1252 u72 72) u84 84),(R (R Z5819 u39 39) u103 103),(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,(R u124 (R u108 Z2285 108) 124),Z3591⟩,⟨⟨Z478,Z5224,Z478,Z478⟩,⟨(R u93 Z1489 93),Z6861,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u49 Z2586 49),Z3878⟩,⟨⟨(R (R (R Z746 u13 13) u16 16) u47 47),(R (R Z5456 u39 39) u103 103),(R (R (R Z746 u13 13) u16 16) u47 47),(R (R (R Z746 u13 13) u16 16) u47 47)⟩,⟨Z1749,(R (R Z7429 u16 16) u80 80),Z1749,Z1749⟩,Z2835,(R (R Z4437 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4981,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1146,Z5642,Z1146,Z1146⟩,(R (R Z2081 u72 72) u103 103),(R Z3263 u125 125)⟩,⟨⟨(R Z296 u72 72),Z5118,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1321,Z6723,Z1321,Z1321⟩,(R u109 Z2364 109),Z3665⟩,⟨⟨Z506,Z5246,Z506,Z506⟩,⟨(R u93 Z1528 93),(R (R Z7068 u16 16) u80 80),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u124 Z2665 124),(R (R Z4092 u39 39) u103 103)⟩,⟨⟨(R u20 Z894 20),Z5488,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1818,(R (R Z7455 u16 16) u80 80),Z1818,Z1818⟩,Z2872,Z4588⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5021 u39 39) u103 103),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1196,Z5734,Z1196,Z1196⟩,Z2171,Z3417⟩,⟨⟨(R Z352 u103 103),Z5152,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u91 Z1395 91),Z6773,(R u91 Z1395 91),(R u91 Z1395 91)⟩,(R (R Z2485 u80 80) u128 128),Z3762⟩,⟨⟨(R u91 Z546 91),Z5281,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u93 (R u91 Z1590 91) 93),(R (R Z7194 u16 16) u80 80),(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,(R u62 Z2748 62),Z4164⟩,⟨⟨(R u20 Z993 20),Z5536,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1857,(R (R Z7560 u64 64) u128 128),Z1857,Z1857⟩,(R u113 Z2927 113),(R (R Z4646 u39 39) u103 103)⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),Z5053,(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨(R u20 (R u8 Z1213 8) 20),(R (R Z5790 u39 39) u103 103),(R u20 (R u8 Z1213 8) 20),(R u20 (R u8 Z1213 8) 20)⟩,Z2231,Z3464⟩,⟨⟨Z406,Z5179,Z406,Z406⟩,⟨(R u91 Z1445 91),Z6818,(R u91 Z1445 91),(R u91 Z1445 91)⟩,(R u113 Z2520 113),Z3826⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z5422,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R Z1654 u128 128),Z7364,(R Z1654 u128 128),(R Z1654 u128 128)⟩,(R Z2785 u126 126),Z4336⟩,⟨⟨Z1065,(R (R Z5565 u39 39) u103 103),Z1065,Z1065⟩,⟨Z1943,(R (R Z7747 u64 64) u128 128),Z1943,Z1943⟩,Z3011,Z4916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4960,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1125,Z5619,Z1125,Z1125⟩,Z2047,(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩,⟨⟨(R u8 Z262 8),Z5101,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨(R Z1278 u27 27),(R (R Z5827 u39 39) u103 103),(R Z1278 u27 27),(R Z1278 u27 27)⟩,(R u108 Z2290 108),Z3613⟩,⟨⟨Z489,Z5229,Z489,Z489⟩,⟨Z1500,(R (R Z6886 u16 16) u80 80),Z1500,Z1500⟩,(R u113 Z2605 113),Z3882⟩,⟨⟨(R (R Z772 u77 77) u80 80),Z5467,(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨Z1756,(R (R Z7435 u16 16) u80 80),Z1756,Z1756⟩,(R Z2839 u103 103),Z4516⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4987,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1158,(R (R Z5709 u39 39) u103 103),Z1158,Z1158⟩,(R u109 Z2115 109),Z3325⟩,⟨⟨(R u8 Z302 8),Z5126,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1330,(R (R Z6747 u64 64) u128 128),Z1330,Z1330⟩,(R u109 Z2420 109),Z3708⟩,⟨⟨Z511,Z5261,Z511,Z511⟩,⟨(R u93 Z1534 93),(R (R Z7073 u16 16) u80 80),(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u49 Z2682 49),Z4118⟩,⟨⟨(R Z930 u84 84),Z5495,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1824,(R (R Z7463 u16 16) u80 80),Z1824,Z1824⟩,Z2879,Z4604⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5028,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1200,Z5742,Z1200,Z1200⟩,Z2182,Z3433⟩,⟨⟨(R u8 Z359 8),Z5160,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u91 Z1409 91),(R (R Z6781 u16 16) u80 80),(R u91 Z1409 91),(R u91 Z1409 91)⟩,(R u113 Z2508 113),Z3767⟩,⟨⟨(R u91 Z555 91),(R (R Z5287 u39 39) u103 103),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u93 Z1594 93),Z7240,(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u62 Z2752 62),Z4204⟩,⟨⟨(R u20 Z1000 20),Z5542,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R u108 Z1862 108),(R (R Z7642 u64 64) u128 128),(R u108 Z1862 108),(R u108 Z1862 108)⟩,Z2946,Z4676⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u84 84),Z5062,(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨(R u8 Z1217 8),Z5796,(R u8 Z1217 8),(R u8 Z1217 8)⟩,(R u108 Z2270 108),Z3524⟩,⟨⟨(R Z429 u13 13),Z5189,(R Z429 u13 13),(R Z429 u13 13)⟩,⟨(R u124 Z1452 124),Z6833,(R u124 Z1452 124),(R u124 Z1452 124)⟩,(R u49 Z2530 49),Z3853⟩,⟨⟨(R u108 Z611 108),Z5427,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R (R Z1658 u80 80) u128 128),(R (R Z7400 u16 16) u80 80),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,Z2792,Z4356⟩,⟨⟨(R u93 Z1082 93),Z5573,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1961,Z7774,Z1961,Z1961⟩,(R u124 Z3028 124),Z4923⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4966,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1134,(R (R Z5625 u39 39) u103 103),Z1134,Z1134⟩,(R Z2051 u39 39),Z3211⟩,⟨⟨Z282,(R (R Z5107 u39 39) u103 103),Z282,Z282⟩,⟨(R u93 (R u91 Z1292 91) 93),Z5839,(R u93 (R u91 Z1292 91) 93),(R u93 (R u91 Z1292 91) 93)⟩,(R u109 Z2318 109),Z3617⟩,⟨⟨Z496,Z5236,Z496,Z496⟩,⟨(R u62 (R u29 Z1504 29) 62),(R (R Z6934 u16 16) u80 80),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,(R u113 Z2615 113),Z4062⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5475,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1762,(R (R Z7440 u16 16) u80 80),Z1762,Z1762⟩,Z2844,(R (R Z4524 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5005,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1175,Z5720,Z1175,Z1175⟩,Z2133,Z3335⟩,⟨⟨Z317,Z5142,Z317,Z317⟩,⟨Z1355,Z6756,Z1355,Z1355⟩,Z2435,Z3718⟩,⟨⟨Z525,Z5267,Z525,Z525⟩,⟨(R u29 Z1557 29),(R (R (R (R Z7081 u16 16) u64 64) u80 80) u128 128),(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u113 Z2719 113),Z4136⟩,⟨⟨Z934,Z5512,Z934,Z934⟩,⟨Z1831,(R (R (R (R Z7482 u16 16) u64 64) u80 80) u128 128),Z1831,Z1831⟩,(R Z2888 u128 128),(R (R Z4624 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5032 u39 39) u103 103),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u8 Z1204 8),Z5754,(R u8 Z1204 8),(R u8 Z1204 8)⟩,Z2209,Z3452⟩,⟨⟨(R u8 Z366 8),(R (R Z5166 u39 39) u103 103),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1413,(R (R Z6787 u16 16) u80 80),Z1413,Z1413⟩,(R u113 Z2512 113),Z3774⟩,⟨⟨Z565,Z5294,Z565,Z565⟩,⟨(R Z1628 u64 64),(R (R Z7297 u16 16) u80 80),(R Z1628 u64 64),(R Z1628 u64 64)⟩,Z2764,(R (R Z4222 u39 39) u103 103)⟩,⟨⟨(R u20 Z1005 20),Z5553,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R u109 Z1905 109),(R (R Z7681 u64 64) u128 128),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u62 Z2965 62),Z4907⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5066,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u8 Z1221 8),Z5802,(R u8 Z1221 8),(R u8 Z1221 8)⟩,(R u108 Z2275 108),Z3531⟩,⟨⟨(R u65 Z447 65),Z5213,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1470 29),Z6842,(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u113 Z2552 113),Z3861⟩,⟨⟨(R (R Z696 u13 13) u46 46),Z5434,(R (R Z696 u13 13) u46 46),(R (R Z696 u13 13) u46 46)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R (R Z7410 u16 16) u64 64) u80 80) u128 128),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R Z2810 u39 39),(R (R Z4389 u39 39) u103 103)⟩,⟨⟨Z1101,Z5583,Z1101,Z1101⟩,⟨Z1971,Z7806,Z1971,Z1971⟩,(R u124 (R u91 Z3032 91) 124),Z4928⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4972,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1142,(R (R Z5631 u39 39) u103 103),Z1142,Z1142⟩,Z2073,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨Z292,Z5111,Z292,Z292⟩,⟨Z1309,Z5859,Z1309,Z1309⟩,(R u109 Z2357 109),Z3632⟩,⟨⟨Z502,Z5240,Z502,Z502⟩,⟨(R u29 Z1508 29),(R (R Z6941 u16 16) u80 80),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u20 Z2647 20),Z4082⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5481 u39 39) u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1813 u103 103),(R (R Z7447 u16 16) u80 80),(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R Z2864 u64 64),(R (R Z4559 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5013 u39 39) u103 103),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1184,(R (R Z5726 u39 39) u103 103),Z1184,Z1184⟩,(R (R Z2158 u44 44) u46 46),Z3394⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z5148,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u91 Z1388 91),(R (R Z6763 u64 64) u128 128),(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64),Z3758⟩,⟨⟨(R u91 Z541 91),(R (R Z5277 u39 39) u103 103),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u93 (R u91 Z1580 91) 93),(R (R Z7187 u64 64) u128 128),(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,(R u62 Z2736 62),Z4152⟩,⟨⟨(R Z985 u84 84),Z5532,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R Z1844 u44 44),Z7501,(R Z1844 u44 44),(R Z1844 u44 44)⟩,(R Z2892 u128 128),(R (R Z4632 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u20 (R u8 Z158 8) 20),Z5041,(R u20 (R u8 Z158 8) 20),(R u20 (R u8 Z158 8) 20)⟩,⟨(R u8 Z1209 8),(R (R Z5764 u39 39) u103 103),(R u8 Z1209 8),(R u8 Z1209 8)⟩,(R u108 Z2218 108),Z3458⟩,⟨⟨(R u8 Z376 8),Z5173,(R u8 Z376 8),(R u8 Z376 8)⟩,⟨(R u20 Z1430 20),(R (R (R (R Z6792 u16 16) u64 64) u80 80) u128 128),(R u20 Z1430 20),(R u20 Z1430 20)⟩,(R u113 Z2516 113),Z3820⟩,⟨⟨Z579,Z5302,Z579,Z579⟩,⟨(R (R Z1632 u16 16) u64 64),Z7344,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,(R Z2781 u126 126),Z4240⟩,⟨⟨(R u20 Z1010 20),(R (R Z5559 u39 39) u103 103),(R u20 Z1010 20),(R u20 Z1010 20)⟩,⟨Z1930,Z7735,Z1930,Z1930⟩,(R u124 Z2987 124),Z4912⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5072,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1242,Z5810,Z1242,Z1242⟩,(R u124 (R u108 Z2280 108) 124),Z3555⟩,⟨⟨Z466,Z5217,Z466,Z466⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z6854,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,(R u113 Z2557 113),Z3874⟩,⟨⟨(R (R Z720 u77 77) u80 80),Z5438,(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R (R Z7422 u16 16) u64 64) u80 80) u128 128),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2820,Z4428⟩,⟨⟨Z1114,Z5603,Z1114,Z1114⟩,⟨Z1975,(R (R Z7836 u64 64) u128 128),Z1975,Z1975⟩,(R u124 (R u108 Z3081 108) 124),Z4933⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4957,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1121,Z5610,Z1121,Z1121⟩,Z2044,(R u124 (R u108 Z3098 108) 124)⟩,⟨⟨(R u8 Z258 8),Z5095,(R u8 Z258 8),(R u8 Z258 8)⟩,⟨(R (R Z1253 u72 72) u84 84),(R (R Z5822 u39 39) u103 103),(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,(R u108 Z2286 108),Z3594⟩,⟨⟨Z483,Z5226,Z483,Z483⟩,⟨(R u93 Z1490 93),(R (R Z6862 u64 64) u128 128),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u49 Z2591 49),Z3879⟩,⟨⟨(R (R (R Z747 u13 13) u16 16) u47 47),Z5457,(R (R (R Z747 u13 13) u16 16) u47 47),(R (R (R Z747 u13 13) u16 16) u47 47)⟩,⟨Z1750,(R (R Z7430 u16 16) u80 80),Z1750,Z1750⟩,(R Z2836 u103 103),(R (R Z4440 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4982,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1147,Z5643,Z1147,Z1147⟩,Z2083,Z3318⟩,⟨⟨(R Z297 u72 72),(R (R Z5119 u39 39) u103 103),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1322,(R (R Z6730 u64 64) u128 128),Z1322,Z1322⟩,(R u109 Z2409 109),Z3668⟩,⟨⟨Z507,Z5258,Z507,Z507⟩,⟨(R u93 Z1529 93),(R (R Z7069 u16 16) u80 80),(R u93 Z1529 93),(R u93 Z1529 93)⟩,Z2666,Z4104⟩,⟨⟨Z926,Z5489,Z926,Z926⟩,⟨Z1819,(R (R Z7456 u16 16) u80 80),Z1819,Z1819⟩,Z2873,(R (R Z4591 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5022,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1197,Z5737,Z1197,Z1197⟩,(R u108 Z2175 108),Z3424⟩,⟨⟨(R u8 Z354 8),(R (R Z5157 u39 39) u103 103),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u91 Z1406 91),(R (R Z6778 u64 64) u128 128),(R u91 Z1406 91),(R u91 Z1406 91)⟩,(R u49 Z2505 49),Z3763⟩,⟨⟨(R u91 Z548 91),Z5284,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u93 (R u91 Z1591 91) 93),(R (R Z7198 u16 16) u80 80),(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,(R u62 Z2749 62),Z4176⟩,⟨⟨(R u20 Z997 20),Z5537,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R u108 Z1858 108),(R (R Z7611 u64 64) u128 128),(R u108 Z1858 108),(R u108 Z1858 108)⟩,(R u113 Z2933 113),(R (R Z4648 u39 39) u103 103)⟩⟩,⟨⟨⟨(R Z189 u72 72),Z5058,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u20 Z1214 20),(R (R Z5791 u39 39) u103 103),(R u20 Z1214 20),(R u20 Z1214 20)⟩,Z2235,Z3465⟩,⟨⟨(R u1 Z408 1),Z5182,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u124 (R u91 Z1446 91) 124),(R (R Z6828 u64 64) u128 128),(R u124 (R u91 Z1446 91) 124),(R u124 (R u91 Z1446 91) 124)⟩,(R u113 Z2521 113),Z3827⟩,⟨⟨Z593,(R (R Z5423 u39 39) u103 103),Z593,Z593⟩,⟨(R (R Z1655 u80 80) u128 128),Z7371,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,(R Z2786 u126 126),(R (R Z4338 u39 39) u103 103)⟩,⟨⟨(R u93 Z1070 93),Z5566,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1951,(R (R Z7758 u64 64) u128 128),Z1951,Z1951⟩,Z3016,Z4917⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4961,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1128,Z5620,Z1128,Z1128⟩,(R u8 Z2048 8),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64)⟩,⟨⟨(R u8 Z263 8),Z5102,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R u93 (R u91 Z1281 91) 93),(R (R Z5828 u39 39) u103 103),(R u93 (R u91 Z1281 91) 93),(R u93 (R u91 Z1281 91) 93)⟩,(R (R (R (R u45 (R Z2312 u13 13) 45) u46 46) u47 47) u61 61),Z3614⟩,⟨⟨Z491,Z5230,Z491,Z491⟩,⟨(R u29 Z1501 29),(R (R Z6902 u16 16) u80 80),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2612 113),Z3885⟩,⟨⟨(R (R Z773 u77 77) u80 80),Z5468,(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨Z1759,(R (R Z7436 u16 16) u80 80),Z1759,Z1759⟩,Z2840,(R (R Z4521 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4990,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1167,(R (R Z5717 u39 39) u103 103),Z1167,Z1167⟩,(R u109 Z2116 109),Z3327⟩,⟨⟨(R u8 Z305 8),Z5139,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1341,(R (R Z6749 u16 16) u80 80),Z1341,Z1341⟩,(R u109 Z2421 109),Z3710⟩,⟨⟨Z512,Z5262,Z512,Z512⟩,⟨Z1553,(R (R Z7074 u16 16) u80 80),Z1553,Z1553⟩,(R u49 Z2688 49),Z4120⟩,⟨⟨(R Z931 u84 84),Z5498,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1825,(R (R Z7464 u16 16) u80 80),Z1825,Z1825⟩,Z2882,Z4605⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5029 u39 39) u103 103),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1201,Z5743,Z1201,Z1201⟩,Z2187,Z3434⟩,⟨⟨(R u8 Z360 8),Z5161,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u91 Z1410 91),(R (R Z6782 u16 16) u80 80),(R u91 Z1410 91),(R u91 Z1410 91)⟩,(R u113 Z2509 113),Z3769⟩,⟨⟨(R u91 Z557 91),(R (R Z5288 u39 39) u103 103),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u93 Z1595 93),Z7257,(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R u62 Z2754 62),Z4212⟩,⟨⟨(R u20 Z1002 20),(R (R Z5543 u39 39) u103 103),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1863,(R (R Z7651 u64 64) u128 128),Z1863,Z1863⟩,(R u62 Z2953 62),Z4720⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5063,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u20 (R u8 Z1218 8) 20),Z5797,(R u20 (R u8 Z1218 8) 20),(R u20 (R u8 Z1218 8) 20)⟩,(R u124 (R u108 Z2271 108) 124),Z3525⟩,⟨⟨(R u65 Z434 65),Z5208,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u124 Z1455 124),(R (R Z6838 u64 64) u128 128),(R u124 Z1455 124),(R u124 Z1455 124)⟩,(R u49 Z2532 49),Z3854⟩,⟨⟨(R Z612 u80 80),Z5430,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z7403 u16 16) u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2796,Z4366⟩,⟨⟨(R u93 Z1083 93),Z5576,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1963,(R (R Z7775 u64 64) u128 128),Z1963,Z1963⟩,(R u124 (R u91 Z3029 91) 124),Z4924⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4969,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1135,(R (R Z5626 u39 39) u103 103),Z1135,Z1135⟩,Z2067,(R (R (R Z3232 u47 47) u61 61) u64 64)⟩,⟨⟨Z283,Z5108,Z283,Z283⟩,⟨(R u93 (R u91 Z1293 91) 93),Z5849,(R u93 (R u91 Z1293 91) 93),(R u93 (R u91 Z1293 91) 93)⟩,(R u109 Z2319 109),Z3618⟩,⟨⟨Z497,Z5237,Z497,Z497⟩,⟨(R u29 Z1505 29),(R (R Z6935 u16 16) u80 80),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2616 113),Z4065⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5476,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1774,(R (R (R (R Z7443 u16 16) u64 64) u80 80) u128 128),Z1774,Z1774⟩,Z2846,Z4525⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5007,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1179,Z5721,Z1179,Z1179⟩,Z2136,Z3337⟩,⟨⟨Z340,Z5143,Z340,Z340⟩,⟨Z1356,Z6758,Z1356,Z1356⟩,(R (R (R (R Z2456 u44 44) u46 46) u47 47) u64 64),Z3719⟩,⟨⟨Z530,Z5268,Z530,Z530⟩,⟨(R u29 Z1567 29),(R (R Z7117 u64 64) u128 128),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u113 Z2720 113),Z4137⟩,⟨⟨Z936,(R (R Z5513 u39 39) u103 103),Z936,Z936⟩,⟨Z1834,(R (R (R (R Z7485 u16 16) u64 64) u80 80) u128 128),Z1834,Z1834⟩,Z2889,(R (R Z4627 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5035 u39 39) u103 103),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1205,(R (R Z5761 u39 39) u103 103),Z1205,Z1205⟩,(R (R Z2210 u44 44) u47 47),Z3454⟩,⟨⟨(R u8 Z369 8),(R (R Z5167 u39 39) u103 103),(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R u20 Z1424 20),(R (R Z6788 u16 16) u80 80),(R u20 Z1424 20),(R u20 Z1424 20)⟩,(R u113 Z2513 113),Z3795⟩,⟨⟨Z567,Z5297,Z567,Z567⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z7301 u16 16) u80 80),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,Z2772,(R (R Z4223 u39 39) u103 103)⟩,⟨⟨(R u20 Z1006 20),Z5554,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R u109 Z1906 109),(R (R Z7711 u64 64) u128 128),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u124 Z2975 124),Z4908⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5067,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1229,Z5803,Z1229,Z1229⟩,(R u124 (R u108 Z2276 108) 124),Z3536⟩,⟨⟨(R Z455 u77 77),(R (R Z5214 u39 39) u103 103),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u29 Z1473 29),(R (R Z6847 u64 64) u128 128),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u113 Z2554 113),Z3866⟩,⟨⟨Z714,(R (R Z5435 u39 39) u103 103),Z714,Z714⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z7411 u16 16) u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2815,(R (R Z4390 u39 39) u103 103)⟩,⟨⟨Z1107,Z5598,Z1107,Z1107⟩,⟨Z1972,(R (R Z7807 u64 64) u128 128),Z1972,Z1972⟩,(R u124 (R u91 Z3034 91) 124),(R (R Z4929 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4973,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1143,Z5632,Z1143,Z1143⟩,(R (R Z2078 u72 72) u103 103),(R (R Z3259 u125 125) u128 128)⟩,⟨⟨Z293,Z5114,Z293,Z293⟩,⟨Z1310,Z5865,Z1310,Z1310⟩,(R u109 Z2359 109),Z3642⟩,⟨⟨Z503,Z5241,Z503,Z503⟩,⟨(R u62 (R u29 Z1509 29) 62),(R (R (R (R Z6945 u16 16) u64 64) u80 80) u128 128),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,(R Z2649 u60 60),Z4088⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5482 u39 39) u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1814 u103 103),(R (R Z7448 u16 16) u80 80),(R Z1814 u103 103),(R Z1814 u103 103)⟩,Z2867,(R (R Z4560 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5014,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1186,(R (R Z5727 u39 39) u103 103),Z1186,Z1186⟩,(R (R Z2159 u44 44) u46 46),Z3395⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z5149 u39 39) u103 103),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u91 Z1389 91),(R (R Z6764 u16 16) u80 80),(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),Z3759⟩,⟨⟨Z543,Z5278,Z543,Z543⟩,⟨(R u93 Z1581 93),(R (R Z7188 u16 16) u80 80),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u62 Z2742 62),(R (R Z4158 u39 39) u103 103)⟩,⟨⟨(R u20 Z990 20),Z5533,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u108 Z1853 108),(R (R Z7511 u64 64) u128 128),(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R u49 Z2895 49),(R (R Z4634 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u8 Z159 8),Z5043,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1210,(R (R Z5767 u39 39) u103 103),Z1210,Z1210⟩,(R u108 Z2219 108),Z3460⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z5174,(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨(R u91 Z1440 91),Z6795,(R u91 Z1440 91),(R u91 Z1440 91)⟩,(R u113 Z2517 113),Z3821⟩,⟨⟨(R Z586 u16 16),Z5303,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1637,Z7345,Z1637,Z1637⟩,(R Z2782 u126 126),Z4250⟩,⟨⟨(R u20 Z1014 20),(R (R Z5560 u39 39) u103 103),(R u20 Z1014 20),(R u20 Z1014 20)⟩,⟨Z1936,(R (R Z7740 u64 64) u128 128),Z1936,Z1936⟩,(R u124 Z2988 124),(R (R Z4913 u39 39) u103 103)⟩⟩,⟨⟨⟨(R Z244 u77 77),Z5089,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R (R Z1248 u72 72) u84 84),Z5813,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,(R u124 (R u108 Z2282 108) 124),Z3559⟩,⟨⟨Z471,Z5218,Z471,Z471⟩,⟨(R u93 Z1484 93),(R (R Z6855 u64 64) u128 128),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u113 Z2558 113),Z3875⟩,⟨⟨(R (R Z721 u77 77) u80 80),Z5439,(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨Z1712,(R (R Z7423 u16 16) u80 80),Z1712,Z1712⟩,Z2822,Z4429⟩,⟨⟨Z1116,Z5604,Z1116,Z1116⟩,⟨Z1976,(R (R Z7839 u64 64) u128 128),Z1976,Z1976⟩,(R u124 (R u108 Z3086 108) 124),Z4936⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4958 u39 39) u103 103),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1122,Z5612,Z1122,Z1122⟩,(R u8 Z2045 8),(R (R u124 Z3100 124) u128 128)⟩,⟨⟨(R u8 Z259 8),Z5096,(R u8 Z259 8),(R u8 Z259 8)⟩,⟨Z1254,(R (R Z5823 u39 39) u103 103),Z1254,Z1254⟩,(R u124 (R u108 Z2287 108) 124),Z3595⟩,⟨⟨Z486,(R (R Z5227 u39 39) u103 103),Z486,Z486⟩,⟨(R u93 Z1493 93),Z6872,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2602 113),Z3880⟩,⟨⟨(R (R (R Z748 u13 13) u16 16) u47 47),Z5459,(R (R (R Z748 u13 13) u16 16) u47 47),(R (R (R Z748 u13 13) u16 16) u47 47)⟩,⟨Z1751,(R (R (R (R Z7433 u16 16) u64 64) u80 80) u128 128),Z1751,Z1751⟩,(R Z2837 u103 103),Z4442⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4983 u39 39) u103 103),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1148,Z5646,Z1148,Z1148⟩,(R u45 Z2084 45),Z3321⟩,⟨⟨(R Z299 u72 72),Z5122,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1323,Z6731,Z1323,Z1323⟩,(R u109 Z2411 109),Z3689⟩,⟨⟨Z508,Z5259,Z508,Z508⟩,⟨(R u93 Z1531 93),(R (R Z7070 u16 16) u80 80),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u124 Z2671 124),Z4105⟩,⟨⟨Z927,Z5493,Z927,Z927⟩,⟨Z1821,(R (R (R (R Z7460 u16 16) u64 64) u80 80) u128 128),Z1821,Z1821⟩,Z2876,(R (R Z4592 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5024,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1198,Z5738,Z1198,Z1198⟩,(R u108 Z2176 108),Z3427⟩,⟨⟨(R u8 Z356 8),Z5158,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u91 Z1407 91),(R (R Z6779 u16 16) u80 80),(R u91 Z1407 91),(R u91 Z1407 91)⟩,(R u113 Z2506 113),Z3764⟩,⟨⟨(R u91 Z550 91),(R (R Z5285 u39 39) u103 103),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u93 (R u91 Z1592 91) 93),(R (R Z7199 u16 16) u80 80),(R u93 (R u91 Z1592 91) 93),(R u93 (R u91 Z1592 91) 93)⟩,Z2750,Z4188⟩,⟨⟨(R u20 Z998 20),Z5538,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R u108 Z1859 108),(R (R Z7622 u64 64) u128 128),(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R u113 Z2934 113),Z4656⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z5059,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R u8 Z1215 8),(R (R Z5792 u39 39) u103 103),(R u8 Z1215 8),(R u8 Z1215 8)⟩,Z2241,Z3467⟩,⟨⟨(R u1 Z414 1),Z5183,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u124 (R u91 Z1449 91) 124),Z6830,(R u124 (R u91 Z1449 91) 124),(R u124 (R u91 Z1449 91) 124)⟩,(R u49 Z2526 49),Z3830⟩,⟨⟨Z599,Z5425,Z599,Z599⟩,⟨(R (R Z1656 u80 80) u128 128),(R (R Z7398 u16 16) u80 80),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,Z2787,(R (R Z4339 u39 39) u103 103)⟩,⟨⟨(R u93 Z1076 93),Z5571,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1953,Z7770,Z1953,Z1953⟩,(R (R Z3023 u27 27) u60 60),Z4920⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4962,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1132,Z5621,Z1132,Z1132⟩,(R u8 Z2049 8),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩,⟨⟨Z267,Z5104,Z267,Z267⟩,⟨(R u93 Z1286 93),(R (R Z5831 u39 39) u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u109 Z2313 109),Z3615⟩,⟨⟨Z492,Z5231,Z492,Z492⟩,⟨(R u29 Z1502 29),(R (R Z6932 u16 16) u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u113 Z2613 113),Z3886⟩,⟨⟨(R (R Z774 u77 77) u80 80),Z5472,(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨Z1760,(R (R Z7438 u16 16) u80 80),Z1760,Z1760⟩,Z2841,(R (R Z4522 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5003,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1169,Z5718,Z1169,Z1169⟩,(R u109 Z2121 109),Z3331⟩,⟨⟨(R u8 Z306 8),(R (R Z5140 u39 39) u103 103),(R u8 Z306 8),(R u8 Z306 8)⟩,⟨Z1350,Z6754,Z1350,Z1350⟩,(R u109 Z2424 109),Z3715⟩,⟨⟨Z516,Z5263,Z516,Z516⟩,⟨(R u29 Z1555 29),(R (R Z7076 u16 16) u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u49 Z2693 49),Z4124⟩,⟨⟨(R Z932 u84 84),Z5499,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1828,(R (R (R (R Z7467 u16 16) u64 64) u80 80) u128 128),Z1828,Z1828⟩,Z2885,Z4608⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5030 u39 39) u103 103),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u20 Z1202 20),Z5746,(R u20 Z1202 20),(R u20 Z1202 20)⟩,Z2189,Z3436⟩,⟨⟨(R u8 Z363 8),Z5164,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u91 Z1411 91),(R (R Z6783 u16 16) u80 80),(R u91 Z1411 91),(R u91 Z1411 91)⟩,(R u113 Z2510 113),Z3771⟩,⟨⟨(R u91 Z558 91),(R (R Z5291 u39 39) u103 103),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1606,Z7259,Z1606,Z1606⟩,Z2757,Z4216⟩,⟨⟨(R u20 Z1003 20),Z5545,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1867,(R (R Z7659 u64 64) u128 128),Z1867,Z1867⟩,(R u62 Z2963 62),Z4904⟩⟩,⟨⟨⟨(R u1 Z200 1),Z5064,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u20 Z1219 20),Z5798,(R u20 Z1219 20),(R u20 Z1219 20)⟩,(R u108 Z2272 108),Z3527⟩,⟨⟨(R u65 Z440 65),Z5209,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u124 Z1458 124),Z6839,(R u124 Z1458 124),(R u124 Z1458 124)⟩,(R u113 Z2549 113),Z3855⟩,⟨⟨(R (R (R Z694 u13 13) u16 16) u46 46),Z5432,(R (R (R Z694 u13 13) u16 16) u46 46),(R (R (R Z694 u13 13) u16 16) u46 46)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z7405 u16 16) u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2802,Z4368⟩,⟨⟨Z1091,Z5577,Z1091,Z1091⟩,⟨Z1965,Z7785,Z1965,Z1965⟩,(R u124 Z3030 124),Z4926⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4970,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1139,(R (R Z5627 u39 39) u103 103),Z1139,Z1139⟩,Z2068,(R (R (R Z3234 u47 47) u61 61) u64 64)⟩,⟨⟨Z290,Z5109,Z290,Z290⟩,⟨(R u93 Z1299 93),Z5853,(R u93 Z1299 93),(R u93 Z1299 93)⟩,(R u109 Z2322 109),Z3619⟩,⟨⟨Z498,Z5238,Z498,Z498⟩,⟨(R u29 Z1506 29),(R (R Z6938 u16 16) u80 80),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u113 Z2617 113),Z4070⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5477,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1788 u39 39),(R (R Z7444 u16 16) u80 80),(R Z1788 u39 39),(R Z1788 u39 39)⟩,Z2852,Z4528⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5008,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1180,Z5724,Z1180,Z1180⟩,Z2156,Z3339⟩,⟨⟨Z343,Z5144,Z343,Z343⟩,⟨Z1357,Z6760,Z1357,Z1357⟩,(R (R (R (R Z2457 u16 16) u44 44) u46 46) u47 47),Z3735⟩,⟨⟨(R Z536 u27 27),(R (R Z5269 u39 39) u103 103),(R Z536 u27 27),(R Z536 u27 27)⟩,⟨(R u29 Z1568 29),(R (R Z7151 u64 64) u128 128),(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R Z2731 u125 125),Z4140⟩,⟨⟨(R u91 Z979 91),Z5515,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1837,(R (R (R (R Z7487 u16 16) u64 64) u80 80) u128 128),Z1837,Z1837⟩,(R Z2890 u128 128),(R (R Z4628 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5037,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u20 Z1206 20),(R (R Z5762 u39 39) u103 103),(R u20 Z1206 20),(R u20 Z1206 20)⟩,(R (R Z2211 u44 44) u47 47),Z3455⟩,⟨⟨(R (R u8 Z374 8) u16 16),(R (R Z5168 u39 39) u103 103),(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨Z1425,(R (R Z6789 u16 16) u80 80),Z1425,Z1425⟩,(R u113 Z2514 113),Z3813⟩,⟨⟨Z568,Z5298,Z568,Z568⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R Z7303 u16 16) u80 80),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,Z2773,(R (R Z4224 u39 39) u103 103)⟩,⟨⟨(R u20 Z1007 20),Z5555,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R Z1920 u103 103),(R (R Z7726 u64 64) u128 128),(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R u124 Z2976 124),Z4910⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5068,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1231,Z5806,Z1231,Z1231⟩,(R u124 (R u108 Z2278 108) 124),Z3540⟩,⟨⟨Z459,Z5215,Z459,Z459⟩,⟨(R u29 Z1474 29),Z6848,(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u113 Z2555 113),Z3868⟩,⟨⟨(R (R Z718 u77 77) u80 80),Z5436,(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7412 u16 16) u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2817,(R (R Z4392 u39 39) u103 103)⟩,⟨⟨Z1108,Z5599,Z1108,Z1108⟩,⟨Z1973,(R (R Z7811 u64 64) u128 128),Z1973,Z1973⟩,(R u124 (R u91 Z3035 91) 124),Z4930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4978,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1144,Z5638,Z1144,Z1144⟩,(R (R Z2079 u72 72) u103 103),(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R Z294 u72 72),Z5116,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1311,Z6714,Z1311,Z1311⟩,(R u109 Z2360 109),Z3649⟩,⟨⟨Z504,Z5242,Z504,Z504⟩,⟨(R u62 (R u29 Z1510 29) 62),Z7011,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,(R u124 Z2659 124),(R (R Z4089 u39 39) u103 103)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5483 u39 39) u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1815,(R (R (R (R Z7452 u16 16) u64 64) u80 80) u128 128),Z1815,Z1815⟩,Z2869,Z4562⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5016,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1193,(R (R Z5728 u39 39) u103 103),Z1193,Z1193⟩,(R u108 Z2164 108),Z3399⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z5150,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u91 Z1391 91),Z6770,(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R u108 Z2466 108),Z3760⟩,⟨⟨(R u91 Z544 91),Z5279,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u93 Z1582 93),(R (R Z7190 u16 16) u80 80),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u62 Z2743 62),(R (R Z4159 u39 39) u103 103)⟩,⟨⟨(R u20 Z991 20),(R (R Z5534 u39 39) u103 103),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1854,(R (R Z7521 u64 64) u128 128),Z1854,Z1854⟩,(R u49 Z2902 49),(R (R Z4635 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u20 (R u8 Z160 8) 20),Z5046,(R u20 (R u8 Z160 8) 20),(R u20 (R u8 Z160 8) 20)⟩,⟨(R u8 Z1211 8),Z5775,(R u8 Z1211 8),(R u8 Z1211 8)⟩,(R u108 Z2220 108),Z3462⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z5177,(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨(R u91 Z1442 91),(R (R Z6805 u64 64) u128 128),(R u91 Z1442 91),(R u91 Z1442 91)⟩,(R u113 Z2518 113),Z3823⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z5306,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨Z1643,(R (R Z7352 u64 64) u128 128),Z1643,Z1643⟩,Z2783,Z4328⟩,⟨⟨Z1042,(R (R Z5561 u39 39) u103 103),Z1042,Z1042⟩,⟨Z1937,Z7742,Z1937,Z1937⟩,(R Z2997 u126 126),Z4914⟩⟩,⟨⟨⟨Z247,Z5091,Z247,Z247⟩,⟨(R (R Z1250 u72 72) u84 84),(R (R Z5817 u39 39) u103 103),(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,(R u108 Z2283 108),Z3566⟩,⟨⟨Z472,Z5221,Z472,Z472⟩,⟨(R u93 Z1485 93),Z6857,(R u93 Z1485 93),(R u93 Z1485 93)⟩,Z2574,Z3876⟩,⟨⟨(R Z722 u77 77),Z5442,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨Z1735,(R (R Z7424 u16 16) u80 80),Z1735,Z1735⟩,Z2828,Z4430⟩,⟨⟨Z1117,Z5607,Z1117,Z1117⟩,⟨Z2030,(R (R Z7845 u64 64) u128 128),Z2030,Z2030⟩,(R u124 (R u108 Z3088 108) 124),Z4952⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4959,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1124,(R (R Z5617 u39 39) u103 103),Z1124,Z1124⟩,(R u8 Z2046 8),(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64)⟩,⟨⟨(R u8 Z261 8),Z5098,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R u29 Z1260 29),(R (R Z5824 u39 39) u103 103),(R u29 Z1260 29),(R u29 Z1260 29)⟩,(R u124 (R u108 Z2288 108) 124),Z3596⟩,⟨⟨Z488,Z5228,Z488,Z488⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R Z6873 u64 64) u128 128),(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,(R u113 Z2604 113),Z3881⟩,⟨⟨(R (R Z771 u77 77) u80 80),(R (R Z5465 u39 39) u103 103),(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨Z1755,(R (R Z7434 u16 16) u80 80),Z1755,Z1755⟩,(R Z2838 u103 103),Z4452⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4986,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1151,Z5649,Z1151,Z1151⟩,(R u45 Z2096 45),Z3323⟩,⟨⟨Z300,Z5123,Z300,Z300⟩,⟨Z1327,(R (R Z6733 u16 16) u80 80),Z1327,Z1327⟩,(R u109 Z2412 109),Z3691⟩,⟨⟨Z509,(R (R Z5260 u39 39) u103 103),Z509,Z509⟩,⟨(R u93 Z1532 93),(R (R Z7071 u16 16) u80 80),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R Z2677 u84 84),Z4117⟩,⟨⟨Z929,Z5494,Z929,Z929⟩,⟨Z1822,(R (R Z7462 u16 16) u80 80),Z1822,Z1822⟩,Z2878,Z4596⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5025,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1199,Z5739,Z1199,Z1199⟩,(R u108 Z2177 108),Z3430⟩,⟨⟨(R u8 Z357 8),Z5159,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u91 Z1408 91),(R (R Z6780 u16 16) u80 80),(R u91 Z1408 91),(R u91 Z1408 91)⟩,(R u113 Z2507 113),Z3765⟩,⟨⟨(R u91 Z554 91),(R (R Z5286 u39 39) u103 103),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u93 Z1593 93),(R (R (R (R Z7201 u16 16) u64 64) u80 80) u128 128),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u62 Z2751 62),Z4196⟩,⟨⟨(R u20 Z999 20),Z5541,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1860,(R (R Z7626 u64 64) u128 128),Z1860,Z1860⟩,(R Z2942 u125 125),Z4672⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u84 84),Z5060,(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨Z1216,(R (R Z5795 u39 39) u103 103),Z1216,Z1216⟩,(R u108 Z2269 108),Z3512⟩,⟨⟨(R u1 Z420 1),Z5186,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1451,Z6831,Z1451,Z1451⟩,(R u49 Z2527 49),Z3852⟩,⟨⟨(R u108 Z600 108),Z5426,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R (R Z1657 u80 80) u128 128),(R (R Z7399 u16 16) u80 80),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,Z2789,(R (R Z4340 u39 39) u103 103)⟩,⟨⟨(R u93 Z1077 93),Z5572,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1954,Z7771,Z1954,Z1954⟩,(R u124 Z3026 124),Z4922⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4965,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1133,Z5624,Z1133,Z1133⟩,(R u8 Z2050 8),(R u62 (R (R Z3183 u46 46) u61 61) 62)⟩,⟨⟨Z281,Z5106,Z281,Z281⟩,⟨(R u93 Z1287 93),Z5838,(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u109 Z2315 109),Z3616⟩,⟨⟨Z495,Z5234,Z495,Z495⟩,⟨(R u29 Z1503 29),(R (R Z6933 u16 16) u80 80),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u113 Z2614 113),Z4056⟩,⟨⟨(R Z776 u77 77),(R (R Z5473 u39 39) u103 103),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨Z1761,(R (R Z7439 u16 16) u80 80),Z1761,Z1761⟩,Z2843,(R (R Z4523 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5004 u39 39) u103 103),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1172,Z5719,Z1172,Z1172⟩,(R u109 Z2128 109),Z3333⟩,⟨⟨(R u8 Z308 8),Z5141,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1354,Z6755,Z1354,Z1354⟩,(R Z2433 u103 103),Z3716⟩,⟨⟨Z519,Z5264,Z519,Z519⟩,⟨(R u29 Z1556 29),(R (R Z7078 u16 16) u80 80),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u113 Z2708 113),Z4132⟩,⟨⟨(R Z933 u84 84),Z5502,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1830,(R (R (R (R Z7478 u16 16) u64 64) u80 80) u128 128),Z1830,Z1830⟩,(R Z2887 u128 128),Z4620⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5031 u39 39) u103 103),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1203,(R (R Z5753 u39 39) u103 103),Z1203,Z1203⟩,Z2205,Z3451⟩,⟨⟨(R u8 Z365 8),(R (R Z5165 u39 39) u103 103),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R u91 Z1412 91),(R (R Z6785 u16 16) u80 80),(R u91 Z1412 91),(R u91 Z1412 91)⟩,(R u113 Z2511 113),Z3773⟩,⟨⟨Z560,Z5293,Z560,Z560⟩,⟨(R Z1627 u16 16),Z7266,(R Z1627 u16 16),(R Z1627 u16 16)⟩,Z2763,Z4220⟩,⟨⟨(R u20 Z1004 20),(R (R Z5551 u39 39) u103 103),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R Z1894 u39 39),(R (R Z7666 u64 64) u128 128),(R Z1894 u39 39),(R Z1894 u39 39)⟩,(R u62 Z2964 62),Z4906⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z5065 u39 39) u103 103),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u20 (R u8 Z1220 8) 20),Z5801,(R u20 (R u8 Z1220 8) 20),(R u20 (R u8 Z1220 8) 20)⟩,(R u124 (R u108 Z2274 108) 124),Z3528⟩,⟨⟨(R u65 Z441 65),Z5211,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1468 29),Z6840,(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u113 Z2551 113),Z3857⟩,⟨⟨(R (R (R Z695 u13 13) u16 16) u46 46),Z5433,(R (R (R Z695 u13 13) u16 16) u46 46),(R (R (R Z695 u13 13) u16 16) u46 46)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z7406 u16 16) u80 80),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2805,Z4381⟩,⟨⟨Z1095,Z5580,Z1095,Z1095⟩,⟨Z1967,(R (R Z7786 u64 64) u128 128),Z1967,Z1967⟩,(R u124 Z3031 124),Z4927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4971 u39 39) u103 103),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1140,(R (R Z5628 u39 39) u103 103),Z1140,Z1140⟩,Z2070,(R (R (R Z3235 u47 47) u61 61) u64 64)⟩,⟨⟨Z291,Z5110,Z291,Z291⟩,⟨Z1307,Z5856,Z1307,Z1307⟩,(R (R u109 (R Z2328 u77 77) 109) u125 125),Z3620⟩,⟨⟨Z499,(R (R Z5239 u39 39) u103 103),Z499,Z499⟩,⟨(R u62 (R u29 Z1507 29) 62),(R (R Z6940 u16 16) u80 80),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,Z2626,Z4080⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5480,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1812 u103 103),(R (R Z7445 u16 16) u80 80),(R Z1812 u103 103),(R Z1812 u103 103)⟩,Z2856,Z4556⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5011,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1181,(R (R Z5725 u39 39) u103 103),Z1181,Z1181⟩,(R (R Z2157 u44 44) u46 46),Z3393⟩,⟨⟨(R Z347 u72 72),Z5147,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1359,Z6762,Z1359,Z1359⟩,(R (R (R (R (R Z2458 u16 16) u44 44) u46 46) u47 47) u64 64),Z3756⟩,⟨⟨Z539,Z5271,Z539,Z539⟩,⟨(R u29 Z1569 29),Z7180,(R u29 Z1569 29),(R u29 Z1569 29)⟩,Z2734,Z4148⟩,⟨⟨(R u91 Z980 91),Z5516,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1841,(R (R (R (R Z7488 u16 16) u64 64) u80 80) u128 128),Z1841,Z1841⟩,(R Z2891 u128 128),(R (R Z4631 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u8 Z146 8),Z5038,(R u8 Z146 8),(R u8 Z146 8)⟩,⟨(R u20 (R u8 Z1207 8) 20),(R (R Z5763 u39 39) u103 103),(R u20 (R u8 Z1207 8) 20),(R u20 (R u8 Z1207 8) 20)⟩,(R u108 Z2217 108),Z3456⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R (R Z5171 u39 39) u103 103),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R u20 Z1427 20),(R (R Z6790 u16 16) u80 80),(R u20 Z1427 20),(R u20 Z1427 20)⟩,(R u113 Z2515 113),Z3817⟩,⟨⟨Z573,Z5299,Z573,Z573⟩,⟨(R (R Z1631 u16 16) u64 64),(R (R (R (R Z7306 u16 16) u64 64) u80 80) u128 128),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,Z2776,Z4228⟩,⟨⟨(R u20 Z1009 20),Z5558,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1924,Z7733,Z1924,Z1924⟩,(R u124 Z2986 124),Z4911⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5069,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1236,Z5807,Z1236,Z1236⟩,(R u108 Z2279 108),Z3542⟩,⟨⟨Z462,Z5216,Z462,Z462⟩,⟨(R u29 Z1477 29),Z6850,(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u113 Z2556 113),Z3873⟩,⟨⟨(R (R Z719 u77 77) u80 80),Z5437,(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7417 u16 16) u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2818,Z4418⟩,⟨⟨Z1111,(R (R Z5600 u39 39) u103 103),Z1111,Z1111⟩,⟨Z1974,(R (R Z7814 u64 64) u128 128),Z1974,Z1974⟩,(R u91 Z3044 91),Z4931⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4980,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1145,Z5639,Z1145,Z1145⟩,(R (R Z2080 u72 72) u103 103),(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R Z295 u72 72),Z5117,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1317,(R (R Z6716 u16 16) u80 80),Z1317,Z1317⟩,(R u109 Z2362 109),Z3656⟩,⟨⟨Z505,Z5243,Z505,Z505⟩,⟨(R u93 Z1527 93),(R (R Z7053 u16 16) u80 80),(R u93 Z1527 93),(R u93 Z1527 93)⟩,Z2660,(R (R Z4091 u39 39) u103 103)⟩,⟨⟨Z883,(R (R Z5484 u39 39) u103 103),Z883,Z883⟩,⟨(R Z1817 u103 103),(R (R Z7453 u16 16) u80 80),(R Z1817 u103 103),(R Z1817 u103 103)⟩,Z2870,Z4576⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5017,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1195,(R (R Z5731 u39 39) u103 103),Z1195,Z1195⟩,(R u108 Z2166 108),Z3401⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z5151,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R u91 Z1394 91),Z6771,(R u91 Z1394 91),(R u91 Z1394 91)⟩,(R u108 Z2472 108),Z3761⟩,⟨⟨Z545,Z5280,Z545,Z545⟩,⟨(R u93 Z1583 93),(R (R Z7191 u16 16) u80 80),(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u62 Z2745 62),(R (R Z4160 u39 39) u103 103)⟩,⟨⟨(R u20 Z992 20),Z5535,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u108 Z1855 108),(R (R Z7556 u64 64) u128 128),(R u108 Z1855 108),(R u108 Z1855 108)⟩,(R u49 Z2913 49),(R (R Z4636 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u20 Z161 20),Z5050,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u20 Z1212 20),(R (R Z5789 u39 39) u103 103),(R u20 Z1212 20),(R u20 Z1212 20)⟩,(R u108 Z2224 108),Z3463⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z5178,(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨(R u124 (R u91 Z1443 91) 124),(R (R Z6817 u64 64) u128 128),(R u124 (R u91 Z1443 91) 124),(R u124 (R u91 Z1443 91) 124)⟩,(R u113 Z2519 113),Z3824⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z5420,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R Z1653 u80 80),Z7362,(R Z1653 u80 80),(R Z1653 u80 80)⟩,(R Z2784 u126 126),Z4332⟩,⟨⟨(R u29 Z1044 29),(R (R Z5562 u39 39) u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1940,Z7743,Z1940,Z1940⟩,Z2999,Z4915⟩⟩,⟨⟨⟨(R u8 Z250 8),Z5093,(R u8 Z250 8),(R u8 Z250 8)⟩,⟨(R Z1251 u72 72),(R (R Z5818 u39 39) u103 103),(R Z1251 u72 72),(R Z1251 u72 72)⟩,(R u124 (R u108 Z2284 108) 124),Z3589⟩,⟨⟨Z475,Z5222,Z475,Z475⟩,⟨(R u93 Z1486 93),Z6858,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u49 Z2578 49),Z3877⟩,⟨⟨Z724,Z5455,Z724,Z724⟩,⟨Z1737,(R (R Z7426 u16 16) u80 80),Z1737,Z1737⟩,(R Z2834 u103 103),Z4432⟩,⟨⟨Z1118,Z5608,Z1118,Z1118⟩,Z2041,(R u124 (R u108 Z3092 108) 124),Z4953⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21489 ok21489)
