import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s19122 : Store4 := (node (node (node (node (node (node (lf 1161938600137375748) (lf 7896125292435443646508) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 11437512784544503578662) (lf 8560172037099036901396) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 1810635) (lf 66528440393817)) (node (node (lf 13624270987) (lf 1490998) (lf 13624270987) (lf 13624270987)) (node (lf 4362592311) (lf 135254426697816) (lf 4362592311) (lf 4362592311)) (lf 15638241445) (lf 3391789)) (node (node (lf 153937533632520) (lf 9372062999808240975958) (lf 153937533632520) (lf 153937533632520)) (lf 57730333810761) (lf 1071986469458493610) (lf 3473789)) (node (node (lf 3154485291) (lf 9076842994153359736840) (lf 3154485291) (lf 3154485291)) (lf 7583965257) (lf 132507124990160) (lf 139648446742556))) (node (node (node (lf 4630683653) (lf 98967723868206) (lf 4630683653) (lf 4630683653)) (node (lf 12282405033) (lf 1228822) (lf 12282405033) (lf 12282405033)) (lf 14832738461) (lf 1711436585662906428)) (node (node (lf 112711552966797) (lf 138551351017536) (lf 112711552966797) (lf 112711552966797)) (node (lf 1581121) (lf 8560262135479863541828) (lf 1581121) (lf 1581121)) (lf 16040927463) (lf 3522881)) (node (node (lf 1843393) (lf 7969660047360073564168) (lf 1843393) (lf 1843393)) (lf 114912455598217) (lf 132507057823949) (lf 6641602571436743295004)) (node (node (lf 130303739125925) (lf 8707529812508821061644) (lf 130303739125925) (lf 130303739125925)) (lf 65426915254343) (lf 68727597867061) (lf 7895981175048344272936))) (node (node (node (lf 2617368583) (lf 138550143057966) (lf 2617368583) (lf 2617368583)) (node (lf 499755) (lf 118758262374436) (lf 499755) (lf 499755)) (lf 1585320401457348688) (lf 3162371)) (node (node (lf 12013707411) (lf 136353133035596) (lf 12013707411) (lf 12013707411)) (node (lf 125357748953220) (lf 129755660517446) (lf 125357748953220) (lf 125357748953220)) (lf 66528037642281) (lf 3473761)) (node (node (lf 1026919682631049348) (lf 8707610875103090622472) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 15772246155) (lf 69826572574827) (lf 6715425576528734748700)) (node (node (lf 1071961176664260774) (lf 8560172032700990390284) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 118211661586583) (lf 2023543) (lf 1376296))) (node (node (node (lf 73735) (lf 136351522422836) (lf 73735) (lf 73735)) (node (lf 4094074909) (lf 114362363281476) (lf 4094074909) (lf 4094074909)) (lf 1990891) (lf 3424537)) (node (node (lf 3691175955) (lf 139652339056726) (lf 3691175955) (lf 3691175955)) (node (lf 44535120453701) (lf 135254426697816) (lf 44535120453701) (lf 44535120453701)) (lf 136905372803273) (lf 3457393)) (node (node (lf 22542605918217) (lf 7969885227341442498568) (lf 22542605918217) (lf 22542605918217)) (lf 130306155323533) (lf 1144046262788341934) (lf 7527136358968959959068)) (node (node (lf 11363464594523139899412) (lf 114358739402766) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 8120967257) (lf 136905775308983) (lf 98967589650476)))) (node (node (node (node (lf 1138823) (lf 1409068) (lf 1138823) (lf 1138823)) (node (lf 12282388647) (lf 7969930269934786052116) (lf 12282388647) (lf 12282388647)) (lf 122060556353738) (lf 1693419988264484952)) (node (node (lf 1946263563) (lf 131953610063926) (lf 1946263563) (lf 1946263563)) (node (lf 8523341879) (lf 1949806) (lf 8523341879) (lf 8523341879)) (lf 16443547845) (lf 3424565)) (node (node (lf 1279072875734867988) (lf 5534653800828964536328) (lf 1279072875734867988) (lf 1279072875734867988)) (lf 114912455614661) (lf 68727060930605) (lf 3383707)) (node (node (lf 15772000427) (lf 130851011411976) (lf 15772000427) (lf 15772000427)) (lf 132506252353741) (lf 7852679219) (lf 138548935098396))) (node (node (node (lf 13221568645) (lf 100067235512366) (lf 13221568645) (lf 13221568645)) (node (lf 16711606441) (lf 9076680872263355498518) (lf 16711606441) (lf 16711606441)) (lf 8523620447) (lf 139104597409980)) (node (node (lf 1171471) (lf 138551351017536) (lf 1171471) (lf 1171471)) (node (lf 175926223028284) (lf 127556503011396) (lf 175926223028284) (lf 175926223028284)) (lf 16577847527) (lf 3162439)) (node (node (lf 10773132750418941878276) (lf 82472499068936) (lf 10773132750418941878276) (lf 10773132750418941878276)) (lf 128107668971721) (lf 132507057627309) (lf 94568469331996)) (node (node (lf 846771849111306380) (lf 82472767504396) (lf 846771849111306380) (lf 846771849111306380)) (lf 103366625961301253300994070) (lf 136905641320629) (lf 7527091329569755938856))) (node (node (node (lf 4765048839) (lf 9297978767246163886132) (lf 4765048839) (lf 4765048839)) (node (lf 1564861) (lf 118758262374436) (lf 1564861) (lf 1564861)) (lf 15101321425) (lf 3293443)) (node (node (lf 945853788350218387) (lf 131955086458956) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 12027736550504451858438) (lf 8707908152260916215888) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 108807751456828358694338600) (lf 3162467)) (node (node (lf 10847144912193109417990) (lf 114358336749576) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 59928551661581) (lf 69826438291503) (lf 9150395794262824747036)) (node (node (lf 8781505959233624260750) (lf 8560181039900245147660) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 9076798002144061571270) (lf 69826975260759) (lf 117659019165736))) (node (node (node (lf 4899282953) (lf 138550545711156) (lf 4899282953) (lf 4899282953)) (node (lf 8389107741) (lf 114362497499206) (lf 8389107741) (lf 8389107741)) (lf 7852597349) (lf 3473693)) (node (node (lf 14429642899) (lf 139654083887216) (lf 14429642899) (lf 14429642899)) (node (lf 48933703852103) (lf 134155988795496) (lf 48933703852103) (lf 48933703852103)) (lf 9150666052579048063176) (lf 3309941)) (node (node (lf 1333122667058085896) (lf 108860778528776) (lf 1333122667058085896) (lf 1333122667058085896)) (lf 8707854109071898132676) (lf 62129856946257) (lf 109961632350236)) (node (node (lf 16443154611) (lf 8559964871516177481748) (lf 16443154611) (lf 16443154611)) (lf 136903762043081) (lf 140204310323415) (lf 7527091331768779194412)))) (node (node (node (node (lf 1089541) (lf 139649520484396) (lf 1089541) (lf 1089541)) (node (lf 16577454263) (lf 8707908119275567382548) (lf 16577454263) (lf 16577454263)) (lf 6510321693) (lf 16712130793)) (node (node (lf 5167751181) (lf 9298239977124063477814) (lf 5167751181) (lf 5167751181)) (node (lf 1581247) (lf 7969885260326791331908) (lf 1581247) (lf 1581247)) (lf 1892455) (lf 3391803)) (node (node (lf 14832345229) (lf 8559919828922833928200) (lf 14832345229) (lf 14832345229)) (lf 119311039013063) (lf 110016382146554406048989228) (lf 6715371533333206204444)) (node (node (lf 1417261) (lf 78074720927756) (lf 1417261) (lf 1417261)) (lf 131956429430988) (lf 16443662515) (lf 9150666010240467468316))) (node (node (node (lf 11074183301) (lf 105564793733166) (lf 11074183301) (lf 11074183301)) (node (lf 16711688361) (lf 8560226081394077073430) (lf 16711688361) (lf 16711688361)) (lf 1843423) (lf 1720444884563640414)) (node (node (lf 1006739465) (lf 8855355999663247949896) (lf 1006739465) (lf 1006739465)) (node (lf 1459208065542299652) (lf 8707800060372300988486) (lf 1459208065542299652) (lf 1459208065542299652)) (lf 16577781927) (lf 3457357)) (node (node (lf 95119098552453) (lf 8559964864919107715080) (lf 95119098552453) (lf 95119098552453)) (lf 8560262142083443769540) (lf 139104127393965) (lf 9371720694350722990108)) (node (node (lf 8707709974640019669132) (lf 82472767504396) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 135804250415315) (lf 136905641205941) (lf 105564391079976))) (node (node (node (lf 13355786375) (lf 109963242962996) (lf 13355786375) (lf 13355786375)) (node (lf 1564843) (lf 7969876236634862157862) (lf 1564843) (lf 1564843)) (lf 1013431976714764496) (lf 3482023)) (node (node (lf 3557007381) (lf 9372062994310682837068) (lf 3557007381) (lf 3557007381)) (node (lf 127007083520135) (lf 130855843250256) (lf 127007083520135) (lf 127007083520135)) (lf 136904835915977) (lf 3342691)) (node (node (lf 100617059360903) (lf 7305793433487435923464) (lf 100617059360903) (lf 100617059360903)) (lf 114912724082829) (lf 140203907735783) (lf 7527091322972686172188)) (node (node (lf 12148170899) (lf 118756651761676) (lf 12148170899) (lf 12148170899)) (lf 9076798002144061472918) (lf 140204444672243) (lf 139649252048936))) (node (node (node (lf 109960357789828) (lf 9372062981116543303732) (lf 109960357789828) (lf 109960357789828)) (node (lf 12685058221) (lf 135253218738246) (lf 12685058221) (lf 12685058221)) (lf 7315693637) (lf 3195173)) (node (node (lf 963870385950048390) (lf 136353804124246) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 48933166964745) (lf 135256305746036) (lf 48933166964745) (lf 48933166964745)) (lf 9150666052579047833768) (lf 3424633)) (node (node (lf 15637749927) (lf 114358336749576) (lf 15637749927) (lf 15637749927)) (lf 8707854107422429315212) (lf 1657386792527921232) (lf 8265060165114212745244)) (node (node (lf 12685058197) (lf 114359142055956) (lf 12685058197) (lf 12685058197)) (lf 136354006221000) (lf 9372063017957968363734) (lf 7527136367765052981292)))) (node (node (node (node (lf 1409392645) (lf 136350985551916) (lf 1409392645) (lf 1409392645)) (node (lf 135801968418967) (lf 114359276273686) (lf 135801968418967) (lf 135801968418967)) (lf 15101305037) (lf 16712114393)) (node (node (lf 112711552835723) (lf 112163071557696) (lf 112711552835723) (lf 112711552835723)) (node (lf 17114325175) (lf 7969930296323065118788) (lf 17114325175) (lf 17114325175)) (lf 7047274535) (lf 3408193)) (node (node (lf 1564815) (lf 8559928836122088685576) (lf 1564815) (lf 1564815)) (lf 119310502125705) (lf 139104127639757) (lf 9150341751067296202780)) (node (node (lf 11068532857727317475340) (lf 7231790286609372577804) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 14430134419) (lf 1108019665060905138) (lf 9372080982320913285148))) (node (node (node (lf 1105927) (lf 112161863598126) (lf 1105927) (lf 1105927)) (node (lf 136352328237224) (lf 9076843001849941131286) (lf 136352328237224) (lf 136352328237224)) (lf 1843297) (lf 140204243271870)) (node (node (lf 1225023080049508360) (lf 136352864600136) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 112713432342661) (lf 118760544075846) (lf 112713432342661) (lf 112713432342661)) (lf 66528037642343) (lf 3318163)) (node (node (lf 810742502202318980) (lf 8707601867903835865096) (lf 810742502202318980) (lf 810742502202318980)) (lf 8560262142083443753096) (lf 9298240007368015970476) (lf 95667980976156)) (node (node (lf 96218744414351) (lf 118756651761676) (lf 96218744414351) (lf 96218744414351)) (lf 135804250415303) (lf 1135043461982863540) (lf 112161460944936))) (node (node (node (lf 13355901063) (lf 9298077846437966217268) (lf 13355901063) (lf 13355901063)) (node (lf 4362575925) (lf 118758396592166) (lf 4362575925) (lf 4362575925)) (lf 1925349) (lf 3457297)) (node (node (lf 98966516703378) (lf 1966192) (lf 98966516703378) (lf 98966516703378)) (node (lf 126457260597382) (lf 9076843038133824847960) (lf 126457260597382) (lf 126457260597382)) (lf 132506789388457) (lf 3195245)) (node (node (lf 1035923583082487942) (lf 8707745983091911983112) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 130306155323589) (lf 140203773452463) (lf 8264961085922410414108)) (node (node (lf 16308920467) (lf 135249326424076) (lf 16308920467) (lf 16308920467)) (lf 6510288983) (lf 140204444672215) (lf 9372080988917983051816))) (node (node (node (lf 1006739467) (lf 109963377180726) (lf 1006739467) (lf 1006739467)) (node (lf 16980091053) (lf 1704016) (lf 16980091053) (lf 16980091053)) (lf 6778560549) (lf 3211559)) (node (node (lf 5972860937) (lf 139654083887216) (lf 5972860937) (lf 5972860937)) (lf 44535120437257) (lf 15906726091) (lf 3219847)) (node (node (lf 128104447385737) (lf 9076770936559321677832) (lf 128104447385737) (lf 128104447385737)) (lf 62128917192781) (lf 132507057856721) (lf 1277980)) (node (node (lf 16443154581) (lf 130851816718356) (lf 16443154581) (lf 16443154581)) (lf 778315) (lf 9372063017957162926262) (lf 9298023798844391161900))))) (node (node (node (node (node (lf 1106053) (lf 8265060173910305767468) (lf 1106053) (lf 1106053)) (node (lf 11437512784544503578646) (lf 9076680871163843870740) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 1827027) (lf 66528440295513)) (node (node (lf 13624500363) (lf 131953610063926) (lf 13624500363) (lf 13624500363)) (node (lf 4362592303) (lf 1769560) (lf 4362592303) (lf 4362592303)) (lf 16443613413) (lf 3457325)) (node (node (lf 1286173) (lf 9372063014101892137072) (lf 1286173) (lf 1286173)) (lf 48933703852041) (lf 1941613) (lf 3506557)) (node (node (lf 3154468875) (lf 127552476479496) (lf 3154468875) (lf 3154468875)) (lf 7584096337) (lf 132507124957392) (lf 123155772080156))) (node (node (node (lf 9463472261) (lf 98967723868206) (lf 9463472261) (lf 9463472261)) (node (lf 16711606453) (lf 7305793441184017317910) (lf 16711606453) (lf 16711606453)) (lf 16980353181) (lf 1711436585126035516)) (node (node (lf 918820095354028164) (lf 139650862661696) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 175926223028284) (lf 9076770969544670511172) (lf 175926223028284) (lf 175926223028284)) (lf 16577798375) (lf 3547567)) (node (node (lf 15033958556) (lf 8559955857719852957704) (lf 15033958556) (lf 15033958556)) (lf 128107668906181) (lf 132507057823917) (lf 6715389547731715719196)) (node (node (lf 130303739125901) (lf 8781316788803793485836) (lf 130303739125901) (lf 130303739125901)) (lf 48934106488855) (lf 13724936103172250681444) (lf 98967321215016))) (node (node (node (lf 4764852231) (lf 7527091336166825705524) (lf 4764852231) (lf 4764852231)) (node (lf 516147) (lf 1343524) (lf 516147) (lf 516147)) (lf 1585320401457315920) (lf 3187075)) (node (node (lf 14161191059) (lf 138552156323916) (lf 14161191059) (lf 14161191059)) (node (lf 125358017388676) (lf 130855172161606) (lf 125358017388676) (lf 125358017388676)) (lf 108807751488355205487820872) (lf 3490145)) (node (node (lf 30239724199943) (lf 91268592222216) (lf 30239724199943) (lf 30239724199943)) (lf 128656552321162) (lf 69826572574823) (lf 98966515908636)) (node (node (lf 1071952929991475342) (lf 9076680866765797359628) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 135804116164759) (lf 69827109511255) (lf 123156577386536))) (node (node (node (lf 73733) (lf 138550545711156) (lf 73733) (lf 73733)) (node (lf 8389107765) (lf 118760409858116) (lf 8389107765) (lf 8389107765)) (lf 133056612319460) (lf 3375389)) (node (node (lf 5838659603) (lf 139653010145376) (lf 5838659603) (lf 5838659603)) (node (lf 48933166964805) (lf 9003074085033454960744) (lf 48933166964805) (lf 48933166964805)) (lf 136905372803241) (lf 3482023)) (node (node (lf 57727112241189) (lf 8560181037701221892104) (lf 57727112241189) (lf 57727112241189)) (lf 130306960629957) (lf 1144045712696983726) (lf 105563585773596)) (node (node (lf 11363716799950764785684) (lf 118756785979406) (lf 11363716799950764785684) (lf 11363716799950764785684)) (lf 8120901705) (lf 140204310421719) (lf 9150395803058917769260)))) (node (node (node (node (lf 1204359) (lf 131952938975276) (lf 1204359) (lf 1204359)) (node (lf 16577388723) (lf 114359142055956) (lf 16577388723) (lf 16577388723)) (lf 1810525) (lf 1693419988130267224)) (node (node (lf 1946263557) (lf 136351656640566) (lf 1946263557) (lf 1946263557)) (node (lf 8523341871) (lf 1998964) (lf 8523341871) (lf 8523341871)) (lf 16443547813) (lf 3359031)) (node (node (lf 1279072875734867980) (lf 76974940848136) (lf 1279072875734867980) (lf 1279072875734867980)) (lf 119310502125765) (lf 62129722466349) (lf 3441023)) (node (node (lf 11745452171) (lf 134149546344456) (lf 11745452171) (lf 11745452171)) (lf 132506252353737) (lf 7986896947) (lf 139648446742556))) (node (node (node (lf 10000375941) (lf 100067235512366) (lf 10000375941) (lf 10000375941)) (node (lf 12953493673) (lf 7674737329858134196246) (lf 12953493673) (lf 12953493673)) (lf 8523604055) (lf 139104597278908)) (node (node (lf 11745222795) (lf 9150548936441364922432) (lf 11745222795) (lf 11745222795)) (node (lf 21475369022) (lf 129755526299716) (lf 21475369022) (lf 21475369022)) (lf 16040911047) (lf 3211591)) (node (node (lf 10773348923201055662084) (lf 7231799291609604079624) (lf 10773348923201055662084) (lf 10773348923201055662084)) (lf 119311039013001) (lf 139104127590605) (lf 94568469331996)) (node (node (lf 1062952877763674276) (lf 7231799293808627335180) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 103367511432038939215151126) (lf 139104664576181) (lf 100066832859176))) (node (node (node (lf 9597689991) (lf 9371765743541136310324) (lf 9597689991) (lf 9597689991)) (node (lf 1548467) (lf 8707908128071660404772) (lf 1548467) (lf 1548467)) (lf 15101305049) (lf 3318163)) (node (node (lf 1220629) (lf 136353133035596) (lf 1220629) (lf 1220629)) (node (lf 1468229559387742214) (lf 9076843033735778336848) (lf 1468229559387742214) (lf 1468229559387742214)) (lf 136905372803303) (lf 3228003)) (node (node (lf 96218610196615) (lf 118756383326216) (lf 96218610196615) (lf 96218610196615)) (lf 100344827939109294114947084) (lf 13503521126143666995246) (lf 9297969746852769595420)) (node (node (lf 1466419) (lf 108861046964236) (lf 1466419) (lf 1466419)) (lf 8191327264458147414166) (lf 69826975260727) (lf 123156577386536))) (node (node (node (lf 110512261111943) (lf 139650057355316) (lf 110512261111943) (lf 110512261111943)) (node (lf 12953559221) (lf 118760544075846) (lf 12953559221) (lf 12953559221)) (lf 7047258181) (lf 3490077)) (node (node (lf 12282159239) (lf 138555109113976) (lf 12282159239) (lf 12282159239)) (node (lf 57729796874311) (lf 135255500439656) (lf 57729796874311) (lf 57729796874311)) (lf 9150666052579048063144) (lf 3252619)) (node (node (lf 1333122667058069512) (lf 7969930263337716285448) (lf 1333122667058069512) (lf 1333122667058069512)) (lf 8117504253868195217548) (lf 62129856913489) (lf 112160655638556)) (node (node (lf 99517816152213) (lf 90169885884436) (lf 99517816152213) (lf 99517816152213)) (lf 136904298930377) (lf 140204310323383) (lf 100067101294636)))) (node (node (node (node (lf 872488965) (lf 117659287601196) (lf 872488965) (lf 872488965)) (node (lf 12282290327) (lf 9076843000750429503508) (lf 12282290327) (lf 12282290327)) (lf 8389369933) (lf 16712130777)) (node (node (lf 42334217805837) (lf 9298276005921082507318) (lf 42334217805837) (lf 42334217805837)) (node (lf 17114341567) (lf 8560181070686570725444) (lf 17114341567) (lf 17114341567)) (lf 7449944167) (lf 3506491)) (node (node (lf 990895282651824268) (lf 8707493781512778776584) (lf 990895282651824268) (lf 990895282651824268)) (lf 128107132035271) (lf 139104396091627) (lf 92369446043676)) (node (node (lf 24741897609229) (lf 5534689831825006821388) (lf 24741897609229) (lf 24741897609229)) (lf 131956429430984) (lf 16577880275) (lf 9372026939125384740892))) (node (node (node (lf 13221666949) (lf 9371810776238875213870) (lf 13221666949) (lf 13221666949)) (node (lf 105565331554472) (lf 114359276273686) (lf 105565331554472) (lf 105565331554472)) (lf 17114587351) (lf 1720444884563509310)) (node (node (lf 5435940877) (lf 1638472) (lf 5435940877) (lf 5435940877)) (node (lf 11953940561512800755716) (lf 9076734941847163109446) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 15503777959) (lf 3539277)) (node (node (lf 125905692598437) (lf 8707538817509052563464) (lf 125905692598437) (lf 125905692598437)) (lf 8560226109437932765320) (lf 9298240007368016167116) (lf 6641611578635998052380)) (node (node (lf 1062952877763625100) (lf 107761535320076) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 119311441748119) (lf 139104664461493) (lf 8855301938875533361192))) (node (node (node (lf 11208351879) (lf 109963242962996) (lf 11208351879) (lf 11208351879)) (node (lf 1466539) (lf 108862791794726) (lf 1466539) (lf 1466539)) (lf 942183) (lf 3514795)) (node (node (lf 99516339626131) (lf 9372081008709192351820) (lf 99516339626131) (lf 99516339626131)) (node (lf 127008023044231) (lf 134154378182736) (lf 127008023044231) (lf 127008023044231)) (lf 128108608430249) (lf 3178857)) (node (node (lf 127005875364007) (lf 7674728314962298044424) (lf 127005875364007) (lf 127005875364007)) (lf 130305886871749) (lf 132507192058031) (lf 100066027552796)) (node (node (lf 16308936883) (lf 8707908114877520871436) (lf 16308936883) (lf 16308936883)) (lf 9076798001593970114710) (lf 136905775538391) (lf 9371909852132142661672))) (node (node (node (lf 900812293645844612) (lf 9372080995515052818484) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 12685058205) (lf 1622086) (lf 12685058205) (lf 12685058205)) (lf 7315693605) (lf 3227941)) (node (node (lf 1543675913) (lf 139652339056726) (lf 1543675913) (lf 1543675913)) (lf 57729259986953) (lf 9150666052578913616040) (lf 3449251)) (node (node (lf 128104447402121) (lf 8560262102494514708488) (lf 128104447402121) (lf 128104447402121)) (lf 8707854109071898083468) (lf 132507192107241) (lf 9150503880653881835548)) (node (node (lf 16443220149) (lf 118757188632596) (lf 16443220149) (lf 16443220149)) (lf 136354476007624) (lf 9372063017957968363702) (lf 105564659515436)))) (node (node (node (node (lf 2483134469) (lf 139649520484396) (lf 2483134469) (lf 2483134469)) (node (lf 135801968320663) (lf 118757322850326) (lf 135801968320663) (lf 135801968320663)) (lf 16980386013) (lf 16712016089)) (node (node (lf 95118293049477) (lf 1572928) (lf 95118293049477) (lf 95118293049477)) (node (lf 1564847) (lf 8560226106682844512324) (lf 1564847) (lf 1564847)) (lf 7986864231) (lf 3440961)) (node (node (lf 122058542596238) (lf 81372987424776) (lf 122058542596238) (lf 122058542596238)) (lf 128106595147913) (lf 139104127639725) (lf 9297915703657241051164)) (node (node (lf 11068532865973856059404) (lf 7305577262904345001996) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 16309182611) (lf 2007157) (lf 6641602578033813061672))) (node (node (node (lf 2617319431) (lf 1425454) (lf 2617319431) (lf 2617319431)) (node (lf 136352328220840) (lf 127553416003606) (lf 136352328220840) (lf 136352328220840)) (lf 12986944728738600517712) (lf 140204243140798)) (node (node (lf 149538950201356) (lf 139651399532616) (lf 149538950201356) (lf 149538950201356)) (node (lf 125358017413317) (lf 8707908146763358076998) (lf 125358017413317) (lf 125358017413317)) (lf 62129454243913) (lf 3375457)) (node (node (lf 1026919682631073957) (lf 90169080578056) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 5167996939) (lf 9298226494919463764140) (lf 8855220867485170778140)) (node (node (lf 131403384971407) (lf 1146892) (lf 131403384971407) (lf 131403384971407)) (lf 119311441649815) (lf 1117027414004498612) (lf 112161460944936))) (node (node (node (lf 13356032135) (lf 1474612) (lf 13356032135) (lf 13356032135)) (node (lf 4362575917) (lf 8707908129171172032550) (lf 4362575917) (lf 4362575917)) (lf 1990885) (lf 3490065)) (node (node (lf 98966046916740) (lf 2031736) (lf 98966046916740) (lf 98966046916740)) (node (lf 1035945575462789254) (lf 127557845188696) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 136904835899593) (lf 3244397)) (node (node (lf 1035927981128999046) (lf 8781532959386884407304) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 114912724033677) (lf 1144046262788374758) (lf 9150404801462079504412)) (node (node (lf 1089971177462849682) (lf 114358739402766) (lf 1089971177462849682) (lf 1089971177462849682)) (lf 5973401673) (lf 140204444672183) (lf 95669054717996))) (node (node (node (lf 9597722763) (lf 112162400469046) (lf 9597722763) (lf 9597722763)) (node (lf 16980091037) (lf 127557845188696) (lf 16980091037) (lf 16980091037)) (lf 15906709733) (lf 3260711)) (node (node (lf 153933104447496) (lf 138555109113976) (lf 153933104447496) (lf 153933104447496)) (lf 57730333745221) (lf 15906726059) (lf 3391869)) (node (node (lf 15637749897) (lf 118756383326216) (lf 15637749897) (lf 15637749897)) (lf 6510223437) (lf 1085498367919587536) (lf 131951865233436)) (node (node (lf 134702322458773) (lf 1212436) (lf 134702322458773) (lf 134702322458773)) (lf 680011) (lf 9372058511608756486326) (lf 7527172396562072010796))))) (node (node (node (node (node (lf 1138821) (lf 9150503889449974857772) (lf 1138821) (lf 1138821)) (node (lf 11437512780695877238806) (lf 7969885233938512265236) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 1827019) (lf 66528306077785)) (node (node (lf 909820592747806859) (lf 138550679928886) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 8523358271) (lf 1900648) (lf 8523358271) (lf 8523358271)) (lf 15906676933) (lf 3522861)) (node (node (lf 1279055281468375052) (lf 9372081032898448162936) (lf 1279055281468375052) (lf 1279055281468375052)) (lf 57729796874249) (lf 68727060930667) (lf 3539325)) (node (node (lf 11745468587) (lf 9003074032256896827400) (lf 11745468587) (lf 11745468587)) (lf 123709085556937) (lf 132506990739664) (lf 131951865233436))) (node (node (node (lf 10000343173) (lf 9150395804158429397038) (lf 10000343173) (lf 10000343173)) (node (lf 12953510057) (lf 7674728322658879438870) (lf 12953510057) (lf 12953510057)) (lf 1135030266232406172) (lf 139104664527037)) (node (node (lf 918828892453707914) (lf 123158187999296) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 175926223028284) (lf 118760409858116) (lf 175926223028284) (lf 175926223028284)) (lf 15638257863) (lf 3195205)) (node (node (lf 1351717) (lf 8707529810309797806088) (lf 1351717) (lf 1351717)) (lf 119310502109321) (lf 139104396091597) (lf 7084324429206577840156)) (node (node (lf 130304812884133) (lf 9076464693983683182604) (lf 130304812884133) (lf 130304812884133)) (lf 65426915254295) (lf 13724918087124272316468) (lf 9150395800859894513704))) (node (node (node (lf 2617434119) (lf 100067638165556) (lf 2617434119) (lf 2617434119)) (node (lf 516139) (lf 108862657576996) (lf 516139) (lf 516139)) (lf 1585320401323098192) (lf 3195139)) (node (node (lf 12013723795) (lf 139651667968076) (lf 12013723795) (lf 12013723795)) (node (lf 1630279) (lf 8560262142076933308496) (lf 1630279) (lf 1630279)) (lf 108807751488355205487820840) (lf 3514795)) (node (node (lf 10847144907794660253702) (lf 107761266884616) (lf 10847144907794660253702) (lf 10847144907794660253702)) (lf 1679437) (lf 69826572574767) (lf 98966515908636)) (node (node (lf 1071961176664260750) (lf 7674737324360576057356) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 135804653068487) (lf 69827109511223) (lf 136350717116456))) (node (node (node (lf 335881) (lf 139650057355316) (lf 335881) (lf 335881)) (node (lf 4094009373) (lf 127556503011396) (lf 4094009373) (lf 4094009373)) (lf 1876069) (lf 3391773)) (node (node (lf 5838921751) (lf 136355548954736) (lf 5838921751) (lf 5838921751)) (node (lf 57729259987013) (lf 129757942218856) (lf 57729259987013) (lf 57729259987013)) (lf 132506789159081) (lf 3178869)) (node (node (lf 57727112241161) (lf 8707754990291166740488) (lf 57727112241161) (lf 57727112241161)) (lf 121509793800333) (lf 1974385) (lf 7527172387765978988572)) (node (node (lf 12148170917) (lf 82473304375316) (lf 12148170917) (lf 12148170917)) (lf 123709622509769) (lf 140204310421687) (lf 9297969755648862617644)))) (node (node (node (node (lf 1204363) (lf 136350985551916) (lf 1204363) (lf 1204363)) (node (lf 12819292327) (lf 8560262109091584475156) (lf 12819292327) (lf 12819292327)) (lf 6510321741) (lf 136905775554777)) (node (node (lf 3020136461) (lf 138550679928886) (lf 3020136461) (lf 3020136461)) (node (lf 12953575607) (lf 2015350) (lf 12953575607) (lf 12953575607)) (lf 15369543845) (lf 3424567)) (node (node (lf 10537312397) (lf 7231754255613330292744) (lf 10537312397) (lf 10537312397)) (lf 128106595147973) (lf 68726792233005) (lf 3506559)) (node (node (lf 15772016811) (lf 135249057988616) (lf 15772016811) (lf 15772016811)) (lf 123159329734856) (lf 16577896691) (lf 9150548916650155622428))) (node (node (node (lf 11074117765) (lf 9297978763947629002798) (lf 11074117765) (lf 11074117765)) (node (lf 16711688373) (lf 8560181045397803286550) (lf 16711688373) (lf 16711688373)) (lf 15101321431) (lf 139104060407996)) (node (node (lf 11745222791) (lf 9298239982621621616704) (lf 11745222791) (lf 11745222791)) (node (lf 21475369020) (lf 7969930297422576746566) (lf 21475369020) (lf 21475369020)) (lf 16040911015) (lf 3342663)) (node (node (lf 10773348927599102173188) (lf 7674521149379438624776) (lf 10773348927599102173188) (lf 10773348927599102173188)) (lf 128107132035209) (lf 139104127590573) (lf 7895981168451274506268)) (node (node (lf 1062944631225090188) (lf 8559964867118130970636) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 103367511432038939215052822) (lf 139104933028069) (lf 100066832859176))) (node (node (node (lf 10134560903) (lf 105565196386356) (lf 10134560903) (lf 10134560903)) (node (lf 1548459) (lf 127554355527716) (lf 1548459) (lf 1548459)) (lf 15101305041) (lf 3416479)) (node (node (lf 1946329107) (lf 138552156323916) (lf 1946329107) (lf 1946329107)) (node (lf 127008023060679) (lf 127557308317776) (lf 127008023060679) (lf 127008023060679)) (lf 132506789404873) (lf 3260771)) (node (node (lf 127005338443943) (lf 127552476479496) (lf 127005338443943) (lf 127005338443943)) (lf 114912724082885) (lf 140203907735787) (lf 9371756723147742019612)) (node (node (lf 3691421747) (lf 114358605185036) (lf 3691421747) (lf 3691421747)) (lf 9076798002144061571222) (lf 69826975031351) (lf 136350717116456))) (node (node (node (lf 110512261111941) (lf 9150666023434607001652) (lf 110512261111941) (lf 110512261111941)) (node (lf 12953559213) (lf 127556637229126) (lf 12953559213) (lf 12953559213)) (lf 7047258149) (lf 3522845)) (node (node (lf 14429642887) (lf 139654620758136) (lf 14429642887) (lf 14429642887)) (node (lf 44535120453641) (lf 130857722298476) (lf 44535120453641) (lf 44535120453641)) (lf 8855486620552901755048) (lf 3277175)) (node (node (lf 11342766245) (lf 8560226073697495678984) (lf 11342766245) (lf 11342766245)) (lf 8707800064226900869260) (lf 62129722695761) (lf 112160655638556)) (node (node (lf 134702322573461) (lf 91269397528596) (lf 134702322573461) (lf 134702322573461)) (lf 123159866687688) (lf 140204310192311) (lf 7896026213243641315372)))) (node (node (node (node (lf 2483101701) (lf 123156845821996) (lf 2483101701) (lf 2483101701)) (node (lf 16577388711) (lf 127553281785876) (lf 16577388711) (lf 16577388711)) (lf 6241755165) (lf 136905641238745)) (node (node (lf 95118293049483) (lf 9372080996614564446262) (lf 95118293049483) (lf 95118293049483)) (node (lf 12819292335) (lf 9076689904751377694788) (lf 12819292335) (lf 12819292335)) (lf 7986815079) (lf 3350935)) (node (node (lf 1237135) (lf 76974940848136) (lf 1237135) (lf 1237135)) (lf 114912455614601) (lf 132507057873101) (lf 92369446043676)) (node (node (lf 59926403915789) (lf 6124985642184786214924) (lf 59926403915789) (lf 59926403915789)) (lf 1080987069898653896) (lf 16577880243) (lf 9298275991627431346204))) (node (node (node (lf 13221798021) (lf 109962840309806) (lf 13221798021) (lf 13221798021)) (node (lf 136352328237236) (lf 118757322850326) (lf 136352328237236) (lf 136352328237236)) (lf 1827031) (lf 1720444884026638398)) (node (node (lf 5435940873) (lf 131954818023496) (lf 5435940873) (lf 5435940873)) (node (lf 1459221259681832964) (lf 114362497499206) (lf 1459221259681832964) (lf 1459221259681832964)) (lf 9076870068535266164902) (lf 3359063)) (node (node (lf 99517413499013) (lf 9076473698983914684424) (lf 99517413499013) (lf 99517413499013)) (lf 8560262138234951729288) (lf 9298240007368016167084) (lf 6715398554930970476572)) (node (node (lf 1433647) (lf 108861046964236) (lf 1433647) (lf 1433647)) (lf 122610110881991) (lf 1135043461982863588) (lf 9298023796645367906344))) (node (node (node (lf 13355835527) (lf 112162266251316) (lf 13355835527) (lf 13355835527)) (node (lf 104466222563498) (lf 114360350015526) (lf 104466222563498) (lf 104466222563498)) (lf 1594336947366314084) (lf 3547567)) (node (node (lf 99516339626117) (lf 1753174) (lf 99516339626117) (lf 99516339626117)) (node (lf 126458200129735) (lf 135253889826896) (lf 126458200129735) (lf 126458200129735)) (lf 136905372803301) (lf 3211625)) (node (node (lf 819750800968704134) (lf 7969876220142187741192) (lf 819750800968704134) (lf 819750800968704134)) (lf 112713566560397) (lf 140203907735727) (lf 100066027552796)) (node (node (lf 12282388627) (lf 9076842996352382992396) (lf 12282388627) (lf 12282388627)) (lf 1777753) (lf 136905775538359) (lf 9371954888128416448552))) (node (node (node (lf 109962438189190) (lf 105565330604086) (lf 109962438189190) (lf 109962438189190)) (node (lf 16980091061) (lf 118761215164496) (lf 16980091061) (lf 16980091061)) (lf 7852564549) (lf 3260709)) (node (node (lf 5972877333) (lf 136355548954736) (lf 5972877333) (lf 5972877333)) (lf 48933703852101) (lf 7449976939) (lf 3539321)) (node (node (lf 11342749833) (lf 8707836055084459556872) (lf 11342749833) (lf 11342749833)) (lf 1712209) (lf 132507192107217) (lf 9298077833243826683932)) (node (node (lf 12148056213) (lf 127553281785876) (lf 12148056213) (lf 12148056213)) (lf 778333) (lf 9372063017957968232630) (lf 105564659515436)))) (node (node (node (node (lf 4630618117) (lf 9150548925446248644652) (lf 4630618117) (lf 4630618117)) (node (lf 9076653868811560468630) (lf 130851950936086) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 15101304989) (lf 1121531563521933528)) (node (node (lf 112710479093893) (lf 131954281152576) (lf 112710479093893) (lf 112710479093893)) (node (lf 17114325167) (lf 9076734940747651481668) (lf 17114325167) (lf 17114325167)) (lf 7986798631) (lf 3473729)) (node (node (lf 1581213) (lf 7231790284410349322248) (lf 1581213) (lf 1581213)) (lf 119311039013061) (lf 130307900154029) (lf 9371702679952213475356)) (node (node (lf 11068532865973856010252) (lf 7969660049559096819724) (lf 11068532865973856010252) (lf 11068532865973856010252)) (lf 133055269986450) (lf 68727597867123) (lf 7084324435803647606824))) (node (node (node (lf 4764803079) (lf 138550143057966) (lf 4764803079) (lf 4764803079)) (node (lf 516157) (lf 8707610890496253411364) (lf 516157) (lf 516157)) (lf 12986944728738600517712) (lf 140203706269886)) (node (node (lf 149538950201352) (lf 1671244) (lf 149538950201352) (lf 149538950201352)) (node (lf 112163609419908) (lf 9076843028238220197958) (lf 112163609419908) (lf 112163609419908)) (lf 66528037642341) (lf 3408225)) (node (node (lf 1026915284316102788) (lf 7969741112153366380552) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 15772262603) (lf 9298240007367613317292) (lf 9150368772665060474908)) (node (node (lf 131403384938639) (lf 7305793435686459179020) (lf 131403384938639) (lf 131403384938639)) (lf 135804250415255) (lf 1135041812513980596) (lf 9150503887250951602216))) (node (node (node (lf 7305658333200028598407) (lf 123157382692916) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 4362575901) (lf 127554489745446) (lf 4362575901) (lf 4362575901)) (lf 1925351) (lf 3522833)) (node (node (lf 98966516703364) (lf 2064508) (lf 98966516703364) (lf 98966516703364)) (node (lf 126458200121478) (lf 129756868477016) (lf 126458200121478) (lf 126458200121478)) (lf 136904835899561) (lf 3244399)) (node (node (lf 1035927981531652230) (lf 107761266884616) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 130306960662733) (lf 1080995317913796782) (lf 9297978754052024352796)) (node (node (lf 1482805) (lf 1163278) (lf 1482805) (lf 1482805)) (lf 8120901719) (lf 136905775440087) (lf 95669054717996))) (node (node (node (lf 13624254603) (lf 112162400469046) (lf 13624254603) (lf 13624254603)) (node (lf 9298023808193998979228) (lf 129756868477016) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 16443580645) (lf 3326247)) (node (node (lf 153937533648916) (lf 139654620758136) (lf 153937533648916) (lf 153937533648916)) (lf 48933166948361) (lf 16040943819) (lf 3416479)) (node (node (lf 1044928033423917192) (lf 8707908112678497615880) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 7583965261) (lf 132507124990184) (lf 136349911810076)) (node (node (lf 9002857884217955877012) (lf 7305793440084505690132) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1827037) (lf 2039929) (lf 112161729380396))))) (node (node (node (node (node (lf 1204357) (lf 9371864818334892130348) (lf 1204357) (lf 1204357)) (node (lf 11437512784544503480342) (lf 8560181044298291658772) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 1728715) (lf 1693419988264583256)) (node (node (lf 1155085) (lf 139650191573046) (lf 1155085) (lf 1155085)) (node (lf 4228309039) (lf 1933420) (lf 4228309039) (lf 4228309039)) (lf 15906676901) (lf 3391797)) (node (node (lf 1279072873654419468) (lf 5460866824533992112136) (lf 1279072873654419468) (lf 1279072873654419468)) (lf 57730333745161) (lf 68727060930637) (lf 3359103)) (node (node (lf 11611234443) (lf 129751499767816) (lf 11611234443) (lf 11611234443)) (lf 132505178579145) (lf 7986913395) (lf 136349911810076))) (node (node (node (lf 11074084997) (lf 7084369475098456277038) (lf 11074084997) (lf 11074084997)) (node (lf 16711688375) (lf 8560172038198548529174) (lf 16711688375) (lf 16711688375)) (lf 6510338135) (lf 139104597410012)) (node (node (lf 918828892453707908) (lf 136352327729216) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 175926223028284) (lf 9076843027138708570180) (lf 175926223028284) (lf 175926223028284)) (lf 15638257831) (lf 3293509)) (node (node (lf 29140078370853) (lf 81372987424776) (lf 29140078370853) (lf 29140078370853)) (lf 128106595131529) (lf 139104396091565) (lf 7379472334386467536924)) (node (node (lf 130303739076749) (lf 81373255860236) (lf 130303739076749) (lf 130303739076749)) (lf 65426780905495) (lf 139104933028083) (lf 9371756729744811786280))) (node (node (node (lf 4764917767) (lf 100067638165556) (lf 4764917767) (lf 4764917767)) (node (lf 1414164371881738282) (lf 114360215797796) (lf 1414164371881738282) (lf 1414164371881738282)) (lf 15101321433) (lf 3219847)) (node (node (lf 14161207443) (lf 123158993305676) (lf 14161207443) (lf 14161207443)) (node (lf 1468229558448218118) (lf 118761215164496) (lf 1468229558448218118) (lf 1468229558448218118)) (lf 108807456308923179341512744) (lf 3539297)) (node (node (lf 10847144912192706764806) (lf 108860778528776) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 44535388872717) (lf 69826438324271) (lf 8855247889082935050268)) (node (node (lf 1071961176664227982) (lf 7969885229540465754124) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 135804116066455) (lf 66528440148023) (lf 139649252048936))) (node (node (node (lf 598025) (lf 131953475846196) (lf 598025) (lf 598025)) (node (lf 8389107757) (lf 1605700) (lf 8389107757) (lf 8389107757)) (lf 7315726437) (lf 3440925)) (node (node (lf 12282159251) (lf 138554572243056) (lf 12282159251) (lf 12282159251)) (node (lf 40136939708425) (lf 130857453863016) (lf 40136939708425) (lf 40136939708425)) (lf 136904835670185) (lf 3277173)) (node (node (lf 57727112224777) (lf 9076689871766028861448) (lf 57727112224777) (lf 57727112224777)) (lf 130305886822541) (lf 62129856946281) (lf 109961632350236)) (node (node (lf 12148170901) (lf 7674521155976508391444) (lf 12148170901) (lf 12148170901)) (lf 136904298930391) (lf 135805995245751) (lf 9371756731943835041836)))) (node (node (node (node (lf 80273610948740) (lf 138550008840236) (lf 80273610948740) (lf 80273610948740)) (node (lf 12819292311) (lf 118757188632596) (lf 12819292311) (lf 12819292311)) (lf 8389402717) (lf 16712130805)) (node (node (lf 5167620109) (lf 139650191573046) (lf 5167620109) (lf 5167620109)) (node (lf 12953575599) (lf 7674737355146901635140) (lf 12953575599) (lf 12953575599)) (lf 9003074085041038983332) (lf 3359035)) (node (node (lf 14832345237) (lf 7969624018563054534664) (lf 14832345237) (lf 14832345237)) (lf 110514274869385) (lf 110016824881924623630630988) (lf 6420223628153316507676)) (node (node (lf 1053937981860438154) (lf 5460875833932270125068) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 131955422757064) (lf 16443662547) (lf 9371909845535072895004))) (node (node (node (lf 13221601413) (lf 9371765740242601426990) (lf 13221601413) (lf 13221601413)) (node (lf 16711590057) (lf 7969930271034297679894) (lf 16711590057) (lf 16711590057)) (lf 17114603743) (lf 1139544861982818492)) (node (node (lf 95667109314694) (lf 112163608428616) (lf 95667109314694) (lf 95667109314694)) (node (lf 1581247) (lf 8560226107782356140102) (lf 1581247) (lf 1581247)) (lf 16577781959) (lf 3391821)) (node (node (lf 99517413531813) (lf 7969669054559328321544) (lf 99517413531813) (lf 99517413531813)) (lf 128107668906121) (lf 130307497500845) (lf 9150359765465805717532)) (node (node (lf 1062952877763674252) (lf 9076473701182937939980) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 119311441748167) (lf 139104933028021) (lf 9371765736944066543656))) (node (node (node (lf 11208302727) (lf 105565196386356) (lf 11208302727) (lf 11208302727)) (node (lf 1564851) (lf 1359910) (lf 1564851) (lf 1564851)) (lf 15101272273) (lf 3449251)) (node (node (lf 1946329093) (lf 139651667968076) (lf 1946329093) (lf 1946329093)) (node (lf 118210990497927) (lf 129756331606096) (lf 118210990497927) (lf 118210990497927)) (lf 132506789404841) (lf 3309923)) (node (node (lf 127004935774343) (lf 1114120) (lf 127004935774343) (lf 127004935774343)) (lf 130306155323595) (lf 132507192090799) (lf 7084369465202851627036)) (node (node (lf 12282405043) (lf 8560262104693537964044) (lf 12282405043) (lf 12282405043)) (lf 9076770979996205891734) (lf 113038991888536552793096246) (lf 138549740404776))) (node (node (node (lf 92368171745412) (lf 9298276004821570879540) (lf 92368171745412) (lf 92368171745412)) (node (lf 16980123837) (lf 129755660517446) (lf 16980123837) (lf 16980123837)) (lf 7852630117) (lf 3178789)) (node (node (lf 14429905047) (lf 139654889193596) (lf 14429905047) (lf 14429905047)) (node (lf 57730333745223) (lf 135255768875116) (lf 57730333745223) (lf 57730333745223)) (lf 9150634525732254580904) (lf 3342711)) (node (node (lf 11342766217) (lf 8707800026287440527368) (lf 11342766217) (lf 11342766217)) (lf 8707854109071898132620) (lf 1657386792662138960) (lf 7896125283639350624284)) (node (node (lf 12685058213) (lf 107762072190996) (lf 12685058213) (lf 12685058213)) (lf 136354476007638) (lf 135805189939383) (lf 9150404810258172526636)))) (node (node (node (node (lf 4630585349) (lf 131952938975276) (lf 4630585349) (lf 4630585349)) (node (lf 16577388695) (lf 108861718052886) (lf 16577388695) (lf 16577388695)) (lf 8389369885) (lf 16712114409)) (node (node (lf 112710479093899) (lf 109964048269376) (lf 112710479093899) (lf 112710479093899)) (node (lf 1564855) (lf 108864805060676) (lf 1564855) (lf 1564855)) (lf 7047274567) (lf 3375425)) (node (node (lf 1564823) (lf 78074452492296) (lf 1564823) (lf 1564823)) (lf 128107668906183) (lf 132507057873069) (lf 7895963154052764991516)) (node (node (lf 11068316684945203691532) (lf 81373255860236) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 16309215443) (lf 16309182643) (lf 9372062967922403770396))) (node (node (node (lf 7231862348606289805445) (lf 112161863598126) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 136351657132200) (lf 8707908120375079010326) (lf 136351657132200) (lf 136351657132200)) (lf 2089183) (lf 140204243271902)) (node (node (lf 5435924489) (lf 139651399532616) (lf 5435924489) (lf 5435924489)) (node (lf 125907840344261) (lf 8560262136579375169606) (lf 125907840344261) (lf 125907840344261)) (lf 1908841) (lf 3490135)) (node (node (lf 125906229502117) (lf 7969732104954111623176) (lf 125906229502117) (lf 125906229502117)) (lf 8560262142083443769480) (lf 8855504637150434525356) (lf 95667980976156)) (node (node (lf 61026049777679) (lf 114358605185036) (lf 61026049777679) (lf 61026049777679)) (lf 122610110881943) (lf 9298276040563618513076) (lf 109962437656616))) (node (node (node (lf 11208417415) (lf 112162266251316) (lf 11208417415) (lf 11208417415)) (node (lf 1548349) (lf 8560262118987189125158) (lf 1548349) (lf 1548349)) (lf 1892581) (lf 3408145)) (node (node (lf 85771907383428) (lf 1835104) (lf 85771907383428) (lf 85771907383428)) (node (lf 117661167575174) (lf 8707908156658962727000) (lf 117661167575174) (lf 117661167575174)) (lf 132506789388489) (lf 3178861)) (node (node (lf 1035927981531660455) (lf 8560172030501967134728) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 130305886871693) (lf 140203773485231) (lf 7896026204447548293148)) (node (node (lf 16308953267) (lf 127552744914956) (lf 16308953267) (lf 16308953267)) (lf 66526963769431) (lf 140204444672231) (lf 9372062974519473537064))) (node (node (node (lf 109962438189188) (lf 9371810780636921724982) (lf 109962438189188) (lf 109962438189188)) (node (lf 12684992669) (lf 127557308317776) (lf 12684992669) (lf 12684992669)) (lf 7852564517) (lf 3162407)) (node (node (lf 5972877321) (lf 138554572243056) (lf 5972877321) (lf 5972877321)) (lf 57729796874309) (lf 16040960235) (lf 3187075)) (node (node (lf 15637749925) (lf 8781623031379431981064) (lf 15637749925) (lf 15637749925)) (lf 5436448841) (lf 132507192074449) (lf 9371864809538799108124)) (node (node (lf 16443154597) (lf 129752305074196) (lf 16443154597) (lf 16443154597)) (lf 761939) (lf 9150697582724241866934) (lf 8855301941074556616748)))) (node (node (node (node (lf 2483200005) (lf 9372062976718496792620) (lf 2483200005) (lf 2483200005)) (node (lf 12953510069) (lf 135249997512726) (lf 12953510069) (lf 12953510069)) (lf 16980353229) (lf 2072701)) (node (node (lf 112711552835717) (lf 136352327729216) (lf 112711552835717) (lf 112711552835717)) (node (lf 2089151) (lf 114362363281476) (lf 2089151) (lf 2089151)) (lf 6912794663) (lf 3506497)) (node (node (lf 1843357) (lf 7674512142180183867400) (lf 1843357) (lf 1843357)) (lf 128107132035269) (lf 139104396091621) (lf 6420241642551826022428)) (node (node (lf 95119232770189) (lf 8559955859918876213260) (lf 95119232770189) (lf 95119232770189)) (lf 1761367) (lf 68727329415221) (lf 94569274638376))) (node (node (node (lf 1543626759) (lf 139649654702126) (lf 1543626759) (lf 1543626759)) (node (lf 499763) (lf 108862657576996) (lf 499763) (lf 499763)) (lf 1585320401457348696) (lf 1148553160883421374)) (node (node (lf 149538950184968) (lf 131955086458956) (lf 149538950184968) (lf 149538950184968)) (node (lf 1026932878649892996) (lf 127556637229126) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 66528037642313) (lf 3440993)) (node (node (lf 1026919682362613892) (lf 8560036922513145774088) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 13758980235) (lf 1957999) (lf 9297942725255005323292)) (node (node (lf 855780147877691534) (lf 7969876222341210996748) (lf 855780147877691534) (lf 855780147877691534)) (lf 135804116164807) (lf 1135043461982748852) (lf 9371864816135868874792))) (node (node (node (lf 1122313) (lf 131953475846196) (lf 1122313) (lf 1122313)) (node (lf 8389140541) (lf 108864805060676) (lf 8389140541) (lf 8389140541)) (lf 1990887) (lf 3408153)) (node (node (lf 1237015) (lf 2080894) (lf 1237015) (lf 1237015)) (node (lf 1646665) (lf 134154915053656) (lf 1646665) (lf 1646665)) (lf 128108474212521) (lf 3285391)) (node (node (lf 1384489) (lf 7674737322161552801800) (lf 1384489) (lf 1384489)) (lf 121510062301325) (lf 1144046262788374702) (lf 9371765730346996776988)) (node (node (lf 64324987297813) (lf 108861181181966) (lf 64324987297813) (lf 64324987297813)) (lf 6510288969) (lf 136905775440055) (lf 98967589650476))) (node (node (node (lf 11476787339) (lf 9371864823832450269238) (lf 11476787339) (lf 11476787339)) (node (lf 1564735) (lf 130856380121176) (lf 1564735) (lf 1564735)) (lf 15638241477) (lf 3457321)) (node (node (lf 153937533648904) (lf 139654889193596) (lf 153937533648904) (lf 153937533648904)) (lf 57729259970569) (lf 16040943787) (lf 3441021)) (node (node (lf 1400875) (lf 8781695088973470040072) (lf 1400875) (lf 1400875)) (lf 6510223433) (lf 1085498367919587536) (lf 138548935098396)) (node (node (lf 65424633159703) (lf 7969876226739257507860) (lf 65424633159703) (lf 65424633159703)) (lf 1810643) (lf 66528440393833) (lf 112161729380396))))))
set_option maxRecDepth 524288 in
private def p19122 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb5a376c43702351b8e19f80848dbf0a5459142b18d4a0ac2368c6d50d4a0ad216dc4ab05b50d1e1a38b908d5b2e24356867d02891b3e25681588d8b12cc16d43d189520f42361c267176918c621586308d470bec5fc466d8d4619b232ec6a30cb91ae636286c28c931ae432446b18dc61ac233fc6e30cfd196637186588d131bcc34442478dfa091a357c6fd0d5d1a2e384868a8d9b1b7c37640018dee000222ac6d108a91b2e36784548d231b3422a46418d961152123c691048d000632080008c9319240004c0f89560b525e9c04d17c12ec60248bd2974311cc5d84b8980922e82583c269160d086e02b821a878f12bc1e3417180ae05c25b7c29917112d1e02d8b4696a30bec5a841b382de2dba0d6c1ad049a06ca039c029061e01ca606c05105b12fe60108bf8981701445dfc4ab05b1132624a84c9177d302627b8532962301340374693852a2c42335c66b048e1b143494695809e05bc10a467d8d2a19f2603c20904a930160258070980701bc600c005015d2ffe36984c697fb03c4003806e971b12a427b846296a300845c68b3717f1132636984c88437086c5a84bfb8962055a5dcc4af17712fe623582b497ef2c6415140c7818e0e725d7c05704362eba5b7c213167d2d2602a82dc842b12c410a46f9834609521e2c05b16910efe1e283be86cb01641b243c780b20f1c16d46eb88522dba36cc6f90db111d623a85a48dbb1bac36e432388fe0c8a347c7090d1e091a5fac27103f92fce0af807497e300940384bef894a0c6c16c46a78b9e1a9c33e4bed8bc20f3a5f5c17b00e92fa6012806e97cf11642ae4be5894613aa5f1c407080a0f225f0c02300dd2f7e011807083e307c40f3825497bb13d42884365894a0d925e0c44b07e50d9618b8bc086ab0d941aa8408877f0efc20446ef8ba2118a353c6950ddd192e32586a6842b08540ad4bdb89ee15725ecc573094215725ebc18d04a92f5624e81ff028d0c8e019832297a7127c0a34171894e05c2191c32305812f460018b04979f000c5e6c00b01ad2f2e35286aa979310141b443b788c2158a1d9c3b7076610225e3c47505690f462f9855708c50f3e1e7840307a12d4e02d8b52978b00ac0868ba4977f07fc5df4bc38c76158a5e0c3bb05b52efe24c8045028d2ef62c6860f0bed2eee02a82d8967f016c59f4bb987720b5231cc3fd0b7f0a6431d45b98bb618e209cc02d027114f62df845b0b7114e629e84590a712ede1c2841906e52ed62098091170614340cd87010d071b8c34146858d461a125d9c49709910846108820b04a92ec600d8195025517e627b853a8beb17d422f85f8975f12c40ae4b4f851e2d3a5d6c41905852eae2838ace975310d41e4470b84061c2c346c6f30d192e9e0d581b3030e028a5d2c07b01452e8e0c3800e9743127c16346758cea1b9e36f86e6973f073c12a4b9d895a118a369c6770da52e6e0c281be97330c945cbc02905811bfe25084ea8df70a0c152464d8df6193435e843e8de31bfc303864f8c9e1bc25cac66f0d531bdc3544b93809a01c25c8c46b05ee0aca5c7c55d030a09522c7c58f08112e3623582fb0991029e21b829f0c7902960528005014d2e2e5be843e971310cc2f6863a970f13841c38584970b0a4c2e8863a8ee70a0c3b946318b8618c25c1c2670a1a188a5c0c25f081e109c5bfc44116fb0aa45bdc6c30d8a1a7a5bcc62d09ee03725bbc2930c792dd620f862c81bb18ac316858d0906118a06cc0d9000e037203bc027091607dc0ba813e80eb01dc00180748c8f00cc15e46458002191c3224b7389fa0d0a5b4c05916d12dc62e8863b080616625b7c44116db18d45b5c7070d751986379866096d30f1c25782dc96cf11fc15d4171842605c40ad4639853218e25b2c4a702b52d8e0eb825496c300cc06d477384be0aa2156c2ad0ee6024439746e9890a0d8c161464b8c961ba25afc48d006a0afa338c6f90ce12d761898b5b894a0b625acc0c104a907ee01881fb01b52d5e098800e96ab13dc2ad463f82ba12b4258863e96a712cc16c4b518962056a5a7c18503892d362ca85f696972cec2204b4989660b725a3c4b302b92d1620c838506d51b6e37586da968710641b54b41883609d431646a58df21a9259fc4b302b51ad638486b4967b199435e46818dfa1a0259dcb030d791ade36286b6967309b45904b378d4a1be436a4b358b422cce1318620966312a42ad4b2f830a0702596c4a309d12cae0c2852f026606aa279c4570be513c6278845709e52ca622f84610ab52c9e22b84590ab52bde57b8702964b021c2818b208dc312a42f946518ca21b82589c26516252c761308b1c9647087412981c8964306140d74b1f867e102258ec4170b42188258dc28116112c6634c86658dfa199258bcb0b0549196e34f80bb0ca7194c32d46878dfa1a1a58ac35108112c4e20b85090c452c460e78b0f830a09c412a4b0d882e0422585cb030d312c260e68202960f105c3104b0589120b02364c66f0cef1bdc33b456195f60aaa2afc55f08ba1582350c2a50cab195435046438c861b2422a4b038dfa1bea383c7090e0d2c0613881aa95ff18d457ec2a915f71c1c384869695f30974154808d0d3e042c57bc6530cd52bd605d86578cca1bf432b42ad811a023c40242ab855a08f41554445867a0da2221c44507ea110a579c2810555) (ReplayFast.packedGroup 6 0xa041544d5586e20c741b74d5383a2003a6a8c4d70b09334e133841719a6343a68dc421022517ae2f58d1a9a9f34b4001802905ba0cda329c6530d3d35360e08d470389352e19e833f031d35260178338842b014c10a4d4780a6056a6a2c12f02f9350e27085829a83074c12a4d3f88b6115c2fb4d3d9a1207f269dc2550312118a69cc337066200a45884d3796220ad269ac02f058534ce00680f09a63164c2314d2f872229e2696c3390662014416e4d2b80960ad2694c0b31375349e03f818e9a4b311c66f80a69a4709c40d58d2183ca0952373c4370c6d1a462d286e70d21347e2ac84629a3b07940d84d1b8bca118a68cc0910175309e0c48c269a2f0a0458b4d1584ee02840d74d118bb6311a361c6651a211a8612f8b830d861c1412286a09a270a5c12a4d118d320aaa1b4c40706d132162838c849a0f341c3114d0f882e3292686c2b7091d342e589841715ee3292684c2530361341e38286550555341603280fe8bab17542ef84629a0709c409b8d01830a06aa676c0911965153e2a7855308c5081e1728206998f097c6634ca78912329a638c28b18e10426130810881270994049442b851210aa675c27519d9122e1348cea8277122c09d4c3b806630ea674c48919d1305e01a8c16993b108c64e4c4d82f23132362c05b0d892e361498b77171a18ea67fc29d0ab205345974c5d881a0de42204093882a024a215c42b18b9324e21582850b86324c15545bf885e16fa67ec4190712114267dc25b0545329e15d8421194d1b4620a86d099f310a421f4cf7884e104421f45558aaa029a67ac3d9088533ce21f8cf196d618ca623c437188d33be5bd844099db16bc3144ceb882e042a5d9c251049214a40d746ef806631ba376c53116e91b46047810a892f175c3774363853e10dc053863b0aa21bba15ac29f0dd9090e1a983630811081e24b801708d6081c5d983dd0dee0ad2103c0170da108161038243040933a601982c299cf13dc255855a99cb000c16c4bff97a20b620a2cbff02891ab6024849f0d5914ce299809f0a69338e0da8144856711ac1594ccb8612332a5a5cb4b0c45338659d86228c9700b467044758c9611d2670c487034e04f25f2c61117c9337e254855c99bb009406b46c98d9204aa66dc0230145336620b82690c45056602d815899af1a641514cd5843a08e2669c66d0e0a188a15fc48500520c8415f4bd989ee2f62668c5a70b31333e230853a999b13dc5ce4ccb890a0afe1ac82be9993117429d47fb90ae03443b647278e4e023c3fd4c1b8966016c60d413b83ee04ea049c0930215145628a852108c5331e20782a4998b10d42f080ef0799330e13d8423193a18b42d38cb88d1b0a9c346869a998313f42044cbf8822042265ec0e901da003a65dc3f3079d32e628f851308c532de2d585b308c532d62148c5916d610fa659c065017d32c622f84570b7532be2088ca498b30a2462c4cad8822329459e843e995710446528b3d088132a622180bb0cbb19743634ca789122c141608241813a044a0cec407080a0f320ccc19d04820662652c265011a042a651ca9b12da0b9c5574ca185f20bdc4c14c9f953e25741828aa889f313e41a14c9d84f618aa61bcc37081131de2118c7698f3096c63c4a3d9272292c0b28a3c9937122c0a04c99853a17662ec81c7886618ea0e1c1c704a2070a64bc555192b0a7431e4c9395f618ca648c125032d323e2078b34991b06043614c8b84de18b2644c43316ed321e243813c990b104c3114c838296054411b4c818186164c1ce4c7f8b2a312263ec487027531ee2ed863a98b310a462c4c798302066a63bc27b0c592e0e2098b828d9716bc31546498c921b2a63ac5230a2e118a634c42b18d131ce14286328d6f1adc1d54c6b84f231aa638c5450c6931be24282c098db2c5c31042a5854a2c2c3114c6b883631920abc4ad02ad1bd632a86f498d3170c3194c67890e04fa2b8c4c10ae13196293862c98c71c0c35c843a98c312bc16a410981a2042262fc1fd04a606aa62ec5cd0c65316e072820298b317143194c57839a1a3a35bc6b70e1931562578c0c98a7122c09d470186861022358c7010d620d2a628c4810275313e02c82d6989b1204625c0270279312606081da837b014c0de4c47853e18ea622c055177d1b3e02986ce986300b409e448d891a30c2616c0311859310e12a8c418b22076a60dc48d006a306a61fc0570426056a61ec02f057930ee18582c09873123401a82c2986f01f45b94c3589fe063a619c46108b216ea618c03505810ed61da83af081130be1a68408962b0d7c58a4b0580662c12616c177090230ae0fa813e985301645ad4bbb894a2eea613c33d0a012eee1898bba82b312cc0ac4b37980201c2263c2b3166e131a612c48b027d308e22b82d8984309c45904c1f804e2c4260ec0270359306e0ad8159027e1a4c09e4c19865601d260bc48d02792fbe0288bee982b009c0374373862a01c21b6c36d08020dca0dec1bd095a0572367c1bd0d9d304e0c684628b9f0e942e744c38daa130a351c6a318232cdc26146ff964e1bfa275c4a108f615cc2754bf988f613aa5e5c43108a12f1e14c8254976b106c3134b9189560b72264c46b09912e2620c8368868f00741a34b2380520144038402180422f1a384c1d101911bf60ea80c88def2f2c16446f380a2)) (q (ReplayFast.packedGroup 6 0x81e72f82ff05e6297a083c415020d00f601e8206997f09e470a439b84c232fa0ecc1d907352d2e2078b4a9aa709cc6b28d5303f9225e1ef8896904f0a24413410b84ba042a5b6c42916da10fa417c28505060a044174e6787be1eda5fbc95505ee25ca085cbf70215399624482c29a430d9c6904e6384360f22730c40d0f75397e53282e714d900d601a82bc9c8b390c4aa8e4512e539764a6894505ca251a72dc2750c5d39662148c729caf10a472ac28516fd394e2218e5196f60aaa061c0c301ad393e211862e9c9b0ccc15b84629c97019c07f4e4985fe2a62723c09f006a0db2721ce4315420b9c55b4e4585ca2582721c2f305fe2a42720c25f055138ae1398d651aa638aa677c2ab085233ba71bc47f058133ce208840d0ed900d601a8e368eaf17143ab47bf84ea32dc31747bd885233ca3d4c7bf0f7a32d43d44ccf88b6333a71fc51f0a4a0b0a625c4871895332622b8cc88eeb103c208840d0ee938f61388d3a9c77103c20887889c732ab456282f312d5317e1388c5e9a6b121415d4d21890a34d20f7c1ef1a412f1e0e78bc69c6f09c401780331a79364e129824d03f900ae240847d174e06b40d5802b1b2522e61f083df117138d621c81228e4b023c3924e339aa60952718c45f08ae16d2636c25f18d929064dc8195148138be1f088a69c5b103c20688cc9c57044c00783ff019127ce50d894b01e627ca714c6b9088523c61ec83e111e1194e32982aa91570f641f088aa9a6700246994b199632024a713c28515fa31a2062c0c5023504e660b8c7d02720db2712c1271485082612a8209037d388e112822b03b505062438140818b031412a4d9582623652710c3ef1505387e3098a829c3b15b453c4dc784f6371a346c2590d19386e6fc8e108433085c11a40c58432031270cc2810d19385e0118ba49b7700146dd4d319a62102270ac52d1c2716b431440c5818a38462ca81da9c1f06e410e4e0d95fa10aa705c4d10669346e13b8d1a82cb05945274657811e195c368478381a21e0a629cc5318fa18a20f1c25903c5382601881a89c0f097c3114e058ba60e5c1e44e038ba6177463a4e0188be0eda6ffc09b022530265938c088ddb09e43764df5826237d26fec27904a937ee24485ba9b6f36dc3164df9801a002c0574db78a3636da62bc28718ad37de14381cd0cd52bde1348af69beb027c0d445978b2e0e640ed4df38a4e347c3144aff850a2bfa1cdc39b0b3137c64a789bb016e29e26f7c9711bdb282c0798a329bd7076412a4de9801a001c0514de784b20aa26afc25d1abd2f164fd8bc513753796272857c9bc7139c5ad4de197ee04226efc1af0312158a6eec131013e06b26edc5250c4d196e32d82aa9bb30e1c27285849baf16b43134dbb800602ba592c2971b7501fe0dd807e96372c6c5924dd581a2078a6e9c1ab1ba300b4642c481027d2c7624081ac963719b43828b1c8d1b1a3458d4b25882e0422583c269082e19945818b0695ef36b457b8c84960f122c59286228547097c58382a29a3f06bc0d5802d1849155e2ab8d1e8ab315643734dcf83d22f5a6e6c091137530d612d819a96332c6467d45358316025c371414d829a070a075c45d0a69039e07580e7001d26de26f839282b707140df84ad02b5242e13a86ca80ff01fc61a40b38166242c05880b5136d35a606f8d689b9734ac0384241884209cc1204be997d22f8408944f38b1a13cc2da4c5b8b8e316a6e4c3990811371e2118c77014e13dc6db4c7b853231ea689c1cf1a2537166a582549b87107c292862e9ad735ac0cd4dc18542048a154c285055136fe03281009b7b012c0374b0b886a046a583cb0b160d36ee21a80ef023512c625885f29adb35b468746578cae02fa6cccbe1004636626dcc04b009e06fa6dbcc47014e12a406e4db5929e293c0b08a4293b709c40f289da9b6709c409a8d949b3b09c409a8d9c979b2fa40128bcc9b6309c42d9852d0c5136be293857c820f023c0834dad84d21b42586c269161936ae1cb85d30b52356264ac433192936a627b8d229b4f0b944af4d2b809a34aa6d2c94f009627726c6c94f13f603cc5104d7784d2105c6bb49db834209524c8c19f122f36344a7490b922e264405b89da8167245c48580b3129119d603286751285368e1458c689b4307ac12a4c038096300a6cfc04d01e1367601181a897fb01345fe4d9b809e056a6ccc0090145365e032894e9a07148c6814d95813606a25fdc6930471015e5fd8b4702aa015c1e746759276058c4c145a58cea169231fc437053e18fa6c9c25303f9364612f86209b1f16bc64e4d8d937602c44ee4d8b97ee04126c4c4a90bf5361e09781ac9b0b14a40d64363814e15341b14c7998f2335e12d868119ad360e14e8559038212c43734d5f97ee1b4231fc63f1abe1b9a57ac08f15e936062928b749aff09743684d7d891a35ee1ff840706e135e6271857c9aef188c57b848a9aeb062412a4d738a7e15fa329c6530179346e0508d1a9ae3170462341d183a22c3a6adc0ad1ab5090606a82409adf2f4c08d4d6d95ee2c1a6b5c6830cd135a605482b4986f04440508c369acf10942044d6581a603540074d6389ee06aa6b0c27104a607ac0d4463f975e18fc02982b497cf115c5f34d5f837a18fc02b811a9abb14bc6864d5b8156003a6acc1d30b3111d623a80209aaf) (ReplayFast.packedGroup 6 0x108c3178ea3006633a4161848518493cbe30c862a9dff016416c4c23857a0aec0018c228d871b0c0494e1981ca3862092c12502d5394e20c8efe802b07fc00a4e09821a382406d4d8b833e07ba659cd5b0235324664881fc98630f84729457188861974659456f839e07f41108c308a87061412581d503562c84016800e882739fc59e8f2282d3104c74c414984b203446c540bd86b234d201fc4c100ca15c42b780ff017a05ac0b4860b0c1213d42a1803f08ee0522781c529167139fe2068e989caf096c72b4b77852609bc20f8b769ae71a7c35c86970e0e0a14214840f1e06331a429c38319551da642980d10ed116960ef85a48b9f161c30085ce8b4b16940964bd5834a04f2022c04517a932862818d72925303d407c8928947b10b416e4161947a328452d816112f932860b381631281327e64f8ca1159a0bfc4b84e63885a0f9c67e4e51881a394474c4e4f870639fa683c69b05552cfe59f8e628de3160c27b858480fb01f41a88b728b43103c2d086f11669309613d8e4e8c4f11f423d86268fab07dc61247d3800e000c078426784ce341a3d3c7a70e3a1f543e98f159e2a0e6a76ec25d17153a3e18a8edc980f0bc4603445588ce1152540c2f71501124e2498e8e9e5b00945884eeb886a3baa613c51d184d302e18a8c0a84130a541044c79850631e201acd350069386612c8e189b6f09e46db4b7988663ba431d4b7796f22dda2ecc2930bb13cae20787ce9aef023c6bb4f29853a095223ac28508e9078e0e681e29e4f360413d81229e4b0a146af4f2384c21b42790c41b08a13c7e2e189d89e3b189c13a85ba9e3709d46894f19873a1c0257acaf51afd3c5e3618d7e9d8309747604f158cca1af47734f1380ce249a788c42f19f9345e12f8d170c410f5e59d83d69e1f103c6c84ddb883e376a786c4290c693c2e3098c468deb181c37a82aa9e13103c6364f0784b602347604ea388463a8a782c2a70dea1822781c6350ad21102780c38b1a853bfe1c284509bc309846f04efd8e0a195470a4b7b96f60aaa77dc5131df618f41fe84050c5a09342804efb8492094431684010a013b962f48ee49df30e0c40547318122023c3984e7d9cfa1af277bcb3f1d893bd660389509de7356c0e24ef18012000c0514b1985062c622acc5d70ab13bbe32e80bc9ddb0f6421f4b7996f218ea775c39901d20f32774c5e90bc6118a773c3d919ed2dee5bd843e85530a146348afb0551367e6cf8007172535ae0468d6b195d0a9612f82a49dcb10cc31b46c9850a096420b8de0828f09d4315403b885e106c31d8b790c79005600a816100761b240a341a58342069412a4ee38c560ff424b863a9dc31b0c6524edf8a36118a5bcc4a916f13b0606886c30209348602a82d6978f0fac270861c898f138c2c1446b88d6124c2b38349098d17c62fb8bc70be118be0178d21058612243174d9b85b211741a14835881e10a47604173806638da0a2c4a702e6366a020c1b700820512085c4170215144628888349dbb01445ef4b5780522e4a03dc1af035601ec5ab4199824e06623e5c6a50f451f263e583d90f913b6e1428cfa9db30e0c7294ed7870e0fb276acb7b05513b4e2818c769da310bc31b434788d60d1a154c25d05510a6614c863c9d9f10dc5bb4ecd885231c2765c3e11d353b260438ca89d8f0e0c740c28b1d013b161478b2e9d3310a474c4b6b96d63162631c40f18c6130a761c0a919513b0632686229d7f0bac18289509d7b0cbc1f84ebb85121baa74dce9b07353ac62148eb09943328464f4eb984b2355a75bc3d9171522c61c188b09d6b0bcc4a94eb3853e1762758c43d1d5f2cf41cd4ead8a4a31da755c2790a4e18a2632c27918c93aa608086610d360a9a753c52719153a9637a860a9d4709ec0894ea1883e242a74fc25f1aad3a7627085849d372cf42214e5f9cbe33e274cc37b08813a5e06f80f3023602a405c4b6b96d610ea74ac41b1d2710bc22848b7916e29aa537c42d079528fe5378a3f032a26d25cdc28f17353a4617182ef1551397653682fb14bd390e20d842d08a1369e1728a629a9338a43814c2b9c860bc418382fd152530462198408980f0b8c1778956962f0bec4b14a8185fe369a50dc0231a9122de54083a714350d1e1a382f718211a8e24a82fb08d6180c351420d841a301a352c0d10e29081e1038e5c8987099c284840f0c4511d61348b1719b1114e1938074804311ac01084750d4a114c26146f7809e01ba023c0470ded19f60188c2a8a2322dc2a288b488ab13d42b385108293161c0ff84550cfa052272ac40f1ca93a3e233856709893a361dd8c4e9d1712a42b14e89891a0e1461c4e8782ea01d2742c02905793a0e004834296970e2405289ba86f30de42838b4a98931284256817c893307ac6244145893205125bec285081e2df2740c5450dd539fe1338509169539f61368b068d9709d420d86ca9cf70a4c31d4b0f84e22c3c6ba855c9cf339e455a8a9705ea2ae273cce79154a0b845634e79858a0ba454f82e3156939de201845091630dfc1bd88b09ceb09bc3144d3d84e204bc69e4d1d84e2094c68e4e558852097c72a4b7d84be2df467c4e738b5e396a738c3e1088539b673682a69cdf09bc6c04e6d9c521a7a735c2a11c6939a625282d49cbf2dec1544e1584b20a9a1ebc42707ae10fa20ac28b0f79))) (q (q (ReplayFast.packedGroup 6 0x2b4201ac277194e00d2519c439071a08bc30d8075193d0d0613b808502260ffc01881c9086a33141e685c1087222c40da8d7307220d045ac8693958e282c07a8a3286830d0414282890d2522c646f80b188020d02042cc01039200c46c78e2d1b56021408c80b100aa012c02983cf0b82177445882531c7a04dc3088675045e1ec438688de916300c4042811904ee310a058c0310e120354042811904ee3172042c03101aa072421a811b04a209dc45880851c5609fc6d58ca311be10a46df83410d76170438383cf0c6a0b4c16780510a7e118c0588c750a01328e21a811b04fe06742e088df068310a46788dbe810b02140ce83411e6122c6128813703510726018870901de03b408b88b1039207b444b4c5d9746310e6b0825498132e8c6fe41c9839230061f48be388720e344578a78967b328c5408eb5151d072645880310e1203b408b81ed039203bc44bc8df10eb36fc41386bb0e0e21d2413cc4318b910061428826839309dc01888b10e1203b408b811503da2f8c0898401180203bc21a81c9112e237a0e4c70911621004600813507fe03bc21a8277030a35cc6ca81b1167e30240e448979b7e1aec383842908722cf43dc88270c661704659838d112e2b1a413c28b104d32ce13b811307fe32cc1e44b3d9b7e1b1c32a8b3c996736ac1668cb30b6207a471e4cb3826a09dc0fe82531b6530060768cbd174602125f1c70901da03545d181f083db3a8c06a8c9d174607b46fe48b1812a3cd21cac32902f902c621c8395116202c25d9c4d109b6118a45dc3df11752d661bd88c496670a6c6594b21872e0f32018c03111bd27861c188e88b1f076c6ba4371958e28cc07b897080633b8c68d803106e2163c0c281191a3609dc5ac81851a3609dc7044371964a08d2060ce210f7900c60188ee31a3610e437680a1084210d413b837107d22ccc4f081190b1e061412a80c1164127861f483d5086a10e408d827f05363cfc3de8b6d0b8227841e94b33880e0e645b08d7b06d614a41c949e18f422fc416c8b5b08ae30ec5d98393193e14421b8c0311dc6346c37680a1086a0dc408c858f030a2c8468d827716b1163e3d08df918010dc668d87a1086a2c9408d82511a2a14bc28e8f31079a0f3c1cb85bd13c100c60778235087210d477186ed01de045468d80e901b62d84018837107d2163c454ccd10725163e68d80db004a028405943719a3600c4012823508420dc41e185d30bba3304231852f0c22183c24743718142108421c837107922f8c7028d7b06d614a4297851d0726382c23143719a361e8421083c1198227841b882d908be115c2de43718b36028421082cd11520dc42c7852f08c522a605084291bc60db41ba8f3d1e7e110435e8b0311522ccc4274f3f881e237279ece5511b9378e1a780b293c318746f18232816325c44f080b1139933066608c269e7703b408a8cbd1e732e8c3714f37859a118a457c37f06f622ba79ac09b19792c860c282771c122c840d48113034a0ffc79985e11c213cce1e98f33079936560c28d949e670fa4597cb53188a2cba779c2d3029e12d2600cc0101b53b8e771889a8e0300341cc87009dc70aac34f86b91b7d365613b8d9490eb227c62c8874848b02541224edf8a5a16ea74cc52716413a4e1f088fc9c430f8446d4dbf9cfe22f2349c8750d2620c21b9c05106e5317671688eb07c232d44424c439caa2d361bd88bc967b2cf44208e9f10552cf63b98af311092cee0c281a88f730dec44c470d9cb21c3435c8e990f711c2e5d182548b8b17143858c58920310e4400421184222d32106c44307c224020e0c20d16c6153c0e04afd855e08ac62147a18016000c06d46b380ca1e82342c34f0721182e2a785808ba302340a442458136003a0efccbf014e311c2e885568337096c1c1840d0122142c0ef8c5d07f20d2c35986550d0a066a0efc25b0d7a1b1c34086550337066c1228cfa83370244285819a818f164c063416b80ca13046df816b03be182a40ec52d1dbd20064788e208fdb096431b478d9652076a3b7c46f15f905a66d68b3d02d11d5e207844116762e0a396c81d0b8a1fb236ec78d0eae1e3a320c6410122023c3964641900202343b7454b8a961b74320449984ee028468d8255093206c2681c38b1d2530861368529030a30842c085850356154c0bb848109dd3086116826d0a52061478182311ba616120e8c29b0a5209c40c28d031842350404f81d09dab10641c28e9387d63a4a768c331095e34b2720c44f12f5375e2278aa49b0b07546ad4267881e099a584c287161135ce0c282770536340c6a08db303a3153c0e88ef299d73514110863e99a302846c24c7b967639c22d0c3e10b4117c66a085f097bb35d40628df903b52bf65ee86430dad0de6131837892172c1c35e464d8a522e1a2edc3e1081e176a31cc4231d4d175e2eb8ed08c6f0a1457e8c708bb7193459a45b99daa11022d7cd731c810b7625782dc8b33122415d42dd85ba2da402a82b48807176c63d84030b3218e42dc85510a9a32e46eb84628b33075c6684497921633ac13a85af07fe0ff428f85131dc6125c12785990c6e154465c4f318bba174c2314efb8a9a3bea77ec435197a046a703cefd1c0d142604b809d001d099e28482669dcb15447724709873203a4069870887af103c1eb8b3499d310dc5bb462f84f6) (ReplayFast.packedGroup 6 0xd404c800e8343123463781b08253337c5ed8119831206ba069c1851e5102562f1809503b635d4774409588ae116c22c81db171d00c604a858f178500860188eb30041026e1c1837f1169025622f8461178500c67108031012a0082018c0311db2026c010814f1ae61c240538c4716de153477480d3048a34ac11c84d919d5026e010829f014e311c5b785e30bd22c3c129809b0612046204dc057093100c60108031012b2dbc11a403180621ee408c8021053e04a4043809501363b0c77e41298252053e14f85170a462de2094cc471b0e053a08cc021053e10cc13b84390722029c6238b6f158e17a41d88239161e30dc0978d1d16762f6a018c70900420a7c2198439084202841208f3b056a2ccc01881190a52361c094814f8bda08e2094c3d3079e32ec2038d5482330a7c0538c4716de178c2f48cdf00ae062424c411185860cca069cd87047103060e7821c80af14bc28e8462806b3ce400740319a36034c1208277006900860108d1b006209dc050870904823cec02b81f50181043e6948a78818310d408d82510351015e0188021048210e438482770232015c01ac055006a2e8c6a0405780621c2401082410232028468d827718ba00c40108d1b03ea10e401080a9086a02842108057072e10240d685290d0a29e46d2805d816e26ea02bc435004200c412080a10e123cec02b80390096014c02e82df02322ccc21081dd03220e7c060815f0442043c1e785f30922388455c8a4913a20b2400d8b950251043e08785f309463512087c3d3080e3554294852f0a3a157c23184d30969030605080c1079e0f2c11c810f0a5e0adc6bd40c180a6346c050842101820ec466082390bde118c0fc852f056e3434194836c8183358466a405d9a360284210843907e601741e540578042346c01880a100ae10d438482411e76046c128827703ea06a202bc031004236ac21c87090232015c01ac2411a360284210827700aa35945d1833f1b4206c4294852f0a3a118c16683930069015e01887090042090408c843501423cec060805681ab2e8c0d440c19a36028413b813703d606946ba8f31079e0f4c1f48d7c80af00c43848021048204646d5843501423cec68d80c1079e0f2c2ee840700ae079c13b8d751c7a2ecc2d88d5c80af346c05084210872015a060c3e90c2610e421a8021014200c438482411e76346c21083d300bb101c02bc8a9006b0dac377836e80432d3421c802100ae10d40e480310e1200d404d8b330182035464e8095001e017409787d480bb32742d5862f00ba0b4c40e8c7680bb10d408d85ab04a22c9402e838d1602149c73c85108183015c01080310e1200d404a809b001e10d40e4811900aa012c02983cf07960e5c0608c9d0b66043c6c585f3094605f411c410f839e17bc71e40c1887210d40e4805700621c2401a80950136003c02a83cb072e0f3c08c80a900422ccc0438277068203041c8838d021e1c2404a809b001e015413b8d130bde06240d188270ac60c7c2be410f868221d47498ca880af008421c80310e1200d404a809b001e10d40e483f3059e015c592811b04a2035464e85ab00ba04bc3258c76816339843e28085996a1eaa02ec23900d601740a7881d1601015e02b8439006a02a41ea810d0222021c0e48b59010a0e0c1bd8c65117d021622186c10cb237b405c4057806a02a401083d5010e0d04654402180621c2401a809b086a0724599810d00ae0fa461e802080af00c40e480350e12025404d800f086a2ccc02b8055079e2fb4058405784ee00c40e480350222043438480950136003c042843516662c9408d824f021e04bc09b864b00ae0b3c1e780b18b8222c202bc43516662c9402b811b04fe09447168dab001e22bc03a805d05a6118c46f80b10dd6170429f819d0a01043e21c81fd0c2e183c11783cf00ae0b3c0288675071a22bc7338ac6810b36ac739852d0a36207479882d31e5e0f3a01ac1c900621c2421a8035021e0212089ceef0885043e5998d9517f5021601a80851d460d0413b811307fe10e40e480310e1210d408783d507e6110c35f864f01aa07b41c8831106560ca41e981fb09e606240d08e8b0af913ce689889683f717046dd82771d4638b40d48253174607f4029859b09e619d430382210f621c343eb41ed9d460d0453c410f886a0f2c1e685c101aa015445880af030e344a06acb25112d021621c803503f610d40e480310e1203540878277010a04640f68c4304a606240c38ba30686014c20483b1043a225a0f6c119021e032c0f68a0b16b331941c84a0b815229e46d280b717890c861c1830986f622fa0fdc439086a0724018870901aa00d413b8085023207ec1a080c107220e34184832107960e5c621882784a62e8c0258335099a135c71e432181aa09dc02a82cd174635046d08c7503610c2621c838d07220d0471682c318720c7c18483210a460f3c6c382150b8219d43d8870d18621f5a1a0c37b0f722d647108b7d118503067168ac71c5e3a4c14288270182344c2e08ba300aa0f3a0fdc1f91939021601a8b25112e10d40e4811b04a200c43848277193a07ec0d44035839200c43848435010a0d041f48035180200d4010c439071a22bc0108a0a98032ccc6ca8135146701d401b402188720e344578a9f03ba28cc28885650bfa186c30c8acd00422b4a288c55f0a22)) (q (ReplayFast.packedGroup 6 0x4fc22b8562816310e4010826d000e008c6dd811d174a045408c807d0252157c6018df9076e04442ba81af174601541e783d51b2e02c43e341118abe1614378852309560442094c11d052210d41368b6f0c76178c2f4815d046e31d42a68ba7026e1c2a08cc38d188a32ec25481190de2053c2c2407d8042008c6dd8df904da04745d2807d009605d406a407d804636ec010811d174a10e4136822b0522089408a81bd086a37e40038129188e38047118d750ac612842558cbb07a60f3c03e81f507aa0dd4184412984da089425483b70252178c45f854d09b2118a0d5c79510de3ac4482407d866630e40be402f893e0b2a015c7a507361c62011c02104da008c5ec84a10056087c5b782250ac6062443a402b804612845ec8007004209b421c802f0aee00ac2b18189035606bc03e8dd10522348a03ec02104da06ac0bc80b4805709b4149854d16f213643ea848108fa08dc62f810d005500be2af815d0aba0a4c37081890b2e348c4ee4023964a001c010802302ba01f41db8e01005e01d44c885111b3208dc1578575065606b460f83ce855f09b42c285230a4e0abc21a811b13b63cb40d482530b6a07f2017c007004600840ae802f02af15d405a402f80420a4421a811b01da07b400380230872144411b807d02ba055c2c28d23071a06245d18563026a12ac0d6802f066a0f54679870d038f02143e2407d8042001c011815d087210cc149863b0aa215345bc82370bc631d46d881370b0a06b403e811d0866109408d83c3182105762af8293038e08dc0c48da880470084136851102ba1b84011857509ee148c3858e01004209b4011829103da388c37c810e8e170a4c5bc415d804210e4288822b13ba22fc700826d086a0a440f6811b1c4603b40ae81310e1522fe149854d117e2de24eec26d0abe0e4421982930c7602cc6f480949323302c25586f08dc309b42af8293038e05d446943b78dc212a41db459784da157c1c88433052602cc0e38c370456165c6ba48d38312358a45fc63f02b50a361468b62821f043c4ee41c78abe337c0e348b59b0a09520f3c18504da079a458cb9b190600d2436c1511735211622186bd0cca33cc4228cb50eaa3b2c4234845919e21ac791878a905323f475d888a904f082c69d47a38e2a3b2c3d14085810a1f42412c3e10f991f5623d8b1c89470b3425183ce8f6f0ff45e4411997b604623d8cbd3183a2c4239ec1150b1e1cf232ec4430cba02e239fc3970be51cf670883d28e67234c79188728b23164439e411982321572326c3970b69164639f8b350e65146e21a80e917461642184c4430d761af43838b0311b6146c64783088a3733cc4358cb510890fa647e851b1d620fa22c8c0c50b1e0f2203dcba300f5146e39e87911d0223f21f4c86d11fa3a04412415d82fa31240ae402382ea008c0d6415b826605f2018c35d0811001e010826d0bb214440188185045a0a3c1188227086a163c003861307d22d3c5cd815b0997046c2a98c3e87d30454799400784da0614113822d051e163c21a8231000e132c08a83e91e66193470181e79672079c0d544cb886a0a3c5cd8b3f02350fa608a87b10795001e1368185045a0a3c2c784350bb21f5408a8f33079617746a68b2719ce146c0d58007027d00c601883e90a220084116823100ea03646cb87b70f963c4a018c031197e0084136822d0462132c2c88ea70a4e3aac1ff83fd1a3e169c30b83c90312118c255857c8b2300c437684db88720c8469744cb8ba620a20f6c00d000e37e477e403189b6132c010864d09c208b413682270a22176421c81ed084a10d414885910afa00c42b184fd1b91164628b85231c0631d4296861d0b22102412a8187068500c62be85630062116428d44cb804208b426d8227087222c426a84cb0c2209b421a82910a5a209c1e648b1846208b413685d903da1bc41c685290afa158c22c8189035e06ac04f813e90eb374c0d744db804209b4148843911520e442ec855f184e0e4c118822d044e136c6fc8dbb1806045443a861106260f3a43ac43503da21d419a82cf174609542c78e110799136e0108291086a10e44548393072208b41368227023603a40768035013e22c430884db09a22d7429683c8916310e4454839307220084118822d03da245c18a8c151c0a015c0d648af949e2a140b18a42915329e444bc38311b121d621a82b7057214b479883551dd63cec1e648298bba183c40e8628904f30a41e447d5964a056a3a3ccd90c46098c3a347b9982a06a23d8cc451ded1eae22d845f09d91e367788bde8e73012c59b46f18b061bc42b1470d932219d20adc28f04da2d3c5cd815b16522c9c5eb8b9c82b70a3c0c2815b169e002c3c646ef941225ac0798a2e8dd706a4303867c8c5f36e45f04607835e121c0d4458f8b2e0952296c3970b2e34ea28dcf311c2235d2288c11d004114060e68dd489e70c1c17d895289330cc40148336876310cc64b43698b0616042658c7486830ffc1b4402380462e9a194c4af09460cda18fc8df11b63164440430991f623fc62c888c85a70a046af427f85020a0c4144251996a1c42127c78518e21ce2122c4110ec507ee04f803483eb09e41ff83970c563b7c31641ed88be115c2ee81eb8b7a187205aca7913ba02d44a741e7805a2e920e4cacd0ace2b3a0d8c179035900860108e34806b) (q (ReplayFast.packedGroup 6 0xcd614485c4865b121c5ea430984c21402165c2791d310ae600388d4855f0c3c591425380962f82128c2651ad508de77d8236826704cc703423784ea07d465b83ff0c52147c65c8ee91ab1008601088bc842b104476e402186f600820fac275196e18aa0abc1fd0a0634220aac757170614341fc86b0804307d444d802102aa231472a88c282ab008444d8eb302ad00860fa889b0042055410a87db107e20f42148756842b103410a8237088210a4088421591de395c40741558042226c0fa81550fb61a8441e41558042226c0fa828302aa097c10a8eb3191a203211bc6c70caa1dca0aaceb302a908561f08e6c83eb22f401081f51136103410a87db1cae20fa10ac40d042a00840fa889b050608dc21484410d8e19540d48e150fbe30c46c7880c846f20440488ed318f108560fa889b042a00843b58411118a395c3fe421583ea226c010840d042a103411b87291cae1e0211bc40d163207ec40842158e6e20fc0fdc4290b7107d66e38e3483b700843f941af84ea16cc31441a984b61bea0d3c42916d506960cf81a51cfe1b1c32a8c3115e61fba0d2cc311009067e618881e82bb357c206881b04b6024467d8b7f0d320fe4357834b0a0631dc3c5415b8a8a22720abcc311181055661888ea826f0a04141882c8267328457f41319b5616c4231411191de204435088c4812b3594751407b82ce290a01ac0290585008e16684d10bba12d200ac49d0029001e01080070046025401a807b022214a47818099051e061413681d1015a09542a1823680f700840118035012a0a3c0c2800704da10d408e807b015204540f3852317c604c463a854f099a0b34762858302a608541ba8237079e276c1ea8ec9167504c65b18d41046d01ee1478b4f09962e6a01ac0950042008c0c2800704da04c47818df5006a01ec6108d5b086a0d441af8dc8826300841368023045608940c2828f0872163c04a8435023a04c405581e70a4e145c1a18d66826309b45a78b9b02de05b40ab8d0081af346c05086ea812b0084003802309b6035c088826d051e00c409883750872025410f811d1b2e1e8c3e6413188720084003802309b6035c088809504da0a3c01881851be2027c45a4095822a10d4376828f030a09b411b8d2313b6350428e852f0352015c29980951ab63bac1cc83d3059a0fca088c28f169e2e6c2568c3f1615035e26d802100460614003826d165608946fa822b00f609b40c2828f0b1e1bb421a811d022a356c6f585b7012a311c1e983cd165e0b3418b831108c638ec44b8c270a7e2b4c56a8acd0bfe20a204ac3d11d8a3254258407b845609b40c28df516560a3c5a78b9b116212b40b68deb11a6118a018c1851b72061431787b8804700c40118007004201ec601826d052210d43768b25023608dc0768b1117a63cb43d88d9d182a043c297834f06ba094c204864d03f9021621c83f311722a0a03dc0210522008c08e81ed00f636ec08a80d71b1901ee21a811b122e03b40fd40318046021401880358a523762018c023004209b41488225086a07b408e822b010a00d46dd8897022a001c04a858f00f629e41a7803080f701ec12a80550e7902563768095112e157c29e81111c7602a41298ba3009601540298e2107d204c40d28a79072a2a0a098c15f14f204c40cf835106be05f420484d30a5904c622186bf0c9e0b7c541831d1af60f4c2e08609022626ec0098a89150e11ac5334035886a046c0768035013e04c403682b901b200da04ac63b012a18f2042c02104da08940118007087210d4148822b02660214294857d0b02136426781770a5a2c540d640858872001c1c9809b010904ce136822b052207b411281330abe0edc700852903b637746ba82550ac6061c2558cbd197504ce136829103da10d4112863b0bc617a431f8e11012a015c6ba8ddd0e16372c26c815a82230adc297813309be123a042c43907e601f645c8ac680bb23444828dad0f2d008e0aa8085022a136c0108291023a008c0038be30222300c09b8155010a00840038023023a136c08a8be30222087c1488c8904da01741ba81ed1b762e946cb8775086a1f141f0844300fa035c36089a71362196474b405d8b06160453c84cd18ea35040d1805d129d04461368291046e07b46dd8ba5022215f46428ba68223148c63381110352094c5d1805304390556010811d09b600841158225004632240038be309ca37942c18daf0a060dd43ba830907c2055421488eb10c211041318ce082ab24143cb8d7711a104a64388e9b0f2d021626d80210522047421a80231912001c592811b01da04a411b8155010a2f8460a8075026e043c196832b115e1dd43e283e100fa2742042c021000e008c04241379d5636bc6d885ab03d2133471e408585222c9411b8435023603b40aa89171b1636d46448cf3164a1f144128084825300841488435023603b459284db04da008c644800704562f8c2728de50b0636bc0948315065601b428d412986ea1394148843502362c9408e826d122e069c0d1817d0b1e2d1c5d783c907aa0c2208cc7750e3a1f5c3ec807d091504462f385ef104d02c639f83ce80fb1ea404782510e39008e003802104da008c6dd807d023a2e9409480b1094213ac6ef40b18042001c0118dbb00fa04a42af843904da047408a8ba518060464058821f022215d40d78ba70312) (ReplayFast.packedGroup 6 0x44620683d906f6109c21e86bf0c9e1984360867f0cb21af433286bb0d6a1a2c094811102321d343af81cd01ca171c1028c5b1c960eb414386ac82331b44791823d047e316c425411380ba008410f840d05720f641bd8427087a1afc32786610d8219fc32c84390252044411287a68223019405c879302d61d3205cc08f017d017620682b907b20dec213843d0d7e198435e8665004210e402e8227045a08c43d3806501fe03943af8f2310950176148840d05720f641bd8427087a1b0432c826d004210e402e85271d4e3aac1f783fd00ee02e40fb81f9035a2e9c50780870fa63a5c51a40b987b22114094405d881a0ae41ec837b084e10f435f86610d7a199435d868b00ba02e408881130ebe03941158d050231044e3688dad047a08fc62d889482230ae420683d906f6109c21e86bd0cca017410f80b981721e641eb874c817336b4399402b823a00aa018c5cd0d6d00ae1bd8111081a10a41ec843f0d761c1c215802b014a008401880b9091e15c438882310bea3c7c3ad40b9881a10a41ec843f0d821964112872b19da1c4a018c40d08520f6421f86bb0e0e10ac65587eb07b210a40478cab044a27344e88c19122a01943cf402b86f6044421483d9081a10ec35d8707085600c401580b90ea60614136828d044e044c29f86310ef9044e5a78ec503ce054c40e40b988520f64206843b0d82196435e86af0cca1aec35a8707011e1b44083823d019a033c31a86330a7e126c5a780a903ce02e4281806700c203cc1a583fb06760ea416386450d5500ae088802b08520f64206843b0d761c1c215811311123a044154113822200ac206819f081a104c10f88671d02208a018c37b022210a41ec840d08761aec383842b005600c40ae811302aa1d72089c429081a10ec35d870708561af41488169033622243ad8507045a044a0aec40d02ba05a44488e81105905764448e810e6900c6088802b05220574113803082272c0c214840d0e8e0de43a14031843e10a41ec840d08761aec383826d0226089401881a51b2e1c6a0d2c42903361d241bc879082bb0444015815d081a067e21483d908761aec383824e82bb10340b488f71d022102015c37b02220f640108439005601dc755842907b2103421d86bb0e0e10ac0ae8619150505761ec84390bea0fbc57085c3111501de1368eab0a4e089c10f822507de37cc06c8187141e1f2c032897b19b601dc0d6402b822210a41ec840d08761aec383842b005605743aa419b830a31a4318823d0a7e20d40e2850303cd057635d8707085605560aa822d02d2104c42441558d761c1c21586bd0cca1b440b4823d18d2224a015c26d0056061414681550a4631d42a781531d8905560c2826d03ce0822089c42907b2103421d86bd0cca1aec38386d102d208f463481aa8057089c214811107b2103421d86bd1606199435d87070226087c11285911b4600ac0328a8314f230644a7411388520f64206843b0d7a1aec38382270cca1b440b4823d18d223aa088c021057202943208e7f0d82196435e866505720dec0898155046204420aac4290bea276436e8cab0e59044e1bd82b9044a044605f86b300ca024c38b410991422e0c3f94095850a0a0443f4021804222f2011c065022500860118021012a0c82010c02300423264084811102aa066c61888e482ab04440038c311019044601181111b8e044408484390722001c29c815d023a024456781550a1622b20aec007023a1fe45d587f6822310e40848391000e02941db4109804602561d8802080470dec0848023012a067c0cd88e8812b04242068cee804704240038111012a008c0ae8281110d067e003881a804702540ed81110212001c0108439164a03bc05480ad0046067c048865a812b04440ed8109000e103473f86c70caa379c72b80951b1e1f8204ac095081a042472b80070349025620681091cae39fc36386551bce04440ed8007004202543ef41118212001c728811083b739ac084c37b0212069e08e889a8213001c0528109034e076c214835e83b710e4091840d08821b0432c822d046211aa0d3c0071036001c3fa822d0e56104c3f04109800e0294084843500420a6c6e683e908861af436086650cb2206c20681a7011e1b44083823f1d2e206419a87ea82a336b423e4109821204741e48150804709ec2118cc3045232742a9815317d21864011838d06e1054620684410d82196459281db0152346204ac27b164a02b405580ef086a0a6c38481cf02a202546b280c116662f5c01685ef196e07f20edc11d03b50f2621488a2821310e40918227043e04242148781079223b2084c4390246089410f8007014a103422081090d821964235c0d9012233b43e589a68213103422086bd0cca10e40918225043e089c59280a9000e1cac206810908d61e6c1f0808f00ca19720a6c5530299127e14a8b9e891f024439143958aa60e520a8c27b052a073c12a818b17ae108c0a981510f7e32dc04a8d650a3e15ba23ec10901261f92235c10901261f8a219c10901261f9a212c66b19490fe61c18d490985008601088bc82ab10340aa43e987c220620d3c72f034e1c8a1e9c6bb0e0e0c7a1e8c77f11d63b2c43143c99d9621921dbc35113990e5626685828043008408e8007014a0d444dd435f8e6226ea1aec08f01221c7a1a8c08f01221ca206bc27701ad))))) (q (q (q (ReplayFast.packedGroup 6 0xd2e7378110842b0dfc428415d944229cc1d38a8c82a31ca4631877e810b03942e383aa80a705440298085045a001c48040858222311c21b8b77010a047414f80a719be13fc116821f08b218fc1158be503de23644578214810b311c05384a9045a09ac2a6821f02ba178c7748515010a0c7e1c38d5082bb12a414f815c854f3be465680c0842b0e0c41284430d7a199410a83f90f3d09a63bc8cad1011014e029889a84cb02a477e42518f3a1ecc72787b482a30544029889b023a1de20cbcecd0ef50546088841100a6054446f8429032e39bc750889f1c5e32b420a87f30b860ae20cbc8df068a09a41ec82b910120604132828b085215942088caf011a1094331866904a21c1c34186331e1a065c24d858b0a8e11cc32186d70a1e35b4300835e84d30a2c2b2841116da10542a38549063e0ae42148411087e1af45818665020632b410a82690c42161c153431f88220a2c5b685490a8e10542e185c90852159465682a7114208b447542a78852104421f86bd16062db413488350ede18820a8c41111be3b1c46c402b8056216203bc49700ed014e41d805310b5044e20784110e9503061c1877a80a7014c0a886ed0221014e088811311b6014c1f08ed911b1014e0a881131cd6236c211827500ee14946e1859b0ac20f8461886f506ea170418f88df052e344c6498d4b11aa0dbc38480ef164a142402980c0850733e446f4215901e32bc3bf4151822639ac0a882b9084e001c141821482a30a0c0a888d5084e085646e840f04be23c45c5415182a209cc14180210842237412f8773198e3c2434b86990d3e140c2cd86810d723884221837511be202414f81810d1e072c12a8d4b06de021c0868c9082a338845be88dc8227044c0a883631041044e0a881110dda0a0c153838302a20d8c1a5837111aa109c1ec8cf5042a1b1c32a8cfb0226371c39043719d6621921a5c4290c6e096c3f04151854e05441a582a711ba099c3ee434b854e23741c1826705062e0415c880882a3054415c42a7854e0d2c42f88f706c73a84088434b82220d2c15084391e4e218a1a5cea111b90a9e1a582a7044620821a5c2a7050634442fe87731e12331c34b870706e2088c43242a7854e3acc46a80b9881e02e2153c82f0696097c2fe8cc7054e1a5c34c870716063c3c443837110550d2e1a583790502097c20785fd1d3e331c68b869708de1c1c41f842915fe396424d84f506c50de6140840f0bfa3a7c6638d170d2e1c1c46f837188de10a431a8e590a92151c1b1c5870d210d7e2c484290c6a1524348434b9d662354213828104be103c75b433b83222a1c63e8e24866b31f4628857c82cb2a140b2894e858f0b1c190c32109e6076a190c2f506020c0c4ab42cb92da38e4177895e858f2fdc4b542379a9e39920d2c9f31252279407b891a82d70694155407782d609d405382370aa201da147c18d16610a362d38b70849f1b942d1423f8a3214ac2f542379dca08da11ec2851c1900ee13a803a841b13542918584841317ac2df420587d60e2c5e5419999ae06620d4c1a905a9080e2a885d683cf0614147826d0c72149c1658eab03ce348c6f48d1f04122bf20edca9b158a0bf44b641af8476127c11c41a99a4206a20d5ce4518563bd20d4c4ab16a6070a0d2c4c11d49067e13b80d280ef311c03b85f6833702944d3418f88ee16920b5cefb014e311c2a885e50bd632e40d7415581a2215a018c3d908520a242e6803107ee1ef20a8c3d91db1044601588bc806310ac0728030821302343f44077814e15342aa8c47053e16342ca8eab04aa063c693815480bb109c776402b822200ac206802106f601dc02e88d5084e0f6421e86bd160605446e3810882a338d402ec02b004201dc02e815104de0474052837b08720edc05383910aea384c1b1415191aa109c1ec840d06f610f435e8b030cca04740a8872917061dfa0a8c22d02a10176010819b115601dc0b5802b1b8e0dec02e8442833704740b5c07702520f640108439014a0fbc0b4c35113a105762f8807f031e055669982b48253008446a407780ee226a083c0e5161101de15c83d9005610dc1bd843904da041c6238077197e2e141b18b8d072218a43068ac680ef3b3c62384a91b8e0ae41ec802108720fbc56383911d5601dc5de410785720f640158c471c3e311c2e0811d081a0ae41ec837b084e10f435f86610d82196435e8b030cca1aec3458437053e04a404786d1020e36b474b823d047e0f44101821f110904a615c83d9025208ac10f871301261d4a094c77f0efa323c3a14119895217c2015c02b0223008408888d482270a0c0d48e150fcd044620680b9884e0f645bd405d8d7a2c0c084402b913600ac02e409381ca341202ec11d0042017405280930e6208b41bd843901721e3c1ec8571022102e620684330cca1af477388e081271cc41bd811301261e3c1ec857102b9024e05c80931035044e1bd843902261e3c3cb83d90ae21e9c112875f0bea171c4ec4113881a10cc05cc6650d7a3b9c106405d86f6103415c842707b210f402e822d0d82196401084390172044611887a681730dec03280b90f15017602e840d05720f641bd8427087a1afc33086c10cb21af433286bb0d16044c0888119025205540aec22b0e390556368823d047e316c11587ae825308ac3eb411980ca03fc07280b90ebd) (ReplayFast.packedGroup 6 0x14c04e8f3f017210fa04ec09d018b014c049842911b21fb444d40c18d7a19941cd877881770a2c05d889b1bc21de205dc4110ef102e636386551bce226a050c05d13c1027675681108127237c02ec09d00ba1554029405d8022017202bc271025e33fc02b8d0080bb027442f809300ba027405080c104ce1f82050c0b904ee067c08880a1030a311c05385950c0e155a02ec09d00ba213a05cc053013b024c04e8dc701763acc6888c4711aa170405c822a8183371c46e40bb80ba226a04ec05d0872048c6e380c0812f021c04e809704ca02ea060c8db11ba35c42d040939c6a017602e80c1000e034c049822d0189034e0ef80c48127047402e80930182001c46a8427031a0d7c136811308821af44348b070e85031613680d3030a360c1088c46818303040088093031a047406280d70fc2342c3a140d78022217a062c01110c5024e21b809316ee0442049c43703ba01740c68293023a024c2ec8d110ab239ec5c280a711aa155c1ec861101ae09b40c280d3046203143038c7f0c5e3c2c6a38a0f02ca1a9206bcf1507b2109c06b4093823a024c15c811d1e2a1de2049c18d01260a1a02ec05d018333a4088405d831a014c08e828300ba0ae446a85d90127024c060838304e61df2060c79107c2323c38180c11c51024e1cd8b1b0cda1c1447a838316260fa474d405d80a60a0c2078437023a07040c683d91e2a0f5c02e86bb0d7e1a2c33087871a2239ec2e082a707f2041c39a82310125041e1498437023a344473d85c1170a041c0c48722854f1cec083888885070474029818d050623542ec82878f120e6c33286bd11ce0e0c73888ea850704740298f150f110626136818884e731ec6474189886e06220c6c11d031a176446a8f0b06dd06361a5855500a6311c2e0818d0efa16843bf418d8aaa014c62385c11e2a235415c8b6f11b6014c2d08885101e063441e426b84de07740c88c53024e27aa128c7250fe1090670d80c4831b098465781811bed026e04d818c84573864442421f871a1b5210dca5714a20bfc49e41fd909e03443b141fb85ba311a0fbc15b114507d62008833050e21da042c3dd010907be1ea832083cf39bc0f341c183ba014a0c7c2950381007e00f818e83a321a47278866838f21ac09387d08357214c46c418d891e1d420aeca4114f905461c1841103f504a62578b48821310ac57d8eb881af0a9c0a8877a81631e1472787888157110c21f838306f1026e047810880fb0f64479407b888a156a011ce45035630ac6038b1680230044088401d85da2ada008c011045e00440ee8053003a07441168439004601d4270838700862e1c2d481d31896048c139807d03fa0434087402383ba014c21c809b06fe235401183ed06dd008e04d824103ba014c1bf8273002200740e884e1070e2e1c1ca8023190e01ec21c87c915063b5c05a407d848209cc0e8807d015614842bf401d802208bc00e81dd00a6029c04d8273048202ac0088c470c2202c43e040ab853602ac05681bb1c6502c662382b51a6e086c0b2401d8022088c0ee805301360dfc46a801107b2007430d8a82803b0044750822d045e026c0ee805306fe235405883d90252090414d801d1b7a01ec0b281b903dd02c60c280d6803b026c05881dd00a614d41bf88d504820044117822d1d420f6400e8d53025201ec58880511c3e0572094c4271e5604a421f401d80220774029809b06fe2354058824104e608bc14d843903ca305c09e8c8717ae116c22b837b0c3a0fb40c687b7023600745fe8e4c831b0c442ad81c3187e0572094c6c70caa109c155825081630774029837f11aa004430c836e813700441168e3480f72a1403d894e80fb02ac0568d53045e04f2021c387072a145418f860a806f06340e2401180220e7c480401d878a0eac0e1401191aa00440ee80530722155408e8021043e0072011c29b0b0616140dd8d410a2900767108e6f1c760f4c1414011825210e440088a907220dd400880a90456388401187c0802300441c8811d03ba014c115829b161600747108a82803b037c592837507aa0ef462384430d7e19846828e3b038d00461c8826b083e004401b862b191608ac2d985ab0a32118c08a801d0086128c1668047866e12646de401d87220ae40088ce9023a0f5400e8a78806f107c6748439191614640fa803707e6010e04d807c806f0774029822b05362c2c076821f059a00dc0238d38806f0774029829b16160ecc1ab810e803b278421482a6802307740298391083e09ac1a2829b0872007401b839305be18ac64585b30b5614641ac836108c60ea424882cd1dfa00447108aa513c62ae402182c905621aaa023c6ff16ca070a01bc1dd00a60a6c00e8b0b0722107c13583b3069e2dd200ec43903ba014c1c982df015a0e4410f841f19d210d41a280371c42322c28c835906c204540fa8aa513a228d40588491059a007456d8ab9008e0aca058c4a316ba02c41e54037887207740298393083e09ac21a831d065618ac645834f06c237246ad81f903ee00da1d5c1bf16522c9c2558c128753062c371439183ba014c21c88d500420dfc091438d8db2143a1bfc29b0e1209046ad85351df90dee22d84570bf50de6208878486e309d46c0409381261c3a029c05310750626692818917b90dbe1ec8a8286c732b43f0435f8706217a029c05310b5)) (q (ReplayFast.packedGroup 6 0x90412a401d8312063400e819312c1056e0ad82f705d6288a108c1bf051e070a05dc091011a02ea073c19101cd07de0c88351011a1d920f7c1ef01f203d448441ef932603dc48341e786ba20e20f1c479025907864dc899701ea26a20efc35104a202343b041db90ce03443c241c7838e27f450382fb1409071e0e38a0d05c628020e3c2ef038d07264e789bf05ca271a0a3c147039215a42b58ae483af03dc18380f913d1075653d8da714d507465108a8301ea27ea0e6cbdf1839071e17289fe838b07140e38acb05c22a9a0e3c2eb05ca2a720e2cab3152a0bdc55e41c186a21fea0dac2771bfd06ae2718074834f31f4519419f86ee210a0cec42d07ce3c820abc27118da0a942cd8156832f28ec4c180f31429064e0c682eb12e506360c4801d06020ba44b1401d860a0c0c00e4189859638e418382f1155d054e0a988c883030c64379415182a22cf45408ebe82b728c451682e1144d054e4628545106d054659e815105f20b844b1415192ae0bb4549414795da2b9c2b68ad0802300440fb883281b70e6406d41338836051a093cbbb056a044e1e3805902232efc373410b950e3874542410987d60e14790410786fa195a075c45701d501ee5aa807a81cf1cc4046877681bb11fc242858481af0c9c5cb40d382de1bda003c0070f05031600388c68183001c40140bb800e1dc205cc0070f8502c6003885c815b02b4683874e815b001c0908758815734b4167833081431dac1bb8766813f047c010409d81a2213204cc2850215024e60981c480fb03dc510405d8aaa36ea029c007102900fe16381ef007e076c17c8aa0807f0c147244031800e2292015c00711c5008600388d68023056c41840078022008404c803f0852024c0158111000e32b46558cd307c2140c4308b870429001e00380210fc100ae050809900420d2c43140078142001c04e805d0042028404c805303ce0ae401580310a5201f4424405d800e028404c805303ce008402e809d10e5001e00380210142026402982b900ba1d3408880310a5201f43a0409d85720f6404e40998042014c01f84290132187c207809310ce027c0e88383015a1f8204cc03f08520084049809910ce214c3f083d90571027e427815110cd0266049803f0042014c08880a110d2027c15c80310131027e01f842900420d8a04cc099108d024e01080070e8900fe010805d10d50086010803f013e044405588dd01260f7c1cd866d0e0a33642818b871165024e01f809307b20ae42148007018902b673e84408157001c3bc40218142027c1378231007e02ac1ec82b9044e001c06c80ad0042107c315859b07360344333868906121fac13587ac815b0f6415c84390f920344135881281570284137809f046200fc00383d902222dd415c85030e560cec38a409f9c4200fa04ec053057209b44858cf6813314c403e403f812610a40568007007e38ec0498429087e1aec383809902221d54144842b196a2db415c853f0f121cac3c38263106a02c42818d79170e0cd405c87148133001c01f8e3b012610a421f86bd0cca0e6c0498429000e00fc71d809d0ec61e242ed82270f0d01f614a818504da2ce412a809f013207546ad886d001d00fe003811100fa00fc0558429057209a2055c0ab1e2a0424003875481573c54214800701561aec383842b0ea902ae00387631cde02aa01fc07d0852001c21c80ad1b8200fa056c4111d5e10fa01fc07d0852044400380ad048a39bc05586c10d7e196433f86510cc2193c01f40ad80fa10a4088843f0d821afc32c867f0ca2198432780a11cde00fe113800700a606d43c38785070600fc112871480fb044402e807d0cca1af422180a11cde2782050c0071c6901f61cd800700ba1e2a003c0070022216a003c053000e15940d38259036a024c21482851bce2bfc34b86990e0e2c0c639849b00fa103c6638d9109ea11bc2cf854a80fb01f446e40978536039c0a986df1b0a087203ec1111d5a001e0d3800700fa23642d788dc80fb001c0d3807d0022044402980a10bfa02b446c805302220a6c30f81a70852096457f8de70d2e1c1c639849b0d3a196434c86870a820e0c4408097039a172c75180cb03c6078423b8643049d028615080ad046901f600381a71bce1a7c35c88d5112e33d2003c1a700fa001c050805d11f2206c13388fe814301f40d3843500a60a6c05d800704b201740888421002210e413d80ad01420aac34b86990d3a1a7c34386590d72110c1ea881b1176223c14081cd012e3a8c065868f03c607840bf81930b36071c2c780bf184a139c204824300be1a1419c40bb834e017474980c1014230c203ec1a700ba01f405d40c180ba3b6448140bb80ba3b6447c40b980ea0194093893a815b2c9405680ef084210e413d80b90bc23cbc6628bed1dd606741cb85091d462d846bd836b0a56146479b8392817309ec14a8421193a31dc6198cb10a5603742dd81d71c1e2d8a04ec2591cbd014e41d8053013a02e405d83d9057238843bc88090736098411381810cc6315c44040bb8172027405d834b0126014c2148f3f018210fa05dc0930852014c05c80bb01560f6415c80c5901206ac3bc40bb8d761af438386650736065a05cc11d013b024c02980bb018a024c088828b0852014c04e83df1c42226c4598ead09c209641c38f3f0266237204ec0930852) (q (ReplayFast.packedGroup 6 0x89611289cf139205c44e04225844a26fc0c589c6844b066c0e389bc843f08242a682988437086c0cd8171154d086e56c818b154501f610d8c2900fa253a10ec21d035204744a2421d92920754530421b94e606744a74215842a25240ce8a68842b063c0d48946841b01445f04207808a07fc353420580060b020fbc20d007d014e02980ae83eb0fac72941ef8382229a083c25d020d046608c863c83d720740d641e794ca29b40ecc17114f5075e531819b14bd075617e88b283930bfc45941c785f622ca0e2c377116507061f188b2837b0e0445941b785f222ca0d9c2f7116506a618188b2834f0f6c459419f85e622ca0cec2f11165066e17788b283330bb4459419385d622ca0c7c2e91165063617388b283170b94459417185c622ca0b7c2e1116505b618388b282b70c144594159860222ca0a8c4bb1165052e25f88b281731cc405c41278626049a0a0c82f03e9031e1e180c681af11fc06b41338266008201dc03b0041048e0408e5a82431b2c010411f8de639a401f411d85ea22ca078cf1d0c59039e2e98b20818b22dc1d183a1143d02f650b88b7074a29c2033c0671165016e259805b147902ee0b68c1a8173039c40340b199620b62050c3dd01fd026e377809b01ea03e4496409b9412279c07b891e807f00fc19c88b28103106c010406980d222ca00ec337003a22ca029c4090102046a020c33302a222ca01ec121004100de718803d15d200dc578403d807a17fc3028ae0807b2bac3008ada806f180c56f402b87ce001c0f5402387fe39da003c0210242001c010841b0409001e04f800700421b2c0158c6b0046376c3fd8351176a144c28f80a50466138c15d8769006e184c79888d518c20f6c0e44037800e008436580230466138c30e800700421b2c1198037089e131a015c00700421b2c01b823309c600ac22785828057001c0108023176a144c28f8ddb0d9608cc271861d1e6200ac15d8e3f006a0e2c018c3291a9d00ae003802100462ed428f85130d9608cc271861d1e62027c06c80371e0231840e388b28047001c01086cb0466138c0af809f18d600dc30c80d9005605bc2be84c71e02149405e8b53014a008c3b481b3133226744cf8907007a266a015c00700421b2c2d3823309c600dc0158cb90af900ae2b28007004200dc307841b0c321b2c04f80d90b4e16b411984e302be31ac2fe845d096a10c467e8451014a0e2c15d80311de600ac0388005068610241e0804100a6025e1a8876d010702343ff4053933226744c9899f134a265417d84c88083029402081690ff5010607a81c1135626b435189ae8057187c2b28021083610c422e8701188231ac05284b5092203640af8041022a045c1e0814d08120d0c002808319360954312802b0ed2019c0298937043625544b9890f12ee25d41a4816280a7019c0528053127e25fc48c8911036e079a029cb5112b224344ad8351031900ae0158053012d00ae05281b31332268c4cf8995131e00ac4d0405381360c1c17e8a00808303640208053012e075c04dc92305f6247204bca0d12420bfc4ff4053814a019c029821b12f2243c49781ff0135014e07a893112561a8c49a4041814a03643b481b303de2672018c2d70012002c78c402b88e20102003c00708360284218802b0af2186c228402b81421494003811f044603642938037045231f401885831e0202f403a802b0ed21f2c10381590ce900ae05289f5132e27bc015891a806308a400380a10a4a149c08f80a50446036428f85130baa00dc2c18f01017a069c018844f0c3900c6050851f0a26175401b85a70c4a32e40c7818b012d00ae17f81b2800f02842938525044600ac08e80068057028429380530142088c28185250062100c06280b1050a00aa058c0910162066411480b8814331dc1138123006e15f430b8bb4800f001c06c80a50176269a003c0070161016611b8d2c806f008402c841b179600dc2b98615176900de1f58059033a31ac36586191bb6327406c8c0f006e1da40d9819a806f00dc1f586191bb62ed469a805902e100de30c83eb1bb62ed469a86cb193a036402c819d18d608a40fb81a9006e05446cf80f111aa029407280a10c2607141d3809b138902860cf80a101a2050450382e114010506175819281e3056c0ea403787d618645da8059033a07dc28f854f0aa6144c114841b0c5609341248ddb0d96327406c8c6b0ed221e410f8037037e050470b8214806f06f40a589e51a6603c421880371a6207620fbc619176a147c2898229083618ac124824b07d6376c69a86cb193a036402c819d18d607dc10e81510ed2087c0a084ad199a0a342b1414182fa05043e989e4843f21e407288d4843b1b1416d817d000605020fbc22903ed085646a81b31b3e03944c941f787d61ce402c819d0836186431582491b3e10c408d41d5946228941728a2a83270bdc4fe417180ea054202cc021089e15d463b8021071231ac1c58b4b0366106c316824902e216b415d85770326303c6228bbf085a016408d41b383ee1c9a0c9c1931cba07520b8c57501a731dc73a8bb5024500de1a184fd006d02d606981150169034e0b78075036605c424c80d2841b01bc03a80510661058e0b18ba1032a19cc36d845483270b1474881d480ab01545c8418d88ce13d410f8492818308342a7836881770d4405d80c08313) (ReplayFast.packedGroup 6 0x5840cc898282fb2b3455a819f12e105860c9828682232a7c54b8193155103ce0c58ab48163020431340138036004c058896512de064c4be40b18162056c0cc8aba81632b240cf8ab080370a3c00989871582067456e40138026261c05881d5003502c61358ace80370a3c56e4013838e006c0888b53155602c4009848d02c1004e5a98a5b02fa3a345dc8a3715de011433c867101220b7c1d780f306aa123450889d3149630ec009846508ae04b416c81dd0f4105f65a98a5b05322b5c0d48ac9069a05f457781cd189e23541d28a36839b127416f8409078228dc0ff80450cf61b3407985cf14222c1457140b181622aaa0e3cc231555044600d895912fa02c623f820516b5006e0338959003625d40ac896f0222261458289250b320a641a6817d15de02c416f8409078203d44994111803625d40ac896f02222bbc0dac17d095e0b6400182bc82fb0a641a6826e8223006c4ba815912de12dc6118299069a2d4c4a080b1073e0b7c246840902c20f0404e89328163235462783a51265006e6118091091a24e423683bb12660ee457783af05ba0b7c1cf84b706aa244c5a9801b1282058402286790ce204b40ee809d130a2f44058409d8bfe0cca048c2d705aa115c102407d864a3a12013c3d5034e01f4013809102222af404e821a82230f540cd81c7152a02760148071009a0f3c46a40918122259c0cd8980812306740b68abc804f01f4013816d15d5009e4c6807d00a20abc5ef80710672009c0e6809d040e302c2be832b1192024440b409d86da0b1c5df832b11b1009e19b807d07aa0abc0288bf1069203d404e83c100e2001416f803d004e020420482b3069e366a04eca39038e28a2013c335055e01f40288bf1069201c4013809d054206d40be8cc901d60b1c103409d8a060cd408880f5067608bc114826103fa02743a2878b0eaa0a14346409d813a034423a886a8693284c0e38a02867707043c388fd11f611d40f7433993aa071c4e14337834e235219ac07500ce263203ecbeb00f90a1e55f815b12d1084614a8210842b08541438ac68667161c024409b979e026a195c32b150d0cb60f38c29034905f65a98c0d02f90cae542856715110ca62508288863f0a3c116419780be37bc0ad8196845708ac5328a7b03aa25320aec15d063d0c860c78beb02390c7e0d687fe84ef2d9c15d8e85057a115c672801c823b047413b427385920aca10ec29906d61014159418f843a09cc10e818f12aa05bc4b0418f843a06640db8a90823b04740ac831e823b0c840c7811d15250c861908a9a85f30be40ec81c7157d07660c581d885f32a5c17c832783362aa2190c171155d0c7e13b819b038e2a3a18ec299163d0c4e44c837d113909de13b8a991522064c550427784ee2ab40c58ac484ef05bc0d98ab6804309dc010426d84da0082188cb41004106360c6802083eb07d40104237846e008210fc21f004109161228020861329bc010424984920082183ce410041016e02d8020805700ac01043059cc60082181cb4300410c065c4802085ff394c01040238046008217ece4300410426084802085f73c8401042038406008217ccdd700410bde681802085eb3b5401042f39e220082178cbc700410bbe74a802085db2d2c01042eb9d120082174ccfd00410b9e635802085cb2eb401042e3976e0082170cb4500410b7e216802085bb0f9c01042db87ca0082167c3eb00410b2e2178020859310c401042c78712008215cc38500410ace22880208563113401042ad88960082153c44900410a8620e802085331064010422b8456298c0e4894a845b08b4010422b82da08aa0e7c8af02ca009c63381cf06590826010829909ee0822149c447004101ee0108419094201ea147c44f00410a36010801d06ea0922145c56b15110a26278810d09d10a1e4a5819914d50a0e1208e9c84f735a432940bf80ce06f405f4277873229ba116c22d04ee375c0e48ada84ef05b40ea8aa8845b08b44bd42738352063c08e895084c713c40868b2c8463098c118403b853e00ea136cc6b000e0ab2134caa51572062c0bd8ada840f081c08e81c714ed081e530815914c9079e10381e6818b10dc20440bd818a02f2125ca3f102d08c61258a9e831b0634103c231033a075454b418d9c82375c0c68ab880931274103402f809200ba10ec21d1532254c0ce8a8e843b08740ea818d155908764af817112d504360bd826908fe137c26e827314c2087453a8bc104da11fc0bd84df04e608741348a7514c225241258365143203cc4f8847b08ae0db40868bcf05b109ce139817b09be01f45414273889e13644db41e783ce29aa137c3bf18c109b623f845908ae087453a8949031a29a473482d91d060ed2134c4d904d22362135c1b7130d09a626f81bc84cf160c02a804084cb096c713426384c605bc0cc895c84c725a40db8a968233046431d425b84ba096c39542618f120344434425995b6056c5634251843a2a9456381b712f500de5ad803705b1093e03380fe849b09046a14249844e09240ce819f15b5092e4b8818d156906162c68dfa80af06141388d4100ad09264b48ab5157e113c0b68ab8831309f40c4424587d633f20f3c94b031a298a0ebc1e703ae062c0e38a6a84830e2c0104237853610c46b7423192ba05c44b4422d930608ae0e3895c844f25ec4c1819b12d1)))) (q (q (ReplayFast.packedGroup 6 0xb9c04f87791136202442d82850ba1002604f803d0056002416d800507aa008c44d82850ef2019c12e8d5f11ba3aa445e8417163611d404c82a301962be442d8503010e166c40482711c8e0db42468d930341002601e88d51136027c0118e2700120b9c12d402b805600c400282c9013e00f417482fb11361de446f88bd11ba023c04c40379136235400488de8057001401582df05d209dc190800500560b7c174827705fa008c12885fd00a2315401b402b800a00ac734805317d6063a029c02b05920ba45b3402b85920014174805504ee1bcc08e402391b60664081802b00a6008c005800504ee0b2417440538046002c00280768057008c005800505be3acc182827703160164029807f00aa01d46068c5508ae08bc015407f800a2d6c5f78c2901350166011800b000a016203bc11f00b304740d5818e8013389c154825f0efd001e16482fe800b027c1208005000e0a3c0e68241000e0014147818d058e09045b34007800a0a3c163824100ea1e34003800900b215e40d8405984820b1c74282f880130904163878d048201d41638009035a15e403b400996be05e40e3400784820b1c3c68005051e00f40038c4d16be08940048059038d001e002828f007a0b1c120800700fe15dc02c8e85038d01fe01e828f000a001c12082c70f1a016403f857902d2057203fc2410afa01de15f81c680b3090416380751d0a016427182f880b3070447d881903de1a84465400784820b1c3c682b100b2001c5c98029001226d44dc8171136500261208075058e002202cc2c7048215d4176826d03820d440ae400784820b1c3c68075014e001c46a80590af20afc112826d03be099405c405982f615f2003c007048201d416483cb072e01642be810d01e1016612082c71d0a1e3403a8579044a002613681c104d10016158828f0012090437982c9058e0dcc0028c0d08ba0d0c20483c1004a0742004c241058e308c158828f05920b1c1208059024e2d746148bbb1cd212940048003164a01dc1df834308c218442f94077879a030c196405984820c7a02ac277007d009e013897880a7117c77f80e6808f39a40f340359852079a018cc47006a008c018803d043100d601a80a70ae615442a6829f188e00c401e82cb0aaa090408d8dbb008e118c774859300aa3b4413382ad1a56014a023c0a7053e311c04f85550596147c291827d00fe09541058188806300d41658555048200c416d80a7188e0a7c0fd8573008e087c24280410442085c601811a808f011c1658035004601dc62380a70ae6154401882db03f60a7c04f83d5007a15541208d3f0bee01640e9859305321024121831d1b8a010412b805f1a5602bc15a80df01fe197c332866111361a6c6ab80ad0fd6343c4464047859600d40118c47014e15442a6803105b60a7c294827118ea04642c98187008d0166165821f199e33242fc85f70dcd015612182c280630b2c12082b3006a0154053814f0aa215cc0184055988e0bcc12082ef006a332416582b305421554053829f0ae617e401880dd03da0cc401f8cdd16d2029404b81e0806b00d416584d7043e1394011803d0471011e165834302dd00d612085848047090400584e100463acc10182f7050600c66a786e91a59008e01882410016008c14b8cc5006a0bc41148217008d00d602a8031045200d202ac4e10016090401882c905d2008c662845700b1011e270800b04820b2408d8129008d00d6120800b0046138400382c9198a0acc01a8d4f08be177c17882230b7900d617281f6806309040058007006200d402a83050222102c15082df01ce03041418503016a00f404a40b580160904126830505be039c06081110542029414d8b0b037607840f880d8812b077c1a88095054a233202ac031006a01541bd84e10016090476883951a9e07f202ac4e10016090417880b50262353c732800b11aa09041418367049a053402a80bc829b02cc18780bc82631384003824108be154c060857b19920b2412240b589c2002c12083951a5900d601884e10016090408a80350fa60b2417480b505e2399402c814d03ed02d61bd82051da100d608a84e100160904088803516d2126419880dd05c900d6120800b004613841788ba9059a00d401f80b509060a0a05ac00b048202d41828007007a0a6c09882330b7a01b42308283037e32f40c3853a806b002c12082f109c20c1424480351cca286c0594131826207cc6e7403189c2002c120803103b207fc0ea801c840b1f4c0fe41ff85e21224120800b005207f6172827283b313840058241066207560ea84ab0499075627082410de100c6270824100621774378403189c2002c120837b1da20b24174803500620b0a0e3c1c7157107361ba8248838f07641938aa48317067c0c541c5807a226a0cfc03d113606640cecf251179066604f87788303027c0c0803d062622f478b877a83030df445e417d892a1314369804481e70a3c56640918592046a005c28f0c360b3c16e800b030203cc56689710392024454f40f381e6024403e40f3836e06cc4c1407d92ba056c554400b859e0a3c30d816105ba0a4c079819900fa00a422d8071180a002c0be810e833305845cc80f283030b740c0418b838a23120bec39d06a905be156840882230b7c16d82b281e703cc088816f03662afa079ca9f01e62b320b0c17d050e) (ReplayFast.packedGroup 6 0x12400d404d801213f42ad40498226009a00dc01b0519009e1648026808f037c0014045852e0242021c29d00ad00fe04080f08073002c75e4035810236da019c00911b100be004880a80530024441402785fe000a011c00911d100760fc8132803309ec07d40178eaa223443e8af71111005653f89f901ea2872002c00b0032001400b801d002a047200fceb3066d005e0058019000a005c00dc1d716ae000a00bc375000a00640058248800b00146278002800b001400d805117be005c08a810e800b027c00f822f0032008c7438e8f000601445f88c0b000a0e3c14c834516a60b7c1e08409069e0cac52181db13f227d44f6899702c627da011c01900160014011838e803f01d400dc0190016007c00d802385be0a641598003045a0f04617401b871e015200cc02300321eac00d838f001e1f0200dc00b17d6006a011cbeb003f002c002801a803305dc0af8beb0c2e1844001800b0bfa019c013898b1276161c00f892702e600d2009c0c30611000e00c80170026000c011828f03a1008e0128373007d00665f58002802f000c03a817b14f2004c54281b314cd004e0018013002b01d4157817b14e62a140c98a788027000c7428003005201c4027803900ea057c157828f057e0d141ad8013002a0e7c17582c1002e2b7455c8a5913a229245d0866f0d5200ba00bc005035a2a140cd824b033605444e58a53148a2b045d081630cde2b0c33b8ce317cd005615882a7000600a4038804f007201d40af8c05055e0a3c51088d5002a0d6c0d380e501c62ae452c89d117620e9c03c867915c219140298019141d00564f183a313bd004e06b800380060a3c0018a21002612dc0b08015002e25c40d9895d096e058400583f1091a0e7c1dc898d16a60b6433a894317a202744c54017944207240ad8a9f17722b5400b8bff15a5005e0ad81c9153e1234523816700160fc41cf8b53013a295200ac013096e05840018a2108ae00540e4815b153e30ec0cb4015896e058425784b30956117c4b88989128626340d9856b12ba00544c584690bfe05f40078b5f0ce9005622b845f001632c42da83f10576020418883530769004e4a7800300262b3400a83231bdd0056001823117722b545a98a5516b62a7c00b8a2100d237bc02287a10cf230b40ee867103c6291a009c013002a06dc533401580060c8c6c64013836e01f40098647032d004e0db807d0006002c51083f102c20b7c1dc83af06aa1234575824313ae29345a980150025000e001801b842a094400d802300662b340d48982806705b40ac897080470854128801b04b225ea00dce6905be0acc14c8b66802b297423981950029000e001822b000a28840d28b050066008c0d381c101ee23544c1822713160b7c0da8ccb08d2263430e83cd0036034c24a858711ea23ec06d850503ba1a42011c06712f5000e00182c50086079a001ca210046016c023800316b9008e55c8e69073e001401185fd12f6288403486110c2e2b8456f858716a6012452c4047800a38dc0f38023008e0b7c0d28611009a0f3202dc0f712d1013604f80c2808705cc0d2403f851e075a018c2b900b5003e032894f02be003c1648c03007a00fc08d82970062002c11c403182be00c201fc15f007e003c6018bd3021d00c60038074801f00c4014815f001e00fc03a86f700de36f419282b7038601342a7855700b6235402180bc80b70a64088404384223622018c03d02be00fc018836d04a608da018c15f007e2fcc00780310662010c0058239052a073a021cbf3001e057c01f80310662002c0278be1060610140218239052a084c08d404382be00fc0278be117e6003c018833100161b3c0dc80430d2a06bc0f98a8b14ce2a1453c89bb151a017424a85ff068d010e0af800b047500c601f8453006100fe15c80748063010c018803f038605142538295012500fe1298303080a00fc03a404380ea11ec3db803f865e0bfa018c54f0aae01ea007c077001e0c2c003400f80ee00fc0af803100b6003c02182b9053204441e2405b894a0c3417082e3067a2ecc5fc4031807e01dc15c8031061a0c5c10e4031806201da021c67505c2101418c82fe807f057c106807700e6003c01f805a80630ae401885830956010c378405b801e01dc17f805b1b6901ce03b8317001e01cc02d82fe80e72fbc6da403f85b60f1433a400f82be003c03b809b00e602ec0b2402d85921022007c15f00ee026c15c809905a2003c60a803e801f057c22b82d1005a19f425582b90016003c09d81390572160c09980ea801f057c32582e1067e101c01e823b047204d44ed820f0dfa003a016c67d05720b8c1808341005a025419f813f027a002c00781e51b1603241078291047102660af80770572026404d8463090e0b8c055831905b60f140b240ab8156025204cc2990131026e15c8299094a0c34240846301330cf4222864b060501de0af807500ee2d4c0b2407782be39a425282df00ee120404c407789de01dc276409997de2d4c6da407380a201ca04acbe1007d01fe0e0824e80ef002c174405d94f20a2c542405981a60c440c24053869a3204204402b84c60ca43734023894a0a22004c03d1136027c01580090062311c5dc85c1004615541ea85fd000a0fc45b783bd04fe1de415a825d00ba30140338a791e0a064c4b4400991be067c01e800906e2)) (q (ReplayFast.packedGroup 5 0x2c00a4011811e020a005c0111abe0192004c031000f000c01981c1037a2a0c1478a788003000c019800111360aac34e867f0d322c0c332825d004e237420b8b1b09162c343118d9110b6021c05b80cb0a0615b42cd8d3d0f8204940d64001800600cc44d802b005e0aac34d864f0cc21a6433286970d1609740138191020600dc2e080070dea182426084bd00120ae400587cf002e006407e810500c2018c0448043148e04ac337800101c2038c44685ed11a9010e09780d913e1005e3e7859b04ba040c06580d1019e03341308221025e010c4468a4717ea210409b812d0396080433782470286060c000400b800600cc44d82ab0d36193c01b85c1000e18242608009097a12e437a802f0cc21a64581866504ba105c2458b0d0c4614142ce80890116033400b80df01fe0184324400991360aac34c86651afe2c0c12e88cd082e2c340058622800f000c017889b05561a643328d7f0d3a19fc581825d004e040c1ee88d50bda001c4668009082e2c6c2458b0d0c4636441408857010e032c00580f90c0a04940ab400787aa001c0154037988e00ba005c0cb113600cc15586990cca35fc0138103001623343dd8221082e122c0978009010e0a040ab402b8006003c0178033038200ac011402f8006226c155869b0cc200bc023807e805f000c0818029006200da014c89b05561a643328d7f1179009e46e80331a16202200bc00f01960ad400b80a91bda194a011c003037a052c0798ada803f0c1c4b8401b851e2732007c5fd0007000c0e2400b8ff6141c130400580da245a001c09f0ef2236c04f80050016006c001825d045e22043e0823d0092003a001c003003e1b2442d401f8dda237200dc09f00061bb4002822310b61b2446e400b91b60674002c00b00463444002802905a6013a005c8df1d66344446a800500e2002c15a8a210152039457a887a80170014005805f020e22f2005c09f1a223acc69987d30146045462380a701660ac45b980c7018900166888eb300160bd40138067003d000e00d8003000a0484760885a8007002c046809710220bd47598d1100ce000c00fcd9f003e25ea002c053005e203c57b80050ff9014e0298d0b082e008c57c8d11050200a2029c6c311860016034800480370a1400d880915f2105c46e401b850a006c0a4808d1011006e090828500a61f7c6af808d1db6215434e805d0cb202fa00bc28f057200ac00d40098012005a038c009030100ae004802a80df0b241044069859207d2032c00902a50176164810880230024008405b85922cca02bc2c91a610156004853680a7002443340518012157a027c009119101266d588d48037) (q (ReplayFast.packedGroup 4 0x23541ee80070016017c01482b911360aac34d86610202028406880e5001200ec62382ef108e08fc01c810a8017000c00288d50016003444d8e2705561a6433286d1119e000c019889b05561a6434086970d6a001446a800d1c4e002c1ee80010dda206c0468f071dc221ac1fa83f7010a223c78d817f186a140c091859b044205ac3e8400d84ba226a005c00300020014003800b001a23541ee8033006a00ec0088103014a274406c801b134e0df40aa400d801e020415c80a7188e12a40fd804100b20d4c15b84f700ad002e0078001001202c401d8c47001601bc11a400b801e034c2c6803e8013001446a889b0006097471388de800b000c01980050382008c00480030066001403381c1037a007a004cbeb000b003c004800b022e045407680ef01d208d411c800104ea04cc18881e90906095427d80551812068c002400b85b6002c0d281030002007406c400b8206003418d817b179a002a006c00905b60004040803302060054012801301860b3418a802d05de01340a384f9001a337200ac2db0012002c18a80710d25002e007810305b600240008309079e0e5c00582391b3201142f781e10096004460a81ea8017002416d8021000205d4035806d00b6002c0f0801104f20352005c2db0012000408180a51c2e00d459280510282) (ReplayFast.packedGroup 0 0x1e809f0ef2000c0198001000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19122 : (runProg 6 (evenMask 217) (s19122,get4 s19122 0) p19122).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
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
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h12 h24 h28 h39 h42 h64 h72 h76 h79 h80 h88 h103 h106 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4621 u39 39) u42 42) u103 103) u106 106)
  have u81 := (R (R (R (R Z4622 u39 39) u42 42) u103 103) u106 106)
  have u33 := (R (R (R (R Z4623 u39 39) u42 42) u103 103) u106 106)
  have u97 := (R (R (R (R Z4624 u39 39) u42 42) u103 103) u106 106)
  have u13 := (R (R (R (R Z6489 u24 24) u64 64) u88 88) u128 128)
  have u77 := (R (R (R (R Z6490 u24 24) u64 64) u88 88) u128 128)
  have u61 := (R (R (R (R Z6491 u24 24) u64 64) u88 88) u128 128)
  have u125 := (R (R (R (R Z6492 u24 24) u64 64) u88 88) u128 128)
  have u92 := (R (R (R (R (R Z7642 u24 24) u28 28) u64 64) u88 88) u128 128)
  have good : Claims4 f s19122 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z5475,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R Z1382 u28 28),Z7251,(R Z1382 u28 28),(R Z1382 u28 28)⟩,(R u109 Z2315 109),Z3055⟩,⟨⟨(R u65 Z233 65),(R (R (R (R Z5680 u39 39) u42 42) u103 103) u106 106),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u29 Z1554 29),(R (R Z7671 u24 24) u88 88),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2552 113),Z3528⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),Z5861,(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,Z1835,(R Z2731 u125 125),Z3877⟩,⟨⟨(R u29 Z1044 29),Z6872,(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R u8 Z2049 8),(R (R Z2890 u88 88) u128 128),(R (R Z5171 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5513 u39 39) u103 103),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u92 Z1441 92),(R (R (R (R Z7342 u24 24) u64 64) u88 88) u128 128),(R u92 Z1441 92),(R u92 Z1441 92)⟩,(R u109 Z2364 109),(R (R Z3181 u61 61) u64 64)⟩,⟨⟨Z293,(R (R Z5730 u39 39) u103 103),Z293,Z293⟩,⟨Z1606,Z7748,Z1606,Z1606⟩,(R u113 Z2602 113),Z3619⟩,⟨⟨(R u80 (R u79 Z813 79) 80),Z6757,(R u80 (R u79 Z813 79) 80),(R u80 (R u79 Z813 79) 80)⟩,Z1857,Z2772,Z5089⟩,⟨⟨Z1128,Z6912,Z1128,Z1128⟩,Z2197,Z2959,Z5321⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5570 u42 42) u106 106),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u29 Z1470 29),(R (R Z7505 u24 24) u88 88),(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R (R Z2459 u16 16) u64 64),Z3317⟩,⟨⟨(R u65 Z440 65),(R (R Z5793 u39 39) u103 103),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1762 u97 97) u106 106),(R (R Z7790 u64 64) u128 128),(R (R Z1762 u97 97) u106 106),(R (R Z1762 u97 97) u106 106)⟩,Z2646,Z3761⟩,⟨⟨(R Z934 u81 81),Z6813,(R Z934 u81 81),(R Z934 u81 81)⟩,(R u109 Z1917 109),Z2789,Z5115⟩,⟨⟨(R Z1196 u88 88),Z6995,(R Z1196 u88 88),(R Z1196 u88 88)⟩,Z2230,Z2999,(R (R (R (R Z5390 u39 39) u42 42) u103 103) u106 106)⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),(R (R Z5629 u39 39) u103 103),(R u12 (R u8 Z146 8) 12),(R u12 (R u8 Z146 8) 12)⟩,⟨(R u29 Z1506 29),(R (R Z7644 u24 24) u88 88),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u113 Z2515 113),Z3434⟩,⟨⟨(R u12 Z515 12),(R (R Z5827 u39 39) u103 103),(R u12 Z515 12),(R u12 Z515 12)⟩,⟨Z1819,(R (R Z7832 u64 64) u128 128),Z1819,Z1819⟩,Z2671,Z3829⟩,⟨⟨Z992,Z6849,Z992,Z992⟩,Z1966,(R Z2838 u103 103),Z5139⟩,⟨⟨(R Z1328 u28 28),(R (R Z7151 u64 64) u128 128),(R Z1328 u28 28),(R Z1328 u28 28)⟩,(R u12 Z2261 12),Z3035,(R (R Z5436 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R (R Z5481 u39 39) u42 42) u103 103) u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u92 Z1388 92),Z7265,(R u92 Z1388 92),(R u92 Z1388 92)⟩,(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R Z3077 u28 28) u64 64)⟩,⟨⟨(R u8 Z249 8),(R (R Z5689 u42 42) u106 106),(R u8 Z249 8),(R u8 Z249 8)⟩,⟨(R u29 Z1566 29),(R (R (R (R Z7684 u24 24) u64 64) u88 88) u128 128),(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u113 Z2556 113),Z3566⟩,⟨⟨(R (R Z694 u13 13) u16 16),Z6715,(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,Z1845,Z2749,Z3881⟩,⟨⟨(R u93 Z1077 93),(R (R Z6880 u64 64) u128 128),(R u93 Z1077 93),(R u93 Z1077 93)⟩,Z2070,(R u49 Z2902 49),(R (R Z5176 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5524 u39 39) u103 103),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u92 Z1448 92),Z7360,(R u92 Z1448 92),(R u92 Z1448 92)⟩,(R u45 Z2385 45),(R (R Z3206 u125 125) u128 128)⟩,⟨⟨Z300,(R (R Z5736 u42 42) u106 106),Z300,Z300⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z7758 u64 64) u128 128),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,(R u113 Z2612 113),Z3642⟩,⟨⟨(R Z904 u17 17),(R (R Z6767 u24 24) u88 88),(R Z904 u17 17),(R Z904 u17 17)⟩,Z1861,Z2776,(R (R Z5094 u39 39) u103 103)⟩,⟨⟨(R Z1142 u88 88),(R (R Z6920 u24 24) u88 88),(R Z1142 u88 88),(R Z1142 u88 88)⟩,Z2211,Z2976,Z5354⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5596,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1484 93),(R (R Z7551 u64 64) u128 128),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u80 Z2470 80),Z3325⟩,⟨⟨(R Z455 u77 77),(R (R Z5798 u42 42) u106 106),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R Z1789 u33 33),Z7803,(R Z1789 u33 33),(R Z1789 u33 33)⟩,Z2652,Z3765⟩,⟨⟨(R Z962 u17 17),(R (R Z6821 u24 24) u88 88),(R Z962 u17 17),(R Z962 u17 17)⟩,Z1943,Z2805,Z5124⟩,⟨⟨Z1200,Z7003,Z1200,Z1200⟩,Z2236,Z3011,(R (R Z5397 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u12 Z161 12),(R (R Z5636 u42 42) u106 106),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u29 Z1510 29),(R (R Z7652 u24 24) u88 88),(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u49 Z2524 49),Z3455⟩,⟨⟨(R u79 Z551 79),(R (R Z5834 u39 39) u103 103),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1823,(R (R Z7841 u64 64) u128 128),Z1823,Z1823⟩,Z2675,Z3848⟩,⟨⟨(R (R Z1014 u24 24) u28 28),(R (R Z6855 u64 64) u128 128),(R (R Z1014 u24 24) u28 28),(R (R Z1014 u24 24) u28 28)⟩,Z1971,Z2843,(R (R Z5150 u42 42) u106 106)⟩,⟨⟨(R u92 Z1337 92),Z7182,(R u92 Z1337 92),(R u92 Z1337 92)⟩,Z2276,Z3042,Z5445⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5487 u39 39) u103 103),Z35,Z35⟩,⟨(R u92 Z1393 92),Z7278,(R u92 Z1393 92),(R u92 Z1393 92)⟩,(R u45 Z2333 45),(R u92 Z3087 92)⟩,⟨⟨(R u8 Z263 8),Z5703,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R u93 (R u79 Z1582 79) 93),Z7734,(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,Z2575,Z3591⟩,⟨⟨(R u80 Z712 80),Z6725,(R u80 Z712 80),(R u80 Z712 80)⟩,Z1849,Z2757,Z5076⟩,⟨⟨Z1095,(R (R Z6889 u24 24) u88 88),Z1095,Z1095⟩,(R (R Z2080 u72 72) u103 103),(R u113 Z2928 113),Z5187⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5534 u39 39) u103 103),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u92 Z1457 92),Z7371,(R u92 Z1457 92),(R u92 Z1457 92)⟩,(R u109 (R u79 Z2412 79) 109),(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u8 Z354 8),Z5757,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R (R Z1734 u33 33) u42 42),Z7771,(R (R Z1734 u33 33) u42 42),(R (R Z1734 u33 33) u42 42)⟩,(R u113 Z2616 113),Z3675⟩,⟨⟨Z921,Z6773,Z921,Z921⟩,Z1865,Z2780,Z5101⟩,⟨⟨Z1146,(R (R Z6931 u64 64) u128 128),Z1146,Z1146⟩,Z2218,Z2987,(R (R Z5365 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5609 u39 39) u103 103),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1490 93),Z7590,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R Z2482 u128 128),Z3335⟩,⟨⟨(R u12 Z471 12),Z5815,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1801,(R (R Z7814 u64 64) u128 128),Z1801,Z1801⟩,Z2662,Z3774⟩,⟨⟨Z979,Z6839,Z979,Z979⟩,Z1954,Z2818,Z5129⟩,⟨⟨(R u93 Z1286 93),(R (R Z7021 u64 64) u128 128),(R u93 Z1286 93),(R u93 Z1286 93)⟩,Z2240,Z3026,(R (R Z5402 u42 42) u106 106)⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z5651,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u93 Z1531 93),(R (R Z7658 u24 24) u88 88),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u49 Z2528 49),Z3489⟩,⟨⟨(R Z562 u76 76),(R (R Z5840 u42 42) u106 106),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1827,(R (R Z7852 u64 64) u128 128),Z1827,Z1827⟩,Z2679,Z3860⟩,⟨⟨(R u92 Z1024 92),(R (R Z6862 u64 64) u128 128),(R u92 Z1024 92),(R u92 Z1024 92)⟩,Z1975,(R (R Z2866 u24 24) u64 64),Z5160⟩,⟨⟨(R u92 Z1345 92),(R (R Z7230 u24 24) u88 88),(R u92 Z1345 92),(R u92 Z1345 92)⟩,(R (R Z2292 u76 76) u106 106),Z3046,Z5455⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z5491 u42 42) u106 106),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1402,(R (R Z7335 u24 24) u88 88),Z1402,Z1402⟩,(R u109 Z2357 109),(R u92 Z3094 92)⟩,⟨⟨Z283,(R (R Z5717 u39 39) u103 103),Z283,Z283⟩,⟨(R u93 Z1592 93),Z7741,(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u49 Z2579 49),Z3615⟩,⟨⟨(R u80 (R u79 Z758 79) 80),Z6742,(R u80 (R u79 Z758 79) 80),(R u80 (R u79 Z758 79) 80)⟩,Z1853,Z2768,Z5085⟩,⟨⟨(R Z1118 u24 24),Z6907,(R Z1118 u24 24),(R Z1118 u24 24)⟩,(R u109 Z2122 109),(R Z2942 u125 125),Z5192⟩⟩,⟨⟨⟨Z88,(R (R Z5552 u42 42) u106 106),Z88,Z88⟩,⟨(R u92 (R Z1464 u76 76) 92),Z7386,(R u92 (R Z1464 u76 76) 92),(R u92 (R Z1464 u76 76) 92)⟩,Z2435,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R (R Z5771 u42 42) u106 106),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1751,(R (R Z7781 u64 64) u128 128),Z1751,Z1751⟩,Z2633,Z3756⟩,⟨⟨(R Z930 u81 81),Z6801,(R Z930 u81 81),(R Z930 u81 81)⟩,Z1870,Z2784,(R (R Z5108 u42 42) u106 106)⟩,⟨⟨Z1186,(R (R Z6975 u24 24) u88 88),Z1186,Z1186⟩,Z2223,(R Z2995 u106 106),(R (R Z5382 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5623,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u29 Z1501 29),(R (R Z7617 u64 64) u128 128),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2507 113),Z3395⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R (R (R Z5819 u39 39) u42 42) u103 103) u106 106),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R (R Z1814 u97 97) u103 103),Z7821,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,Z2667,Z3811⟩,⟨⟨(R Z985 u81 81),Z6843,(R Z985 u81 81),(R Z985 u81 81)⟩,Z1962,Z2831,Z5133⟩,⟨⟨(R u93 Z1299 93),(R (R Z7036 u64 64) u128 128),(R u93 Z1299 93),(R u93 Z1299 93)⟩,(R u12 Z2249 12),Z3031,Z5417⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z5665 u42 42) u106 106),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1535 93),(R (R (R (R Z7666 u24 24) u64 64) u88 88) u128 128),(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u49 Z2532 49),Z3500⟩,⟨⟨(R u12 Z580 12),(R (R Z5849 u42 42) u106 106),(R u12 Z580 12),(R u12 Z580 12)⟩,Z1831,(R u113 Z2713 113),Z3868⟩,⟨⟨Z1031,Z6867,Z1031,Z1031⟩,Z2044,Z2878,(R (R (R (R Z5165 u39 39) u42 42) u103 103) u106 106)⟩,⟨⟨(R u92 Z1349 92),(R (R Z7234 u24 24) u88 88),(R u92 Z1349 92),(R u92 Z1349 92)⟩,(R u45 Z2303 45),Z3050,Z5462⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z5476,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1383 u28 28),Z7255,(R Z1383 u28 28),(R Z1383 u28 28)⟩,(R u109 Z2318 109),Z3060⟩,⟨⟨(R u65 Z239 65),(R (R Z5683 u39 39) u103 103),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u29 Z1555 29),(R (R (R (R Z7672 u24 24) u64 64) u88 88) u128 128),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2553 113),Z3531⟩,⟨⟨Z671,Z5870,Z671,Z671⟩,Z1836,Z2734,Z3878⟩,⟨⟨(R u29 Z1056 29),(R (R Z6873 u64 64) u128 128),(R u29 Z1056 29),(R u29 Z1056 29)⟩,(R u8 Z2050 8),(R (R Z2891 u88 88) u128 128),(R (R Z5173 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5514 u42 42) u106 106),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u92 Z1443 92),Z7353,(R u92 Z1443 92),(R u92 Z1443 92)⟩,(R u109 Z2365 109),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R Z295 u72 72),(R (R Z5731 u39 39) u103 103),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R (R (R Z1627 u16 16) u24 24) u28 28),Z7752,(R (R (R Z1627 u16 16) u24 24) u28 28),(R (R (R Z1627 u16 16) u24 24) u28 28)⟩,(R u113 Z2603 113),Z3620⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z6758,(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,Z1858,Z2773,Z5090⟩,⟨⟨Z1131,Z6913,Z1131,Z1131⟩,Z2198,(R Z2967 u42 42),(R (R Z5345 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5589,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u29 Z1473 29),(R (R (R (R Z7511 u24 24) u64 64) u88 88) u128 128),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R (R Z2460 u16 16) u64 64),Z3318⟩,⟨⟨(R u65 Z441 65),(R (R Z5794 u39 39) u103 103),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1763 u97 97) u106 106),(R (R Z7793 u64 64) u128 128),(R (R Z1763 u97 97) u106 106),(R (R Z1763 u97 97) u106 106)⟩,Z2649,Z3762⟩,⟨⟨Z953,(R (R Z6817 u64 64) u128 128),Z953,Z953⟩,(R (R Z1920 u97 97) u103 103),Z2792,(R (R Z5119 u39 39) u103 103)⟩,⟨⟨(R Z1197 u88 88),Z6999,(R Z1197 u88 88),(R Z1197 u88 88)⟩,Z2231,Z3005,(R (R Z5392 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),(R (R Z5630 u39 39) u103 103),(R u12 (R u8 Z152 8) 12),(R u12 (R u8 Z152 8) 12)⟩,⟨(R u29 Z1507 29),(R (R Z7645 u24 24) u88 88),(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3451⟩,⟨⟨(R u12 Z516 12),(R (R Z5831 u39 39) u103 103),(R u12 Z516 12),(R u12 Z516 12)⟩,⟨Z1820,Z7834,Z1820,Z1820⟩,Z2672,Z3830⟩,⟨⟨Z993,Z6850,Z993,Z993⟩,Z1967,(R Z2839 u103 103),(R (R Z5141 u42 42) u106 106)⟩,⟨⟨(R Z1330 u28 28),(R (R Z7157 u64 64) u128 128),(R Z1330 u28 28),(R Z1330 u28 28)⟩,(R u12 Z2262 12),Z3037,Z5440⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5484 u39 39) u103 103),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u92 Z1390 92),(R (R Z7271 u64 64) u128 128),(R u92 Z1390 92),(R u92 Z1390 92)⟩,Z2329,(R (R Z3078 u28 28) u64 64)⟩,⟨⟨(R u8 Z258 8),(R (R Z5690 u42 42) u106 106),(R u8 Z258 8),(R u8 Z258 8)⟩,⟨(R u29 Z1568 29),(R (R (R (R Z7686 u24 24) u64 64) u88 88) u128 128),(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u113 Z2557 113),Z3572⟩,⟨⟨(R (R Z695 u13 13) u16 16),(R (R Z6719 u24 24) u88 88),(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,Z1846,Z2750,Z3883⟩,⟨⟨(R u93 Z1082 93),(R (R Z6882 u64 64) u128 128),(R u93 Z1082 93),(R u93 Z1082 93)⟩,Z2073,(R u49 Z2908 49),(R (R Z5177 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5525 u42 42) u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u92 Z1450 92),Z7362,(R u92 Z1450 92),(R u92 Z1450 92)⟩,(R u45 Z2394 45),(R (R Z3207 u125 125) u128 128)⟩,⟨⟨(R u79 Z340 79),Z5740,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R (R Z7762 u64 64) u128 128),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64)⟩,(R u113 Z2613 113),Z3644⟩,⟨⟨(R Z906 u17 17),Z6769,(R Z906 u17 17),(R Z906 u17 17)⟩,Z1862,Z2777,(R (R Z5095 u42 42) u106 106)⟩,⟨⟨(R Z1143 u88 88),Z6922,(R Z1143 u88 88),(R Z1143 u88 88)⟩,Z2212,Z2979,(R (R Z5355 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5597,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1485 93),Z7552,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u80 Z2474 80),Z3326⟩,⟨⟨Z459,(R (R Z5799 u42 42) u106 106),Z459,Z459⟩,⟨(R (R Z1791 u33 33) u39 39),Z7806,(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,Z2659,Z3769⟩,⟨⟨Z968,(R (R Z6822 u24 24) u88 88),Z968,Z968⟩,Z1948,(R Z2810 u39 39),Z5125⟩,⟨⟨Z1254,(R (R Z7008 u64 64) u128 128),Z1254,Z1254⟩,Z2237,Z3012,(R (R Z5398 u42 42) u106 106)⟩⟩,⟨⟨⟨Z177,(R (R Z5637 u42 42) u106 106),Z177,Z177⟩,⟨(R u93 Z1527 93),(R (R Z7653 u24 24) u88 88),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u49 Z2525 49),Z3456⟩,⟨⟨(R u79 Z555 79),(R (R Z5835 u39 39) u103 103),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1824,(R (R Z7842 u64 64) u128 128),Z1824,Z1824⟩,Z2676,Z3854⟩,⟨⟨(R (R Z1015 u24 24) u28 28),Z6856,(R (R Z1015 u24 24) u28 28),(R (R Z1015 u24 24) u28 28)⟩,Z1972,Z2846,(R (R Z5157 u39 39) u103 103)⟩,⟨⟨Z1341,(R (R Z7203 u24 24) u88 88),Z1341,Z1341⟩,Z2285,Z3043,(R (R Z5447 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5488 u42 42) u106 106),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u92 Z1394 92),Z7281,(R u92 Z1394 92),(R u92 Z1394 92)⟩,(R u45 Z2337 45),(R u92 Z3088 92)⟩,⟨⟨Z267,Z5705,Z267,Z267⟩,⟨(R u93 Z1583 93),Z7735,(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u49 Z2576 49),Z3595⟩,⟨⟨(R Z722 u77 77),Z6726,(R Z722 u77 77),(R Z722 u77 77)⟩,Z1850,Z2762,(R (R Z5080 u39 39) u103 103)⟩,⟨⟨Z1101,Z6901,Z1101,Z1101⟩,(R (R Z2081 u72 72) u103 103),(R u113 Z2933 113),Z5189⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5541,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u92 (R Z1460 u76 76) 92),(R (R Z7376 u64 64) u128 128),(R u92 (R Z1460 u76 76) 92),(R u92 (R Z1460 u76 76) 92)⟩,(R u109 Z2420 109),(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u8 Z357 8),(R (R (R (R Z5761 u39 39) u42 42) u103 103) u106 106),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R Z1735 u33 33),Z7774,(R Z1735 u33 33),(R Z1735 u33 33)⟩,(R u113 Z2617 113),Z3679⟩,⟨⟨Z922,Z6774,Z922,Z922⟩,Z1867,Z2781,Z5102⟩,⟨⟨(R Z1147 u88 88),(R (R Z6972 u24 24) u88 88),(R Z1147 u88 88),(R Z1147 u88 88)⟩,Z2219,Z2990,Z5369⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5610 u42 42) u106 106),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1493 93),(R (R Z7604 u64 64) u128 128),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u49 Z2496 49),Z3337⟩,⟨⟨Z491,Z5816,Z491,Z491⟩,⟨Z1811,(R (R Z7816 u64 64) u128 128),Z1811,Z1811⟩,Z2664,Z3793⟩,⟨⟨Z980,Z6840,Z980,Z980⟩,Z1956,Z2820,(R (R Z5130 u39 39) u103 103)⟩,⟨⟨(R u93 Z1287 93),Z7022,(R u93 Z1287 93),(R u93 Z1287 93)⟩,Z2241,Z3028,Z5407⟩⟩,⟨⟨⟨(R Z191 u76 76),Z5652,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u93 Z1532 93),(R (R (R (R Z7659 u24 24) u64 64) u88 88) u128 128),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u49 Z2529 49),Z3491⟩,⟨⟨(R u12 Z567 12),(R (R Z5842 u42 42) u106 106),(R u12 Z567 12),(R u12 Z567 12)⟩,Z1828,Z2680,Z3861⟩,⟨⟨Z1025,Z6863,Z1025,Z1025⟩,Z1976,Z2867,Z5162⟩,⟨⟨(R u92 Z1346 92),(R (R Z7231 u24 24) u88 88),(R u92 Z1346 92),(R u92 Z1346 92)⟩,(R (R Z2294 u76 76) u106 106),Z3047,(R (R Z5456 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z5493 u42 42) u106 106),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1406,(R (R Z7336 u24 24) u88 88),Z1406,Z1406⟩,(R u109 Z2358 109),(R u92 Z3098 92)⟩,⟨⟨Z290,(R (R (R (R Z5725 u39 39) u42 42) u103 103) u106 106),Z290,Z290⟩,⟨(R u93 (R u79 Z1593 79) 93),Z7742,(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,(R u49 Z2586 49),Z3616⟩,⟨⟨(R u79 (R Z776 u77 77) 79),(R (R Z6752 u24 24) u88 88),(R u79 (R Z776 u77 77) 79),(R u79 (R Z776 u77 77) 79)⟩,Z1854,Z2769,Z5086⟩,⟨⟨(R Z1119 u24 24),Z6908,(R Z1119 u24 24),(R Z1119 u24 24)⟩,(R u109 Z2128 109),Z2946,Z5314⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R (R Z5559 u39 39) u42 42) u103 103) u106 106),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u92 (R Z1465 u76 76) 92),(R (R Z7387 u64 64) u128 128),(R u92 (R Z1465 u76 76) 92),(R u92 (R Z1465 u76 76) 92)⟩,(R Z2456 u64 64),(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u24 24),(R (R Z5773 u42 42) u106 106),(R (R (R u8 Z377 8) u16 16) u24 24),(R (R (R u8 Z377 8) u16 16) u24 24)⟩,⟨(R (R Z1759 u97 97) u106 106),Z7782,(R (R Z1759 u97 97) u106 106),(R (R Z1759 u97 97) u106 106)⟩,Z2634,Z3758⟩,⟨⟨(R Z931 u81 81),(R (R Z6805 u64 64) u128 128),(R Z931 u81 81),(R Z931 u81 81)⟩,(R u45 Z1880 45),Z2785,Z5111⟩,⟨⟨Z1190,(R (R (R (R Z6981 u24 24) u64 64) u88 88) u128 128),Z1190,Z1190⟩,Z2224,(R Z2996 u106 106),(R (R Z5383 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R (R Z5625 u39 39) u42 42) u103 103) u106 106),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u29 Z1502 29),Z7618,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u113 Z2508 113),Z3397⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R (R (R Z5820 u39 39) u42 42) u103 103) u106 106),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R Z1815 u97 97),(R (R Z7822 u64 64) u128 128),(R Z1815 u97 97),(R Z1815 u97 97)⟩,Z2668,Z3813⟩,⟨⟨(R Z986 u81 81),Z6844,(R Z986 u81 81),(R Z986 u81 81)⟩,Z1963,(R Z2834 u103 103),Z5135⟩,⟨⟨(R Z1304 u81 81),(R (R Z7110 u24 24) u88 88),(R Z1304 u81 81),(R Z1304 u81 81)⟩,(R u12 Z2251 12),Z3032,(R (R Z5423 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z5672 u39 39) u103 103),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1536 93),(R (R Z7667 u24 24) u88 88),(R u93 Z1536 93),(R u93 Z1536 93)⟩,(R u113 Z2549 113),Z3503⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),(R (R Z5850 u42 42) u106 106),(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,Z1832,(R u113 Z2714 113),Z3874⟩,⟨⟨(R u92 Z1035 92),(R (R Z6868 u64 64) u128 128),(R u92 Z1035 92),(R u92 Z1035 92)⟩,(R u8 Z2045 8),(R Z2887 u128 128),(R (R Z5168 u39 39) u103 103)⟩,⟨⟨Z1353,(R (R (R (R Z7237 u24 24) u64 64) u88 88) u128 128),Z1353,Z1353⟩,(R u45 Z2306 45),Z3051,Z5464⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z5478,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1384 u28 28),Z7258,(R Z1384 u28 28),(R Z1384 u28 28)⟩,(R u109 Z2319 109),Z3066⟩,⟨⟨(R Z244 u77 77),(R (R Z5685 u39 39) u103 103),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u29 Z1557 29),(R (R (R (R Z7677 u24 24) u64 64) u88 88) u128 128),(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u113 Z2554 113),Z3534⟩,⟨⟨(R (R Z692 u13 13) u16 16),Z5872,(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,Z1837,Z2736,Z3879⟩,⟨⟨(R u93 Z1070 93),Z6875,(R u93 Z1070 93),(R u93 Z1070 93)⟩,Z2067,(R (R Z2892 u88 88) u128 128),(R (R Z5174 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5518,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u92 Z1444 92),Z7354,(R u92 Z1444 92),(R u92 Z1444 92)⟩,(R Z2381 u106 106),Z3202⟩,⟨⟨(R Z297 u72 72),(R (R Z5733 u42 42) u106 106),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R Z7753 u64 64) u128 128),(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R (R Z1628 u24 24) u28 28) u64 64)⟩,(R u113 Z2604 113),Z3633⟩,⟨⟨Z883,Z6759,Z883,Z883⟩,Z1859,Z2774,Z5091⟩,⟨⟨Z1139,Z6915,Z1139,Z1139⟩,Z2199,(R Z2970 u42 42),Z5349⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z5590 u39 39) u103 103),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u29 Z1474 29),(R (R Z7538 u64 64) u128 128),(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R (R Z2461 u16 16) u64 64),Z3319⟩,⟨⟨(R u65 Z446 65),(R (R Z5795 u39 39) u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1765,Z7797,Z1765,Z1765⟩,Z2650,Z3763⟩,⟨⟨(R Z959 u17 17),(R (R Z6819 u24 24) u88 88),(R Z959 u17 17),(R Z959 u17 17)⟩,Z1924,Z2796,(R (R Z5120 u42 42) u106 106)⟩,⟨⟨(R Z1198 u88 88),Z7001,(R Z1198 u88 88),(R Z1198 u88 88)⟩,Z2232,Z3006,(R (R Z5394 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),(R (R Z5631 u39 39) u103 103),(R u12 (R u8 Z158 8) 12),(R u12 (R u8 Z158 8) 12)⟩,⟨(R u29 Z1508 29),(R (R Z7646 u24 24) u88 88),(R u29 Z1508 29),(R u29 Z1508 29)⟩,Z2522,Z3452⟩,⟨⟨(R u12 Z522 12),(R (R Z5832 u39 39) u103 103),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1821,(R (R Z7836 u64 64) u128 128),Z1821,Z1821⟩,Z2673,Z3842⟩,⟨⟨Z999,Z6851,Z999,Z999⟩,Z1968,Z2840,Z5148⟩,⟨⟨(R u92 Z1335 92),(R (R Z7176 u24 24) u88 88),(R u92 Z1335 92),(R u92 Z1335 92)⟩,Z2273,Z3038,Z5441⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5485 u39 39) u103 103),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u92 Z1391 92),Z7272,(R u92 Z1391 92),(R u92 Z1391 92)⟩,(R u45 Z2331 45),Z3081⟩,⟨⟨(R u8 Z261 8),(R (R Z5691 u42 42) u106 106),(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R u93 Z1580 93),(R (R (R (R Z7687 u24 24) u64 64) u88 88) u128 128),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u113 Z2558 113),Z3575⟩,⟨⟨(R u80 Z708 80),Z6721,(R u80 Z708 80),(R u80 Z708 80)⟩,Z1847,Z2754,Z3885⟩,⟨⟨(R u93 Z1083 93),(R (R Z6883 u64 64) u128 128),(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R (R Z2078 u72 72) u103 103),(R u113 Z2921 113),Z5180⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5530,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u92 Z1452 92),Z7364,(R u92 Z1452 92),(R u92 Z1452 92)⟩,(R u109 Z2409 109),(R (R Z3208 u125 125) u128 128)⟩,⟨⟨(R u79 Z343 79),Z5748,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),Z7769,(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64)⟩,(R u113 Z2614 113),Z3651⟩,⟨⟨(R Z907 u17 17),Z6771,(R Z907 u17 17),(R Z907 u17 17)⟩,Z1863,Z2778,Z5096⟩,⟨⟨(R Z1144 u88 88),Z6926,(R Z1144 u88 88),(R Z1144 u88 88)⟩,Z2214,Z2983,(R (R Z5356 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5600 u39 39) u103 103),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1486 93),(R (R Z7556 u64 64) u128 128),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u80 Z2476 80),Z3331⟩,⟨⟨(R u12 Z460 12),(R (R Z5800 u42 42) u106 106),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1799,(R (R Z7807 u64 64) u128 128),Z1799,Z1799⟩,Z2660,Z3771⟩,⟨⟨Z969,(R (R Z6823 u24 24) u88 88),Z969,Z969⟩,Z1951,Z2815,Z5126⟩,⟨⟨(R u29 Z1255 29),(R (R Z7015 u64 64) u128 128),(R u29 Z1255 29),(R u29 Z1255 29)⟩,Z2238,Z3018,(R (R Z5400 u42 42) u106 106)⟩⟩,⟨⟨⟨Z183,Z5647,Z183,Z183⟩,⟨(R u93 Z1528 93),(R (R Z7654 u24 24) u88 88),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u49 Z2526 49),Z3458⟩,⟨⟨(R u79 Z556 79),(R (R Z5836 u39 39) u103 103),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1825,(R (R Z7845 u64 64) u128 128),Z1825,Z1825⟩,Z2677,Z3855⟩,⟨⟨(R u92 Z1017 92),Z6857,(R u92 Z1017 92),(R u92 Z1017 92)⟩,Z1973,Z2852,(R (R Z5158 u42 42) u106 106)⟩,⟨⟨Z1343,(R (R Z7215 u24 24) u88 88),Z1343,Z1343⟩,(R (R Z2290 u76 76) u106 106),Z3044,Z5448⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z5489 u42 42) u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u92 Z1395 92),(R (R Z7282 u64 64) u128 128),(R u92 Z1395 92),(R u92 Z1395 92)⟩,(R u45 Z2338 45),Z3092⟩,⟨⟨Z281,Z5707,Z281,Z281⟩,⟨(R u93 Z1590 93),Z7739,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u49 Z2577 49),Z3613⟩,⟨⟨(R u80 (R u79 Z755 79) 80),(R (R Z6730 u64 64) u128 128),(R u80 (R u79 Z755 79) 80),(R u80 (R u79 Z755 79) 80)⟩,Z1851,Z2763,(R (R Z5081 u42 42) u106 106)⟩,⟨⟨Z1114,Z6904,Z1114,Z1114⟩,(R Z2082 u72 72),(R u113 Z2934 113),Z5190⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5543 u39 39) u103 103),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u92 (R Z1462 u76 76) 92),(R (R Z7382 u64 64) u128 128),(R u92 (R Z1462 u76 76) 92),(R u92 (R Z1462 u76 76) 92)⟩,(R u109 (R u79 Z2421 79) 109),(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u8 Z360 8),(R (R Z5764 u39 39) u103 103),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R (R Z1736 u33 33) u42 42),(R (R Z7775 u64 64) u128 128),(R (R Z1736 u33 33) u42 42),(R (R Z1736 u33 33) u42 42)⟩,Z2626,Z3716⟩,⟨⟨Z926,Z6777,Z926,Z926⟩,Z1868,Z2782,Z5103⟩,⟨⟨Z1148,(R (R Z6973 u24 24) u88 88),Z1148,Z1148⟩,Z2220,(R Z2993 u106 106),Z5371⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5617 u39 39) u103 103),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R Z7611 u64 64) u128 128),(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3339⟩,⟨⟨Z502,(R (R (R (R Z5817 u39 39) u42 42) u103 103) u106 106),Z502,Z502⟩,⟨(R (R Z1812 u97 97) u103 103),(R (R Z7817 u64 64) u128 128),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,Z2665,Z3794⟩,⟨⟨(R Z983 u81 81),Z6841,(R Z983 u81 81),(R Z983 u81 81)⟩,Z1957,Z2822,(R (R Z5131 u42 42) u106 106)⟩,⟨⟨(R u93 Z1292 93),Z7025,(R u93 Z1292 93),(R u93 Z1292 93)⟩,Z2242,Z3029,Z5411⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u76 76),(R (R Z5655 u39 39) u103 103),(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨(R u93 Z1533 93),(R (R Z7660 u24 24) u88 88),(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u49 Z2530 49),Z3493⟩,⟨⟨(R u12 Z569 12),(R (R Z5847 u42 42) u106 106),(R u12 Z569 12),(R u12 Z569 12)⟩,Z1829,(R u49 Z2682 49),Z3864⟩,⟨⟨(R u92 Z1029 92),Z6864,(R u92 Z1029 92),(R u92 Z1029 92)⟩,Z2030,Z2869,Z5163⟩,⟨⟨(R u92 Z1347 92),(R (R Z7232 u24 24) u88 88),(R u92 Z1347 92),(R u92 Z1347 92)⟩,(R u45 Z2297 45),Z3048,(R (R Z5457 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z5496,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1412,(R (R Z7339 u24 24) u88 88),Z1412,Z1412⟩,(R u109 Z2359 109),(R Z3099 u128 128)⟩,⟨⟨Z291,(R (R Z5728 u39 39) u103 103),Z291,Z291⟩,⟨(R u93 Z1594 93),Z7746,(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u49 Z2590 49),Z3617⟩,⟨⟨(R u80 (R u79 Z806 79) 80),Z6754,(R u80 (R u79 Z806 79) 80),(R u80 (R u79 Z806 79) 80)⟩,Z1855,Z2770,Z5087⟩,⟨⟨(R Z1121 u24 24),Z6910,(R Z1121 u24 24),(R Z1121 u24 24)⟩,(R (R Z2133 u97 97) u106 106),Z2947,Z5316⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5564 u39 39) u103 103),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u29 Z1468 29),Z7496,(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R Z2457 u16 16),(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u24 24),(R (R (R (R Z5789 u39 39) u42 42) u103 103) u106 106),(R (R (R u8 Z378 8) u16 16) u24 24),(R (R (R u8 Z378 8) u16 16) u24 24)⟩,⟨(R (R Z1760 u97 97) u106 106),Z7785,(R (R Z1760 u97 97) u106 106),(R (R Z1760 u97 97) u106 106)⟩,Z2639,Z3759⟩,⟨⟨(R Z932 u81 81),Z6811,(R Z932 u81 81),(R Z932 u81 81)⟩,(R u109 Z1905 109),Z2786,Z5112⟩,⟨⟨Z1193,Z6992,Z1193,Z1193⟩,Z2225,(R Z2997 u106 106),Z5387⟩⟩,⟨⟨⟨Z139,(R (R Z5627 u39 39) u103 103),Z139,Z139⟩,⟨(R u29 Z1503 29),(R (R Z7622 u64 64) u128 128),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u113 Z2511 113),Z3399⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R (R (R Z5821 u39 39) u42 42) u103 103) u106 106),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R (R Z1817 u97 97) u103 103),(R (R Z7826 u64 64) u128 128),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,Z2669,Z3821⟩,⟨⟨(R Z988 u81 81),(R (R Z6847 u64 64) u128 128),(R Z988 u81 81),(R Z988 u81 81)⟩,Z1964,(R Z2836 u103 103),Z5136⟩,⟨⟨Z1307,(R (R (R (R Z7117 u24 24) u64 64) u88 88) u128 128),Z1307,Z1307⟩,(R u12 Z2252 12),Z3033,(R (R Z5424 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z5673 u42 42) u106 106),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1552,(R (R Z7668 u24 24) u88 88),Z1552,Z1552⟩,(R u113 Z2550 113),Z3506⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),(R (R Z5851 u42 42) u106 106),(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,Z1833,(R u113 Z2719 113),Z3875⟩,⟨⟨(R Z1038 u88 88),Z6869,(R Z1038 u88 88),(R Z1038 u88 88)⟩,(R u8 Z2046 8),(R (R Z2888 u88 88) u128 128),(R (R Z5169 u39 39) u103 103)⟩,⟨⟨Z1358,Z7248,Z1358,Z1358⟩,(R u109 Z2313 109),Z3052,(R (R Z5473 u39 39) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z5480,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1385 u28 28),Z7259,(R Z1385 u28 28),(R Z1385 u28 28)⟩,(R u109 Z2322 109),(R (R Z3075 u28 28) u64 64)⟩,⟨⟨Z247,(R (R Z5686 u39 39) u103 103),Z247,Z247⟩,⟨(R u29 Z1564 29),(R (R (R (R Z7681 u24 24) u64 64) u88 88) u128 128),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2555 113),Z3564⟩,⟨⟨(R (R Z693 u13 13) u16 16),Z6714,(R (R Z693 u13 13) u16 16),(R (R Z693 u13 13) u16 16)⟩,Z1838,Z2748,Z3880⟩,⟨⟨(R u93 Z1076 93),(R (R Z6877 u64 64) u128 128),(R u93 Z1076 93),(R u93 Z1076 93)⟩,Z2068,(R u49 Z2895 49),(R (R Z5175 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5521,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u92 Z1446 92),Z7356,(R u92 Z1446 92),(R u92 Z1446 92)⟩,(R u45 Z2383 45),(R (R Z3205 u125 125) u128 128)⟩,⟨⟨(R Z299 u72 72),(R (R Z5735 u42 42) u106 106),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z7757,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,(R u113 Z2605 113),Z3639⟩,⟨⟨Z894,(R (R Z6763 u64 64) u128 128),Z894,Z894⟩,Z1860,Z2775,Z5092⟩,⟨⟨Z1140,(R (R Z6916 u64 64) u128 128),Z1140,Z1140⟩,Z2209,Z2973,Z5351⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5591 u42 42) u106 106),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R Z7545 u64 64) u128 128),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,(R u80 Z2468 80),Z3320⟩,⟨⟨(R u65 Z447 65),(R (R Z5797 u42 42) u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1788 u33 33) u39 39),(R (R Z7802 u64 64) u128 128),(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,Z2651,Z3764⟩,⟨⟨(R Z960 u17 17),(R (R Z6820 u24 24) u88 88),(R Z960 u17 17),(R Z960 u17 17)⟩,Z1937,Z2802,Z5123⟩,⟨⟨(R Z1199 u88 88),Z7002,(R Z1199 u88 88),(R Z1199 u88 88)⟩,Z2235,Z3009,(R (R Z5396 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),(R (R Z5634 u42 42) u106 106),(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,⟨(R u29 Z1509 29),(R (R (R (R Z7651 u24 24) u64 64) u88 88) u128 128),(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u49 Z2523 49),Z3454⟩,⟨⟨(R u79 Z550 79),(R (R Z5833 u39 39) u103 103),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1822,(R (R Z7839 u64 64) u128 128),Z1822,Z1822⟩,Z2674,Z3847⟩,⟨⟨Z1005,Z6854,Z1005,Z1005⟩,Z1969,Z2841,(R (R Z5149 u39 39) u103 103)⟩,⟨⟨(R u92 Z1336 92),Z7180,(R u92 Z1336 92),(R u92 Z1336 92)⟩,Z2274,Z3041,Z5442⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z5486 u39 39) u103 103),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u92 Z1392 92),(R (R Z7277 u64 64) u128 128),(R u92 Z1392 92),(R u92 Z1392 92)⟩,(R u45 Z2332 45),(R u92 Z3082 92)⟩,⟨⟨(R u8 Z262 8),(R (R Z5692 u42 42) u106 106),(R u8 Z262 8),(R u8 Z262 8)⟩,⟨(R u93 Z1581 93),Z7733,(R u93 Z1581 93),(R u93 Z1581 93)⟩,Z2574,Z3589⟩,⟨⟨(R u80 Z710 80),Z6724,(R u80 Z710 80),(R u80 Z710 80)⟩,Z1848,Z2755,Z5074⟩,⟨⟨(R Z1091 u81 81),Z6884,(R Z1091 u81 81),(R Z1091 u81 81)⟩,(R (R Z2079 u72 72) u103 103),(R u113 Z2927 113),Z5182⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5531,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u92 Z1454 92),Z7370,(R u92 Z1454 92),(R u92 Z1454 92)⟩,(R u109 Z2411 109),(R Z3209 u125 125)⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z5753 u39 39) u103 103),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u92 (R u80 Z1638 80) 92),Z7770,(R u92 (R u80 Z1638 80) 92),(R u92 (R u80 Z1638 80) 92)⟩,(R u113 Z2615 113),Z3672⟩,⟨⟨Z920,Z6772,Z920,Z920⟩,Z1864,Z2779,Z5099⟩,⟨⟨(R Z1145 u88 88),Z6930,(R Z1145 u88 88),(R Z1145 u88 88)⟩,Z2217,Z2985,Z5362⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5601 u42 42) u106 106),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1489 93),(R (R (R (R Z7577 u24 24) u64 64) u88 88) u128 128),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u80 Z2479 80),Z3333⟩,⟨⟨(R u12 Z470 12),(R (R Z5801 u42 42) u106 106),(R u12 Z470 12),(R u12 Z470 12)⟩,⟨Z1800,(R (R Z7811 u64 64) u128 128),Z1800,Z1800⟩,Z2661,Z3773⟩,⟨⟨Z972,(R (R (R (R Z6828 u24 24) u64 64) u88 88) u128 128),Z972,Z972⟩,Z1953,Z2817,Z5127⟩,⟨⟨(R u93 Z1281 93),Z7016,(R u93 Z1281 93),(R u93 Z1281 93)⟩,Z2239,Z3023,(R (R Z5401 u42 42) u106 106)⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),Z5650,(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨(R u93 Z1530 93),(R (R Z7655 u24 24) u88 88),(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u49 Z2527 49),Z3488⟩,⟨⟨(R u79 Z557 79),(R (R Z5837 u39 39) u103 103),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1826,(R (R Z7848 u64 64) u128 128),Z1826,Z1826⟩,Z2678,Z3857⟩,⟨⟨(R u92 Z1023 92),Z6858,(R u92 Z1023 92),(R u92 Z1023 92)⟩,Z1974,(R (R Z2865 u24 24) u64 64),Z5159⟩,⟨⟨(R u92 Z1344 92),(R (R Z7228 u24 24) u88 88),(R u92 Z1344 92),(R u92 Z1344 92)⟩,(R (R Z2291 u76 76) u106 106),Z3045,Z5451⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z5490 u42 42) u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u92 Z1396 92),(R (R Z7334 u24 24) u88 88),(R u92 Z1396 92),(R u92 Z1396 92)⟩,(R u45 Z2339 45),(R u92 Z3093 92)⟩,⟨⟨Z282,(R (R Z5710 u42 42) u106 106),Z282,Z282⟩,⟨(R u93 (R u79 Z1591 79) 93),(R (R Z7740 u64 64) u128 128),(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,(R u49 Z2578 49),Z3614⟩,⟨⟨(R u80 (R u79 Z756 79) 80),(R (R Z6736 u24 24) u88 88),(R u80 (R u79 Z756 79) 80),(R u80 (R u79 Z756 79) 80)⟩,Z1852,Z2764,Z5082⟩,⟨⟨(R Z1116 u24 24),(R (R Z6905 u24 24) u88 88),(R Z1116 u24 24),(R Z1116 u24 24)⟩,(R u109 Z2121 109),(R u113 Z2939 113),Z5191⟩⟩,⟨⟨⟨Z87,(R (R Z5551 u39 39) u103 103),Z87,Z87⟩,⟨(R u92 (R Z1463 u76 76) 92),Z7383,(R u92 (R Z1463 u76 76) 92),(R u92 (R Z1463 u76 76) 92)⟩,(R u109 (R u79 Z2424 79) 109),(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R u8 Z366 8),(R (R Z5767 u39 39) u103 103),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1750,Z7776,Z1750,Z1750⟩,Z2628,Z3722⟩,⟨⟨Z927,Z6799,Z927,Z927⟩,Z1869,Z2783,(R (R Z5107 u39 39) u103 103)⟩,⟨⟨Z1167,(R (R Z6974 u24 24) u88 88),Z1167,Z1167⟩,Z2222,Z2994,(R (R Z5375 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5618 u42 42) u106 106),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1500,Z7612,Z1500,Z1500⟩,(R u113 Z2506 113),Z3393⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R (R (R Z5818 u39 39) u42 42) u103 103) u106 106),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R (R Z1813 u97 97) u103 103),Z7818,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,Z2666,Z3810⟩,⟨⟨(R Z984 u81 81),Z6842,(R Z984 u81 81),(R Z984 u81 81)⟩,Z1960,Z2828,Z5132⟩,⟨⟨(R u93 Z1293 93),(R (R Z7026 u64 64) u128 128),(R u93 Z1293 93),(R u93 Z1293 93)⟩,Z2248,Z3030,Z5416⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u76 76),Z5662,(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨(R u93 Z1534 93),(R (R Z7661 u24 24) u88 88),(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u49 Z2531 49),Z3498⟩,⟨⟨(R u12 Z574 12),(R (R Z5848 u42 42) u106 106),(R u12 Z574 12),(R u12 Z574 12)⟩,Z1830,(R u113 Z2708 113),Z3866⟩,⟨⟨(R u92 Z1030 92),Z6865,(R u92 Z1030 92),(R u92 Z1030 92)⟩,(R u8 Z2043 8),Z2872,Z5164⟩,⟨⟨(R u92 Z1348 92),(R (R Z7233 u24 24) u88 88),(R u92 Z1348 92),(R u92 Z1348 92)⟩,(R u45 Z2298 45),Z3049,Z5460⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z5507,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u92 Z1440 92),(R (R Z7341 u24 24) u88 88),(R u92 Z1440 92),(R u92 Z1440 92)⟩,(R u109 Z2363 109),Z3158⟩,⟨⟨Z292,(R (R Z5729 u39 39) u103 103),Z292,Z292⟩,⟨(R u93 (R u79 Z1595 79) 93),(R (R Z7747 u64 64) u128 128),(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,(R u49 Z2591 49),Z3618⟩,⟨⟨(R u80 (R u79 Z807 79) 80),Z6756,(R u80 (R u79 Z807 79) 80),(R u80 (R u79 Z807 79) 80)⟩,Z1856,Z2771,Z5088⟩,⟨⟨Z1127,Z6911,Z1127,Z1127⟩,Z2189,Z2953,(R (R Z5320 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z5565 u39 39) u103 103),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u29 Z1469 29),(R (R Z7503 u24 24) u88 88),(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R (R Z2458 u16 16) u64 64),(R Z3263 u125 125)⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u24 24),(R (R Z5792 u39 39) u103 103),(R (R (R u8 Z379 8) u16 16) u24 24),(R (R (R u8 Z379 8) u16 16) u24 24)⟩,⟨(R Z1761 u97 97),(R (R Z7786 u64 64) u128 128),(R Z1761 u97 97),(R Z1761 u97 97)⟩,Z2645,Z3760⟩,⟨⟨(R Z933 u81 81),Z6812,(R Z933 u81 81),(R Z933 u81 81)⟩,(R u109 Z1906 109),Z2787,Z5113⟩,⟨⟨(R Z1195 u88 88),Z6994,(R Z1195 u88 88),(R Z1195 u88 88)⟩,Z2229,(R Z2998 u106 106),Z5389⟩⟩,⟨⟨⟨Z141,(R (R Z5628 u39 39) u103 103),Z141,Z141⟩,⟨(R u29 Z1504 29),(R (R Z7643 u24 24) u88 88),(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u113 Z2512 113),Z3433⟩,⟨⟨Z512,(R (R (R (R Z5822 u39 39) u42 42) u103 103) u106 106),Z512,Z512⟩,⟨Z1818,(R (R Z7831 u64 64) u128 128),Z1818,Z1818⟩,Z2670,Z3823⟩,⟨⟨Z989,Z6848,Z989,Z989⟩,Z1965,(R Z2837 u103 103),Z5137⟩,⟨⟨Z1327,(R (R Z7144 u64 64) u128 128),Z1327,Z1327⟩,(R u12 Z2260 12),Z3034,(R (R Z5435 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5679,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1553,(R (R Z7669 u24 24) u88 88),Z1553,Z1553⟩,(R u113 Z2551 113),Z3512⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),(R (R Z5852 u42 42) u106 106),(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,Z1834,(R u113 Z2720 113),Z3876⟩,⟨⟨Z1042,Z6870,Z1042,Z1042⟩,(R u8 Z2048 8),(R Z2889 u88 88),(R (R Z5170 u39 39) u103 103)⟩,⟨⟨Z1380,Z7250,Z1380,Z1380⟩,(R u109 Z2314 109),Z3054,(R (R Z5474 u42 42) u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19122 ok19122)
