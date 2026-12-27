import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s31657 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408225) (lf 57349) (lf 57349)) (node (lf 15503581351) (lf 8264961087021922041886) (lf 15503581351) (lf 15503581351)) (node (lf 14564253893) (lf 91269867372582) (lf 14564253893) (lf 14564253893)) (node (lf 7986798663) (lf 118759604551736) (lf 7986798663) (lf 7986798663))) (node (node (lf 1122439) (lf 1080949679992627228) (lf 1122439) (lf 1122439)) (node (lf 131403384971407) (lf 11677581358) (lf 131403384971407) (lf 131403384971407)) (node (lf 5839167571) (lf 1071986464089030764) (lf 5839167571) (lf 5839167571)) (node (lf 131407344877742) (lf 7305793448880598712356) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 79724123619464) (lf 954875276826345539) (lf 79724123619464) (lf 79724123619464)) (node (lf 135802505339063) (lf 131955086458956) (lf 135802505339063) (lf 135802505339063)) (node (lf 53332287348821) (lf 6051207674188580175886) (lf 53332287348821) (lf 53332287348821)) (lf 1693417238545760312)) (node (node (lf 1261056275651919880) (lf 1179726) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 12685058205) (lf 972862741193359374) (lf 12685058205) (lf 12685058205)) (node (lf 15101321375) (lf 9003074038853966594068) (lf 15101321375) (lf 15101321375)) (lf 3326247))) (node (node (node (lf 1335443) (lf 3309933) (lf 1335443) (lf 1335443)) (node (lf 15637717129) (lf 10603839518) (lf 15637717129) (lf 15637717129)) (node (lf 1663051) (lf 118757658394672) (lf 1663051) (lf 1663051)) (node (lf 16175145191) (lf 129755660517446) (lf 16175145191) (lf 16175145191))) (node (node (lf 42333143932933) (lf 878297596391964716) (lf 42333143932933) (lf 42333143932933)) (node (lf 1369155863667154988) (lf 7822338320538517733428) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 51132995510293) (lf 7969660047360073564168) (lf 51132995510293) (lf 51132995510293)) (node (lf 141303419363565) (lf 1153056755678101542) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 5704491029) (lf 14362894422) (lf 5704491029) (lf 5704491029)) (node (lf 3825655861) (lf 130852286586990) (lf 3825655861) (lf 3825655861)) (node (lf 761939) (lf 7969732108252646506510) (lf 761939) (lf 761939)) (lf 17248821441)) (node (node (lf 10478164998020038606860) (lf 7527046286976412385308) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12819292319) (lf 1044920335634071572) (lf 12819292319) (lf 12819292319)) (node (lf 140752589652184) (lf 6125057705276382412822) (lf 140752589652184) (lf 140752589652184)) (lf 3424567))) (node (node (node (lf 13221568645) (lf 3383707) (lf 13221568645) (lf 13221568645)) (node (lf 1417261) (lf 8855247897879028072492) (lf 1417261) (lf 1417261)) (node (lf 100344827939107644646129676) (lf 891820488761327684) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 62129722466349) (lf 129757942218856) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 95118293049477) (lf 819750800632234030) (lf 95118293049477) (lf 95118293049477)) (node (lf 93091568025198314593337380) (lf 918834384776822838) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8117540287063797563540) (lf 9127460872) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2007157) (lf 9076680890955053170744) (lf 2007157) (lf 2007157))) (node (node (lf 954862087519248516) (lf 783713206245113886) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 499755) (lf 1098963530357309448) (lf 499755) (lf 499755)) (node (lf 1827027) (lf 90169885884436) (lf 1827027) (lf 1827027)) (lf 3326217)) (node (node (lf 999903581552459918) (lf 7896071240443822080028) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 140750441906360) (lf 1269808) (lf 140750441906360) (lf 140750441906360)) (node (lf 1925315) (lf 108862657576996) (lf 1925315) (lf 1925315)) (lf 3293509))) (node (node (node (lf 4764917767) (lf 1335440) (lf 4764917767) (lf 4764917767)) (node (lf 846771849111306380) (lf 117659287601196) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 61028331806735) (lf 118757658394704) (lf 61028331806735) (lf 61028331806735)) (node (lf 15906676909) (lf 7305658340891777351716) (lf 15906676909) (lf 15906676909))) (node (node (lf 87420906365067) (lf 1080962877555081268) (lf 87420906365067) (lf 87420906365067)) (node (lf 9002857885867424759956) (lf 1080969471202017344) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804653084887) (lf 8781623031379431981064) (lf 135804653084887) (lf 135804653084887)) (node (lf 135805928128694) (lf 1062958370958999622) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 819742003734659206) (lf 963865987433283630) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1466539) (lf 1062934733606715404) (lf 1466539) (lf 1466539)) (node (lf 1843421) (lf 747678905225494548) (lf 1843421) (lf 1843421)) (lf 3522845)) (node (node (lf 15369347237) (lf 117658213859356) (lf 15369347237) (lf 15369347237)) (node (lf 14295867589) (lf 16509747227) (lf 14295867589) (lf 14295867589)) (node (lf 15638241477) (lf 135251071254566) (lf 15638241477) (lf 15638241477)) (lf 3195219)))) (node (node (node (node (lf 1106053) (lf 3514795) (lf 1106053) (lf 1106053)) (node (lf 100617059360903) (lf 7822284265248361283614) (lf 100617059360903) (lf 100617059360903)) (node (lf 14564253833) (lf 91269867634726) (lf 14564253833) (lf 14564253833)) (node (lf 16577798375) (lf 17181376568) (lf 16577798375) (lf 16577798375))) (node (node (lf 1187977) (lf 13087506460) (lf 1187977) (lf 1187977)) (node (lf 1071961176664260774) (lf 117659421818926) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16309199059) (lf 1108016360619688046) (lf 16309199059) (lf 16309199059)) (node (lf 62129856946225) (lf 9076680879959936892964) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1204243) (lf 13691543628) (lf 1204243) (lf 1204243)) (node (lf 100617327796375) (lf 16107044942) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510288983) (lf 101164599672846) (lf 6510288983) (lf 6510288983)) (lf 17248985309)) (node (node (lf 1269787) (lf 1080987065535823968) (lf 1269787) (lf 1269787)) (node (lf 1548445) (lf 1098963530759962638) (lf 1548445) (lf 1548445)) (node (lf 12986944728738600517712) (lf 10066722838) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3457327))) (node (node (node (lf 872488965) (lf 3408241) (lf 872488965) (lf 872488965)) (node (lf 127554490237064) (lf 8265105202209998159902) (lf 127554490237064) (lf 127554490237064)) (node (lf 15772262603) (lf 134150821412912) (lf 15772262603) (lf 15772262603)) (node (lf 1974505) (lf 14496235600) (lf 1974505) (lf 1974505))) (node (node (lf 86321394720907) (lf 918828892922937388) (lf 86321394720907) (lf 86321394720907)) (node (lf 12148170899) (lf 7896161325630509187124) (lf 12148170899) (lf 12148170899)) (node (lf 102762974726248130400632852) (lf 82472499068936) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507124990184) (lf 108857020432432) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 46732801187861) (lf 16107044931) (lf 46732801187861) (lf 46732801187861)) (node (lf 466999) (lf 10402988040) (lf 466999) (lf 466999)) (node (lf 778323) (lf 9076536752677232869390) (lf 778323) (lf 778323)) (lf 3187075)) (node (node (lf 990895282651873428) (lf 7084333436405832597532) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 11806208975238779568176) (lf 10067337238) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 843843) (lf 7305658333195195957270) (lf 843843) (lf 843843)) (lf 3473723))) (node (node (node (lf 11074183301) (lf 107213927612460) (lf 11074183301) (lf 11074183301)) (node (lf 24741897609229) (lf 100067101294636) (lf 24741897609229) (lf 24741897609229)) (node (lf 130306960629957) (lf 1062957274601717828) (lf 130306960629957) (lf 130306960629957)) (node (lf 13429734148749316948012) (lf 17181769832) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 6346382602072256233604) (lf 95668451000366) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 101716973740181) (lf 12214452278) (lf 101716973740181) (lf 101716973740181)) (node (lf 9003002018649834291348) (lf 130851011411976) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16443662517) (lf 1107986671322398776) (lf 16443662517) (lf 16443662517))) (node (node (lf 3691241495) (lf 10604380190) (lf 3691241495) (lf 3691241495)) (node (lf 516139) (lf 698139315498287116) (lf 516139) (lf 516139)) (node (lf 1728667) (lf 107762072190996) (lf 1728667) (lf 1728667)) (lf 3244301)) (node (node (lf 1351843) (lf 918820091125661724) (lf 1351843) (lf 1351843)) (node (lf 680003) (lf 13154607172) (lf 680003) (lf 680003)) (node (lf 8929278100447367282850) (lf 129753378816036) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3227975))) (node (node (node (lf 13355786375) (lf 774708756574732316) (lf 13355786375) (lf 13355786375)) (node (lf 1062952877763625100) (lf 819750794927980590) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 100948774286038799349235726) (lf 130852286480464) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 62129856929871) (lf 9002758795676143108132) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 96217938927759) (lf 13087703092) (lf 96217938927759) (lf 96217938927759)) (node (lf 1499191) (lf 116561118134336) (lf 1499191) (lf 1499191)) (node (lf 135804250415255) (lf 9395896332) (lf 135804250415255) (lf 135804250415255)) (node (lf 7986913385) (lf 1071975465952673872) (lf 7986913385) (lf 7986913385))) (node (node (lf 963870386419851398) (lf 12080775220) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1548349) (lf 140747891376140) (lf 1548349) (lf 1548349)) (node (lf 14832803997) (lf 81369229557780) (lf 14832803997) (lf 14832803997)) (lf 3473695)) (node (node (lf 99517413499013) (lf 7084324430306089467934) (lf 99517413499013) (lf 99517413499013)) (node (lf 15369543813) (lf 747687708499165220) (lf 15369543813) (lf 15369543813)) (node (lf 15906676901) (lf 13288128560) (lf 15906676901) (lf 15906676901)) (lf 3539285)))) (node (node (node (node (lf 1597573) (lf 3342691) (lf 1597573) (lf 1597573)) (node (lf 12416508069) (lf 105563719991326) (lf 12416508069) (lf 12416508069)) (node (lf 15637979273) (lf 1071947981182058534) (lf 15637979273) (lf 15637979273)) (node (lf 16040911047) (lf 127556503011396) (lf 16040911047) (lf 16040911047))) (node (node (lf 11476770955) (lf 864777994370547742) (lf 11476770955) (lf 11476770955)) (node (lf 8781505959233624260750) (lf 819754093462863924) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16309182611) (lf 78074452492296) (lf 16309182611) (lf 16309182611)) (node (lf 62129722695761) (lf 9002902910864219226148) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14161191059) (lf 131954482479182) (lf 14161191059) (lf 14161191059)) (node (lf 7010591510958326464662) (lf 131955623329876) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 729173) (lf 129751902421006) (lf 729173) (lf 729173)) (lf 16443613405)) (node (node (lf 1286299) (lf 7084261378811794538524) (lf 1286299) (lf 1286299)) (node (lf 4362592287) (lf 738675560972320788) (lf 4362592287) (lf 4362592287)) (node (lf 1585320401457315920) (lf 10066984982) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3211569))) (node (node (node (lf 2483134469) (lf 3252619) (lf 2483134469) (lf 2483134469)) (node (lf 3154485291) (lf 131951999451166) (lf 3154485291) (lf 3154485291)) (node (lf 1679437) (lf 101165472284728) (lf 1679437) (lf 1679437)) (node (lf 15906726091) (lf 16509747280) (lf 15906726091) (lf 15906726091))) (node (node (lf 112710479093899) (lf 954857689941966892) (lf 112710479093899) (lf 112710479093899)) (node (lf 16308920467) (lf 117659824472116) (lf 16308920467) (lf 16308920467)) (node (lf 119311307530389) (lf 7305586267904576503816) (lf 119311307530389) (lf 119311307530389)) (node (lf 7986896979) (lf 129749620490288) (lf 7986896979) (lf 7986896979))) (node (node (lf 99516339626117) (lf 783712106733486108) (lf 99516339626117) (lf 99516339626117)) (node (lf 532537) (lf 828747552714588168) (lf 532537) (lf 532537)) (node (lf 680011) (lf 972855590743834638) (lf 680011) (lf 680011)) (lf 3449251)) (node (node (lf 10551816850382935736334) (lf 7084360458003596869660) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1441187619047669808) (lf 882790749182656534) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1990885) (lf 891795194960723990) (lf 1990885) (lf 1990885)) (lf 3440961))) (node (node (node (lf 1006706695) (lf 112163273441356) (lf 1006706695) (lf 1006706695)) (node (lf 59926403915789) (lf 7822338316140471222316) (lf 59926403915789) (lf 59926403915789)) (node (lf 990904631520952460) (lf 140750642962500) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 15906726061) (lf 135255903092846) (lf 15906726061) (lf 15906726061))) (node (node (lf 7527046286980775231620) (lf 1080971124630487086) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 103916265447589) (lf 117659958689846) (lf 103916265447589) (lf 103916265447589)) (node (lf 65426915254295) (lf 7305658325498614562824) (lf 65426915254295) (lf 65426915254295)) (node (lf 1103514964915290292) (lf 9076770962947600744504) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 47832447049751) (lf 918828891647868972) (lf 47832447049751) (lf 47832447049751)) (node (lf 94905178124558540946620442) (lf 747682759690207244) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6510321749) (lf 127553281785876) (lf 6510321749) (lf 6510321749)) (lf 3408153)) (node (node (lf 1351717) (lf 954848888547295260) (lf 1351717) (lf 1351717)) (node (lf 1728707) (lf 655387) (lf 1728707) (lf 1728707)) (node (lf 7047258149) (lf 17181212708) (lf 7047258149) (lf 7047258149)) (lf 3457357))) (node (node (node (lf 11208417415) (lf 918823944650850332) (lf 11208417415) (lf 11208417415)) (node (lf 61026184060943) (lf 7527136368864564609070) (lf 61026184060943) (lf 61026184060943)) (node (lf 62128917192783) (lf 1062968269717995608) (lf 62128917192783) (lf 62128917192783)) (node (lf 110620845065368920025317422) (lf 891802890870849572) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 711647915559436422) (lf 13087719478) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 65424633159703) (lf 131954281152576) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804653068487) (lf 76971183046668) (lf 135804653068487) (lf 135804653068487)) (node (lf 7986815033) (lf 1099005860212703312) (lf 7986815033) (lf 7986815033))) (node (node (lf 5972877333) (lf 105562780581952) (lf 5972877333) (lf 5972877333)) (node (lf 4094074925) (lf 738675560569667598) (lf 4094074925) (lf 4094074925)) (node (lf 1826911) (lf 7969822183543728963604) (lf 1826911) (lf 1826911)) (lf 3195173)) (node (node (lf 1368103) (lf 7084333437505344225310) (lf 1368103) (lf 1368103)) (node (lf 47834057990151) (lf 891802896575283236) (lf 47834057990151) (lf 47834057990151)) (node (lf 1892455) (lf 15838576688) (lf 1892455) (lf 1892455)) (lf 3490135)))) (node (node (node (node (lf 1597575) (lf 3309929) (lf 1597575) (lf 1597575)) (node (lf 15637880999) (lf 112160789856286) (lf 15637880999) (lf 15637880999)) (node (lf 127556637982856) (lf 101165472088112) (lf 127556637982856) (lf 127556637982856)) (node (lf 15503777959) (lf 135253084520516) (lf 15503777959) (lf 15503777959))) (node (node (lf 7453250302387237781643) (lf 10940039198) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 62126769446957) (lf 7822284277342989189172) (lf 62126769446957) (lf 62126769446957)) (node (lf 46734814781461) (lf 6124985639985762959368) (lf 46734814781461) (lf 46734814781461)) (node (lf 13577312605488510992432) (lf 8781541983078813581350) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1220629) (lf 14228414548) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651826838) (lf 90170356359204) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101272279) (lf 738668407435853838) (lf 15101272279) (lf 15101272279)) (lf 140753327849660)) (node (node (lf 1286173) (lf 8264852999531353325596) (lf 1286173) (lf 1286173)) (node (lf 12953575607) (lf 882790749048438804) (lf 12953575607) (lf 12953575607)) (node (lf 1153045214564942040) (lf 130851950936086) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3391797))) (node (node (node (lf 4630814725) (lf 3539321) (lf 4630814725) (lf 4630814725)) (node (lf 15772000427) (lf 7822203208151649861676) (lf 15772000427) (lf 15772000427)) (node (lf 59928820162573) (lf 1098979474550980664) (lf 59928820162573) (lf 59928820162573)) (node (lf 15772246187) (lf 130856380121176) (lf 15772246187) (lf 15772246187))) (node (node (lf 112709673787525) (lf 1080971124496269356) (lf 112709673787525) (lf 112709673787525)) (node (lf 31339638464533) (lf 864791189248278582) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311307415701) (lf 9127198728) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577880275) (lf 1062977062656868400) (lf 16577880275) (lf 16577880275))) (node (node (lf 954848892909928580) (lf 954848892573876252) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12953526453) (lf 972862740790706184) (lf 12953526453) (lf 12953526453)) (node (lf 1827037) (lf 1153056754067488782) (lf 1827037) (lf 1827037)) (lf 3178761)) (node (node (lf 105014031999119) (lf 8264961085922410414108) (lf 105014031999119) (lf 105014031999119)) (node (lf 1153027620231151800) (lf 1071941933532561430) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990887) (lf 1153056754604359702) (lf 1990887) (lf 1990887)) (lf 3547567))) (node (node (node (lf 1543626759) (lf 116557896908867) (lf 1543626759) (lf 1543626759)) (node (lf 130303739125925) (lf 1080958476085739564) (lf 130303739125925) (lf 130303739125925)) (node (lf 1062970472097415308) (lf 1071965573368102982) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16175177933) (lf 17181884534) (lf 16175177933) (lf 16175177933))) (node (node (lf 43433863667727) (lf 819754091852234787) (lf 43433863667727) (lf 43433863667727)) (node (lf 134702591025301) (lf 7822338327135587500096) (lf 134702591025301) (lf 134702591025301)) (node (lf 65426780905495) (lf 140746615554056) (lf 65426780905495) (lf 65426780905495)) (node (lf 135805995245751) (lf 1071964470836330564) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 100615985488007) (lf 11543904300) (lf 100615985488007) (lf 100615985488007)) (node (lf 1548443) (lf 891797947766325260) (lf 1548443) (lf 1548443)) (node (lf 6241820701) (lf 17181081620) (lf 6241820701) (lf 6241820701)) (lf 3375389)) (node (node (lf 10773348927598900822020) (lf 8265096193911231774748) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 11953868503918561476612) (lf 14496522328) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 7852564517) (lf 11140726822) (lf 7852564517) (lf 7852564517)) (lf 3539279))) (node (node (node (lf 1122313) (lf 85767142006812) (lf 1122313) (lf 1122313)) (node (lf 61026049777679) (lf 8855355985369596788782) (lf 61026049777679) (lf 61026049777679)) (node (lf 1513271052884099148) (lf 1071984265065775208) (lf 1513271052884099148) (lf 1513271052884099148)) (node (lf 1080995317913796782) (lf 1098968476816900132) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 783713206178758790) (lf 12885450816) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 101717107957927) (lf 8855392030659290234956) (lf 101717107957927) (lf 101717107957927)) (node (lf 8191327264458147414166) (lf 1071933684510752780) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7852466233) (lf 1108016358136594512) (lf 7852466233) (lf 7852466233))) (node (node (lf 3825377289) (lf 954875280852942924) (lf 3825377289) (lf 3825377289)) (node (lf 12953559213) (lf 828747553117241358) (lf 12953559213) (lf 12953559213)) (node (lf 6376054863) (lf 8707754996888236507156) (lf 6376054863) (lf 6376054863)) (lf 3162407)) (node (node (lf 10847144912192639614982) (lf 8855220868584682405918) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15503909063) (lf 1071946881670430756) (lf 15503909063) (lf 15503909063)) (node (lf 7047274535) (lf 2097200) (lf 7047274535) (lf 7047274535)) (lf 3440987))))) (node (node (node (node (node (lf 90117) (lf 3440993) (lf 90117) (lf 90117)) (node (lf 12282290311) (lf 8855256897381701435422) (lf 12282290311) (lf 12282290311)) (node (lf 15637995717) (lf 828753601303609382) (lf 15637995717) (lf 15637995717)) (node (lf 7986798631) (lf 129754720993336) (lf 7986798631) (lf 7986798631))) (node (node (lf 9731907717) (lf 1080971123422527516) (lf 9731907717) (lf 9731907717)) (node (lf 105015105872015) (lf 8265096203806836424750) (lf 105015105872015) (lf 105015105872015)) (node (lf 7718215763) (lf 1099008061853302892) (lf 7718215763) (lf 7718215763)) (node (lf 1974385) (lf 7969876235535350530084) (lf 1974385) (lf 1974385))) (node (node (lf 9731948684) (lf 1008918477656555596) (lf 9731948684) (lf 9731948684)) (node (lf 101717107859607) (lf 14227767374) (lf 101717107859607) (lf 101717107859607)) (node (lf 5973401685) (lf 675618014800035854) (lf 5973401685) (lf 5973401685)) (lf 1007731)) (node (node (lf 1261056277933637652) (lf 1080980468466057300) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 1548469) (lf 1044920335231418382) (lf 1548469) (lf 1548469)) (node (lf 14967038111) (lf 9076870022348193775636) (lf 14967038111) (lf 14967038111)) (lf 3375405))) (node (node (node (lf 1597587) (lf 3342701) (lf 1597587) (lf 1597587)) (node (lf 15637880969) (lf 8265096195010743402526) (lf 15637880969) (lf 15637880969)) (node (lf 5302231115) (lf 127553751547952) (lf 5302231115) (lf 5302231115)) (node (lf 1908967) (lf 130855172161606) (lf 1908967) (lf 1908967))) (node (node (lf 42334217805837) (lf 810742501865848876) (lf 42334217805837) (lf 42334217805837)) (node (lf 1466419) (lf 8855355988668131672116) (lf 1466419) (lf 1466419)) (node (lf 64327135043605) (lf 8707529810309797806088) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303419363561) (lf 972878680487821360) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 3556941829) (lf 15033172035) (lf 3556941829) (lf 3556941829)) (node (lf 3825655861) (lf 698134917183275016) (lf 3825655861) (lf 3825655861)) (node (lf 761931) (lf 8560027918612425900046) (lf 761931) (lf 761931)) (lf 141303419248833)) (node (node (lf 85837127663780156267462668) (lf 774704903049543708) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12819226783) (lf 1062934734143586324) (lf 12819226783) (lf 12819226783)) (node (lf 843877) (lf 738672805482364950) (lf 843877) (lf 843877)) (lf 3522871))) (node (node (node (lf 10000375941) (lf 86871082819614) (lf 10000375941) (lf 10000375941)) (node (lf 26941055131685) (lf 98967589650476) (lf 26941055131685) (lf 26941055131685)) (node (lf 130305886871749) (lf 107762542051396) (lf 130305886871749) (lf 130305886871749)) (node (lf 13429734148749317144652) (lf 130857453863016) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 112710479093893) (lf 864786796906020910) (lf 112710479093893) (lf 112710479093893)) (node (lf 93091568025198314593337364) (lf 8265060179407863906358) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9003002018649834406036) (lf 118756383326216) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7852564533) (lf 7969885253729721565240) (lf 7852564533) (lf 7852564533))) (node (node (lf 1237015) (lf 819742003264143390) (lf 1237015) (lf 1237015)) (node (lf 499739) (lf 1107970729612066824) (lf 499739) (lf 499739)) (node (lf 1827019) (lf 91269397528596) (lf 1827019) (lf 1827019)) (lf 3522827)) (node (node (lf 8191210140077751713934) (lf 8265006121918684200988) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 565315) (lf 1007664) (lf 565315) (lf 565315)) (node (lf 1925283) (lf 11006509092) (lf 1925283) (lf 1925283)) (lf 3342661))) (node (node (node (lf 4765048839) (lf 1179715) (lf 4765048839) (lf 4765048839)) (node (lf 1062952877763674276) (lf 123156845821996) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 61029271330887) (lf 118755510911056) (lf 61029271330887) (lf 61029271330887)) (node (lf 15906480301) (lf 7969741127546529169444) (lf 15906480301) (lf 15906480301))) (node (node (lf 96216999387275) (lf 1080962874132160564) (lf 96216999387275) (lf 96216999387275)) (node (lf 9002839869819446395028) (lf 12885540928) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122610110881943) (lf 81373255860236) (lf 122610110881943) (lf 122610110881943)) (node (lf 1112522164304265398) (lf 1107994367903793222) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 963857191810515078) (lf 1080959577745129518) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1466523) (lf 1071941932861472780) (lf 1466523) (lf 1466523)) (node (lf 15101304989) (lf 8707610881700160389140) (lf 15101304989) (lf 15101304989)) (lf 3359007)) (node (node (lf 12148056197) (lf 123155772080156) (lf 12148056197) (lf 12148056197)) (node (lf 13758931077) (lf 16510050422) (lf 13758931077) (lf 13758931077)) (node (lf 15638241445) (lf 17181229094) (lf 15638241445) (lf 15638241445)) (lf 3391829)))) (node (node (node (node (lf 1138821) (lf 3539297) (lf 1138821) (lf 1138821)) (node (lf 127005875364007) (lf 7896071241543333707806) (lf 127005875364007) (lf 127005875364007)) (node (lf 15637995657) (lf 972868789379727398) (lf 15637995657) (lf 15637995657)) (node (lf 15638257863) (lf 108864805060676) (lf 15638257863) (lf 15638257863))) (node (node (lf 1006739467) (lf 878296495940796446) (lf 1006739467) (lf 1006739467)) (node (lf 1071952929991475342) (lf 123156980039726) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14295916691) (lf 140753461534830) (lf 14295916691) (lf 14295916691)) (node (lf 62129856913489) (lf 1153029267752779812) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1543675923) (lf 13690830915) (lf 1543675923) (lf 1543675923)) (node (lf 135801968418967) (lf 8855401042256591503444) (lf 135801968418967) (lf 135801968418967)) (node (lf 729175) (lf 9530114062) (lf 729175) (lf 729175)) (lf 17248985277)) (node (node (lf 237595) (lf 15033565280) (lf 237595) (lf 237595)) (node (lf 1564735) (lf 1107970730014720014) (lf 1564735) (lf 1564735)) (node (lf 12986944728738600517712) (lf 101165136543766) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3506479))) (node (node (node (lf 1409359877) (lf 3457393) (lf 1409359877) (lf 1409359877)) (node (lf 127555698213000) (lf 8855401012569777553438) (lf 127555698213000) (lf 127555698213000)) (node (lf 13758980235) (lf 135250333057072) (lf 13758980235) (lf 13758980235)) (node (lf 1925227) (lf 15570108496) (lf 1925227) (lf 1925227))) (node (node (lf 95117487743115) (lf 918841537910636588) (lf 95117487743115) (lf 95117487743115)) (node (lf 16308936883) (lf 8265096207105371308084) (lf 16308936883) (lf 16308936883)) (node (lf 102762974708232082422267924) (lf 6124994647185017716744) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 140753663541480) (lf 140750776483888) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 99516339626131) (lf 16107724912) (lf 99516339626131) (lf 99516339626131)) (node (lf 4362543157) (lf 738675560167014408) (lf 4362543157) (lf 4362543157)) (node (lf 778315) (lf 78070694674446) (lf 778315) (lf 778315)) (lf 3195139)) (node (node (lf 990895282651873420) (lf 8264925057125391384604) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 11806208975238779568176) (lf 738675561106538518) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 106994141370981130044981282) (lf 7305739397988488773654) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3350935))) (node (node (node (lf 13221666949) (lf 95668451541038) (lf 13221666949) (lf 13221666949)) (node (lf 26941055082509) (lf 7527136367765052981292) (lf 26941055082509) (lf 26941055082509)) (node (lf 130305886822541) (lf 1071964473856475204) (lf 130305886822541) (lf 130305886822541)) (node (lf 13429734148748914294828) (lf 130857722298476) (lf 13429734148748914294828) (lf 13429734148748914294828))) (node (node (lf 7526974222789667537028) (lf 107214061289518) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 134702591025331) (lf 8265096208204882935862) (lf 134702591025331) (lf 134702591025331)) (node (lf 1761367) (lf 135249057988616) (lf 1761367) (lf 1761367)) (node (lf 16443547861) (lf 140749837041720) (lf 16443547861) (lf 16443547861))) (node (node (lf 5838725143) (lf 783720902826508332) (lf 5838725143) (lf 5838725143)) (node (lf 516123) (lf 698140415009931276) (lf 516123) (lf 516123)) (node (lf 1663131) (lf 108861583835156) (lf 1663131) (lf 1663131)) (lf 3162383)) (node (node (lf 1368227) (lf 7822338307344378200092) (lf 1368227) (lf 1368227)) (node (lf 1614019) (lf 13154345028) (lf 1614019) (lf 1614019)) (node (lf 7315726437) (lf 130852890460196) (lf 7315726437) (lf 7315726437)) (lf 3293511))) (node (node (node (lf 10134610055) (lf 783715955829489692) (lf 10134610055) (lf 10134610055)) (node (lf 1433647) (lf 8264961095818015064110) (lf 1433647) (lf 1433647)) (node (lf 100949364644900102929465358) (lf 134150821412944) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129856897103) (lf 9076545771971115532324) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 96217938911371) (lf 864791194952532022) (lf 96217938911371) (lf 96217938911371)) (node (lf 31339772698647) (lf 8855401031261475225664) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804116164807) (lf 129751768203276) (lf 135804116164807) (lf 135804116164807)) (node (lf 7986913369) (lf 1108004263508508752) (lf 7986913369) (lf 7986913369))) (node (node (lf 7896026205551422750854) (lf 918834389206007862) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4362575925) (lf 698140415144149006) (lf 4362575925) (lf 4362575925)) (node (lf 1810637) (lf 972858889278455828) (lf 1810637) (lf 1810637)) (lf 3490079)) (node (node (lf 125906229502117) (lf 7527046288075924013086) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412670172895966150788) (lf 90170355744804) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443547845) (lf 655408) (lf 16443547845) (lf 16443547845)) (lf 3359063)))) (node (node (node (node (lf 1138823) (lf 3178857) (lf 1138823) (lf 1138823)) (node (lf 11208532105) (lf 918821190637289502) (lf 11208532105) (lf 11208532105)) (node (lf 15638143113) (lf 1098969578946330662) (lf 15638143113) (lf 15638143113)) (node (lf 16040911015) (lf 129755526299716) (lf 16040911015) (lf 16040911015))) (node (node (lf 13624254603) (lf 918821190502998046) (lf 13624254603) (lf 13624254603)) (node (lf 35737416622125) (lf 8264961099116549947444) (lf 35737416622125) (lf 35737416622125)) (node (lf 8929188018558074372242) (lf 8781289765007005958152) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 62129722695729) (lf 9076689887159191650340) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 12013723795) (lf 639043) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651925158) (lf 123159664394326) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 794713) (lf 130851414065166) (lf 794713) (lf 794713)) (lf 140753864851676)) (node (node (lf 1302683) (lf 711654508266242076) (lf 1302683) (lf 1302683)) (node (lf 4228309039) (lf 747682760227078164) (lf 4228309039) (lf 4228309039)) (node (lf 1585320401323098192) (lf 118757322850326) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3244337))) (node (node (node (lf 4630618117) (lf 3375481) (lf 4630618117) (lf 4630618117)) (node (lf 3154468875) (lf 6715398563727063498796) (lf 3154468875) (lf 3154468875)) (node (lf 42336231399437) (lf 972878684984377400) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906726059) (lf 2097232) (lf 15906726059) (lf 15906726059))) (node (node (lf 112711552835723) (lf 1008900885470511148) (lf 112711552835723) (lf 112711552835723)) (node (lf 8929043885775664726162) (lf 123157382692916) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 134704470319301) (lf 7969669054559328321544) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577896691) (lf 130849266335792) (lf 16577896691) (lf 16577896691))) (node (node (lf 117108525670533) (lf 810733704497758236) (lf 117108525670533) (lf 117108525670533)) (node (lf 106115288719541) (lf 882790748243132424) (lf 106115288719541) (lf 106115288719541)) (node (lf 1007699) (lf 1071934784022380558) (lf 1007699) (lf 1007699)) (lf 3482023)) (node (node (lf 10551960965571011592206) (lf 7527082315773431414812) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1441187618913452080) (lf 891797948437413910) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1876163) (lf 972859988790345750) (lf 1876163) (lf 1876163)) (lf 3473729))) (node (node (node (lf 1543577607) (lf 10939924558) (lf 1543577607) (lf 1543577607)) (node (lf 90673421238059478307651620) (lf 8855355984270085161004) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1062962225558880396) (lf 108862053679174) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 130307900154029) (lf 17181818990) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 7527046286980976582788) (lf 11677319203) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 103916265447573) (lf 123157516910646) (lf 103916265447573) (lf 103916265447573)) (node (lf 65426781003847) (lf 828737101985349640) (lf 65426781003847) (lf 65426781003847)) (node (lf 2023543) (lf 972885277557784644) (lf 2023543) (lf 2023543))) (node (node (lf 100615985488019) (lf 94567664304172) (lf 100615985488019) (lf 100615985488019)) (node (lf 1564861) (lf 85221546786828) (lf 1564861) (lf 1564861)) (node (lf 6510321741) (lf 129752305074196) (lf 6510321741) (lf 6510321741)) (lf 3424537)) (node (node (lf 10773132750418740527108) (lf 963856087936253980) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1613893) (lf 1269840) (lf 1613893) (lf 1613893)) (node (lf 7315693637) (lf 11140464678) (lf 7315693637) (lf 7315693637)) (lf 3359055))) (node (node (node (lf 13355901063) (lf 918820090991370268) (lf 13355901063) (lf 13355901063)) (node (lf 25841409253391) (lf 7822284274044454305838) (lf 25841409253391) (lf 25841409253391)) (node (lf 62128917192781) (lf 1071975468972752984) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192090799) (lf 972867685371478052) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 783705509597364358) (lf 954868679756505152) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 93694038668630720082395158) (lf 954875276826361932) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 122609976533143) (lf 972854491232206860) (lf 122609976533143) (lf 122609976533143)) (node (lf 7986683961) (lf 1071986461069115472) (lf 7986683961) (lf 7986683961))) (node (node (lf 3825393673) (lf 1080969473349779520) (lf 3825393673) (lf 3825393673)) (node (lf 4094074909) (lf 738668412469018638) (lf 4094074909) (lf 4094074909)) (node (lf 6510338135) (lf 8707691946493453205524) (lf 6510338135) (lf 6510338135)) (lf 3227941)) (node (node (lf 10846928735012479320070) (lf 783713201815928862) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12027664488512300269574) (lf 972867689868099620) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7449944167) (lf 15972810800) (lf 7449944167) (lf 7449944167)) (lf 3539287)))) (node (node (node (node (lf 1204363) (lf 3342697) (lf 1204363) (lf 1204363)) (node (lf 15637733513) (lf 954849988058923038) (lf 15637733513) (lf 15637733513)) (node (lf 1044953874094915720) (lf 107762541953072) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 1908841) (lf 17181474884) (lf 1908841) (lf 1908841))) (node (node (lf 1155085) (lf 10603749406) (lf 1155085) (lf 1155085)) (node (lf 1369129474381430828) (lf 8265006135112823734324) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 64327403610181) (lf 666607514862911496) (lf 64327403610181) (lf 64327403610181)) (node (lf 13577312605488510795824) (lf 972868784883367974) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1946329107) (lf 14227767363) (lf 1946329107) (lf 1946329107)) (node (lf 9076653868811560468630) (lf 10402881584) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101272277) (lf 6789140487533087719438) (lf 15101272277) (lf 15101272277)) (lf 134156258083004)) (node (node (lf 10478020865789331144716) (lf 8855148809891132719132) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12953575599) (lf 891797948303196180) (lf 12953575599) (lf 12953575599)) (node (lf 123709958095064) (lf 134150485868566) (lf 123709958095064) (lf 123709958095064)) (lf 3424565))) (node (node (node (lf 9463472261) (lf 3187075) (lf 9463472261) (lf 9463472261)) (node (lf 11745452171) (lf 95669054717996) (lf 11745452171) (lf 11745452171)) (node (lf 59928551661581) (lf 1107986673805738040) (lf 59928551661581) (lf 59928551661581)) (node (lf 1071986469458493610) (lf 134154915053656) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 95118293082253) (lf 11544059948) (lf 95118293082253) (lf 95118293082253)) (node (lf 64325255864357) (lf 8265006136212335362102) (lf 64325255864357) (lf 64325255864357)) (node (lf 134704738771093) (lf 101164197019656) (lf 134704738771093) (lf 134704738771093)) (node (lf 16577880243) (lf 1071984262045827120) (lf 16577880243) (lf 16577880243))) (node (node (lf 954862087519248530) (lf 1080949682140479516) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 105565532897460) (lf 1044920334828765192) (lf 105565532897460) (lf 105565532897460)) (node (lf 1810643) (lf 82473304375316) (lf 1810643) (lf 1810643)) (lf 3211529)) (node (node (lf 855771350710796430) (lf 100066027552796) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1153027620231151800) (lf 1107970730551590934) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1892547) (lf 11006246948) (lf 1892547) (lf 1892547)) (lf 3178821))) (node (node (node (lf 2617368583) (lf 131951059927075) (lf 2617368583) (lf 2617368583)) (node (lf 130303739125901) (lf 11543363628) (lf 130303739125901) (lf 130303739125901)) (node (lf 61028331806791) (lf 1107994370387132486) (lf 61028331806791) (lf 61028331806791)) (node (lf 16175177901) (lf 747687701318516772) (lf 16175177901) (lf 16175177901))) (node (node (lf 9961448981879698046982) (lf 918833290969448500) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 134702322458773) (lf 8855355995265201438784) (lf 134702322458773) (lf 134702322458773)) (node (lf 103366625961301253300994070) (lf 7969822176946659196936) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 135805189939383) (lf 1098986069003206724) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 118208171532423) (lf 864786795630952494) (lf 118208171532423) (lf 118208171532423)) (node (lf 1564851) (lf 85221547048972) (lf 1564851) (lf 1564851)) (node (lf 6241755165) (lf 738671705970737172) (lf 6241755165) (lf 6241755165)) (lf 3391773)) (node (node (lf 88255274414894044026257412) (lf 8855392004271011168284) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 11953940561512599404548) (lf 15838961772) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 6778560549) (lf 118758396592166) (lf 6778560549) (lf 6778560549)) (lf 3178833))) (node (node (node (lf 145136138895364) (lf 107212853329948) (lf 145136138895364) (lf 145136138895364)) (node (lf 91277957943850287122169870) (lf 112161863598126) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1513271053890756686) (lf 1099005862830047336) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 1080995317913796782) (lf 1107975676205858852) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 79724190736521) (lf 112161125417036) (lf 79724190736521) (lf 79724190736521)) (node (lf 101717107957911) (lf 116561923440716) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076798002144061571222) (lf 140746884251660) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7047159865) (lf 9076870059731589120088) (lf 7047159865) (lf 7047159865))) (node (node (lf 5972860937) (lf 1080976070419546188) (lf 5972860937) (lf 5972860937)) (node (lf 12953559197) (lf 882790748645785614) (lf 12953559197) (lf 12953559197)) (node (lf 6376054815) (lf 8707836061681529323540) (lf 6376054815) (lf 6376054815)) (lf 3211559)) (node (node (lf 88859811120685952352403462) (lf 95668115193886) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14430036103) (lf 1098968479434702884) (lf 14430036103) (lf 14430036103)) (node (lf 7986864231) (lf 107764488110136) (lf 7986864231) (lf 7986864231)) (lf 3473755))))) (node (node (node (node (node (lf 90119) (lf 3473761) (lf 90119) (lf 90119)) (node (lf 15503646887) (lf 100066161770526) (lf 15503646887) (lf 15503646887)) (node (lf 13356277897) (lf 882796796832153638) (lf 13356277897) (lf 13356277897)) (node (lf 6912794663) (lf 130854232637496) (lf 6912794663) (lf 6912794663))) (node (node (lf 9731907717) (lf 10940022812) (lf 9731907717) (lf 9731907717)) (node (lf 131403384938639) (lf 8855392014166615818286) (lf 131403384938639) (lf 131403384938639)) (node (lf 102158438002440724053245970) (lf 1108015261108060268) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 62129856946281) (lf 8707745998485074772004) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9731948680) (lf 1080976071694614604) (lf 9731948680) (lf 9731948680)) (node (lf 135802102669479) (lf 14362001486) (lf 135802102669479) (lf 135802102669479)) (node (lf 5973401685) (lf 91268994875406) (lf 5973401685) (lf 5973401685)) (lf 1007723)) (node (node (lf 1261056277933637640) (lf 14228258900) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 12684992669) (lf 1062934733740933134) (lf 12684992669) (lf 12684992669)) (node (lf 123160269340830) (lf 90170020102166) (lf 123160269340830) (lf 123160269340830)) (lf 3391789))) (node (node (node (lf 7158066364012550996100) (lf 3162479) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 101166211170440) (lf 8855392005370522796062) (lf 101166211170440) (lf 101166211170440)) (node (lf 5167996939) (lf 129752774836272) (lf 5167996939) (lf 5167996939)) (node (lf 16175145189) (lf 135253218738246) (lf 16175145189) (lf 16175145189))) (node (node (lf 9887652997285959254020) (lf 819749693805658147) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 3691421747) (lf 112162266251316) (lf 3691421747) (lf 3691421747)) (node (lf 102762974726248130400632900) (lf 8781316786604770230280) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 141303419347177) (lf 1107986671322202160) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 5704425477) (lf 15033983072) (lf 5704425477) (lf 5704425477)) (node (lf 4362543159) (lf 698136016694919176) (lf 4362543159) (lf 4362543159)) (node (lf 1007709) (lf 8781388847497343172622) (lf 1007709) (lf 1007709)) (lf 141303352131776)) (node (node (lf 846763051944411276) (lf 8855211860285916020764) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 864796144030826654) (lf 1071941933398343700) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 876645) (lf 7231862349700968775702) (lf 876645) (lf 876645)) (lf 3359035))) (node (node (node (lf 11074117765) (lf 94568939913260) (lf 11074117765) (lf 11074117765)) (node (lf 26941055131661) (lf 7527091331768779194412) (lf 26941055131661) (lf 26941055131661)) (node (lf 112713566560397) (lf 972885282054144068) (lf 112713566560397) (lf 112713566560397)) (node (lf 13429734148749317144620) (lf 134155988795496) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 112711552835717) (lf 918829992434565166) (lf 112711552835717) (lf 112711552835717)) (node (lf 93091568025198314593222676) (lf 112162400469046) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 9002984002601856041108) (lf 127552476479496) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7852433461) (lf 9076689898154307928120) (lf 7852433461) (lf 7852433461))) (node (node (lf 2080563219) (lf 918821195066474526) (lf 2080563219) (lf 2080563219)) (node (lf 1007677) (lf 140747891343368) (lf 1007677) (lf 1007677)) (node (lf 1826971) (lf 9932505108) (lf 1826971) (lf 1826971)) (lf 3178765)) (node (node (lf 303139) (lf 8855301932278463594524) (lf 303139) (lf 303139)) (node (lf 581699) (lf 12349300792) (lf 581699) (lf 581699)) (node (lf 1990851) (lf 118758262374436) (lf 1990851) (lf 1990851)) (lf 3162439))) (node (node (node (lf 9597689991) (lf 1597584) (lf 9597689991) (lf 9597689991)) (node (lf 1062944631225090188) (lf 131952938975276) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 61028197523471) (lf 127553751547984) (lf 61028197523471) (lf 61028197523471)) (node (lf 8855504637150434525356) (lf 8560036937906308562980) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 87420906365063) (lf 12080930868) (lf 87420906365063) (lf 87420906365063)) (node (lf 9002857884217955877012) (lf 8265096213702441074752) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804250415303) (lf 9395634188) (lf 135804250415303) (lf 135804250415303)) (node (lf 135805122822326) (lf 1153056757825585222) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 963870386419851410) (lf 11678122030) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1400987) (lf 1098963530625744908) (lf 1400987) (lf 1400987)) (node (lf 14832804045) (lf 828743699055116308) (lf 14832804045) (lf 14832804045)) (lf 3408159)) (node (node (lf 15369412773) (lf 131951865233436) (lf 15369412773) (lf 15369412773)) (node (lf 15369674949) (lf 16509788278) (lf 15369674949) (lf 15369674949)) (node (lf 16443613413) (lf 12348489776) (lf 16443613413) (lf 16443613413)) (lf 3424597)))) (node (node (node (node (lf 1204357) (lf 3162467) (lf 1204357) (lf 1204357)) (node (lf 127005875298439) (lf 8265006123018195828766) (lf 127005875298439) (lf 127005875298439)) (node (lf 15638143173) (lf 1044926383417786406) (lf 15638143173) (lf 15638143173)) (node (lf 15638257831) (lf 13153992772) (lf 15638257831) (lf 15638257831))) (node (node (lf 80396297311661228071944203) (lf 783715955963707422) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 1071961176664260750) (lf 131953073193006) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16309215443) (lf 1108019659154571380) (lf 16309215443) (lf 16309215443)) (node (lf 62129856913457) (lf 7969885242734605287460) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10134659219) (lf 13691805772) (lf 10134659219) (lf 10134659219)) (node (lf 135802505322647) (lf 117661971955796) (lf 135802505322647) (lf 135802505322647)) (node (lf 6510288981) (lf 118756785979406) (lf 6510288981) (lf 6510288981)) (lf 17248919773)) (node (node (lf 253979) (lf 16107307120) (lf 253979) (lf 253979)) (node (lf 4362592311) (lf 698140415546802196) (lf 4362592311) (lf 4362592311)) (node (lf 1585320401457348696) (lf 107762206408726) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3522863))) (node (node (node (lf 2483101701) (lf 3482023) (lf 2483101701) (lf 2483101701)) (node (lf 127555698196616) (lf 117658348077086) (lf 127555698196616) (lf 127555698196616)) (node (lf 15772246155) (lf 882806692436803640) (lf 15772246155) (lf 15772246155)) (node (lf 7449976939) (lf 15838576720) (lf 7449976939) (lf 7449976939))) (node (node (lf 112709673787531) (lf 94568939372588) (lf 112709673787531) (lf 112709673787531)) (node (lf 12282388627) (lf 116560312827956) (lf 12282388627) (lf 12282388627)) (node (lf 102762974726248130400518164) (lf 675614714117668872) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 140753663525096) (lf 118753162035248) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 117108525670547) (lf 711654512695427100) (lf 117108525670547) (lf 117108525670547)) (node (lf 4362543157) (lf 747682759421771784) (lf 4362543157) (lf 4362543157)) (node (lf 1007711) (lf 9076626824669780443150) (lf 1007711) (lf 1007711)) (lf 3219847)) (node (node (lf 8117414155484147122316) (lf 8855220867485170778140) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1441187619047702584) (lf 747682760361295894) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1892581) (lf 7969822184643240591382) (lf 1892581) (lf 1892581)) (lf 3375425))) (node (node (node (lf 13221798021) (lf 107214061830190) (lf 13221798021) (lf 13221798021)) (node (lf 59926672416805) (lf 105564659515436) (lf 59926672416805) (lf 59926672416805)) (node (lf 130306960629901) (lf 1098986071620747332) (lf 130306960629901) (lf 130306960629901)) (node (lf 16175177963) (lf 135255768875116) (lf 16175177963) (lf 16175177963))) (node (node (lf 7527046280383705464964) (lf 1008901984982138926) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 134702322573477) (lf 116560447045686) (lf 134702322573477) (lf 134702322573477)) (node (lf 65426915254343) (lf 17180983304) (lf 65426915254343) (lf 65426915254343)) (node (lf 16443547829) (lf 8707836081472738623544) (lf 16443547829) (lf 16443547829))) (node (node (lf 5838921751) (lf 810742500590780460) (lf 5838921751) (lf 5838921751)) (node (lf 1007679) (lf 10403020812) (lf 1007679) (lf 1007679)) (node (lf 999920077649821850) (lf 9932767252) (lf 999920077649821850) (lf 999920077649821850)) (lf 3244303)) (node (node (lf 1400995) (lf 8855355975473992138780) (lf 1400995) (lf 1400995)) (node (lf 1630403) (lf 13288824902) (lf 1630403) (lf 1630403)) (node (lf 7852597349) (lf 134151425392676) (lf 7852597349) (lf 7852597349)) (lf 3342663))) (node (node (node (lf 11208351879) (lf 878297595318222876) (lf 11208351879) (lf 11208351879)) (node (lf 26941189316623) (lf 8855256906177794457646) (lf 26941189316623) (lf 26941189316623)) (node (lf 53331750412365) (lf 135250333057104) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129856700463) (lf 828752495148138532) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 96217938911367) (lf 12215148598) (lf 96217938911367) (lf 96217938911367)) (node (lf 65424767508519) (lf 117660629778496) (lf 65424767508519) (lf 65424767508519)) (node (lf 118211661586583) (lf 135249326424076) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986913337) (lf 1062977062656868432) (lf 7986913337) (lf 7986913337))) (node (node (lf 1543675913) (lf 12214992950) (lf 1543675913) (lf 1543675913)) (node (lf 4362575917) (lf 10403037198) (lf 4362575917) (lf 4362575917)) (node (lf 14832738461) (lf 1044916484390125588) (lf 14832738461) (lf 14832738461)) (lf 3522847)) (node (node (lf 125905692565637) (lf 8855211861385427648542) (lf 125905692565637) (lf 125905692565637)) (node (lf 1630279) (lf 828752501791981604) (lf 1630279) (lf 1630279)) (node (lf 16443547813) (lf 14496235568) (lf 16443547813) (lf 16443547813)) (lf 3408215)))) (node (node (node (node (lf 1204359) (lf 3211625) (lf 1204359) (lf 1204359)) (node (lf 15637733541) (lf 8265060166213724373022) (lf 15637733541) (lf 15637733541)) (node (lf 127557845958852) (lf 1107976778201088038) (lf 127557845958852) (lf 127557845958852)) (node (lf 16577781959) (lf 130855037943876) (lf 16577781959) (lf 16577781959))) (node (node (lf 11476787339) (lf 107212987547678) (lf 11476787339) (lf 11476787339)) (node (lf 62125695688749) (lf 100067638165556) (lf 62125695688749) (lf 62125695688749)) (node (lf 1744981) (lf 5534689829625983565832) (lf 1744981) (lf 1744981)) (node (lf 62129722499121) (lf 972868784883105830) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 14161207443) (lf 1597518) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651925142) (lf 131955757547606) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123709622509781) (lf 135249460641806) (lf 123709622509781) (lf 123709622509781)) (lf 140753864851644)) (node (node (lf 1269907) (lf 7822131141761518780444) (lf 1269907) (lf 1269907)) (node (lf 4228309023) (lf 85222083657748) (lf 4228309023) (lf 4228309023)) (node (lf 141302345490649) (lf 127553416003606) (lf 141302345490649) (lf 141302345490649)) (lf 3309873))) (node (node (node (lf 2483200005) (lf 3424633) (lf 2483200005) (lf 2483200005)) (node (lf 11745468587) (lf 7084333445201925619756) (lf 11745468587) (lf 11745468587)) (node (lf 59928820162629) (lf 1044936279022436408) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040943819) (lf 127557845188696) (lf 16040943819) (lf 16040943819))) (node (node (lf 86321394720901) (lf 1008913530458210348) (lf 86321394720901) (lf 86321394720901)) (node (lf 1482805) (lf 131953475846196) (lf 1482805) (lf 1482805)) (node (lf 121510599237781) (lf 90169080578056) (lf 121510599237781) (lf 121510599237781)) (node (lf 16443662547) (lf 135247849717808) (lf 16443662547) (lf 16443662547))) (node (node (lf 117110136348821) (lf 918820095554846748) (lf 117110136348821) (lf 117110136348821)) (node (lf 12416639157) (lf 891797947497889800) (lf 12416639157) (lf 12416639157)) (node (lf 679963) (lf 1107963581578215438) (lf 679963) (lf 679963)) (lf 3547567)) (node (node (lf 10551960982613777399830) (lf 8264952078723155656732) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 141300197744825) (lf 85222218137622) (lf 141300197744825) (lf 141300197744825)) (node (lf 1876131) (lf 1107967979624726550) (lf 1876131) (lf 1876131)) (lf 3506497))) (node (node (node (lf 2617319431) (lf 9664315459) (lf 2617319431) (lf 2617319431)) (node (lf 90673421238059478307651596) (lf 112161729380396) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1062970472097464460) (lf 1044943975603830854) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16175177957) (lf 135256305746036) (lf 16175177957) (lf 16175177957))) (node (node (lf 1171471) (lf 11678277678) (lf 1171471) (lf 1171471)) (node (lf 101716973625493) (lf 131953610063926) (lf 101716973625493) (lf 101716973625493)) (node (lf 47834326425623) (lf 891787497708060680) (lf 47834326425623) (lf 47834326425623)) (node (lf 7986667575) (lf 1044942872669454404) (lf 7986667575) (lf 7986667575))) (node (node (lf 118208171532435) (lf 954857688666898476) (lf 118208171532435) (lf 118208171532435)) (node (lf 1548467) (lf 828747552983023628) (lf 1548467) (lf 1548467)) (node (lf 6510321693) (lf 130851816718356) (lf 6510321693) (lf 6510321693)) (lf 3490073)) (node (node (lf 10773348927599370608674) (lf 1080949679992717340) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 55531042086981) (lf 1007696) (lf 55531042086981) (lf 55531042086981)) (node (lf 7315693605) (lf 107763280150566) (lf 7315693605) (lf 7315693605)) (lf 3408207))) (node (node (node (lf 13356032135) (lf 918841536836894748) (lf 13356032135) (lf 13356032135)) (node (lf 61026049810471) (lf 8265006131814288850990) (lf 61026049810471) (lf 61026049810471)) (node (lf 12396716473473078771788) (lf 1108004265991782488) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 132507192058031) (lf 1062939679261065252) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 783713206245908618) (lf 1080969474624847936) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 93696104730989123407855654) (lf 1080976068271784012) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804116066455) (lf 1044912086343876620) (lf 135804116066455) (lf 135804116066455)) (node (lf 7852597337) (lf 1099008059235991632) (lf 7852597337) (lf 7852597337))) (node (node (lf 5972877321) (lf 12886081600) (lf 5972877321) (lf 5972877321)) (node (lf 4094009373) (lf 747682759824424974) (lf 4094009373) (lf 4094009373)) (node (lf 6510338127) (lf 8781478922788425629716) (lf 6510338127) (lf 6510338127)) (lf 3309861)) (node (node (lf 10847144912193109418018) (lf 7822203200455068467230) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 12027736546106338197510) (lf 1044925283906158628) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7986815079) (lf 16375513136) (lf 7986815079) (lf 7986815079)) (lf 3359067)))) (node (node (node (node (lf 1335435) (lf 3195245) (lf 1335435) (lf 1335435)) (node (lf 12416491657) (lf 963857187447881758) (lf 12416491657) (lf 12416491657)) (node (lf 127557845958792) (lf 108862053597232) (lf 127557845958792) (lf 127557845958792)) (node (lf 1621357445551800420) (lf 13288210502) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 24740957888523) (lf 13087522846) (lf 24740957888523) (lf 24740957888523)) (node (lf 1369155862660497452) (lf 105565196386356) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 48933972254741) (lf 6789068426640514777096) (lf 48933972254741) (lf 48933972254741)) (node (lf 13577312604388730732592) (lf 1062940778772955174) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 3556941843) (lf 1080981569252753494) (lf 3556941843) (lf 3556941843)) (node (lf 1515577) (lf 10402881616) (lf 1515577) (lf 1515577)) (node (lf 123159866687700) (lf 7231862345302922264590) (lf 123159866687700) (lf 123159866687700)) (lf 17248952545)) (node (node (lf 10478164980977407000588) (lf 86871887822876) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12953575583) (lf 85222083919892) (lf 12953575583) (lf 12953575583)) (node (lf 140752589668572) (lf 135249997512726) (lf 140752589668572) (lf 140752589668572)) (lf 3506485))) (node (node (node (lf 10000343173) (lf 3219847) (lf 10000343173) (lf 10000343173)) (node (lf 15772016811) (lf 7527082324569524437036) (lf 15772016811) (lf 15772016811)) (node (lf 100344827939109294114947140) (lf 1107986671658254392) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1941613) (lf 135254426697816) (lf 1941613) (lf 1941613))) (node (node (lf 112710479126669) (lf 11543273516) (lf 112710479126669) (lf 112710479126669)) (node (lf 64324987297813) (lf 8855301946572114755638) (lf 64324987297813) (lf 64324987297813)) (node (lf 134704470204565) (lf 107761266884616) (lf 134704470204565) (lf 134704470204565)) (node (lf 16309182643) (lf 1071986461069115440) (lf 16309182643) (lf 16309182643))) (node (node (lf 954862087049461892) (lf 10470162460) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 516157) (lf 1062934733338279944) (lf 516157) (lf 516157)) (node (lf 1810635) (lf 6789077440436839301140) (lf 1810635) (lf 1810635)) (lf 3227913)) (node (node (lf 999886538786652302) (lf 7527136358968959959068) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 140750441922748) (lf 11007123492) (lf 140750441922748) (lf 140750441922748)) (node (lf 1892515) (lf 101166076067876) (lf 1892515) (lf 1892515)) (lf 3195205))) (node (node (node (lf 4764852231) (lf 131952335257712) (lf 4764852231) (lf 4764852231)) (node (lf 130304812884133) (lf 116559775957036) (lf 130304812884133) (lf 130304812884133)) (node (lf 44535523106831) (lf 140750777180230) (lf 44535523106831) (lf 44535523106831)) (node (lf 132507057627309) (lf 6789149506826970382372) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 9961593105863866925062) (lf 918841538447507508) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 6936804533563976614036) (lf 112163071557696) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 103367511432038939215151126) (lf 8707691939896383438856) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 135805928259798) (lf 140750642348100) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 118209782210711) (lf 918829991159496750) (lf 118209782210711) (lf 118209782210711)) (node (lf 1564843) (lf 972862741059141644) (lf 1564843) (lf 1564843)) (node (lf 15101305045) (lf 7305649324896429572116) (lf 15101305045) (lf 15101305045)) (lf 3440925)) (node (node (lf 12148121765) (lf 116558702215196) (lf 12148121765) (lf 12148121765)) (node (lf 11953940565910645915652) (lf 15973179502) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15906709733) (lf 129753513033766) (lf 15906709733) (lf 15906709733)) (lf 3211601))) (node (node (node (lf 9731907719) (lf 1008895937198424092) (lf 9731907719) (lf 9731907719)) (node (lf 96218744414351) (lf 954858784151945262) (lf 96218744414351) (lf 96218744414351)) (node (lf 1513271053890756684) (lf 1108013062084804712) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 131957436268718) (lf 140748494602276) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 79724123619464) (lf 112155421147203) (lf 79724123619464) (lf 79724123619464)) (node (lf 135802102669491) (lf 117661435084876) (lf 135802102669491) (lf 135802102669491)) (node (lf 9076798001593970114710) (lf 6051198666989325418510) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1693418338862694456) (lf 8781713156148537688168) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 5973155861) (lf 13691387980) (lf 5973155861) (lf 5973155861)) (node (lf 1581245) (lf 891797947900542990) (lf 1581245) (lf 1581245)) (node (lf 6375989279) (lf 8781623037976501747732) (lf 6375989279) (lf 6375989279)) (lf 3227943)) (node (node (lf 12282355879) (lf 98966650126366) (lf 12282355879) (lf 12282355879)) (node (lf 15503777927) (lf 1107975678689460260) (lf 15503777927) (lf 15503777927)) (node (lf 7449927751) (lf 108863999754296) (lf 7449927751) (lf 7449927751)) (lf 3318163))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3490145) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15503515783) (lf 864777995108745246) (lf 15503515783) (lf 15503515783)) (node (lf 15638143175) (lf 891803996086911014) (lf 15638143175) (lf 15638143175)) (node (lf 16040927463) (lf 135252279214136) (lf 16040927463) (lf 16040927463))) (node (node (lf 1122437) (lf 10469531676) (lf 1122437) (lf 1122437)) (node (lf 855780147877691534) (lf 116559910174766) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14430150867) (lf 1099009161364930670) (lf 14430150867) (lf 14430150867)) (node (lf 62129856946257) (lf 9002893903664964468772) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 9731932296) (lf 1080976073842098252) (lf 9731932296) (lf 9731932296)) (node (lf 135802102669463) (lf 15033172046) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510288983) (lf 9529851918) (lf 6510288983) (lf 6510288983)) (lf 17248985325)) (node (node (lf 1261056277933621256) (lf 14362476630) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 1548461) (lf 1071941932995690510) (lf 1548461) (lf 1548461)) (node (lf 1843297) (lf 91269531746326) (lf 1843297) (lf 1843297)) (lf 3457325))) (node (node (node (lf 1089541) (lf 3244399) (lf 1089541) (lf 1089541)) (node (lf 127555698213028) (lf 116558836432926) (lf 127555698213028) (lf 127555698213028)) (node (lf 5302214667) (lf 130852286480432) (lf 5302214667) (lf 5302214667)) (node (lf 1908965) (lf 17181491270) (lf 1908965) (lf 1908965))) (node (node (lf 9887797121270128132100) (lf 864785697394393132) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 12282405043) (lf 12080234548) (lf 12282405043) (lf 12282405043)) (node (lf 102762089264516544363790356) (lf 9076464691784659927048) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1153054011731837160) (lf 140750642249776) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 5704687637) (lf 16107462768) (lf 5704687637) (lf 5704687637)) (node (lf 4362543159) (lf 698139315229851656) (lf 4362543159) (lf 4362543159)) (node (lf 761883) (lf 9002749776382260445198) (lf 761883) (lf 761883)) (lf 3162371)) (node (node (lf 990878240020267148) (lf 94568469331996) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1581121) (lf 10403102742) (lf 1581121) (lf 1581121)) (node (lf 876647) (lf 7305649325995941199894) (lf 876647) (lf 876647)) (lf 3391803))) (node (node (node (lf 13221601413) (lf 94567664214060) (lf 13221601413) (lf 13221601413)) (node (lf 59926672416811) (lf 819749695416352812) (lf 59926672416811) (lf 59926672416811)) (node (lf 130305886871693) (lf 1044942876092203076) (lf 130305886871693) (lf 130305886871693)) (node (lf 110016382146554406048989228) (lf 135255500439656) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 112711552966797) (lf 918841538044854318) (lf 112711552966797) (lf 112711552966797)) (node (lf 101716973740197) (lf 954863182198456374) (lf 101716973740197) (lf 101716973740197)) (node (lf 9003002017000365523092) (lf 129751499767816) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16443662549) (lf 1062950674377605176) (lf 16443662549) (lf 16443662549))) (node (node (lf 2080563207) (lf 86871082909726) (lf 2080563207) (lf 2080563207)) (node (lf 516147) (lf 698136016963354636) (lf 516147) (lf 516147)) (node (lf 1728715) (lf 101165002326036) (lf 1728715) (lf 1728715)) (lf 3195149)) (node (node (lf 319523) (lf 105563585773596) (lf 319523) (lf 319523)) (node (lf 614467) (lf 12349038648) (lf 614467) (lf 614467)) (node (lf 1990819) (lf 127554355527716) (lf 1990819) (lf 1990819)) (lf 3211591))) (node (node (node (lf 10134560903) (lf 734173611149213724) (lf 10134560903) (lf 10134560903)) (node (lf 1062952877763674252) (lf 98967723868206) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 100949364644900102929465414) (lf 129752774836304) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1957999) (lf 8781397866791225835556) (lf 1957999) (lf 1957999))) (node (node (lf 96216999387271) (lf 12080144436) (lf 96216999387271) (lf 96216999387271)) (node (lf 9002857885867424645268) (lf 8855392024062220468288) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311441649815) (lf 101164465455116) (lf 119311441649815) (lf 119311441649815)) (node (lf 1112522164304265398) (lf 1062968266563715152) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 963870385950048390) (lf 954862086713409588) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 855787295240175770) (lf 1107970729880502284) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1810645) (lf 882786895388868628) (lf 1810645) (lf 1810645)) (lf 3440927)) (node (node (lf 15369281669) (lf 6420241643651337650206) (lf 15369281669) (lf 15369281669)) (node (lf 14295801989) (lf 2097307) (lf 14295801989) (lf 14295801989)) (node (lf 15906676933) (lf 13153894448) (lf 15906676933) (lf 15906676933)) (lf 3490133)))) (node (node (node (node (lf 1335429) (lf 3195235) (lf 1335429) (lf 1335429)) (node (lf 8486322024707295297670) (lf 8855301933377975222302) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14564237449) (lf 1062940781927301158) (lf 14564237449) (lf 14564237449)) (node (lf 16577847527) (lf 118760409858116) (lf 16577847527) (lf 16577847527))) (node (node (lf 9597722763) (lf 819744752982736926) (lf 9597722763) (lf 9597722763)) (node (lf 1071961176664227982) (lf 7084369478396991160372) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14430134419) (lf 140753998405750) (lf 14430134419) (lf 14430134419)) (node (lf 62129856716849) (lf 8560181053094384680996) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 12013707411) (lf 117653516173379) (lf 12013707411) (lf 12013707411)) (node (lf 135801968320663) (lf 123159530176596) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510288981) (lf 127552879132686) (lf 6510288981) (lf 6510288981)) (lf 17248919741)) (node (node (lf 221195) (lf 6420178592157042720796) (lf 221195) (lf 221195)) (node (lf 4362592303) (lf 10403086356) (lf 4362592303) (lf 4362592303)) (node (lf 1585320401457348688) (lf 108861718052886) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3178801))) (node (node (node (lf 4630585349) (lf 3211639) (lf 4630585349) (lf 4630585349)) (node (lf 1400875) (lf 123155906297886) (lf 1400875) (lf 1400875)) (node (lf 1053954476615417994) (lf 891813891691561016) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16040960235) (lf 15972810832) (lf 16040960235) (lf 16040960235))) (node (node (lf 95118293049483) (lf 107213927071788) (lf 95118293049483) (lf 95118293049483)) (node (lf 16308953267) (lf 8265105214304626065460) (lf 16308953267) (lf 16308953267)) (node (lf 119311307530437) (lf 6789077433839769534472) (lf 119311307530437) (lf 119311307530437)) (node (lf 7986913395) (lf 127550328799280) (lf 7986913395) (lf 7986913395))) (node (node (lf 117110136283283) (lf 774704907478728732) (lf 117110136283283) (lf 117110136283283)) (node (lf 466997) (lf 85221278351368) (lf 466997) (lf 466997)) (node (lf 778267) (lf 891790796914212878) (lf 778267) (lf 778267)) (lf 3350935)) (node (node (lf 1302559) (lf 95667980976156) (lf 1302559) (lf 1302559)) (node (lf 1441187619047702576) (lf 85222217875478) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1925349) (lf 9076626829067826954262) (lf 1925349) (lf 1925349)) (lf 3408193))) (node (node (node (lf 1105927) (lf 112159850332195) (lf 1105927) (lf 1105927)) (node (lf 59926672416781) (lf 918828887218683948) (lf 59926672416781) (lf 59926672416781)) (node (lf 1062970472097464516) (lf 1107993270875504708) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 15906726093) (lf 17181802604) (lf 15906726093) (lf 15906726093))) (node (node (lf 7527046286980976582794) (lf 1080959579020197934) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 134702322573461) (lf 8265105215404137693238) (lf 134702322573461) (lf 134702322573461)) (node (lf 48934106488855) (lf 747672308155727880) (lf 48934106488855) (lf 48934106488855)) (node (lf 16443416757) (lf 8781623057767711047736) (lf 16443416757) (lf 16443416757))) (node (node (lf 30238650327059) (lf 864785696119324716) (lf 30238650327059) (lf 30238650327059)) (node (lf 1007667) (lf 738675560435449868) (lf 1007667) (lf 1007667)) (node (lf 1810525) (lf 118757188632596) (lf 1810525) (lf 1810525)) (lf 3375385)) (node (node (lf 1466531) (lf 112160655638556) (lf 1466531) (lf 1466531)) (node (lf 1663171) (lf 13288562758) (lf 1663171) (lf 1663171)) (node (lf 7047258181) (lf 135250937036836) (lf 7047258181) (lf 7047258181)) (lf 3391821))) (node (node (node (lf 13355835527) (lf 864776894858919964) (lf 13355835527) (lf 13355835527)) (node (lf 61026184060967) (lf 100067235512366) (lf 61026184060967) (lf 61026184060967)) (node (lf 62127843434573) (lf 1044953871208480856) (lf 62127843434573) (lf 62127843434573)) (node (lf 13503521126143666995246) (lf 882795691481890852) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 6420178585566483398790) (lf 12214362166) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 30239992635415) (lf 123158187999296) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804116164759) (lf 17181016076) (lf 135804116164759) (lf 135804116164759)) (node (lf 7986815065) (lf 1071984262045827152) (lf 7986815065) (lf 7986815065))) (node (node (lf 3825393685) (lf 918839886764146752) (lf 3825393685) (lf 3825393685)) (node (lf 4362575901) (lf 738668406630473742) (lf 4362575901) (lf 4362575901)) (node (lf 1810589) (lf 1062930883168043028) (lf 1810589) (lf 1810589)) (lf 3178789)) (node (node (lf 8412526040113556504708) (lf 94568603549726) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 56630687948871) (lf 882795697320525860) (lf 56630687948871) (lf 56630687948871)) (node (lf 15369543845) (lf 15570108464) (lf 15369543845) (lf 15369543845)) (lf 3424599)))) (node (node (node (node (lf 1335431) (lf 3228009) (lf 1335431) (lf 1335431)) (node (lf 12416508041) (lf 8855355976573503766558) (lf 12416508041) (lf 12416508041)) (node (lf 118760544960648) (lf 140748629696550) (lf 118760544960648) (lf 118760544960648)) (node (lf 16577781927) (lf 134153572876356) (lf 16577781927) (lf 16577781927))) (node (node (lf 13624270987) (lf 1080953531370700830) (lf 13624270987) (lf 13624270987)) (node (lf 62126769446959) (lf 7527136372163099492404) (lf 62126769446959) (lf 62126769446959)) (node (lf 64327135158341) (lf 81372987424776) (lf 64327135158341) (lf 64327135158341)) (node (lf 62129454063665) (lf 7969822193439333613606) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 7748434236364146507923) (lf 1008922875703066708) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076626847213796245654) (lf 131956428636256) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14564384981) (lf 6125057700878335901710) (lf 14564384981) (lf 14564384981)) (lf 140753864720572)) (node (node (lf 1269899) (lf 7895918118056491204636) (lf 1269899) (lf 1269899)) (node (lf 4228243487) (lf 828747553519894548) (lf 4228243487) (lf 4228243487)) (node (lf 141302345474265) (lf 129752439291926) (lf 141302345474265) (lf 141302345474265)) (lf 3375413))) (node (node (node (lf 4630683653) (lf 3449251) (lf 4630683653) (lf 4630683653)) (node (lf 11611234443) (lf 783720898397323308) (lf 11611234443) (lf 11611234443)) (node (lf 44535388872717) (lf 1071957876786708536) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040943787) (lf 129756868477016) (lf 16040943787) (lf 16040943787))) (node (node (lf 95117487743109) (lf 1080958479508570156) (lf 95117487743109) (lf 95117487743109)) (node (lf 64324987412517) (lf 7527136373262611120182) (lf 64324987412517) (lf 64324987412517)) (node (lf 134704738771141) (lf 91268592222216) (lf 134704738771141) (lf 134704738771141)) (node (lf 16443662515) (lf 17180524592) (lf 16443662515) (lf 16443662515))) (node (node (lf 810733704834072708) (lf 85771571281948) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12953526455) (lf 85221278613512) (lf 12953526455) (lf 12953526455)) (node (lf 104576584825608356753915930) (lf 140747018469390) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3383707)) (node (node (lf 10551960982613777399822) (lf 98966515908636) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 106115624304824) (lf 1044920335768289302) (lf 106115624304824) (lf 106115624304824)) (node (lf 1925351) (lf 9076870023447705403414) (lf 1925351) (lf 1925351)) (lf 3522881))) (node (node (node (lf 4764803079) (lf 13087408206) (lf 4764803079) (lf 4764803079)) (node (lf 95119232770189) (lf 954857684640317484) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854107422429315212) (lf 1062958374113345606) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507057823917) (lf 17181868148) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 43432789794827) (lf 11677491246) (lf 43432789794827) (lf 43432789794827)) (node (lf 134702591025317) (lf 918839882334961728) (lf 134702591025317) (lf 134702591025317)) (node (lf 52232641372183) (lf 972852292208689160) (lf 52232641372183) (lf 52232641372183)) (node (lf 13798700558169410289718) (lf 1062957271447371844) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 118209782145171) (lf 1080958478233501740) (lf 118209782145171) (lf 118209782145171)) (node (lf 1548459) (lf 882790748511567884) (lf 1548459) (lf 1548459)) (node (lf 6241820749) (lf 135249863294996) (lf 6241820749) (lf 6241820749)) (lf 3522841)) (node (node (lf 10773348923200854310916) (lf 10469621788) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 11953940565911115702338) (lf 14496784472) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 7852564549) (lf 108862791794726) (lf 7852564549) (lf 7852564549)) (lf 3457359))) (node (node (node (lf 7305658333200028598407) (lf 89620667285532) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 34637770711055) (lf 105564793733166) (lf 34637770711055) (lf 34637770711055)) (node (lf 1513262256791076940) (lf 1062977065811017832) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 131957436268774) (lf 1071946878650023972) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 783713206245908614) (lf 12886237248) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 93696104730989123407855638) (lf 13690847308) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798002144061571270) (lf 1062926485121794060) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7852597305) (lf 140753326932048) (lf 7852597305) (lf 7852597305))) (node (node (lf 5973155863) (lf 112159850348620) (lf 5973155863) (lf 5973155863)) (node (lf 12953559221) (lf 85221681004558) (lf 12953559221) (lf 12953559221)) (node (lf 6510338079) (lf 891794095449096212) (lf 6510338079) (lf 6510338079)) (lf 3326245)) (node (node (lf 10847144907794593103878) (lf 8264925058224903012382) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12027736550504384708614) (lf 1062939682415673380) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7047274567) (lf 16509747248) (lf 7047274567) (lf 7047274567)) (lf 3391835)))) (node (node (node (node (lf 1597579) (lf 3244397) (lf 1597579) (lf 1597579)) (node (lf 15637880997) (lf 1080950779504345118) (lf 15637880997) (lf 15637880997)) (node (lf 127557845942408) (lf 10402529328) (lf 127557845942408) (lf 127557845942408)) (node (lf 16175145191) (lf 118760544075846) (lf 16175145191) (lf 16175145191))) (node (node (lf 42333143932939) (lf 783720904101576748) (lf 42333143932939) (lf 42333143932939)) (node (lf 1369155863667154990) (lf 918833285265195060) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 64327403610133) (lf 7305577260705321746440) (lf 64327403610133) (lf 64327403610133)) (node (lf 132507192107241) (lf 1107976775717748774) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 3557007381) (lf 14362001475) (lf 3557007381) (lf 3557007381)) (node (lf 35737953558581) (lf 129752774959212) (lf 35737953558581) (lf 35737953558581)) (node (lf 778333) (lf 7305649321597894688782) (lf 778333) (lf 778333)) (lf 17248952513)) (node (node (lf 10478164998020038606868) (lf 6420241642551826022428) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12819292335) (lf 972862741596012564) (lf 12819292335) (lf 12819292335)) (node (lf 140752589668568) (lf 17181098006) (lf 140752589668568) (lf 140752589668568)) (lf 3359031))) (node (node (node (lf 11074084997) (lf 3416479) (lf 11074084997) (lf 11074084997)) (node (lf 8633859947400709554314) (lf 7822230229749414133804) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 100344827939109294114947084) (lf 140749837656120) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 62129722662989) (lf 17181638744) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 112711552868493) (lf 13087637548) (lf 112711552868493) (lf 112711552868493)) (node (lf 93089501971846011145191444) (lf 105565330604086) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 9003002018649834406084) (lf 108860778528776) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1108019665060905138) (lf 1108016358136594480) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 7822230220957683957892) (lf 774706006990356510) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 499763) (lf 1071941932593037320) (lf 499763) (lf 499763)) (node (lf 1810587) (lf 7969669061156398088212) (lf 1810587) (lf 1810587)) (lf 3293449)) (node (node (lf 999903581552459926) (lf 7822284264148849655836) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 140750441922744) (lf 11141341222) (lf 140750441922744) (lf 140750441922744)) (node (lf 1990891) (lf 107763145932836) (lf 1990891) (lf 1990891)) (lf 3227973))) (node (node (node (lf 2617434119) (lf 131954482741360) (lf 2617434119) (lf 2617434119)) (node (lf 130303739076749) (lf 8855401020266358947884) (lf 130303739076749) (lf 130303739076749)) (node (lf 61029271347279) (lf 118753162035227) (lf 61029271347279) (lf 61029271347279)) (node (lf 15906676941) (lf 7231871364596804927524) (lf 15906676941) (lf 15906676941))) (node (node (lf 9961593105864873598982) (lf 1008905283517022260) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 9002857885867424759972) (lf 963875879145553984) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311441748119) (lf 8781478916191355863048) (lf 119311441748119) (lf 119311441748119)) (node (lf 135805928259766) (lf 972886377069412422) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 118209782145159) (lf 95667175931950) (lf 118209782145159) (lf 118209782145159)) (node (lf 1564827) (lf 1044920335097200652) (lf 1564827) (lf 1564827)) (node (lf 15101305037) (lf 8707601874500905631764) (lf 15101305037) (lf 15101305037)) (lf 3473693)) (node (node (lf 11611185285) (lf 8855401011470265925660) (lf 11611185285) (lf 11611185285)) (node (lf 97926681115943859833552900) (lf 15972917358) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443580645) (lf 130853024677926) (lf 16443580645) (lf 16443580645)) (lf 3244369))) (node (node (node (lf 9731907719) (lf 1080953531236483100) (lf 9731907719) (lf 9731907719)) (node (lf 131403384971431) (lf 963865983540903982) (lf 131403384971431) (lf 131403384971431)) (node (lf 1728595) (lf 140753058881640) (lf 1728595) (lf 1728595)) (node (lf 131957436235950) (lf 7305739405685070168100) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 79724123619464) (lf 112163272900684) (lf 79724123619464) (lf 79724123619464)) (node (lf 105015777091735) (lf 123158993305676) (lf 105015777091735) (lf 105015777091735)) (node (lf 1777753) (lf 82472901722126) (lf 1777753) (lf 1777753)) (node (lf 1693418338057388088) (lf 1153056760509939822) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 5973155849) (lf 131951059927118) (lf 5973155849) (lf 5973155849)) (node (lf 12685058221) (lf 85221681266702) (lf 12685058221) (lf 12685058221)) (node (lf 15101321431) (lf 1153040261795479572) (lf 15101321431) (lf 15101321431)) (lf 3309863)) (node (node (lf 11745419399) (lf 7527091324072197799966) (lf 11745419399) (lf 11745419399)) (node (lf 1035945575395639430) (lf 140748495478820) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449927719) (lf 12348686392) (lf 7449927719) (lf 7449927719)) (lf 3375457))))))
set_option maxRecDepth 524288 in
private def p31657 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x420e2ee862f0d3e1992840c5fd08ca3f9a83fc38305b941f6175905889931acc36f44c5898a14ec26442ed80c60bb283dcfe70e9b03743a687c8a0f315a40d34fc79f8e1de2826c30702c90b4e16c84bb0da10b2616982c906cd0bb68269045038e0bb283bc62d0c8d41d62dd85bd004941ce13580f2a0e30f14178903520b2411682287ca89d713ac2a6506f80ae4132836c6b706cd41ae34f901a901f20f440785aaa0d312f416c86d085db180c1765067878600bc1ee50658d3e181c33d50638d3e3dc2830c69f0cf5417e11e83669fa73f4c3de449b805e126a82ec1c70c060bc40fc505b8d661b7282cc1c70c0a07e2825d04b07ed415e13681f6a0ab0f140e3860503f20fdc17484cb0dc5414e13580f8a0a31f2c82281f6a09f010c069504d878a180426683f6a097132c3705049897204e2823c009002a12ec16c813ca08b1ff43bf50438a86113a820c5bf0d01138e27184df0a9940fe7dc8812a07b09bc0fb449b8786175c24d83dca0771acc2f585c8a07312741ee503785e20b9a81ac60109b20fda18cc7fd0e7d0c5e18b835b063140ce01d80fb0dc93eb60e28fac85cf071c17350318efa1d36418874ca05f00340048160a05b00240b142e78bf2017c0fc42e385ce0d54171502b8aba40a62bf859a82d305a46a3817b1c0105a60bc817f1a9d05960b4801502c9409e0868136a04b157428d859aa047006c0588f14a043158438e859c8f0f20b43c3501f8bde07ba80ec30f060e089a80dc62f0cf1406604780c8841f0e841d1820ea02f0e7c18850158b8e0092809c10d02c5206e3d5881aa023043409e500f826a0b82806c08f01dd1b9604780cc8dc31b842dc86e4a0173ac475986851d5d3c960c98f250a993ffe0968ffea013072c803c617041d40161cd8f668b430f2c2ae855f07d5167e2d085390b3d1e8641b87a0a0070f2c2d8849107d615a409684c2a0030f2c2f583eb0ad212f40d44fff8ad206a27fec30709f106ae0c881aa9ff716042cd4ff9811e032a7fbc1970322032a7fac4890d7d3fce04780f09fe30b2409b4fef839a08dc0124fcb80ae3f2a176c2ed03f13fb61cd83b69fd7005c2e44fe98c0a3f9e1e283f49fcb14643924fe3878a018c1fb4fe1854e0d9a7efc35906ca09827eec04b02713f6e0e586130b913f6633f87389faf1ce403d4fd580f61dc63b88fd3907a1cea3c9c8310f253f4630e81f71f9f19fc4094fc790761e3a7e0cfc11f8e01ea7e6cfb90fb53f2e1e283f51f9301ec3e28fc790761ce27e2c015003603c27e1c235050d1f9641b87e49f830f140e387790f8a07e436a83f6957b0cc41948abc9f7f0e3c1d54fbd9002163241ac36f07591cc639888349f770f0c1ed4fb990761f127dbc53f0a9611420ebc1c503ad3ed6143867a9f6707fc33d4fb18786173c1ed4faf8d6a15327d6c2b90ba200d40ec4fab8d9e1c5a069c10d0271033e067800b01a53e7e7cf858c9f5315941f084509f4f06341ca814903693e960c6839701b206da7d1c6cb0d8e17227d0c58f1f3f0ebc7cec80710121ed20dfc193037d3e6e26e872d9eaa1d9a1e0c56b0e31050638b87190d6617942e4413b827600340a043bf87820d4c1df472b800e1cb43954753906e1d4a7ccc5d103ad3e5e25d851c9f2b18547c9c6b3060e1b8a7c8c2af06cd3e3e15383129f1b006c0b14f8b821a059a7c4c3cb039201340124f87890e15327c2c5e708920faa7c1c23504c1209641d88249f032e1c2a647c18ffa1f027bfc83d0ee13df635986e29ef70ad419d4f79821e0d9a3bbc04905b604f2397c72f0eed02660cb80989eef184430c82889ed7077c01247639ed61d8a399c7330ed13dd62f486649ee7006c0b04f718c5e19da7b7c1cb041d3db608681609e0b158c7824f6b90821ffa7b4c133025a00927b3c23505193d962b284c09ec718541ffc3cd07fd3d861e6861907fd3d4e0c88f529ebf072c30c820e9ebb0dec1de474990621d227adc37d07793d460c88f508fa721043e9481f9062207a7acc56107061c627abc83d0f791fae42087ea8faf1d6c40047338e661f5a3c2c83f0f091fc640487f09eab1cc43f74f4383223d0a7a9c56d1ea30dec0d54f4f8f821ff43ba4f4d8ad6115a7a5c3791e5d3c1e2b68f069e931e6c41b875c9e8715bc7a14f478f7a20f440a4f458326065c0784f43871206aa7a0c23505113cfe2dc85bf0ced3cf62d685af0ced3cee30786de9e731a6c415c73310553cde1bc83b69e6b0c6c1b082909e67030c0d54f31839a073c1b34f2f846a099a796c6f51bd93cae215854c9c6b0e1c331871a8dd31bac3748e34901b0e344064f298f5e1d6e41f875a9e4f07741bf82609e4b04540df4799907e1e62791c3cf07a21532790c2a505853c7e281848109513c761638f189e370a9c78cc23506fe0d9a78bc11903051cde39b87eb09b93c560d581a7070204f2406c2a505ed1ede3b7867f90761de207bc0d901ed19f633e85b70cfd03de3368d1281eb03d400980f68e6b1cd43db478d8e6a1e32394c729101a16aa3c4c82d0f113c4e08680248383064c0e04f118f5a3c3e42087628ed720243b54f0d86723c2e1bb83b69e130dfc1314f078322031c782c38503550ece23885750b1d06a60c881a887630ecc19e83b09e07062c2aa836f033d3c060c68577072206d22c9c429089d16462c9851f0b21) (ReplayFast.packedGroup 6 0x102420283db1cc61bbc37a8e6b1cd2185482d43db8bf239942fc86ef0dea3a241ed90970cfe204c862861d1d0e3a2c2e587071d090f6e2fc8e6f1cf639e486286151efa204c174877881bf089c0408dc31b42037c5b98b6f1a02345c68c8d1f0bf21a5c85c87bd1a42103c68e85cf218a204c33f8fb920b20fdc17486d51f160f6c67e47bd8dde1bd46948d27060e12843de8d2481bf370c1138da11b4e037c72d8e610d2e117402e85f71fce348c7dc8813035f431472f840f0a2641f206fcdc30bf2368c06f845d1f3239c47469097081e19fc74088132189037e6e18da300b617e40408e8f05d23e2c0b281af01be39c47398d5b217a103c3e38fb91cde3d5c40985cf006e43148508691094639f473a87071cf13a3e2fc81f9218219fc7cc8e8d1026103c8628e809b4717e437786f51b4605940d78e831cee037c22e90ee9cef016c7388e79106e128473b4e8380b63a4c82a8e7a9b470ba480e8e9308ba43026d0c081081210146d08da31a02348437786f51a523e546934da19b42398c37786f51cd63e547344da38bf2368c732ce731d06369684b86971d1d368e2fc805b0dde1bd46d285cf1d12187440a88131eae19fc7e8909703f2356c7328da29d131a2c34b8e771cf6128473c4da59b4a3a247ca8e86a1df1b8474950ed8c5e201a875c12f022d429601990a489431acc25050e98bae4282822c1f9208a0fda83bc14d07ed369e6d3845d20ed439e17490c0a1cb0d4c18d50e386f606a2870c39d037541de6d0805b1b4e41dc6d150df874206ea53fc2a9022d29a653f815114d14376304905aa1b70ab408b50d98b463eea86bc5430b3543563ef87bea1a716040de50d188560262867cbf10a993cd61cf8f34a19b0d8418d50cb886e3eea7e7cfbb0b463f9a799cf4721893a3e7e790c49ccb0ba47c54d239cca348c68f8d170d2e40c47f44e659e6611ec3ed867f1f72432c7478fe91cc9432e84b8e61217243262fb8fe6a12f016c84b50c78bf207da799cf990d2e399430280df1e664302862c5cf0c39430e2fb86971fce40c67e6847a81bf016c13681f72062037a860cfe9217f411482c50a5886e3ec283ed0b91a4239cc73190778c0a09b47e0cfc11fd141c60548024a0ab42f4302826d1f81414679f84a0a0771c8c1df50358b020702801c6071ee13fc622e845b1a493f063e6878103ed3e6673886971d1d3cce0d78f1585d20592420c06320a920fe3018fc08f7b018c3de483d9e46429241dc1911e2912662fc8498906f17f48284831801a400a416c051212d203634490769013015482b4807879640ea3fec06320e11fee1e290348ff3018c83e47f7821e3fc23fac1c51f31067e0c5819e836306340d841b7831a06da3f3c56d1e6507560e281d483b707140ed41d3838a074a0ecc1c503b106860c581a08347062c0d1419b8316066a0cec18b03390f5e1e183d687b30f0c1ec43df87860f7a3dcc31f101906d60c681b4836706340d941fb838e07ea0f9c1c703e50fde1e283f683ef071c0fb41f5838e07d21f9c3c507e502363dc808c8f471ee43d1476d8f721db23b0c7b90ec11d5e3dc87568fc3202440347ab90121f9a3aac8090ea91d063d587408f971ff43e547d1905a1f423cdc8370f351d0e41f87428e4f20fc39347cf907e1f3a3d3c8410f4d1e7e420879e8fbf20c43ef4485907a12123a3c83d0e8d001e41d80068a6f1fe429b47a98ff614da3d3c7f50a6d1d0e3fb8536890b1f8424243518f520d42393c7a706a102363a1808c800f1c9c00350bd8c0a018c22e8fe6a0f3064483c508180ba420285dc5631ff540ae28a902aa0b3018c82c420f8396083a80fc1c9203d3fa60318fe89f4b15f47d24f3787363cda7c2c3cb1f093c160c88f04822f065408b423f839a08fa217c3cf085d06960c881a4834f06440d341ad832206b20f7c1c903dd0fae1e583ea8567073c159449387a2124a0dec1930379070e0c981c28377064c0dd4f5f80ea3d7a71ac56b1c6942e602e80631a2d42de1b0835d062542d60fe8164a167121c27b50b18d0619da825c0e1004909a62d2867084cb09941ab8268a07301a41ff4fd1806e40e278dc39f1e351fbe15a813c8f031eac3c047c5821a034c01280bd0ada10ac22a47bd838e17dc1e2826f03ee1e043d587cd2095128630786dc8933071c137868d1fa10fd67e7861c87bb006c07943db806e0f1440a8813107a20ec3de87c507b60f741fb83f5094212642bc84230a6e1fbc26e50afa07e1872811c56d204542b640087e3907e1f8a81cc3c30b9e40e2855cf290751426e1e2909aa153185c1828f7ca14f01cc7b050a59f5e153408a8492a14701d47b050a187860f720fcc1c703f141460e3908104f24142173d08d05cd401e03881cb061e401a84fc04b0049427627f861b0839426e26783f6a07b071c81e50998a6e1fbe3f788370ff1425e2fc9056a12b024c2a6509380de0ffa848c5cf0be61a3430e508f805601ea3bcc83b0ef20b9a834c6b30bd641a2846c2e90dc1422e35986170db9422640c873f8ffa1cfc03d481b8e82206c30e44f190361d02275c4f109d5204639f829d0ffa1e522d5c7810b561eac40844b18962153240ec83d10391d2e41d874a904f20c44135077849e174c21d90769f8f3f1c14e508781f209ac14e47a590821e941a85057838e415a842c3050dc1)) (q (ReplayFast.packedGroup 6 0x45d28d7c15502b600928c9c6590ad6121c28b83e1232612fc2c98fa2a35b121c28b84c0a357081411451a985b60a3a8d3c23b051946962a99158a347195432685c8a3431b2436685c8a33f0e842c1815d037d46762b98aeca33716e42d686d0a333107c20b860b07fd465e1d08159037546563b18590a327187c1fc8414a323030c0d6518f8a8e150c27d518d836e462e3b1858ca31315dc50851878b7216ec2de86d11ffe00928c2c631085d460e0fe831aa30301f4082517f87121c5a8afc56f22bd45d62b79174a2fb07f411247e986ae0d4c0ff87e8851f17b40f7428b851e0d74145517b83fa0c5a8bcc5e303dd45de05e8f42a2eb0e240d45173817a069a3b4c7d10ed145be2b0916ea2e3123c08b478d86fa1c6213dc27b0f1a11aa8b7c7210e3145b612182bea2d70c0c0388f6c8ed71dac13d478b867e0bca3b5c76b0f1545a60fe8288a2cf183c33c51658bda17a438d4797817a3d4a29ac2c30f2e1e743d287ab0a6a12a28b1c50d09514586118829504a9457e1c48718a2bb0d1c161515b8232129a8acc423087d455e240850309b945562bf859ca2a7082480b5151866e0eda890c3872241453e2af859aa29702dc8a5514d83ba0b728a5c0ab004945260ee8224a28f0a9c17051458a8611528a1c6d50f7145061018310a27f158438b513d817e041a89dc423087944e63d08766a243158489051378ac606a2898c385226144d624581168fd3039c14347618ec21fa241cc7351071448638e9120a2671c742cf51318ac643ea897c1dd225644b63838262a257077416f512986f24432893c48709f1449605d8f42a247108c23551218cb61c6288fc65d223b02fc133511b8e6611aa88cc37d2219441e1d19106a22f141c2c85115823e067a889c2e522230d84131510f826a06a2886c39b0779442e2b190e2a213053417b510781d240d2882c0e905191e363c687d8a2071f443af5101865e2ad287fc42f0a9943f61e9843ca1f702ec0d550f98eb61d42785c39906663c2a162cf49058943de0a186d3062943d60fe828699a3296457a80a313a932c62b181aa995736a4658806300c232aa658cda919a2017c6584da980a6015402b8da8a1e7176c7364e5b821a010c72d4f1380d63c4a878c60503ed43be7e483f6a1d33f5473650e7821e0aca865c1ef018e04ea861c06d1ab91dde25d8776a15f3e2420c508d805a3f547a347898b0606fa1a8c5f900aa431c0fc82a5072609ec3c48350a11717e42e88e72a0fb0c8c17b5069808a041a82ac4a321d1412e1bd83b68f07053c39542778ba200b42fc80510e761ce47bf867f0fea076441690c703f20a941b8827304ee1e943c18254a07b00ac72f4ff58572074a7f8c0511f9f425c39fc73f0efd1fbe2ed87ee9f33160c0e04f95820a033a7bec6b7056513ce27983fe9e8f17447364f338bde01341f54e938bee00b4748c5d110353a3e11f83668b5f16fc2d786d09d1b17442f9868d1cd239b2745c0291d13014403d4e87805201ea40dc81b00f53a162188fba9ce317cc345845b1ce11b962ed8fbb03ae10c412086e49cff42847dd855709021ea621f87d10f5117fe2ff903c85770aec73f4e8388623a062ed8fba9cff17640ec4e7d8bb6432a73dc5fd0052116c7e5463b885218ea73cc2a7062939de2ff805504f239d603d8fd903ed39ce34b861c9ce342bc7f34e6f9f763d1c30e4da380ca03ec0478da29cdb00c412581d685d7017c17581f89cd702fc2294e699efe205430e4e6788ba430a732c5410b35398e01c85db1cbe0ae4730c7c30e5e076272fc49d214139761bc83b706ba099a72dc4bb0279369601c85d10c3a20547ab8f7f1f76075c218824120651fbe01c90a103b212543f744598bf23692229c4530a7a11626d3c60500c609bc22d8fc087b300dc1ec4da38c0a018c33f907303ed368632e86a89abb0a143098f6e9ab7043482590129a533ccc85244b589221aec08b44b1896a12c2693c0612135349612d86330121348e1cc83b89a3f00cc21b8d1e9a4316343a188009a3f11e43ee87db1eae3ee47e7474d80ba4204138874c9a3b0a9c16e4d1b855e3fd268cc23d0b91016602c821700b2086c6de8dc70de21bdc6e7908b1b99345e25e83ea9a0309c44af4091812208fa67ec39d07792dce86a90a496df15743ded0250a8213023bcc4351f610f6624e83d88de70d5c0d544a18bce0faa1edc06720250bb616c84be85cf18441ff40599b86022402c8413081618a4311822305ce345c72e8e5b1cc2398c37c86f308ba39a473584a11cce1a3c4bf42e79b860b9c68d8d211a3e1be43798d271a521acc25086e31fe2439a173cdc300b60b9c74690551ce50b9e6e182e701be39fc37c86f31d22437474142e79ce239b417686f91cee3a0a02cc0591b8d06be2ae84c081bf016c82a4059844e370c06f80591a2e346402f85f90d2e06bc68f87fd1a520f6c690840f1a3a4314409867f05cd0f6e27f86f5082a349c834817119f906be20484051a42347437786f50b9e34a469384990942349202ccdc3044e037c02c83db0ef2396c730869708ba17dc7f387c91f721f7c40981af08f51de66e185f90ef21ef484b86970efe19fc3e58813217a4314746840f1d011ef6738845d0ffa43048468e828ef3370c27f86ef0dea10547418e77212e1dfc3e590bd1d2241a40b88d5c87b7) (ReplayFast.packedGroup 6 0x1ce47ab867f190a31c462b8c83032e064c3028809114131c62038ba3189231c48e883d8990b0154641c215181d222e0bd807b18e2015c2038c568e9343cc3ba87c11cfa319a1f4cb61009a46fc0208b3d009a2fdc0258ba3004e0fa41f387490e761ce47bf8fb903ae074c7a385d9056a31dc6418403081a315c638906f0da21acc642474980f605ec02b8c710802315a21cc1910e92294204fc03106b20d94133854b0a7e027c8e0824f0872010422b8085111625423a4c1211341029e04580a6887300c404f835906ca099c8e0824f06b20d94133854b0a7e115459b84390e914706013854b0a7e2c8c020803f007a115c5ab91bf169e47045af888b08262d245ab853f0a922d74260849d14a147063fa87750f821de45ad409f813e2d32497c057032e064c07c828516a2046e30291c8813f046c127807900620d641b282670a9614fc22a892f0872222c632804d0d26370c0e28f470ede1dcc3c9829d04d630940808b7f00a2027a497c54b0a7e1154127807906b20d941338748908f01542fc91c88e93041c4a8411b8062009c8e085d52396009c3a4409f804e06444a8892f108e10e4445809f0096001c08d8b9c8e93175473687730e92093c8748005014e10e4445840318a54706127803106b20d94133854b032a14fc0cb91c11f1201240f1821f08ae222c51e91c7065e2e5a8e3c191023e26828e0c24f06b20d94133854b0a7e470422a8dc30d2a18a452951c59fa601ea8e0c4391b852eae0cb8193050a03e2597c303205d23460ca819302f205b45f68bab06060582436c5772319214602a85fe909309c414e480d81f23e023eac43b1f7518fe406882101431f047dd403186b20d94133854b032a0d7c29f8197014200c40e481d11f12214401284570c7e1f5412791c716c62d448e282890d1209bc5af862911a11f561e6853f0a96115c1b2819106be2d846408c4918ae1f541448c0f04de231c051886c8fab17f40198213042a2cf463b805700f61a3427890c48c7f2f6c1ac836504ce14fc2a58197032a00c47c484570392009442881d101420d7c8e382890c7d00c6050835906ca099c0ca835f032e2cbc3ea91bf115200c414481cb004a0f2c44583cb16c247446244031a37e06540cb91c123b218fc6408bf704de00c460781cb004a21248e78c768c7f47040cb819301f206540cb91d7039600941e5863ea3b347040cb819316c609c407c8b46a37f47648df8b608fab2cbc050835906ca099c2a5819506be14fc0cb8457079600940e58289184a475c8e091d90faa2d828ecc24b049e2fda8ebd1d704e209b460851d78a96151429f854916ea09bc7c04c25832e064c07c4b2f81420d641b282670a9606541af853f032e064c6128b53184e2fac597825108ae0f2c01281cb051230048e0827901f22dda050c35906ca099c2a5853f014230945a9885108aa2cbe5f58251115210e460f485196a630942a581950a7e065c0e48f89004a115c60d83cd0876174c0198c1d10a23eec04487c3165e1d048e651d5980a09b45bd47d596a22d1c5a7826d049a4702050c7d50a96065429f8197014209341278b4f03923e240128457079a2d644458b5b11fe1a5422e8907168e3d148e9c0890c5210628e4c197032603e41358e7481431f541ac836504ce152c29f80a108ae222c45450b187220eb2454c195032e22a445580249117222c21c843516ad222e5ad843b188518fe0c988af1156222c06c8b7b08762d1a050c7d506b20d9413390b10a96065429f819707963e2401288ad08aa22a48e480a103cf022442240a1832221a42e185bd0b8e06540cb81e7116e18fc2378b5b166e370c62980a123951f561ac836504ce42c40ca819716c21f5401281c917ee092c456835906ca099c2a5853f23a6115445451d38b8616f42e38195032e211404481e7116e11bc63351c9880a100c1144b1f811208a23eac35906ca099c8588c0f16c2199c0cb819307960f346248c570066181403187d517ee092c2ed81d7163e1dba3eacc0f079a315c031860507963124019819703261f5463b8221167a01ec39c8b1f8cfe415c450c1f720a62e123eacc0f079a315c0318605079631240198b1f06ca06240c8835f0b9e47243e087cb21423eec8528fe707ee155c21984810af21d0c3ea846b01aa09b4143886d014622828e4c605103239cc63350b18a96065429f81970396184c01283cb079a170422b91c916c2312462b803323a62fdc1098215167a31dc02b85f70b9e01ec18c8819216218728e9c3cb1892092c45591d1886e319a8e7c3cb1892176c01983cd18ae086c8e58b3c909321241e68c570fea1dd40448319167a473602b807aa39314fc2a583cb08ae471c29f854b0796115c12688ab23922d5c21a8b5aa3930f2c8e451cb80ae43a28e3c3cd0796471c12788ab239310ec21c8c42a38f06540c88b5716b22d3c2e98211042608545aa8b2316be00bc34985f70c3a20547ab90a1092a05e409c8b48a38b2d8c5b085cb06b20d941338b53032a0d7c0cb8b51051209bc8e0824d169e072401283cd16b2470e0318498a38306540cb88a1113e00928dfc24d169d46f60a581b29f57159c1c18faaa377028c0d041e78c5208a40e4802503ce1722881c46d0aa6028c0d09103234946e61c682f3075a46de3d087b0a36b18d42a651b38aaa44528d8cf430086))) (q (q (ReplayFast.packedGroup 6 0x86401884071662294c3528b2c94a72cc42038a53165b30fc0bf8bd694a72cc42038a5316aa05fc5ae4a539662101c5298c3102fe3182529cb31080e152c29f840308a20f645968bc106ca0d6421b8b4118e61a3c10a826117e6092c5294b41886e2f045a0868f02fe30da5a0c03117820d941ac821504c2294c125870717da1be45fd4b31880e00c45988b39168a1be43838b40965b30b40bf8c4494832e7c0bf8b9688af2c9c1ac836304322cc416e82b914820fa63528b4487b33a4c01885dd079a152c0ca853f032e0f64317869f08ae07247c4802508a20fa222bc0311d260f6434f862f0bba152c1b283590a7e0984201845687b30f645968b371d262f041b2835f05122cfc137868f08062cdc591854b0a7e114459984370c5229e21eccbc11d2600c42ee83cd0a960d940ca83590a7e065c1ec8b5100aa41d4228895b00f61ce433f85ff21de2d8a8dfc04b17390f665e08e93006217741e6854b06ca06541ac853f032e41d422883d921df18bc34f866504c207247b543d980520f340ca81971e9e0724012804921de015403d873b0e723d5c33f85ff18d2312c5d2843707b2101c63950ef9e9e065c0ca83cd0392009402490a9972605ec2038c0a9e9f00a48548c09180a2fa473ed0f31e9e39f2854c02900aa01ec39d87391efe19fc2ff8bf921e6312a83ac4031d2713945e08195032e2d7c59d8c65181a3a4c6238f8904513a4e02a8029086e01ec39d87391eae19fc7dd85a3101207dc7498b82a0df015439f85fea02b06540c8804905aa04da4b9cb511822301c63b8b7492c70a24612495b805200bc5ab494f92b6258c4a7829512e5258e149829712ad256e4a589630532256a647c5fd1f95322e2ed90e8990b00b40148b4e98a301248d44c0f8cfe20245c14bff80ae3f248374b8198e642446224b438cfe20b230bc05721dd13965e08b430c2e2e045ae8b5b0d2e32146478b4f0ba200b46458319103218742f885f509ca303a5c0cb81237e152c29f8197032a2e047c48451006217a40e48bff079a0094628862f07d13a4e1358c2498a3065c0ca8b811f12186c20f8bc10c2e2d0c5c08c510d2e42a2628c197032a3e246308c6918861a346284b8197822d0c30b8e9323a247047a38e8d17021dd480a83190d2e41d463451c197822d0c74991d10c2e2fcc6e186972382471c5fc51c19782370c30b8bf316863a4c8e890750e763d5c85291c09d2700a40cb81930bee015c7e5908d1b8639ec8ec4bff97822d0c30b8031032e064c3418e9300522ffc8df91d10bee015c6418fcb1b86116c8ecc45d17f22dc48e480f9050a2fa28e8c61b0a96151429f8549219e4234746805500a2014c62c8c0716fa2ecc6ae91cf860608b28e5cc4119062fba8dfc61b032a065c8574bff968600c45e086171d26186c0ca819717fe2e045f98f89083d2e068468e8d00aa01446398c0b17562e025ffc0311782185c5a18e930d0640545ff91bf17f2370c8e3c5f31a5247062008bee813b027400351bf80622f045a186171d262ffc34190a9879a06540cb81c91f1200940248c51173242265d1816d176131461e68c51102a3d5c84490a502da2e8c5da4c51a12243142f885f509ca32225ffc683202a0f340148195032e18bc350861120ea1cec18c8f5710322ffc0e485e91f1242242e48c51214a431482a85f518d61acc6365089832a065c0e48f89004a01245ce90a5173141d60148e8b00f601540298ba3175a2eac5b5501584963d1c846877300a2014c3c9829d04d62e8c6128b6a9d271a0c5ae8b5b190a0f346478b4f005a322c18c881921162d440e58e9308022d5a749c68306b214fc84890c516c617c42fa862f0d4205046074c8b80f6014c6454c8f990a0f340ca8197039200940248b4902da322e5d18b4a990b06540cb8b59190a17dc02b8f8916ae00bc84490c4990b2d3c5ac8c8380ae3a4a63bc08b0e9b11943a64b4398ee2ccc30b8b3916462f0459b86971a5217c42fa85f716862cd4272c4e507fd31de5918bc100620d940ca8359032e3e241308b2b04963a3459f862f18ee1a845a24c8189ca42a263bc5e7079606540cb8665166e1a5c45b8c7187c6009230bc03118e2185c37a8c3996821c1c5a24b698c223dc230bcbc1006206540cb86fb0dea1bbc30b8f89181e2da45b28c3917f64234746805500a2321c6098b89060a3572607cb6717fa4234746805500a2322460a8bab17152da60cb81951f120f2c3838b6917fe42347468055181d185e626870718a1183e30b86130c1e305230bcc890c2e3042638c3d30c36319e27f841e98af015c1fb4c4998923dc46434c49981e1c1c6474c0f8bca1acc3838c8b182e2fde3178fda85db06540c8853f0a9204e41768136974706540c984e702c52e162e785d1183601345f54b6183d2098259ec195032e171480a48a1832a065c83a488b851203e23a4c17b1729115e228866487d3077c33240a1832a064c0b1403180622f0204fc0a10ee900c6018835906ca099c2a5853f013e2d841f4845718921d2459e803f237e02146338847886e25423a4c09f00620fa46248b61004e1d245fb8049111631dc4508847170a3202423cc25050a211c6074b858d1a17cc6948c669143027c01883e91892009c5b0874917ee01244458c77170a3a2c39d8f57214a319a445cc490e922fdc5d1888b0e76) (ReplayFast.packedGroup 6 0x2fba1ecc5c106b20d9422b8261006216cc2a5853f079611443328683014e2f041af828707b20fa48eb90830871115e0538005178200c42a58365032a0d7c29f819703923e2401f84511142009408d8269050e0f641f491d720361a0c34f843988722dd4602845d00ba347a21cc60504da2dec6948b8287d3231c465843708ba2dea1eccb51168e117413688ca84d300140448f4482370f345e640a7814e022400240a79e8a30245ad800517820d940ca835906be065c1438b7f04da21344258025007e09846e1824b129500165e0836506be065c0c983d9000a314c0538c6902360a2460480f904de04045bf846512bd046e0028b3707b2314c02b845717822d6c2728a53032a065c0e5811b1b8608646188269004a0f2c6458c4284d3015c125807b21d21cec2ed8f7f18863fd48df411b978213941ec821514a5029e018862f178213941ec8a530d3e181c33d8005166e314c02b845706ca0d7c053828702363022053c031178213941ec8a5306ca0d64053821504c1029e8418b451f6d00161348457014e2f0427283d914a600c41f48005087210dc5ac892f108910e6620805708b611746258b7b0c5e1a7c303867b050a046c6024005814e09a422b83e908de2f0421884e507b2294c018854b06ca06541ac854506be14fc2a4819703260f2c7c482612106211440890cf18b2092c21c84610f221e545be87471efe0c6407c81d300f60a2400281cb014a009408f804b173520462a585450a7e15240cb819300ae116c22e8bf91f02092c07c807b04d62042422cb2d16b1115e0ca8197190a3e244ad43e984d20f641f48b59178200c42728a531f9617c42fe906316c50fa613480a708622f0427283d914a600c421b83e9188223745e084e507b2294c053843707d2115c1348c410062212434f884490930d641b28261039206540cb89111ed5115e0188bc10d061a3c8018c4a87d309a40148bc1014e10c427283d914a600c41b2819506b206440cb8f8904c2420c3148cd10d1e2fe462c80571f96168c8744269814e10c45e084e507b2294c0188365032a0d640cb8b23166a10dc5998f8904c22cac841824b167e1a3c22d83e914b1029e0188bc109ca0f645298195032e029c591845716563e245998269093f181c8314269966a00cc0cb8193167e1a3c22d85fd18ee2d0459287dd0fb603e47ab882504d609a47dd445786b20d940e88261014e2c8c5e0824b006213941ec8a530a9606540c88457164e127c8418fb700963ea409c449f966a06540cb8b3f08b6293c45688af213e3eda22bc35906ca07441308b231782092c1ec8b3509ca294c018835f032e064c08c849f167e1a3c22d895308ae222c080449f86b20d940e8826116462f04125803109ca0f64529854b032a065c8418fb707963ea420683e316720094458849f187110e60cb81930d1e212414e905316f9029e5e084e507b2294c053843916b12cb622d8b628873015c5e08195032e10e45a78f8912b62d5c03d873b0e7a3d5c3ef8fbb1682168c5b18fcb125f11744978b468873015c0188bc106ca0d640e8802d04c201ec39d87390e7a3d5c7dc87df1d022d5c5a08b6321062d145a890bd0c0a47245a340a7978213941ec8a530062152c1b283590a7e00a405381d11cfa098421c84511882237684188459cf6312a21ccb2d1782029c1ac836503a209841ec8191108a26844a888a90202012c1f38a51087223745cd484587960d641b281d104c206540cb83e3004a041c42248dd8052065c0c980571cf643a403d85a30e763dfc0e980f9239204a45c98ba503fa3572053cbc109ca0f6452980310a960d941ac85450a7e15240538261219e015c0148e7b00f62fe439c90831f723edc5a28b30814f2cb40148bc1006213941ec8a530a96065429f81971f12114459d8215043e301c617805500f61cec39c873d0e8e19fc3c980a70bfe237259dc02900ae3f2402b854b0a7e065c0ca8f8908a22cb40148bc109ca0f645298031167601ec73d873b0e7a1d1c3c980a711bb08540e48195032e2034317869f0c0e420c33d81df03ba09ac01288dd065a0a6a59dc029167520362a583650a8a0d7c29f8549032e064c144880c96831a3c22d84789677015c10a821f180642f430291c916f12cc602b8bd6965b2cc439c8fb90cfe1cec5e0824b048200a401884e507b2294c5968b3b1cf62d045fc90831f6e2d145ebcbe9217a18148e48b70968b0f2c0ca8197039631c25a0ce7b1eae0904014854b032a151429f8549032e3e24228908318963eec2d18fcb08ba3e048e4821518212cee12582410a96065429f819717e23e24228908318b217fc10a8c06965b2f0427283d9165a294a598cbc1049613941ec8a531d0e2cb602b8055180e08545f84a53832a065c5af8a5304962cb2529cb5f1676319462a8195032e294c596d0af17e9294e52980570052065c0c98e7b00f643a463c873b0b461d1c0538b83239203e41428c0c94a7015c0148195032e064c21b8c471f122fd4125807b21d21cf42d187931f961174237908717050f662728195032e0f341ec81cb004a294c59d8b2d00962e84200817b18dd2cb65e084e507b2294c5af8b3b18ca311c0cb8195079a072c01280271cfa2fd40248ba1083e3d84273816d176d294e1ec803106ca0d642ee8a530c5e1a7c10a82610cca100c7db4a5387b2)) (q (ReplayFast.packedGroup 6 0x1ce433f9097180e0ae43cac00517b6184c0ff901b0d42317215ccb7d0572314a08dc11b1092001402787950bee29a4592802900f63f2c39c83191f72206459980a7009e01c45b587fb17162ddc2fb8bdb0bd20064333862f16623f6c5958e7296670014038845d08ca2ed4598c5f7009e0fdc26580170ff62cc40f8860f17b6310c6348c6d0c5e201c63586f7210a30c2598c1f10c1e17dc5ed8019218a1a0c599821116612cce3078bdb0dee3122598c6831ee230da592c5f7168e2c9439c8fb91fce11745ad4a6994d200a45a98b4716a2037c5ad4a6980f2001403b85f7009e064c03d87390cfe3ee41fb84cb14d22dd478a905894d317dc002804f00f61ce433f8fcb08ba307c2fb8fcb08ba425c6044795800a013c6118b5f170600a403d87390cfe1e545db8071181a1814404479597b6308c5c18b5f000a31dc63c884900f2050c03b86130f2a09ac63f862f0d4219e23cac04f005201ec39c874b011629a406e411b90920014027836506be321403d873b1efe046c3ca81ff050d046e62a8c1d02361fd45f84795800a01e41148207009e3214424807b0e723ee459885f71f961e545938c83164642343468b628f2b2f6c317867b0d06320c3ca8dc29663001403c8229040e01c40278c8517b601ec39c8fb90e763dfc00b8c2317ea2d7c5c18bb721e643a463b87fb188e176463c8c7d165b43b463d4b2796e242045fc4b23983a2ddc6118c270be625862328fca9093001403c8075109208a24a5cc0d18224244602484980f2001403a835f00de0d941438101164601bc0398075009e25845af8bb717063034424894a92c3013c03a807300de036c0c98b2723ae25044af83fb12c22cb40a58b6a965b2c9423087391686304206dcb7f176a2d6c6048b250052022c13680da964f005c5ed862f0bd2006430885c900de01cc03a804f0d2e2c9c5ba8b6b168e17e4014807b0e720c6433f8819206e18745c58b2b8b9a1acc5c44b2780ea2c9439c867f212e2efa592ce8b16992c8e1af800500de0d9403a828700e6005c5ed8c0116ee308c5a98baf183e17e40148e771d16309c39d8739063218bc3088f570cfe20648529037183630ac4038c290b9a1874341867894d31174632497392e6300252cc4bd0dea2fea529c27908ca29a44f94a4f801200ec0024a3786b214fc33285e50e2d258e0ca81970b82170c012494b80523a2c04580db81b61ce20f9cfd903e51ede3db81d6925f12dc36848fb832a065c0e58075004923762ed80390b533f540eb414f8a96064429f8197019e0324023844e81b7071c3a5867f03ee07cc06d85a9029e001a465c5f91d212326136895c918f01bc61248b5801203e2458d0d51f7522be03680f8915b307c63485ff181122a660f845b1839211e78883ac8e8f064c08380f488af029c15cc46108ba3162134c7870f65079e2308b62814f152c2a2853f0a922dfc7c0845b16f9021e0ca8191209101061378fc70bfd00c612786930539001600280a7010e00c410d8c648063001405381cb0082021c62185cf16b600c40f3862f0a9614fc2288bc106ca06541ac8197042e084c13082691b8639b47bf8815057200941e685b318a619942fb868321890ae66e18c3106b20d8c01e8083173a0b7415c894c810f001405381cb00822f040ca8197010e086c109874708ae311c5fa8845886e00cc12584e58bb6027e04f81d688af152c2a2853f0a921a5c22b90a51a521f0c2fb872f1e8e433a22bcc4117de17dc1f4cf470ba239a2043c005014e072c0208b571782086c10b821316be2d545a780870072173c0ca8191032e00941e68b590bee39cc40a8f571efe42840ec8fad092a0ad409f8b4883cf001405381cb00822f040ca819107d2085c10981e7169e2d7c5b18b5716aa00e42e89091102a3d5c7bf90a103b23eb424a82b5169200f409f41e79782001405381cb00820fa41098847115213940f38457023513962a58bc1000a029c29f81cb008211441f4835906ca084c1308847115200c42728083108a254a454c1cb032a065c3a3c3cd0e8d211e5ad8c6918ca3a346e14845908a211c445cc4108b6312a272c195032e009445485b30b82199445786ab08da1c7445a4457849610dc5fa8bf916e62d021f4c0050436029a134cb5b0496370a0f3c3e916ad029e13480a68237152c2a2853f0a922d6412590ce814f0d641b2845704c2029c0028bc100620d7c14384e50236475c1ec8811049621247a387750f82079c85291d483cf079c0204849970609b4606481197d209b45b843d98c5e419208dcbc109ca0d7c1b2828707b20d6422b8261000a064408d889f10d6092c0518bf1118a10147db4041832a065c1e580410049046e1ec8005032a065c08d8747810e0092272c35f06ca0a1c1ec800517822d645a88b4704da0f340ca8197010e1d1c01243d9814e00145e08365032a0d7c0cb83d904d20a1c2728b51168e117413688c912be020c01244e586be0d9413482870a960f641ac845704c2029c0028bc10a7e212422884e5086e2044445824b108f0214423488b97d242e45b8860508ba022c136907a902306540cb80251152204447d484986be0d941438195032e010445080250b861d1c34091d69023092c3cac45d16e11d1e044884a89cb2fbc5bd8c05049611741368a3688730d941af896287b309a41ec43e98496) (q (ReplayFast.packedGroup 6 0x30b45978bb086a31a5c023804500860f345ed874d17de2e645bd85d100a201ec39d83191efe20640ec861d057a17d42f98c4d189e0d44625474d8d2e011402183cd00f22f6c0c887951f6210c408280cf0482203439d83191efe20643fa9091218a2e442fa90550e99203603d805116d91e560c987c31eae1d0440a807b218a014402985f516d62e2c187902e8e9b2fe45fe8bfb06a318bc35985e51fb509de043870300860024338800304ee01ec02a805317262eb45d1817b181509de0438703008a010c023800f0ce2000c04d831910321d341a8805504ed0d4618c88190e763d5c1e68bdb180230144a58b930d2e18bc3089055218a304c2fa85e5182a1acc2e442778ba21cec7bf81d90fea0dc418c88190e7219fc0c4908b1196431c58d868b046209dc1a8474d97de2fac5f485cf0d2e17e430e47038ce2000c1e6808717b606540cb88fb0e0610c4225874d0f2a01ec39d87391eae19fc4068fb117de30140e4882d004a01bc41f4795832a065c0278055004a07245f4474d80060f3447d807903a208a2381c003079a23ec043807917b606440cb80d104be08a2338c003079a021c03c8bdb0322065c013802f005a00ac47d86710bce112c1f580d10802097c5f98a59172119c65f78b990bd2097c0f782d50455000e043807917b6000c31787950e06009c017802d005619c40c8819701a2097c5f78b910bce0fac25c841c8e531d3442d470390921ca404d8bdb0322065c629805700f61cec7ab8f7f14d20344120825f0fea1c0c4454a6988623ec43a648498e52212439d807b00ae2f32424cf7f104e01e45ed854b0322151429f8549032e179c22583eb01a2107425b824104be1fd48678bfb00ae17dc2e6807b09e239ca413c07908311ca65ed862f0012011c02288490e5210c405c88271eae3ec4620874d17de28de34b8c829093011402380090136152c2a2853f0a92090405b88271eae3dfc3fa90cf0e062fba413c8270e7601ea413c1970326015c02a8051180e2df414280ee8e53011402180470136064c394873b00f6015c02a80531736301c5d98179165e30ba394cbdb1efe1ca45cc91cb17de1a0c2e881d90cca0af42f28c4c8e533dfc7ab85cf21421c0c5cd8bf10e0b049c0ec47038b9e0f0c0c480570bee01ec7e5873906323ee440c83f716461c0c3828b19038a1ca23cacbdb0322065c60e80570bee046c03d873b06323d5c7bf88190f2a2034068804700862e1460d8b950c3a41543418c290e0e28da406c43108963ec460d479597b6090412f87f517d5046e0c881971019000e04381950322064c08d81cb104e000c4248c590be61a343ca90910b9e205440c8f570632428403d8495009e014c5d98161060630bc0bc904f17351e565ed8195032e31041e58047004a1e540278e909093026c5ed81890322065c02b85f71f9601ec39d873906323d5c7bf8fb910320fdc5348b21164a2c8c625884908961fd4595c24101a12c8e2bc85f70b9e39cc5918fba964b2c842bc85f701360624023804518962fe42e78e811ce62c8e2118e7e94d32f6c346845b2122320c4458047008a472a445c74d0322065c42dc0d104be370a3a6c44b1885000e0e58bdb032a065c0008027000600bc016802b10921a343ca874d107e01b401283cb23962e6412f91a9189a17347388c428f2b152c0c885450a7e15240cb90cf0f2a3102424c191032e312c3ca8bf8907f06440cb8b7b0f2a2dc2413c11b010e2f6c0c88197183a309c2fb849916462036013880c893330740e5806d057206540cb8027005e00941e58c1a8237021c5ed8191032e046c02a85f909323074613883716ee1d1c4548fcb101b00bc0168c1b17d61e56225825f01a11d1e02a8009004e472224cc11b00aa021c04d818909322c843a38009004e011403d8bf904ee20323a3c49918b201e45ed8191032e31a434b8c8317f2097c06886718896106224cc5f900aa2f6c0c8819704de1a342ff849900821df43bf85a50b9e090441383190ce201ec01380d10896222c621411b810e01e45ed8c01180e304402b868d19062fa42f4825f008a08ac0f782d7182630242e68e70810f046c043809c857322a47e5409d800a0d941af806d05120ae2043c83f17b618bc002811b00d601b4424809d010e31546068bb70ffa459c63e40879092046c002806b009e00243a3877f06321f2c03d895b005200ac5ac8b4b1692021c2fb8d2716b91d1e424811b107e02745ed862f000a01ac036901b22ce1d1c6038bb3206e316a3a3c005023601ac036804f0e8e1e54014807b0e723ee4085869718122ed43fe8c6c82172ebc3fd8c2a813b0014035806d009e09ac073809d18aa301c59290c6813b001402783c5013a2d7c60680290c0a39d204ec005009e01e40c88a69164a431c6008b51175a423434b802917d2216c49d807b04561ce439e90150f262e4c14e810b01392c96002804f0efe0c6403d8029169929a65ad8c0900521cfc863483f97b61a845f347958e8e00a43ca8c0d176e1ff463e47958be2320c03d873906323ee440c861d218a17343ca8bad107e2eea3cac5f10ff6349c5fe8c75189e32340b984b718760b5c8cd474796962d443fe8b66857301e43a3411b90920014027811b18aa30745be8b5901163a2c39c867f0e96425c60382b901ba09c43ca8c5885732df460e8b591d16) (ReplayFast.packedGroup 6 0x15c03d873b1eae2f6c0c881971f961c0c2fe824101a210c42258e811895062610a81cb0136015c0ca8197032601b459e802501f20f2c03d87391f7206242728fcb07e617f426584988313015c03d87391f721cec7ab818918d22c746218dc30bfa3a042ed8fcb07ee108c2318e7e89cb116c5ee4499832a064c24c8c890ff62ee40fe816a8933183436e411b80ae01ec39c867f023509de001860704ed0bb600c8fea813b2f6c001849f01390ae6303862f0d3e0d941af8fb50c0e1a7c3178fb30009027602b807b0e723ee433f80a10006027415c82ed0b4617f45b190e9042a2c9a176c54b0a8a14fc2a48fcb05da3e0422e8c6885db116c2328b7e85730fb44b991d721e1046e5ee85ff177d042e5ed8191032e032c06484310482097c2728bea8143307c04382ed183a000c08d840d183600bc050860902162282050c0030236103460d802f05da3074050849916ee01b4600860504ee0ae224cc02f183e2f6c1768c1d000611747e585fd20c6309a050c003023602842068c1b005e307c5ed808705da307402b836506be2cf44b1807b0e7219fc7dc8841180212645bb908108ba309c1f9869f0cf6132c87a86e289330bb460e8bab184e17f424c40a18006046c2068c1b005e0bb460e8c2b0c02028415cc2b9184d02861768c1d00ae2f6c08d8c1f0006103460d802f0216028461586010c5e1a7c7e5845d0cf60a145bb40a1985618040ca819318021ff45d780a109960fdc0b087cd05d21e0482c410b9856180402b807b1f961ce422e8fb916ee01ac085411b983e2f6c1768c1d000601e4610841702362d4c73d849f184d046e1e58bdb010e0bb460e80570006177403c8191032e046c22580d10482097c5f5807b17fe1cec39c8c2b1efe3ee430481d70b46176484d8fcb07ee30a45d788a909961acc6138f930c5e3f6c11242ed80061d1c17680730e510bb61e6808711f6000c0ca8197004a100c20382ec8e5305d45d7443988622caa176c1c900f2089461082ed0e91021e00480050086021c5ca804517d6011c60d80030872307439482191832398c3a3c40718411ca60438439183a00240028047183601145f585db00862e5401380031802015403d873b1eae101c81e8c20887300240028043010e2e545ed800300ae05e460c8219093e30046138439106e2dda381c73b0e723dfc7dc8fe70b4617f40eb8bf8810f000c0438009000a010c381470588b6323a381c219171e05e45e24277a0c62f6a043c277010e2f6c001849f0012301c0138c11087217f44b08b7484ef021c5ed8003093e09da307c6051f8109de0f88027001210e413b8b7d16fe369c5c3427780aa07c403d87390cfe3ee42ff88ad217a3162043c009000a000c13b840700aa182c0228043008e009c0048bdb010e183c5c8807b11ba1cec39c82411eae19fc74085ff0862420c5d2460f80aa01140138bdb00f61cec39c8f570cfe17fc307903d1f762fcc639843111ba0904841460f808a2f6c2d185db03ee2fe414fc26b20d5021e0438b9884ef000c13b8407053e08640bd817918650d46093812112650a7e0018009000a09dc0218407173e05fc10c8b9684ef000c0048005008642a2043c17b21123112001c0870006308c13b8c47005e0d44606860f18aa0a7c302805500f61d1c6078738853f000c1a88c0d00aa021c6118277188e00bc03c8bdb053e01ec5fa873b0bd2097c0f78f5704560b5416b8ba120aa31ea307c00306a2303402a8087184609dc623802f17b606440cb860f001201bc14f8b8300f62fd439d873904be3d5c33f80d120ae10c486c460f879a000c0438195032e183c5fa867183920114012460f810e0d440018c0d1846015413b8c47005e01ec39d8f7f1eae176c14f90a103b2010c0938ba086a3000c0438c2303260d441e688fb00862e840bc860f186a014c5978bb68c1f000c0438c2304ee311c1a883cd11f601145fa85db00862e840178bdb032201ec46e873b04823d5c7bf8fbb214241540ec8431092a31ec15a80cf0bca1b442df87070cca01d403c86ab175604121a8c277104d0a7e13b8c470bb600bc0c8819700f6237439d82411eae3a14068427797b606540c881970796179c023844b07d60344120825f17ea00b413b8c0d039623ec0128c55009e01b4038807b17062edc39d87391efe3ee40eb90810ff6176463c8c7d0c1e2cb213bc02d00f2015403d873b0e723dfc33f81d70b46176440481f718f62e0c13584b7118e1072001c08717b606440cb82770006009c017802d0e51000e13b8003010e0a7c1a88671079a23ec0238c4286a3013c03a8350853f09dc001829f0e06013c1a8c06f183e0d446044703853e09dc338cc0900aa307c2fc91c906a33f3c5bf429f80060f3447d8087008601142e7870500ea09dc03c8bdb03220a7c39d8f571efe29a41a88bab1b861fd41208f94853f0f3447d8043008a173c382807500f60a7c5d5835198d242445e0429f80a22dfa13bc003010e19c43818009008e010c022827717821a5c1a88bab0e9a173c3829091218a2fe45d285f502f2322461b8305201209ac3ca87bf0f861e4c397829f03b20e9c7bd4795a12241547e88c8719022e02382c0090326205440c8f571efe0c64850807b00a61c145c68b2f17462902382c70511a11d360c98bef1732174462585f30c3a20547bf8fad02da))))) (q (q (q (ReplayFast.packedGroup 6 0x73c5a14b6d8a7245125b5c23906cd2d060638b4096cf06541548f18969b03b45a64b65826246423c3c7870ebd2d8e095813100492d7e78881b096bb3ca41d74b1d8aca2c725adc3910662211c37c4b5987c2114a5abc381201d2d5678881b696a705340c14b5186c20d5c1b28b3c969f0d841ab82de969b03ac0124b4b837e3c940b34acf959e052c5004b4985561afa5a3c183168b1d543da4b43855200923b5cfa5072e1daa5a0c56d03592cfe0958024847f10a4215823e967b3cc468c836696770e441c68a0094d70e3c5354b3980de106a59bcf2907612cd60ee822894d70e345354b3385560d9a598cd0f1a2a1bbc6864b2f86ce3cc411c85c896330dfc58c4b2d908e3e9a595c04707d52c9e00d8166964b3dfc0ea4b23883e40e420a4b21846a0dfc0018f1d04c12c761f0844e9637025411f4b1984c60b1e16383668f2b15a43ca4a69891212fa52cc2390c75293e39a83ac94830e440db4973870a031c13349638e6a0eba4b0c3a106cd183e0ee860f05b9256e19883ac907f0e0441f494b83ca08b2499c2351e1123ee1c081a891a3077411641eb86fe07ac465c23504c5232633986750b91231e02190ca915b0dd488148a98aa2458a450c5f71ce5222e005902282171764085485d81ce460242dc46d2349214e2bd91bc909f0dcc88a448586fe44aa01bc0371cbd063e1e48484811b063c046484d86ea2042425c0391d01212603190f089e718442794841870a43ea41fc569221d1f9e0c887e688c717a423143ed859e0fb213bc5eb04ed20de1be916e905b15bc8bf404d809a407a413c55308e6163a408c55b237520362ad90ab237520262ad83ad1e5246ea3fdc55506e6144c2c687d723651efe0d591b101991e560d481ab011e3da23c1c1fd202d1e0622784530a8e026c263811903351d360a48f008e9315cc2aa858c8e8f11c488b473d86620ec2394cf9b03691c0e1ae835304c51be62bd814b03691b8e38f8f5a8ce31604391859c8cdf0e7c87a460f86c20d542a4c1dd04c513961bf911105bd12662b681aa88f3198c1e04463808a097c0f74449888611242a644578bca2fda21cc62d0cdd0fce10781be87db043c7be42b980aa431a13bc04b1a2d079e01c85db214106260338f8a823706540cb867082170af40ec409d87ea07da045c06b01f10106023841e8007000c5948089149e2f6c0ca8197010200147fb844b0116072c01283cd04360102045c081000a064c7f98081000a293c5ed811b1fee112c045819706ca06541af8287013a2044425884d004902765ed8a4f0102001408d8ff70862112c0cb819101920904045809d032a042c04f83cd0816311c62180250d2e2172085c197032203241208ff708622f6c08d808b013e042a020cff717b6065c0c880c90ca60904218811b013a022c0208bf5188e027e2ed809e823706440cb825f0191042e6208c43180a037c5bd40418322065c0658431019209040ca88a10082009408d85cf013e042c6e1411b9886042e34b885e80833d1402040a780c6183a04fc039013d022e5f58c1b0072042a020c1cb0082214c22b80a70116314c6348063106d028601c85db03ad02760c8819701921974065408b98122dd42308c10810f09bc46a4003813a000c5e6404186ca0d7c7da40038116021c00183cd11f6100c0c4804101422f241e688fb032e065401281c902360644017807b0e763d5c8e485a31f7610c4068824111ba2ef208dc11b1809028602a8bbe80830f3404388fb008201540288b7480830d7c1e6808711f60d9414380a1032e06540c480250392258c045800317b6100c30590610081046e0c8819717d2046c21c88dc8313022c0018bdb08060f3404388fb01420d940c8835f032e013c039806f050e06248eb804104be087c068843104ee00bc03d873b0e723d5c33f8fbb03ce168c38381f7182d09de5d881731859079e0178fbb0b46175c0fb8c128313182c83540418312010462188ad005e1cfa0c4c191032e2fe4625802d11ba01ec120873b01a23d5c74140418322065c347804104820344218811b0bfe1df43bf87df063211e403d8461005e2dea08dcbe9180a036e01691c51d0101060208be911ba3012045c09d0142021c5ed800300f20d941af80050032036c08d818911f601bc201808b050e04047ef908323ae3d3c4af81e7168d062604380a1013a001406d804f17b6000c03c8b59005201ec39c867f031201b460385ff093e31620c4c36506be2df408082b918b2115c1468d008117021c050809d000a036c08d804f0032000c03c836506be23ec039806f08060a1c080895b00f61cec10f808b169605cc5aa408b86c60d7c1888193031230145d68b75078610dc045884f128a1e0c4b5418984ee05cc5d8818916d509de6168b79031310dc46440db809e006462988fb00e601bc06d411b9f6e10c4002804f013a02840018bdb08062d64014807b0e721cf433f87df093e013c62c868f0bfe11e4603806d08ad02760438003032a064404e80290056046c4ad8c851692103410f8b5d16aa09dc09f82db031109de001811b013a00a40158b4912b610345ae8c85043e2d5425e81898df22d9208dc09d005a2ef45ed8087013a00bc0c8819704be03442258bc8813b09dc04e805707da02840438003023608540c4807b0e723ee459383f3014e115c8408c6887e7) (ReplayFast.packedGroup 6 0x415e1bf912e9ab701ac6ad480d86ea203282ac3e71f12009281cc36f2071412682480d0a09f0e3c1c68a6ea093006c09c504186ea068281ec0130012034281ccbe9034140de2bb85731459408e2bb8948a03f0e4437c501b80e2404a41ac39110693d167a2858e9657112c595501586ea067a807c3830e3540262c88f9d0761400e00d800d01993fde08881389fab07247ea4ff58ade1c6a04ac09506cd2c6e58d89609f13122c7c4496183262582404c37510113fae32d8c389fbf2d8c0d44fdb86de06827eac1cd04c53f3e31e800292f3154c2a889789f8f15bc7a1808f0f7d25464a8896e9f83173c8e14fb787062f327dacf1118293ece3d587b49f5b25644b2829312e93e6e1c191a10e353e562b5844e97470aa41558ba29ef707247bd4c5598aa03427c9c0b900493e2615490ea9f0f15dc8c581b29f0331540654b2f86fe2cba7bec08902093dee0e582249ecb03440834f618eb621327adc37f22252cae2f38b2a9e9f0d6c1a982e49e8b1d8c0da4b558aee462c0da42d187222d52163c2d1058d2d0e035806d062125464ae829312a125067988b4306cd09c6138826d1bbd126605e8498927f24fc14989409e5315dc1c88f1d8b1e1d8c0db4ea3908e06da297c7ad0a5a14bc3d24d6b8aee0e448c64cd799a6335c0bc8d6a9acb144c37f4cd39d46334c0bd8d64964f004c5934f19802a002409f4273872e06341394e93909a3ca460a4e918b8a16cc3684e8b872228ba3c3c0a30c821e1a62dc5671f461c5a567c6c518b50bce285814b18261be2139cf0f0f3e1e940d8827305e528a65148ace8f430e543d04e858ad206aa741c06b02c503be0778c009713077c5c44c1f860e0cea54dc32f06622a6a557c00b183d03c6005800901e103be00d801501dd2aae0908aaa8a0b2aac2828aae8d771aec1594151872a0542740c18b031a26625a0c3851681276608f89d89cff026c7a14e7d86d60b0a2d5c1c70b5607d25c3c1271e3d1e863b387a1170d39ee1ca8ad29cef08c41b887269ce719744b94b87854a0c845c34e7180f20612736c5b9208139a6005801b0279398e8ba91b102790ade1c48cfc84a71e1439382b704a511e61c384789cbf084413042f5854a0e3463291b705e903160ef80c49abb0e1c1b34d1f822a153268cc5eb0da1316e1b98c5b18d1345e30d807904512d4e2858b5298bb0dcc08f8c5d109d03160628260989f1af424782b29387270c627811f1b16351c81790269a1f046415f4d01855e0c4a668c1fd191f0e7c7a04c8d854a0c7c8dc4c8b8b7a170c33b4c89803600340654c8787324542353c6290d4d276609389d8990b0cac5f4884e990707240e5822698b704a462d4c81873a31fe1bc83bc98fb0e345694c7b8296060a63cc399066e0ee263bc6c505852fce336846a90230e845f94787a2c21e1c4084c758d66466c36f4c73873a1b8a638c1fd1e6931be33783610f053046608875c98db0cb41d647558eaa1e72184c309050d31ae156836698d30dcc2ac8129033d31961c683ac98c31d6c0cf4c5d8eba1e6c15f42f7802a04da0a8c1510af60bdc89c81b498b73d241614c59980a1c9262ac04500860b72629c6d51625313e5068149157531361cd86e2989718a41164c499fe6311e037806508313116004813898870e0c00891a105c2012416f4c41851a0a240368ff2987f004c00480cc9877007c00880c898730e0c36785670e3530de61b8331157530de1928aee986b3db40d44c3386ee3fb2618c23b01624342514c14d029228a2617c517090e30b61f08f64985707340e58288985308041454c27890e145c2b283e1097d2dce3938b72984b05640a98024984701c41434c218aca3e1a60fc00901e52fb65f6882c96cb15b41c08b64983b1b548844c1b890e306628b84c2982f123c2a641e3870204c40f14c1586da0eba5abc6cf16ad304e3b38c118ea6060a59fc83f070206442b687e711162cfc47d4c0f8d82046478f4c0d80e6059a5c5c3a11715258615389608ed708c43b54c0b8306302608c9174975f15ec2828bae847f08fc1b34c079e1e3e945834c058ad6196438d4c038f0e09520aec15d06213006035816097fb160c0e14bfb8a6213725fac55917e92fe621a884a97eb048428884ac97e7160c0ae81c297e30e4c569476b8cda1daa5f7c48f09f12fb616c917497d71c947d54be99e520eb2394c57b0e512f76392871897af43e40c34bbf8ab22efa5e6c56f22ea0b6438d4bc98c3e1aa25e2c55906de2efe090819e97770dfc16d825f03592c661bf8b1904c614fc16b871a9773048478f4bb787d63ccc023826083d30dfc0f48b88976b16ec2e08676972b0dfc0f48b9497670e741dd4bb186fe1b343308714975f12043944311854e0c425d6c1bf00d6070213ccdd31a0e09e46f94bab84de39425d2c06702c12e8e249854c97431d8478f4b9f8cda2c1a5cec79f0eb12e6e1bf81e902620b725ccc49323692e5e0338166972b00ec1304b9387363c325c8c39d1e192e3608c82e4971705648a0465787463c620f5c65703d52e260608260970f052417b4b85828606fa5c1c0c716f92e061c683250759192e11c82628c931c946fc45a58c9616943244b7f81362df60ee826496f7197413241419e4605025bcc7251c11078e0f182dc96ef18f4383825303a20b7a5bac65907812dce3b281b096e3)) (q (ReplayFast.packedGroup 6 0x13fc0b589250d0621ec2aa837503421d6c40092010b190bb61dd8bb50b8216ec2d983cd0b8a007c22884e1187638a470e8e2f0c7e0bb42328d0a8c7f16ec01185c50736472478686df1cc638c428b892089c30eec34183cf08622ed42d983cd003200441e5801f1c1a387471784e11b8607bc04483391e1a30cc48a810489c3212c01c87bb0f863ee43a090811a1603ec8e68cc088a305ac21dc51312490f3e1e783cb08a247ec22943bb8b8216cc1e680110796007c4868a530cca33cc20c83bb1b86084c04480cd09c210ec3428ed519ea18fc757443b976a33e4759824f08751a16342885e89c32ed41e683cb1dc23bcc76b8eed1d3a3f0475843bb8b8216cc5298665121a0eec679890d09c21bc445f824d1d5d1bc62708a53121a2ed437887091d6510ee5da83cb1db2004400f88ab087602240668cf88e13093434988b88de313841e683cb19e61064529890d0d0a22e4128824d19e23aa481991811a5513861e585c10b66294c332890d1dae176c6798eed176a3bcc1e68ee117b6106420a8cfb1dea1c247918cf71d8e1bc42708e4c99ef1c2467985c10b66294c332890d1dda2ed4779837d07960f3420a80110b8a007c16981a91d6203447468cf699f71bdc76382171d62470c74e4cf394a624340b589251a720f2c1e684170b8216cc3328011003e02240668cf2877700441e5801f22be3bdc0688edd077633ea69cc865082617042d98a530cca05ac00c85c5003e34e41bd810522ea46dc2b7871b1f2e0b4c2c18fed01f134e6008801f01a2481a679c513176a0f2c7698ee71d5a3ba4679863f8ba618fa529c62914a524360b5890d1249294e5da871f0d5524561ce80f888cb119448a43bb84a222aa0b5c7210ac216742bf83bb1242008c1e8801902d616ec2e286dd2232294a1ddd187217a0df41cc83bb0666146c7484a53803216ec7b7801f01f22ed41e68eff1dca36e469c8a531d4148261d081bea40f104c0835099a132455a902c0f90209480e0748810976b48145da490da4062432902d15110c9480e2368914a40315d448a4d2386ee348a8d4d1a920d547fe48a888911d215d48ed50cb8a1e432a04fc24d013d458e0749162a3fb0e4485551fb8b8216cc2b58664a3f307bc11451f7905a12ec8ba50a9a1521642490c8f10daa24828fac11923e7026c0ce4f978b8216cc1c4912522ea19947cb871a8f0f0dd43c34d7f824235fa456c641115947c670e8e29099e364261dc3cf079630ec2b584509a7f05e469f51ef8aaa476a8f6d01f1e2242c28f5c14b1b3d215e42f847110ad2f5e5df812117ad20163e88804a3d31f3c42d51e7a2ea3e5c71f515d86d6049c362915d075947961c891e39f3a0eb27b0cf6110014786236858ea3bf19648af48958aea15dc44a51dd824e43c28edc58b0fae41aa8ecc11f03051d8e3b190c6a377126489291baa3ab15bc1c4915f16ea47528ebc3870cb61c528eac65b0f7d1d8663487610951474e1e783cb0ada02f4228515988de45628e8c5670f1b1c7c32d878ca397196c46551c98736471e19b90eaa3831c7c7d551bf86720efa8dec56d017a06b28ddc66522bd348e1998d22a36b0ddc8da51738ada45ca8dcc38305c1054615283230daa05427a6c3cf0796198c05f8f4ca36f06442b78f229dbb3b7421d8cfaa36b0a9c19982e0a36721348d4c7d70b21220e06a81b290f721ec44150cb8242432a8d2c8010b11461e43283cd0796459a1e8c561079e0f448c351918afe13da8c3c193230d463688d8d9289f315fc27c4f99873a3e628c5c35d04c13f0e1cd8fc2a30f16042a6518188ca24428bfd0ad094d45be16d82649e8b15dc1ca8f44a2cf022420b51638746070243dc47110f545163478de889c313848a2514d854e0dfc8a65151879a0f2c8e951458b76171436e51418b2e165479147e58eba1f9425349078a26163247fc90711fe11cc488490788da11c448342ed85da03ca020c03b008144e62d685b70cc941de83b81f88b53015c01685a8a25f174430e512b86f644323eac5d30fa9446e88d8d8f09a2389288dc4cf099a3672881c5d5220543ae1be83b6a193174445050bd8ac242f27e9cfd31f7513c62fc869709e13f4e7e990ea9ceb015473a405d80ba117486447d580661f5288ac02f0ef1444e16d8462a223118c08344f18c3a13c487547cd8f9a1d04875510f8b5a1b72884c4350ba622c423e50bd86fa42f2881c24d03ad016e02d826d01390fce18183f2a1f70dec0d250f98c0e184c114409d8bf20272184c361061143d60908c11177d1dae06c876aa1e716041ce81bea1e305247d38321182543be01785d32141208605e845287bf0f7c41050ed805a01ea875c05500f53f8e3028fe28c7f10ec019863e83b700e40ed4b5d96ba3c0a874c37b1d0943662bf912687bf1f041ef4c45802a3112867c0bf04c9432e0ce87d70b15431e2898590a18b05241ca8b54a17b1c8438b50b98ac606b2857c37d0e420ef2855c299182942a634d909f9056201284dc2990755422e1d68f9d0b2142262aa893ca10f0df438f8b74a10b161c392463b8c9e18ea32fc65f0d961c6a636c36b18d941ee06c911aa0eb15cc283858c9ccf0174733488b8322222a5d9c37b1765042e01a810aa0d70dcc8d944f380e613ca832c365000618f41ac8266a0c700b46e150618b5a461a372c0390dc9) (ReplayFast.packedGroup 6 0xdbc5ae4ee7839e072483f492f85b20cea48ec383125d21de1c788d490d70e7c18d486783263b9a07bc87f10d6219c07b887691570dbc2ad819e912f225c37c891c82bb0e840ae445d88ba22aa7b5cfcf1fa93b1e19a8ec69917072c0e6889919160a227b4c581037d3d3619388ec9e8b073c0e4811907060b9268bc5190b3d20161d687b10e62072c0e48513100a345c3804f238aee3e9a77fc50b0daa1bf23b0c36f0ec1223e447888506de0eb43d7875b12332f1448c488f87220e344474d5b852620325b9c50b1ab523d628890f491b7072c0e683a31dfd21c6438906b11b5233e2878cd8916f105c1118414914f15bc0d34839875a20e437f48999132227c4618299119d226644c88a7052e22da44cc293052a23d2064c0c91e462182064c0c9073a2264064839b11aa22ec11888e506e20e6447682a5031a0e741c58017004205840a48f451e9a03545d48b729e9b0e6c46a839911da05240108017073a05840e58d8704da33fa7a2c39911da05240108017073a05846c4453f8292367a064c1cd039e0df41b380c90a7e3c8e19c8f1381123dea29fce8d001e007400b81cd039e0df41b3800501a214fc001863d0e36152c2da85c7163a1b425decbbd049a2f0277fc0e9050d03260078017003a064406480049def07340e783791faa3f3c1b34ef58cc63ba61c38fd49dcf0e741be8f309dcb0e4444c4d5b8af6052c6ad4c8586e63212770c55511bd3a360c883891e61228e74683b090d3228c08f88689dbb15dc2be8b0685a30b441d84ed99db237241258df09db309441278dba9daf0a9483e428d873e08d41468191070a0d9c15682af0b6602bc06080249dab11bc8914ed38c16424a763c1fd1f1d3ade1468925050d26264c4846d12fd30ae1468c2b16793ace1ce90ae908f211c0da49738cc625ca61dc58118753ac61c782931d2518ee11e863a9d5f052c2848b549d570e8c07481ba9d530e8c6dc4ea79e223e92750c2931f7d3a762b98cd889531b142544e918a121d22746cf9d0b1939d685684a88b6708d42d94dcb846a3d9c2d9c2871e5e16cc1304dc18a220cc487a4b458c7a30e2402c187168a0eb221ec805087936e62c09035002206fa6adc3911827304c0da4d3987061c5a62bcf0f1f492ebe83d8fa48f6f0dbc198876197d22efa094c55902521d8212ec14b175d07e601680550f6e07e212cc25904ba0d9a3e6c6050f9a315a695c02f1fa533ee0478043002133e60e08cf786a606aa67ac6cf183533ce2b08581071206a465891b1206a06fc047801088af1b1c22b4cf18c5e18442e44cd98aa2163262dc57f216530ee2af859c984b011c59583eb0bd61c6a049c631012610ba008c0111e252fde008905497b700447ef4b2f80222cba5dac0111f352dc60088b70928300444a04b638022316a5a8c01116c52d360088c24967f004459f4b3d80222d32529c011167924ae0088b508f2b00443ca492580222fda22bc01108ad232600888c8924300448d749158022468a488c0112325243600891a091ff00447b448f18022452a474c0111ab51f1600887c4917f00447f748b980223e8a2e4c0110b9100960088024915740c402e489d80aa43b244ac5750ff500a60148e7491130a14082487b960a2a243368b1490eb182436e486582223c941a981a890bf0cac8f6485782420672378c01104ce098c0478f6a8bff0d841ab82dc8b8b00440568f928b83004405a90708b77362c65d816d1a8d16ce00885e917ed046e008811b000910ee006902c87a3136470f43cf86de2e021e6cfab1fd61c92008c01110c90f2e1b690b082d70e8c88240238b06458a00fc7d7177d0046044801122a205ac5da83cd07961c947298e1b1c4e333471983cf0bfa00bc7e5401982e637fa008c01f0b76008c00c80110b8a461c28d851907a2058c36e843b0b2a45048db836306be04e42ff443b803e17042d9843b2262474c8af91510cc910ee2b085bb0b8a461c28c86dd004600641e88163079a0f2c20c851b002204e437887171d2210ec4908317054e085416e46f18b76171436e835506a617fe18a89210877332c70381791aad007e8a8801f0bfe0f4421d45ffa2a22ed472983cd07961bc475b8eab1d4e17fc66c46f1879a38cc713868f08b6244200fc01f176a0f341e58e531c36389c666802f0e0a38ca00fd18722a205ac0118019003e3f940b1401f879a0f2c20c821919562ed41e683cb043e041400f8dd91baa32dc6eb8ddf0bff00bc382401f976a0f34378801f198232fc6648da71971007e5da83cd21da1ce433f801f1c4617fc6f4401f8032007c82988488de32ed41e68dbb1b96370c6d38dc0887705ac39242ed8a2638fa138c0d504e105ae1768865224a222421d889d0de2215c0b58925087622542c788010eb61ffc7878fa720d623c478588e890af2194176816b124a153c2aa855310823d3443a470989b237a2378c86514a60bb40b586f1124910ee4328a5305da05ac492843b0de33d3447f443b88760bb4892886488770e741768379076e05ac49288890aaa0ce421d91fe8d0b144c8d4463f87363d02138c27104f1138605d826088cb05247a244518eb6200486343bb86ea2efa176c8bf05da24ac84383ba879f2ed41e68e2708b6394a176c3bb0d0605ac49282ed079e474c42b43cf85da0eec34183cf1876026c1e683cb22ce))) (q (q (ReplayFast.packedGroup 6 0x8aa2d3ce070b4e0a7c03884428b4f186c03c822c853f083c0e582111c0e0a7c221c1731b390a7e028804b021a009414f8e3d09722dec799429f80f24272107c29f080238f430c81cb00a2012c0bf81751c0e3674086916b060600941078f6f167a469a14fc4011c7a014414f84bd0b990a7e2008e3d0b9a0a7c7038df71c6201440258be30bd609dc21885a71c9a24942258f8508863ebc67684f31b3a014c8468b691b9e197462845a78b961a441088dcf005a09342d391028c8f12e43fa45a78ee63dfc40f88150c8e169c30e4b7b9116034a3fac6f51c7913c65de8de080a337dc278840f00a1025607981b9012901465e184f100a2373c10e8b7b1c8d173637a8e5489e3332c3fa8de11786391c6ab802b1c6213c42e685cb113b395472687071cb11fd60288dcf1aae084437dc1791c0d115e72c87071ca90a7e37d84011c7901460288d151786391c6ab803501be17446f0829f19961fd4726889d102a3dfc7a3810b19da395459584571c622e8c728489d9c8e227471290c91c61227606f8de11c8e307430c82850c5e1a023facccb01be3784723803503a21a4c8818f7f102a44bc0b685f31b3a39448e790c2853f391c14f8f7f102a174471888a111390a7e7a387f5220633b41208e4d089640ca028cbc31c8e2f6c6e785d100a2332c2028e251c62017481f88a080a32f6c6e780df1bc22f0c7238d57006a0144744908d053e1cec18c8ced1c9a3dfc40c8b2b0216395422b8c1d9ca217cc346912e853f2f6c6e78d57006a0a7c8814bdb9786391c6ab8c1d0056332c1098bda983b30746658213183a332c5e18e4717b7378484b877f0f9610145ed8e24983b2f0c7238d5702f2381c1088ff11bc12dee5bd8e3c97b701747184bc39786103471e4bc39aae10440bd8cca977b037c6fb489d880a389206fc89d1996037c7128bbd080a38625dece31177a345444e8ccb01be389420588451c8e33b42fc86971b492ef644e8ccb01be389471884590816391a44ecbc31c8e227470c85db00aa38c45de8d2b11ba394421884350482420c7264bc3913a38642ed8bc2913b00b444e8e470ba21eea44ec0df0806389214fc77506323a2206fc29f01be332a14fce31005a2f6c30280631b4e394444e86070e761ce47bf867f220607dc14f8e4c97b7391c2e880df19962f0e01687bb89e238c206fc0df1c611b9633f8da3212e345206fc60501be34543728e470ba222841f488131b4633b2372c0df1a2a2f6c676803b1b4603ec3b787bb0dca2f0a5edc8451787104470c43e98d2e0fa25dec89d1fb221425d1c68d0be6072c382881b1c4a014c6ce8cfb1aae05ec85384e71c792dee37d8e0696a70e247fa4b4b837a06ec29c8cf694b30034004816685f30c0c17c811692c706544789064925741ac3eb8e90924f08d43374905873e08d41438209070e2414478819518d524161c3839f046a41947c88dca91db0dbc7cf48eb865a138246acd7102da336a462c471218d208632c882085eb0dac17a48c1977a000a45dc56719e9217e1b5885e90af156442b46578326195a184c35b06111dae14a876a9133015474348978a2a316a3c0ce8d19e5197e2b5865e83b7176c0ed444786ba24aa049c4470125194e3298a5884a70dc41294565975a2d2a18fc5650f010bd618f82f4911f0e045ed436386c62e8a433c36b19191b8e1948c1c8d7f0ca45a9467b801e310a33cc3990dc50abe15786be868308d4739427b871e147c291846b04f61f641a0896289c3478c2c643bd98ae1ffa177c3870cc644720e6c2ef070e3dac0e642ef870e3e5a0e7c0bf16f507360e681cf010e357213ac8bb1dd222ec13a865b010d09d631e8003039a073c6ae40f7870a1382043c38b06a60ef443085c30b7a021c46d83a10cf2223c0c588c110ce0dbc1d687af01ee23546f98bc30396374c1d0838b04ea09e439381b91b120bbc47640f783320e2c1a981cd0392226477a8261013619ec07b488f90c2219c442886111b60ef42e185b5224a126444c8665179a3792043c35310c2170c2de85b50cee223c6f98927010e221489284990cca37ac3438df0810f223c4608861010e23141cf886707621ebc3ad85c30b7a19dc4938df31bca0dbc1de88611bd61a2c3438def1be2088c38381070676026c7a2819a911f21841de8353010e2304462839f10ce0e2c47584991dea22141b78725075a1eb4787888f2056225c14c88ba91d721841de8353118223141cf88670b8616d448488eb110a44947898665179923ae1c58353039a072444688090136098445d48c58b8616f433b81cb002e007407c88d5118709c468248c1877a23da43fc5db1a55219e18e8f128cf70a5c43f888d120903de44688c4810f37e40e58de310c2170c2de80f711b619e40438e5281ef21841de8df91e260c740e58de306a63e6c1c585c30b7a073400b81c9003a219c33d889901f2394c23c826101ee09bc462809b118622362ad903890cf21841de8f13063a072c6f183531f3616f400b80210b8e0e7c36f833b02c239647d58d9f05e2223c475453f805a2ffa1dec53f077a21841da8f128a7f3bdc06443bd86fa0ef488c85c30b7a19e41cc88670396378c729853f04de37e229fc0170042223446081610a7d3e6e43085c30b6a46ea5e6cbcd06753e5e32d8fd49f270e1c8e54d059a0a344c1378d069ef7) (ReplayFast.packedGroup 6 0x3bc07d900c81df073404f8021107e03241f4856f0c52320c19d8e8d07120e7c13a87190e3a23dc8ba8b530d8204642e185bd0d0203ba13ac38901be15bc0e6801d0cb202243df40df804220fc8ba811901920fa41c48e8d0ade07340e5801703920074112822906760e7c06f8b530e321b0438e86a311ee03e407740df871215bc0e68017003a196490287be8043072c01081c91cc6037c11282291f6e1a945f640df8042398c0e581c901be0786314822681df03bc44f88cd06da0cc440240ef8396113413c40df9e863a340e680c903963edc5f683350cb21a841d290330515027e04f80c9839a032204fc88511ee110c24d833106de037c1d787af0eb637e45e081cd001e00840e480ef026e35144348e93013e078476c903909e23b820f0c6590e1e021c79840ef81be0dbc1d787af0eb637e45e081cd07063cc404381e10cb21c1c0778f4516b9078661c891881bf072413a88c106320e0c7988087092e037c4048909180a19643678ed903c240e206fc1cb03920c747a682270d4a037a18cc331001e008409b827506320dbc0e483ad10121ebc3ad809f0a6e237c47085550cb23b64820453784ea0724278824b023e3502278c36f075a1ebc3ad811f0335126e0078021039200740e6849b01a213c40438c8b1b762f046fc8f310e160e0c6fa81371a8a0af447244f18ac216d42e3871d204244cc32c8b750a861c4c48e844e8937126c00b8005039a003c01081c9010e3cc464583831bf2339409b870f1db221a46a2449b8e3a125e0e6800f039200746fc8dd104ea092c1268cef1c9e196406844578daa00da226c29304e9110e0e680c907d323dc772887711b621821eec58120410c6614c82748577144c7cf427b87021262107c4710cda036413d8f2883c315542ac891681df21f4459880d1205037e007802118720cd409c8ee6813f21c4481409d83c2232a02ec17702e6330a02dc6ab0c5e1ab2028c519205100de6fb805b1bc200dc66580511c3200bc02e881906323a2468a806d01de106420f861901bd01760778e4700ba083c726809d1c7a016c6f080ef1c8e014470c90911ca2184c01b8ccb005e173c30e85f71c4a01d4718809f00f61cec7ab90a519da0aec08280ef1c8e014470c8e31006e332c017809f00f61cec7ab8fb107fe14644c486a11cb10aee03a8613050a430c04783ff233e03e2107c09d1c7a016c6f080ef1c8e014470c90911ca2184c01b8ccb005e173c349861d0bee389403a8e31222a1f0c3a080df80f6027e02983ff09ce367204ec0ef00a200dc633405b81de391c01b8ccb00a2386401785cf0f7500de718805b1c9a37dc01b8de101be373c01f81c901de391c2fc80511c321a5c694820f08b233b47128d1501f6023c231825f00d240cc80c844d111d016e0778e47006e37842fc8df700a238642e786930c3a016c40a8d151eae01943ea8ced01f6023c7188779000241cc04e40379bee014470c8e31006e393421a809f057500de0778e47006e17dc71284091c7a03bc72386f508ad00de6fb80ef1c8e00dc02ec6971c6100de1f480511c3203bc72385cf0c3a39bc40984311f7238c421a8d291c9a33b401b84091c4a017468a8da52066097c6e7403780a238640778e4707d2173c30e8e311a5233b473788151eae3dfc2188e3d0dea00dc72a8d5707ba373c050824100761fbc044900287d3014470c80390577084c6e7429f85ae118a10dc2ad22e1083e0778e470bf2014470c85cf11421a5c4098d290dca33b20fbc5bf0cc903be0778ccb041e0a7c6f040ef841e37842f580ef043e381a077c20f1bc2014470c802f17c22f9410d8dcf01de1dec3bf8f570f9605fc71e817902e6355c6ce810d080e1ddc7128e551fc63fa42eb85791f76419c2118557092e4262077c20f1bc201540288e19005e471410d8dcf041e378402a80511c3200bc0778e25080e38f424d8e311caa0f742d185d303ee0aec72643dd80a238647dd8037086a10dc6ab8e4d222633b2077c20f1bc201540288e19005e3f241ee409580d6025407743dd841e3784424826b0ff23f8c7f483dd1c9a0f6472888511bed0f762bc80511c3200bc5f08be50ba643bc7dd84810aae108c29b8f5502fe137215dc26b041e37841ec8bab1bed086e278820f80a2386410d8ccb005e08647038df7042a373c107873b1efe440c15d889c841f083c6ab80511c32086c665802f0432381c6fb82151b9e072c74481731a2a367467d8e31108a33b2107c21b1996086437d405180a2391c107841119950a7e11085ea80a30f746e7820f199638c42078e3d053e38942fb80510886204c7dc8d2700ba367468a8bbd1bc2072c67d8df707d233b2221c3dd1b9e38c414f8e25219237da1eec05107ba395425e827718a20b6c783813a87bb083c665840f0fe90a7e10784051995083e1078e47081a38f414f8dcf043e05fc703429f89e2083c723840d1c7a05fc10c8e06841f0f746f08e31041e373c14f821100e2110c703420f87ba37841078e25146e37da1eec64707c2173439c867f057209ac2d3807900a2012c5de8dcf05aa01346fb8f07227a425c09f8f1907ba3452323c05104ee395437a8e3d09723ccc2f545cd8b9a17ae5de8dce8b9b169c02885ef05aa226467685cd07c2231a2e6c05104ee3ccc3238e548b4f169c2e6420f80ea083a2e6c61b00f2)) (q (ReplayFast.packedGroup 6 0x3ed47d243c5846a25ca1e1c12d18590d3e7b08826831b1f9443983c5110e0d3c47c891b1182239c0c687e50aaa0f0c1e488cf0af61d5c4008119063a0c9c3f188ef119212921e2c7e50a26110448f8487078a160c21e83c6888310f40c6834f11f21f942aa850706621d5a21ec8730fc90f161e2889a869f23340c687e5069e246c09088730af50d3e1e2889b0fca0d3c2c1848710e60f1e2b383c51136064c0c687e50aaa062c1e483c70b1a34843fd8801068a239c3ad819f18721b3c08c843d098e1124485434f831a1f942aa818b07920f1c43b891f0b1a34843fd87ff10020d341a2834f11ce1e7c3ad819f0d9e1b8c08c87f4878b1f942bb818d0aaa0f1446688790b1a0d341a287ff10022d54787875b033e04644278fa702de239c47787570d9e46d447c443d8fca18f4220843d1251233628987e4878b221c3f2818d0aaa0f12443c8870fc9232636087ba878b0f1443c48bd8b66401243bc8770fc911060c687e50aaa0f0c1e3863d0cb611023afc2d71e11110645e80a3109a11043af48c7866630ca460c18d079204a245cc855038122ce31887188e1f047c1978f20831b1c3c0c68922913f04644534891873a160c4488f98913b0dac5c040c38162030c01248998bbe17745a9443d87860f1c2a98473087a209a0c6c5130319223e0239000910f143448d48778ae621da442c583090e15a40c881bd19f2425413c48638b0621540de888519f115ee1e183c90aa245fc66c44db897615ea0c6c70f124606342a984db1215210e8f2859089b7218c443418d89b6221c1e483c7111e224c44d818d0aee34841e2c3c3078a210a449c5831f320e747a19175112317340df488f911e23e209ac56f090e1b3c09a8c18911f0cc44398756910b02a413c44db89b6247a440c32910fb0e34270487987920f1c0c685771a4121de2ba890e90e715d44894871891e05540958a7e90c745dc431486f8f9e469242ccb4b10ab0394070802490872f2c5e7840117b120661d18443037520163b683a10ad206ec0e081530a86170437988688edb03948cb44db89b6221a3abc3c9078e16343b687ff068a0d0c3d344db89b6052c40c891b113605340a188ef21be0e248ba83e900de1d5a3bfc6c11c691db61e483c709c20d2c1a68d208eaf0f0c1e28e0b0972387a2bdc4bd1c1d136e40c87e5110e15ec3b683c5079215cc26d8f55100616342a9877f0eae23cc480879710b11d5e2b983c50792136c7aa88030b1a154c2c887f30eae23e441f91750232060c18e8bb30e3e201423888fd0f2e2152402c32f11c51dfe44988910f2e210a3b6c7e50ae60f141e484db1eaa200c2c68553110e1fcc3ab83890662060c08c890b237a218a2bdc3c5079215cc26d8f5510061fcc3b6818d0af606d41a6877f0aa620144378873210e22044628878900b2014485879710c521a60e690788fab03943ea4845871215bc61288a7009609dc1f585e716a5206644383c3079215bc1c487e50ae6154442287e31f791f96387892289571f8c255477f87920f143bf47d581c207348b947d18d9e38d22e3c3851e0a02bc0d480c10b8d1f2e1c78d5a8e5b024c37d457b8af61f2c396901e8e1f219448f88631032160481291630fa21f541e183c90a16235c48d838f06621f94443913122ee45d445e890b02321c3c2ab8fb3094d21962b080508fe31fc43da4861864a1d82422d15b03511f563ea889b07ba24a2094c6c502511f961e183c90ab204843f28bc4903f0cfc37147ed8dc2115a3bfc77f0fda136a3e8c8f91d662062220c7d1088120663ea889a900f16042b1859c8fab201c3ea881511f1201e2b08051100e247a40ac7210b3d201e2bd901f0a161d9c7aa87ca900b06d41c888f88feb46d447747ef8ac6166a3eac51909fe1f543f1891f0af61f2c3f9876d203e1fbc1e188f9217a1b042558bf50232442c44347ef8a36246a3eac5190faa15f42bd890e8fab1fb427f891f0f970f241e2814b09b512b61bb8fe0895712ac29084ac85e30cc40c190f70df907e617881f88f8b1b0438047c38a2640223dfc335228d1eee15391b88f2b213c5ce8ed68eff0f1c1e487428ef72fa40cd4779870a02ec79747778ac21c6a379c5c10de602623a0c5810e27125c0df470f86da426a02fc03900bd1c2e05e856f0cb220845b684550a8e463c20084fc8df70644432854c8deb0e247e346f189a213346d546e5804a04dc09e80af1d09191e71184cd1c7117e6074828a8bef36ac6d784cd1b59003e00789048bd7003c4b145cd801e33ea2e4c00f19e1171e0078ea88b8b003c6dc428d801e0a322e1c00f0de1170600785c08b7b003c2e24011801e00422dac00f17ed169e007888e8a6f003c5da44f1801e2d8a24dc00f16a1125e0078b4c889b003c59f4443801e2cf20a0c00f02810fa600787948633003c4644279801e248213ac00f1229079e007891083c3003c48641cd801e23fa0e5c00f11e1072600788e881df003c3e240df801e201a064c00f1171027e00785c8804b003c012405f83ce176c730402180be417200ed06d0e2d005e3148b1e801f005c04f80c903960724746838900420e840078bcd03c1003e04f80211e8607340e5800f0392007432c80cd163e18a40104087817a041a00bc09f002e00860438e8c802f027c06480171d1a3d0c010883f01be18a4641833b073e) (q (ReplayFast.packedGroup 6 0x1c542b3919a89db198c7a58235073631041bc82631e7e3cf471a8b191e761b4410884871f863f147f982b300de01ac6ae854509f90a367e1820905190ace1cd823506f20acc79f863f1882397a075c0b31f3203ac48a8583073606fc11a83791aba46c449b8be30cc2121c2768c4f09be2edc5ca8416926f08d41bc893697c71c3432890fe818b08d40628914858f0b1c1304be18aaa432a5edc53920852f663468e2e979f145c5e744b5827612d25e7c0c907f2188c20d4bc3891a2f0a5e6c1dd05c501de101815f01020fec03b4b4d882e10740238b4c8437055c10d4bc38db20aba5e0c3790b063e645d681bf02aa2abc5dac8bf0b852e2e31180c896c71554592c55113b924de7a58b6304c51aee1b382ed0d7613ea498c1df1f0505a60b48c97197605f4661492d9f3202ca48eccd719a605fc0be8c9a8bd317a4805482386c208dc7c045e98b4a3bb43468ef28b4b1a243498eee895306547bc405b8d56016c34043bd9656107a193c2670bd20982176cc4f06cd0b5e01284a9013102ce0598974823b0ef41d940b3823a11e45c580b3023a09ac5e18df90d060ad412081dd0c520a746e88e490f22174459241db8482374413081db1656386a08ec0b31716247484240b3978215ac5c585a50cba0b5c27f811d21120c9c81182ed01ea16343ff88011e1e1d6c3978fdb01361154229854708520f8c2008b9b0db602cc5b684fc8167057c0ab80b28e5f24dc4988fa512590c9e27f83268b4b2f0c842847885db408c8448bb485af2f04218811d21122e2c15a824105da1a0c32e8e350a261b0471b85a510461cbc5e690230b1a200c39883310e0238042e582d703aa37125e6c513023a0c9e8cf904f064d2ed65da858c85db42141764bcba05e034a5e0cb8b17823fac5e1c587177b1c945de4bc1823a24f44c28965071e1eda5dec97b1c650c9e844893d130225b41b78575064d2ed640587351769183e1bf860e976b24f41e7896c97671854304841c97570e345024ba3871e2a025cec12115f523be2c388ee973715ac29b4b8b971625a444a89809717047449e4b89919e2612459c75b1002233a0a0c8b302812dee1c68c8496f32ba454e8c69138d2d8e0228ff896bb0e5c36b4a37832a305a4bfc6d10d6a13da4b3ca271e022ba249cc33b031e2de2059ca37016600921a8c3511272047c4b3497b92fe11c4236897a92ff25fc239897696a3107420b8b4d8bc20faa5a5c23904cd2cfe1c88c6c951f01ac7b6482f870a06a236bc5771e391ac632885f58b5e2d4a23fc6350687025c217418f86620ca40c7432d82be055c01241e983ba3c220c7c32f151d04764ba81e91e0e25f42c389190a2604d44b4832d06d6154c08e902312920e44270411d826a25a43608487092a15bc0c884cb0b0615342108981065a0dac2a9857523c213844008803068e0d2c1a6838d0f321cc416187430dfa1c0408e86b1031e17d441786d683d3144c4c28f0712fa154c4ba8191130215d48f087ff10163c3c39a81e912920e447d28c6d12ca25a478d874d12d907a67838583130215d44be855323c2202c39a88010f3225d419881e922ba25a20f4c97d130211b44ba84410662108c2ba85871232154c2b78191167e196c0f48965071e13841a2834303ba2df46908f09015e11fc11c90fe967f25d4392898d1d960a5c165865712c92cf61c2819106ce2dac11a8680966f15d44c04b2d854e0c6a51bca370049030605780c094ff0c941958a94946f22fc86840c1818209e24c4c53d013124a611a892892e700f44534971827a009405788a692c7006c24790fe92530e145c444a9815e12a2491c6610da1248632d8f2e92271544489491f855a357248ec1dd1f25246e21785bf0b6e1b7a48cc82d16a6196c39249178656143c27049158b060e8c0e081bf02aa110a489c55315f524461fd8416921f25f42368980921b11b44b8490b80de0092437c86f10b50b8e2ff912d05c524260ee8f2704ca1c1c5a743ed87da439c5a981f78b6207da482c3190515240e00a80090279240600d810f1d1d0a3e147846316a523fe2898e2890d7082c43548fd86622cdc5e248f987c2146c20b48f7866a1b82479c3a30f0123c628984a489530304012448b8a2212a21e1c48b078522a6362812711511ae635c8115092523be3928e3291d31984328809e91cf0cd40ee82a712c217fc5c58b9b046e04ac01248e58d8a049c73e48e3873e45a2191c2a506462b3a470c3e308a5237e1948dae91b70e3456845c7872228b22d5c5630b8d06360c685aa800f0634003480f831a203a395c18d0e551f0e1c287c291af0cdc63c83550f0523361bb910c882b105430a8b22818f19740638b5891930e3c54448c187263b5a0f4c235070a0e8c0c981eb166607a418c8b671855226e5b38f1b02cd221e43d8e52910315d4289888090330e3c64247e798a600da058cf530fce3ffc0588497103121e619c88d090ef15d45824873864a2cb23fac51321891f96289886c8a5314a445447c38ac632c40d4804307421d0404790348f4345d42e68f428f1b0e6419b904a8eaf15bc3c6473397da0efa2bdc57d0cda03647d287331da914ae3d08fa6898b147c29586cf1872131431e90fc8953049c25444a58a3a38fa220c3310f8510f619884e087930a5c1c78fa0841f0a5c1074327864e13821e3c3910526) (ReplayFast.packedGroup 6 0xa4c16844e58fca29ea15dc3910aea11c453c895f0a263e9406c886d1e1e13943d6813518da2a8a146c19d051a28620cec55305e211b41468885126e02548118947033a254c1c8836d057524de44282f108da0a345d18553125a24dc4c48a98955f154c21e4a999442296c2bb8a4f86da10f24c4c3890b0e196c05d89190166229c132826704ee17b411c862901122f3c3548e6d0da1256e2bb895a92a315d421e42b186de10f2146c28d12a22bdc158888512e725cc4bcc38f14f525ce4e7857506de155421ec5130879257e53c89cd0a260cc41c7895d8aaa256e1b784e092a30bc448782f1110a0ac4236892d126f2e8c2a98a8113ae1edc7588c851606296c7f58aa6925b11cc2368b088fcb03643f24885910a2b72486c38303c21c5a442c2f108da2b8a2c5c58b15b611b4570458b88e211cc56b44e58aa6154457c40b38b0e02cc05d89190cb62432178c885071224b42c5839109ca161c53d85130b52154c2c890c506da0dac4018a6f1476299c3a9873105e12216272892d0b160e44442458b89ca162c4fd42f1854e02cc05d8919114e1b0408c82d905b6462c178492d89ca29da45ec575144121c61b78f0302de42c2272c8bd071e13942a985551226273c2d4813506d62a92386c5ff0d82046417844e5917a162c43884e50aea24b42c780950e191396438838f1442110428985a9052643145aa836b14b62b240a184e5154d24b61c785750b1e1ffc4058f0f0e6a3e943538c6d13de27f42d4865b06de2df405d899c90e324b479480d910e22c22496c871146122f645e855315b924368b788a6918713c406486a116a522f645e858b2312163c3ff8f0f1f4a2b8a45ec58b1421227e0a181570306170444f44e58cb60a9c0f481dd066a0d7411c84e5062a1b6c0f047638aee1d8c7d34745846e08e421740a58e8a0292442c69b135d21c614b844090b3213452647f58ea6200c2c8472f86da2e0234dc36f0b53144c198908a8b17162c34d85a905621cbc4ae87f514a91cbe34d82b112ca1a6c15885a90b161cbc52d87f585261102397c5530aea4784386c80b0e6a2564353c38f0fe91a6e2c586a714f61a6c4e78af706de15541c785751f420a4c52a469b939e0e3c2aa8c850e1a1cbc34d470d86de15542ba858f079220043ad8f03154a2c047f58b9c8d4f162c38686a701651c362a9870d150215d48f088010eb626bc4268a3a8e1b1c344eb8eb114b51c361c785530aea478440587350e1a269c3fac29318291c361c7870c8d4f154c2c586a717462a0434d89d70e5f321455387b71fd62c0a353c5530b1615d48f088010eb61a9c397865b135e0e1c2c181931fb62f1404d8267046e08e42178937150d1cbe32d85530aea47844058735071e31b42c1870d136e2df40ee80b701561c0c1a8470d86de256a353c5530aea47842c387250d4e26bc400875b0d0a2f145338fab150d1a9e2a98575071e11042898331052e13841b789e48d370e3c220851306620a5c2c889d510160dbc52746538cda0aca2c5c58b05620a322d4d1250165162e56e8a770ad2271c289855315c615d42c591db10021d6c4268a9d149a3fac32d8ae916fe215a2b4c67d0b0e1c947298ae30cda2bc2276c12115310ace32082b286a309e40df41bd86da3a820d2c5690b06221405a8cf881d7160c43880eb016a02a442a813184f206f2075c58310e204c442c827910aa03aa098c38102620692159c2950d350ac62c181910ade0e247a191752362218c0958fff0df6258c04985f4851b025448782b0833b0a340ce42b192ea3eb4220428d92a211b44af829312a50676486896e81d707041ae898919f1032e24d88a6818b07bc0248045114d00ee01d8972812b02cc04a912901661c7c0598095172602cc04a80c5066e3cda062c0b3012a031406584ed1e6d032e06280eb016602541cd823506f225ec79b8bd306ce0acc00d800d05623ffc7e280cb117903ae059809501d630cc199828d09da25e40ce428d816602540758c3306660312075c09501d616a41468e350b5e466c33b8cd0851b25ec146835102763532146c0b3012a03ac2d4828d1f8a398a2d4d0230a26194a075c0b31126467c2d440c5832602cc04a8379018a03aa1dac965129203644c04095816602548e883b48c7f2524862896c8b5326144b4893d064625b21dac3b5016646fc1da809501660de432d91d70c7e16bc2d44653929226144b491dd12d916a634086a6833b06744a443b581661c7c04a419d8fea25b204ac0b306f202545ca80b306f2025463c8241077e1c347af8217042208646668dd11c92389c2e885a8812b0674059809506f2194a04ac095016606741da80f50166198c5e04653876e0e7407a419d812a02cc1bc819d0e1a085c10983b706ba198c131419d812a02cc1bc870d1e0e3e6484490230cfa194c3318e351186144c2c687ff10023c3c3ad872f125a0edc72e835b06ba026c82b8351033924b619c821106a247cc13248c387c22f3a386c67d118625922e1c6d91a010bb604f88e91695025604a8965131a26044a4857b12f907e630181f8812b467c059839d06f20edc49680b3073a160c0c98379067206fc5d68155012a0bb42e18aaf04f2025c386854c955f2abc49640958b0602cc1ce81bf125a0d841bc819301292e5667e80f4926f121c2b3854c8e2b15d4891463f8e32)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8240e6429b817624820edc5770aa644945a58a4d10021f3c57191751e86108c236809b087e18f45a98c511bd609346e1403f839a1b2c36380e704122412014c0290fae00fc22840dd8532110202fca3108e6431a01fc029095a0f2a014c4ad0fae033c014803f046a161c392893906fe03743ad8bb11f562edc70d82b5046a07747938dd10136017c42b899c81bb1ebc4008b4b231228141e7899c807f08d42c3826b0e4a24e45d187ff10023c3c3e78fab06fe0ad46fc82410aa607747938263013618f40ed885b0ede1dcc3a58793053a0a6c2398f011e5210fc0a3842501b900a60678235095a161c3eb839f04d61c945f38387001e35747c880e301ce0ab40f681cb004a17c4105826119de00fc6f1802919991f5e3eb84ad05e22b1c3eb8956958f1f5c2568ac705e328144ce8a11071a0bc2563c5770fae12b42a980cf1242026c5a587ff10023c3c3ad8fa713763f6c55f49578aee234c5a547d7819e255c4378a210fae139a4abc0cf095a21bc1e5c5770aa6241c3ff880110163c3c3ad873510b23c0443889a706620f2a42cc859138d22a64268a4d178a29721e5c84d0796271a437c39f046a0e1c490800f016e02ac07380250952086a256c0cf073612b48258b9511523d0c04d8513158e3edc31e855312ae11cc510857510dd2b1e45480cf095a2e54892828f0a263d0c04d917523620e6c1bd8191027a043c82f856f0322154c4b1857112ae11cc2c488010f9e288442d864113dd0a3e7a18135051e2c82454c0cf095a2e54892839b20962eac19c8f4301360a3c59085130aee154c862858d15aa200423987cf0fc62924320885b087e2a44563853111512c861cd8b2103fe01f4073828b050e43e411e867697571e342564b2186f643a47ff85c091a71ffc4008f0f0eb63e9c36b44ad819e2e54256845107360de411a8513146211cc590874288a328c4273847308a112b65ca80cf0aa612b4469857713ca209c28987ff10061f4c3a981fd066e2f3c1b0823b047a42dc5e090170db626dc0af815717552f3e0fe839b0cde0a2406a89d70cce1c525e0c32f09960d8485b9017028613d42748183030a3b0c74b81230f99234e289880e895b15dc5ca80cf0aa6234c2568513218a1634400875b0dad12b62bb855306fa144c2c688010eb62d241538333178212b40cb8c55000a057c8a94bc186660a9c11d823d0f06257c0af81570db62eae33d802491a715dc067839b0aa60de411a88d30a26163457c8b2198662c665b38b190c7a19840018b211666072c0738eb691a708d41bc839b0aa6231c00780d501ce17ac6ae8f91055a07b410582890cce2eac5538ab511a60eca5d5c5770ff52e8e2bb8b4a972b31340674b7f96921c7c6914b5d8cb607a25a5c553120d2d26427884d14852be63ff88011e1e1d6c7d38adb909e2a52163c09b058d29ee84f8588948f45d41bd8191073212b42548e62942f11b45104a138aea296a4abc893146124ee639837d0eae474432d899d144e24ec510857508da2dfc5f0493b933a289c4fe832318f22812051c84d0146300a32ad15f0caa1d5c062882d0c9a03241bd8f431ffe1704310820700fa08a20cec555139d033e0678a7b019e067457b893b08e22c0249dc0cf033a2bdc580867d125b19b471744e5942e11c4509419d819e29ec0ce80cf125a31cc272492d8e3e15542898913139e47dc71f44e5819e2bdc50c839709c923fe04a866a8faf15d43eb8a9891a71ffc3e98714915b4314523480fa18a26ea3e3cdeb1c5e09bc6ec4267997235140b68d8883db072c474826704ca08e445f81ed013d1d0e4ce91a913f91b5e4dd884d14911a367858a6689cf27bc426899c87ab24ec4268956819f067406783d508da154c496871f09cd19a60f08b4889cf28842898577218a163456488010732348c3ad8f5d154e213c4eb43d588e611b46398b08819f06741ea84e7019e224c07a83b51a6d033e1ea84e7012a033c3348cee8cd724f44ac8513236519a649e80a312b1139e27380f5076a342a273c19d0e3e0254449866909ce2a32334c93d12b21e1c4c643d587aa38ca273ca81135e22b451d448382422a1a1eac51307a911a62ba8a9887ab0f5428b8e2887ab067438f84e70b221ffc3e98f0f100219f42658e2f0d1a035447f8bd517a21d6c2a98adb13f615dc36b81b31502234c543833d028e108c334866b08d22efc3a183f7135e120c3e38845101e0f54706468d8e3e23fc714871f0cfa38bc6f581050d1a104c7154adb8cda2d7451048ff8b221ffc7878a8d14623e94584461794de43144fd44e7833a1c7c33e839d0b0638bc7cc81bf01c209e40138085198223fc26584e909ce00dc70e85fb0c2d2b5e2bb84e08ca711bc32942d7917e0b5a473c38511cd239619888e49533154c8f0471588da1c522d2c6950b491c3e1b9870e851f01141474a798a023a722e8c5d103b112b61cc84ac8e830e843a0498987222eaa490c387124125ce04a898692bf0e7c76342c79e6e08d41cd906506f20b1a423c391108d254e1948efe8167244c0594947870e196c38d40b3887a0db41b58a5501662a9249bc38f072227ea442c0b7020d0bc619885530f6e32144048a2713fa3fac4f742d186da138215dc38f12c90a361c68ad4833b067457b82f1121e15d4178819d110a0a3415d8973131229ec52a833101b2) (ReplayFast.packedGroup 6 0x1394289858d10021d6c30b84a9026a0bc4273871f1275139681b85530b0e144c3fd858d10021d6c42684e50b1629dc09a8a108b17154c38f8b7f1a4624ec09a8a6689cb2bb4530871f23a2348c28e8aa9027635fa263c13508ae2812254cad1218a28b2160c57310ed056e4f089af133a04d61cb8eae819f0e3456240b387222862003c2c1019e008c254815b000e02cc198858b0a264494263836d06d629144f58a3d218a04d42a88a50898f131c1d685a90f5a3c3c27285771f4e19aa2c5c007095202cc263815b019e0a6c52a8a1906da15dc4398ac4898f0e341c889fe816712a40ad8007224a02cc52a836d14322c0457b83910e2902ce067815b095212340038a190aee0e44059803fa2ea3d0c054803e895312340038adc82b7056c0038935000e056c04a84a90b161a144a2919f0aaa25ac4408976895312340ad800712dd084e254813682b7033c003848d0b1e1b94074881102b6084c198858b098e1ed43f0874b0aaa431c4e6847113911d2e0678007091a1b942c780e91022056c10983310b16131c3da87e10f5e1d6c3a583b3158227241c687b7109e3c0c08c80cf01d22044003874b07662bcc45d8a9e8e972bd414689508b170db41b789a0898f31940c38a4484270e8c5fe81431022160c0c98a4b137a2adc28983750aaa0ca487a8ad9090e159c2a682130eb620042c585908427159c5258375109e067c54b81190d9e30e410984c682b7033c003848d02b61b920c3c3ad030e0ec20adc3a301d22ff40ad81550286204411a81cb050e07c47938add158a219c552471588e216a2372c48d000e2b744e78a190d0b144c1c883310aaa256a2c7c0cf0046001c2c789cf1432144c56285552189163e0678007091a21bc56e89cf1432144c52a839106da0cc42aa8ad6891b033c003848d172a001c2c786e51601163e2c78007143215dc3c685130b221ffc7878fa71589163e2c78b950a26001c272819d218a19ac5ca800709ca15dc06786850dcb11c457b4685939a1fec4638aa28b1f001c50c8007019e15dc0ce858f0ffe3c3c7d38ac5118e273c3428aa48cd72b542388ac0895b046436791b4891b008c4be42c1800e25f2117c24d057d028e32082990145061e14c828c800f001c117890e800f001c1178095058225644b6836d030d0c2e1b6836b1299001e117890f061608bc003889312e90f561948371054a049c63b43cb921a0d263508536861708bc47f43098aea2b8a160d19f000d08be003858322c6033a109c5e70c621992105c3251011076e0e58920830f0e342d440a386da3a4c1a480a2828f084c07e403f839a00fc073882d16a61a841e541338b82032a02fc22f0a6900a633a8c28800f00a40038ba300bd001e0998007129104ce01480070b0e2ef4003813306f60644067839b0ffe3c3c2bb8fa712da0cdc0fe85c3028a1b6c0a3815702be0c2c1b38a5304762264012803b0455051e0fe833707361ffc3e9878318de0d8406a82890cce1c544c0414583fa45ec189814311060c22099c8010eb600a4003809507aa11cc3354029800e25240038b95012a154c01440d7873e3f82014c57712ea25641c88a4e800f001c0a2814710161cd440087cf0266035c0038029095a033c2c387251312061c63689fc830f26248af882d0c7a288442d809b114e0b6c07b8a31215627ba07bc23501ed051e09980d7000e00a4067829b117a26242a98a4f13dd035e06b8007028b285c86340dd89521b9206bc13301ae11cc0038029224a03744f740d78266202c39a88030ea620043e78799000e00a4067814514620db406b833107620eb41a3814713fa288442d809b0496343c453414786da0cc41d68347076218f45a986c113fa093416040d78a26035a0a2d12513dd04ce25680071421035e1c4856f073e0644153820920be035c29b8275091a1b6433440d7854e0e7c33a86db05162cb418980e7063a227a052c133025a00ce07180e70049001e2a98577120e076c014820b0aee1ffc7878fa715aa11cc405873510061cc440087cf033212b42a9874b1e0247f47948147028a061c4528513066211043bc88ad0aa6035c42d913b0066001c05247798c7a1a4c3e28b52830f20042bb87ff1e1e3e9c56a880b0e6a200c3a987cf019e161c1c28235017603dc797856f114e04640c38bbb1231061e31e839118da154c2398f290aee3c3c7d3851311b2154c548885b2276035c01981868e97082c25685770ffe3c3c7d38abe830f063c0c18187028e05140038fd684172e8c06780290aee082c1c887ff1e1e06dc06a8451073e076c0c884ad0b0e0e243bc80cf00521ffc105857707223c3c0db80d508a2202c39a85530e951f5e0fe90cd0cdd082e01484ad03b615dc5a58587019e0e241cf8191224a082c3bcc2a720be1c942b7915f22722432105c0cf224a200c39885870e4a144c54e915f105a0cbc36085e50e02031430d81fd163d076e01480cf03b60a6c2bb85530416241c1c885770aa61ffc7878fa7149e2922105c5770aa6241c1cf829b071215bc1c8857703221ffc4058f0f0e6a3c040db814301aa1d2c153905f04120a2c18d86750db209d429b420983220e241cf82a706ce08ec82f820b0412078424d87be8e970e446368577149e290a228c39f03220e1411a80bb0ef23e44193c3271d6d076e01484ad03b50f2e1cf828b234e)) (q (ReplayFast.packedGroup 6 0x1f3c3f08f0302323fac58a8473104e164427f84c488af29fc22b85730a121634400875b08d20e3456d89ba88d31634405873518da13841b789b688af236c22b43cd8aa611a415384a50ae614242c687ff10023c3c3ad901f09520f344ce8657135d0f3615383a70b0e0dbc0d08bbf0136131c32b83cd150d131e4fd90651e3512a62c688030e621d4c153837f071e0ac44ce83a112c2077419a870d0909129615389e10d0a28b4252865715111296252846d160912961c7869a88d3154c25284690ae614242c687ff10023c3c3ad901f0952131c29880e9001d14c64ce884f13f9131e4b4906b127912a6533906b135d11a62a98ab113c2213c3ad880108d22c12252c553071e115c2b985090b1a202c39a8c6d056226da22bcab1190a2782170c36106ae0b820c4c1dd1f05056e0ad818912e90de67d584a4869f0a9c19a81e3092e1e0a0c4c15b031109c60a5818483130de44c6834f12b219044bd80070312261c2b985090aa6162440087cf1e86026c1384379800e06241bd82b30e3e31e21a7c0070312261c28485730aa6161c1a7897b0b121ffc1bc8969107e261428e84811302108c6318c5f0f4d0de64c385730a12154c4bd858910061cc440087cf131a0cbc7a1809b0f1a26044b686e110b61b543bc8eb4869f1d5c0c442b3930e1fb44b6427190b626020c4c553000e24f44c38e9110021d6c4268959127a001c4c38e9110021d6c427896910061cc43a98509031225b40a686d5065206146b280790c3621e20c4c007130e24f474888010eb6213c4b4827106f225841998823031109c628489490c7e04d4463896484ab1c7c8f3882c831324248df415b800e056c1388189233a2bb4578850915c6154c239858910021f3c8928a4d0c8239fc42d4189800e09543c6834f031215cc2848553056611cc2c488030e6220043e787ff0fd63d0c04d84570c82216c21f8ac90a6211960a686d509b9115e52d845714910ace28485730aa62b54584846d0b1220044018f430f9e1cc42544189869e0e741bd82b301d2458c7558fed0a72438c7a88f8b031201c403985f9050e18dc79e86770cca181c26342b3962a29843208b0515120acc32990e91052026c8f442b38aa62c54582887b14c22a2458684730aea0acc2878a7a84ab0dec2a98007206e1e342b4847308ca14242c487ff10021fac3e78255224a3fb418e858f140a27bc0a686411e86026c21f86d517f5163e2a985090b12200c3a98c0909c9095681b85530f1a15a423984650a12162440087850ffe1e7c30b8135140a0e4c89289ef1e86190411882950136207c12a4465945a1194568456995aa2c545188509218913962848c7a898f2d4c7db888f1cb6106a1a7c39d0176210487d8539175a3e2c0df42c79e2e438a0d3c0e9034d09c60ad8007058e064c26385730a1209c44e38af1069e11cc52691ef153a13941d180e91d5608d4611889a89cb15a453b4271800e139413882f18fda26ea138c4e50aa615cc284858d10061d4c400875b000e09c40748eab05e2050c52c8b271692034461980fd0b170c7473842718aa615cc284858d10021d6c2c5818b0cfa19ac138858e8cd71fb45374271884611cc2a985730b1a1ffc3e982708b1f1fb4564458b873a27944278f0d156913961ce91c684e319b45ef8ed508ce348406a84d321c200dc8038270898f0b1c2a9800715da27841ce8b050aea2a64400875b109e3c3455842f181d20de479b90051f863cfc79e89250422232a163c15b0aa6001c81b84c70a12163416387ff100228441788f0f0eb6214c862885901aa003c55f42c7a06e139416387ed14090b1e2a985090b1a20043ad8eaf026a203c4698af9067a185c16381a089cb40dc28484e5146211cc785874289cb154c284858d10021d6c3ff8f0f026a214c06a84e50b1647244d7458b8aa60d3c427868d001e3c2c52144e593ca213c7858ab4898f40dc2a98b1515da278451688270ffe2004787875b1f4e213c5688f0b156112a604d845790b618f45a986c112a50f2e7a191b1094e02a424b8eaa834f0e840e081bb0a721db440281530b8220ec07e803d034d07ae8d8901122e9056e0ad8553000e07ac626919d0a2616343ff880110061fac3f1875307963aac0a18aed09521b8422b8abe8797154c003815b03d631348ce85130b1a1ffc787819115da284475790c510a60e2c55f80d50ade0e2426382a70412417c14586750795131e2a9858d0296200c3a98a9d065e302a254c03f22ea2ba408c91571e3e1bb40c1443380ce04120f5c15b0aa6001c0f5919d0a261634401875308662bb48929175094e046435f8abe894f3d0c0549175071215bc0c883a10eda17040e685a7120219342fa44338aa6001c17881eb800e31cc2a981eb0a1219e437084c70c2d0d160a6814b140907ae81b8b4b0ffe3c3c5168fa70cf22b420adc15b03d631344e341eb82b6154c003834503260e8c0748433233a144c2c688010eb6213c42c8a9d046a3d9c0f5837f16660c62219cc73068b056c2a98007206e3134289858d0ffe2004787875b109e28445768859153a3abc0a58feb067a2efc4b342f1942229dc09a8aec82b7154c00382f102b631cc4e342f18aa6001c0c582f118e64674289858d10021d6c3f1884f10b22a74576865b18722ba42408121177e215c253834508663482178c553206e) (ReplayFast.packedGroup 6 0x138212cc0f7000e2bf412a8add0aaa3a441b788010eb6067c4278119173a0f3455240b3943202cc42f86851d5e2a944e781f11225095600380f704aa2b143f68afc84ab001c07b8259143209544e7809112f9095607b8007033a096450c819306fa0e6457e85551d2220043ad87e3109e2a9419982a712c2095457d8b9d07763c7c52a86c10909096657e82590f1a273a12cc5551d223abc400833d0eb62efc427819f15f612b4552425598721b3c31982df04b23dd2048c56f1e8644941f7876d034e02a45238d250122169c2fa419d81ee06741bc800715fa1424290851f04aa0adc56e8473158a053436a84dd0fe61cd43d1833e88e703dc0ce83791226095415b8add000e2bf441f83ef154a11cc3da87e1121e445a12ac0f7033a0de4489800715fa142429085871432052c2548255158912a61ca86d50e51095657e81f1154a217c12a8adc894b1c7c32a4379800e03dc57e819d20ea1ffc4058f0f0f3e1cd41bc8add203e286419f8ac5079625f2239cc6d12f2033c0d3897c86f3001c07b8afd0a12161c38f8379033a15bc38f83890e2e1b0407b800715fa41d440087e3154a2e1c57d865512f90f2e89283ca856f1c7c15b419d81ee067407b89cf000e03dc239836f15fa41d4400880b0eb61cd4781884f170204645528b9d079a2b12239c0f7033a03dc23984a515ba001c2c385090951131608f832f182112a638f8378894b41d4400875b139e213c5524473800e03dc57e446d87422b52234c0432091119e78881bc88af0cac8ec4443823e304221fc18f0676362a1f7c76d100a03841f48869039a0d5405a85c1092e44d21dcc35707710c4619a8310869f27e414c89e6867f0e3440f8b80845f0e3c636420b829a1b5446041f1854e0cd45ab41c1829a052c4a1415b8b0e23c206bc23b01ad048e49b8c6c81ef048c0ad8553000e07c407b822f041615cc284858d0ffe200c4058f0f0ea61cd480f833f069e07044ac872f12d907061d1850901d206ec0e081430a7223ec08c833103050d3e4f7872f14090cfe2b985090b1a202c39a904f069e0c9419f434f94921a9c537433f8ae614242c688030ea613841b68a49029a302a105c98715a22984192836d067e21dc105422f8aa629fc193822f130e25b42b9850910f908be117832714fe154c19f85730a1213842c6898910061d4c755814318150cfe46d8ad1075a1eb43da8f0f0fc21d345169163160a15c454c422f864e29fc2a9904f045e15cc28484e0864f0db41b58a42845f413c5688a6115622a24152836d04162274118852e81ef154c07b40bb81763c9a07bc0f7224a261c4b685730a120c942c684e10ffe0cfc3cf86e281ef0e2c1c6904f131225b411a80e901760a1c0a380f683e3048c0ad8553000e07c41178381064e0fbc2b985090b1a1ffc78787eb203e10fc4a4896104760d3a21fc43f054e0cd44af878316ae1b4c0a19157144d0fbe4c38a6110ee0fbc21fc0e922c61db475585390a86054c37985a687df0db42a985c708790c9e0f88553064e15cc284858d0ffe202c7878735203e0fbc21f89590d4e259221fc76d084715bc1f8cf430152169a193c55314c2232443b8a4e845f001c0ad812303e2154c19385730a1216343ff880110163c3c3cc87cf0e6a407c1f8822f12ca25a44ac832b18da0ec41a38299131a23944c286f503fa0e24337828b005208f4461422f845e069c11789ef13fa0cac63683b1068e0a6451888e5007e289a117c3f10aa628ec5338a8106da0cac6368f4322ea108c23683b1068e026c08c822f087d0fc61c786a718da290a1f7c9ef0d4e27ea193c1f1130e298443b820b064e171c1a6c0e91d5620140a98e62864f21dc1b68aae84170db42a988c9087907c62a9838503e215cc284858d10021f8c10582d1107e261416ec2a7066a077416e8c0f0909082e0f885530ae614242c687ff1e1e407c0c8820b073e08d489289491aba0ab44948443124d082e0f885530ae614242c6880b0e6a44944b482bb18d907c64c38877041607c455882d181760cd40ee8f270bfe08dc24d807d04064522105c8c90b8e03a422841f198da1ed43f08a991609048e0ad8553000e07c4091820b13c226ec4d385730a120c941c682d084170dbc1058e911002202c3ad873517021b5a105c8db15a2082c5304123800e056c0f88553064e15cc284858d0ffe20044058f0f0eb61cd480f84e708ae24f44d386a7135e03a4091873d0706258411d82a703260e8482f829913ca0d2e19a802918de19ec24b41238aa607c419385730a1216344058735134e1a9c4d7893d0ffe3c3c80f88010eb6139c40187310ea61f4c4db832b18da0ec41a5834d053207f42fc89d70cce108c23684671a42134c1f883ef09aa1bf46b2818503061b0c091881a88af056c00381f1064e154c2b985090b1a20043ad83a7169222a47818119079b0e0c36787be864f27845308877109a1d6c4008b4a83e3154c1e6845708d215cc284858d0ffe202c787879f0e6a407c2398327127a26744d789bb046a0e8c0748325071a05341438c6503e21e2a193c58d10021d6c1bf836f03422efc04d82b107160e34827898912da2b3411a80e9032630e4599832688e715cc284858d0ffe1e7c1c78473067e0dbc37189ba88e70e3c21e44698aa6115c4f088db15a20dbc1928c650ec21ebc3da8b0d0eb6))) (q (q (ReplayFast.packedGroup 6 0x1e443c78e05103a209431686450b4610e2007c1db127200a41c3800f01c6039c2f58379039624c401242438cc21b2c5a941c3892e070a104ca8b162e2c1c2bd8afe83b72bbc57f8a8b15660e3c02f852d13c506d609d824f1a8e2aac4da419f937222345614129801e039c0ed85eb06f103ae2b386c7128d017e892802994c6017c01480eb0cb230e48438b0f15de0cc40948c7d0ec245dc4f1412980be03ac01483830cb230e45878c050d8204a48bb919f13c62c4c1dd81210ab22e82094c05f01d6421c014838315de0db432c833118722c3c5ba8e8b0ec2278c09481b482bf434401240eb94c600a4075805f0e3e1ccc6918c73238228bc5878ad3033e278a075caef02be03ac198820881d700a402f83cb01d60922104c05f032600a41c18243071631f41c782a712c22a2c82f823b01d20d2a0afc20915dd04ce0af81570265090e57f880913c508261048242848b126c8ba424386da14c2104c2091d160cc419f42098052017c104882d22be1b240cd8274841304a41b681b58ade064402f80291d160a9c1c18a2f15160cc45ad839f0412417c1d68b130f5a3c3c76e81b5036e050c06a831b05161b6c1a4419b866a0814310822718a245d20acc38316ed04a6135836d145e0cc4273403f95a60c8c587402994c6066c02f803f210e0df438f802902b204a42b387170d822acc4f182451e921c3a094cc730251067e1ba85a682532acc190812882b3421c38f8f5d0ade438c895882d094a0efc1c581190d820c745598a8b161e2bfc1b882a504620f542ab851102b1066e0148ad2807f00fc531418b829a067a01fc03f1565060e1c68860807f2bbc0c1803f00520cec1958ad3048e03a44f1819b023e062c1d1838d06e2090c5fe814308ae0eb2121c2a50dc2314c5898c3d0d7e090c3a842478656278c0cd82931515090e1b8879922da1c9a0c1c03f005230dc19d89c3005200fc0c18c3706762f1c02f8de5049e090c0f38b3b1d020dc414782a50f4a1d64122c9e3109a2bfa121c245048e090c6738e0308c636f2147c9b910122b0a127c13b13b2351a01fc03f14c504c62c18130807f2acc01480c5186e0cec01f83710a622bba0c1ca29069904a65878a2f15a6049c288814907aa1d540c1403f8ade3d0c8d88dbd1bca0924126858310c61cb4701402980be19e4577803f063e07f402f8ab313c6093c07485f9005219bc408867306ae2c4c0948b0f0ace13c406486a10e35093e02f831f007e2a6c55989e3023e298c7458a2f05e62c4c19f865910ba079c09d828f0436354c2de824f19c50cfe4f18a6310122bfa01fc05f063e0e7c0fe81910ade0e240d380c5007e45d47a18499098e398c05482ad0222417c217854d0b0a1b6c36c8a530c4a2c7a147c13b051d0c7e577805f1516298c1938ab306560fb4517919f16260a4c1c784a713c6047c406850b07520cfc6a28aff1bda1ebc32c84b909761d6c18f43ed85260e3c1d48c070f590cfe09d8505051f27646a2405f80be2c5a12ac0e91ef9094e19085de82b31e7429a87ab0a66122a02fc05f14c502465cf8a8a80bf024402f8253004603a4755824902b2054c2de810284a719f45458b0702a319b414a8df28123017c129837d0122008c64382488123017c129809102a2224c124409180be094c0488150833f047c28586bf0daa15e419f82550e9d017e5318a2f04a6067c5c9805e82a32a2c4f1878715fd017e2e38253033e2b4c559805f0f2e278c08f8edd1f4e14ac87887650dd615a202fcaff0c82000c57f8ab306e22b4c0a48e7b02a22c4c02f89e3109a156c2fa405f95fe2acc56982a506420e6c1be917523620a3c08c83ed20222c3c1b38ba90a22155c362805e8beb1d743ca833f0f361bac38745df865e2a4a2e3c2530b830cdc1cc90ea8a0b14742828dec84a7094c57745a782920ca447a45698f321c3a22bc7ad0f5e1ec43cf87990ea6115a0cdc38d06da0ea40cd87ae84a7094c58b44578e1e1ee4375845684a7094c531419b8316066a15fc6cf184d066e08f82a50335094e14c83a70c9109461c18bdc84931b843f38ad2833f15a4545419b8f321d6c0cf819b057e0b0c29282510492094a2c7c1b51e1e1eb4855458986622dca2b4c76b160d09fe1b3827f063514c663e8a2f15a63b7443941bd86da06f2297c39f0fad03161c4856f22ca0312296c55b1909139e5838ea709cd119e2338fa48a3f012c00845038a5a06d2273d0b1075a0e3c4fb41298902140c09444dd8ac21c842ce44d3811e03e2134c581204906f68b0826903790d462c18350898f45d48d8839f1cc640440879182898b157426144ad8d9209d2254c90923ea2f32239c7212231110e01b86e91c761bbc722443f8d1e390a1e6c3870cc2177c38d409d870e198404e4379846a0e7c48f42eb85d6367a0c4c37f03110d360b2843e867f0c8415bc443109d0966262884e84ab148439b41f18952148486241a986da2d6a0c3c1871366049c4e54187823e048455040cf8a260cc445140b381ee001c0ce8afd0ae6142412a8add01662b14067814d064a25f44ae89cf071215bc8928a5503520db40c38119168d02ce07b819d000e2bf412a8b0115ba02cc12c89cf056e07c4489907510161cd44738a5505321cf215bc0f704b2273c0038afd04aa2b7405985090ae62a941b5832b12fa0fbc1a6891312f2) (ReplayFast.packedGroup 6 0x7442464247873a0ccc5a1919683a315b487188910355067e0cf819d03a202cc2ba85550b0e2e440da85130b1a20043ad87e315d20eec5268e350cc61b0473583d317e905562c18f99037e2eb407081550b7a00a408341d1833a2e44571419f833a2604059855512ea421c4c6866d08e20ecc400875b210e26341c185550a260ce40cf8959095211e20cfc295077642a45a28984833b067c0ce8a66833f06740cf81d1016645dc4db41d186de15541c78951033a2a9a0d2c57506de15540e8419d833e06740d280b283ab1b8401b8a6f0daa2a220d2c27b135e091c1d3858707062a240d281d484c32a1453e8a3904130a641044247874e161c12381d3074e161c123872507060f047d5864f150e14341308b1b1021091e32c8c39233e413c123426184c2413c1b7880b0e6a0eb41928a6e84c315542c68575150106760ce819e84a7276c23889d084931edc52b42058172041a0cec0b3074e161c0ce872508f208120cec19d0492196c05f8b7c849306748bb86591872092411b838f134e27741b6824f8aa210f2124cc39071e091e1b785550f6e10f42ba8b02846f15d44eb421381ca21542de88e0840b08141d385870ad645dc12889a713ca18f414986a713ae1ecc238866d1e7108161b78555071e0e9c2c3820505262fac1b78555075e3dec3da81210fc22c441d98b02840b284c52d81d114c9067e0cf896483ab141c3a488010eb6120c781419f833e25a20e8c4710791067e1d3819f071e161c10281d503a202ca0eac1d50165081604a89870ae64224158893c833f0e9c102894f033d08262388440833f0e9c2c38725033e3eac103c551130908161c181db0aa226143678c050165076e1d38fad033d07462b781d083ab196c5c141d38ad607463318250836b0e0c0d2c6cf18b23eaa0cfc9810aea033a0c5c119168105ae2aa88ec82bb02f408141298faa0692075c35521c9034e71b8cc702f6354a05dc06b1f1a022a04ecd4f1a7605d464b409180e6058a03fc00b116900a6042807f0049003e014800f01220bbc1ae8387017e198c86783b7043a041a048c00f0052198c05f8b7d0052003c1778239017e198c1c38f2f08f238d43928b5923361a043148da080fb01f4048817d02fe3292048cd7d02f2338203ececf1aea05ec66f405f821a3f7201ac387017e198c797911f046e041c081807f01f1003e0148387001e00d40c9805f046a05ac07483a3166616cc1438b6703fe072a02fc035001e00a402f803f1901017e007805f1f5600a401a9125012230dc03e8bf113c604a4577409183ba064c1c382a70742258419a8b6b090a0784102815d216e4374113405f8052003c0ee803500be1c9432d81e916fa1c0c11b80b706a2092203eca7513562a0c535876080bf449404e8724806b003c0148387006a017c11a8c3307362c6202fc00f006a46fc01a871f01d500fe892838703ba0ce448482e3016e00fc154807c807f0ce482b835d1e1900d60488c370052003c01a805f012208d405d8fab046a00fc793407d80fa04e201fc09b007e067c76e8fa70eca3c3c3ad87ad13c6215c41a8ae4806b02440078029186e017c7d59125007e00a4007809100be44941c380350e322df42a7809b1cf630dc577903913c500d6014800f0122017c8928249074a3eac5d88c3703ba0ad4120863d000637e47048dd101a61c44165892f1aba356401a81d30ede1dd433f87c10316367c81783eb1c3606d4724822304320f646668de310a2394a0dacfd11c7e1d14271418b829205b40b88abb13722b2c1b78bd681a73eac5d88c3703ba0e1c72b80d305ca35641b08bb71c36128c58740d39796367c0a48abb031626e202fc091186e00a400781dd056a017c0e887250cb63fac0f48b7d0472026c0cf814901a607547ad81e10c4206d430986a883ab1a0c61b8241125e2f2c6cd8d891b0a17640ea87730f260a840c589e283a307741c38a0d133228545008b3b079e1d8444687af1446026c3ad86cf1e4e22ac1b08b8c80fb30e43678909090a072c155807d11d2081c8a4419f95762cec0cf41b58052003c0ee8b1e81a70e1c5e68bcb1b1502460078f0b0121027632d809d03d10246048805f001e034c014418b9d1604a63b08b0e81a72f9c7d58bb1054e0e1c12081dd066a374468e8e0905be1b2413b8e1b01421dbc33f80d306ba2cbc10290b70c12089a069c38704c6098447480b70be2081406982eb1bc50246014800f0e4a0b44048809d84720d747f5865b16fa077419a80b70c1e2d3c06981e1040a0c42048c00f16ba00a201fca0d1332288c7458760801f2acc0948029224a278c129800f007e0e6c0148235224a2bfc5698b070316156c152809d162500fe007812901222acc01491d1224a00fc4f14091956604a412981b50052003c8928b171516278c57f8ad317e2047c2ad81d103260e7464085830cfa02447cc81bf175a03840aa82790396077c1328be3090e137c09d8b0f0a2235f20e8c2a513c60dcc517884f02921d64787850304e506d60948029224a19f43708b1713c62b4c5898091023e314c0a68d831b6e29648134129801e00a41c38c8681d70824517409d909e1d743cd811f06e600a41c38c5d159e0b0c0e88b0f0d8209842b380b70426306a007c02903b609ac120800f0d06196c14d812915360cec0da8e031bca03ac04e829d0632)) (q (ReplayFast.packedGroup 6 0x5948f541358b0e056409a423198c22002103cf77212507c614582870c0e111a01fc03f016504766d984d91dbd00fe15a801f007e0e0c32c8c050ad61b3436483190d5218ec30f8536807f0ad400f819f119a047401f41e1a0a20a2a0edc6230c4e027a0dac1791ab1067e2c381590e4900fe01f8159856a2e4c00f403f81660ad400f8159007e03a41c18659180a1b3436483190c760a2c354860d03c105ae11a837f16c100fe0ac82b5003e008c01f4159930e05ac0ac419b8ba618b41ef864282d7001c0adc383180a0ad400f86cd0d920c6431d81e10cb22f220acc587026b1c947198133931a11c44c040cb9a7e32ca00fc01f02660554096850906ee056409a815b07320ccc06591470d9e15442aa854f21c627720adc15902b620fc09a8555033626ea0adc1350aa2066c56641598166421c7858a3102b2132c0b280b30fa228144f78295029a36220acc0b302b207c483a899d10021d6c3f18a2707762ee43bf89ee82b302cc3cb8948826704cc00f8155025a02cc1c18c050d9e05640ad8f0702d604d43428b2482d705641c7819e82b702cc1c18c050d9e05641c7815b026a1be42a88f0f0f5a1a9c52e415b81660e0c60286cf02b20e3c0cf80b30706301436781590996161c28e86590a123edc1988e0082b3284409a855115d104ce00f811d899600fe2c38725007d032e08c83970ae6132c09a814b0a42304c394831d0da639e480d8f8e803f032c0db8155025a007c5168b150a26069458240f7886203da01fcfab02b5007e065801f000e04748438155000e1e5c099803f000d04ce289813301b205642aa89d682b305ac7d58c39218a15dc2c688010f0a2c244eb8a5b159208c41ba829502b105ae2bb8b630b1a057e400875b1606275c1dd8a5a8267001c289839710da0afc5b1411d81960554096811d000e0afc2bb81330a4615445888b030cda11c45d741338a260e5c0af412b944219b4518401f819604b400f411da10e001a00fc949003e001c01f89ee803f001c3cb8007057e22f4289899d0aaa0dd42c6801f144d032e059813302d604740aa812d04c2161c4c381b5040e0e0c2b58659237a02f428e812b08aa10ac214802901962e6c1fe861f083904ce130816b023a05540968587036a076c0998207806a2d8c28983970aee35ac2c680d910161cd435382491345076e04a820703b509860b58155072e161c0da825195d21544286886d01b22b8a0b5c11d02aa04b45168a11071e196461c816b033d07c62aa85511329067e4ce87b7144d05ae32c8c3914220e0c60286c1026605ac2a88a26826706441c18c050ad6196401a80bd237a2db422a82cf0a8e10ac214823f01962e6c1d283fb0db604cc27e416b8a26025449f873d22ea1ebc3da81190fc61f842c68529144d04761288b1502aa07c4130819f04a2144c08e8297041e0e5c2bb816b13a5047657589c10aaa047456f4251833e05540f8826104a209cc14d80070a1a0afc588429b853a275414d80d9139a154c6b5429d8aaa35ac06c8b08853727547d280d91e1e35ac3d685510d4e276c3e889a484e705542898297041e0e5c2bb816b13ad09460cf815503e2098412889c50a2615541cb886d01b22b82128c155033e083628981bb95c606967d284712329067e096815503e209840cf89971456282c0d28a1c833f04b40aa81f104c2001c0cf800704a2083439e87b50fc20afc289859104e606ec512427388e2264c47e8a1a841b283c4f489910a260dd41068bbf141230e431e8273140d08363ad8801041a431a130c27b016509461288297052627b2128ca0f052a27a2106ca0f08e2281a0f8c987012a253c2c38648837723f44cd415582aa299a0dbd08701650556096815512ca27ec05981b7007f00fc23c41b78aee144c3cb81bb0d9e06dc8da8119135e15542c688010eb6405451d41b78a2626bc2aa81b6837715dc28989af0aaa1634400875b14760eec54341b7a18a29ba0cdc14b0a2607c20afc3b510d9055609689650166057c0aa8035126e196461c819b036e1a144d741b793ea1edc4c7419b8706301432c856b032202f48de8455059e10a411f8b9b03360e920aac15f0a2627c42bb8155070600d432c8c0518721b04539829d19b246f4410880102320f4c255415f8166057c0cfc0bf0cc62df20afc587036a067c2c3856b04a2193c1c187250e2e07840da91bd05b229dc49b89fb0aee04ac5b280bd02be233c130415f8aee1ffc4058f0f0e6a3c0480f8f23036e050c0dd80d502be1b6c544415f9cf20c5c1ae820d02bd067e0cf829d0a260a6c130857719b2202c39a868505410a764f88a73053a15dc459419f8a2616443ff880110163c3c3ad8735053a067c78088710543267c8fe89ac853b28d453983bb13510a6e4fc847113e506ee53691fd1465067e1a78440833b03d41da8d0682b30a9c199815882ab03dc538412d825a067c0ce8a6701663c2c0ea839d02a9067e0968964833b04b40ce8a76825b04b433e819f154e2ad4238892c825b31cc14d40ff87de1f5409681bb172e03fa14dc19f033a2a72147c01b1cc509ce238866d052a42a2123c6d512d9067e0ce819f048e2e4413942758f2e02ca139c0b304f6271a123c19f033a25d449e80b3210e161c41f88930a26147422689870cfa091c370898112da263433686d51df509963368ae283a3) (q (ReplayFast.packedGroup 6 0x4a45b1867d1aaa21ec16f851302860962091c0c7003e04b415a813b006a27744eb81b7024e279433e81228253007c09682b5027624ac02c819f13ba275c33e8127024719b46aa40d9803e04b449e9089036e41ac4c6875b10020ecc4c040c7806a02cc3cb8f0712b226040db898d0cfa054201ac0b3003e04b401a80c702460364094836b045e1ebc3ad906b13c2275c0aa815b83ce27920aac38f0e2904a600f812d138e0c243fd40d9825a24ac06c4123a112048a063c0350166007c06380ff825203fa063c0350166007c0968975071e0dac06389870b52079c09940c7803e04b411787b50fc21eb43cf87af071e0e240599075222e149429381330cb2031c58e820b12b225b473b83a102b500d600f812d006a0554835875b0f5e20041178ae90612233a0aacb63003e04b44ee89c7071e08dc0dd4123927a20644ba4035816645dc00f812d166e00d206cc1ad138d00d64ba8985071e093a00fc035026a007c4fe80d90ff6267206cc035026a03645138a210336007c4fe80b304ea08345088a31126e0dac38a40d9806a066c00f89fd0aa2233c400880b0eb61cd44278123133a09d45084035806a055454080d9135e1554342906b14ee1d6c0db880107662a3206cc035033605542bb80b304ea29dc42f812315121ed43f088cf05de2a1a01ac0350aaa0e5c2bb801f0fca1fec553403581b2066c00f80b3136e069484389c7006a0cac4d3846713ad06964f28513034a275a0ddc36b122d03be05e865910420e244538c051206012c8cd85af01de037c38540d9833602cc0dd80d9041b02f432c8b5881b3066c13a8397003e08341298aad0aa2143c43680d9154d08361cb82508377066c13a801f037608fc106820f033602cc1cb857706d60cac75180d9160a0bbe05e82ee847f066c00f823f041e094e1cb857706d6048c19587b51d461f8406c88cf160508fe13a820c837706ec42f820f956a083c55341bb84ea2bc428481ba833725244b2823f067e066c4c3800783ce001a0cdc33f033600fc0599087072e24f44ba825312d1066e1858964807300e40cd430b872e0cfc2bb801f016625a4843832f1e0e25d419383b51d4508fe19f80b3210e08fc49e868512e908fe059833f210e00fc32c8b530d820d2411f85770615093e1b5824e861726144ba8551061610f21a4c973168204641998984867f25244b2898d067e25cc4ac876b13010cfe28481a513010ce647488ca8667154453c84810a0239d217ac5090fea1392151c36b0a2616a42c88441068e200417a82a28647044409e42a393060a644aa415b8546056a18fc55106d6233c2708801068e1e6473e42ef9f5210ac17742f58f322392177cc2f0a2e0f841e1802912220732138c50904e1057e0af89e085d734d468184d91a5d0b8e69a8d31099a34ba033c06702c50b7e1ce878885a30b2427642cf8daa2afa165c5ad21250b2608f8127137d0b0e02c867d033e11c40d6812d12560b0c26586e1135e19b40af8ef8858704b449582bf8b82271a0d6c12d033e24ac0d68c6d04971ed43f0874713ad070e3318e6a833f0164096892b13c9051e05f8663070e3cba056c67d1df10166056803f0166051c3cb8a9d016602b402c803f13fa2d6c01a8326828f06dc056803f153a02b402c803f136e033e34289fc80b306dc02c80ad007e2a7202cc0b3015a04b40a3803f01d205742b984cb033e3a442aa836f1002033c521875b0cb2068404d824b0202114c026805881ff12641a99173017a03fa056c0b9036e02b449580b3057e19640e142bf938e217c4ce41c38166026449582b50a12132c1d180e9028e269c1b889c70656073c4ee81c307c21b8419d89bb0daa0bd41c688391d823a9469684591d91073e2b988cf0aa21b148568b86815b06dc0599177015902e68bb80b2815b24ac05980ad006a269c1b889c716b62672056c0b30cb215cc4e3836b035a31b421e87ad0a4215443f589dd054226ec1d08b5907c202b405c8bdb0e25070e5ac83e101722f6c0e1414781d20e8c11a80bf039e051c143415d81d20572158c0e508664382152ca7707262afa106ca77041a2bc2129c3730aaa094a150c50b08c905062a1814083a30dec0e8429d8b7219a211fc391047d05ae05b816a853706541bc401f856a007a0a0c53d02810a561bf8bcc84fb06544b1412b825627ea13dc471160508c62bb82310b1909ce1de810684a715cc28388ea847f0e5c53b423b88e2275a0f4c6152125074e6da8eeb099e3b8a0dac023156106b61c789ae833f00fc4db415f8daa26ea0adc54b047d055e2b7915f0c9a2432061c0c3035904d62bb88bc81af065c06b403f816600fc15a801f046a04d432e81e8826b02cc01f82b5003e161c11a81d31c6a198c3af8c32807f02cc0ad80b30a2604d404482b5003e04d404c8273002a067c719827b007e3334082815f073e07f4188833502ae404c0da8e0882bf38fc01f858702be14740b28f8882bf333471f803f056a007c265851702be08ec20684071c36389c01787050f9a394c1428de2847739241548be7028645c411d8229045a0a0c13e82c884770b5416d8e090dee395a0afc253047615dc5aa858d072a057c2388ad4847722f4518858d08e2057a04cc23b01c610ac056809884e700a4082810701ce16f2129c5550aa2094a130c5930ced09267e28e8282b3) (ReplayFast.packedGroup 6 0x83626184a10eed082e29d8e648413389c6f18e331ca6116c86041f78de23b120f3cd97198e05b46a941e19b3205b46aa41d183a237342eb8dbe83a3176c2ec8e1682ff05fc6c9409d813a07440b6817b1b25074666181711951073e2d683fe807300e458541bb80722c520dbc26514ed06d642a90d280ef01dc04f41ad8a7a435a0aac9c5035a277a01cc1b513ca2c4401c80cf8242162201cc0cf14622c4401c8155028605342368f68836b06640d6c03913ca45d408c85891461069655a812713b500e64c68007034a263401c8ad513ca0534192850b16221b541c4898d2362132c37083a7107e3ffc55a833b10aa450c6d78d2d0f3e30344198ec91d8a04a437f4039819e069401c41a786fe0b720d2c3a10f02279201cd10709022b5414689e5151a44c4532836d05260c94584857900720a820d0c5611a71067e3368ac883370b3c57641818ac2166a0becebf0d2a3be20b5c4ef123615320aec047020d056e1b790f482ab0dbc6e041518b7632a40bc8d3a81970544065817f02fa32520a8ccaf1b5a05ec69e414f9ee209820a4c14b029a280a0a3cb8f165205b45d34145800a046c1b28359000618f4131814e826b380c66381791aa504ce314822a825b16942f4868f0d2e3bf2007c38312c20e842c081930ac20a9c2df85b70c6618e436e900f187220f419a8314800f001c0074129800e1172091c007221103de0038e6681df001c23b40ed800e11f2074c00708f503660038474819f001c58b40c980ca2ce2062c41d018a1062063c0e3065a4142062c51b1e65030e666816d1ab1002e005800902d603e205cc5190afe453a059ce01197605d46c540b18abe3fea04cc06f05cd025688d83d1006d01660e58106807f0f8458e8707097d00e63f883aa806b07dc24940238e3a477a00fc98b000f00fc0598007210e00d4003801f0072016401181b4800f00d400f809501d20e8c00385550166008c55a814714862a9c1ba83b31002200c3ad87530342026c2898099153a3aac87580fd0286162a04cc023156a082455340958072008c4fe8513012a001c011801f006a02cc0a38a4306ea15541188119024230bc5564095800e008c00f85770736155455885091d22052c86287ff1f0e2a5478780d5066e07f40f081448073008c00380cf1539001e0038023136d00d64b480238a26025401c8035003e008c2aa906b0eb620042c6857122c604d2011c007003e267401182f113c1025601c8035012a15541b9811f0461025600f80b3028e15dc00389bb134e0c84791814906e23c3c42387ff138e1644843823b13c901de0648d1a807300e41b98555006a007c835811f0eb608c4400858d0aea0b049018a20807300d40038039057e001c00f80b3028e269c1b8832b00ee27844eb9203133a210c238815a80ef001c195801f0166051c4d3805913ca0a6412583b08073001c15f8007065603644ee86c5046e0c7a01ac03500ee00d401c89750aaa2dec4b64039806a00e403bd1a9036e04ca01cc9751256261c8cf8685129100d649e80078172001c01f8968800f00fc00f80b300ee0d040628389180a196434180f701de02cc03b8039007e00d41c48c050d82001c0588513013202544c28b37119d0256059803f00ee00e401a8389180a1b0400f80b106d60cac2b6880110161e6439a83ad012a0d1c4088e7d01da046406140998656289c09a8127063d00e61c480b300ee3014360803f003e0d0406286590d06001c07b80990a12031c32f86c7063200e204cc98702ba28b203bc01f016601dc09180bd013212643f48868824704cc05883a711dd01de05c8076812b2e044b6407780ee02540588133054501de0948986800f048c0598077041a01dc058885f130e001c091c0b3024601dc2bb80b106560dac85887b50fc2233c42f803f006a2c32091c0b10aee0cac1b590b10f6a1f845c44077816601dc09180b106d60cac85887b50fc2217c1778b15118a2c1203bc12301620cac1b5857707223a8c06a885f130e02cc00f8c3101620cac1d3803f0b0e1c94704833b185e01dc0e64123816215dc195836b21621ed43f088cf162209ec86340c38436030a077c65f0d8e0c642898039a2ea12ec24a84db1b8a38dc01c8e38818f01640638984816300fc05980b101de09d402c803515d903be0db8974816302c405c8132816302cc8bb80b112ea25b419080ef130e07443b1894881df02cc2b68509029a16444018753058d02c605880b912ea261c07781d1129103be058803f12ea25cc4c380c50aee02cc00f90c70ffe3c3c07740b1803e048c0588275034e2842058c0b3003e25d44a480b10253073c4c241238a12164440187530ffe3c3c01f80b3003e052c42980d5024602f422888a7018a046417a8181063a01e48be412392ea00fc00f80b31e0e0314284859110061d4c197827100f20cdc8be40b186f602c2077c39b0ada0cdc0fe8225044e05142e188990db6111c0ed8411051218bc2c94035841a03ba00fc123006a007c09689af112a2a02091c0b3006a45dc4b240d9824e047c4ee40c7824e0cca01ac01f006a0e740638555003e04b419785130ff60adc2b88b84818f048c01a801f018e03640598193046e275c0db82c313ca278423885831f32431c61080d50ffe10843e98bf2824700d400f8c73006a007c06380d9025a0ad409d8123023e))))) (q (q (q (ReplayFast.packedGroup 6 0x3c1304123805e048a0a0c54b028100ce2b380328343413c15241878b7e0a72003d021000d061600f853682e344cc003416f89de1ae20a8ceb3000d04fe0d0826082730f74003412f803e403a096c39f04fd04ae3318be280ff01fc1558138812b02548c640cb81962632093c90301f23df2080c12d0bd2040412541178b420142080c5e90d161a4475e40758c3201d42bf83fe81fb17340b440cb930219b44b240ab815605bc0a84097812610bc04b80fc817f078466440b785820b7c146401d812e040a005c0890015004628583310309002e003823f017e002c008801d0f7902ae06588d502e205d464e401d817e002c11f841f003a00440dd80338d8e29a200ec0bf000e002c00e8011047e107c1e69131070e00cc05585bf0b6e0bb48cc80b705ed02ae20f80ab171612fa055c48903b500ce11f8c390d9e07742428651097e1af4106401d802240ac0034011817e002c20f8011003a3b4c082401d801608fc05f841f000e004412b8ffb03860e1c2bf83fb0b320074055803304fa16fc32881bb0eee0a542d740338bd6072c0b08101025e00cc45f83a51e4e1aea055c00b000e08fc2bf8599017e107c00883fb1ff6070c8988387027602ac0e58139025e0402055c0070afe08fc13e810f0b7e08e4055401d8016001c11f857f0b3202fc20f80110c160fec0e19131003a09f410d82ad0b7e08e409d80ab8376415a00ec00b000e08fc2bf85991ff60e1c0e581ed020204bc5e187071769004605f841700170414442800b0156039c071800708e60954012829b00220cec12c82f4802302ac07380e3004a00742f58387046a02fc0e1823f12820a0c008842f0a9a12440ed8b34802302ac11a83870ca21522005c01d024e02ac07385eb01c608d412a80bf0386001c898823f070e04ec0058b71004a00447fb854d085e18c43bb82ef04c5007609380ab01ce17ac003838708e608d412a823f0a8215fc2ca87190e2e041c0e5825f053600746ae828302ca045c4978224803b0e1c1ad82a90039049e28d80068157001c28d80aa823704ac0a5887a815702fc0e18007047e0e1c08d82ab024e02ac09f871b0e2e18f43288595000610bc083854d04b6357435e8051092504fe11f80bf0236049c05580f900de10641e688af0116001c89082ab00fe44c48578187027e1b4435986b706360be20c3c4192262146409c90dd006e2cb40bb819b03aa0a5c1334127824e02ae0558106824f046c155807f017e001c890823f0482022c07c88af009e01bc0938187106e077c1cc8107208e097c39091550cfa07440fc8345110d07e66548d8f1a7636640158704830f0e94093835f030e001c8988139044d061e003823f017e10641e681c30da216bc35a842f0a9a16540c341d19c1a330446e8dc2830f001c890867d05d20822093c23f017e0d7c1ad81c3000e44c41c38241217a1c6c38b8595020e2f8c04d825f044a3fdc17283a507160c74180812704f6074401b8d431a7607e46a041278462061c44681268557006c00a80f8823702fc0e18007047e0e1c0c98eb30b02038407281070b3a072c05b874102360aac1ad81b905e61c6c12f8be302220b9417cc33b05eb063c2dd42f3847e0e1c38382630bda0bbc7d781dd0da10bbe2a3842f022e0b6c2d742ab8326001c6ae81131ed1046e1ae87451e4902fe08d82ef096e02fa08dc11b020909de66e8d7302f63b32106c1db0459077e0038721077d046e08d80bf820e08fc1c380bf1849046e08d81df18721b3c328848511a20aac0ed41df800e08fc7fd838703be02dc09741df800e08fc7fd811b22620e1c08380ab017e166c0b4854504ee04dc38d8015021e097c12d80f91aba0a0c112411b8236041a097c1df1f0601fa08dc23f023638d41c38c25016e0bbc00390bd020a082c10682f300660a6c097833a85e7041408d838705de38d405b823f000e082c106871b04b602ac7fd863d000642f407c8015000e44c43fb81371aba0cd41d242ef847e0e1c38d863d00061c5c71a80070b2a041c0558c25095e2f8a08dc23f070e046c25b913d184a041a08dc23f070e041c05f8c2504ee12cc36786c704ae0cec0dd841d05de084408d81cb05e301cc04e411ba1b60ab417f811a85df0e1c11491ab00ea0be40f64257902a001a08dc1bb083a08a40398257023635720ddc387043e076c328864a82ef06ec0cd416f82de05dc0b98ca0807300e457342df8d2e2f6216eca0f15d60cf417942d19be238b4164c6971c810b1e6f88df30d0e37aa161c6910d2637aa160cdef087e38aa00fc23f0ac2007a15fd0a321260a1a08fc11f024228fa043c411010e0faa15bc6a305ce1072151c247130d0a861738bc907fd0a4e04b890a851b37ac3458df284f7327c64a8c990ffa329a138c27104eb21941304271a146099610c821708390986003801e84b314640b242539ada1a446b7414982922c52128c08320d105f6726817d0d121a1c75a412793ba049c4db424f9b1e05b46a5423b8b62443a063c78d000e08ec785839b066e0edc81d835506ae1e0c3379169018e4144041902b09d204ec0b4424b9d721a1c75d423f8ac2001a11dc337073e3fb41aa81fd062508de21b90a521aa03b2118c2d1059226c20d2cab5023e0692117c6871be5007638b8719003a248a113c335229906de0db8af0841f38e466481751b31) (ReplayFast.packedGroup 6 0x4d40f3833b060603fc01380450876005c12a867d023e392c651906f1ac503fe044810504620c248ba8283020e37c4047800b01a203fc08f8d5284630a0c044810701bb04ec05e80dd16a5047e11881a50532047a120c057044d028671080a10232090410f813484830904218873b1eae0d642068e1310963722120c057211d02867108057005601ec1ac840d013e015c08c873b0e723dfc33f8107020a37c470981e7026a38b410c82271bba392c424847f20b209ac17480bb04ae06e42b281ed03f609fc1208c8101420cec0ee8dc886b30464069432986620ca455c435586de211a1a8c4871fed00c684b826d0efa1e4c018422d84ae08a411683f31edd02ae21d80aa83230a0c10d40dd897616bc09d8e69003e457c0c8829b236210bc06e41538742054c45c401d812600748c2434f81da435442542618bc2045a0cbc1cd032e3caa109c21304c10d367ac8260800f001c130403d807a098207fc0ff04c1070e0e18260869713e413041af835e09821a4c7c304c101d603a8260817302e41304345898a09821a0d13f04c10cfe8aa8260867b1fbc13041b5836a098208bc11704c10ce668b82608417082c13041ad835a0982134c26904c106060c08260816302c4130402380460982199c4dd04c10cbe2d58260865723cc1304327900e0982192c77704c10c8e8a7826080a301441304321912e098218fc78104c10c662e28260862f30ec1304315a1e60982185d0bd04c10c2641b826085f332c413042f7a1a6098217ad0bb04c10bce815826085df168413042ed9ff60982172d02104c10b7e812826085af15fc130429b8b2a0982141c51b04c109f62ae826084bf1c7413042578b020982123c72304c1090e39082608437167c13042018b3a09820ffc59b04c107ee2cb826083db158c13041cd8abe098204bc631012d070620481ab813204120b5cdf1058637ba0b0d09321460a2a0a7cdbb1bce32e443f8dd28283335466780630c0a07ea095c2610abe181c0a7410da322098206ec54d09620c8a019d12104c1004e1308013040207fc0fe8929058244c41c282350b5606440c7833b006603742a3836705060b5c247811509221b9c08640dd84c216ac160801303fa07fc06e86e10a32098400981fd0b560b040ff80dd04c2004c0fe86e10afe060206ec26122620cec0c783850ac630d4130810d0afe146427d4033802607fc4948385046a0d6c06e8032821b07044c340c9a26e0982059c96910be25d2034c0c91fe500ee03482e6806709841c291368027098410d85ab002600cc04f803b174a04348ba409f8a32098201dc3c50066098401d80810166436420283f9013d02ce130857f0ac60732019c26122620b0419d818f0b5600ca009c2612262086c160833b031e16ac0098033930e059437081c08027098428c8261016644c410d82c10676063c1e283850b56158c0c881ab0afe05ac1e68929044a07b41218897090e18242a686df0992050401988310eee0584009812a848709842bf8385202242e412f8b5318ea25fa0f6c2610afe095c0559127027906ae4c381650dc207b20b5c2610afe158c0c8841b108a225c86c816b00263dca059c21b05820cec0598403045502ce1309131070a16ac2b180b30c1618440d58c490515070612381c11b5d027e13085630afe0fec04f81cd8d6209f44b840b384c20a6c10d82c10676063c1e285ab0ac602cc2bf83fb013e1ac413e8e62813f09842bf85630322090c2438033235a153404f842d039902ce0b280b28537098428d851907fe0054731421b8536249c3d08e6304c20a6c494892719a20e148908191046a0e7c7c8821b0376414418b82df07d20984032851b08390b7e10f860706710316062826085a723e4130421b84c215fc28a821a858311cc13042bfa1461062155d11104510aa60828107011e315213cc58301c2215413c8bee82bb020c0ae4049844a08ac024917880b7443402d417f80f202cc0b9817e83f307e47f34257891e13e2104c3910b1d077e34585f30411074603181d081ff1c740b8865920421ab42068bda807b02f424c80ff22e6041c1a9888b007a1712093ce2f0d120b1a054c6030bf6180474c4007800e1a0c8bb80a90ac6438c4208837217a077c2f286650b7e0b4c12b40a995da45dc57e80070ac621045308b05053211bc6f54007800e2c540548aed0e4646fa054c007162a0aa41358aed0ac6438c7a887230ce202a42cf851b024d0aa60038aed08e62a22003c00716290a96355809908310a560448c4a810f17840434007800e04e451640079efa0a545588b3f01aa1eb47878a410ae2001a14ac5631082298414a80e715120f1c582429d8afa3e9a14ac56307e10a4e62282f0851b017c0b4420d841a2c5213fcb2714b20342109c581074240d40df81530425047e08f89a681fb03ec07e427b8a7214ec7fe84f684b702ec0824259832a347a125c6b31a3108fe6f684cd1bd108e634a8122844f17f422d868f01d1074e1138d30823b074c08e84d1099a36c2113cd2f099e340a09fc4ad027d086e2ae8487224e0a4c2a6420d8daa2b52104c61d102e1f7c07640f3811e3fcc48a80f281d33f9c07487c883f33f3407740e98fbe03a20fbce05199205cc6cc41ed8bee07b476184d91da107b626781f683c30dbc3bd41d1a17e3f9a0e1c40516dd06ee7bb82be801f)) (q (ReplayFast.packedGroup 6 0x2a3c19482d7067a112413b869500f9012e035800505a605bc0e68417176602ac1838c1f02ca300416b8a37089202c2024c0ab083a105c2f0804900960c1c0b2902f022d02c621481848157105c13480b102ba2d42025c1050092043419b8049020a043417d82ff066a0ba420e84170c4618a410f804b00d60354138831d02860064090816d02c602ec0ca826b05020d9c24f86770c56002c1c4806d00fa0b4c34a85af023e02aa0b6c2d704f607fa086c1651802045408641218092041420b804b083a18a431180d504e20c742f08143066a0bfc09080bb1e820a241ab823d019201dc08f8c968243006416b8321067a01f4347800b023e3292074c43b02c60bbc12c407d93aa2b840908a1e80930414024841700fa401c0b4804b8096072416b833d036101f620b80e30a3e05a2024ccbf196e105c20e80190c0a018c0e880a704de03a40fc82e904da1a0c218816d009201f402581c904f22a3a024c049083905b60248c928213082c086408d8c0a411200cc019004f022466040199c3a01e4013816d020e006404680470831023604f8219043e01e408381051bb218140e3806b0136035402b906300f6026439d873905d219fc7dc816710920fdc7f381090af21cac2138233011a1f6423586670f8d006600c8d9082db00646c8802700f2107470e816d038a09f40e68b4d020d0716176805102c905b613882e9060e05b410f906282db026474d8bff1d3d026602b809881b72cac08340278032364403c8105020e17341af4019804e006204cc73f20b1009e03c80db004e418c01581b300f2027c1418d4d05aa026206dc1751c5201e406d8106827b3ee433f860520ed036e0b68e1d1a9a026c141809f00ae01ec39d8f7f1eae010c0eb8017027604f431e8b2b08c6001c0848bd117aa38346e184d709aa176c06d81c52142155c39584250f51075e15a82d905aa370c2e881d90bb61764778840d1db5073e0d1841c837f0e443db41b989ea4132090c36f024106ce10f841c8187030c6cf41a989d63d8a0cfc07320250636161816b0d2a38aa0c0c285115d0486858839116bd013612b804c807300e40aa815b21ea048416e414585260ffa002c195000a16f40a241719d2a05ec6b041479b1205d46f640f3847e00da067c15d10a9016e43d86d5041a067c537402384be008c02d91bf154d016e15a80330046097c314830b06fa466c02d40338506051a011c25f03222b8c019825f062e288401189d7028e2c0c067809f1609008e01180339302097c019832703da449419f8ae31442296c0d480068067275c571833115ee00cc52d87cb10122a0407982551301051e12f821a81e70e44510406580ca03ca09fc35d077101b6005908300da1a8c303813f002e05c2036c00b2106007c3038049044601b404f8283002e04bc0c2834d05b20cd4364829b22ea041c082808f01a209fc0068147173101b600f805100d902ae7268d811ac6357c6bc86af0c0217640c6406d8016420c0248607044619dc33e863700da21748cc406d82ba01b45a98389111e0be2036c6270612002c1f58c39067619bc0718f648093007c02886070016420c024812f030a0d343678635011202ac112806d011206040838075169901b61c1800b003e0a6c083810506c6023c036824518a902ae1c1812f00160b6c1669175055101260059083003e005c17681b30442178c10a81ef009202aa0d9c0890cfa222411241b186a204320d2c1a5036606c42be839115c506963b28f0f0eb61eb48588b78808f068c206804683470a0c595415381a240f47c640478506011a038c3350455011e04f801700e2011c1f582ef088a054c0b28335045607f412d415384ae084c08281b90ac901c62d681e5129608a419a807102ca09547b7410380ea0ffc039831a81bb037401b40ff81fe21d2041c1070206229c17c808301c20d4c18c413f827e0d32093c20d006d042e4be898108de263207fc4890d660d12066c82f019a229a06ec7091b11031612b9208800f001c4c3404d8742054c0df402d84ae080200bc089020e037407f8017005a01341419175034a325a026ccc10d2a32e2016c02d04a201340059178809b00b41288105018a013420c40c5813e01bc00581cf03dd026608281070276449405e917903de0b2c062402d802e03fc141810b1b76049c0169175034a3512016c5d5005a041404f82c7013237a402b807b0e763d5c7bf81d70c823eec0b5840d1bcd049e06e81068217042c083812701bb0a0c06e4127820e026c00b80ff013e0a0c0938247156a45d4184800b02aa00e4880855906e629940d1824d0589049e12981050d2a1a4c1ad8dc3024e38ac1b582190132015402b8dd68217041400b80ff013e0a0c101810b045a094c34a8dc3024e0dac04c80571c39094e8ba81a4845b091c184822c848f041434a8dc3024e0dac04c80571aed08b655a86c50071042e00b80ff1b76042c55a82bd1a89042e0168105013e0b1c04c8de900ae01ec39d8f571efe042c6b4825317f210346b342038d822d4c09d4017820e041404783650802103435686a9048e013414a801721f20cec1018285045a03e21b5c02d22061dc48764365813e18a435481c108310d7e6a6835b82f237fa1acc435069d0136062913d009908c620380a0826b0b0412d40ff8112027c14183090016041c6f8823122ea) (ReplayFast.packedGroup 6 0xba401581fd00f607cc6ed400f8112000404e80050002364c00b802d0112330c71b82391c1e05742f781170d2a041c082808f001a05fc10881b305aa01bc15082e703de03e46478148800b022400b8001000a003c0ba817f1b2e009420e8d8f043e015c1b58d84804b0014044800f02ea005c0168d970472363434a8001013a041c082808f001a01bc20180f91b2a09ac2e580252146424c6c385f107ea0ae2012c04305ae02e4179833d01a204ec7998932801f02240838001000a0274021802d020a023c00b800d198e32a434a805d1976003c03780f9004a043c01482d701720bcc19e80d102760b54499402980de003415090931ec621ac0a4400f811200040028ca900ba32ec00b802d198e1a540838105011e082c10d800d083a32fc1a5821f00c2133c65a8227049a083c3519051030219f40a48a5f01d6232a002c089005a041c0828001043600342e6800f00d609c4069803d02f632dc014815d008e001420e8cbf08b609840318cc902ca0adc82882e9006e13340464029811200040078107020a1734069803d02f600b40d6820b00523e5465e81af093a2bea023c0890002003c08381050b9a034c01e817b001a06e401b84030dde331201ec089020a041c047800d01160004138806b0b9a00b400b81ad192e350c11c80551a920dac0ae8d410bde045c0b280e9036613cc647833503dd00b60448107020a00047148cc102ea05ec6c885cd1a99005e04480011bda04140838cb9028e05ec2e68d44800300040268051007a005c65c8def081e10246f38de9046e04a467280fb1a0d005e026803d0002014400b8059005a33142078e1106b210d42e98dc701da1f747ab8fbb07ae04946a882db025d00f600c8409198100b602c85cb009a02240828107005a00f40258401008e430c65f8ca9195632dc450813d102501660008051009a38b46638e41081e10247098e21046e03dc67580fb1a2101460c682d0809b000403c802d08020064026818d059205aa026c079013e012c00f800104be1ab2025c001020a041c047800d007a06040388016807b041c000800d005a011c2008105011e005c04f81010d5200f445781fd013e007a01ec019001a32ac03881491b1e36241138d98805b0414083808f0002005c04f800d0832311c0e082a11ec603e4080803712be0832000c413080e103400c802d0002011401e8df11c96090471040458032382c6f382411c2900f611c822f0245000600c8cc7197e32f465c802919921a1c11385d308b6036400088b0805b104c0828107011e101c00c840d001a0604016803d198e32fc65e8cb71972174c34a80ed069e1f743ed8cb51eae19fc7dd83d7024a325c2e6821f19521fe465d403d88260414083808f001a060401684070032103404f803d008a382c6f38dd500ae1a5407687db0cfe04f482c8f151b1901160828107011e00340c082390ba634ac6e9403d8826041c082840d080e00f2016c4070032104c0838105081a027c014802d007b384c6ee8e21046200bc0318d5300f6173439c813d1b2d00b600c84351c16379c02b836b1b7e011410f8dfb02e605e46c681c91a9100a666384351979007e3708126803b003411582ab063a0cd40a48038801b003400e804d0172095413486e1003e0e9c09c867d03aa00dc0bb805b052e37ca00fc00d0172007402686e102a2066c01b401d810a0812006c01f0019003e08280fd020d0036176800f002e0164016825f05da0034026800f002e007401e8269027600b4005824300960cec0c7811f1a8d003e01e800f00360034044810700160342007c00f00b20bb401482f7036a033c0428364805301440148a59172e21540824029801e0164176804d010a05741b2400f80a201dc02c805f007a0954134800b1efa038442a8343005216dc0078107212629640d0809b08d200640f382670d2a2c045788155157a223202fc05104d2095c0c9812f0a9a1b24249405980b2017a03bc3151e160ac40b340599efa0384072802900b1017e00e802d00a209a412b819304be00d601a854c8097064c12b854d007a09a409d81150112099a01ec25703da0bd401e8083016a022408280e510aa0fc437d8097002d0016002806b0209012633e8f3f073e07c2002c105000a01dc20b82d3083a0f8c043828c800b035405880ab02c6044c03b800502ca105c169841d07c6021c02f804b0286006418e82ff01b6008c05d826b018e0124140833506ce0da403e80d3006e069434a823f1459012603b802304e20c7405580b102ca0ba420b82d3083a0f8c043805f003210c407787db0cfe012c0a1807d02fa02a40fa821f01be012434a80a081bf05c40a040db80ee0b4c06d841680ef01dc08240a1883a02847268d791af614fc6af4077882e10742f080ab016210ec035816300962d4400d810d0c4603e40368077047a238a058c1090097107420b85e100960574177404b80960414028806b083a105c2f080ab0876058c80982ef16a2045486e84c2809702ac058804b020902c60e680510269012e20b82d302de02ac00c804b01be2a3c058891c81bf107420b8bb305a6008c02583e301560c3c186822501be0b5c82890dd039202ec7a087bb22f1037e186830f02de01ac00283e3039a0cf40cb854d00be0cb407c842920a2037c7a0828905c245e2058c06b000a008c06a814302ca))) (q (q (ReplayFast.packedGroup 6 0x37640188e2c8007000416b898704ae47c46c8803b0006046c717401d8002150429c85430506086c01f810b00120b5c4c382570e0e12fc1a2840507b647c2004c2830002002400f801d05ae095c20e841f00ea0f9c1f2809d006e12f401180eb004203d4037909310d60fa43fb4021800200dc16b898704ae00841da8d0d09a233fa011c00105ae0a8a010c0750a8a15040758f35055e04b42e48b530fed002600f801d05ae15142a185390a821b8411d830506020bf420e841f035218540f4801500120f8482d834500520cd409b8021167a47e2010c023041e00842308cff1a1a05d464840298002042c010ce291b2205d4660401f8002007416b8987003e3b4c04a800105ae007c769841704ae03c47e280f50c520b5c30486dd0b7e1b8418290dd01fe17848288c8f07c20cd43328b53026d007e000801d05ae261c12b85390a82007c37090dd060a12fc314840320a20a2c1f0810b076a074a00fc01d003e00a42018020805314e42a084bf125e1302010c00105ae02544c3401f80020b5c4c3801d0c5214e42a0801f080612fc2978021021600942858d308043150c58e87070435007e000811d082e0f84085401d80020b5c12b816504920bfc17d8303060e007400f80210506105c2f086290002007c16b898702160b8c012802780920a2a012c00104ae0ed2010c25705ae059417f82fb060e0074169801f85ae182c081401d803e0a0c1f0801c803f0a0c000825705ae10ec0a1831d0ae214e420e80730122404c00d80cd12ea24f41aa8948803b0b5c12b85390a8213040cf841a8033000416b82570a7210ec1ed806700360332007c00102b62612006c0010339002e0008948800b0004002833904be24f44c68299066214441d887ad0f663c3c415809f001618f4006800f0d3a1a64230845f05ea29044a4400f8002263414c8f2c801b1c1c04f8e3a8017000412f898d05320cc428883b10f621cc41c483250d821c0471b8001131a1a44756400580022602001c39f07fe3d8c0dd836110d5000600080050032002c1358275000600340448105198233246628ed3197e116c11380a700c232dc85a8ca8800309d4000800f0112127c00e40058002186c0028089003b041c0e78418800b09d4001800f000a009a007c03b0355001613a90a30c36002c000828b00de038c0078401080a09cc002802c801f09d4851800b051607a401b81610be2006434b80030002022465b8cc9197a173c30e81df102610c433f800f004232a200cc003011232e2005c08900060004082810719723304005806f009e32fc1138cc907b2073c623401788b636642678e388017003408284d3020d001e20a8442800709d4015801d00f20414000800d1da6006400180e707b2001c01186a50c3e0644012807f02ae240a003c02b00f2041400180e7005200747698da9001600ac03c81051da6000400180e707b2041c00b81a3008a00bc1418029003a003471180bf1b32377c03f8099029a001a005c019001a046c0058d88802f00040158079020a000c07383d9005200747698da9003200340a3820f0236002e1138d8e800700ac03c8105000200a400e8107011e003407c80030016005c8cc809d02ba112c59580a5093e33440684017820a0034083808f01f2007c00b806c803f0a0c1cf85dd191e0a241b0823d0636199430486dd017a16f418884b4801718a40154003800201e40158107003a00e40d180030c52000403c810500563b4c00c801d001618bc00f400b805601e40828ed3003200042ee801d00161994095801f803e01140fb802f0e0a4512001c079020a0034083808f01f20b04370831d006e000400e802b007201e4082800d020e023c07c80290126026c19d8423043e000c0cd815f1312078408c80c2800718a4141863d00060a6c0fd854d007a16f40e58034807b188c2ee81110922076c22387070c5e3d3c144403980f204140068107011e03e48cc8b2b058216d419d817e805700a400e8079020e041404780010056107420f806f165600b62da82aa805700a400e8079020e04140478001001a027c0d18c47083203e47b1802b073e0c6c1b08206805701e408281070002068c04f8419038202dc00f825f054900a603c8107000200a4015809f03460afa015c107083a107c02090a30bce045a014c01d005208640bf4029800201e40838105011e00340c0801d0346101c10c8019008a07dc01787051b1e05cc6fe402580f202fc22d824e803b01e40838105011e0004006808b000a027c0b281fd00f20414035800d0002001404f8163022a041c047808b02ca031c14184ff012618f4001800f039a02f400b854d0536009405b86ab0039009603c8629000200142038019001e07340838093020a01ac006809f02c6045431e8003011e022c0b2839f002e0a242a6829b06ae02f40d18431018e0a0c27f81430682437485b831d053e00e40a7868f1ca5005e08381a3013e070420c869f0255003e08380050346027c082808f001a022c2e6800f038201b420c400f801a05941cf843b05123d041ab80c902a5001613a820b04360414083806b0b9a46645958707068900060008089020a041c0028cc3001e014c02a8d931bb617341388168801f00140008017005a02246618e370472383c0ae8107020a023c006836b1b8a17bc08b800f0b9a022c0b28d4f04d6) (ReplayFast.packedGroup 5 0x5600182de801f0cc4007400b873e07f41c08311066a0a9c06b81e30659001e0008007001500460008949127a06fc4c2400d96b62522004c2e500070004004898d0002000c16b86790565002600182430002000c0048399001a31fc4ac400d8002000c00483991302095c4a482d70ed6259446b833703fa092409f82868013000412b894905ae05644c34007872225d2001c00112ea000400a8009001a0b5c4c3814b0006407c3b3875306620044003807903fa04ca00ac001001a0b5c4c3814b0006095c00b40098002003416b89870296000c12b80150012005e0b286e1002e0cc46c54017957e0b3c46f40158002000c12b80f50cfa0ed400a81b71a250056198800680130b5c004905119a2000400682d7130e052c2b88975131a08244ac400980020e7c00182d704ae07f48bd895f216e0c4c21d824905220ab44938f3d00ce07bc11240078002095c07a83b51a11000e000800709fe0024001831d05ae261c4ba800d000224f40a5800e801b000412b8948800f086c12f800d0012000c16b80070c16088c0a240078012003400182d7002e001c2028145002e0054006400785ae001a00bc00104360b5c4c3870700322f6c00b4019801a002400182d7080a006409d919b05e20ffa00cc2d704ae0cd416c81650139005e000810b0a1638a200ac615088500360008015083a105c2f0862904ca095c16b8987001a05941248307004e012401b80cb0c8d00360008015083a18a400640158436097c00082570012000c16b8987002a0594124830707b6088c19a80f3002e0ed45984017924e047c2858d4e802b0004006c2d7130e02548f8905100020b5c4c382570a16387c6c9801702962882004c0010006002412f8bed051e4752004c001001a0a6c004800305ae261c12b8bed105a45d419d81eb1cc6466c4818fc51ee2416c1ff8c71002a253c783810b076a0baa00ac00105ae03744c3400d8002002400182d704ae45d47a18b2b116e2da400a8663001a2c8c1ff8161081601cc4a7820f028e046c656400d800201d47a182570c1601a4145894f001900560008003165622dc5b4807504ae042c00a80190c1601a41458025019634ca00cc2d70a820ffc474890311ee061a00ac00105ae44e461f83fe8013000c0048fb703d50026000800305ae261c2a185390012113c8af829b22ea3edc5a989030496466c1ff80948013000c004833522be0a6c16b8e63108a0e245a991b10036005445b906107fd00267db833a800700cc00080090a721504141821705ae261c12b8543043600fc085801d18720204111821d0676000c12483db00ce006480e81c3191203cc1718ce91c56)) (q (ReplayFast.packedGroup 3 0x2602005c00f0002066400580130035003e008800d80020064007895903260cc400e893d0f6e0d1c15d8acf00190076000893d030625b200cc001001e2564197834900320a8c37080010012000c08580cb015900660048001070a0be405780c900860cbc04f80c10262032c33e8065041d003e00780090002000c4be898d0c820cc47a1832b013606f44b2400f801200044c6800312fa028c49e400d9e3625a2001c0030646027c0008283001a006415983a1018a0c7c0a1800109fe003c49e401b800a2562006c0011292000400c809f130e00344ac82830022062c2c4400d80020db40064019800225d400bc0030665) (q (ReplayFast.packedGroup 2 0x252400083a7001a001c001833112fa155c0028987016647b480f825d06da1d9415189590fc6069a002c0090002000c007819912fa155c4c6800b002200144b6838912b208d4009818903ba098c04d863d13020a743b49158802300040048003131a00444be400b80120004001898d12fa002c008c9650af6) (ReplayFast.packedGroup 0 0x2e00044ba8001002a261424a8001001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31657 : (runProg 6 (evenMask 217) (s31657,get4 s31657 0) p31657).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [39] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 54] [60] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6527 := (m.poolC false [27, 58] [60] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h8 h12 h16 h60 h63 h64 h76 h80 h84 h88 h100 h103 h104 h124 h126 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s31657 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3759,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z969 84),Z5253,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u100 Z1846 100),(R Z6402 u88 88),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u49 Z2589 49),(R (R Z7437 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u100 (R u84 Z177 84) 100),Z4175,(R u100 (R u84 Z177 84) 100),(R u100 (R u84 Z177 84) 100)⟩,⟨Z1190,(R (R (R Z5565 u63 63) u103 103) u127 127),Z1190,Z1190⟩,⟨(R u45 Z2084 45),Z6674,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R Z2839 u103 103) u127 127),Z7522,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4595,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1393,(R (R Z5813 u63 63) u127 127),Z1393,Z1393⟩,⟨Z2243,Z7054,Z2243,Z2243⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R (R (R (R Z4882 u8 8) u63 63) u103 103) u127 127),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u93 Z1532 93),Z6142,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2412 109),Z7284,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3816,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1031 84),(R (R (R Z5291 u63 63) u103 103) u127 127),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1871,(R Z6466 u88 88),Z1871,Z1871⟩,⟨(R u84 Z2661 84),(R (R Z7456 u16 16) u80 80),(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨Z265,Z4316,Z265,Z265⟩,⟨(R (R Z1227 u8 8) u20 20),Z5618,(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨Z2154,Z6757,Z2154,Z2154⟩,⟨Z2868,(R Z7632 u64 64),Z2868,Z2868⟩⟩,⟨⟨(R u12 Z472 12),(R (R Z4692 u63 63) u127 127),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u12 Z1416 12),Z5939,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u45 Z2298 45),Z7088,(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R u126 Z3306 126)⟩,⟨⟨(R Z695 u16 16),Z5093,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1591 93),Z6210,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R Z2487 u80 80) u104 104),Z7307,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3881,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1095,Z5439,Z1095,Z1095⟩,⟨Z1949,Z6534,Z1949,Z1949⟩,⟨Z2750,(R (R Z7474 u16 16) u80 80),Z2750,Z2750⟩⟩,⟨⟨Z290,Z4374,Z290,Z290⟩,⟨Z1329,(R Z5672 u103 103),Z1329,Z1329⟩,⟨Z2184,(R (R (R Z6785 u16 16) u80 80) u104 104),Z2184,Z2184⟩,⟨Z2946,Z7695,Z2946,Z2946⟩⟩,⟨⟨(R Z511 u76 76),(R Z4770 u8 8),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u29 Z1470 29),Z6018,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2318 109),(R (R Z7188 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3359⟩,⟨⟨(R Z774 u80 80),Z5142,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R (R Z6302 u16 16) u80 80) u88 88),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2516 113),(R (R Z7402 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R Z4046 u8 8) u63 63) u127 127),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1142 u88 88),(R (R Z5498 u63 63) u127 127),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1987,(R Z6602 u104 104),Z1987,Z1987⟩,⟨(R u126 Z2778 126),Z7492,(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z328,Z4454,Z328,Z328⟩,⟨Z1356,(R Z5728 u103 103),Z1356,Z1356⟩,⟨Z2221,Z6865,Z2221,Z2221⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z7771 u104 104),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R Z559 u76 76),(R Z4820 u8 8),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1493 93),Z6082,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u126 (R u109 Z2358 109) 126),(R Z7215 u88 88),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,Z3458⟩,⟨⟨(R u84 Z922 84),(R (R Z5182 u63 63) u127 127),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u100 Z1749 100),(R (R Z6341 u16 16) u80 80),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u113 Z2551 113),(R (R Z7421 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3699⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3763,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z979,Z5261,Z979,Z979⟩,⟨(R u100 Z1853 100),(R Z6418 u104 104),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u113 Z2603 113),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u100 (R u84 Z186 84) 100),(R (R Z4188 u63 63) u127 127),(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R Z1196 u88 88),(R (R Z5576 u63 63) u127 127),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z2115 109),Z6694,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2844,Z7529,Z2844,Z2844⟩⟩,⟨⟨Z406,(R (R Z4618 u63 63) u127 127),Z406,Z406⟩,⟨Z1400,(R (R (R Z5834 u63 63) u103 103) u127 127),Z1400,Z1400⟩,⟨(R u12 Z2249 12),(R (R Z7071 u16 16) u80 80),(R u12 Z2249 12),(R u12 Z2249 12)⟩,(R u126 Z3196 126)⟩,⟨⟨Z618,(R Z4894 u8 8),Z618,Z618⟩,⟨(R u126 (R u93 Z1536 93) 126),Z6158,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R Z2456 u64 64),(R (R (R Z7295 u16 16) u80 80) u88 88),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3540⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3827,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R u84 Z1038 84) u88 88),Z5298,(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨(R u109 Z1905 109),(R Z6482 u88 88),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u100 (R u84 Z2673 84) 100),(R (R (R Z7461 u16 16) u80 80) u104 104),(R u100 (R u84 Z2673 84) 100),(R u100 (R u84 Z2673 84) 100)⟩⟩,⟨⟨Z275,Z4334,Z275,Z275⟩,⟨(R u93 Z1286 93),Z5632,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2159,(R (R Z6764 u16 16) u80 80),Z2159,Z2159⟩,⟨(R (R Z2889 u88 88) u104 104),(R (R Z7652 u88 88) u104 104),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z478,(R (R Z4719 u63 63) u127 127),Z478,Z478⟩,⟨(R u60 (R u12 Z1423 12) 60),(R (R Z5970 u16 16) u80 80),(R u60 (R u12 Z1423 12) 60),(R u60 (R u12 Z1423 12) 60)⟩,⟨(R u45 Z2302 45),Z7093,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3318⟩,⟨⟨(R Z720 u80 80),Z5104,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R Z1627 u16 16),(R (R Z6235 u16 16) u80 80),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2497 49),Z7323,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3992 u8 8),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1101,(R (R Z5453 u63 63) u127 127),Z1101,Z1101⟩,⟨Z1967,Z6550,Z1967,Z1967⟩,⟨(R Z2758 u62 62),(R (R (R Z7478 u16 16) u64 64) u80 80),(R Z2758 u62 62),(R Z2758 u62 62)⟩⟩,⟨⟨Z294,(R Z4390 u103 103),Z294,Z294⟩,⟨Z1336,(R (R (R Z5686 u63 63) u103 103) u127 127),Z1336,Z1336⟩,⟨Z2188,(R (R Z6789 u16 16) u80 80),Z2188,Z2188⟩,⟨(R u126 Z2979 126),(R Z7710 u104 104),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨(R u12 Z518 12),(R (R (R Z4783 u8 8) u63 63) u127 127),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u29 Z1474 29),Z6034,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2324 109),(R (R Z7192 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3375⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5157 u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6310 u16 16) u80 80),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2521 113),(R (R Z7406 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4130,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1147 u88 88),(R Z5524 u103 103),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1999,(R Z6614 u104 104),Z1999,Z1999⟩,⟨Z2790,Z7498,Z2790,Z2790⟩⟩,⟨⟨Z334,(R (R Z4468 u63 63) u127 127),Z334,Z334⟩,⟨Z1360,(R (R Z5737 u63 63) u127 127),Z1360,Z1360⟩,⟨Z2225,(R (R (R Z6938 u16 16) u80 80) u104 104),Z2225,Z2225⟩,⟨(R u60 Z3054 60),(R Z7799 u104 104),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R Z563 u76 76),(R (R (R Z4837 u8 8) u63 63) u127 127),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1500,(R Z6098 u64 64),Z1500,Z1500⟩,⟨(R u109 Z2362 109),(R (R Z7230 u88 88) u104 104),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3464⟩,⟨⟨Z926,Z5211,Z926,Z926⟩,⟨(R u100 Z1754 100),Z6350,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u113 Z2555 113),(R (R (R Z7425 u16 16) u80 80) u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3774,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1017 84),(R (R Z5267 u63 63) u127 127),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u100 Z1860 100),Z6434,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u113 Z2613 113),(R (R Z7447 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4211,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1200,(R Z5590 u103 103),Z1200,Z1200⟩,⟨(R u109 Z2128 109),(R (R Z6733 u16 16) u80 80),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2852,Z7536,Z2852,Z2852⟩⟩,⟨⟨(R u65 Z441 65),(R Z4636 u103 103),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1407,(R (R Z5849 u63 63) u127 127),Z1407,Z1407⟩,⟨(R u60 (R u12 Z2258 12) 60),(R (R Z7077 u16 16) u80 80),(R u60 (R u12 Z2258 12) 60),(R u60 (R u12 Z2258 12) 60)⟩,(R u126 Z3201 126)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5062,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1556 29),Z6178,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R (R Z7299 u16 16) u80 80) u104 104),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3854,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u29 Z1044 29),(R (R Z5309 u63 63) u127 127),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1924,(R Z6502 u104 104),Z1924,Z1924⟩,⟨(R u113 Z2713 113),(R (R (R Z7466 u16 16) u80 80) u104 104),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z282,Z4342,Z282,Z282⟩,⟨(R u93 Z1299 93),(R (R Z5642 u63 63) u127 127),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2166,Z6770,Z2166,Z2166⟩,⟨(R u49 Z2907 49),(R (R Z7662 u88 88) u104 104),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z502,(R Z4754 u8 8),Z502,Z502⟩,⟨(R u60 (R u12 Z1432 12) 60),Z5986,(R u60 (R u12 Z1432 12) 60),(R u60 (R u12 Z1432 12) 60)⟩,⟨(R u45 Z2306 45),(R Z7145 u104 104),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3333⟩,⟨⟨(R Z745 u16 16),Z5116,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R (R Z1631 u16 16) u64 64),Z6254,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u113 Z2508 113),(R Z7362 u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4016 u8 8),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1114,Z5474,Z1114,Z1114⟩,⟨(R Z1972 u104 104),(R Z6566 u64 64),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u126 Z2769 126),(R (R Z7484 u16 16) u80 80),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z298,Z4408,Z298,Z298⟩,⟨Z1344,(R (R Z5697 u63 63) u127 127),Z1344,Z1344⟩,⟨Z2199,Z6809,Z2199,Z2199⟩,⟨(R Z2996 u124 124),Z7716,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z531,(R Z4804 u8 8),Z531,Z531⟩,⟨(R u29 Z1483 29),Z6050,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2330 45),(R (R Z7196 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3433⟩,⟨⟨Z883,(R Z5165 u103 103),Z883,Z883⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z6317 u16 16) u80 80) u104 104),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2526 49),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4154,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1158,Z5533,Z1158,Z1158⟩,⟨Z2038,Z6634,Z2038,Z2038⟩,⟨Z2810,(R Z7503 u88 88),Z2810,Z2810⟩⟩,⟨⟨(R Z348 u103 103),(R (R Z4512 u63 63) u127 127),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1380,(R (R Z5749 u63 63) u127 127),Z1380,Z1380⟩,⟨Z2232,(R (R Z6974 u88 88) u104 104),Z2232,Z2232⟩,⟨(R u60 Z3061 60),(R Z7805 u104 104),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u12 Z569 12),(R (R Z4851 u8 8) u103 103),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u29 Z1505 29),Z6114,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2382,Z7241,Z2382,Z2382⟩,Z3489⟩,⟨⟨Z936,Z5224,Z936,Z936⟩,⟨Z1783,Z6366,Z1783,Z1783⟩,⟨Z2575,(R (R (R Z7429 u16 16) u80 80) u88 88),Z2575,Z2575⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3799,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z1024 84),(R (R Z5284 u63 63) u127 127),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R (R u100 Z1867 100) u104 104),(R Z6450 u88 88),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R u113 Z2617 113),(R (R Z7451 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z244,(R (R Z4250 u63 63) u127 127),Z244,Z244⟩,⟨Z1216,Z5601,Z1216,Z1216⟩,⟨Z2145,Z6751,Z2145,Z2145⟩,⟨(R Z2862 u64 64),Z7601,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨Z459,(R (R Z4670 u63 63) u127 127),Z459,Z459⟩,⟨Z1411,Z5899,Z1411,Z1411⟩,⟨(R u100 Z2273 100),(R Z7083 u88 88),(R u100 Z2273 100),(R u100 Z2273 100)⟩,(R u126 (R Z3208 u125 125) 126)⟩,⟨⟨Z671,Z5068,Z671,Z671⟩,⟨(R u93 Z1580 93),Z6194,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R Z2482 u104 104),(R (R Z7303 u16 16) u80 80),(R Z2482 u104 104),(R Z2482 u104 104)⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3864,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1077 93),Z5424,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1940,Z6522,Z1940,Z1940⟩,⟨(R u113 Z2726 113),(R (R Z7470 u16 16) u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z286,Z4356,Z286,Z286⟩,⟨Z1321,(R Z5655 u103 103),Z1321,Z1321⟩,⟨Z2177,(R (R (R Z6781 u16 16) u80 80) u88 88),Z2177,Z2177⟩,⟨(R u113 Z2933 113),(R Z7673 u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z507 u76 76),(R Z4761 u8 8),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u84 Z1450 84),Z6002,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u109 Z2313 109),(R Z7172 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3351⟩,⟨⟨Z767,Z5133,Z767,Z767⟩,⟨(R Z1654 u88 88),Z6278,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2512 113),(R Z7397 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4023 u8 8),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1128,(R Z5484 u103 103),Z1128,Z1128⟩,⟨(R Z1976 u104 104),Z6586,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u126 Z2774 126),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨Z320,Z4421,Z320,Z320⟩,⟨Z1349,Z5718,Z1349,Z1349⟩,⟨Z2209,(R (R Z6828 u64 64) u88 88),Z2209,Z2209⟩,⟨Z3041,(R Z7744 u104 104),Z3041,Z3041⟩⟩,⟨⟨Z555,(R (R (R Z4812 u8 8) u63 63) u127 127),Z555,Z555⟩,⟨(R u93 Z1487 93),Z6066,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2336 45),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3451⟩,⟨⟨(R Z907 u20 20),Z5173,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R Z1734 u36 36),(R (R Z6323 u16 16) u80 80),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u49 Z2531 49),(R (R (R Z7415 u16 16) u80 80) u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3688⟩⟩,⟨⟨⟨Z141,(R Z4159 u103 103),Z141,Z141⟩,⟨Z1167,Z5555,Z1167,Z1167⟩,⟨(R (R Z2053 u8 8) u36 36),Z6658,(R (R Z2053 u8 8) u36 36),(R (R Z2053 u8 8) u36 36)⟩,⟨(R Z2835 u127 127),(R Z7509 u88 88),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4551 u63 63) u127 127),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1388,Z5798,Z1388,Z1388⟩,⟨Z2237,(R Z7012 u104 104),Z2237,Z2237⟩,⟨(R u60 Z3068 60),(R Z7813 u104 104),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R u12 Z579 12),(R Z4869 u8 8),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u93 Z1528 93),Z6126,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2393 45),Z7260,(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3498⟩,⟨⟨(R Z960 u20 20),Z5231,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u100 Z1799 100),Z6386,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u49 Z2579 49),(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3760,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z970 84),Z5254,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u100 Z1847 100),Z6406,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u49 Z2590 49),(R (R Z7439 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u84 Z179 84),Z4176,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1191,Z5567,Z1191,Z1191⟩,⟨(R u45 Z2089 45),Z6678,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2840,Z7524,Z2840,Z2840⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4602,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1394,(R (R (R Z5822 u63 63) u103 103) u127 127),Z1394,Z1394⟩,⟨(R u60 Z2245 60),(R Z7060 u104 104),(R u60 Z2245 60),(R u60 Z2245 60)⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R Z4885 u8 8),(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u126 (R u93 Z1533 93) 126),Z6146,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u109 Z2421 109),Z7288,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3527⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3817,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1035 84),Z5293,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u45 Z1873 45),(R Z6470 u88 88),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u100 (R u84 Z2664 84) 100),(R (R Z7457 u16 16) u80 80),(R u100 (R u84 Z2664 84) 100),(R u100 (R u84 Z2664 84) 100)⟩⟩,⟨⟨Z267,Z4318,Z267,Z267⟩,⟨Z1254,Z5621,Z1254,Z1254⟩,⟨Z2156,Z6759,Z2156,Z2156⟩,⟨Z2871,(R Z7636 u88 88),Z2871,Z2871⟩⟩,⟨⟨(R u12 Z473 12),(R (R Z4707 u63 63) u127 127),(R u12 Z473 12),(R u12 Z473 12)⟩,⟨(R u60 Z1417 60),Z5954,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2299 45),Z7089,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3310⟩,⟨⟨Z696,(R Z5094 u103 103),Z696,Z696⟩,⟨(R u93 Z1593 93),Z6214,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2490 49),(R Z7308 u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3983 u8 8),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1096,(R (R Z5442 u63 63) u127 127),Z1096,Z1096⟩,⟨Z1956,(R Z6538 u104 104),Z1956,Z1956⟩,⟨(R Z2755 u62 62),(R (R Z7475 u16 16) u80 80),(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨Z291,Z4378,Z291,Z291⟩,⟨Z1330,Z5675,Z1330,Z1330⟩,⟨Z2185,(R (R Z6786 u16 16) u80 80),Z2185,Z2185⟩,⟨(R u60 Z2961 60),Z7698,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z512,(R Z4772 u8 8),Z512,Z512⟩,⟨(R u29 Z1471 29),Z6022,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2319 109),(R (R Z7189 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3370⟩,⟨⟨Z776,Z5143,Z776,Z776⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z6303 u16 16) u80 80) u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2517 113),(R (R (R Z7403 u16 16) u80 80) u104 104),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z4047 u8 8) u63 63) u127 127),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1143 u88 88),(R (R Z5502 u63 63) u127 127),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1994,(R Z6603 u104 104),Z1994,Z1994⟩,⟨(R u126 Z2780 126),Z7494,(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨Z329,Z4455,Z329,Z329⟩,⟨Z1357,(R (R (R Z5731 u63 63) u103 103) u127 127),Z1357,Z1357⟩,⟨Z2222,(R (R Z6902 u16 16) u80 80),Z2222,Z2222⟩,⟨(R Z3049 u124 124),(R Z7774 u104 104),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R Z560 u76 76),(R Z4822 u8 8),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1494 93),Z6086,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2359 109),Z7222,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3460⟩,⟨⟨(R u84 Z923 84),(R (R Z5186 u63 63) u127 127),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u100 Z1751 100),(R (R Z6342 u16 16) u80 80),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u113 Z2552 113),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3764,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z980,Z5262,Z980,Z980⟩,⟨(R u100 Z1854 100),Z6422,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u113 Z2604 113),(R (R Z7444 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4196,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1197 u88 88),(R (R Z5580 u63 63) u127 127),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z2116 109),(R Z6698 u64 64),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2846,(R Z7530 u64 64),Z2846,Z2846⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4619 u63 63) u127 127),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1402,Z5839,Z1402,Z1402⟩,⟨(R u60 (R u12 Z2252 12) 60),(R (R (R Z7074 u16 16) u80 80) u104 104),(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,(R u126 Z3197 126)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R (R Z4897 u8 8) u63 63) u127 127),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1553,Z6162,Z1553,Z1553⟩,⟨(R Z2457 u16 16),(R (R Z7296 u16 16) u80 80),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3542⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3829,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R u84 Z1040 84) u88 88),Z5299,(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨(R u109 Z1906 109),(R Z6486 u88 88),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2681,(R (R (R Z7462 u16 16) u80 80) u104 104),Z2681,Z2681⟩⟩,⟨⟨Z276,Z4336,Z276,Z276⟩,⟨(R u93 Z1287 93),Z5633,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2160,Z6766,Z2160,Z2160⟩,⟨(R (R Z2891 u88 88) u104 104),(R (R Z7659 u64 64) u88 88),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨Z491,(R (R Z4720 u63 63) u127 127),Z491,Z491⟩,⟨(R u12 Z1425 12),Z5974,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u45 Z2303 45),(R (R Z7110 u88 88) u104 104),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3319⟩,⟨⟨(R Z721 u80 80),Z5110,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R Z1628 u64 64),Z6238,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2505 49),Z7344,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3994 u8 8),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1107,Z5455,Z1107,Z1107⟩,⟨Z1969,Z6554,Z1969,Z1969⟩,⟨(R Z2760 u62 62),(R (R Z7479 u16 16) u80 80),(R Z2760 u62 62),(R Z2760 u62 62)⟩⟩,⟨⟨Z295,(R Z4392 u103 103),Z295,Z295⟩,⟨Z1337,Z5688,Z1337,Z1337⟩,⟨Z2189,(R (R Z6791 u16 16) u80 80),Z2189,Z2189⟩,⟨(R u126 Z2989 126),(R (R Z7711 u64 64) u104 104),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R u12 Z519 12),(R Z4799 u8 8),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u29 Z1475 29),Z6038,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2326 109),(R (R Z7193 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3382⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5158,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6311 u16 16) u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2523 49),(R (R Z7407 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4134,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1148,Z5527,Z1148,Z1148⟩,⟨Z2001,(R Z6618 u104 104),Z2001,Z2001⟩,⟨Z2793,Z7499,Z2793,Z2793⟩⟩,⟨⟨Z340,Z4470,Z340,Z340⟩,⟨Z1368,Z5739,Z1368,Z1368⟩,⟨Z2229,(R (R Z6941 u16 16) u80 80),Z2229,Z2229⟩,⟨(R u60 Z3055 60),(R Z7801 u104 104),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z564,(R Z4840 u8 8),Z564,Z564⟩,⟨(R u29 Z1501 29),Z6106,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u126 (R u109 Z2363 109) 126),(R Z7231 u88 88),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩,Z3465⟩,⟨⟨Z927,Z5213,Z927,Z927⟩,⟨Z1763,(R Z6354 u88 88),Z1763,Z1763⟩,⟨(R u113 Z2556 113),(R (R (R (R Z7426 u16 16) u80 80) u88 88) u104 104),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3793,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z1018 84),(R Z5277 u103 103),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u100 Z1864 100),Z6438,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u113 Z2614 113),(R (R Z7448 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4219,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1203,Z5593,Z1203,Z1203⟩,⟨Z2133,Z6744,Z2133,Z2133⟩,⟨Z2853,Z7537,Z2853,Z2853⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4647 u63 63) u103 103) u127 127),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1408,(R (R Z5856 u63 63) u127 127),Z1408,Z1408⟩,⟨(R u60 (R u12 Z2261 12) 60),(R (R Z7078 u16 16) u80 80),(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,(R u126 (R Z3205 u125 125) 126)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5065 u103 103),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1564 29),Z6182,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z7300 u16 16) u80 80),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3547⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3858,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u29 Z1056 29),Z5419,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1931,Z6506,Z1931,Z1931⟩,⟨(R u113 Z2714 113),(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z283,Z4350,Z283,Z283⟩,⟨Z1304,(R (R Z5646 u63 63) u127 127),Z1304,Z1304⟩,⟨Z2170,Z6772,Z2170,Z2170⟩,⟨(R u113 Z2921 113),(R (R Z7663 u88 88) u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z503,(R Z4755 u8 8),Z503,Z503⟩,⟨Z1440,Z5990,Z1440,Z1440⟩,⟨(R u45 Z2307 45),(R Z7148 u104 104),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3335⟩,⟨⟨(R Z746 u16 16),Z5118,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R Z1632 u16 16) u64 64),Z6258,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u113 Z2509 113),(R Z7370 u104 104),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4018 u8 8) u103 103),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1117,Z5477,Z1117,Z1117⟩,⟨(R Z1973 u104 104),(R Z6570 u104 104),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2770,(R (R (R Z7485 u16 16) u64 64) u80 80),Z2770,Z2770⟩⟩,⟨⟨Z299,(R (R Z4417 u63 63) u127 127),Z299,Z299⟩,⟨Z1345,(R (R Z5701 u63 63) u127 127),Z1345,Z1345⟩,⟨Z2203,(R Z6818 u88 88),Z2203,Z2203⟩,⟨Z2999,(R Z7741 u104 104),Z2999,Z2999⟩⟩,⟨⟨Z550,(R (R Z4805 u8 8) u103 103),Z550,Z550⟩,⟨(R u93 Z1484 93),(R Z6054 u88 88),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2331 45),(R (R Z7197 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3434⟩,⟨⟨(R Z904 u20 20),(R Z5166 u103 103),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1712,(R (R (R Z6318 u16 16) u80 80) u104 104),Z1712,Z1712⟩,⟨(R u49 Z2528 49),(R (R (R Z7411 u16 16) u80 80) u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4155,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1160,Z5535,Z1160,Z1160⟩,⟨Z2044,Z6638,Z2044,Z2044⟩,⟨Z2817,(R Z7505 u88 88),Z2817,Z2817⟩⟩,⟨⟨(R Z349 u103 103),Z4527,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1381,(R Z5789 u103 103),Z1381,Z1381⟩,⟨Z2233,(R Z7009 u104 104),Z2233,Z2233⟩,⟨(R u60 Z3062 60),(R Z7808 u104 104),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u12 Z573 12),(R Z4855 u8 8),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u29 Z1506 29),Z6115,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2383 45),Z7243,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3491⟩,⟨⟨(R Z957 u20 20),(R Z5227 u103 103),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R Z1787 u36 36),Z6374,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2576 49),(R (R (R Z7430 u16 16) u80 80) u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3800,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1025 84),(R Z5285 u103 103),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u100 Z1868 100),(R Z6454 u88 88),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨Z2628,(R (R (R Z7452 u16 16) u64 64) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z247,(R (R Z4251 u63 63) u127 127),Z247,Z247⟩,⟨(R (R Z1222 u8 8) u20 20),Z5603,(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨Z2150,(R Z6752 u88 88),Z2150,Z2150⟩,⟨(R Z2864 u64 64),(R Z7605 u104 104),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u12 Z460 12),(R (R Z4671 u63 63) u127 127),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1412,(R Z5907 u88 88),Z1412,Z1412⟩,⟨(R u100 Z2279 100),Z7084,(R u100 Z2279 100),(R u100 Z2279 100)⟩,(R u126 (R Z3209 u125 125) 126)⟩,⟨⟨(R Z692 u16 16),Z5069,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1581 93),Z6198,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2483 u80 80) u104 104),(R (R Z7304 u16 16) u80 80),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3866,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1082 93),(R (R Z5430 u63 63) u127 127),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1943,Z6526,Z1943,Z1943⟩,⟨(R Z2731 u125 125),(R (R Z7471 u16 16) u80 80),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z287,(R (R Z4366 u63 63) u127 127),Z287,Z287⟩,⟨Z1322,Z5658,Z1322,Z1322⟩,⟨Z2178,(R (R Z6782 u16 16) u80 80),Z2178,Z2178⟩,⟨(R u113 Z2934 113),(R Z7674 u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z508 u76 76),(R Z4764 u8 8),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R (R Z1462 u76 76) u124 124),Z6006,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u109 Z2314 109),(R (R Z7173 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3352⟩,⟨⟨(R Z771 u80 80),(R (R Z5137 u63 63) u127 127),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1655 u80 80),Z6286,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2513 113),(R (R (R Z7399 u16 16) u80 80) u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4033 u8 8),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1131,(R (R (R Z5487 u63 63) u103 103) u127 127),Z1131,Z1131⟩,⟨Z1983,Z6594,Z1983,Z1983⟩,⟨(R u126 Z2775 126),(R Z7489 u88 88),(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨(R Z321 u8 8),Z4434,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1353,Z5721,Z1353,Z1353⟩,⟨Z2211,Z6832,Z2211,Z2211⟩,⟨Z3045,(R Z7745 u104 104),Z3045,Z3045⟩⟩,⟨⟨Z556,(R Z4815 u8 8),Z556,Z556⟩,⟨(R u93 Z1489 93),(R Z6070 u104 104),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2338 45),(R Z7203 u88 88),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3452⟩,⟨⟨Z908,Z5174,Z908,Z908⟩,⟨(R Z1735 u36 36),(R (R Z6330 u16 16) u80 80),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2532 49),(R (R Z7416 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3689⟩⟩,⟨⟨⟨(R (R (R Z164 u8 8) u20 20) u36 36),(R Z4160 u103 103),(R (R (R Z164 u8 8) u20 20) u36 36),(R (R (R Z164 u8 8) u20 20) u36 36)⟩,⟨Z1172,(R (R Z5558 u63 63) u127 127),Z1172,Z1172⟩,⟨(R (R Z2055 u8 8) u36 36),Z6662,(R (R Z2055 u8 8) u36 36),(R (R Z2055 u8 8) u36 36)⟩,⟨(R Z2836 u103 103),(R Z7510 u88 88),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z380,(R Z4590 u103 103),Z380,Z380⟩,⟨Z1389,(R (R Z5801 u63 63) u127 127),Z1389,Z1389⟩,⟨Z2238,(R (R Z7015 u64 64) u104 104),Z2238,Z2238⟩,⟨(R u60 Z3072 60),Z7828,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u12 Z580 12),(R Z4872 u8 8),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u93 Z1529 93),Z6130,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2395 45),Z7273,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3500⟩,⟨⟨Z962,(R (R Z5234 u63 63) u127 127),Z962,Z962⟩,⟨(R u100 Z1800 100),Z6390,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u49 Z2586 49),(R (R Z7434 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3761,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u84 Z971 84),(R (R Z5257 u63 63) u127 127),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u100 Z1848 100),Z6410,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u49 Z2591 49),(R (R Z7440 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u100 Z180 100),(R (R Z4186 u63 63) u127 127),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1193,Z5568,Z1193,Z1193⟩,⟨Z2107,Z6682,Z2107,Z2107⟩,⟨Z2841,Z7526,Z2841,Z2841⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4606,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1395,(R (R (R Z5827 u63 63) u103 103) u127 127),Z1395,Z1395⟩,⟨(R u12 Z2246 12),(R (R Z7069 u16 16) u80 80),(R u12 Z2246 12),(R u12 Z2246 12)⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R (R (R Z4888 u8 8) u63 63) u127 127),(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u93 Z1534 93),Z6150,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R Z2433 u103 103) u127 127),(R (R Z7293 u16 16) u80 80),(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3818,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R u84 Z1036 84) u88 88),Z5294,(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨(R u45 Z1880 45),(R Z6474 u88 88),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u84 Z2667 84),(R (R Z7459 u16 16) u80 80),(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R Z268 u8 8),Z4321,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u29 Z1255 29),(R (R Z5624 u63 63) u127 127),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2157,Z6760,Z2157,Z2157⟩,⟨Z2877,(R Z7641 u88 88),Z2877,Z2877⟩⟩,⟨⟨(R u12 Z474 12),(R (R Z4708 u63 63) u127 127),(R u12 Z474 12),(R u12 Z474 12)⟩,⟨(R u12 Z1419 12),Z5958,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u45 Z2300 45),Z7091,(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R (R Z3315 u124 124) u127 127)⟩,⟨⟨(R Z718 u80 80),Z5098,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R Z1604 u127 127),Z6218,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u49 Z2491 49),Z7310,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3990 u8 8),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1098,Z5445,Z1098,Z1098⟩,⟨Z1957,Z6542,Z1957,Z1957⟩,⟨(R Z2756 u62 62),(R (R Z7476 u16 16) u80 80),(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨Z292,Z4386,Z292,Z292⟩,⟨Z1333,(R (R Z5679 u63 63) u127 127),Z1333,Z1333⟩,⟨Z2186,(R (R Z6787 u16 16) u80 80),Z2186,Z2186⟩,⟨(R u60 Z2962 60),Z7703,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u12 Z513 12),(R Z4775 u8 8),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u29 Z1472 29),(R Z6026 u64 64),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2321 109),(R (R (R Z7190 u16 16) u80 80) u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3372⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5144,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6306 u16 16) u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2518 113),(R (R Z7404 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z4048 u8 8) u63 63) u127 127),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1144 u88 88),(R (R Z5505 u63 63) u127 127),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1996,(R Z6606 u104 104),Z1996,Z1996⟩,⟨Z2783,Z7495,Z2783,Z2783⟩⟩,⟨⟨Z331,(R (R Z4466 u63 63) u127 127),Z331,Z331⟩,⟨Z1358,Z5733,Z1358,Z1358⟩,⟨Z2223,(R (R (R Z6934 u16 16) u80 80) u88 88),Z2223,Z2223⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z7796 u64 64),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R Z561 u76 76),(R (R (R Z4825 u8 8) u63 63) u127 127),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1496 93),Z6090,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2360 109),(R Z7227 u88 88),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3462⟩,⟨⟨(R u84 Z924 84),(R (R Z5189 u63 63) u127 127),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u100 Z1752 100),(R (R Z6343 u16 16) u80 80),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u113 Z2553 113),(R (R (R Z7423 u16 16) u80 80) u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3765,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z982,Z5263,Z982,Z982⟩,⟨(R u100 Z1858 100),Z6426,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u113 Z2605 113),(R (R (R Z7445 u16 16) u80 80) u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z218,Z4198,Z218,Z218⟩,⟨(R Z1198 u88 88),(R (R Z5583 u63 63) u127 127),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z2121 109),Z6702,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2847,Z7532,Z2847,Z2847⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4620 u63 63) u127 127),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1405,(R (R Z5842 u63 63) u127 127),Z1405,Z1405⟩,⟨(R u60 Z2254 60),(R (R Z7075 u16 16) u80 80),(R u60 Z2254 60),(R u60 Z2254 60)⟩,(R u126 Z3198 126)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R (R Z4900 u8 8) u63 63) u127 127),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1554 29),Z6170,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7297 u16 16) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3543⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3830,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R u84 Z1041 84) u88 88),(R (R Z5302 u63 63) u127 127),(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨(R u109 Z1917 109),Z6494,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u49 Z2682 49),(R (R (R Z7463 u16 16) u80 80) u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z277,(R Z4338 u103 103),Z277,Z277⟩,⟨(R u93 Z1292 93),(R (R Z5637 u63 63) u127 127),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2162,(R Z6767 u88 88),Z2162,Z2162⟩,⟨(R (R Z2892 u88 88) u104 104),(R (R Z7660 u88 88) u104 104),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨Z492,(R Z4751 u8 8),Z492,Z492⟩,⟨(R u60 Z1426 60),Z5978,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2304 45),Z7126,(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3320⟩,⟨⟨Z722,Z5111,Z722,Z722⟩,⟨(R (R Z1629 u16 16) u64 64),Z6242,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2506 113),Z7346,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3996 u8 8),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1108,(R (R Z5463 u63 63) u127 127),Z1108,Z1108⟩,⟨Z1970,Z6558,Z1970,Z1970⟩,⟨(R u126 Z2762 126),(R (R Z7481 u16 16) u80 80),(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨Z296,Z4402,Z296,Z296⟩,⟨Z1342,(R (R Z5692 u63 63) u127 127),Z1342,Z1342⟩,⟨Z2197,(R (R (R Z6792 u16 16) u64 64) u80 80),Z2197,Z2197⟩,⟨(R u126 Z2990 126),Z7713,(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩,⟨⟨(R u12 Z522 12),(R Z4800 u8 8),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1476 29),(R (R Z6042 u16 16) u80 80),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R (R u109 Z2328 109) u125 125),(R (R (R Z7194 u16 16) u80 80) u104 104),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,Z3385⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5161,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6314 u16 16) u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2524 49),(R (R Z7408 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4136,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1154,Z5528,Z1154,Z1154⟩,⟨Z2032,(R Z6622 u104 104),Z2032,Z2032⟩,⟨Z2797,(R Z7501 u88 88),Z2797,Z2797⟩⟩,⟨⟨Z343,(R (R Z4510 u63 63) u127 127),Z343,Z343⟩,⟨Z1369,(R (R Z5742 u63 63) u127 127),Z1369,Z1369⟩,⟨Z2230,(R (R Z6944 u16 16) u80 80),Z2230,Z2230⟩,⟨(R u60 Z3056 60),(R Z7803 u104 104),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u12 Z567 12),(R (R (R Z4848 u8 8) u63 63) u127 127),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1502 29),(R (R Z6110 u16 16) u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2364 109),(R Z7232 u88 88),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3467⟩,⟨⟨Z928,Z5218,Z928,Z928⟩,⟨Z1765,Z6358,Z1765,Z1765⟩,⟨(R u113 Z2557 113),(R (R (R Z7427 u16 16) u80 80) u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3794,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1019 84),Z5280,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R (R u100 Z1865 100) u104 104),Z6442,(R (R u100 Z1865 100) u104 104),(R (R u100 Z1865 100) u104 104)⟩,⟨(R u113 Z2615 113),(R (R Z7449 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4224 u103 103),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1205,(R (R Z5597 u63 63) u127 127),Z1205,Z1205⟩,⟨Z2136,Z6748,Z2136,Z2136⟩,⟨Z2856,(R Z7571 u88 88),Z2856,Z2856⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4648 u63 63) u103 103) u127 127),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1409,(R (R Z5859 u63 63) u127 127),Z1409,Z1409⟩,⟨Z2269,(R (R Z7080 u16 16) u80 80),Z2269,Z2269⟩,(R u126 (R Z3206 u125 125) 126)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5066,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1565 29),(R Z6186 u88 88),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2467,(R (R Z7301 u16 16) u80 80),Z2467,Z2467⟩,Z3550⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3860,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1070 93),Z5420,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1936,Z6510,Z1936,Z1936⟩,⟨(R u113 Z2719 113),(R (R Z7468 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z284,Z4352,Z284,Z284⟩,⟨Z1307,(R (R Z5649 u63 63) u127 127),Z1307,Z1307⟩,⟨Z2175,(R (R Z6779 u16 16) u80 80),Z2175,Z2175⟩,⟨(R u113 Z2927 113),(R (R Z7665 u88 88) u104 104),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z504,(R Z4759 u8 8),Z504,Z504⟩,⟨(R u84 Z1441 84),Z5994,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u45 Z2308 45),(R Z7150 u104 104),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3339⟩,⟨⟨(R Z747 u16 16),Z5122,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1639,(R Z6262 u104 104),Z1639,Z1639⟩,⟨(R u113 Z2510 113),(R Z7375 u104 104),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4019 u8 8) u103 103),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1119,(R (R Z5480 u63 63) u127 127),Z1119,Z1119⟩,⟨(R Z1974 u104 104),Z6578,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u126 Z2771 126),(R (R Z7486 u16 16) u80 80),(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨Z300,(R (R Z4418 u63 63) u127 127),Z300,Z300⟩,⟨Z1347,(R (R Z5704 u63 63) u127 127),Z1347,Z1347⟩,⟨Z2204,(R Z6820 u88 88),Z2204,Z2204⟩,⟨(R u60 Z3009 60),(R Z7742 u104 104),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z551,(R Z4806 u8 8),Z551,Z551⟩,⟨(R u93 Z1485 93),Z6058,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2333 45),(R (R Z7198 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3437⟩,⟨⟨(R Z905 u20 20),(R Z5168 u103 103),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1729,(R (R (R Z6319 u16 16) u80 80) u104 104),Z1729,Z1729⟩,⟨(R u49 Z2529 49),(R (R Z7413 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4156,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1161,Z5537,Z1161,Z1161⟩,⟨(R Z2051 u36 36),Z6646,(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨Z2820,(R Z7507 u88 88),Z2820,Z2820⟩⟩,⟨⟨(R Z350 u103 103),Z4538,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1382,(R Z5792 u103 103),Z1382,Z1382⟩,⟨Z2235,(R Z7010 u104 104),Z2235,Z2235⟩,⟨(R u60 Z3066 60),(R Z7809 u104 104),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u12 Z574 12),(R (R (R Z4858 u8 8) u63 63) u127 127),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u29 Z1508 29),Z6118,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2384 45),Z7244,(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3495⟩,⟨⟨(R Z958 u20 20),Z5228,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R Z1788 u36 36),Z6378,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2577 49),(R (R (R Z7431 u16 16) u80 80) u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3811,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z1029 84),(R Z5286 u103 103),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R (R u100 Z1869 100) u104 104),(R Z6458 u88 88),(R (R u100 Z1869 100) u104 104),(R (R u100 Z1869 100) u104 104)⟩,⟨(R (R Z2651 u20 20) u36 36),(R (R (R Z7453 u16 16) u80 80) u104 104),(R (R Z2651 u20 20) u36 36),(R (R Z2651 u20 20) u36 36)⟩⟩,⟨⟨Z255,(R (R Z4252 u63 63) u127 127),Z255,Z255⟩,⟨(R (R Z1224 u8 8) u20 20),(R (R Z5607 u63 63) u127 127),(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨Z2151,Z6753,Z2151,Z2151⟩,⟨(R Z2866 u64 64),(R Z7607 u104 104),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u12 Z462 12),Z4678,(R u12 Z462 12),(R u12 Z462 12)⟩,⟨Z1413,(R Z5923 u104 104),Z1413,Z1413⟩,⟨(R (R Z2291 u76 76) u124 124),Z7085,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,(R u126 Z3304 126)⟩,⟨⟨(R Z693 u16 16),(R (R Z5072 u63 63) u127 127),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1582 93),(R Z6202 u104 104),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R Z2485 u80 80) u104 104),(R (R Z7305 u16 16) u80 80),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3868,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1083 93),Z5434,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1945,Z6527,Z1945,Z1945⟩,⟨Z2734,(R (R Z7472 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z288,(R (R Z4367 u63 63) u127 127),Z288,Z288⟩,⟨Z1327,Z5659,Z1327,Z1327⟩,⟨Z2182,(R (R Z6783 u16 16) u80 80),Z2182,Z2182⟩,⟨(R u113 Z2939 113),(R Z7678 u88 88),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z509 u76 76),(R (R (R Z4767 u8 8) u63 63) u127 127),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u29 Z1468 29),Z6010,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2315 109),Z7177,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3353⟩,⟨⟨(R Z772 u80 80),Z5139,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z6294 u16 16) u80 80),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2514 113),(R (R Z7400 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4034 u8 8),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1139,(R (R Z5493 u63 63) u127 127),Z1139,Z1139⟩,⟨Z1984,(R Z6598 u64 64),Z1984,Z1984⟩,⟨Z2776,Z7490,Z2776,Z2776⟩⟩,⟨⟨(R Z323 u8 8),Z4436,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1354,(R (R Z5724 u63 63) u127 127),Z1354,Z1354⟩,⟨Z2212,Z6834,Z2212,Z2212⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R Z7747 u64 64) u104 104),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z557,(R Z4817 u8 8),Z557,Z557⟩,⟨(R u93 Z1490 93),Z6074,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2356 109),Z7206,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3454⟩,⟨⟨(R u84 Z920 84),(R (R Z5177 u63 63) u127 127),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R Z1736 u36 36),(R (R Z6334 u16 16) u80 80),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2549 113),(R (R Z7418 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3690⟩⟩,⟨⟨⟨(R u84 Z173 84),Z4170,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1186,(R Z5559 u103 103),Z1186,Z1186⟩,⟨(R (R Z2056 u8 8) u36 36),Z6666,(R (R Z2056 u8 8) u36 36),(R (R Z2056 u8 8) u36 36)⟩,⟨(R (R Z2837 u103 103) u127 127),(R (R Z7511 u64 64) u88 88),(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z4591 u103 103),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1390,(R (R Z5806 u63 63) u127 127),Z1390,Z1390⟩,⟨Z2241,Z7039,Z2241,Z2241⟩,⟨(R (R u60 Z3075 60) u64 64),Z7833,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u12 Z581 12),(R (R (R Z4875 u8 8) u63 63) u127 127),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z6134,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u45 Z2397 45),Z7274,(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3501⟩,⟨⟨(R u84 Z967 84),(R (R Z5246 u63 63) u127 127),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u100 Z1801 100),Z6394,(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u49 Z2587 49),(R (R Z7435 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3762,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z972 84),(R Z5260 u103 103),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u100 Z1852 100),Z6414,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u113 Z2602 113),(R (R Z7442 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u100 (R u84 Z183 84) 100),(R (R Z4187 u63 63) u127 127),(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R Z1195 u88 88),(R (R Z5571 u63 63) u127 127),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 Z2110 109),Z6690,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2843,Z7528,Z2843,Z2843⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4608,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1396,(R (R (R Z5831 u63 63) u103 103) u127 127),Z1396,Z1396⟩,⟨(R u60 Z2248 60),(R (R (R Z7070 u16 16) u80 80) u88 88),(R u60 Z2248 60),(R u60 Z2248 60)⟩,(R u126 Z3195 126)⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R (R (R Z4893 u8 8) u63 63) u127 127),(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z6154,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨Z2435,(R (R Z7294 u16 16) u80 80),Z2435,Z2435⟩,Z3531⟩⟩,⟨⟨⟨Z35,Z3821,Z35,Z35⟩,⟨(R (R u84 Z1037 84) u88 88),(R (R Z5297 u63 63) u127 127),(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨(R u45 Z1886 45),(R Z6478 u88 88),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u100 (R u84 Z2670 84) 100),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u100 (R u84 Z2670 84) 100),(R u100 (R u84 Z2670 84) 100)⟩⟩,⟨⟨(R Z270 u8 8),Z4326,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u93 Z1281 93),(R (R (R Z5631 u63 63) u103 103) u127 127),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2158,Z6762,Z2158,Z2158⟩,⟨(R Z2888 u88 88),(R (R Z7651 u64 64) u88 88),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u12 Z475 12),(R (R Z4718 u63 63) u127 127),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u60 Z1420 60),Z5962,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2301 45),Z7092,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3317⟩,⟨⟨(R Z719 u80 80),(R (R Z5101 u63 63) u127 127),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1606,(R (R Z6234 u16 16) u80 80),Z1606,Z1606⟩,⟨(R u49 Z2495 49),Z7311,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3991 u8 8),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1099,(R Z5446 u103 103),Z1099,Z1099⟩,⟨Z1960,Z6546,Z1960,Z1960⟩,⟨Z2757,(R (R Z7477 u16 16) u80 80),Z2757,Z2757⟩⟩,⟨⟨Z293,Z4388,Z293,Z293⟩,⟨Z1335,(R Z5680 u103 103),Z1335,Z1335⟩,⟨Z2187,(R (R Z6788 u16 16) u80 80),Z2187,Z2187⟩,⟨(R u126 Z2978 126),(R Z7707 u104 104),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R u12 Z517 12),(R (R Z4776 u8 8) u103 103),(R u12 Z517 12),(R u12 Z517 12)⟩,⟨(R u29 Z1473 29),Z6030,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2322 109),(R (R Z7191 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3373⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5147 u63 63) u127 127),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6307 u16 16) u80 80),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2519 113),(R (R Z7405 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4122,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1145 u88 88),(R (R Z5520 u63 63) u127 127),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1998,(R Z6610 u104 104),Z1998,Z1998⟩,⟨Z2787,Z7497,Z2787,Z2787⟩⟩,⟨⟨Z332,(R (R Z4467 u63 63) u127 127),Z332,Z332⟩,⟨Z1359,Z5734,Z1359,Z1359⟩,⟨Z2224,(R (R Z6935 u16 16) u80 80),Z2224,Z2224⟩,⟨(R Z3051 u127 127),(R Z7798 u104 104),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4831 u8 8),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R (R u93 Z1499 93) u125 125),Z6094,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u126 (R u109 Z2361 109) 126),(R Z7228 u88 88),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,Z3463⟩,⟨⟨(R u84 Z925 84),Z5208,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u100 Z1753 100),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u113 Z2554 113),(R (R (R Z7424 u16 16) u80 80) u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3767,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z988,Z5264,Z988,Z988⟩,⟨(R u100 Z1859 100),Z6430,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u113 Z2612 113),(R (R Z7446 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4206,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1199 u88 88),Z5587,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z2122 109),(R Z6710 u64 64),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2850,Z7533,Z2850,Z2850⟩⟩,⟨⟨(R u65 Z440 65),(R Z4627 u103 103),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1406,(R (R Z5846 u63 63) u127 127),Z1406,Z1406⟩,⟨(R u12 Z2255 12),(R (R Z7076 u16 16) u80 80),(R u12 Z2255 12),(R u12 Z2255 12)⟩,(R u126 Z3199 126)⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z5059,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1555 29),(R (R Z6174 u16 16) u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7298 u16 16) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3852,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1042,(R (R Z5306 u63 63) u127 127),Z1042,Z1042⟩,⟨(R Z1920 u103 103),Z6498,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2708 113),(R (R (R Z7464 u16 16) u80 80) u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z281,(R Z4340 u103 103),Z281,Z281⟩,⟨(R u93 Z1293 93),Z5638,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2164,Z6768,Z2164,Z2164⟩,⟨(R u49 Z2895 49),(R (R Z7661 u88 88) u104 104),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z495,(R Z4753 u8 8),Z495,Z495⟩,⟨(R u60 (R u12 Z1429 12) 60),(R Z5982 u88 88),(R u60 (R u12 Z1429 12) 60),(R u60 (R u12 Z1429 12) 60)⟩,⟨(R u45 Z2305 45),(R Z7137 u104 104),(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3328⟩,⟨⟨Z724,(R (R Z5114 u63 63) u127 127),Z724,Z724⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z6246 u88 88),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2507 113),Z7351,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3615⟩⟩,⟨⟨⟨Z88,(R Z4013 u8 8),Z88,Z88⟩,⟨Z1111,(R Z5473 u103 103),Z1111,Z1111⟩,⟨(R Z1971 u104 104),Z6562,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u126 Z2768 126),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨Z297,Z4406,Z297,Z297⟩,⟨Z1343,Z5693,Z1343,Z1343⟩,⟨Z2198,(R Z6806 u88 88),Z2198,Z2198⟩,⟨(R u126 Z2991 126),Z7714,(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩,⟨⟨Z524,(R Z4802 u8 8),Z524,Z524⟩,⟨(R u29 Z1479 29),Z6046,(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨Z2329,(R (R Z7195 u16 16) u80 80),Z2329,Z2329⟩,Z3432⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5164 u63 63) u127 127),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6315 u16 16) u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2525 49),(R (R Z7409 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4147,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1155,(R (R Z5531 u63 63) u127 127),Z1155,Z1155⟩,⟨Z2033,Z6630,Z2033,Z2033⟩,⟨(R Z2809 u63 63),(R Z7502 u88 88),(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨Z347,(R (R Z4511 u63 63) u127 127),Z347,Z347⟩,⟨Z1374,(R (R Z5746 u63 63) u127 127),Z1374,Z1374⟩,⟨Z2231,(R (R (R Z6945 u16 16) u64 64) u80 80),Z2231,Z2231⟩,⟨(R u60 Z3060 60),(R Z7804 u104 104),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u12 Z568 12),(R Z4850 u8 8),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u29 Z1503 29),Z6113,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u126 (R u109 Z2365 109) 126),(R Z7233 u88 88),(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩,Z3488⟩,⟨⟨Z934,(R (R Z5221 u63 63) u127 127),Z934,Z934⟩,⟨Z1782,Z6362,Z1782,Z1782⟩,⟨(R u113 Z2558 113),(R (R (R Z7428 u16 16) u80 80) u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3795,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z1023 84),Z5281,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R (R u100 Z1866 100) u104 104),(R Z6446 u64 64),(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨(R u113 Z2616 113),(R (R Z7450 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4238,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1210,Z5599,Z1210,Z1210⟩,⟨Z2144,(R (R Z6749 u16 16) u80 80),Z2144,Z2144⟩,⟨Z2859,Z7581,Z2859,Z2859⟩⟩,⟨⟨Z455,Z4654,Z455,Z455⟩,⟨Z1410,(R (R Z5865 u63 63) u127 127),Z1410,Z1410⟩,⟨(R u100 Z2270 100),Z7082,(R u100 Z2270 100),(R u100 Z2270 100)⟩,(R u126 (R Z3207 u125 125) 126)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5067,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1567 29),Z6190,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2473,(R (R Z7302 u16 16) u80 80),Z2473,Z2473⟩,Z3563⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3861,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1076 93),(R Z5423 u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1937,Z6518,Z1937,Z1937⟩,⟨(R u113 Z2720 113),(R (R Z7469 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z285,Z4354,Z285,Z285⟩,⟨Z1316,Z5654,Z1316,Z1316⟩,⟨Z2176,(R (R Z6780 u16 16) u80 80),Z2176,Z2176⟩,⟨(R u113 Z2928 113),(R (R (R Z7666 u64 64) u88 88) u104 104),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4760 u8 8) u103 103),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u84 Z1444 84),(R Z5998 u104 104),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u45 Z2312 45),(R (R Z7151 u64 64) u104 104),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3341⟩,⟨⟨(R Z748 u16 16),(R (R Z5126 u63 63) u127 127),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R Z1653 u80 80) u88 88),Z6270,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2511 113),Z7393,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4020 u8 8) u103 103),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1127,(R Z5481 u103 103),Z1127,Z1127⟩,⟨Z1975,Z6582,Z1975,Z1975⟩,⟨Z2773,(R (R (R Z7487 u16 16) u64 64) u80 80),Z2773,Z2773⟩⟩,⟨⟨Z315,(R (R Z4419 u63 63) u127 127),Z315,Z315⟩,⟨Z1348,(R Z5717 u103 103),Z1348,Z1348⟩,⟨Z2207,(R Z6822 u88 88),Z2207,Z2207⟩,⟨(R Z3025 u63 63),(R Z7743 u104 104),(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩,⟨⟨Z554,(R Z4809 u8 8),Z554,Z554⟩,⟨(R u93 Z1486 93),Z6062,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2334 45),(R (R Z7200 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3439⟩,⟨⟨(R Z906 u20 20),(R (R (R Z5171 u63 63) u103 103) u127 127),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R Z1733 u36 36),(R (R Z6322 u16 16) u80 80),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u49 Z2530 49),(R (R Z7414 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3684⟩⟩,⟨⟨⟨Z139,(R Z4158 u103 103),Z139,Z139⟩,⟨Z1165,(R (R Z5541 u63 63) u127 127),Z1165,Z1165⟩,⟨(R (R Z2052 u8 8) u36 36),Z6654,(R (R Z2052 u8 8) u36 36),(R (R Z2052 u8 8) u36 36)⟩,⟨(R (R Z2834 u103 103) u127 127),(R Z7508 u88 88),(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R Z351 u103 103),(R (R Z4550 u63 63) u127 127),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1383,(R (R (R Z5795 u63 63) u103 103) u127 127),Z1383,Z1383⟩,⟨Z2236,(R Z7011 u104 104),Z2236,Z2236⟩,⟨(R u60 Z3067 60),(R (R Z7811 u64 64) u104 104),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u12 Z575 12),(R (R Z4868 u8 8) u103 103),(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u93 Z1527 93),(R Z6122 u88 88),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2386 45),(R Z7257 u104 104),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3496⟩,⟨⟨(R Z959 u20 20),Z5230,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R Z1789 u36 36),Z6382,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2578 49),(R (R (R Z7432 u16 16) u80 80) u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3813,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z1030 84),(R Z5288 u103 103),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R (R u100 Z1870 100) u104 104),(R (R Z6462 u88 88) u104 104),(R (R u100 Z1870 100) u104 104),(R (R u100 Z1870 100) u104 104)⟩,⟨(R u100 Z2660 100),(R (R Z7454 u16 16) u80 80),(R u100 Z2660 100),(R u100 Z2660 100)⟩⟩,⟨⟨Z256,Z4314,Z256,Z256⟩,⟨(R (R Z1226 u8 8) u20 20),(R Z5617 u103 103),(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨Z2152,Z6755,Z2152,Z2152⟩,⟨Z2867,(R Z7610 u104 104),Z2867,Z2867⟩⟩,⟨⟨(R u12 Z471 12),(R (R Z4691 u63 63) u127 127),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1414,Z5935,Z1414,Z1414⟩,⟨(R u45 Z2297 45),Z7086,(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R u126 Z3305 126)⟩,⟨⟨(R Z694 u16 16),Z5088,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1590 93),Z6206,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2486 u80 80) u104 104),(R (R (R Z7306 u16 16) u64 64) u80 80),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3875,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1091,Z5436,Z1091,Z1091⟩,⟨Z1948,(R Z6530 u64 64),Z1948,Z1948⟩,⟨Z2746,(R (R (R Z7473 u16 16) u64 64) u80 80),Z2746,Z2746⟩⟩,⟨⟨Z289,(R (R Z4368 u63 63) u127 127),Z289,Z289⟩,⟨Z1328,(R (R Z5662 u63 63) u127 127),Z1328,Z1328⟩,⟨Z2183,(R (R Z6784 u16 16) u80 80),Z2183,Z2183⟩,⟨(R Z2942 u125 125),(R Z7683 u88 88),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z510,(R Z4769 u8 8),Z510,Z510⟩,⟨(R u29 Z1469 29),Z6014,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2317 109),Z7181,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3357⟩,⟨⟨(R Z773 u80 80),Z5141,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z6298 u16 16) u80 80),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2515 113),(R (R Z7401 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4036 u8 8),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1140,Z5495,Z1140,Z1140⟩,⟨Z1985,(R Z6601 u104 104),Z1985,Z1985⟩,⟨(R u126 Z2777 126),Z7491,(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨(R Z325 u8 8),Z4450,(R Z325 u8 8),(R Z325 u8 8)⟩,⟨Z1355,(R Z5726 u103 103),Z1355,Z1355⟩,⟨Z2219,Z6835,Z2219,Z2219⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z7769 u104 104),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z558,(R (R Z4818 u8 8) u103 103),Z558,Z558⟩,⟨(R u93 Z1491 93),Z6078,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2357 109),Z7210,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3455⟩,⟨⟨(R u84 Z921 84),Z5179,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1737,(R (R Z6335 u16 16) u80 80),Z1737,Z1737⟩,⟨(R u113 Z2550 113),(R (R Z7419 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3691⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4174,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1187,(R Z5560 u103 103),Z1187,Z1187⟩,⟨Z2083,(R Z6670 u64 64),Z2083,Z2083⟩,⟨(R (R Z2838 u103 103) u127 127),Z7513,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R Z4592 u103 103),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1392,(R (R Z5810 u63 63) u127 127),Z1392,Z1392⟩,⟨Z2242,(R (R Z7053 u16 16) u80 80),Z2242,Z2242⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z7851 u64 64),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R u12 Z585 12),(R (R Z4879 u8 8) u103 103),(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u93 Z1531 93),(R Z6138 u104 104),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2409 109),(R Z7277 u64 64),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3505⟩,⟨⟨(R u84 Z968 84),Z5249,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R Z1817 u103 103),(R Z6398 u64 64),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2588 49),(R (R (R Z7436 u16 16) u80 80) u104 104),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3758⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31657 ok31657)
