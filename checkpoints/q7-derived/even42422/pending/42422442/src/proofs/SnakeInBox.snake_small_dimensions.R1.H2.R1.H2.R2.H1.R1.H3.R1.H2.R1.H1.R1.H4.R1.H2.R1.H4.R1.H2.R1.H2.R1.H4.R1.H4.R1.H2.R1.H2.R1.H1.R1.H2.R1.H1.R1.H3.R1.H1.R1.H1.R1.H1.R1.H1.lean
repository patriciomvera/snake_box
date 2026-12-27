import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s16849 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 140746883858444) (lf 1106053) (lf 1106053)) (lf 31339638464533) (lf 15101305037) (lf 3539325)) (node (node (lf 918828891648401540) (lf 2015264) (lf 918828891648401540) (lf 918828891648401540)) (lf 1564827) (lf 15906726091) (lf 105564793733166)) (node (node (lf 18144022421519) (lf 2015280) (lf 18144022421519) (lf 18144022421519)) (lf 1026932878649892996) (lf 16443662547) (lf 698136016963354636)) (node (lf 1417261) (lf 696403) (lf 3211529) (lf 17181138992))) (node (node (node (lf 13221568645) (lf 7305658328797149446158) (lf 13221568645) (lf 13221568645)) (lf 9002839869819446395028) (lf 140752589668568) (lf 138548129792016)) (node (node (lf 783705509597364358) (lf 101166076067876) (lf 783705509597364358) (lf 783705509597364358)) (lf 16980123837) (lf 139104127639725) (lf 112163071557696)) (node (node (lf 10773348927599370608644) (lf 1108004267937693752) (lf 10773348927599370608644) (lf 10773348927599370608644)) (lf 57729259986953) (lf 1135041812513980628) (lf 1130493676355878932)) (node (lf 1062952877763625100) (lf 9003002018649834406084) (lf 3424565) (lf 16846274670))) (node (node (node (lf 13355901063) (lf 90170020102166) (lf 13355901063) (lf 13355901063)) (lf 135801968320663) (lf 15638241477) (lf 8855220860888101011472)) (node (node (lf 79724123619464) (lf 140753998479396) (lf 79724123619464) (lf 79724123619464)) (lf 12953575607) (lf 9298226494919463764140) (lf 105565196386356)) (node (node (lf 126455515504774) (lf 1153040265150922822) (lf 126455515504774) (lf 126455515504774)) (lf 1044953874296258756) (lf 206715971371064) (lf 747687708499165220)) (node (lf 1071961176664260750) (lf 6510288981) (lf 3539279) (lf 8560027915313891016712))) (node (node (node (lf 13624254603) (lf 101158828245024) (lf 13624254603) (lf 13624254603)) (lf 105565532897460) (lf 16577781959) (lf 100066161770526)) (node (node (lf 117110136283269) (lf 1108013062822887462) (lf 117110136283269) (lf 117110136283269)) (lf 140750441922748) (lf 62129856946225) (lf 7822230229749414133804)) (node (node (lf 3825508361) (lf 2097398) (lf 3825508361) (lf 3825508361)) (lf 112713566560397) (lf 3129406) (lf 891803996086911014)) (node (lf 35737416605713) (lf 1827019) (lf 3285391) (lf 107761266884616)))) (node (node (node (node (lf 1204359) (lf 127552744914956) (lf 1204359) (lf 1204359)) (lf 93091568025198314593337380) (lf 16980353229) (lf 3441023)) (node (node (lf 3154255887) (lf 1099005860212703264) (lf 3154255887) (lf 3154255887)) (lf 2056371) (lf 1941613) (lf 131953073193006)) (node (node (lf 105014031999119) (lf 1071984262045827120) (lf 105014031999119) (lf 105014031999119)) (lf 598087) (lf 2007157) (lf 137998104920076)) (node (lf 59926403915789) (lf 133055135768722) (lf 3277077) (lf 1130531062167699512))) (node (node (node (lf 11074183301) (lf 1044913185855242254) (lf 11074183301) (lf 11074183301)) (lf 31339772698647) (lf 1925349) (lf 100065222246416)) (node (node (lf 1187857) (lf 108862657576996) (lf 1187857) (lf 1187857)) (lf 1135012671898681516) (lf 132507057823917) (lf 138551887888456)) (node (node (lf 98967590576260) (lf 108864805060676) (lf 98967590576260) (lf 98967590576260)) (lf 57730333745161) (lf 1135041811574325428) (lf 747682760361295894)) (node (lf 61026184060943) (lf 9003002017000365523092) (lf 3506497) (lf 76974940848136))) (node (node (node (lf 4899086345) (lf 108861718052886) (lf 4899086345) (lf 4899086345)) (lf 9076626847213796245654) (lf 15906676901) (lf 1474612)) (node (node (lf 9731948680) (lf 1044926379994775590) (lf 9731948680) (lf 9731948680)) (lf 12819292319) (lf 7584210991) (lf 131954281152576)) (node (node (lf 3825524773) (lf 130856380121176) (lf 3825524773) (lf 3825524773)) (lf 1044953874296258696) (lf 2056427) (lf 1130504672546062372)) (node (lf 35737416622125) (lf 14564360392) (lf 3473751) (lf 91268592222216))) (node (node (node (lf 9887797105876965343236) (lf 17180262432) (lf 9887797105876965343236) (lf 9887797105876965343236)) (lf 516157) (lf 1908841) (lf 116558836432926)) (node (node (lf 3691241495) (lf 1044936275599491120) (lf 3691241495) (lf 3691241495)) (lf 11953940565911115726917) (lf 1657386792662138928) (lf 698134917183275016)) (node (node (lf 7046897713) (lf 1108016365787005032) (lf 7046897713) (lf 7046897713)) (lf 130305886822541) (lf 141304224686273) (lf 1044926383417786406)) (node (lf 7583834161) (lf 1728667) (lf 3482023) (lf 127552476479496)))) (node (node (node (node (lf 1409359877) (lf 1153040261258608652) (lf 1409359877) (lf 1409359877)) (lf 134702322573461) (lf 193520556802136) (lf 1179664)) (node (node (lf 96216999387275) (lf 7969741127546529169444) (lf 96216999387275) (lf 96216999387275)) (lf 4362575925) (lf 68726792233005) (lf 109963242962996)) (node (node (lf 999903581552459918) (lf 108863999754296) (lf 999903581552459918) (lf 999903581552459918)) (lf 126457260597382) (lf 112434676543674628493180980) (lf 85221680873486)) (node (lf 130303739125925) (lf 64327135043605) (lf 3309861) (lf 135252278706203))) (node (node (node (lf 9597689991) (lf 130851414065166) (lf 9597689991) (lf 9597689991)) (lf 101717107957927) (lf 1990891) (lf 116557896908816)) (node (node (lf 18143082831881) (lf 129753378816036) (lf 18143082831881) (lf 18143082831881)) (lf 4362592287) (lf 139104127590605) (lf 98966650126366)) (node (node (lf 1026919682631049348) (lf 16510386244) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 110514274869385) (lf 135805928259766) (lf 1044920335768289302)) (node (lf 131403384971431) (lf 188022394601542) (lf 3293509) (lf 78074452492296))) (node (node (node (lf 79174032212100) (lf 140753998364694) (lf 79174032212100) (lf 79174032212100)) (lf 3825655861) (lf 6912794663) (lf 1671244)) (node (node (lf 12013707411) (lf 8560118003799113007142) (lf 12013707411) (lf 12013707411)) (lf 11806208975238779568176) (lf 132507192058031) (lf 138554572243056)) (node (node (lf 3288653833) (lf 130857453863016) (lf 3288653833) (lf 3288653833)) (lf 15772262603) (lf 141304224719085) (lf 1130533259848810532)) (node (lf 3288719377) (lf 680011) (lf 3490139) (lf 828737101985349640))) (node (node (node (lf 95117487743109) (lf 1098979471933243424) (lf 95117487743109) (lf 95117487743109)) (lf 417835) (lf 132506789404873) (lf 98967589650476)) (node (node (lf 100066162565266) (lf 13288128560) (lf 100066162565266) (lf 100066162565266)) (lf 117111747322053) (lf 141303419363561) (lf 747682759421771784)) (node (lf 3154485291) (lf 1062970472097464460) (lf 141304157569216) (lf 138001057775664)) (node (lf 3691421747) (lf 1810525) (lf 3449251) (lf 17180983304)))) (node (node (node (node (lf 4630814725) (lf 6125057700878335901710) (lf 4630814725) (lf 4630814725)) (lf 134702322458773) (lf 141302345490649) (lf 98965710602256)) (node (node (lf 96217938911371) (lf 11006246948) (lf 96217938911371) (lf 96217938911371)) (lf 8389107765) (lf 139104396091627) (lf 112162400469046)) (node (node (lf 53330676293663) (lf 129754720993336) (lf 53330676293663) (lf 53330676293663)) (lf 57729259987013) (lf 139104664461525) (lf 10403037198)) (node (lf 846771849111306380) (lf 134704738771141) (lf 3359023) (lf 15570526312))) (node (node (node (lf 10134610055) (lf 1153052356020912142) (lf 10134610055) (lf 10134610055)) (lf 135802102669479) (lf 7852564549) (lf 7084261372214724771856)) (node (node (lf 26939175837705) (lf 17181212708) (lf 26939175837705) (lf 26939175837705)) (lf 516151) (lf 9298240007368016167116) (lf 131951999451166)) (node (node (lf 100617059360903) (lf 130855172161606) (lf 100617059360903) (lf 100617059360903)) (lf 128107668906181) (lf 7852597305) (lf 118757658394656)) (node (lf 131404458745999) (lf 1777753) (lf 3359055) (lf 9127067656))) (node (node (node (lf 109960827576452) (lf 1044925280483049504) (lf 109960827576452) (lf 109960827576452)) (lf 4362543157) (lf 15638257831) (lf 2064508)) (node (node (lf 14161436819) (lf 118758396592166) (lf 14161436819) (lf 14161436819)) (lf 11806208974138999439392) (lf 131957436235950) (lf 7084333437505344225310)) (node (node (lf 7046750217) (lf 16510713964) (lf 7046750217) (lf 7046750217)) (lf 1679437) (lf 9445872513899808129212) (lf 91269867372582)) (node (lf 62125695688721) (lf 1810635) (lf 3490145) (lf 140746615554056))) (node (node (node (lf 774698310208405636) (lf 14496235552) (lf 774698310208405636) (lf 774698310208405636)) (lf 1548443) (lf 131957033582792) (lf 116559775957036)) (node (node (lf 1302683) (lf 14496235568) (lf 1302683) (lf 1302683)) (lf 117111478853765) (lf 140753663541480) (lf 10402988040)) (node (lf 11745452171) (lf 183623408467982) (lf 3449251) (lf 127553751547952)) (node (lf 12282388627) (lf 6241820749) (lf 3416479) (lf 78074720927756))))) (node (node (node (node (node (lf 1138821) (lf 90169349013516) (lf 1138821) (lf 1138821)) (lf 64325255864357) (lf 16980386013) (lf 3359103)) (node (node (lf 1171471) (lf 2097184) (lf 1171471) (lf 1171471)) (lf 2056383) (lf 15906726059) (lf 109962840309806)) (node (node (lf 10551816850933027127318) (lf 2097200) (lf 10551816850933027127318) (lf 10551816850933027127318)) (lf 1026937276696404100) (lf 16443662515) (lf 85221546655756)) (node (lf 26941055082509) (lf 16309199059) (lf 3195149) (lf 891813891691561016))) (node (node (node (lf 10000375941) (lf 91268994875406) (lf 10000375941) (lf 10000375941)) (lf 9002857884217955877012) (lf 140752589652184) (lf 94567664025616)) (node (node (lf 783713206245908618) (lf 8560118002699601379364) (lf 783713206245908618) (lf 783713206245908618)) (lf 12685058221) (lf 130307900154029) (lf 116561118134336)) (node (node (lf 99517413499013) (lf 1108013064030847032) (lf 99517413499013) (lf 99517413499013)) (lf 57730333745221) (lf 1135041812513980596) (lf 828747553519894548)) (node (lf 1433647) (lf 8117540287063797563540) (lf 3424567) (lf 2056438))) (node (node (node (lf 13356032135) (lf 10066722838) (lf 13356032135) (lf 13356032135)) (lf 7010591510958326464662) (lf 15638241445) (lf 1294366)) (node (node (lf 79724123619464) (lf 828753594659766310) (lf 79724123619464) (lf 79724123619464)) (lf 12953575599) (lf 9298240007367613317292) (lf 123157382692916)) (node (node (lf 126456052375686) (lf 1108013064970371142) (lf 126456052375686) (lf 126456052375686)) (lf 972888033719779464) (lf 206715166064696) (lf 90170355744804)) (node (lf 1071961176664227982) (lf 6510288969) (lf 3359063) (lf 1153011673687425032))) (node (node (node (lf 13624270987) (lf 393248) (lf 13624270987) (lf 13624270987)) (lf 12416630964) (lf 16577781927) (lf 105563719991326)) (node (node (lf 98966046916740) (lf 1153049059096592422) (lf 98966046916740) (lf 98966046916740)) (lf 140750441922744) (lf 62129856913457) (lf 8855301941074556616748)) (node (node (lf 7046897701) (lf 1108013066178330712) (lf 7046897701) (lf 7046897701)) (lf 130305886871693) (lf 25636487230) (lf 11141341222)) (node (lf 62126769446957) (lf 2056415) (lf 3375473) (lf 1107993269600026632)))) (node (node (node (node (lf 1204363) (lf 129751768203276) (lf 1204363) (lf 1204363)) (lf 101716973740197) (lf 15101321375) (lf 3473791)) (node (node (lf 3154370575) (lf 140753461166112) (lf 3154370575) (lf 3154370575)) (lf 1400987) (lf 68727060930637) (lf 138550143057966)) (node (node (lf 855771350710796430) (lf 140753058463792) (lf 855771350710796430) (lf 855771350710796430)) (lf 127007083520135) (lf 8389566549) (lf 10403020812)) (node (lf 90673421238059478307651620) (lf 1744981) (lf 3359007) (lf 1071957876786708536))) (node (node (node (lf 13221798021) (lf 101164599672846) (lf 13221798021) (lf 13221798021)) (lf 11437260579666835947558) (lf 1990885) (lf 105562780467216)) (node (node (lf 9346855575561) (lf 8560181053094384680996) (lf 9346855575561) (lf 9346855575561)) (lf 1564735) (lf 139104396091597) (lf 138552156323916)) (node (node (lf 125356406571173) (lf 118760409858116) (lf 125356406571173) (lf 125356406571173)) (lf 12101532526851584983048) (lf 16577872102) (lf 85222217875478)) (node (lf 91277957943850287122169894) (lf 9003002018649834291348) (lf 3522881) (lf 6051171642093026263048))) (node (node (node (lf 9740205138888510980100) (lf 130851950936086) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 9076653869361651826838) (lf 16443547845) (lf 1490998)) (node (node (lf 9731932296) (lf 1071947978161651750) (lf 9731932296) (lf 9731932296)) (lf 12819226783) (lf 7584210991) (lf 138551351017536)) (node (node (lf 2617548809) (lf 16510550104) (lf 2617548809) (lf 2617548809)) (lf 1044953874296242312) (lf 1711436585663037500) (lf 11007123492)) (node (lf 26941189365777) (lf 15034163400) (lf 3490135) (lf 7969741112153366380552))) (node (node (node (lf 95117487743115) (lf 12348489760) (lf 95117487743115) (lf 95117487743115)) (lf 499763) (lf 7584161865) (lf 131951999451166)) (node (node (lf 100615985488019) (lf 1071957873766367280) (lf 100615985488019) (lf 100615985488019)) (lf 11953940561512800755716) (lf 1657386792527921200) (lf 85221278220296)) (node (node (lf 7046832137) (lf 1108019664321937512) (lf 7046832137) (lf 7046832137)) (lf 1062970472097464516) (lf 141304224555201) (lf 1071947981182058534)) (node (lf 7583703057) (lf 2056395) (lf 3506545) (lf 129751499767816)))) (node (node (node (node (lf 4630585349) (lf 1107967981234864142) (lf 4630585349) (lf 4630585349)) (lf 103916265447589) (lf 1585320401323098144) (lf 86871082516496)) (node (node (lf 87420906365063) (lf 8560036937906308562980) (lf 87420906365063) (lf 87420906365063)) (lf 4362575917) (lf 110016382146554406048989228) (lf 116560312827956)) (node (node (lf 8191210140077751713934) (lf 1107994372332896312) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 15436669062) (lf 139104664576213) (lf 747682759824424974)) (node (lf 103915460010125) (lf 119311307530437) (lf 3309863) (lf 16845930564))) (node (node (node (lf 10134560903) (lf 17181032462) (lf 10134560903) (lf 10134560903)) (lf 101717107957911) (lf 133056612319460) (lf 131951059927056)) (node (node (lf 26939175854089) (lf 130852890460196) (lf 26939175854089) (lf 26939175854089)) (lf 532543) (lf 139104127590573) (lf 100066161770526)) (node (node (lf 1368103) (lf 118760544075846) (lf 1368103) (lf 1368103)) (lf 128107668906183) (lf 16577773750) (lf 1071941933532561430)) (node (lf 131403384971407) (lf 1540279456575832086) (lf 3375433) (lf 8559928836122088685576))) (node (node (node (lf 900799099506311300) (lf 747687700647411744) (lf 900799099506311300) (lf 900799099506311300)) (lf 4362543159) (lf 16040927463) (lf 1736788)) (node (node (lf 14161191059) (lf 108862791794726) (lf 14161191059) (lf 14161191059)) (lf 11806208975238779568160) (lf 131957436268774) (lf 6420241643651337650206)) (node (node (lf 7046832167) (lf 16510681192) (lf 7046832167) (lf 7046832167)) (lf 13758980235) (lf 141304224653533) (lf 1130537657895387172)) (node (lf 7583703087) (lf 1558296054108602394) (lf 3318163) (lf 9127198728))) (node (node (node (lf 112709673787525) (lf 13153894432) (lf 112709673787525) (lf 112709673787525)) (lf 1564861) (lf 132506789388489) (lf 100067101294636)) (node (node (lf 100065692762246) (lf 1044943972181000240) (lf 100065692762246) (lf 100065692762246)) (lf 125907840344261) (lf 141303419347177) (lf 85221278351368)) (node (lf 11745468587) (lf 1062970472097415308) (lf 141304157438144) (lf 108862053597232)) (node (lf 12282405043) (lf 6510321749) (lf 3219847) (lf 8560262102494514708488)))) (node (node (node (node (lf 9463472261) (lf 738668407435853838) (lf 9463472261) (lf 9463472261)) (lf 6936804533563976614036) (lf 123709958095064) (lf 100065222246416)) (node (node (lf 96217938911367) (lf 972867685371478052) (lf 96217938911367) (lf 96217938911367)) (lf 8389107757) (lf 132507057873101) (lf 116560447045686)) (node (node (lf 53330676293649) (lf 130854232637496) (lf 53330676293649) (lf 53330676293649)) (lf 40136939708425) (lf 139104664461493) (lf 1044920335231418382)) (node (lf 1062952877763674276) (lf 119311307415701) (lf 3457327) (lf 16846225512))) (node (node (node (lf 11208351879) (lf 140753998299150) (lf 11208351879) (lf 11208351879)) (lf 135802102669463) (lf 6778560549) (lf 6420241635954756255760)) (node (node (lf 26940249612301) (lf 8560262117887677497380) (lf 26940249612301) (lf 26940249612301)) (lf 4228243487) (lf 9298240007368016167084) (lf 95669054717996)) (node (node (lf 127005875364007) (lf 134153707094086) (lf 127005875364007) (lf 127005875364007)) (lf 119310502109321) (lf 7852466233) (lf 127553751547936)) (node (lf 855780147877691534) (lf 729173) (lf 3408207) (lf 1044909887320227848))) (node (node (node (lf 1006739467) (lf 91262686642208) (lf 1006739467) (lf 1006739467)) (lf 466997) (lf 16577847527) (lf 94568603549726)) (node (node (lf 7748434236364146507923) (lf 127554489745446) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 141300197728441) (lf 131407344877742) (lf 8855220868584682405918)) (node (node (lf 3825606693) (lf 134156391448686) (lf 3825606693) (lf 3825606693)) (lf 59928551661581) (lf 9335178535360133824700) (lf 137999849750566)) (node (lf 4362477613) (lf 2056413) (lf 3514795) (lf 101164197019656))) (node (node (node (lf 918813498284261508) (lf 15570108448) (lf 918813498284261508) (lf 918813498284261508)) (lf 2056381) (lf 131957033566408) (lf 131952938975276)) (node (node (lf 1269907) (lf 15570108464) (lf 1269907) (lf 1269907)) (lf 117111747289221) (lf 140753663525096) (lf 16845438984)) (node (lf 15772016811) (lf 183625824419854) (lf 3482023) (lf 138004279394352)) (node (lf 16308953267) (lf 8389369941) (lf 3441021) (lf 8781289767206029213708))))) (node (node (node (node (node (lf 1204357) (lf 9395634188) (lf 1204357) (lf 1204357)) (lf 64325255864341) (lf 14832804045) (lf 3383707)) (node (node (lf 25840603766799) (lf 1044953867785797664) (lf 25840603766799) (lf 25840603766799)) (lf 1466539) (lf 16040943819) (lf 112161863598126)) (node (node (lf 10551816850933027127310) (lf 1044953867785797680) (lf 10551816850933027127310) (lf 10551816850933027127310)) (lf 1026937276964839556) (lf 16577880243) (lf 1130493675819008012)) (node (lf 59926672416805) (lf 14295916691) (lf 3211535) (lf 12349300792))) (node (node (node (lf 11074117765) (lf 8560036925811680657422) (lf 11074117765) (lf 11074117765)) (lf 9002857885867424645268) (lf 876645) (lf 95667175669776)) (node (node (lf 783713206245908614) (lf 9002839860469435924516) (lf 783713206245908614) (lf 783713206245908614)) (lf 16980091061) (lf 139104396091621) (lf 131954281152576)) (node (node (lf 125906229502117) (lf 1108019661100711992) (lf 125906229502117) (lf 125906229502117)) (lf 48933166948361) (lf 1135041812513849524) (lf 1130504671472320532)) (node (lf 26941189316623) (lf 9003002018649834406036) (lf 3375425) (lf 2097307))) (node (node (node (lf 7305658333200028598407) (lf 101165136543766) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 9076653869361651925158) (lf 16443613413) (lf 1409068)) (node (node (lf 79724123619464) (lf 11140464678) (lf 79724123619464) (lf 79724123619464)) (lf 12953575583) (lf 1957999) (lf 131953475846196)) (node (node (lf 1035927981531652230) (lf 140753998757958) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 1044945627757707400) (lf 2072827) (lf 137999715532836)) (node (lf 8781505959233624260750) (lf 123709622493385) (lf 3408215) (lf 747672308155727880))) (node (node (node (lf 7453250302387237781643) (lf 127550328537120) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 12886417590) (lf 15503777959) (lf 109961766567966)) (node (node (lf 116558232961156) (lf 1108016361357819942) (lf 116558232961156) (lf 116558232961156)) (lf 140750441906360) (lf 62129722695729) (lf 8855301942174068244526)) (node (node (lf 7046733833) (lf 1108019663248195672) (lf 7046733833) (lf 7046733833)) (lf 130306960629957) (lf 25636487230) (lf 16845684774)) (node (lf 62125695672337) (lf 1826971) (lf 3408241) (lf 108860778528776)))) (node (node (node (node (lf 80273610948740) (lf 16509927436) (lf 80273610948740) (lf 80273610948740)) (lf 101716973740181) (lf 1843297) (lf 3506559)) (node (node (lf 81604190059559036492267526) (lf 6789149506826970382372) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (lf 2056363) (lf 68727060930605) (lf 100067638165556)) (node (node (lf 999886538786652302) (lf 135255903027248) (lf 999886538786652302) (lf 999886538786652302)) (lf 15436677319) (lf 8389566517) (lf 1130533258238197772)) (node (lf 90673421238059478307651596) (lf 64327403610181) (lf 3473695) (lf 1098979474550980664))) (node (node (node (lf 1105927) (lf 1107994369514323982) (lf 1105927) (lf 1105927)) (lf 11437260579666835947542) (lf 1925351) (lf 109960827043856)) (node (node (lf 18143082831885) (lf 118758262374436) (lf 18143082831885) (lf 18143082831885)) (lf 4362592311) (lf 139104396091565) (lf 138552693194836)) (node (node (lf 125355869642884) (lf 127556503011396) (lf 125355869642884) (lf 125355869642884)) (lf 119310502125765) (lf 135805928259766) (lf 891797948437413910)) (node (lf 91277957943850287122169870) (lf 5973368855) (lf 3195205) (lf 6124958618387998687240))) (node (node (node (lf 110510650499207) (lf 16510009366) (lf 110510650499207) (lf 110510650499207)) (lf 9076653868811560468630) (lf 16443547813) (lf 1572928)) (node (node (lf 1543675923) (lf 140748628820006) (lf 1543675923) (lf 1543675923)) (lf 1581121) (lf 909359) (lf 116561923440716)) (node (node (lf 7046750245) (lf 17181638744) (lf 7046750245) (lf 7046750245)) (lf 1663051) (lf 1711436585662906428) (lf 16845668388)) (node (lf 62125695688749) (lf 761939) (lf 3391835) (lf 8560036922513145774088))) (node (node (node (lf 112709673787531) (lf 972878680487821344) (lf 112709673787531) (lf 112709673787531)) (lf 499755) (lf 925801) (lf 138549069316126)) (node (node (lf 100615985488007) (lf 135252278706224) (lf 100615985488007) (lf 100615985488007)) (lf 11953940565910847266820) (lf 132507192107241) (lf 738675560167014408)) (node (node (lf 7046897673) (lf 1153055660998295662) (lf 7046897673) (lf 7046897673)) (lf 990904631520952460) (lf 141303419248833) (lf 140748629696550)) (node (lf 62126769446929) (lf 1663131) (lf 3277173) (lf 130851011411976)))) (node (node (node (node (lf 4630618117) (lf 78068547059726) (lf 4630618117) (lf 4630618117)) (lf 101716973625493) (lf 193520556802080) (lf 94567664025616)) (node (node (lf 96216999387271) (lf 1153012775078117412) (lf 96216999387271) (lf 96216999387271)) (lf 8389140541) (lf 110016824881924623630434348) (lf 105565330604086)) (node (node (lf 35736342749201) (lf 1153030368606601272) (lf 35736342749201) (lf 35736342749201)) (lf 1646665) (lf 139104664576181) (lf 85221681004558)) (node (lf 130304812884133) (lf 119311307530389) (lf 3391789) (lf 13288824902))) (node (node (node (lf 11208302727) (lf 1108004265119121422) (lf 11208302727) (lf 11208302727)) (lf 105015777091735) (lf 1876069) (lf 138548129792016)) (node (node (lf 26940249612303) (lf 134151425392676) (lf 26940249612303) (lf 26940249612303)) (lf 4228309039) (lf 130307497500845) (lf 116558836432926)) (node (node (lf 3691372583) (lf 127556637229126) (lf 3691372583) (lf 3691372583)) (lf 119310502125705) (lf 135805928259766) (lf 10402267168)) (node (lf 105015105872015) (lf 188022394601494) (lf 3457357) (lf 747672307484590088))) (node (node (node (lf 109960357789828) (lf 90163174998048) (lf 109960357789828) (lf 109960357789828)) (lf 466999) (lf 16577798375) (lf 1835104)) (node (node (lf 12013723795) (lf 8560181054193896308774) (lf 12013723795) (lf 12013723795)) (lf 11806208975238779502624) (lf 1080995317913796782) (lf 7084324430306089467934)) (node (node (lf 3825524745) (lf 17181769832) (lf 3825524745) (lf 3825524745)) (lf 15772246155) (lf 9445872513900345131228) (lf 138005219409956)) (node (lf 35737416622097) (lf 1827037) (lf 3375457) (lf 1044909887320358920))) (node (node (node (lf 112711552868493) (lf 13288128544) (lf 112711552868493) (lf 112711552868493)) (lf 1548467) (lf 131957033582820) (lf 105564659515436)) (node (node (lf 100066162565254) (lf 135253218345008) (lf 100066162565254) (lf 100066162565254)) (lf 112713432342661) (lf 132507124990184) (lf 137997836484616)) (node (lf 11611234443) (lf 7449665551) (lf 141303352131776) (lf 1269808)) (node (lf 12148170899) (lf 6510321741) (lf 3375485) (lf 1108013060809621512)))) (node (node (node (node (lf 10000343173) (lf 90169483231246) (lf 10000343173) (lf 10000343173)) (lf 9002857885867424759972) (lf 1153045214564942040) (lf 105562780467216)) (node (node (lf 6420178585566483398790) (lf 1044925280483147812) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 12953559221) (lf 132507057873069) (lf 131953610063926)) (node (node (lf 1351717) (lf 16510287928) (lf 1351717) (lf 1351717)) (lf 57730333745223) (lf 139104664330421) (lf 1071941932995690510)) (node (lf 1062944631225090188) (lf 134704738771093) (lf 3522863) (lf 15838961772))) (node (node (node (lf 13355835527) (lf 90169885884436) (lf 13355835527) (lf 13355835527)) (lf 100617327796375) (lf 15906709733) (lf 7084324422609508073488)) (node (node (lf 26940249612297) (lf 1108013062688669732) (lf 26940249612297) (lf 26940249612297)) (lf 516143) (lf 8855504637150434525356) (lf 98967589650476)) (node (node (lf 100067236438150) (lf 16510402630) (lf 100067236438150) (lf 100067236438150)) (lf 128106595131529) (lf 7047159865) (lf 17181138976)) (node (lf 1071961176664260774) (lf 794713) (lf 3457359) (lf 90169080578056))) (node (node (node (lf 9597722763) (lf 11140382752) (lf 9597722763) (lf 9597722763)) (lf 532537) (lf 16040911047) (lf 95668115193886)) (node (node (lf 10182981059645083369476) (lf 130853024677926) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 106115624304824) (lf 1974385) (lf 7084333445201925619756)) (node (node (lf 3288637449) (lf 16510730350) (lf 3288637449) (lf 3288637449)) (lf 12249124504285601153036) (lf 3129454) (lf 828753601303609382)) (node (lf 3288702993) (lf 1810587) (lf 3539297) (lf 8560117987306438590472))) (node (node (node (lf 918828891648401546) (lf 15838576672) (lf 918828891648401546) (lf 918828891648401546)) (lf 1564851) (lf 7449976939) (lf 138550008840236)) (node (node (lf 1269899) (lf 15838576688) (lf 1269899) (lf 1269899)) (lf 1026937276964864197) (lf 1990771) (lf 1130531058946473992)) (node (lf 15771984011) (lf 183625824387086) (lf 3547567) (lf 138004547862576)) (node (lf 1089971177462849682) (lf 8389369933) (lf 3473789) (lf 1107963583054069772))))) (node (node (node (node (node (lf 1138823) (lf 1071933684510490636) (lf 1138823) (lf 1138823)) (lf 64324987297813) (lf 16980353237) (lf 3408255)) (node (node (lf 2080514063) (lf 1098997064119549984) (lf 2080514063) (lf 2080514063)) (lf 1466523) (lf 9224444023324234301610) (lf 116559910174766)) (node (node (lf 10551816850382935736334) (lf 135254426452016) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 1630279) (lf 9224480056519836713138) (lf 85221546786828)) (node (lf 59926672416781) (lf 16309182611) (lf 3195157) (lf 16845832248))) (node (node (node (lf 13221601413) (lf 9529851918) (lf 13221601413) (lf 13221601413)) (lf 1499191) (lf 1892581) (lf 98965710602256)) (node (node (lf 783713206178758790) (lf 107763145932836) (lf 783713206178758790) (lf 783713206178758790)) (lf 16980091053) (lf 132507057823949) (lf 138551351017536)) (node (node (lf 125906229436549) (lf 140753998643256) (lf 125906229436549) (lf 125906229436549)) (lf 57729259970569) (lf 1103514964915290292) (lf 1130537656821645332)) (node (lf 61026184060967) (lf 9002984002601856041108) (lf 3408193) (lf 2097403))) (node (node (node (lf 1122313) (lf 1107986673469685782) (lf 1122313) (lf 1122313)) (lf 9076653869361651925142) (lf 15906676933) (lf 1425454)) (node (node (lf 9731948684) (lf 972868784883105830) (lf 9731948684) (lf 9731948684)) (lf 12819292335) (lf 925807) (lf 138550545711156)) (node (node (lf 3288653861) (lf 127557845188696) (lf 3288653861) (lf 3288653861)) (lf 8560262138234951729288) (lf 2056435) (lf 828752501791981604)) (node (lf 3288719405) (lf 15034163412) (lf 3424599) (lf 6789149491433807593480))) (node (node (node (lf 42334217707533) (lf 129749620228128) (lf 42334217707533) (lf 42334217707533)) (lf 12886417588) (lf 9076870068535266164902) (lf 112160789856286)) (node (node (lf 1237015) (lf 12348489776) (lf 1237015) (lf 1237015)) (lf 1613893) (lf 1657386792662171696) (lf 9298239993616737894484)) (node (node (lf 3825606665) (lf 140753998905432) (lf 3825606665) (lf 3825606665)) (lf 121509793800333) (lf 141304224686305) (lf 972868789379727398)) (node (lf 4362477585) (lf 1728715) (lf 3457393) (lf 118756383326216)))) (node (node (node (node (lf 1089541) (lf 17181016076) (lf 1089541) (lf 1089541)) (lf 134702591025331) (lf 53332555800609) (lf 3539327)) (node (node (lf 87420906365067) (lf 91270471270436) (lf 87420906365067) (lf 87420906365067)) (lf 9224227824150015983770) (lf 62129722466349) (lf 105565196386356)) (node (node (lf 999903581552459926) (lf 140753461166128) (lf 999903581552459926) (lf 999903581552459926)) (lf 13423403142) (lf 7852433461) (lf 698140415144149006)) (node (lf 95119232770189) (lf 48933972254741) (lf 3490079) (lf 1130537659237564472))) (node (node (node (lf 4764852231) (lf 127552879132686) (lf 4764852231) (lf 4764852231)) (lf 11437260579116744491030) (lf 1990887) (lf 112159850332176)) (node (node (lf 26939175854093) (lf 127554355527716) (lf 26939175854093) (lf 26939175854093)) (lf 4362592303) (lf 132507057627309) (lf 138554572243056)) (node (node (lf 125356406513796) (lf 130855037943876) (lf 125356406513796) (lf 125356406513796)) (lf 128106595147973) (lf 16577872054) (lf 10403102742)) (node (lf 96218744414351) (lf 5973270551) (lf 3260741) (lf 639585917098639368))) (node (node (node (lf 110510650499205) (lf 1108013061749145622) (lf 110510650499205) (lf 110510650499205)) (lf 1515577) (lf 15369543845) (lf 1638472)) (node (node (lf 10134659219) (lf 101166210285606) (lf 10134659219) (lf 10134659219)) (lf 35737953509409) (lf 132507192090799) (lf 138553498501216)) (node (node (lf 3825606695) (lf 129757942218856) (lf 3825606695) (lf 3825606695)) (lf 630859) (lf 1711436585126035516) (lf 1044925283906158628)) (node (lf 4362477615) (lf 761931) (lf 3473755) (lf 1153012773199069192))) (node (node (node (lf 112711552835723) (lf 1044936275599491104) (lf 112711552835723) (lf 112711552835723)) (lf 516139) (lf 860233) (lf 95669054717996)) (node (node (lf 86871553228934) (lf 13153894448) (lf 86871553228934) (lf 86871553228934)) (lf 11953940565911115702276) (lf 141303419363565) (lf 1130493675550572552)) (node (node (lf 1400875) (lf 140753999085678) (lf 1400875) (lf 1400875)) (lf 1062962225558880396) (lf 141304157569248) (lf 101165472088112)) (node (lf 91882494649641645491191824) (lf 9224371956932425629850) (lf 3424633) (lf 16509894664)))) (node (node (node (node (lf 4630683653) (lf 9529720846) (lf 4630683653) (lf 4630683653)) (lf 134702591025317) (lf 193520556769312) (lf 95667175669776)) (node (node (lf 96217938927759) (lf 828752495148138532) (lf 96217938927759) (lf 96217938927759)) (lf 4094074925) (lf 110016824881924623227781164) (lf 109963377180726)) (node (node (lf 53328528793617) (lf 127555697705016) (lf 53328528793617) (lf 53328528793617)) (lf 48933166964805) (lf 134706483601589) (lf 828747553117241358)) (node (lf 130303739076749) (lf 121510599237781) (lf 3457325) (lf 16845946950))) (node (node (node (lf 13355786375) (lf 1153040261392826382) (lf 13355786375) (lf 13355786375)) (lf 101717107859607) (lf 7315693637) (lf 6420178585559972954128)) (node (node (lf 18143082815497) (lf 16510124068) (lf 18143082815497) (lf 18143082815497)) (lf 4228309023) (lf 139104127393965) (lf 123155906297886)) (node (node (lf 10847144912193109417990) (lf 129755660517446) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 128106595147913) (lf 7852597337) (lf 1269792)) (node (lf 131403384938639) (lf 188022394503190) (lf 3490125) (lf 74770012176392))) (node (node (node (lf 109960827576454) (lf 11006148640) (lf 109960827576454) (lf 109960827576454)) (lf 4362543157) (lf 15638257863) (lf 1966192)) (node (node (lf 14161207443) (lf 1153030367398641702) (lf 14161207443) (lf 14161207443)) (lf 11806208975238511067168) (lf 131957436268718) (lf 9297933719155262193694)) (node (node (lf 7046897703) (lf 130857722298476) (lf 7046897703) (lf 7046897703)) (lf 128656552321162) (lf 9445872513900345000124) (lf 140748495478820)) (node (lf 62126769446959) (lf 1810643) (lf 3408225) (lf 1071931485487235080))) (node (node (node (lf 112711552835717) (lf 972886377069330464) (lf 112711552835717) (lf 112711552835717)) (lf 1548459) (lf 128108541542600) (lf 112161729380396)) (node (node (lf 253979) (lf 140750776483888) (lf 253979) (lf 253979)) (lf 125908377215173) (lf 140753663541484) (lf 1130504670667014152)) (node (lf 15772000427) (lf 183625824419910) (lf 1157563658807279808) (lf 2056240)) (node (lf 16308936883) (lf 8389402717) (lf 3391869) (lf 1153049057083326472)))) (node (node (node (node (lf 11074084997) (lf 747675606690611214) (lf 11074084997) (lf 11074084997)) (lf 9002857885867424759956) (lf 140752589668572) (lf 116557896908816)) (node (node (lf 711647915559436422) (lf 140748494602276) (lf 711647915559436422) (lf 711647915559436422)) (lf 12953559213) (lf 139104127639757) (lf 138550679928886)) (node (node (lf 3557138469) (lf 17181376568) (lf 3557138469) (lf 3557138469)) (lf 48933166964745) (lf 134705544077493) (lf 1130534357884059662)) (node (lf 1062952877763674252) (lf 134704470204565) (lf 3309873) (lf 15973179502))) (node (node (node (lf 11208417415) (lf 108861583835156) (lf 11208417415) (lf 11208417415)) (lf 105015642742935) (lf 16443580645) (lf 7084333429808762830864)) (node (node (lf 79724190736521) (lf 1153049058962374692) (lf 79724190736521) (lf 79724190736521)) (lf 516127) (lf 9298240007368015970476) (lf 131952938975276)) (node (node (lf 126456052433063) (lf 17181491270) (lf 126456052433063) (lf 126456052433063)) (lf 128107668906121) (lf 206715971502136) (lf 17181925408)) (node (lf 1071952929991475342) (lf 729161) (lf 3490127) (lf 7969732104954111623176))) (node (node (node (lf 11476770955) (lf 1044926379994693664) (lf 11476770955) (lf 11476770955)) (lf 106115288719541) (lf 16040911015) (lf 98966650126366)) (node (node (lf 117110136283283) (lf 8560262118987189125158) (lf 117110136283283) (lf 117110136283283)) (lf 1153027620231151800) (lf 62129856946281) (lf 7084360466799689891884)) (node (node (lf 7046832165) (lf 17181818990) (lf 7046832165) (lf 7046832165)) (lf 130305886871749) (lf 25636487230) (lf 1130504672680280102)) (node (lf 7583703085) (lf 1827027) (lf 3309933) (lf 1107986672530161672))) (node (node (node (lf 918828891447050372) (lf 15972810784) (lf 918828891447050372) (lf 918828891447050372)) (lf 1564843) (lf 16040960235) (lf 100067235512366)) (node (node (lf 1302559) (lf 15972810800) (lf 1302559) (lf 1302559)) (lf 954875284611965060) (lf 16577896691) (lf 140747891343368)) (node (lf 1053937981860438154) (lf 1504262753647902734) (lf 3383707) (lf 130852286480432)) (node (lf 1482805) (lf 15101305045) (lf 3506557) (lf 9395503116))))))
set_option maxRecDepth 524288 in
private def p16849 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x142113c3a707ae0eaa09bc83d114222d407a82050d2100564578a470f7a0054327833f026e089c0288005146203ca113c8ad048222a209bc8af148e1ef400a8137044e28fc44780c71462192c09a8647012e03c21c6c43f09e227e2113c8af148e1ef4454864f067e0904456413791520054327833d114e0cfc45680bf1132207445c888f034a0ebc42081371462089c38f883c844f005c1c688b5116e11544e7413788a2207401785b10ba6164c1138136917322b4454845913b209061d78840802b005421a8241067a229c21b88b1117222dc279859e8483228423b845914cd005645080150482210251dc43f0b3f115423a424194ce11641208142802b00544478a6511410bae50f82c703df0a140dd40159152297c40188a114c6295c453801508b205040d1847908ee137421e88b106b60bac2d885d30b3e22640c38a3b03dd297e4508a5f14cf223c532c14f1131297e22c814314be2104120c241116d297e4548a5f14c70cfc530c3af1159297e00d805494bb09dc0dd4a5b867e296623b842b0a55295e22c833d1491294e0138a52949f0e6c1ce8a4f114d2956119828e94a70da4180436786ce0d841f74a51872222d2527c4391169291e52388ae949b115c1978a49888211da523ca4711422924525c88f02a22262524c459028608e445b4a4782ce2262522c47f116528be11c814289db13b44e544b9945e12e2521c4570625290627f852a947f11644ec4a3d87160e6c17688a694770b3c42b4a39848214ba008c00f0026004441e88a70736110419c8302946f22cc27888b8844f089c29788b6946b00042258399060528ce1f0836a8a6b116c29a843109b528c611d88b6945f10c4290438d88720e3417649c9808627224fec44b073227f2125c03300a90926124827d049528b621f8476844b00040774221807a0c4207ac22504ea0882078c0f5001203c212bc2570a4914a601281288a4b097434744c387fe0f1420d44bf8a5210ac2924429898610a425f4a2b8806159c20f45978bd2165a514c5710841289e2278130944b13fc2914a2389b613d2088c27904e6102c0884a21880615c20a2c2c90596051250fc2c70485033e06780ee943b111c1b484c294370f043294a19888e2222505ca0b0ff202ec41345338a8a15ca297c52f085e14ca26fc8fd11fe137c47d499181f226441f74a1785862712211c1170ca9108621183d5084128561168a138c12168e2f885a29423195408d864c941f102c20d4a0d8c9a04543214a0b816a02b44024a0980ba01ea1c1c3830a0d083610680e292cb05d4006492585860b722f6c5ed0a7214dc49045ed924a14f44b245e18bc217b2503c1f3051d202605b8808940b035c1c44a0388be00d40a04a0180ae00c406349ff872627f23c7c0090016027a393c173037508063c782010e4d27f619d89fb80420c0a4fcc45308e9216615782d08bdf17ec2a085798af217ba429c9f910a6217c0a3885890a7057c0a9885293f32154432814d10b527de05b80bd100927d630d80e90c2527ce14c854a93e3117c21945018a8e14041f749ef8ffe02bc40b49ed8a3a155a040c0cf01c901f603e8003010127ae20282f106d927a607b82bb01160412289c5190a2610ca4f3c29b0922153a2d4c5d90bb616a2087c0f9021d260e1fe848b1305045e08b86428ab310242ac49e58a8a155c2ac84ff088a10ca172c01f05c7113410b812e80b30b9413982e280af0164000805693c712141ab49e1808227024efc4150ac627764bd85d493b7110417e49d9846e050a4ebc459028507ee0fd828e93ab002c077471f819e03ca38ec71f0e3a0fba4e9c44f00560c024e8c5d30b61273e27f8530939b0344147406581fa0192302c45d08ca06f21a3c14308b211941a3458b8c0a162a4c6c4c5038116362bd858c8b7b26342de49cb88fe134a4e4c4650621181630285d4938f10c429149c582e607024e1c405074527062308312937f26c420a49bd88ca0c4a4ddc465028926e615082e08b7318142dc45898bc216224dbc4ff0a4126d6200836c936715142ac457b8af616f22cac5f90b2926c62fb85d68b87170c30285f48b97176c2e545c78af2171a2c8c5b10ba616424d7c0f901fa027a4d6c50d053215324d5c46d023e2272444c47f0975221e2f184e6910b116c269486d82e606f223dc47b0a6e14e4436447b90de14ec442447988f2109c23d487190e2221c29e8888935310bc21884d2934f109c21484d2934b116c296460389d2178e30186050bc5179e2bd85e6934725ec2fa49a1853e0b720e2c285038926764ce82d2933f05cc0cf499d85b2158a4bac4c712e9266e1a983ee9333151415384b70ab5265e23684e8932b00e404f499389b20b4204dc09b0221264606b810e92ff07cc2d3c17305460a3a26cc5f70b4d135e26b842d09b10296043897e8147028c00380a48b57183c168857d8afa16aa2cec57d0b39157e264855e931f131c2ae498d8bd2182a4c5c563035a182c2cdc5e90b35262626385628b3306b42f186050b31261e067800c930b03e4088498389ce153c2f285f78bf217da4c0c6050b1525fe07b84c7057e158c082897d8c1a163e2ed858e92f71814301457f8c06182c2bf857b0bea16f42a78979879e0dea4bbc29d05b925d6159856312e70b5416cc6030c0a169216bc2d904d20b5a4b8c35106d5) (ReplayFast.packedGroup 6 0x15fc4c44abf889204b22cec1ad0b3a0dea55ec56b136529a61fe854e9357077c4d545418a8229a42b04a139426159255dc0e90aca2ae64be8106931b020c4c64271889204aa104c1df023e062c1388208956f0fcc1e08410956b04ac22684490ab5279e1fe89e686bb0d3c1ae4ab387020eec1da4ab185662a72557c139143d2ab6254849d893a10ca555c2b30ac12aa64bd8aa7857e158253ec2a714f92a96200841a80d701c40354aa3857e2622035c06b00192a8603a84b7150d2a7e1f083708607111c18149939326153226cc4d90a9d2a762638886953701d40654a7d880629f254cc03b038114fe534853e952f0e1406d4a95827202540dd4a7d8ace29f2549c56708412a462fa89ac951f11240974a8d88da07ac2754a8b853e2992115c13504552a261a7837a950f200c1b84a8588da14fa541c03b00192a06264888694ff00c40534a7d895a26ca53dc50b14d629822ffc0c70196066401885fe94f301d40cf4887910e158a53bc2a114c9297e1658a5e94eb0ef420b4a7392fa0412538c461061929be1a785bc94db17dc4d645bd8ac616f41bd43fb87f6142c2a64a6b8a8229a62bc860894cf17443064a6585860b82531c2c30381298615c856087bf0f7c1d04a5f812e17a252cc0970381170622c813e8b3b16742e045ff803e01522e5c5cb0c1916de2db85fe94af11340954a5386ae0fba4bbc2c104be25da528c4430255293e30b808b0c25261e00f812c8a4f00e44c3438b8a4e14840f9838a9497110c23a439780760e5a522c44f148928fe0148a3e83fb140c0fe4a47888627e245cc44f005622e2071c00901c5278e227802b0609018603089e2948b00ac18145b5805625fa1e9c35d0b6a0f4a51fc443042b08540974a3d86a2121a51bc1f3048d28c622c8476945f11940a041938426064a029c01f00a528b6226812e93db07cc163824693b30a8c4cf49cf80ea0dba4dec443025926ee1ef841a8327064c0944999803e06724bfc459088622e60a18141025e14e409648b7889e04ba45ac27f033d22ce227812c8757007c0944373806e0eaa1b7c36f07b20dca2edc4af09e90e5e0db85da81bb0e5c06e42df85820b7a458c463028122be0bd8432915b269c4fc44ed88a613b2454c43d08e908ce11980f2914f117418948a388020daa450c0df01b52276139824c91330084180c4410601225e1f0841e912700d402a488f88aa11da446c2c5021521c6030807a90af115452c484183f2036a249c493114622340a98896907b0f9c1b6481d88020db4401c3e108351ef60f18974821b102c086474d86a601922c2c5f308f1160e278847880d301a42c185848bf326a428045f38ada01622f8c2c90bd3102c4c24493892622740a788928bb7117c0a0447b88f621c212bc2cd04ad0836068820c8bb315144f6410581ee0412083c0f7020d040e07b810281370b2c04d45d18bb617422e7c5db0bb116fe2ed85be8b6f176c2db45b58bd216d22d0c5f10b4117362fc85cc8b0717cc2c143d38b9e0f4a2e8c5d107a517362e683d28e9710c425d43838a8e0e0a2acc5450ab11a5e16189a081b703ec06d45078a8e141a243c549090d155e2a285568aab15142aa410d81f20432089c0f90225042e07c810a8ab715142ad4691807e28fa332c0431375174e20489988b630a1413f82448343098c14e8264833b067413b81a08b5b00dc1894593806e0c3a2c3c00b00f116062238a528a730b1c4bf4531806a08a2016c35306e100460168011111d140622d852a802300440a988988927055c447447d80a2000c05044518472099221ac23908c604fa1cac501140a0fba1c8c04313790e2e152828e85d701041874241807a0c4a114c463145d00b6114802d114108a60088539116a22dc27f813788c614aa06ec39507dd005620283a480230044457801508ae0c54186401581ba1ef4457801111520c5423c8015006220741ba8a3681bb22bc11480dd115100564548011062a22bc44c81370162015441e80210036229c40180150453115445b401580220c54457847909ba11dc21a843d1162061c1ad80150b62174c2ef849308fa28da09bc899115e1ef409b845902a2223a09bc7bd01bb22bc00883150636292445340b1803a015200ac441114e10d4058801705dd004600a8011006e1ef40218a4a8097115c1864011802a22bc4548011006a223c01880331082298444c881d10ae210408081a50e960cfc332804b0d050336066838f002e0372008c8af002a1ef40088a4a8163110421f8a51114d0046008803b103a1164454874d0e960dd445b88b30472098c132813f053a0b0c0d8828f03ee14c2025c2cb021500b645b82390a5d00464548011006621045308035006200cc19f888f11422104114881d0d2e22640d282eb0d05004645087bd005a22a43de8011115a00fc12040119142004401f802d82aa223a008c8a102aa223c4208011005a0004004803b103a215c058804b0b0204dc2f985ad01ca293c51e4137907a033401d881d08b222842c085f30b5a161c45b81370672229c1c8838b05da03741028435086e22d445884ff06ea2914219413788b228b409b4391907a114445a843907220bb2228c43f09fe149c290853103e60a9410d4015802a02a452387bd00a2006c40188570176226200aca470f7a22bc00a83ab88ae0cdc18843a7803a)) (q (ReplayFast.packedGroup 6 0xcc079473182e606ec4368083098a1cc408248b1806a22c24c6c1c10376117c4bec03502851cfe00e80f4810b1324042873192fa2b02254c4a90e61125e299873e892b05cc15284ad0ab6085c0cd4425892e109424a48b3895e067244cc4ab0ab120a64be8102904b2b044c68104903f0f5454f41778a9205dc147481b898a13d21bcc30906f116de07d81f50b4d0d764f385b706b91ece0918a088f5f261402e877e8f5b091c0a0c03f02811dae202876a8f570bc41b7435d87fa12441ae47a586a61dfa3cfc1bd0f0a07020bfc35106a605fa3cec8af051d1e2e01289bc8f0b00ec0a1478393de218a3c0c1f7051d021604281048ec70a8c3b1477f821e261401c80a08ef3009c1824773801603ca2d6c34b0b5a0d023b6c03502791dae178836a8ecf1cf429c476383361d86105828e86bb019c1ae475982ee28f23abc2c9051d1d3e07481028e870f9c1b54733891629a2398c2a3024a1cbe0b9819a899f133c26884328e5b100c550472b857a157a394c11b0c21082612d820884670354119471d889a2b4a067c033019d1c5e221812e832700940c94211858a17a204dc0f90135034610880d08e2b00ac459471385422af2383c33d11311c0e0158a26882b0fd420a470192f6158a37fc1d710b11be62b489b88de7102c2b6841e8ddb27742b04507837a070402e8a8289db0a541fd44b984fe09cc257819e86cb12dc2ac41fd86be0d941f74145828a043a068c0d103f91276019871e886b10d424e816b02b2207a24ec82902a2209221ac7ad0f5e054c3d943e98f5a051c3d542879036207c0a587ae816f03ec07e80b68503111425c41a980020c4209fc039014d046601881a8817b046432140b7804a0032022c79d008a02f405a86f8808b13b405a86f9008a02dc3bf81670f1502de05a86ed032e1be4022870b016e010c140803b06ea04fa140c77302ce1e0a09fc71702ce1c52022c045016a1be4276843515cd011602280b50dda065c37c870b007e010401c84ed0e0604fc1ba877302a21d8209fc71502a21c4a022c6ed032e1c2c05a828b050203e409f845708b2114c02281bd0e0102de14380b70eb10a1e0a881550edd04fe37681970e1600044de843d025e02d437c8281050e0fa4123813f08ea13cc383413f85160a0401d813f09da07021f4c43d050e0fa410b8507093a11d20cbc025032d1bb605a86ed08b21bcc38786fe8de702d437686f308b21d5c387c43d135d1bce22c843d02ba1c7221ac28b050210d454c82288ddb1bb43ac874302961bca375c46f0c9d02d63758035016a1d8c3c2814f0ee9065e224819702591bae385801b00aa014418a86ea8bff14ac12341a9817e1c2a05ac0b5035200c401a803700661ca4395870f0e5a054c39884ed06ea1cca0d4c72f016b02d4000801b0e1506965068610816b02d4073827905020a1c56b8035006e069421e877503520cfc4478479049a13cc170826483531d043b341a58e9e1de456f8758816b112409681970e1600c4140828b006a06ec05a8775035213b42ff81a5009a18920d4c7750e1600c4140828b006a06ec05a80f903521dac0268a4e8ed7280438545ff851609e42ff80568ecf1d9c1d7876080f70a2c13c80fd00f601f4012819a8ed3008c03c475d81f603f4021800c8e370fb41ee80fd00fa01e4013836a8e3300fc11b813c8e23000405347078f0205443b647038efe05443b547018196028a375c0fb01fa1e92374c043145d06a638d81530e2502f60d48774816f059c3ae40b58dd61c2c05a8707016e02b437980310e2902d605e80bb016a1ba401887008dd71c2c39a8703015e02e438880310dd51c2e385879f15d21c6407d80fd0ed22b643ba479f8f3e1c643ba80fb01fa1e64006801f15b3057c00847a595b2193a3cfc28b05021e7c22c87190282070407d80fd01f2027c3d28ad9809e00324d7c4f308e91e963cf845915b11e7e3b187190eea03ec07e814700221da600f800c8e330a2c14080fd01f21e943ca8aed0f3e1da40de80a706ea1c623b4c7690f321164576828b050205044d781c095db1c2c3b48ae989da1e623d2c7690f321c2c57484f30f492ba6574846511521c2a575c19908512ba637c8ae78eea05443b14ae588b211d2571c27905020b724e3c9c709751da63ba816b0df11cbe3b4872e935f032c4d74ae189de116c4e549f188fe27c256fc14d0e852b7611c852c95b7048c0cc471d8e3a11d2260c42d09812b66385843d08ed1da607d80f901dd1c7627987808e171dd43ce82790516067c38581870c8906a60b58798834f11640a041a5834e06a40d2876a834f0fb41f283dd07d21c4c0d3871c8e83051c00846f185620b4a376c6ed028e057437846ed8e820544376474f8e9e057c0a987408e9f1d3c0a3876895af03ec07e800c8bb3101c15285d895ab119402188b895a7085c0954ad18936129c21944a5894a12642194acf8a2a146c2194acd94c227742094a438696290c1a145c98af61722565c2bd15892b2616480ed02152ae6082858b8b16104a2fec92d0fd20c6c49a41c3857e2ae20dfc1c304fe06fa2fdc5b103791686246859783c62ac2104c50d053612342a585fb0bfa16842cb8208958f0b642b04abd88062af2562c4cd131515fe15f80870afd2b0e150856b05c12aee15f8aba89d711b40ef84ea95830afc2b1457f898e) (ReplayFast.packedGroup 6 0x7fc21b42b9802618cc14b862b1142131c1f9863107e21edc15084b10a8a18b41e1846b08f2251c3cc895109ae26a416185df08661e74242847f05720e641b545df802618cc263846b12a2117418489348aab1edc450836507e618c42ec84378c4e188c13882ee852f004c31988a10f6e0a5c1b2862303c6240a14bc013059a10342ba401387e618c445087b709562c2431380130c460a5c21b85690c560acc12c85610c1e15f40ed82d0886f22841f986310f6e12ac1de86231612189c1f88555129a0e641b5836f06a601e401282ef823e0042009c3bd11421edc1b285690c560fcc31884ab1612189c12c85d30a12004c1778625084b29ac4dc42ef854e12ac397401387e618c445087b709562c2431383650ad218ac12c85d3030213741fb83f50ed2004c266862502e62cea009c9571292246c212839905ca177c49787ed13a210dc00982ee8ed322843db83650ad218ac15983f30c6212ac584862704b2174c28484c514d6158a289c36b06de25c41f383530a260ea42e987688c5309645aa4519893e28f215cc8a10f6e09d41f8855b093e0fcc31884b10866174c3118adf0c6613144f884530a320ae431481f30c4e04ac4d54519879e0a1413e8b310b7912c625885190ab52dae206857506c92da61de8412820f0afc083478394161e0a5b3c28b008a122413c819e96cb057c0a388da8f8305a40b3815b0f812d8e003800100fd1ea63e9814b118902ce1cd8aa0815f2bc405980af0f512d86003800100f11de61b487788a2f145c40b4b5f82ca052c46d417d82fa121a5aecb5d07510d6e1ad87fe95a7051c0ae87c88f670a8c0cd87b3033d29a60e78b54937b0d1417984328f131e244de48a187ee18d2211c40d0845216e1c288a08f6f0fd431741598f6e21940ac885a870707dc1c149f782ba00424f7c32712551d5e07c87568f8f12b4584478993de059c0b587888c7b1f1c31e480b852a2b4a3e6c1850306202a0aac7d302aa2312366c3f507e61b32211c4230c211b664fb86d910c51f1e53487cd02a605a43e347cd94d21f340a787dc86d710241b54b5d93a603d25adc073001922860fa88a096b311244c344c1884e1302464c675038e1a0228bc86301661ee21c1c5170705086638a83a304320e8204ec0030002027210fc0f5043e0a8c09647f39266251c19087e6817b02f43264779888e1de23e5c27d04e6088a36ac01d04451b4e36986d48b1709cc10d4053806e014a081c58b02051d8610987608f7f1fcc3df814d02ca1f2a3dfc7bf02b222423f9c8bb0fe6052c46f47c5881a1ca4508862a8dbb112c29046d98ffe02e43dc463f850a09dc111463d8c7a230c464816d0f8918f631e87d502ae1f4231ec15902aa23a231dc0390076090a31cc6390c7a1b740ee863e8c73079c31d46378c6e079c36c46378c6e073c31c46d983a21b6236ac6d9038e1b52115c2b504552d5e1e086a28da7073c0ed86d28c77073c0ed863a8ee7001c3b9463d83a2071c31e474f92f626040b982c70e9d2d5615985ab0ac106ae0e38171035509c638a82710a520dba4d1c72b13461cca5a9c9a30a9d08c614782310375229608f88a48e0700e407741318e0604c4224836a93ef27dc3d480bb0fa52bce0188af3013d2bd60018af496a3000c000809e969f2c644d74b4d803e01425a0c08916812d2e2638a6e942b03a450a4b4982b223325a3c14d0fd12d1615c85648b1b16345444855823e21525a1c2950a9d1e961f087a4968313345444b3f8bee1cca1b2c2a706c92cf6153828e8a07140c2914b3b854e12dc58b85d294270b1c436499d85662672117c2b9142608ba4bac1ed12e92ce64c0897b0e9d2cde14c8732903711a440d4b35858a2cce14f82e0965f0acc59746f9858a1be2598c08303752cbe12c82d2942b0ae450a8a60938f11144e34b2d88922c8a595c13903752ca611e81ba83f307e41474b27898a1572592c16511d12c8e00f812e9643268c2b04825887e11d421785228f0b11643c242ad855a0b4a3a7c2bf10490ade15b874e963f109c2914b1d805622da58dc43f0a452c66002800900a12c5e0cf819b004a28b258acadf0ae92c4e01280230435200603e880096230b0c37c4b0f856626220c5c29303152c3600080e49617087c014821c924f14bc4934b09854a1474203855a820b0afc0824b0780420dba226c44d003e086a582c42f08e92c0e14e89249603110c21f80f493af00d44eb49c385e2270a57fc445097529ce56082bf14e5113610d844d02592bf622484ba95f710b425d4af981da03ac00647818a8e1e0257bc1c10376117c0a14af580020282579c00300a12bc63e9882701562012577c29305a9113610d844d043d167615e8089099a0d3c2ce475783e61d5a576c60d0ac92ba60bf828e95cf00740724adf881212ac2ad4701857a1c02569c2b305a92af60188050835b0af426481ac954310141b54a9f87020eec07483b48a5b118c2964a9982c62322541c031006a06ea2afc2b50abd1f663ec88cd0296227a513c2a30416289a4f1c30513c6009c0cc4a6982ce05ac0a888d0945f0c643f24731857e1cc23fbc7cf0fb2054c3fb424383e6090a513c191051d28262fa897b14c1280600d805093df26f437b81690df926f637a877102da1dea414c2bf14c203a441449b9857a158223ec03108f9021615d8084935f))) (q (q (ReplayFast.packedGroup 6 0x1e5c12541c584fa07123fcc097037d180e30189888f9f08ec1314481888a12042194195832a04b2015c02b05c50de61a783788f8705743e747bb82a21f0a1f4c3e902a2057440c47b1857a262a3d3c40b14551e6e0e48171055e2b122d5c08b02e206b2281c4ed0bea25ec555422784b2264a014c7150052089a23fc4f908fe13ea11fc2b3131207a42d5423d847e08f4147420f841e140a140c5510501113e22782148bdf0fdc28685ef13591e5e002800101e51e2607d806b16cd1df60ce875f963a0dba187c75f002107e61638173037604e42a282a7061e01ac07d81f8861f0a9c2a282c702e62d9c0fd830e8ef32b7440241958f0e065227ec27d09f916d63c385b48eef1e1c4bf4019887600623b2c43f14491d862218b228eb3128c3ac4231858e08c23adc787144d144e28988b88eab1e1c3b0475394ea1d4655485d48e930e141d142d385a6104a3a2c2a7096e29e2397c56d16691c9603a88b28e43151459e470d828e057c4714709854a1d5a382c2c704990f7e205810e82070ef408143c18f6e0ffc1ef42038782080a37dc4cd01162aea37bc39306cd1bbe448815311751af62008a8687a703dc1a783d28173115c12040af95e202bc3d880b90ff118a60e089f1037517fe1628ac28bc307cc55745df87fe0bc44da83c507ce0e8a293c40b0401146616585e889b305ec28c44bb8596025c0854469852218a2225c1c910b10e7621f89b68507127c141821085ab0a5426c82d4860b05cc182430f82e62714182c1bb133e1eec0cc4289846e1db20cac191032a0a3a141c05d0046149a13dc71516b20dba10ec45b136611fc4f24205807a0c3a101c3f308250806200841e830f009c3bc83050896156a071c18701c61d6c10080e308d2061c3c4420181c6193c23489c90bc20084449418380420bfa0adc86f0be9038e0c380e30eee1e1c0c186f702b61bba0c1c78702ba059c3a440e38f36061c3d3878704f60a0c14482dd01c608741ce85de81c71e9c0c3879b01c60a0c13d82dd0f0e0a34100894909e6066c125801b03061af2100c797030e0a0c2a382890bfe25f43b240e38a8e15140ff8b1b0402007407180b104031e1c10087490ea6081439042018402080c1038724831310f425d41838f0e060c3a2870903121df225dc4f30975061e37d877683071e1c0c181870ea1060e0c281830e190f6e3c3828d07d609ec1ed854506da2baa37dc6fb0f361d5439787a2830f061c382476596562cbc3bb475596521ddc3b28787028e1d52597c1470ec92cae3c380109653151c22a852a873b1e1c2a3827b0a8a0a2421f839d163518ee163817303e614e42db80fd16ce2c4c006863b1655086e1428277043522de015871513b222da223c429088e0db242fc06d16b51eee22489f08f6b02dc3854225800a08920acc1590f6a1eec0a8885e8f6b05ac0a987b490eb0784577481790fe205c43a4b0d812e0b2c4e24a598596296254cc055019525a6236896895030ef42084a3783b20af454044938582124a468c2c310d9230e4a68a608927097c51b4149892605240ad815f028e23420a4c8c302922a624eec9dd156d205e1ba881695db056c0084add8312060c47e4ad5857a133404485bc95a70b045614ac7867e0152536c07506d91ea60088ad30f5123a6164810e9187230c0a688e894d70cfc1e4439d873a086a16fc29d05bd22fe45f8153112924be04b892e94d32d4c560487384ee08dc0dd4735808a1cd4272873a86b721cc1ad887c83cb07942734a3d8f0e0a3413d819a8b530c843f0437786120dda169c5a905a50dee262837a8baf29b42eb4a2f839a24324e8c5690bb1265e159899685bf097c16f49ab94d62aaa4cbc291158e2cba452c25b1149264e14a8992929b277420848dd84ba29a2411c8dd06ea208a46fc15f028e237a4a4c5450ae11c9e1618726925f0b2c4c248a1898e21fa44cc327145d21be4bd89b890cb074c4cb4861853a0b82241c47f09060702216c427085a12f21a3c347058e069a41ec9d300ea1c523dbc3ff08351e7602c82dd054215ba3b8c77110ca058c430477182be056c437475f8ee2057c3af47718ebe058c473475f922e056c47d42e988060ba23aec02b0f0e1d7456a475b8ebe1d6c0ab87708f330cc42c9475f82a605a43af45df87c60f6c2ef47878f321e6c3bb86fb82d605a40a986fb0f0e1d9429887a28f33110c2a4854708661e5e22a87a28f271524146828309a6135c22f81ba8ed302fc500472f8a8e118c56e421580520852316c6fb0eca05443bb45e18bc21e6a313c1c3154d0e761ce85208c4b02f432a45e18f2e0c643c945df883614ca2aac4270a55144e2a48547089e10ca174c2a105d1051611b81448753101441e83a88a230af44f484cd0b1e2bb227ec285165112c625784f6855b094c156449f88160b14087412186a20dc200cc019024110de0a487c887e30024586436b80ea0672174c56b0aad0ae60f182d0852f0a842b488988027004c31983f311420fdc3db83f507e20a5c315855505720ba41b5845308b611b44a9436b802618cc263836b1292103c43f436b802618cc26383cd079e0ee42ae895d0c12182c306852f0b8e15ec2e782c1076a0dec20b80e70106042c21142e98c620bc418a8633098e0a842588513093e12dc2a884d30866256c49784fd08720ba42d785e10a22) (ReplayFast.packedGroup 6 0x1912186c4e706190416159852514be190c20185530566155c2528083020a26042d281db15dd155e4cb86488aa70acc2b385258cb20ff424881db05a9129615285571366146c28a84cf094a13e422c81be88f70e042e6420388f61a8433b82030d0911ee23d83fd09ca1a04337829509220acc590854e89cb1914259c15b13cd128659089e688f71954030846b0f4e1a9c33e82030d1511ae32183878a22191a15bc2b709921afa042c0f30e41018632a808500c2195c0f6856b0a4907b62b58a7680c3018432b81690c99067e0f18644830f078c0f6861482d31ef4322415780ce2002030c65700c2135c45040d9955e1872030c657010a220c201806101b205cc153854500f619cc43d886302d221aa030c40300c203660cf847508aa2202030c46b0806055c20c83c500c20cd41c8815880c305cc0c3873508f612842a28345009e013403082c70a5e036440b8091036a154c0068467070e289a06cc4d30372117c06381970ddd01860b982a70a8a1c8403089c50122154c06c800c80c326a403083ef01b20e2223dc86310f6139443e41578e6a05cc15384030a8a19cc0ab81870966154423d44b3854e16320abc3410b5a11940ab419f854e12cc21f855a830f0a9c4f18187033d1e064968947064a1fa2235c64f08d611e443d467384ce281c13244e7840a139a2c6cb09113114b60b98b168a4b135c263888a89cf11744e481be88532ac4340435584b614920ecc3550d0107560ec868103aa185a0ecc1d703b21872042c6550ca22b7432b8659010a10a4245864503be219a033c61100ce191209ac1350ce5021632886570cb21634042852d0c8e132430884e70c86020c10840858a5a163432380850c2114b632c852d0c86166610880830b3114b629686588b1b194432b86590f0216343238643057a13241088af1810629ba575c65d0422020c419458d8cb21e042c686468f03297c321852d82e60b0c2458045053e1cc459c85f5166e19244df87810a5a2202459c34f11652b7632b86590c9a194415983fd091607a416a482990521a7a56ac4c709811afe2c7860d168918ee0eb86be892b0a8c3ab43dd8a8a14e431d83dd09291fe63b989568b7712ec52c87f904ee08dc49244d18f02133a0a1c4bb125e0f8c04b82cb01f21c9c4e285bb007e13440a14aad82f2255a42ac1df10a92a4630e835d0d4d281e1638a0694a704ec1314a3389a22ab23b1c091012a003239bc7370ec5273659c8a9092af031c064801b00fd06ae15a813503550f0e1e18410898325342ae447f88fe13ea0e5c1cb0c8911fe260847e929f2d8c06045ab857a19721f4c1cd0b5506562248194850f0fa41434819859220623dec2930f790b5e12e82d68ed300c43b447558d2e05cc1618b67053e1d523b1ca3d0ec518ee151863a8f63020c3d84905854e12b42ad42d387ee0a54169444b839219ea16cc25314c20b64149844a8ac701ac0634485857a13344a6856286ab094c33f417d86aa05f2030c9a9090a0184182407b808a01ec5b348e3829a0042467c16b02a2238a462c2f5068906664b28198829b2d94462814d11f507ee16081fa8aa7154c2508a5280f7122403d47558eaa06621eac3d51465231e31e86e90691226e1a48343088227e243fc26305b92176271887e82db05a40b687d28e83008400e83a28ddf218c3a0885c8d1b1bbc44d88c7029a24120aac68d02aa059c56a489f919a242c0a6889e886f004421b87db0296233a21bc161086d055e43d886b02ae217226fc4df139a253c2718956939b138427289508d5703ec4e644db87ee0fd4355447f89f211fc26d4ad5829e1f22564c7d30f92054c3f4419f833e11240cc4ac586520c8c3f04aaf814a198a556c47109f11d0e1eb87429553118422a83489387037c4e149dd85660b4a44ccb170ab501de17d807706dd1df603b877c8d1b1f6c467815111cd07560ea81ed0d111216242806306ad094634682510d291a3612882590d1920ce2638a88901f0acc37645fd83e60932251c4b5094610ca2d4c5fd113216a449440ab8fe220cc055880e912b27744dc47c38f862252543c4d711fd29e650d887894af133c27b470582761c1252ac2f1078a0d0a079c0f30375289e25984a108651d2e215874a944b0bd41b74129853604a20fdc54703f5260e04180e70219161e2c380ee8b770b0c14f817314aa1a5a2ccc4c7069e2a2443785bb04d22cfa273c48b03b2260c273826d04d216624c9c9931681282604180e71119089e286822693e3022c56549e98592206402e85e8936328241fd458d8996022c2c689e892e7100437940f381aa03ca124c2670491080e1598293137207244b9412987f626c410140f3807e03ca014c12914ae00a2156c29514c20b6415649e582e60b1c29c87310f0228f409d8aac93bf11cc27d49bf84be2c0a4dbc98b1309175e2eb8412932715ec30589b89317024c047800c92ff024c564497d87ee26fc4d648df8ad60d9245dc51d0ba522e62008a0e90b314bc44045cd8b9a2162459c2bd0b7922462b68b3286ff04041bf486f898e16f242cc6070ac11bc614a86f08db7022404386da8ddf237c37747cd831e1d5216bc1e905ad1a3e2ce83cf15a913a627485e31581094612982510d1d1de63e687789033102c402caf9021d0ae614982b88b3b0af426689de839705c40e5859c8497)) (q (ReplayFast.packedGroup 6 0x61c15f835d0cb508fe0d6856d0c2608fc4488a8b0582185c37d861a847f184c15f810109421852080c1ad0ada03dc1ff823f0816084424f85ff0986107404180e70d520ee4080423f835a15b407b83ff0cb22c441508a7d014601f403381cb149e185c26687fd043a1fea0f0c0890a5e20ea044c089010e197207bc651035a03dc0f0872f047e187c1ae8678847f1cbc0eb849f01ce08b655985c307f507860d680f70ca60e0411688910be60b04127865307760782116c3fd00ce190c322849107a5089e15f85aa81ef06b432c8b1114fa17fc32980f70397072c32340f78c26185c07b82bf069e133411f41ad8ca2195c0d686590b32190c308848b154e182c2f38a8c83b3190c074864a835b195c2b5822d1516135c56981d8820b018408286550ada01640d682c5093e0b8414e87cf12c106b6328865500c204142b681ad11220b04101c52f12c106b632a8061020a094c2b68421035a0f14327830912c229c449f41ad8ada10841e481ad053a299423f833f044e080c06541ad835a1962129cb1115860b0413682530ccd09b63218ac305820aac389849905d229f42b68059084209b44e8826284db03dc58880590792098c567847109f213141a785650c16166c11f86790d0e06ac34d423f87f20e04533856483af0a6c322410580c219540eb810501fe084452f85ff0106195c32884c7047e09b41348a6e84db1ccc4d185f50b722baa129c6850df61a62082c65704da041434b824f0ca2190c32c82ad04d6094c50a89bf0c950ab624583fd098e29a2082c6510c86131c15f81050c8d09b60f6856b1586135c16081d90cd61a2437d869c83b314bc0ec4253853219220ebc0610caa075c1088a5f0bfe020c32882530cf61abc259868884a7131c2ae860b0af620ca11fc4c711661a2a0ebc0610caa1944116864303ae1962116c1ed0e260ba42b5842d088a12f4218852b09ae076432b420396c6017405341d9898e25ba0ebc2bf094219120d6c643057e061e59081ac82030c241bc85c9076d018632681010caa01840c3865103ae069415983fd052a158430385f713ce26b45a184890c8a080c28c81730f6619220ebc6590f4e06920d6c3fd13ce26b433841878ca219540808187035a29f40eb822d0816130c3db83b905660ff414a8a5f0ac2181c304860b0bee15e42bd854f091208fc46e81d90d06150c40d82ac847f102c164897f0bd2043c04780eb15f201ac4cc80ca845b102c2618a5f0d161aa415785610c1615ec26682ac83af19540808187035a1494159829514be158430385f709da237434341ad94fa19641fe8295056606b4323817303ae0ffc2b086070c1218342fb85790a9e26b42448649147a0a8c12e834f045a0ee41e286eb0a8508b620d83e5140e19cc29780f10f22248442383ad0ba1075e1598a7d0cb2194c59084ec835b0acc53e8659052a1584307857d04ba073c1684187820219540c38a5f0c8e061c3d384e50cb1061e3228293035a19644f386010afa0acc0c341ad869e159c54981ad0c8e075c1e2864f061a0c2449f41d78c860acc07b83870ca506b615982931372183c2be818783b6097416841018ca219540308187035a075c30e86a50202264c26386810a32020c544857b0c1615720ebc1ad0caa01840c3810114be1a0423d86a4835b018432a8187047e195c08081ad03ae0b2c32341d78566131c11641ad8202075c15784c9035a08b416489930c3508b657885e8835b094c2af860f0afa182c2cd86090b461bfc136826b035a260c116423f8cae061c32a80610202297c11f84d70a5e191c0eb84c9121908fe52f82c90bd2020c32382af099229ba080c1a50cae19340808651052a1ccc2fa897b161d040632686590ca20b54323864305620d3c58784c70b7a182404181010b4607e43258253045a09ac11f42d5855e13240828642830f19541bb86570ca20b5432681870a32020c1598b4a830f061c30a89930cdd061e0c3848f09ae10a403e80670992201a16aca5f05aa1a8433b868503c60abc0b884c909ce1a6438085a504a60ae2273ca5f0d0a0b243d885e885ab0b5452f868109920af40e68675091e221a16aca5f05aa123c337847b857a132426b834f0b7a020c2f482c9089714bc4ae42d594be165c33781cd05a90dde32883770cad0e1e1fc847a86ef0ddc33a848f098e198c15f81df110d0dde32281e3091e2ac20e6c1cd08961a920e6c1d7039a19d2082c34f02090b5633d8ab10ce90ab61a7837682af0a3c27e8772820b022c2de406180c219540828157055a15b454542ad8ada2cd459982c1070e1974266888b0a6a22020f0c64b14f6194a0abc651020a195403081570ca2078452f864303c207b42b68a65053a09dc16186590c920ff44e641578ada055a0f0c56d03c1089e063895701922d8c0018ac683c3191432381c710d1041632a8061020a0ab432686510a4a078416384e70a4a0ff430882b3052a05cc0f3825d133a0b5411384c5091219243d981c08a4b29f432c44e794be190c53e865903c20b1c3a787310b4a04e4378878904ae0a8c4f242ad855a1932252c5110d010ab632a8061020a29f432c82950407237432341e1855a192a082c65500c2080c32881e10cea04142528a9083c3191425282b3020a1584303860f0bee15f44f38aef03c21882252c56702ae0416328864d020a) (ReplayFast.packedGroup 6 0xad44bb8b09162212240b686b30d7229842f184ea802b019c0ff82b5001e103c1fb806900da005400986590c8a07745848b110912195c54684c7153a17942f5826f04d216540d580ad031900560ff82b500da0a74034800f081a25dc081809709760b2c07c851d01e6032400a89ae80db003c0818069081a0d72034c377001f0ac400787c500cd003e00782b10c9a016e40783fc805f17544bd802f131e1a92017cb0f0cad003e0ff82b50562019c2068625012e003c085852f05a60adc1c1808d07960ef44b3400f83fe0ad420680670562189404b84bb00ca0d6405481a300da0eb457c800f00e6030c1e583bd05d615d441b88111282016c0178068818701cc02780c2875b10341588575056e0d7432686450cb2168432b42b78a5e0ada1c3c8af090d03ce07987970ee60f1c1e5851d1612065411180df093a1c7c276894e856325dc12fc3bd070d03fe03284ec80db0ac412f806701fe07fc15a8659084619144bb81d70c9626c453086530c0e18342fb85cf13ce194403283c30c9e01b4276425f84be0ac603380ff0179097e322816d83fe0ad4588865703be11b40b641ef877a0eb20b6c4c709d103161f680c48253076c31140e9873212f203dc16d11f6059c3f4406780ce07fc074807b081a21640f789bf0ae626fc24b876680f707fc0748067081a04a442c89bf092e01ec29c412980ce07fc074840d04be125c42c85390e7a04a41ee85728253019c2068577025222ec50d8738825315dc45d83c680cf0ef409480670a3104a61de8525081a10c409482b10206104a158c29706b904a615880670252104c1fb83f30d59104e3a88412870f230c32542b188620a5c1c38525056210b4329438780ce198c15f83868a4b019c321451b858e04e42fe451988fe104c2ea897b154e190a28ac385138501b6078885a80cb05e4048835300da0192276c1f709cf0324065809510bd1396541805489b3263406444d392e2134a268c78f0e05049e44f84d1117d038607081270c7d1346386889e898307a40ef8674897b1c541cd80f489670bc41a044a98c0a0902250c769160d126600f86d489231fdc4678b491215123e14282771615122e0288b4d0e7d019e033888285470b2c07c817309520a8c2688b0c856f103415b408d94662b444ef8a5680cf023407c81ff01d2103442c89770a6614e4245809700cd122e0ff80e901f2216420689770a6614e40468573054a281c0bc895700cf01f432880670ffd11ee01a8050811b0234206885912ee0d742b942d3812e0b4c2b942bd87220af40df4431910610342ba825f83fe03a4581825f10b1023620683c714f101a6034808c81e70a1407942d3854a12ac56f851b0a2a133c26c81bf09ea116456742bd837626a44d3845d115d0aee0b982a315b50ad6323807701d202f432189770df6192a157c6630cd2140c33640e9855e25dc07440898112293a081c3f70cb103a6157864700ee040c15a82bb10520fdc07442b58cc219b415a82bc8207040c297840d13a215a415bc3c71436259a081c2b70c8503a632580e902050abe323843105a6196423d840d055e0d7423fc3f50ca111ee1bb82af855e0d3a169c2af077a097416944318c8e01dc33182bb070e1a9c1fb83bd01162ae21c3c40d085a1a8c1ae83870d4110b61f9834e856f195c15b864a8253196c33681290cd110a60658411818e00c402a43f9818e29fc06543ad929a2a9a1c3c3f5069d078e0f1866e832306440c7836e85b30ef456a407780ee191a08dc42f163d01de03b811b099a26e430585e710ca1b1208dc11b0df201dc36384cd077a0fdc260411b80ee046c36042bd87ee0d3a135c149075618f2115c85f019506ae2e785bf12f2104203bc11b057a193426689b90c12182c30685a30b36179c2e783fd00ee219432b4077899a0b1414e82970cb225dc16e864b049e06ac115864504d601dc4d88652857b046c16c82bd0c22107414b8657146e1cac244860d1612173c55b865285b30af41c382d90d410e1e206835d16ae1a8c1f98484857b0af432c8561077a0fdc4a640c587d62ba203bc977058a01d42578077103e0eb406242d5877a130208dc6490236191a00ac85b01be035c00a411b85aa046a16cc9b9077a0fd44a642d5859a103416a82d90aea17641c38a1b0d9a195c26484c0870f0b54166840d05b215d415282af06ca156424483f9070d0b6616a82d90f8e225432942d985b210764dc860d0b9e0ff632883bd07ea104216ac2d50cb10b6616c81c90c890b66322817105b2192c565808302150fe60e4863a87a7024c4c5885f14490eb600487ab15310e1e54e865686f305d43a640c5931603144d781128237191c08d83bd0026121208dc11b055e1bb453a437787e6194a1aec2a50a3a2c542ec434f8dda2da216ac29511b90b4603a84af0ebe1c92156c17113e10aae1648804853709b43f3427d84ea2272136cac50f0104fe01c89d5027d094e3f487f3063a1f9211fc0030e2107de027804d001907be2a281f90a7202543c441e18a7e2a9a0d6c85f0209042e164897f035a042a0e5c529075603020d6c0eb10be031a0c3c17b110904161b7837105f60d4c006410183de093207bc27d050a07dc31440618caa01840828651035a03dc1ff86f3035a15b411f810111222a2c16080a303c1040611f81ad020215b40e58a65053a)))) (q (q (q (ReplayFast.packedGroup 6 0x100406480c7003601544d489a7115a08bc291833b00cd0ad61638a94836306c42d84101858e0402158c93d12a60c6449842ad8f862332154c01116be2d1c3e4425384a61fcc194831f12690a9e1eb89ba849317f41244223844607cc13242a3867211e214dc9fd0ba50a661d7884e8523262c086428387b2225a140c3d91005095e0c2864483e31084510841a82ef095c33e409384c211b42648a5f0126137426b847912a104f643081f0826b11b40e9890881270844047849f09ba05dc09a80eb1032003c108808f03ee024c2ff84010a4e0f4c42f82f504620db4120835103120d1209ac2110126297c09e817704c214bc26e84d709962394517813484df009c065417794be137426b8211011e127c130829102ee01d406581f701d61324225417781f20b1414f849f0422024c16e823302ee102c20d8b3504de023c1ab829900d60a0c075899104c61e1c51e828104450a6606581f7067626441ed8a3c85231004007426f8816130a136c2b310dd098652f864684bf2acc2e5898e84af143428586e080ef047c03b42518ed60f842614133940a04cc1f74231884e2bea117c9cb09a5089e2b68a6483371c2c3da828b04f20114244819b0e35070629787de831b01d4257836e80c30cf44fd400f801e01820bac00f0d6d05a602080330689056e0ad815f02ca1bd20adc6fd02ba1dea0a1c8af038104ce2a38549086504c613988b4822f003c36740bd807a229a042c40114d901de00786c280d30ee4212406780ce17b44b540678a1217b44b1853b1245017e4c4860f0afa0ae202dc29b04da27bc3c0402f857e1502009c655001f00bc009800f059a103405e8624805f004c394800f801e193401783f7010a19244df825e805f191c0ad8132801f1964007802f0026103450886f9022d00be009800f005e045c0348656805f003c05487c50025003e007802f00b618d2017c00f00be0a5c017861080bf003c02d862a801f1964326818d00be063401781310c8a003c32482a1081209ba02fc0bd033e02f415a802f0cae017c32281df0c860ab4323405f85820a8403a84b70ba60b743a2836b05ca05d451687110181004e0338649077a01dc009805f005e04c4322840900b6195c0a1864d05422ad442a414380b6195c02f802f026205a203bc0770cb1004e009807787ee175a009c6590026017c58886570286105a009c01300ee193415984170bba15f443a864480ef089c02f822f054e101c03b422f88fe08bc3264013802608bc315407780ee2daa117c29104ae2772113c40d078e21e20fcc0a50cd901de256852d1209017e323868f08d6184402f807682b70fdc14c850d02b615320f8c26300b107be5688370835700cc077419f8c86192c37d864682af12dc4e740bd817a017e042805e826301d4081c4b7054e267a02fc05f00b6195c3268069877a2b54263898f079a182430685c7035628241da405f80b600bc32c82cd0cae10342ba846906ca067a02dc06900ce1924034897d026200bc02d8297020601a41de834f16d22b3415f85d500be19b44bd8b270b7504c6034897d005e016c14b810300d21674345405b80d2019c02d8648812f1294331405b80b601a404b87530cc5025e034899680bf25f434f405b80d200bc02d80970216216202dc0690262016c02f89970ce904c60348067005e01d4257877d018e207c25c898b021e03ac42c4069805e01a4098829702060ac43244133856a1922098c40d0c4a02f60178077012e031c3248075001d01a60348085877a096c2f7406980d200bc14b865880d301a405e81ff005e10342b982d10c8a017c3238097021604ca034c1ff005e12ac20480bd05a219140348647012e24bc06480c707c2042c00d81310a5e0944130801112b206144764069805e07fc168864500bf01a4326402f805e11fc0f7402f80be199c01780850cd610540a1c5d512f6263a042c05f005e019c32f815702862c4402f866707ea00bc113834e80bf050c1bb805f0109055e4be866c828700bc0338649132e193202dc9970d0100be02d8143005e190c042c40d010a12ec04b82c30ade1e745458a6510e61fe2042c4bb012e03e416180850ff212ec161840d0f3a03e404b8085054224bc1f18aad046100be02d847f005e2a020a1c05b08fe0d7416c868882670984128892680b70ddc02d864300bf050c25d80970ff22c442dd84c505a60b5202dc40d0c4a0ddc49783e30976025c16580f900b604cc00782a9018e255c02f8156826712ec0738097059605cc1518b0d03761314099803f0ac603ac324864b03e208ba02dc4bb012e0b2c07c808500b6003c324405b83fe03e41658097097602140e5805b05de19d2042c17303f202121bcc093111a00cc0644377883a191a1aec3bd09090aee2578725057601d44ec4105880a04120d6c4050359086616385fa83ab13740ea4029843200a21acc4a713bd09b61dc826c85770b4413840e18a3e0382038c07105750b4e26d8060856b07fc15a406f80de0de215bc4c70c050a763bc801084df2ad417742698a520eac06541cf82be05743f441c9857e21ba0d1c4610481063600982d90c6505b642188f9075e23c2079c84d12960ebc49e40c39232061447340ad899a131c320406d84b62a12034c1c908d100560e781db0d75003e033800f07ea194400a864506ee040c206862503fe) (ReplayFast.packedGroup 6 0xb8426b84c7078a12fc14f896d121e077c0bb40ab83c6003c32b81f901ce13440ea830901550bae12f80a50d6902ae007842105060f144da833b01560a5612f861e83f3149c00941e384120bac32b84c7127217e449e41cd839a078c34041d5801e0d940ea8a8b034a195c26380d9052a07e43104295852a0bb44ba861285db2b04307857d05da202a0eac4d70146022432b84c7107107460ea81d085db137417681e90c3909ce1398a5c82f705ec1b741b384ca06ca176c1e705d906ce08f81b2863b20b441a83af102507ae1b484f300b501c60f58070863724c449e829b0fdd01e60bc817300f10c66282852a83bb079c0f581dd0dc50c5e3e982b111e108162c9820501910c5645485ac8623158430385f703ae0fea116c84712420ebc48941d98ca607641164309844a2d842c342f98e2a228c0cb89b485ef0824499413182622712177c46d0c650bb60f586c885bb07743224129825218aa0e8c1d10c650b6e47988d5028e22aa16cc31505d90b56195864e85a70c9432742b9864e193a15bc3230c9d0126024864e856b0efc32742b38642193a158c31f0c9d0ab618e864e85370c6c32742998632193a146c3170c9d0a2e194864e84b7096c4a1420d841a245a0ddc6050375017e159805e8513116452542759456004a131ca930025018622080608127024c009426184c2004a0f6c1ed0025096e14c896284ab05cc14f82c3051d078e0e681e283a3079c0e8425380221f6c0ae88e683a307ac0e886e481df00cc4d785f101dd009e013800e83330014004805482af21ec42e886280d701ac0cc4027804e004c396829b02ad092e23284590181083e0058009014d0166009856b00b1009e01380ca80b7016c1a5864e841b239c271891a83770e4412081ba84130c24327413d8ada04f20f0c7730f2e01e20d9c52f123906b616585e9002505ee45b819c823f097412a869481c30d24129864e8083010445340dd907a1e2c060c3450181034e0f5846d056d03463cd8644812312bc27d4073872201cc34880910692193a048c237135e0a240788b1900ff297c00940738d2208dc18a824b04a501c60f086c480cb07fc133402980ee1a5c1318755004f01d4007402380ee0b0c01181730d2e009c18a80e304c616dc038876309b1009e011869702e60a7c1618ac300ee193c1ff83c509860a9c1f183e5051e009c1d180d10781009e17b82f9041a083c1d2402380520f143278029078a009c2c9813d0ada0b0c011827705ba00a41e2802708f2106403b852f02f20a341458065018e255c00d8893037e269c15889ff06cd01961e28479036606bc297817b050a297c23380650ec6098c1c180e108650196078852f152e0e6c158402780520f1403b8a5f01e2008c142813d0192032c18680650b520e6c0138a970ec501962b684788053008c0bc813d0ada00a406480cb012a0194186864f08f2094a032ca4305f20bc403f4029854e0ffc03b8a5f027a0b0c011827705ba05e42b6874101e2098c014885b0ec600340fb82bd006a11e4327852f08de1a3414c89428047003c03b813d0a5e008c2b682c31586297c032838301e2216c048807310be1d8c54180c8812303fc1ff80cb150608240d6836d075208c42404065804604f42b682c31586019407f84e71506082442f81ad138e0ea2032c07714be03c401182c3152e09d443f402387fe04f42b682c3158601dc011806501220074541800d01f6037c069825b0462271c15683a108320f14071831101ba0d440c4811e855b08c450c879e84b70b0c541801d04a20152048c023019604f404880c9078a038c04a885f05861aac16d839b09521614060424792b2089e4ae84e1120103062d4864e8123008c06480950196217c06980df05860ffc09e856d158601dc55283e30d560b6c0488a1d138e0e82048c52f07aa09441cf847900cd008e16180230122025454180c08123008c1618ac3027a15b41ff8077018e032c254852f003a1d8c02a80df01a60f141318091073e1c1c0334091874220941a04023858601dc0118b6300fe024457b42098042139208fc52f023d04f603b82c30279047e158864e823710ac2aa40778586004c08f85f30d2e089c1048ac300ee25dc134811b048e1434368411b82362902123c8a50c890786286850f0dcd047e0098077058608e408f88910bf221b208fc2270cae25dc009826900ee08e42b681e1023e10845358126844f137400982c3158601dc12382390bf2234411384550462137a113c4dd044d061e0dd8187037d091e161801305ba09dc34b84dd158601dc2fc81bd0276089e295842b0e9611d426f420992ee19220f0c0770472004c4bb82c3112215b40f08269023e108422d8a5b024d01de00982c3158601dc32c41e18586089c2b684f704ee108427c843d037a0f14529847682eb100c009411f8922294408bc2ad0fb2051c3dd407792ee01dc127801314be045c2b686570c921434321846d03c1045e4bb8a8b0c8a09a4324811f118100be1dc824f005d01de4bb82c700ee0164492869704ea09dc150824714b2298c07380830c8a045c104862702e908262b6825b0412070c358425b8c4e1ae208bc1170d8e15b436884c703861b5c0ef825b11d5070e0e18aa280ef01640d882b5058e25dc492827505420a7c122813b036e003c15c81cb002201dc32242b98ada)) (q (ReplayFast.packedGroup 6 0x26da146c8f1053223ba035c20500d506a627984788307276c17e818305fe109c0d480e080d70a3403542938db618ca148c433099e0e1a146c291125a0a3449a429180d60ab415b892881fb06e407e899a851f0a74322406b925624cc14c8946802701ac009408f811e004a043c0870025026604c80128127024c009428385f2004a09ec13d002503be07780128503228c00940238046004a128c251002509be148801284db20740094263854e004a130c281002507c60f8801284ab0f7c00942459172004a042c085002508ce4b98012845f27a4009422d9032004a115caa50025088e35e80128443177c009421d8f6e004a108c49f0025083e174801284070844009420194fa004a0fdca290025043608680128223044400941ed941e004a0f4c9b50025079620c801283c70f1400941e187fe004a0efc56700250776205801283b715b400941d38ad6004a0e6c4210025072620f80128387106c00941b98802004a041c0830cad049e2448045024e124400f8a8f03e6065205ec0bd019106de1aa82670419068e22b89c9044206fa041c4dd0106135c0e6408383b6074c00781c90346032c03a80c90106137403f80ff03be07740db81b903b20ce40b685f90385077600781c9019601d40ee81df800e13020edc00f000e07240658075098207820d1c1c9019202f40d184c712b9073600381c9019607340ee41d3801e07240658075000e130410281d28393001c0ed80130392003c26e81df03c6108426388ff0312135c0b680f112020b1c5708a39030e02fc35e41e3867e078623688fa83bf137403f826109962a1a0e4c46d0b2607240e984e1041224d449c8583127d07262c981c903a7082447841c98392074c13041c98b26082449b800f0412011c0e482e706d20b5406385b3010616e4263837c8393004c003800f0802077c04180bf03920db20efc007001e031c03a84c083930d340e441dd898e23fa0e4c26d0392198a0edc1e90c99070e00380e701e203540e182450cc6196c127805e83b3004c2008453045d073626e800f00ea07320e5c013001e0a0417c89f6838f24c43f782b912a504a616e8128833f076c30e4189806e229a0c0c0f10a5e08b20bbc59105b105c652a8012826b032c03a878a82670524596863c81db1704076410b804209ba076c6650eda0382069c4cd0a22034615f85650c12182c2e3857b07620edc1e8837e81770a2c3e940ab83ba19140ef863281370b3c48a40938ace024c131408f859225fc08583df011e03ac0fb822a8133003c1e2808b0ace024e255828311460ce427d408b8ca6001c32c85030c99021e1ff83c507360e4c1cc8b5c80e301c449587e1056224a2038c07105a60a6c49940718fca0a343f3406d8446099a035c2f1078a2072034c9e10722091202cc08b01a100be149864480530d4c1fc4007801e001c14b8659000e004c2b6802905be080a014c007005200bc009856d0c922a9c305857b0c0e17dc28689ad13e618441e78489010e0dec27b4029805e001c009800f005204f414b80590d1619f40b881c713e101662b68421077217cc127813d057e003c4b985410a1a192416f819e805f003c003801312e6190a014c4af0ada01d440f8200800f195c0098007005201c424f802f091a06040eb86110afe190a017c6570026001c0148071093e131c2ae86090c1615e42f3865905d215ac3898509091207940178059092601b430c40598542004c2b5800f080208744af402f8a5e27d44284029800e004c038849f0cae131c0148ac10c12182c2e3859b07d200bc32380770046016434f8a9f0d5901660c081d703b100be00982e90ad60164284802f084100a60098071093e190a003c01300e2127c3218013001e001c174856b11be07b402c8509084219bc1278068800f004c00780990cae131c15f8071093e100404d8093053e00a403a84d7018e0fe40658083047e083c0038063005a2aec035808506060cf45478977026a19fa04dc013001e026432b84c700e2127c01184d70c8a01d406383f90196018c04289eb0f32082449c40998c22004c038849f0cae190c15f80d2812719f4188867880e3195c00781e3002601c426b809b0132024c03a813f018d026614f80990582131c0078401015603e4205821101d603b43d284c315ea25940fd8a050f420fba055c4c7027e02ea04dc071001e195c0f18013015615ac04c82c1013604fc26b817707c2106409980c9018e0624451833d09bd06261188369062905de038800f0cae078c00980ab0ad60264160809b027e135c200841b026603244bb81cb067e137c118814111c504ce26380bb811220c204dc40101f2024c20584c30f4a1ebc1b884470e9608c4099409981e21dcc162809308161dfa038c6570156004c26381e301ce026c0bb80930816130c14a807110b20784297880d01762402038c2110132003c20584c30ad620644bb8071134e02f4456888909422312038c4bf11fe01c44ad4177813602ac00981e301ce03c4112807709a20c2403b800f0ad6195c0bb836f05e20a5450582ea82ef0b0c15e80770e96120c1188189139626f423d81be813700a404d80f109a213f450b87270f2604e40cd8254813705cc14f80130586195c26380f90816026c34b8233051e1e842fc87a28157004c007865703c607e407882c1015601dc21082df1586) (ReplayFast.packedGroup 6 0x6fc16381bd050a05e44ca8704805706e4219835103dd0036006802b00220e440a64037837200da015c04b065e115c0dc802b006f10cc4b8849b08e900ae199832f003f10f41ea822a801b007c38a800d031e01d41b4804b023200dc01585d3163a0bd4179832d0f321d743c3803b0176090421a805b04ca07ec24a84cf0111016e048872709ad00ee22e84f509be195a006c01f0e2a012c179803b0616003201dc1b90866128c090400d803e012c08c803705ea0cb43cc875d114e2b5c11187150056113c58e820b05ea0bc43c3835f0eb612bc006800b00de0e2407e81dd0196028c4688025834a0562006c5d3001a009416081fa804b06e401280d701e207741f7402584c6036a00fc04b023200dc0928427061608540128489032e01140f483e706a600ec02d801f00a2261c0fb8b2d048a07d406d875b046a03c201dc427061600940cb821508ca118422e80850f0e0474183833500761c7413882130142083c04f8afc814307a41f08221091209941dc80cb02b21b6431881a50c8a0e04164810f0eae039c0b783b30b8a16540cf818b0c5500ee0cb81e906a60f9c24480450bb600ec133826502461d6c11a8841001900ee54d88d1014210d410180af052602b44b44025842a0dbc1408743004a02dc1a9812f025a003410587cd01b608d401d8264824b012c0428119006e1e1c0dc843308920dbc1ea828103260fb40e1833506260904092839102c60644393867282c711240b1836e824b012c0dc8119006e0214219844906de0f540e1824106260cd4374812502c703245b0412588920dbc0428075024a099c0488203086a135426f8292810b06e404241198372115c1978443086602161a88971032e07a201bc04b023200dc0a88075010a231c198826c82a309841414085806e0464025807502f6128c232863d04c2021201bc151006e2d320a8c11900b61d7431e411980960cd41c8863c810b0a0c01b8331010a2d3205dc4330eb204b2048c1db0121012e0258053802a01aa025c11900a6012c05d801500b5046602580bb1392164c53880150f7e046415b828b0fc502ee52687991392059452280050176058c0a8416593921e64154415191b605445644163817605ac56440bb817623ea07dc0fb0e16217c0cd415b82b6004208dc11b0f8200440b081630fa9046e008811b0fba057c3e8411b82ba2c92038c34300e102ee05d88f882331fd4470814b1179042e1c480fc820b10ac582402f840200ba074c33f0455038e1e4806a81bf0a7c1e440dd86aa21aa068c00f01a2207c25580130115034e0ee80d1801e026411540c386ea20aa059cad10521006621d8177003102c60ce89d90e2d027e0ed84f8810f01c452480e080ff073c3e9816511f501260ee88e880770b14078402383c2037c3a4401d8076027a00ac3c9000b078c00a800500ae00740258a71038d007600a81e3000a015c103401583c600540718393001e001402b801d03b6079417d80fd00461ee40d2822d04ca047c0e040238092184200ec00f000a078c011801d00920bba00ec023002a079400281e301c60bec23c8087003a01fc404887a810f03e439d8007034901fe0028610804700140f1847900ae1fa40f186ea803b0e4c0f083ef0dee21c200ac007002a00140f1805701a22724248401587360e640f1844108ee223c22c801513a60c0401180870039008e0f0826500da09f411281dd039100560f18479088211dc22984b1002a03a400ec355123d00560f1844108ee114c23c84b10e2a00141cc84590736099c3e5863f037a18e44814005801e078c00280c70192006c0cc80ef04de015401a8075040a026c1dc800704121bac00e858310ae06fc00a88f4803b0b6c4a1811b0259005636980d30c8d0016102800f03c6001413c83ed008a046424480cb154202cc03a80dd0732030c003806c800b003c0f180e3040a026c00281d30046076c23c8015019610a4085801d003e128411f81e907520844162835115fe268438c88e2800b00140414015851a02fc37b80c0800b001400781e3040a026c14683b904ea0a5c05f803108520414058810b091213cc25783a90a12075c03f8257002a23220ebc1d704ba26aa0ebc6cb03ae152c2fa897b154e198a14bc1e301c6003c14680cb0dee08140f18206800b08140f180e3001e0a34002819908520a5c103c0c110ae0c6a102c1e30409030e14682a101060bec1cd83930732078c0718429107a0d9c03a80f5008a0d54391876f0f1a1d1c0618207030a1b7a150c2fb051a0e4c0f18ae30046038c1b380fd07f2032c1bc805481870044166826701361c9418784f30186191214fc09901050a6e104893714e22562146c1e50135095e14688fa81a324fc3f882b312a901ae00782b5053e01ac2c082570b260a6c04184f504121314122887701a2190a14fc25700d600842084187858e061a14ec2670bfa099214dc2b504ae0dcc17b429983b6073214bc0fb070a0d9a12bc20501c2095c3f3806b088223e4518815111b1095e065806b02160814070830100ea160418b829700220a6415882570fd50a6612b8936852f01ac41e80ca80d701ac23c806b04c207342798281001d026e00381cd03c6193444181cd040a0ee410488f701362aac16789450c1214bc11c857911ae054c2a1429581de262c0d540cf819e127400e82c901d6))) (q (q (ReplayFast.packedGroup 6 0x2be4075810a803b09940dc8a1303da02a40518a0d0a2d006e00d80030012004c00680e100e211045728a9b0e2a1ea200dc00b00060024006807105ea03842208013000e18cc263889b15ca0004132801b11961f5c487814b0ae2004438a82e30ba5006e0e88a130155002e0058013801206e40e1800d00060024003801301c2021c22a806b03ba0072009c00300120034070847100e211040158361016610cc56882f502e2001c0e6852b09e2077c24380bb0dba0a1413f8277002601b400d80810539006e07083f1034d004e21b87ad01d9002e23c80030012003407040098006003400480c1000e004c004800300360094005801f0002006c00984510039007e04c800a803707740018009001a002c46280050372072400d800112920994164822d021e281407e401b83ba03e400582f30006002400688c5000a006c25787150236056c13281fd05922814087401b8012000c0dc84f5099e006c31e8265045e00b4116401b872e117c0a0810c8027002c04c80090006032c064836900ea1c5432b82a9072e137a005c009000a000c522807f0021002600d84790546001c00082650012000c4568657001608e412588a9048d002e00187a88013007c009801b08f20a24151801f0006065c06580450016001c00481d0803f110c00d847513f2195c22a82268037005419c80308027110c14d83390062167c4ac400b8cae011426e8013001623f2009c00302a9002e0cb8449000618b4006800b02561c5438e812d0426030423c88a903d208c4107800904ca05fc3ab8135013a007a005c4b7000e15c44814009800600041338265058e18b40f985a7001a0304004836f0f161ea2004c00104ce099416380030c5a07cc2d3824f0012032c36c86330c8a017c30e4009800600340b880710002099413381f3058e030421e859f049a281431685a703721e2c1b183ef03ca045a000c0130366000c00680010016002409d813901f6006c010400b80060034005845f027203ec010800b00370a244fb801a80430304289811a803700440b088e680130b1c31e8437043206f42218455115d00060018155000600340b8801b15ca0a240d38009000200841aa825280430394580401b89ae000c32b807b0419004e001801302aa01ec3e9828915d9004e00187da801718f452384368007004c0058b19000611f4077810c8017004c0ee8003001a06e40f6801b002a013c19f833b0042002c155876d004e035401482650342080c162852f09ae1da4233836f03d2128c0624029837207b4027802101aa0774067833b067e0524014876900ea0444226826a805303e4063836f02120652013c1f9042204342b882650ed2009c13d814880430a54137401b8372004c0f68003002a08cc0dc81ed011e0cfc19d876d04ca06340a48085130e2d642138a2280270184010804d003600cc001800d0372024c01a8769027e029c0148013005a0cec2578b59053200dc34688b1015a241a01ac06100360084049803300060034063803500ea02641a084b302a20da427a8a030d1a00de32382af00b20eec35140218006018400d8033006a2c640d5800d006e008419d847b01e614042ed8715034a214a01bc01b00c200cc0068099068100d604f81db140602441ac898711c500ce02d8030803f001c04481d1034a205200dc01b0106007c0198007034a055a019c00309ad006e041800308fa007c006863305261e0c00d847b09ae20bc413815310462082014c02903d1007e23c805b067e09b400f833f000600343b4859f01062c640d580890639007e19f805b003d00c62388473006d000e0018031006600d4025833b015d012e0198051001a012c03584b3011a077c0454035800600cc02882bb0e2a00840258149006a015419d82f105e6023426781df09ea1484568846300cd02be010819900d601544498763000a28d41398ae7148a01b2028c0830067000c010800d00ae11ec0288abd06760bcc0df8033099e06fc0798187134902b6008815f04b500c601880a1827a020a018c0030042012c02b847b157a0bcc393812d11c5000e00380a100c2012c001836f00361da4500847b037e05a40d985010201000e0258003014202b40188b4d11c502b6006804b00c20d0400180ad0142001413980af04ca0b1c0f980b500a2126422285210aa2049a05ac0610096000c0578265037e02b40b485010a3502be00181bf04e60284025814916b2065c08184af060a15c416581d4815b099c0994003816a028401a8a0103d20f8400180af04ce0d5406b80ad04ee18a425384b50156239a056c0610096028401a80d704ce2d340088a0103d20fac1f080db022602b45a78a39036208f206dc1a50ee1035e16582c7016f069442c40af806a0e9c5a680af01ea086c222862901ee162a057c53104ca0b1c11b8113003b06944404003814200d450081e907c211ec00183a7169a02d4030800d00960d04002801d072e06bc0da80ad015e099409d8144815f0fac07a844509020e2c231811f123902b60db80d10cad0286030800d00960d04037c00501bd018602980568097012c02dc33d00c2015c002806a8097016c025806f037e275c22c82c7028501be0dc876906de07a41f080e90352072202dc1b9087a0f541b7876900b600d40df806f0b060722037c47303b1016e00d80e900a9012e26781d88077) (ReplayFast.packedGroup 5 0x13c40d180711492115422c801303ba087411581828027000c002803b001100460018005058e0e4400884d1008207140344011872200141638249143e118418c400984ca047c0c0400580120014119800e800b001400782450011001632680050c8e2374017808a801b07cc0ee82c9130a001407c80810556018c1f78395140a10ac10f400b80061842004c0070006069443180030c6e025c0448a73099a079c30b40038026004406480cb00ba002400580a7007a000a005c00b002e0044064809500060b1c18989c103760a14382400b80a60a7c008800b00320044006401989ea020a00bc01701420044064878504ca003c09a8436802f00440658053010613d427c800f053e07aa008c00300a6013400883128027000c0c480bc802310bc000800e801b032405c800280170324065803900a6290c1b4800e8013003c0378244800701bc0298083001e0a64004800305a2034405f800b0021000e041800303be01bc00684cd001e014c32380ff0a2a022a006c0030106003c0ef800d01160944029400d8106014c0048003009e003c25784f309de2afc4a88ad911fd0026041806f001e0914321800d00121f9c07087f109e21fb41ba83af0c4d00461338269061d0036029829f039a020c007804700de038427882450c860afc0098009001a212c1ba81070b1e18342b0400d808e01bc070801100e600343d44011808e003c00888e7002e011c00c4011808e004400cc06f01c100460378019008e01c40aa816702c200fc3ba85b500210066009884302ce2112009c06f001e011c0708013002f057409a80108027039c037816c801b04d4007400980121f94478805301960a7c007807503950026029829f127a002449a805312660134006893b002608a417288e2802714f4488400d801224d429b8932801324cc0298003067a24a4009801b107e00244698019001a00442d784430ec216240ff80cd109224f42cf823b03b60992004c93300a60cf4494801b107e0e3c00b8013009e013400188f10f2a069c4eb84590eee01dc3878011126e0614004401b802628fc00880190a6224f200cc8f1028e234a009c01b0026006200dc911126614ec49d4019887e014c001838d067a006449e845514761d9427f84f3004610cc0be81f680330e7449e40138006077c041400d91e2014c0a3814f002224443b08a3f042e20fc49d8017071e10e416c400b8006076c278826706aa2444061891a8013019400c4003839a0a7c04d80e2800300340018009000e004c005817100e2038422082f5003602a444d847515ca0004554862d04ca007438a801f0076028c0448286803f09940ee82c9053a)) (q (ReplayFast.packedGroup 4 0x429782c9003206e40f1800500360954263801301ce08ec12f800d12361a8c12c86928003001423680010012254a005c00b0c85000e0038015000500360f980110092005c152854502ea003417a8b13091e15441b7400b8016001c326400b800a00740054005800a195a001c005000607c2005c0a50015007608a800a8037000c0e44019800a17e200bc0030455004e0028570802315143844009800a0412001c007000a000c004801103ba195c55380d90c1e15f416b401183ba190a004c00303ba0692002c0070006001400c8017034a002400980e100222162009c099002500160018019002e069458c81ab0036001406e401b8006005c05b40058006001416389ed0bc2090c09b84ff09150066001800f000a09941638267002e069400c8173095e1cda00cc0130132000c0078017034a098414188810006005c0048265034a08e44294009801202e400281ad0006004c0048337065e0ccc00281a5039a098427884f3050206fc28b862f00860d1c1ad89c500f9002600980990006005c0d28005039a13c400c881716a21e3c03c8507058e002200cc003002e073427984f1034a001400c8863026204a200cc003039a13cc0028af316a201c405888b7051d005e06980138006005402b800500260c340704013800600540e68057000a) (ReplayFast.packedGroup 0 0x1e002c0038003002e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16849 : (runProg 6 (evenMask 217) (s16849,get4 s16849 0) p16849).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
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
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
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
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h12 h14 h40 h60 h63 h64 h76 h78 h80 h84 h88 h103 h104 h107 h124 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u17 := (R (R (R (R Z4049 u12 12) u14 14) u76 76) u78 78)
  have u81 := (R (R (R (R Z4050 u12 12) u14 14) u76 76) u78 78)
  have u33 := (R (R (R (R Z4051 u12 12) u14 14) u76 76) u78 78)
  have u97 := (R (R (R (R Z4052 u12 12) u14 14) u76 76) u78 78)
  have u20 := (R (R (R (R (R Z4905 u12 12) u14 14) u76 76) u78 78) u84 84)
  have u39 := (R (R (R (R (R Z4913 u12 12) u14 14) u76 76) u78 78) u103 103)
  have u43 := (R (R (R (R (R Z4915 u12 12) u14 14) u76 76) u78 78) u107 107)
  have u47 := (R u45 (R u43 (R u39 Z2393 39) 43) 45)
  have u59 := (R u63 (R u60 (R u43 Z3005 43) 60) 63)
  have good : Claims4 f s16849 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z6945 u64 64) u80 80),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1321,(R u109 Z2357 109),Z3879⟩,⟨⟨(R Z299 u78 78),(R (R (R (R Z7466 u40 40) u59 59) u80 80) u104 104),(R Z299 u78 78),(R Z299 u78 78)⟩,(R u93 Z1491 93),(R u113 Z2713 113),(R (R Z4968 u12 12) u76 76)⟩,⟨⟨Z729,(R (R (R (R Z7665 u40 40) u59 59) u88 88) u104 104),Z729,Z729⟩,(R Z1761 u97 97),(R u113 Z2927 113),Z6030⟩,⟨Z1095,(R u45 (R u43 Z2084 43) 45),Z3352,(R (R Z6490 u64 64) u88 88)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z7098,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1357,(R (R Z2486 u80 80) u104 104),(R (R Z4749 u12 12) u76 76)⟩,⟨⟨(R Z349 u103 103),(R (R Z7514 u40 40) u104 104),(R Z349 u103 103),(R Z349 u103 103)⟩,(R u93 Z1530 93),Z2769,(R (R Z5003 u12 12) u76 76)⟩,⟨⟨(R Z908 u17 17),(R Z7716 u59 59),(R Z908 u17 17),(R Z908 u17 17)⟩,Z1828,(R Z2993 u124 124),Z6180⟩,⟨(R Z1147 u88 88),Z2183,Z3566,(R (R Z6616 u40 40) u104 104)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z7312 u40 40) u104 104),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1406,(R u113 Z2551 113),Z4822⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z7566 u59 59) u64 64),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,(R u93 Z1580 93),Z2785,(R (R Z5116 u14 14) u78 78)⟩,⟨⟨(R (R Z985 u81 81) u84 84),(R Z7781 u64 64),(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,(R Z1865 u104 104),(R (R u60 (R Z3075 u59 59) 60) u64 64),Z6350⟩,⟨(R Z1198 u88 88),(R u60 Z2254 60),Z3688,Z6800⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z7423 u80 80) u88 88),(R u65 Z227 65),(R u65 Z227 65)⟩,(R (R Z1462 u76 76) u124 124),(R u113 Z2615 113),(R (R Z4925 u12 12) u76 76)⟩,⟨⟨Z505,(R Z7621 u59 59),Z505,Z505⟩,(R (R Z1656 u80 80) u88 88),Z2844,Z5436⟩,⟨⟨(R u20 Z1003 20),(R (R (R (R Z7817 u40 40) u59 59) u64 64) u104 104),(R u20 Z1003 20),(R u20 Z1003 20)⟩,Z1957,(R (R u63 (R (R (R Z3234 u47 47) u59 59) u61 61) 63) u64 64),Z6414⟩,⟨Z1215,(R u109 Z2319 109),Z3823,(R (R Z6840 u40 40) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z7010 u40 40) u104 104),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1329,(R u109 Z2363 109),Z3883⟩,⟨⟨(R u39 Z310 39),(R Z7476 u80 80),(R u39 Z310 39),(R u39 Z310 39)⟩,(R u93 Z1495 93),Z2734,(R (R Z4975 u12 12) u76 76)⟩,⟨⟨Z767,(R Z7674 u88 88),Z767,Z767⟩,(R u43 (R u39 Z1770 39) 43),Z2946,(R Z6056 u88 88)⟩,⟨Z1114,(R (R Z2133 u97 97) u107 107),Z3417,Z6512⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z7112 u88 88),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1368,(R u113 Z2507 113),(R (R Z4756 u14 14) u78 78)⟩,⟨⟨Z353,(R (R Z7531 u40 40) u104 104),Z353,Z353⟩,(R Z1552 u78 78),Z2773,(R (R Z5019 u12 12) u76 76)⟩,⟨⟨(R (R Z930 u81 81) u84 84),(R (R Z7733 u40 40) u104 104),(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,Z1838,(R Z2998 u124 124),Z6242⟩,⟨Z1158,Z2187,Z3618,(R (R Z6723 u40 40) u104 104)⟩⟩,⟨⟨⟨(R u20 Z160 20),(R (R Z7362 u40 40) u104 104),(R u20 Z160 20),(R u20 Z160 20)⟩,Z1410,(R u113 Z2555 113),(R (R (R (R Z4908 u12 12) u14 14) u76 76) u78 78)⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R Z7572 u88 88),(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,(R u93 Z1591 93),(R u63 Z2796 63),(R (R Z5144 u14 14) u78 78)⟩,⟨⟨(R u20 Z991 20),(R (R Z7799 u40 40) u104 104),(R u20 Z991 20),(R u20 Z991 20)⟩,(R Z1869 u104 104),(R u109 (R u93 Z3151 93) 109),Z6360⟩,⟨Z1203,(R (R (R Z2292 u76 76) u107 107) u124 124),Z3721,(R (R Z6810 u40 40) u104 104)⟩⟩,⟨⟨⟨(R Z269 u14 14),(R (R (R Z7433 u64 64) u80 80) u88 88),(R Z269 u14 14),(R Z269 u14 14)⟩,(R u29 Z1468 29),Z2628,(R (R Z4930 u12 12) u76 76)⟩,⟨⟨(R u43 Z531 43),(R Z7637 u88 88),(R u43 Z531 43),(R u43 Z531 43)⟩,(R Z1733 u33 33),(R (R Z2865 u40 40) u64 64),Z5954⟩,⟨⟨(R u20 Z1007 20),(R Z7838 u59 59),(R u20 Z1007 20),(R u20 Z1007 20)⟩,Z1969,Z3305,Z6426⟩,⟨(R u20 Z1219 20),(R u109 Z2324 109),Z3830,(R (R Z6857 u40 40) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z7021 u64 64),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1343,(R (R (R Z2456 u40 40) u47 47) u64 64),(R (R (R (R Z4733 u12 12) u14 14) u76 76) u78 78)⟩,⟨⟨Z329,Z7494,Z329,Z329⟩,(R u29 Z1501 29),Z2754,(R (R Z4981 u12 12) u76 76)⟩,⟨⟨(R Z774 u80 80),(R (R Z7697 u40 40) u104 104),(R Z774 u80 80),(R Z774 u80 80)⟩,(R (R Z1814 u97 97) u103 103),Z2971,(R Z6110 u80 80)⟩,⟨Z1128,Z2156,Z3495,(R Z6525 u59 59)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z7148 u40 40) u104 104),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1388,(R u113 Z2515 113),(R (R Z4761 u14 14) u78 78)⟩,⟨⟨Z358,(R (R Z7541 u40 40) u104 104),Z358,Z358⟩,(R u29 Z1556 29),Z2777,(R (R Z5060 u14 14) u78 78)⟩,⟨⟨(R Z934 u81 81),(R (R (R Z7746 u40 40) u59 59) u104 104),(R Z934 u81 81),(R Z934 u81 81)⟩,Z1848,(R (R Z3049 u107 107) u124 124),Z6270⟩,⟨Z1187,(R (R (R u43 Z2210 43) u47 47) u59 59),Z3639,(R (R Z6740 u40 40) u104 104)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z7397 u59 59) u64 64),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,(R u60 Z1417 60),(R u49 Z2591 49),(R (R (R (R Z4912 u12 12) u14 14) u76 76) u78 78)⟩,⟨⟨(R u65 Z440 65),Z7582,(R u65 Z440 65),(R u65 Z440 65)⟩,(R Z1628 u64 64),Z2820,(R (R Z5188 u14 14) u78 78)⟩,⟨⟨(R u20 Z995 20),(R (R Z7804 u40 40) u104 104),(R u20 Z995 20),(R u20 Z995 20)⟩,(R u109 Z1905 109),Z3195,Z6384⟩,⟨(R u20 Z1207 20),(R u45 Z2306 45),Z3739,(R Z6818 u88 88)⟩⟩,⟨⟨⟨Z285,(R Z7441 u80 80),Z285,Z285⟩,(R u29 Z1477 29),Z2660,(R (R Z4953 u12 12) u76 76)⟩,⟨⟨(R (R Z561 u76 76) u107 107),(R (R (R Z7652 u40 40) u88 88) u104 104),(R (R Z561 u76 76) u107 107),(R (R Z561 u76 76) u107 107)⟩,Z1749,Z2871,Z5978⟩,⟨(R u29 Z1044 29),(R Z1974 u104 104),(R (R Z3312 u124 124) u127 127),(R Z6452 u88 88)⟩,⟨(R u29 Z1255 29),Z2329,Z3861,(R (R (R Z6862 u40 40) u64 64) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z7082,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1353,Z2467,(R (R Z4738 u12 12) u76 76)⟩,⟨⟨Z340,(R (R (R Z7504 u40 40) u88 88) u104 104),Z340,Z340⟩,(R u29 Z1507 29),Z2762,(R (R Z4993 u12 12) u76 76)⟩,⟨⟨Z787,(R (R Z7707 u40 40) u104 104),Z787,Z787⟩,Z1821,Z2989,(R (R Z6138 u40 40) u104 104)⟩,⟨(R Z1142 u88 88),Z2176,Z3536,(R (R Z6606 u40 40) u104 104)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z7169 u64 64),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1395,(R u49 Z2530 49),Z4773⟩,⟨⟨Z365,(R (R (R Z7545 u40 40) u64 64) u104 104),Z365,Z365⟩,(R u63 (R u29 Z1566 29) 63),Z2781,(R (R Z5069 u14 14) u78 78)⟩,⟨⟨Z979,(R (R Z7772 u40 40) u104 104),Z979,Z979⟩,Z1858,(R u60 Z3067 60),(R Z6322 u80 80)⟩,⟨Z1194,Z2242,Z3680,(R (R (R Z6785 u40 40) u80 80) u104 104)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R Z7405 u80 80),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,(R u60 Z1426 60),(R u113 Z2605 113),(R (R (R (R Z4919 u12 12) u14 14) u76 76) u78 78)⟩,⟨⟨(R u65 Z452 65),(R (R Z7605 u40 40) u104 104),(R u65 Z452 65),(R u65 Z452 65)⟩,(R Z1632 u64 64),(R (R Z2838 u103 103) u127 127),Z5224⟩,⟨⟨(R u20 Z999 20),(R (R (R Z7810 u40 40) u59 59) u104 104),(R u20 Z999 20),(R u20 Z999 20)⟩,Z1924,Z3208,(R Z6402 u88 88)⟩,⟨Z1211,(R u109 Z2315 109),Z3762,(R (R Z6828 u64 64) u88 88)⟩⟩,⟨⟨⟨(R Z294 u78 78),(R (R (R Z7461 u40 40) u80 80) u104 104),(R Z294 u78 78),(R Z294 u78 78)⟩,(R u93 Z1487 93),(R (R Z2679 u84 84) u124 124),(R (R Z4959 u12 12) u76 76)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R (R Z7660 u40 40) u88 88) u104 104),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,Z1753,(R (R Z2891 u88 88) u104 104),(R (R Z5998 u40 40) u104 104)⟩,⟨(R u93 Z1082 93),(R (R (R u39 Z1999 39) u40 40) u47 47),Z3333,(R Z6470 u88 88)⟩,⟨(R u93 Z1292 93),(R u45 Z2334 45),Z3875,(R (R Z6893 u40 40) u104 104)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z6951 u40 40) u104 104),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1322,(R u109 Z2358 109),Z3880⟩,⟨⟨Z300,(R (R (R (R Z7467 u40 40) u64 64) u80 80) u104 104),Z300,Z300⟩,(R u93 Z1492 93),(R u113 Z2714 113),(R (R Z4969 u12 12) u76 76)⟩,⟨⟨(R Z747 u47 47),(R (R (R (R Z7666 u40 40) u64 64) u88 88) u104 104),(R Z747 u47 47),(R Z747 u47 47)⟩,(R Z1762 u97 97),(R u113 Z2928 113),(R Z6042 u80 80)⟩,⟨Z1107,(R u109 Z2115 109),Z3373,Z6498⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z7099 u40 40) u104 104),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1358,(R (R Z2487 u80 80) u104 104),(R (R Z4753 u14 14) u78 78)⟩,⟨⟨(R Z350 u103 103),Z7516,(R Z350 u103 103),(R Z350 u103 103)⟩,(R u93 Z1531 93),Z2770,(R (R Z5005 u12 12) u76 76)⟩,⟨⟨Z926,(R Z7721 u59 59),Z926,Z926⟩,Z1832,(R Z2994 u124 124),Z6190⟩,⟨Z1148,Z2184,Z3575,(R (R (R Z6624 u40 40) u59 59) u104 104)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z7335 u40 40) u88 88) u104 104),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1407,(R u113 Z2552 113),(R (R (R (R Z4904 u12 12) u14 14) u76 76) u78 78)⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R Z7567 u88 88),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,(R u93 Z1581 93),Z2786,(R (R Z5122 u14 14) u78 78)⟩,⟨⟨(R (R Z986 u81 81) u84 84),(R Z7785 u59 59),(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,(R Z1866 u104 104),(R (R u60 (R Z3077 u59 59) 60) u64 64),(R Z6354 u88 88)⟩,⟨(R Z1199 u88 88),(R u60 Z2259 60),Z3716,(R Z6805 u64 64)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R (R (R Z7426 u40 40) u80 80) u88 88) u104 104),(R u65 Z233 65),(R u65 Z233 65)⟩,(R (R (R Z1463 u76 76) u84 84) u124 124),(R u113 Z2616 113),(R (R Z4926 u12 12) u76 76)⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R Z7622 u64 64),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,(R (R Z1657 u80 80) u88 88),Z2847,Z5460⟩,⟨⟨(R u20 Z1004 20),(R Z7821 u59 59),(R u20 Z1004 20),(R u20 Z1004 20)⟩,Z1960,(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R Z6418 u40 40) u104 104)⟩,⟨Z1216,(R u109 Z2320 109),Z3826,(R Z6846 u59 59)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z7011 u40 40) u104 104),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1335,(R u109 Z2412 109),Z3884⟩,⟨⟨(R u39 Z320 39),(R (R Z7485 u64 64) u80 80),(R u39 Z320 39),(R u39 Z320 39)⟩,(R u93 Z1496 93),Z2748,(R (R Z4977 u12 12) u76 76)⟩,⟨⟨(R Z771 u80 80),(R (R Z7677 u64 64) u88 88),(R Z771 u80 80),(R Z771 u80 80)⟩,Z1801,(R u60 Z2958 60),(R (R Z6070 u40 40) u104 104)⟩,⟨Z1117,Z2136,Z3460,Z6518⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z7120 u40 40) u104 104),(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1382 u59 59),(R u113 Z2508 113),(R (R Z4757 u14 14) u78 78)⟩,⟨⟨Z354,Z7533,Z354,Z354⟩,Z1553,Z2774,(R (R Z5027 u12 12) u76 76)⟩,⟨⟨(R (R Z931 u81 81) u84 84),(R (R Z7741 u40 40) u104 104),(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,(R Z1841 u40 40),(R (R (R Z3046 u107 107) u124 124) u127 127),(R Z6246 u88 88)⟩,⟨Z1170,Z2188,Z3619,Z6734⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z7373 u40 40) u104 104),(R Z163 u12 12),(R Z163 u12 12)⟩,Z1411,(R u113 Z2556 113),(R (R (R (R Z4909 u12 12) u14 14) u76 76) u78 78)⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R Z7574 u88 88),(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,(R u93 Z1593 93),(R u39 Z2797 39),(R (R Z5146 u14 14) u78 78)⟩,⟨⟨(R u20 Z992 20),(R (R (R Z7801 u40 40) u59 59) u104 104),(R u20 Z992 20),(R u20 Z992 20)⟩,(R Z1870 u104 104),(R (R Z3180 u61 61) u64 64),(R (R Z6370 u40 40) u104 104)⟩,⟨Z1204,(R (R (R Z2293 u76 76) u107 107) u124 124),Z3722,Z6811⟩⟩,⟨⟨⟨Z276,(R (R (R Z7436 u40 40) u80 80) u104 104),Z276,Z276⟩,(R u29 Z1469 29),(R u60 Z2645 60),(R (R Z4933 u12 12) u76 76)⟩,⟨⟨Z550,(R Z7639 u88 88),Z550,Z550⟩,(R Z1735 u33 33),(R (R Z2866 u40 40) u64 64),(R Z5970 u80 80)⟩,⟨⟨(R u20 Z1008 20),(R Z7840 u59 59),(R u20 Z1008 20),(R u20 Z1008 20)⟩,(R Z1971 u104 104),Z3306,Z6434⟩,⟨(R u20 Z1220 20),(R u109 Z2325 109),Z3831,(R (R Z6858 u40 40) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z7066 u59 59),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1344,(R (R Z2458 u47 47) u64 64),(R (R Z4734 u12 12) u76 76)⟩,⟨⟨Z331,Z7495,Z331,Z331⟩,(R u29 Z1502 29),Z2757,(R (R Z4984 u12 12) u76 76)⟩,⟨⟨Z776,(R Z7703 u59 59),Z776,Z776⟩,(R (R (R Z1817 u97 97) u103 103) u107 107),Z2978,Z6118⟩,⟨Z1138,Z2164,Z3505,(R (R Z6540 u40 40) u104 104)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z7151 u40 40) u64 64) u104 104),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1389,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R (R Z4764 u14 14) u78 78)⟩,⟨⟨Z359,(R (R Z7542 u40 40) u104 104),Z359,Z359⟩,(R u63 (R u29 Z1557 29) 63),Z2778,(R (R Z5061 u14 14) u78 78)⟩,⟨⟨Z936,(R (R Z7769 u40 40) u104 104),Z936,Z936⟩,Z1852,(R (R (R Z3050 u107 107) u124 124) u127 127),Z6278⟩,⟨Z1190,(R (R u43 Z2211 43) u47 47),Z3652,Z6742⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z7398 u80 80),(R Z190 u84 84),(R Z190 u84 84)⟩,(R u60 Z1420 60),(R u113 Z2602 113),(R (R (R (R Z4914 u12 12) u14 14) u76 76) u78 78)⟩,⟨⟨(R u65 Z441 65),(R (R Z7597 u40 40) u104 104),(R u65 Z441 65),(R u65 Z441 65)⟩,(R Z1629 u64 64),(R (R Z2834 u103 103) u127 127),Z5208⟩,⟨⟨(R u20 Z996 20),(R (R (R Z7806 u40 40) u59 59) u104 104),(R u20 Z996 20),(R u20 Z996 20)⟩,(R u109 Z1906 109),Z3198,Z6392⟩,⟨(R u20 Z1208 20),(R (R (R u45 Z2312 45) u47 47) u61 61),Z3756,(R (R (R Z6821 u40 40) u88 88) u104 104)⟩⟩,⟨⟨⟨Z286,(R (R (R Z7445 u40 40) u80 80) u104 104),Z286,Z286⟩,(R u93 Z1484 93),Z2666,(R (R Z4954 u12 12) u76 76)⟩,⟨⟨(R (R Z562 u76 76) u107 107),(R Z7654 u88 88),(R (R Z562 u76 76) u107 107),(R (R Z562 u76 76) u107 107)⟩,Z1750,Z2877,(R Z5982 u88 88)⟩,⟨(R u93 Z1070 93),(R Z1976 u104 104),(R (R Z3313 u124 124) u127 127),(R Z6458 u88 88)⟩,⟨(R u93 Z1281 93),(R u45 Z2330 45),Z3868,Z6863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R Z7083 u88 88),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1354,(R (R Z2483 u80 80) u104 104),(R (R Z4739 u12 12) u76 76)⟩,⟨⟨Z343,(R Z7505 u88 88),Z343,Z343⟩,(R u29 Z1509 29),Z2763,(R (R Z4995 u12 12) u76 76)⟩,⟨⟨Z797,(R (R Z7708 u40 40) u104 104),Z797,Z797⟩,Z1822,Z2990,Z6146⟩,⟨(R Z1143 u88 88),Z2177,Z3540,(R (R Z6608 u40 40) u104 104)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z7172 u59 59) u64 64),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1396,(R u49 Z2532 49),Z4799⟩,⟨⟨Z367,Z7546,Z367,Z367⟩,(R u29 Z1567 29),Z2782,(R (R Z5088 u14 14) u78 78)⟩,⟨⟨Z980,(R (R Z7773 u40 40) u104 104),Z980,Z980⟩,Z1859,(R u60 Z3068 60),(R Z6326 u80 80)⟩,⟨(R Z1195 u88 88),(R u60 (R u43 Z2245 43) 60),Z3682,(R Z6787 u80 80)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z7411 u80 80) u88 88),(R u1 Z195 1),(R u1 Z195 1)⟩,(R u60 (R u20 Z1428 20) 60),(R u113 Z2612 113),(R (R Z4922 u12 12) u76 76)⟩,⟨⟨Z455,(R (R Z7606 u40 40) u104 104),Z455,Z455⟩,Z1645,(R (R Z2839 u103 103) u127 127),Z5231⟩,⟨⟨(R u20 Z1000 20),(R (R Z7812 u40 40) u104 104),(R u20 Z1000 20),(R u20 Z1000 20)⟩,Z1943,Z3209,(R Z6404 u88 88)⟩,⟨(R u20 Z1212 20),(R u109 Z2316 109),Z3763,(R (R Z6831 u40 40) u104 104)⟩⟩,⟨⟨⟨(R Z295 u78 78),(R (R (R Z7462 u40 40) u80 80) u104 104),(R Z295 u78 78),(R Z295 u78 78)⟩,(R u93 Z1488 93),(R (R Z2680 u84 84) u124 124),(R (R Z4962 u12 12) u76 76)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R (R Z7661 u40 40) u88 88) u104 104),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,Z1756,(R (R Z2892 u88 88) u104 104),(R (R Z6000 u40 40) u104 104)⟩,⟨(R u93 Z1083 93),(R (R (R u39 Z2001 39) u40 40) u47 47),Z3335,(R Z6472 u88 88)⟩,⟨(R u93 Z1293 93),(R u45 Z2335 45),Z3876,Z6897⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z6974 u40 40) u88 88) u104 104),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1323,(R u109 Z2360 109),Z3881⟩,⟨⟨Z308,(R Z7468 u80 80),Z308,Z308⟩,(R u93 Z1493 93),(R u113 Z2719 113),(R (R Z4970 u12 12) u76 76)⟩,⟨⟨(R Z748 u47 47),(R Z7667 u88 88),(R Z748 u47 47),(R Z748 u47 47)⟩,(R Z1763 u97 97),(R u113 Z2934 113),Z6048⟩,⟨Z1108,(R u109 Z2116 109),Z3384,(R (R Z6502 u40 40) u104 104)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z7101,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1359,(R u49 Z2491 49),(R (R Z4754 u14 14) u78 78)⟩,⟨⟨(R Z351 u103 103),Z7519,(R Z351 u103 103),(R Z351 u103 103)⟩,(R u93 Z1533 93),Z2771,(R (R Z5008 u12 12) u76 76)⟩,⟨⟨Z927,(R Z7730 u59 59),Z927,Z927⟩,Z1833,(R Z2995 u124 124),Z6192⟩,⟨Z1154,Z2185,Z3614,(R (R (R Z6626 u40 40) u64 64) u104 104)⟩⟩,⟨⟨⟨Z139,(R (R Z7345 u40 40) u104 104),Z139,Z139⟩,Z1408,(R u113 Z2553 113),(R (R (R (R Z4906 u12 12) u14 14) u76 76) u78 78)⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R (R Z7570 u40 40) u88 88) u104 104),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,(R u93 Z1582 93),Z2787,(R (R Z5123 u14 14) u78 78)⟩,⟨⟨(R Z988 u81 81),(R (R Z7796 u59 59) u64 64),(R Z988 u81 81),(R Z988 u81 81)⟩,(R Z1867 u104 104),(R u109 (R u93 Z3141 93) 109),(R Z6356 u88 88)⟩,⟨Z1200,Z2279,Z3718,(R Z6806 u88 88)⟩⟩,⟨⟨⟨Z244,(R (R Z7428 u80 80) u88 88),Z244,Z244⟩,(R (R (R Z1464 u76 76) u84 84) u124 124),(R u113 Z2617 113),(R (R Z4927 u12 12) u76 76)⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R Z7628 u59 59),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,(R (R Z1658 u80 80) u88 88),Z2853,Z5538⟩,⟨⟨(R u20 Z1005 20),(R Z7830 u59 59),(R u20 Z1005 20),(R u20 Z1005 20)⟩,Z1967,(R u63 (R (R (R Z3237 u47 47) u59 59) u61 61) 63),(R (R Z6420 u40 40) u104 104)⟩,⟨Z1217,(R u109 Z2321 109),Z3827,(R (R Z6848 u40 40) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R Z7014 u40 40) u59 59) u104 104),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,Z1336,Z2435,Z3885⟩,⟨⟨Z321,Z7490,Z321,Z321⟩,(R u93 Z1497 93),Z2749,(R (R Z4979 u12 12) u76 76)⟩,⟨⟨(R Z772 u80 80),(R (R Z7683 u59 59) u88 88),(R Z772 u80 80),(R Z772 u80 80)⟩,(R (R (R Z1812 u97 97) u103 103) u107 107),(R u60 Z2959 60),Z6084⟩,⟨Z1119,Z2150,Z3464,Z6522⟩⟩,⟨⟨⟨Z88,(R Z7143 u59 59),Z88,Z88⟩,(R Z1383 u59 59),(R u113 Z2511 113),(R (R Z4758 u14 14) u78 78)⟩,⟨⟨Z355,(R (R Z7539 u40 40) u104 104),Z355,Z355⟩,(R u29 Z1554 29),Z2775,(R (R Z5040 u12 12) u76 76)⟩,⟨⟨(R (R Z932 u81 81) u84 84),(R (R Z7742 u40 40) u104 104),(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,Z1846,(R (R Z3047 u124 124) u127 127),Z6258⟩,⟨Z1172,(R u43 Z2193 43),Z3633,Z6735⟩⟩,⟨⟨⟨Z174,(R (R (R Z7375 u40 40) u59 59) u104 104),Z174,Z174⟩,Z1412,(R u113 Z2557 113),(R (R (R (R Z4910 u12 12) u14 14) u76 76) u78 78)⟩,⟨⟨(R u1 Z408 1),(R (R Z7577 u64 64) u88 88),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1606,(R u63 (R u39 Z2807 39) 63),(R (R Z5158 u14 14) u78 78)⟩,⟨⟨(R u20 Z993 20),(R (R (R Z7802 u40 40) u64 64) u104 104),(R u20 Z993 20),(R u20 Z993 20)⟩,Z1871,(R (R Z3181 u61 61) u64 64),(R (R Z6372 u40 40) u104 104)⟩,⟨Z1205,(R u45 Z2298 45),Z3735,Z6812⟩⟩,⟨⟨⟨Z277,(R Z7437 u80 80),Z277,Z277⟩,(R u29 Z1470 29),(R u60 (R u20 Z2646 20) 60),(R (R Z4935 u12 12) u76 76)⟩,⟨⟨Z555,(R (R Z7641 u59 59) u88 88),Z555,Z555⟩,(R Z1736 u33 33),Z2867,Z5974⟩,⟨⟨(R u20 Z1009 20),(R Z7850 u64 64),(R u20 Z1009 20),(R u20 Z1009 20)⟩,(R Z1972 u104 104),Z3310,(R Z6446 u64 64)⟩,⟨Z1221,(R u109 Z2326 109),Z3847,(R (R Z6859 u40 40) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R Z7070 u80 80) u88 88),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1347,(R (R (R Z2459 u40 40) u47 47) u64 64),(R (R Z4736 u12 12) u76 76)⟩,⟨⟨Z332,(R Z7500 u64 64),Z332,Z332⟩,(R u29 Z1504 29),Z2758,(R (R Z4991 u12 12) u76 76)⟩,⟨⟨Z785,(R Z7704 u64 64),Z785,Z785⟩,Z1818,Z2979,(R Z6122 u88 88)⟩,⟨Z1139,Z2166,Z3528,(R (R Z6570 u40 40) u104 104)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z7156 u59 59),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1392,Z2522,(R (R Z4766 u14 14) u78 78)⟩,⟨⟨Z361,(R (R Z7543 u40 40) u104 104),Z361,Z361⟩,(R u29 Z1564 29),Z2779,(R (R Z5066 u14 14) u78 78)⟩,⟨⟨(R u20 Z941 20),(R (R Z7770 u40 40) u104 104),(R u20 Z941 20),(R u20 Z941 20)⟩,Z1853,(R (R Z3051 u107 107) u127 127),(R (R Z6302 u80 80) u88 88)⟩,⟨Z1191,(R (R (R u43 Z2212 43) u47 47) u59 59),Z3675,(R Z6780 u80 80)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z7399 u80 80) u88 88),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,(R u60 (R u20 Z1422 20) 60),(R u113 Z2603 113),(R (R (R (R Z4916 u12 12) u14 14) u76 76) u78 78)⟩,⟨⟨(R u65 Z446 65),Z7599,(R u65 Z446 65),(R u65 Z446 65)⟩,(R Z1630 u64 64),(R Z2836 u103 103),Z5211⟩,⟨⟨(R u20 Z997 20),(R (R (R Z7807 u40 40) u64 64) u104 104),(R u20 Z997 20),(R u20 Z997 20)⟩,(R u109 Z1917 109),Z3205,(R Z6396 u59 59)⟩,⟨Z1209,(R u109 Z2313 109),Z3758,(R Z6823 u88 88)⟩⟩,⟨⟨⟨Z289,(R (R (R Z7453 u40 40) u80 80) u104 104),Z289,Z289⟩,(R u93 Z1485 93),(R (R Z2676 u84 84) u124 124),(R (R Z4955 u12 12) u76 76)⟩,⟨⟨(R (R Z563 u76 76) u107 107),(R (R Z7658 u59 59) u88 88),(R (R Z563 u76 76) u107 107),(R (R Z563 u76 76) u107 107)⟩,Z1751,(R (R Z2889 u88 88) u104 104),(R Z5984 u88 88)⟩,⟨(R u93 Z1076 93),(R u39 Z1996 39),(R (R Z3315 u124 124) u127 127),(R (R (R Z6462 u40 40) u88 88) u104 104)⟩,⟨(R u93 Z1286 93),(R u45 Z2331 45),Z3873,(R Z6872 u59 59)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R (R Z7087 u40 40) u104 104),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1355,(R Z2484 u80 80),(R (R Z4740 u12 12) u76 76)⟩,⟨⟨Z347,(R Z7506 u88 88),Z347,Z347⟩,(R u93 Z1527 93),Z2764,(R (R Z4998 u12 12) u76 76)⟩,⟨⟨Z883,(R (R (R Z7710 u40 40) u59 59) u104 104),Z883,Z883⟩,Z1826,Z2991,Z6154⟩,⟨(R Z1144 u88 88),Z2178,Z3543,(R (R Z6610 u40 40) u104 104)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z7207 u40 40) u104 104),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1400,(R u113 Z2549 113),Z4802⟩,⟨⟨Z370,(R Z7555 u59 59),Z370,Z370⟩,(R u63 (R u29 Z1568 29) 63),Z2783,(R (R Z5089 u14 14) u78 78)⟩,⟨⟨(R (R Z983 u81 81) u84 84),(R (R (R Z7774 u40 40) u59 59) u104 104),(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,Z1860,(R u60 Z3072 60),(R (R Z6346 u64 64) u80 80)⟩,⟨(R Z1196 u88 88),(R u60 (R u43 Z2248 43) 60),Z3684,(R (R Z6798 u40 40) u104 104)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R (R Z7415 u40 40) u80 80) u104 104),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u60 (R u20 Z1431 20) 60),(R u113 Z2613 113),(R (R Z4923 u12 12) u76 76)⟩,⟨⟨(R Z483 u12 12),(R (R Z7608 u40 40) u104 104),(R Z483 u12 12),(R Z483 u12 12)⟩,(R (R Z1653 u80 80) u88 88),Z2840,Z5420⟩,⟨⟨(R u20 Z1001 20),(R (R (R Z7813 u40 40) u59 59) u104 104),(R u20 Z1001 20),(R u20 Z1001 20)⟩,(R Z1948 u40 40),(R (R u63 (R (R (R Z3232 u47 47) u59 59) u61 61) 63) u64 64),Z6406⟩,⟨(R u20 Z1213 20),(R u109 Z2317 109),Z3764,Z6833⟩⟩,⟨⟨⟨(R Z297 u78 78),(R (R (R Z7463 u40 40) u80 80) u104 104),(R Z297 u78 78),(R Z297 u78 78)⟩,(R u93 Z1489 93),(R u49 Z2682 49),(R (R Z4964 u12 12) u76 76)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R (R Z7662 u40 40) u88 88) u104 104),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,(R Z1759 u97 97),Z2893,Z6008⟩,⟨(R u93 Z1088 93),(R (R (R u39 Z2002 39) u40 40) u47 47),Z3339,(R Z6476 u88 88)⟩,⟨(R Z1304 u81 81),(R u45 Z2337 45),Z3877,(R Z6899 u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z6978 u88 88),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1327,(R u109 Z2361 109),Z3882⟩,⟨⟨(R u39 Z309 39),(R Z7471 u80 80),(R u39 Z309 39),(R u39 Z309 39)⟩,(R u93 Z1494 93),Z2731,(R (R Z4972 u12 12) u76 76)⟩,⟨⟨(R Z750 u47 47),(R (R Z7671 u59 59) u88 88),(R Z750 u47 47),(R Z750 u47 47)⟩,Z1765,Z2942,(R Z6054 u88 88)⟩,⟨Z1111,(R u109 Z2128 109),Z3413,(R (R Z6504 u40 40) u104 104)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z7110 u40 40) u88 88) u104 104),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1360,(R u113 Z2506 113),(R (R Z4755 u14 14) u78 78)⟩,⟨⟨(R Z352 u103 103),(R (R Z7523 u40 40) u104 104),(R Z352 u103 103),(R Z352 u103 103)⟩,(R u93 Z1535 93),Z2772,(R (R Z5010 u12 12) u76 76)⟩,⟨⟨Z929,(R (R Z7732 u59 59) u64 64),Z929,Z929⟩,Z1834,(R Z2996 u124 124),Z6224⟩,⟨Z1155,Z2186,Z3615,(R (R (R Z6628 u40 40) u64 64) u104 104)⟩⟩,⟨⟨⟨Z141,(R Z7351 u59 59),Z141,Z141⟩,Z1409,(R u113 Z2554 113),(R (R (R (R Z4907 u12 12) u14 14) u76 76) u78 78)⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R Z7571 u88 88),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,(R u93 Z1590 93),(R u63 (R u39 Z2795 39) 63),(R (R Z5125 u14 14) u78 78)⟩,⟨⟨(R u20 Z990 20),(R (R Z7797 u40 40) u104 104),(R u20 Z990 20),(R u20 Z990 20)⟩,Z1868,(R u109 (R u93 Z3150 93) 109),Z6358⟩,⟨(R u20 Z1202 20),(R (R (R Z2291 u76 76) u107 107) u124 124),Z3719,Z6807⟩⟩,⟨⟨⟨Z263,(R (R Z7429 u80 80) u88 88),Z263,Z263⟩,(R (R (R Z1465 u76 76) u84 84) u124 124),Z2626,(R (R Z4928 u12 12) u76 76)⟩,⟨⟨Z512,(R (R (R Z7635 u40 40) u88 88) u104 104),Z512,Z512⟩,Z1712,(R (R Z2864 u40 40) u64 64),Z5848⟩,⟨⟨(R u20 Z1006 20),(R (R Z7832 u59 59) u64 64),(R u20 Z1006 20),(R u20 Z1006 20)⟩,Z1968,Z3304,Z6422⟩,⟨(R u20 Z1218 20),(R u109 Z2322 109),Z3829,(R (R Z6856 u40 40) u104 104)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R (R Z7015 u40 40) u64 64) u104 104),Z35,Z35⟩,Z1337,Z2448,Z3886⟩,⟨⟨Z328,(R (R Z7493 u40 40) u104 104),Z328,Z328⟩,(R u93 Z1499 93),Z2750,(R (R Z4980 u12 12) u76 76)⟩,⟨⟨(R Z773 u80 80),(R (R Z7684 u64 64) u88 88),(R Z773 u80 80),(R Z773 u80 80)⟩,(R (R (R Z1813 u97 97) u103 103) u107 107),(R u60 Z2962 60),Z6106⟩,⟨Z1127,Z2151,Z3465,Z6524⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z7146 u40 40) u104 104),(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z1386 u59 59),(R u113 Z2512 113),(R (R Z4759 u14 14) u78 78)⟩,⟨⟨Z356,(R (R Z7540 u40 40) u104 104),Z356,Z356⟩,(R u29 Z1555 29),Z2776,(R (R Z5052 u12 12) u76 76)⟩,⟨⟨(R (R Z933 u81 81) u84 84),(R (R Z7744 u40 40) u104 104),(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,Z1847,(R (R (R Z3048 u107 107) u124 124) u127 127),(R (R Z6262 u40 40) u104 104)⟩,⟨Z1186,(R u43 Z2198 43),Z3637,(R Z6736 u88 88)⟩⟩,⟨⟨⟨Z180,(R Z7386 u59 59),Z180,Z180⟩,Z1413,(R u113 Z2558 113),(R (R (R (R Z4911 u12 12) u14 14) u76 76) u78 78)⟩,⟨⟨(R u65 Z434 65),(R (R Z7580 u40 40) u104 104),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1623,Z2817,(R (R Z5185 u14 14) u78 78)⟩,⟨⟨(R u20 Z994 20),(R (R Z7803 u40 40) u104 104),(R u20 Z994 20),(R u20 Z994 20)⟩,(R u45 (R u39 Z1873 39) 45),(R (R Z3182 u61 61) u64 64),Z6378⟩,⟨(R u20 Z1206 20),(R u45 Z2299 45),Z3738,(R Z6817 u64 64)⟩⟩,⟨⟨⟨Z283,(R Z7438 u80 80),Z283,Z283⟩,(R u29 Z1474 29),(R u60 (R u20 Z2648 20) 60),(R (R Z4952 u12 12) u76 76)⟩,⟨⟨(R (R Z560 u76 76) u107 107),(R (R (R Z7644 u40 40) u88 88) u104 104),(R (R Z560 u76 76) u107 107),(R (R Z560 u76 76) u107 107)⟩,(R Z1737 u33 33),Z2868,Z5976⟩,⟨⟨Z1042,(R (R Z7851 u59 59) u64 64),Z1042,Z1042⟩,(R Z1973 u104 104),(R (R Z3311 u124 124) u127 127),(R Z6450 u88 88)⟩,⟨Z1225,(R u109 Z2328 109),Z3860,(R (R (R Z6861 u40 40) u59 59) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R (R Z7074 u40 40) u80 80) u104 104),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1348,(R (R (R Z2460 u40 40) u47 47) u64 64),(R (R Z4737 u12 12) u76 76)⟩,⟨⟨Z334,(R Z7501 u88 88),Z334,Z334⟩,(R u29 Z1505 29),Z2760,(R (R Z4992 u12 12) u76 76)⟩,⟨⟨Z786,(R (R Z7706 u40 40) u104 104),Z786,Z786⟩,Z1820,Z2982,Z6126⟩,⟨Z1140,Z2175,Z3531,(R (R Z6572 u40 40) u104 104)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z7157 u64 64),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1394,(R u49 Z2528 49),Z4770⟩,⟨⟨Z364,(R (R (R Z7544 u40 40) u59 59) u104 104),Z364,Z364⟩,(R u29 Z1565 29),Z2780,(R (R Z5068 u14 14) u78 78)⟩,⟨⟨(R Z962 u17 17),(R (R Z7771 u40 40) u104 104),(R Z962 u17 17),(R Z962 u17 17)⟩,Z1854,(R u60 Z3066 60),(R (R (R Z6318 u40 40) u80 80) u104 104)⟩,⟨Z1193,(R (R (R u43 Z2214 43) u47 47) u59 59),Z3677,(R (R Z6781 u80 80) u88 88)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R (R Z7403 u40 40) u80 80) u104 104),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,(R u20 Z1424 20),(R u113 Z2604 113),(R (R (R (R Z4917 u12 12) u14 14) u76 76) u78 78)⟩,⟨⟨(R u65 Z447 65),(R Z7604 u64 64),(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z1631 u64 64),(R (R Z2837 u103 103) u127 127),Z5220⟩,⟨⟨(R u20 Z998 20),(R (R Z7808 u40 40) u104 104),(R u20 Z998 20),(R u20 Z998 20)⟩,(R (R Z1920 u97 97) u103 103),Z3207,(R Z6398 u64 64)⟩,⟨Z1210,(R u109 Z2314 109),Z3759,(R Z6825 u88 88)⟩⟩,⟨⟨⟨Z292,(R Z7454 u80 80),Z292,Z292⟩,(R u93 Z1486 93),(R (R Z2678 u84 84) u124 124),(R (R Z4957 u12 12) u76 76)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z7659 u64 64) u88 88),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,Z1752,(R (R Z2890 u88 88) u104 104),Z5988⟩,⟨(R u93 Z1077 93),(R (R (R u39 Z1998 39) u40 40) u47 47),(R Z3316 u124 124),(R (R (R Z6464 u40 40) u88 88) u104 104)⟩,⟨(R u93 Z1287 93),(R u45 Z2332 45),Z3874,(R Z6873 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R Z7095 u88 88),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1356,(R (R Z2485 u80 80) u104 104),(R (R Z4744 u12 12) u76 76)⟩,⟨⟨(R Z348 u103 103),(R (R Z7511 u64 64) u88 88),(R Z348 u103 103),(R Z348 u103 103)⟩,(R u93 Z1528 93),Z2768,(R (R Z5000 u12 12) u76 76)⟩,⟨⟨(R u20 Z894 20),(R (R (R Z7711 u40 40) u64 64) u104 104),(R u20 Z894 20),(R u20 Z894 20)⟩,Z1827,Z2992,Z6156⟩,⟨(R Z1145 u88 88),Z2182,Z3550,(R (R Z6614 u40 40) u104 104)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z7257 u40 40) u104 104),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1403,(R u113 Z2550 113),Z4815⟩,⟨⟨Z380,(R Z7556 u64 64),Z380,Z380⟩,(R u63 (R u29 Z1569 29) 63),Z2784,(R (R Z5098 u14 14) u78 78)⟩,⟨⟨(R (R Z984 u81 81) u84 84),(R (R (R Z7775 u40 40) u64 64) u104 104),(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,Z1864,(R (R u60 (R Z3074 u59 59) 60) u64 64),(R (R Z6348 u64 64) u80 80)⟩,⟨(R Z1197 u88 88),(R u60 (R u43 Z2250 43) 60),Z3686,Z6799⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z7417 u80 80),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1440,(R u113 Z2614 113),(R (R Z4924 u12 12) u76 76)⟩,⟨⟨Z495,Z7612,Z495,Z495⟩,(R Z1654 u88 88),Z2841,Z5432⟩,⟨⟨(R u20 Z1002 20),(R (R (R Z7814 u40 40) u64 64) u104 104),(R u20 Z1002 20),(R u20 Z1002 20)⟩,Z1956,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),Z6408⟩,⟨(R u20 Z1214 20),(R u109 Z2318 109),Z3816,(R Z6837 u59 59)⟩⟩,⟨⟨⟨(R Z298 u78 78),(R (R (R Z7464 u40 40) u80 80) u104 104),(R Z298 u78 78),(R Z298 u78 78)⟩,(R u93 Z1490 93),(R u113 Z2708 113),(R (R Z4967 u12 12) u76 76)⟩,⟨⟨Z724,(R (R (R Z7663 u40 40) u88 88) u104 104),Z724,Z724⟩,(R Z1760 u97 97),(R u113 Z2921 113),(R Z6026 u64 64)⟩,⟨(R Z1091 u81 81),(R (R u39 Z2003 39) u47 47),Z3341,(R Z6478 u88 88)⟩,⟨Z1307,(R u109 Z2356 109),Z3878,(R (R (R Z6938 u40 40) u80 80) u104 104)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16849 ok16849)
