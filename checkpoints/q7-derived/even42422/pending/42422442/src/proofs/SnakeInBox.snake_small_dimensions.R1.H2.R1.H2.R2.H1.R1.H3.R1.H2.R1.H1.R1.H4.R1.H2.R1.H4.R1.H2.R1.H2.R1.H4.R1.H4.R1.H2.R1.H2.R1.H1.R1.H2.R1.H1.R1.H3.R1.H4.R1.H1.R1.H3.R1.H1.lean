import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1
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
private def s34740 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473723) (lf 135255768875116) (lf 57349)) (node (lf 1062944631225090188) (lf 1080981565829988419) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 100344827885064449117683724) (lf 1130533258238197772) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16577847527) (lf 972855590743441422) (lf 16577847527) (lf 16577847527))) (node (node (lf 109960357789828) (lf 3178861) (lf 1153051260267364422) (lf 109960357789828)) (node (lf 101717107957911) (lf 138550679928886) (lf 101717107957911) (lf 101717107957911)) (node (lf 14430150867) (lf 16846323828) (lf 14430150867) (lf 14430150867)) (node (lf 9298240007368016167084) (lf 9076870019049658892302) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 12147925125) (lf 16107462768) (lf 12147925125) (lf 12147925125)) (node (lf 1548461) (lf 8265105207707556298792) (lf 1548461) (lf 1548461)) (node (lf 9076798002144061571222) (lf 7969633025762309292040) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 139104664576213) (lf 1071964470836232224) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 100616656707719) (lf 900819985864613942) (lf 100616656707719) (lf 100616656707719)) (node (lf 1035937878814244998) (lf 8265060179407863906358) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 141302345490649) (lf 7674737322161552801800) (lf 141302345490649) (lf 141302345490649)) (node (lf 25636552814) (lf 134151559610406) (lf 25636552814) (lf 25636552814)))) (node (node (node (lf 7158066364012550996100) (lf 3227975) (lf 8707800052675719594040) (lf 7158066364012550996100)) (node (lf 1071952929991475342) (lf 112161460944936) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 8707854109071898132676) (lf 140754333892628) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 128108608430249) (lf 7674593210272011567118) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 11610988677) (lf 3424633) (lf 1153051260938453072) (lf 11610988677)) (node (lf 9076653868811560468630) (lf 13690847308) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 102762974708232082422267924) (lf 1130531062973005892) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 131957436268774) (lf 140747554947094) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 14832279693) (lf 1008898686447255592) (lf 14832279693) (lf 14832279693)) (node (lf 1153027620231151800) (lf 1008900880974069804) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 123709622509769) (lf 891787497707929608) (lf 123709622509769) (lf 123709622509769)) (node (lf 974935) (lf 140751447654432) (lf 974935) (lf 974935))) (node (node (lf 57727112241161) (lf 107215269249088) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535120437257) (lf 9298167925027583557696) (lf 44535120437257) (lf 44535120437257)) (node (lf 1990885) (lf 9002983960264349253640) (lf 1990885) (lf 1990885)) (node (lf 3449251) (lf 1153040263003439142) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13221601413) (lf 3244369) (lf 8560226106682844512324) (lf 13221601413)) (node (lf 64325255864341) (lf 123156845821996) (lf 64325255864341) (lf 64325255864341)) (node (lf 1712209) (lf 138001997414432) (lf 1712209) (lf 1712209)) (node (lf 15772246187) (lf 7674674275065304383502) (lf 15772246187) (lf 15772246187))) (node (node (lf 11678113930) (lf 3506559) (lf 11678113930) (lf 11678113930)) (node (lf 105565532897460) (lf 131955757547606) (lf 105565532897460) (lf 105565532897460)) (node (lf 9003002018649834406084) (lf 1130533262801600592) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507192107217) (lf 8707800033984021921814) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 319523) (lf 1080971124496269356) (lf 319523) (lf 319523)) (node (lf 55531042054213) (lf 9298077843139431333934) (lf 55531042054213) (lf 55531042054213)) (node (lf 2056415) (lf 7231871349203642138632) (lf 2056415) (lf 2056415)) (node (lf 7986815065) (lf 6789149506826970382372) (lf 7986815065) (lf 7986815065))) (node (node (lf 828755251310133384) (lf 963880284506996808) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 119310502125705) (lf 8265096220299510841420) (lf 119310502125705) (lf 119310502125705)) (node (lf 7047258181) (lf 140746883858444) (lf 7047258181) (lf 7047258181)) (node (lf 3359007) (lf 127556503011396) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11208302727) (lf 3318163) (lf 1153056757691367492) (lf 11208302727)) (node (lf 134702322458773) (lf 109963242962996) (lf 134702322458773) (lf 134702322458773)) (node (lf 62128917192777) (lf 1130512369261789222) (lf 62128917192777) (lf 62128917192777)) (node (lf 139104396091627) (lf 1153030365788028942) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1225023081257484300) (lf 12885450816) (lf 1225023081257484300) (lf 1225023081257484300)) (node (lf 2056371) (lf 7896026211044618059816) (lf 2056371) (lf 2056371)) (node (lf 135804250415315) (lf 1130537662727225452) (lf 135804250415315) (lf 135804250415315)) (node (lf 13651122103080490516530) (lf 13959299104) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 99517413499013) (lf 900818886352863267) (lf 99517413499013) (lf 99517413499013)) (node (lf 8412634141899923931268) (lf 8855337974269622157364) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 14832804045) (lf 135249057988616) (lf 14832804045) (lf 14832804045)) (node (lf 1711436585663037500) (lf 1153029267752779812) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 59926403964965) (lf 1135019269370642508) (lf 59926403964965) (lf 59926403964965)) (node (lf 8560262142083443769480) (lf 137997836353544) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16443547813) (lf 1153035863212032012) (lf 16443547813) (lf 16443547813)) (node (lf 3424553) (lf 130855843250256) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 1204357) (lf 3408193) (lf 17181868148) (lf 1204357)) (node (lf 61026049777679) (lf 1080987066810892384) (lf 61026049777679) (lf 61026049777679)) (node (lf 130306155323595) (lf 1130534357884059662) (lf 130306155323595) (lf 130306155323595)) (node (lf 16577781927) (lf 1098956382188863502) (lf 16577781927) (lf 16577781927))) (node (node (lf 109962438189188) (lf 3211631) (lf 8560262142076933308496) (lf 109962438189188)) (node (lf 135802505339063) (lf 116561118134336) (lf 135802505339063) (lf 135802505339063)) (node (lf 14430134419) (lf 1130512370469748792) (lf 14430134419) (lf 14430134419)) (node (lf 9298240007367613317292) (lf 1153056754067488782) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1237015) (lf 16912449603) (lf 1237015) (lf 1237015)) (node (lf 12953575599) (lf 7379481350381815316524) (lf 12953575599) (lf 12953575599)) (node (lf 1777753) (lf 1152999579059339272) (lf 1777753) (lf 1777753)) (node (lf 139104664461493) (lf 972886377069330464) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 127005875298439) (lf 107214598160438) (lf 127005875298439) (lf 127005875298439)) (node (lf 44535120453701) (lf 1080963973643878454) (lf 44535120453701) (lf 44535120453701)) (node (lf 141302345474257) (lf 9002902895471056437256) (lf 141302345474257) (lf 141302345474257)) (node (lf 141303419248833) (lf 8560118003799113007142) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 4630585349) (lf 3375437) (lf 1153035866164822072) (lf 4630585349)) (node (lf 1466419) (lf 123156577386536) (lf 1466419) (lf 1466419)) (node (lf 8707854107422429315212) (lf 1130504671606538262) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132506789159081) (lf 101164599672846) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 918828891447050372) (lf 3375485) (lf 1153056758496673872) (lf 918828891447050372)) (node (lf 35737953558569) (lf 131955086458956) (lf 35737953558569) (lf 35737953558569)) (node (lf 134704738771155) (lf 1130538759554515012) (lf 134704738771155) (lf 134704738771155)) (node (lf 131957436235950) (lf 108861718052886) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 14765490316) (lf 1135014319756378152) (lf 14765490316) (lf 14765490316)) (node (lf 140750441906360) (lf 7896026214343152943150) (lf 140750441906360) (lf 140750441906360)) (node (lf 123159866687688) (lf 1062924286098145288) (lf 123159866687688) (lf 123159866687688)) (node (lf 7986667575) (lf 1098997064119549984) (lf 7986667575) (lf 7986667575))) (node (node (lf 57728185999369) (lf 1080969474624847936) (lf 57728185999369) (lf 57728185999369)) (node (lf 57730333810761) (lf 954873077803106376) (lf 57730333810761) (lf 57730333810761)) (node (lf 1990887) (lf 1153049057083326472) (lf 1990887) (lf 1990887)) (node (lf 3383707) (lf 107764488110136) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1105927) (lf 3424597) (lf 1153035866970128452) (lf 1105927)) (node (lf 93091568025198314593222676) (lf 100067235512366) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 5436465229) (lf 138004682096672) (lf 5436465229) (lf 5436465229)) (node (lf 68726792478797) (lf 9076626824669780443150) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 2214715405) (lf 11544059948) (lf 2214715405) (lf 2214715405)) (node (lf 499763) (lf 138554572243056) (lf 499763) (lf 499763)) (node (lf 9003002017000365523092) (lf 1130531064315183192) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 141303419347177) (lf 1153040261929697302) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1368227) (lf 819750800632234030) (lf 1368227) (lf 1368227)) (node (lf 97926090784102505085681668) (lf 1080959575597367342) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1126021967398977738) (lf 8560036922513145774088) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 7852597305) (lf 107763145932836) (lf 7852597305) (lf 7852597305))) (node (node (lf 1044936279962468488) (lf 1135017065582231619) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 114912455598217) (lf 8855446073854818779212) (lf 114912455598217) (lf 114912455598217)) (node (lf 7315693605) (lf 108861046964236) (lf 7315693605) (lf 7315693605)) (node (lf 3522847) (lf 17181474884) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13355835527) (lf 3490145) (lf 8781587036667273412678) (lf 13355835527)) (node (lf 9002839869819446395028) (lf 117659824472116) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 101553901350691461298487368) (lf 1130534359494672422) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 139104127639725) (lf 9002947934765865107470) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1543675923) (lf 13690830915) (lf 1543675923) (lf 1543675923)) (node (lf 4362575917) (lf 8265006128515753967656) (lf 4362575917) (lf 4362575917)) (node (lf 122610110881943) (lf 140754334629998) (lf 122610110881943) (lf 122610110881943)) (node (lf 16577880275) (lf 15972810784) (lf 16577880275) (lf 16577880275))) (node (node (lf 8412490009117514285188) (lf 918841538447507508) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 47834058006599) (lf 963869282075787316) (lf 47834058006599) (lf 47834058006599)) (node (lf 1810637) (lf 7674674271766769500168) (lf 1810637) (lf 1810637)) (node (lf 141304224719085) (lf 8707836070477622345764) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 11068532857727317475340) (lf 131952334995534) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 7181295691) (lf 1130511267736879112) (lf 7181295691) (lf 7181295691)) (node (lf 7047274567) (lf 1153051256375050252) (lf 7047274567) (lf 7047274567)) (node (lf 3457325) (lf 127557845188696) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1204359) (lf 3547567) (lf 7969876246530466807864) (lf 1204359)) (node (lf 1360147563759845390) (lf 1135039055815114819) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 130305886871693) (lf 16845537300) (lf 130305886871693) (lf 130305886871693)) (node (lf 7584161895) (lf 6789140487533087719438) (lf 7584161895) (lf 7584161895))) (node (node (lf 11476787339) (lf 3375473) (lf 9076770976141740277840) (lf 11476787339)) (node (lf 135801968418983) (lf 138551351017536) (lf 135801968418983) (lf 135801968418983)) (node (lf 48933972369429) (lf 1130533261190987832) (lf 48933972369429) (lf 48933972369429)) (node (lf 7584210991) (lf 7969885233938512265236) (lf 7584210991) (lf 7584210991))) (node (node (lf 118209782145159) (lf 783718705078321192) (lf 118209782145159) (lf 118209782145159)) (node (lf 1441187618913452064) (lf 8264952087519248678956) (lf 1441187618913452064) (lf 1441187618913452064)) (node (lf 6510288983) (lf 7969669054559328321544) (lf 6510288983) (lf 6510288983)) (node (lf 1135041812513980596) (lf 1107994367903711264) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 8486322021408760414342) (lf 1008906383028650038) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 48933703852103) (lf 8855337980866691924032) (lf 48933703852103) (lf 48933703852103)) (node (lf 1153045214564942040) (lf 8560226073697495678984) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 1157563658807279808) (lf 1153030367398641702) (lf 1157563658807279808) (lf 1157563658807279808)))) (node (node (node (lf 4630683653) (lf 3539277) (lf 7674737355146901635140) (lf 4630683653)) (node (lf 16308936883) (lf 98967589650476) (lf 16308936883) (lf 16308936883)) (node (lf 44535523106831) (lf 1130534358420930582) (lf 44535523106831) (lf 44535523106831)) (node (lf 1080992019110232232) (lf 118756785979406) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 385039) (lf 3473789) (lf 9076870059731589120088) (lf 385039)) (node (lf 4362543157) (lf 15033172046) (lf 4362543157) (lf 4362543157)) (node (lf 134704470319253) (lf 1130531063107223622) (lf 134704470319253) (lf 134704470319253)) (node (lf 62129856946257) (lf 17181098006) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 19193397270) (lf 819749701120606252) (lf 19193397270) (lf 19193397270)) (node (lf 614467) (lf 7822284274044454305838) (lf 614467) (lf 614467)) (node (lf 680011) (lf 6789140484234552836104) (lf 680011) (lf 680011)) (node (lf 135805928259766) (lf 140753058463776) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 128104447402149) (lf 1135014321366990912) (lf 128104447402149) (lf 128104447402149)) (node (lf 114912455614661) (lf 9298113886230101524552) (lf 114912455614661) (lf 114912455614661)) (node (lf 1925315) (lf 1153052355618258952) (lf 1925315) (lf 1925315)) (node (lf 3293449) (lf 127555697705016) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1543626759) (lf 3178841) (lf 9002983993249698086980) (lf 1543626759)) (node (lf 134702322573461) (lf 11677581358) (lf 134702322573461) (lf 134702322573461)) (node (lf 62128917192783) (lf 16845668388) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129722466349) (lf 7969876223440722624526) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 5436088335) (lf 11677491246) (lf 5436088335) (lf 5436088335)) (node (lf 1564861) (lf 7822203205952626606120) (lf 1564861) (lf 1564861)) (node (lf 65426915254343) (lf 1130538760896692312) (lf 65426915254343) (lf 65426915254343)) (node (lf 9445818464107210014928) (lf 11140382752) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 88255274414894044227608610) (lf 918841538044854318) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 117111747322053) (lf 8855401021365870575662) (lf 117111747322053) (lf 117111747322053)) (node (lf 8389402717) (lf 107761266884616) (lf 8389402717) (lf 8389402717)) (node (lf 1693418338862694456) (lf 127554355527716) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 7181033515) (lf 954875276826345539) (lf 7181033515) (lf 7181033515)) (node (lf 128107668971721) (lf 1008923970718318670) (lf 128107668971721) (lf 128107668971721)) (node (lf 15906709733) (lf 130851279847436) (lf 15906709733) (lf 15906709733)) (node (lf 3260709) (lf 129755660517446) (lf 3260709) (lf 3260709)))) (node (node (node (lf 7305658333200028598407) (lf 3195235) (lf 8560262136579375169606) (lf 7305658333200028598407)) (node (lf 31339772698647) (lf 105565330604086) (lf 31339772698647) (lf 31339772698647)) (node (lf 132506252353737) (lf 16845832248) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507057823917) (lf 8707836058382994440206) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 14161191059) (lf 1597518) (lf 14161191059) (lf 14161191059)) (node (lf 8389107757) (lf 7896107275837910876200) (lf 8389107757) (lf 8389107757)) (node (lf 135804116164807) (lf 76974940848136) (lf 135804116164807) (lf 135804116164807)) (node (lf 8389566579) (lf 972878680487821344) (lf 8389566579) (lf 8389566579))) (node (node (lf 30239724216359) (lf 954862087988478004) (lf 30239724216359) (lf 30239724216359)) (node (lf 98531217821732469624815622) (lf 8855401024664405458996) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1843297) (lf 1153022668803866632) (lf 1843297) (lf 1843297)) (node (lf 9445872513900345131228) (lf 101166210285606) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 130303739125925) (lf 138551552344142) (lf 130303739125925) (lf 130303739125925)) (node (lf 1679437) (lf 1130531058946473992) (lf 1679437) (lf 1679437)) (node (lf 7449927719) (lf 7969669057857863204878) (lf 7449927719) (lf 7449927719)) (node (lf 3522863) (lf 17181638744) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1335435) (lf 3293509) (lf 9076689898154307928120) (lf 1335435)) (node (lf 131404458746023) (lf 98967321215016) (lf 131404458746023) (lf 131404458746023)) (node (lf 130306155323533) (lf 1130522263658627092) (lf 130306155323533) (lf 130306155323533)) (node (lf 7047028777) (lf 8781388847497343172622) (lf 7047028777) (lf 7047028777))) (node (node (lf 5167751181) (lf 3506545) (lf 9076843033735778336848) (lf 5167751181)) (node (lf 9076653869361651925158) (lf 117661166649416) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 64327135043605) (lf 140754334187576) (lf 64327135043605) (lf 64327135043605)) (node (lf 7449731119) (lf 891795194289324054) (lf 7449731119) (lf 7449731119))) (node (node (lf 963870385950048390) (lf 864783498371137576) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 175926222979104) (lf 900814488709169196) (lf 175926222979104) (lf 175926222979104)) (node (lf 6510288969) (lf 747672307484590088) (lf 6510288969) (lf 6510288969)) (node (lf 2023543) (lf 1062963868517138464) (lf 2023543) (lf 2023543))) (node (node (lf 22542605918217) (lf 1135014320695902262) (lf 22542605918217) (lf 22542605918217)) (node (lf 48933166964745) (lf 9298113881832055013440) (lf 48933166964745) (lf 48933166964745)) (node (lf 876645) (lf 9076734907762302648328) (lf 876645) (lf 876645)) (node (lf 3219847) (lf 9002947947960004640806) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11074084997) (lf 3490127) (lf 9002902928456405270596) (lf 11074084997)) (node (lf 8929043885775664726162) (lf 112161729380396) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12322920481182758551622) (lf 137999715434528) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 15906726091) (lf 134149948997646) (lf 15906726091) (lf 15906726091))) (node (node (lf 5301985295) (lf 3383707) (lf 1153056760107286632) (lf 5301985295)) (node (lf 101717107974313) (lf 123159530176596) (lf 101717107974313) (lf 101717107974313)) (node (lf 134704738771093) (lf 1130538759688732742) (lf 134704738771093) (lf 134704738771093)) (node (lf 1657386792662138960) (lf 7969885235038023893014) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 794657) (lf 918841537910636588) (lf 794657) (lf 794657)) (node (lf 1663171) (lf 9298059828740921819182) (lf 1663171) (lf 1663171)) (node (lf 1810635) (lf 8707601867903835865096) (lf 1810635) (lf 1810635)) (node (lf 1112522164304265398) (lf 140753461166112) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 101716168319113) (lf 109956397858883) (lf 101716168319113) (lf 101716168319113)) (node (lf 119311039013063) (lf 1008918473160114252) (lf 119311039013063) (lf 119311039013063)) (node (lf 8929278100447367282850) (lf 7969633027961332547596) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3522833) (lf 17181376568) (lf 3522833) (lf 3522833)))) (node (node (node (lf 4764917767) (lf 3391835) (lf 1153049061109858372) (lf 4764917767)) (node (lf 101716973625493) (lf 131953073193006) (lf 101716973625493) (lf 101716973625493)) (node (lf 5436448841) (lf 140754334023716) (lf 5436448841) (lf 5436448841)) (node (lf 110016824881924623630630956) (lf 7674737325460087685134) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 5436088329) (lf 12214255651) (lf 5436088329) (lf 5436088329)) (node (lf 1564851) (lf 7379508369780556333096) (lf 1564851) (lf 1564851)) (node (lf 65426780905495) (lf 1130537662458789992) (lf 65426780905495) (lf 65426780905495)) (node (lf 1153054011731804368) (lf 140748628738080) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 99517413531813) (lf 1080959575597277230) (lf 99517413531813) (lf 99517413531813)) (node (lf 125908377247941) (lf 9298023803242437673012) (lf 125908377247941) (lf 125908377247941)) (node (lf 15101305045) (lf 127552476479496) (lf 15101305045) (lf 15101305045)) (node (lf 2056435) (lf 135250937036836) (lf 2056435) (lf 2056435))) (node (node (lf 11745452171) (lf 1080976068271767619) (lf 11745452171) (lf 11745452171)) (node (lf 8560262142083443769540) (lf 9298122900026426048596) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16443613413) (lf 7969885229540465754124) (lf 16443613413) (lf 16443613413)) (node (lf 3211559) (lf 17181491270) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9740205152082650513412) (lf 3178857) (lf 1153040265150922822) (lf 9740205152082650513412)) (node (lf 65424633159703) (lf 116560447045686) (lf 65424633159703) (lf 65424633159703)) (node (lf 131956429430984) (lf 16846094424) (lf 131956429430984) (lf 131956429430984)) (node (lf 139104127590605) (lf 9003056021156922195982) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10182981059645083369476) (lf 14362894422) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 16980123837) (lf 954855485617061928) (lf 16980123837) (lf 16980123837)) (node (lf 122609976533143) (lf 6124958618387998687240) (lf 122609976533143) (lf 122609976533143)) (node (lf 8389566517) (lf 891820483057057824) (lf 8389566517) (lf 8389566517))) (node (node (lf 88859811120685952352403462) (lf 1008905283517022260) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 127007083520135) (lf 7896107283534492270646) (lf 127007083520135) (lf 127007083520135)) (node (lf 1585320401323098144) (lf 8560172030501967134728) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 9335178535360133824700) (lf 118758396592166) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 130303739076749) (lf 1080980471888609364) (lf 130303739076749) (lf 130303739076749)) (node (lf 59929625468997) (lf 1130538755527983112) (lf 59929625468997) (lf 59929625468997)) (node (lf 16040927463) (lf 828740400520101902) (lf 16040927463) (lf 16040927463)) (node (lf 3408183) (lf 135255500439656) (lf 3408183) (lf 3408183)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3522875) (lf 17181802604) (lf 77978150488493595035746308)) (node (lf 1062952877763674252) (lf 1080981571400237142) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 100344827939109294114947084) (lf 140754333827084) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040911047) (lf 1044913185855111182) (lf 16040911047) (lf 16040911047))) (node (node (lf 900812293645844612) (lf 3195245) (lf 1153052359779008582) (lf 900812293645844612)) (node (lf 135802102669491) (lf 109964048269376) (lf 135802102669491) (lf 135802102669491)) (node (lf 16309199059) (lf 16846340214) (lf 16309199059) (lf 16309199059)) (node (lf 8855504637150434525356) (lf 1153052356020912142) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 14295408773) (lf 16107044931) (lf 14295408773) (lf 14295408773)) (node (lf 16980091053) (lf 8855446054063609479208) (lf 16980091053) (lf 16980091053)) (node (lf 9076770979996205891734) (lf 8559928836122088685576) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 139104664576181) (lf 1107993268392067104) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 100617059360903) (lf 900827140072210486) (lf 100617059360903) (lf 100617059360903)) (node (lf 8486466154191170060422) (lf 9298077847537477845046) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 141302345490641) (lf 7969885227341442498568) (lf 141302345490641) (lf 141302345490641)) (node (lf 141304224686305) (lf 17181229094) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 872488965) (lf 3260743) (lf 8781587028970692018232) (lf 872488965)) (node (lf 1071961176664260750) (lf 11274928168) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8117504253868195217548) (lf 137998775877654) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132506789388489) (lf 7969741115451901263886) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 13758472325) (lf 3449251) (lf 9076870055333542608976) (lf 13758472325)) (node (lf 1515577) (lf 116561923440716) (lf 1515577) (lf 1515577)) (node (lf 102762974726246480931749908) (lf 1130533261996294212) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1080995317913796782) (lf 90170020102166) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 12617678988) (lf 1008913530189774888) (lf 12617678988) (lf 12617678988)) (node (lf 1153027620231151800) (lf 8855401020266358947884) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 123709622493385) (lf 936823494652723208) (lf 123709622493385) (lf 123709622493385)) (node (lf 974903) (lf 1044953867785797664) (lf 974903) (lf 974903))) (node (node (lf 31338833158153) (lf 954870336271843392) (lf 31338833158153) (lf 31338833158153)) (node (lf 57730333745221) (lf 918844280381472840) (lf 57730333745221) (lf 57730333745221)) (node (lf 1876163) (lf 1153040260990173192) (lf 1876163) (lf 1876163)) (node (lf 3482023) (lf 8707908129171172032550) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11074183301) (lf 3293523) (lf 8707800059272789360708) (lf 11074183301)) (node (lf 64324987297813) (lf 131952938975276) (lf 64324987297813) (lf 64324987297813)) (node (lf 44535523156041) (lf 138002668584992) (lf 44535523156041) (lf 44535523156041)) (node (lf 9224444023324234301610) (lf 7969822180245194080270) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11678113926) (lf 3539327) (lf 11678113926) (lf 11678113926)) (node (lf 101717040857256) (lf 138552827412566) (lf 101717040857256) (lf 101717040857256)) (node (lf 8117540287063797563540) (lf 1130537660848177232) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 141303419363561) (lf 9076734915458884042774) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 352291) (lf 1135001675037114412) (lf 352291) (lf 352291)) (node (lf 55531042086981) (lf 954858784151945262) (lf 55531042086981) (lf 55531042086981)) (node (lf 1728715) (lf 7305658325498614562824) (lf 1728715) (lf 1728715)) (node (lf 7986815033) (lf 8560036937906308562980) (lf 7986815033) (lf 7986815033))) (node (node (lf 1044936279962468516) (lf 1080973869248479299) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 128106595147913) (lf 8855392030659290234956) (lf 128106595147913) (lf 128106595147913)) (node (lf 7047258149) (lf 90169349013516) (lf 7047258149) (lf 7047258149)) (node (lf 3408159) (lf 129755526299716) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13355786375) (lf 3375457) (lf 7969930297422576746566) (lf 13355786375)) (node (lf 6936804533563976614036) (lf 112162266251316) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6510223433) (lf 1130522264866586662) (lf 6510223433) (lf 6510223433)) (node (lf 132507057873101) (lf 8560226076996030562318) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1225023081257484296) (lf 13087801408) (lf 1225023081257484296) (lf 1225023081257484296)) (node (lf 2056363) (lf 8264961092519480180776) (lf 2056363) (lf 2056363)) (node (lf 119311441748119) (lf 140754334613612) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577896691) (lf 14496235552) (lf 16577896691) (lf 16577896691))) (node (node (lf 125906229502117) (lf 900818892459933748) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412670170696942895236) (lf 9298059832039456702516) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16980353237) (lf 17180983304) (lf 16980353237) (lf 16980353237)) (node (lf 1711436585662906428) (lf 7969885242734605287460) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 59926403915789) (lf 116553870327875) (lf 59926403915789) (lf 59926403915789)) (node (lf 8560262142083443753096) (lf 1130494775062216712) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15369543845) (lf 8707836057283482812428) (lf 15369543845) (lf 15369543845)) (node (lf 3375405) (lf 134154378182736) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1335429) (lf 3473729) (lf 17181884534) (lf 1335429)) (node (lf 1360112928808026126) (lf 1080987068958376032) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 114912724082829) (lf 140754333843470) (lf 114912724082829) (lf 114912724082829)) (node (lf 15503777959) (lf 1107963581577822222) (lf 15503777959) (lf 15503777959))) (node (node (lf 9597722763) (lf 3244399) (lf 8707836094666878156880) (lf 9597722763)) (node (lf 101717107859607) (lf 117660629778496) (lf 101717107859607) (lf 101717107859607)) (node (lf 16309182611) (lf 1130517868027969592) (lf 16309182611) (lf 16309182611)) (node (lf 1957999) (lf 9932374036) (lf 1957999) (lf 1957999))) (node (node (lf 5838921751) (lf 16913031292) (lf 5838921751) (lf 5838921751)) (node (lf 12819292335) (lf 783720898397323308) (lf 12819292335) (lf 12819292335)) (node (lf 53332287348821) (lf 8707529810309797806088) (lf 53332287348821) (lf 53332287348821)) (node (lf 139104664330421) (lf 1044943972181000224) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 6715398561535624495238) (lf 954863187500105782) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 48933166964805) (lf 8855401025763917086774) (lf 48933166964805) (lf 48933166964805)) (node (lf 141302345441489) (lf 9076689871766028861448) (lf 141302345441489) (lf 141302345441489)) (node (lf 141304157569248) (lf 7674728331454972461094) (lf 141304157569248) (lf 141304157569248)))) (node (node (node (lf 2483134469) (lf 3391821) (lf 8707836081472738623544) (lf 2483134469)) (node (lf 3691421747) (lf 131952670539816) (lf 3691421747) (lf 3691421747)) (node (lf 8707854109071898083468) (lf 1130511268676403222) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1080992019110461640) (lf 107761669537806) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1171471) (lf 3391869) (lf 8707908156658962727000) (lf 1171471)) (node (lf 4362543159) (lf 138552156323916) (lf 4362543159) (lf 4362543159)) (node (lf 119311307530389) (lf 140754334285892) (lf 119311307530389) (lf 119311307530389)) (node (lf 131407344877742) (lf 114359276273686) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 120958896734348) (lf 878297596391964716) (lf 120958896734348) (lf 120958896734348)) (node (lf 1597507) (lf 8264961095818015064110) (lf 1597507) (lf 1597507)) (node (lf 123159866671304) (lf 140746615422984) (lf 123159866671304) (lf 123159866671304)) (node (lf 135805995245751) (lf 1108004263508508704) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 10920940896786378440740) (lf 1080969471201927232) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 48933703852041) (lf 963880277192065096) (lf 48933703852041) (lf 48933703852041)) (node (lf 1892547) (lf 9003074032256896827400) (lf 1892547) (lf 1892547)) (node (lf 3178761) (lf 108863999754296) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1543577607) (lf 3473749) (lf 8560262135479863541828) (lf 1543577607)) (node (lf 101716973740197) (lf 105564793733166) (lf 101716973740197) (lf 101716973740197)) (node (lf 53331750412361) (lf 138005084799008) (lf 53331750412361) (lf 53331750412361)) (node (lf 68726792478765) (lf 1153022669206519822) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 5435940877) (lf 13087637548) (lf 5435940877) (lf 5435940877)) (node (lf 499755) (lf 7379472340983537303592) (lf 499755) (lf 499755)) (node (lf 9003002018649834291348) (lf 1130533263338471512) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 132507057856721) (lf 1153056754604359702) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1400995) (lf 900815593925050414) (lf 1400995) (lf 1400995)) (node (lf 97926681079912863791333380) (lf 1135002771931119662) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1810525) (lf 8707610875103090622472) (lf 1810525) (lf 1810525)) (node (lf 7852466233) (lf 108862657576996) (lf 7852466233) (lf 7852466233))) (node (node (lf 1044936279962452104) (lf 1135017070347386952) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 128107668906181) (lf 963886874261880910) (lf 128107668906181) (lf 128107668906181)) (node (lf 7852564549) (lf 114358605185036) (lf 7852564549) (lf 7852564549)) (node (lf 3178789) (lf 114362497499206) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11208417415) (lf 3514795) (lf 9002947965552190685254) (lf 11208417415)) (node (lf 9002857884217955877012) (lf 123157382692916) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123709085556937) (lf 1130537658029604902) (lf 123709085556937) (lf 123709085556937)) (node (lf 130307900154029) (lf 9076734911060837531662) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 5570224147) (lf 13691805772) (lf 5570224147) (lf 5570224147)) (node (lf 8389140541) (lf 7527172394363048755240) (lf 8389140541) (lf 8389140541)) (node (lf 135804250415303) (lf 1130538762775740532) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577880243) (lf 16375513120) (lf 16577880243) (lf 16577880243))) (node (node (lf 8412526037914533249156) (lf 98966985883700) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 98531217821735768226848834) (lf 1008905279020580916) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 2072797) (lf 7969822176946659196936) (lf 2072797) (lf 2072797)) (node (lf 141304224719037) (lf 1153040262869221412) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 11068532865973856059404) (lf 131948912164931) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 15772262603) (lf 1130512367248523272) (lf 15772262603) (lf 15772262603)) (node (lf 7047274535) (lf 82472901722126) (lf 7047274535) (lf 7047274535)) (node (lf 3359023) (lf 130856380121176) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1335431) (lf 3178821) (lf 8560172056890246201400) (lf 1335431)) (node (lf 96218744414351) (lf 1135039060579942512) (lf 96218744414351) (lf 96218744414351)) (node (lf 121510062301381) (lf 1130504671472320532) (lf 121510062301381) (lf 121510062301381)) (node (lf 7584161893) (lf 7305649321597894688782) (lf 7584161893) (lf 7584161893))) (node (node (lf 13624270987) (lf 3408241) (lf 1153040265822011472) (lf 13624270987)) (node (lf 135802505322663) (lf 112163608428616) (lf 135802505322663) (lf 135802505322663)) (node (lf 51133264076821) (lf 1130534360702631992) (lf 51133264076821) (lf 51133264076821)) (node (lf 62129856700463) (lf 8707800032884510294036) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 100065692762246) (lf 878297596123529256) (lf 100065692762246) (lf 100065692762246)) (node (lf 175926223011896) (lf 9297969755648862617644) (lf 175926223011896) (lf 175926223011896)) (node (lf 5973401673) (lf 8559964864919107715080) (lf 5973401673) (lf 5973401673)) (node (lf 1135041812513849524) (lf 140750776483872) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 8486322024707295297670) (lf 1080963973643788342) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729796874311) (lf 954868679756595264) (lf 57729796874311) (lf 57729796874311)) (node (lf 1153045214564942032) (lf 8707800026287440527368) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 141303352131776) (lf 7969930279830390702118) (lf 141303352131776) (lf 141303352131776)))) (node (node (node (lf 4630814725) (lf 3359055) (lf 7969885260326791331908) (lf 4630814725)) (node (lf 12282388627) (lf 100067101294636) (lf 12282388627) (lf 12282388627)) (node (lf 61028331806735) (lf 1130537656955863062) (lf 61028331806735) (lf 61028331806735)) (node (lf 1080992018976014504) (lf 127552879132686) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 647183) (lf 3506557) (lf 1153056759033544792) (lf 647183)) (node (lf 3825639465) (lf 16107044942) (lf 3825639465) (lf 3825639465)) (node (lf 121510599237781) (lf 1130533262130511942) (lf 121510599237781) (lf 121510599237781)) (node (lf 62129856913489) (lf 7674674279463350894614) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 19193397262) (lf 878301994438541356) (lf 19193397262) (lf 19193397262)) (node (lf 680003) (lf 8265006131814288850990) (lf 680003) (lf 680003)) (node (lf 190221686292554) (lf 7305649318299359805448) (lf 190221686292554) (lf 190221686292554)) (node (lf 135805928128694) (lf 1099008059235991584) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 101716168335497) (lf 918844280247222339) (lf 101716168335497) (lf 101716168335497)) (node (lf 119310502125765) (lf 9298239987019668127816) (lf 119310502125765) (lf 119310502125765)) (node (lf 1925283) (lf 1153055654153191432) (lf 1925283) (lf 1925283)) (node (lf 3326217) (lf 129754720993336) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2617368583) (lf 3211609) (lf 9076770969544670511172) (lf 2617368583)) (node (lf 103916265447589) (lf 116559910174766) (lf 103916265447589) (lf 103916265447589)) (node (lf 6510223439) (lf 1130504672546062372) (lf 6510223439) (lf 6510223439)) (node (lf 68726792429645) (lf 8560172033800502018062) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 2214699017) (lf 12080930868) (lf 2214699017) (lf 2214699017)) (node (lf 1548467) (lf 8264925063722461151272) (lf 1548467) (lf 1548467)) (node (lf 48934106488855) (lf 140754334449752) (lf 48934106488855) (lf 48934106488855)) (node (lf 1153054011731837160) (lf 882796790993436704) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 88255274378863047984037892) (lf 95668451000366) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 125907840344261) (lf 8855446057362144362542) (lf 125907840344261) (lf 125907840344261)) (node (lf 6241820749) (lf 108860778528776) (lf 6241820749) (lf 6241820749)) (node (lf 1693418338057388088) (lf 129753378816036) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 11745468587) (lf 954875284275494988) (lf 11745468587) (lf 11745468587)) (node (lf 119311039013001) (lf 1080981565829988430) (lf 119311039013001) (lf 119311039013001)) (node (lf 16443580645) (lf 134149814779916) (lf 16443580645) (lf 16443580645)) (node (lf 3309861) (lf 130855172161606) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1122313) (lf 3228003) (lf 8707836089169320017990) (lf 1122313)) (node (lf 65424767508519) (lf 109963377180726) (lf 65424767508519) (lf 65424767508519)) (node (lf 123159329734856) (lf 16845930564) (lf 123159329734856) (lf 123159329734856)) (node (lf 139104396091597) (lf 9002983963562884136974) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 14161207443) (lf 14227767363) (lf 14161207443) (lf 14161207443)) (node (lf 12953559221) (lf 8855337967672552390696) (lf 12953559221) (lf 12953559221)) (node (lf 118211661586583) (lf 8707493781512778776584) (lf 118211661586583) (lf 118211661586583)) (node (lf 7852679221) (lf 1044936275599491104) (lf 7852679221) (lf 7852679221))) (node (node (lf 88859811120685952419553314) (lf 954870335466537012) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 98531217821735768159698950) (lf 9298167918430513791028) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 53332287299617) (lf 7305793433487435923464) (lf 53332287299617) (lf 53332287299617)) (node (lf 9445872513900345131196) (lf 107763280150566) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 130303739125901) (lf 963886874261880899) (lf 130303739125901) (lf 130303739125901)) (node (lf 59928551710789) (lf 1130533257969762312) (lf 59928551710789) (lf 59928551710789)) (node (lf 7986798663) (lf 9076473702282449567758) (lf 7986798663) (lf 7986798663)) (node (lf 3375413) (lf 129757942218856) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1597579) (lf 3342661) (lf 1153030368606601272) (lf 1597579)) (node (lf 131403384938639) (lf 100066832859176) (lf 131403384938639) (lf 131403384938639)) (node (lf 130306960629957) (lf 1130531059751780372) (lf 130306960629957) (lf 130306960629957)) (node (lf 108807456308923179341512744) (lf 1153011674090078222) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 11610988683) (lf 3391859) (lf 1153049061915164752) (lf 11610988683)) (node (lf 9076653869361651925142) (lf 123158724870216) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 102762974726248130400632900) (lf 1130512371275055172) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 110620845065368920025317422) (lf 936831191234117654) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 117659959222406) (lf 900812289282998307) (lf 117659959222406) (lf 117659959222406)) (node (lf 141300197744825) (lf 8855337969871575646252) (lf 141300197744825) (lf 141300197744825)) (node (lf 12691792317210438565960) (lf 9127067656) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 974963) (lf 1071971067906097184) (lf 974963) (lf 974963))) (node (node (lf 57727112241189) (lf 918841539252813888) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729259986953) (lf 8265105220901695832128) (lf 57729259986953) (lf 57729259986953)) (node (lf 106994141370981130044981282) (lf 1153035862943596552) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293443) (lf 9076734924254977064998) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13221568645) (lf 3539279) (lf 9076689904751377694788) (lf 13221568645)) (node (lf 1482805) (lf 11543363628) (lf 1482805) (lf 1482805)) (node (lf 12322785372643846045710) (lf 137999849668640) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 15906726059) (lf 135249460641806) (lf 15906726059) (lf 15906726059))) (node (node (lf 95667109314694) (lf 3408255) (lf 1153052362329145452) (lf 95667109314694)) (node (lf 106115288719529) (lf 131955623329876) (lf 106115288719529) (lf 106115288719529)) (node (lf 134705007206597) (lf 140754334302278) (lf 134705007206597) (lf 134705007206597)) (node (lf 1657386792527921232) (lf 1153030366324899862) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 6510092321) (lf 94568939372588) (lf 6510092321) (lf 6510092321)) (node (lf 1728707) (lf 918829986730311726) (lf 1728707) (lf 1728707)) (node (lf 2056413) (lf 1153011673687425032) (lf 2056413) (lf 2056413)) (node (lf 7986913385) (lf 140753863868448) (lf 7986913385) (lf 7986913385))) (node (node (lf 128105521160357) (lf 109964249645128) (lf 128105521160357) (lf 128105521160357)) (node (lf 128107132035271) (lf 1080976068271784012) (lf 128107132035271) (lf 128107132035271)) (node (lf 1876069) (lf 8707502790911056789516) (lf 1876069) (lf 1876069)) (node (lf 3277077) (lf 108864805060676) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4765048839) (lf 3440987) (lf 1153051260133146692) (lf 4765048839)) (node (lf 134702591025317) (lf 138550143057966) (lf 134702591025317) (lf 134702591025317)) (node (lf 62128917192781) (lf 16845684774) (lf 62128917192781) (lf 62128917192781)) (node (lf 110016824881924623630434348) (lf 7969885230639977381902) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 1224996691770441736) (lf 12215148598) (lf 1224996691770441736) (lf 1224996691770441736)) (node (lf 1564843) (lf 810740297138339880) (lf 1564843) (lf 1564843)) (node (lf 12618104419557713788998) (lf 1130538761970434152) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 1153054011597586640) (lf 12348489760) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 95119098552453) (lf 1080971124630487086) (lf 95119098552453) (lf 95119098552453)) (node (lf 117111747289221) (lf 7527172400960118521908) (lf 117111747289221) (lf 117111747289221)) (node (lf 15101305037) (lf 129751499767816) (lf 15101305037) (lf 15101305037)) (node (lf 2056427) (lf 17181212708) (lf 2056427) (lf 2056427))) (node (node (lf 15772016811) (lf 1080976073842098252) (lf 15772016811) (lf 15772016811)) (node (lf 7969930299079227113608) (lf 9298167936022699835476) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15906676933) (lf 8707754992490189996044) (lf 15906676933) (lf 15906676933)) (node (lf 3260711) (lf 118761215164496) (lf 3260711) (lf 3260711)))) (node (node (node (lf 110512261111943) (lf 3211625) (lf 8707908146763358076998) (lf 110512261111943)) (node (lf 11437512781245968695334) (lf 117659958689846) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 5839167571) (lf 16846225512) (lf 5839167571) (lf 5839167571)) (node (lf 130307497500845) (lf 9076842997451894620174) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 12147925139) (lf 15033172035) (lf 12147925139) (lf 12147925139)) (node (lf 12685058221) (lf 1008898681950814248) (lf 12685058221) (lf 12685058221)) (node (lf 135804116066455) (lf 78074452492296) (lf 135804116066455) (lf 135804116066455)) (node (lf 7852564533) (lf 936856480001851424) (lf 7852564533) (lf 7852564533))) (node (node (lf 100617059377319) (lf 1080962874132160564) (lf 100617059377319) (lf 100617059377319)) (node (lf 127008023044231) (lf 8855337975369133785142) (lf 127008023044231) (lf 127008023044231)) (node (lf 1585320401323032608) (lf 8707745983091911983112) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 25636552814) (lf 127554489745446) (lf 25636552814) (lf 25636552814))) (node (node (lf 130304812884109) (lf 1135023665269669972) (lf 130304812884109) (lf 130304812884109)) (node (lf 59928551661581) (lf 140754333794312) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577798375) (lf 882783596853854222) (lf 16577798375) (lf 16577798375)) (node (lf 3424567) (lf 17181769832) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 1106053) (lf 3350935) (lf 135255903092846) (lf 1106053)) (node (lf 1062952877763625100) (lf 1135024762163740739) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 100344827939109294114897932) (lf 16845488142) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040911015) (lf 1062927584633028622) (lf 16040911015) (lf 16040911015))) (node (node (lf 900812293645844612) (lf 3244397) (lf 1153055658313941062) (lf 900812293645844612)) (node (lf 105015777091751) (lf 112163071557696) (lf 105015777091751) (lf 105015777091751)) (node (lf 14295916691) (lf 2097403) (lf 14295916691) (lf 14295916691)) (node (lf 9298240007368015970476) (lf 9076897040647423164430) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 14295670933) (lf 16107724912) (lf 14295670933) (lf 14295670933)) (node (lf 2072765) (lf 6641611587432091074604) (lf 2072765) (lf 2072765)) (node (lf 9076798002144061472918) (lf 8707502788712033533960) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 134706483601589) (lf 140750642249760) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 127005875364007) (lf 918841538581725238) (lf 127005875364007) (lf 127005875364007)) (node (lf 1035945575395639430) (lf 963870381587415094) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 123709890961617) (lf 8560181037701221892104) (lf 123709890961617) (lf 123709890961617)) (node (lf 141304224686273) (lf 7305739406784581795878) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 1409359877) (lf 3293511) (lf 9002947957855609290808) (lf 1409359877)) (node (lf 1071961176664227982) (lf 116559507521576) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8707800064226900869260) (lf 1130494776001740822) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132506789388457) (lf 8781397854696597929998) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 112711552835717) (lf 3187075) (lf 1153052360450097232) (lf 112711552835717)) (node (lf 35737953558581) (lf 117661435084876) (lf 35737953558581) (lf 35737953558581)) (node (lf 102762974726248130400518164) (lf 1130534361507938372) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1080995317913796782) (lf 7305658333195195957270) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 14765162636) (lf 1080956277062393896) (lf 14765162636) (lf 14765162636)) (node (lf 140750441922748) (lf 8264952088618760306734) (lf 140750441922748) (lf 140750441922748)) (node (lf 123159866687700) (lf 972852292208558088) (lf 123159866687700) (lf 123159866687700)) (node (lf 7986667575) (lf 1062968266563715104) (lf 7986667575) (lf 7986667575))) (node (node (lf 57728185999397) (lf 963877535526600768) (lf 57728185999397) (lf 57728185999397)) (node (lf 48933166948361) (lf 7822338331533634011208) (lf 48933166948361) (lf 48933166948361)) (node (lf 1876131) (lf 8707908112678497615880) (lf 1876131) (lf 1876131)) (node (lf 3514795) (lf 1153049059096592422) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221666949) (lf 3375445) (lf 8781587035567761784900) (lf 13221666949)) (node (lf 93091568025198314593337380) (lf 138550008840236) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 53331750412365) (lf 138004279394336) (lf 53331750412365) (lf 53331750412365)) (node (lf 1941613) (lf 8560117990604973473806) (lf 1941613) (lf 1941613))) (node (node (lf 95667109314694) (lf 11275624488) (lf 95667109314694) (lf 95667109314694)) (node (lf 105565532897448) (lf 131956428636256) (lf 105565532897448) (lf 105565532897448)) (node (lf 9003002018649834406036) (lf 1130538760359821392) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507192074449) (lf 1153035863883120662) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 417827) (lf 1135014320024813612) (lf 417827) (lf 417827)) (node (lf 46734412128261) (lf 963865983540903982) (lf 46734412128261) (lf 46734412128261)) (node (lf 2056403) (lf 7674593206973476683784) (lf 2056403) (lf 2056403)) (node (lf 7986683961) (lf 8707610890496253411364) (lf 7986683961) (lf 7986683961))) (node (node (lf 1044928033423917192) (lf 1080973874818842696) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 119311039013061) (lf 9298113888429124780108) (lf 119311039013061) (lf 119311039013061)) (node (lf 7852630117) (lf 101164465455116) (lf 7852630117) (lf 7852630117)) (node (lf 3473695) (lf 134153572876356) (lf 3473695) (lf 3473695)))) (node (node (node (lf 10134610055) (lf 3408225) (lf 8560226107782356140102) (lf 10134610055)) (node (lf 9002857885867424759972) (lf 12080234548) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 7583965257) (lf 1130531060959739942) (lf 7583965257) (lf 7583965257)) (node (lf 132507057873069) (lf 8707800029585975410702) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1225023081257467912) (lf 13422362691) (lf 1225023081257467912) (lf 1225023081257467912)) (node (lf 1126004373065187498) (lf 864783492666884136) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 122610110881991) (lf 1130537662861443182) (lf 122610110881991) (lf 122610110881991)) (node (lf 16443662547) (lf 15570108448) (lf 16443662547) (lf 16443662547))) (node (node (lf 6641602578041397330052) (lf 900827139937992756) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8412670172895966150788) (lf 918833285265195060) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1810645) (lf 7231952413996934955016) (lf 1810645) (lf 1810645)) (node (lf 1711436585126035516) (lf 8781541981979301953572) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 11068316684945203691532) (lf 117660831105102) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1663051) (lf 16845438984) (lf 1663051) (lf 1663051)) (node (lf 1892455) (lf 1153040261258608652) (lf 1892455) (lf 1892455)) (node (lf 3391789) (lf 135253889826896) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1597573) (lf 3506497) (lf 7305793459875714990136) (lf 1597573)) (node (lf 1360147563759878182) (lf 1135030262339436640) (lf 1360147563759878182) (lf 1360147563759878182)) (node (lf 130305886871749) (lf 1130493676355878932) (lf 130305886871749) (lf 130305886871749)) (node (lf 9076870068535266164902) (lf 140747018076174) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 11476770955) (lf 3285391) (lf 8781623070961850581072) (lf 11476770955)) (node (lf 135802102669479) (lf 123158187999296) (lf 135802102669479) (lf 135802102669479)) (node (lf 8929188018558074372242) (lf 1130522266074546232) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7584211047) (lf 90169885884436) (lf 7584211047) (lf 7584211047))) (node (node (lf 10256777044238822162438) (lf 774711505823563816) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 105565935550638) (lf 7895990184446622285868) (lf 105565935550638) (lf 105565935550638)) (node (lf 48934106603593) (lf 6124994647185017716744) (lf 48934106603593) (lf 48934106603593)) (node (lf 134705544077493) (lf 1062958370958917664) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 8486322024707362447522) (lf 954870335600754742) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 57729259987013) (lf 8855446061760190873654) (lf 57729259987013) (lf 57729259987013)) (node (lf 9445746397716005191888) (lf 1153030365385375752) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 141304157569216) (lf 1153029267886997542) (lf 141304157569216) (lf 141304157569216)))) (node (node (node (lf 4630618117) (lf 3457357) (lf 1153049060304551992) (lf 4630618117)) (node (lf 12282405043) (lf 138549740404776) (lf 12282405043) (lf 12282405043)) (node (lf 44535523139655) (lf 1130512368188047382) (lf 44535523139655) (lf 44535523139655)) (node (lf 1080992019110461608) (lf 108861181181966) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 3154239499) (lf 3416479) (lf 1153049062452035672) (lf 3154239499)) (node (lf 3825655849) (lf 14227767374) (lf 3825655849) (lf 3825655849)) (node (lf 134704470319301) (lf 1130517868967493702) (lf 134704470319301) (lf 134704470319301)) (node (lf 1974385) (lf 118757322850326) (lf 1974385) (lf 1974385))) (node (node (lf 2214780943) (lf 810742501865848876) (lf 2214780943) (lf 2214780943)) (node (lf 565315) (lf 7379562416274619760686) (lf 565315) (lf 565315)) (node (lf 761939) (lf 6125057697579801018376) (lf 761939) (lf 761939)) (node (lf 135805189939383) (lf 140751984590880) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 101716168335525) (lf 1080971125838446656) (lf 101716168335525) (lf 101716168335525)) (node (lf 57729796874249) (lf 1080973869248528456) (lf 57729796874249) (lf 57729796874249)) (node (lf 1892515) (lf 1153051256106614792) (lf 1892515) (lf 1892515)) (node (lf 3211529) (lf 114361557975096) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2617319431) (lf 3359063) (lf 8707836088069808390212) (lf 2617319431)) (node (lf 101716973740181) (lf 109962840309806) (lf 101716973740181) (lf 101716973740181)) (node (lf 62127843434569) (lf 138005219033120) (lf 62127843434569) (lf 62127843434569)) (node (lf 68727060930637) (lf 7305793436785970806798) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 2214715401) (lf 11677319203) (lf 2214715401) (lf 2214715401)) (node (lf 417835) (lf 7822194198753371848744) (lf 417835) (lf 417835)) (node (lf 1761367) (lf 1130534362850115672) (lf 1761367) (lf 1761367)) (node (lf 141303419347153) (lf 11006148640) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1466531) (lf 900827139535339566) (lf 1466531) (lf 1466531)) (node (lf 97926681115941660810297348) (lf 7896161322331974303790) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6510321749) (lf 1153012773199069192) (lf 6510321749) (lf 6510321749)) (node (lf 7047159865) (lf 114360215797796) (lf 7047159865) (lf 7047159865))) (node (node (lf 1400875) (lf 112155421147203) (lf 1400875) (lf 1400875)) (node (lf 119310502109321) (lf 1080980466318344270) (lf 119310502109321) (lf 119310502109321)) (node (lf 7852564517) (lf 118756651761676) (lf 7852564517) (lf 7852564517)) (node (lf 3195173) (lf 118760544075846) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13355901063) (lf 3539297) (lf 9076734941847163109446) (lf 13355901063)) (node (lf 9002857885867424645268) (lf 131953475846196) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 132505178579145) (lf 1130538757541249062) (lf 132505178579145) (lf 132505178579145)) (node (lf 139104396091621) (lf 1153035863346249742) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10134659219) (lf 1335374) (lf 10134659219) (lf 10134659219)) (node (lf 4094074925) (lf 900812289685913640) (lf 4094074925) (lf 4094074925)) (node (lf 119311441649815) (lf 140754334679156) (lf 119311441649815) (lf 119311441649815)) (node (lf 9224480056519836713138) (lf 16509747232) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 8412526040113556504708) (lf 98961281540148) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98530627489893313900199942) (lf 8265096207105371308084) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15101321431) (lf 8560117987306438590472) (lf 15101321431) (lf 15101321431)) (node (lf 141304224653533) (lf 8707908128071660404772) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 11068532865973856010252) (lf 131954482479182) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 13758980235) (lf 1130517864806744072) (lf 13758980235) (lf 13758980235)) (node (lf 7986864231) (lf 7305586271203111387150) (lf 7986864231) (lf 7986864231)) (node (lf 3457327) (lf 134154915053656) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1597575) (lf 3195205) (lf 1153029269094957112) (lf 1597575)) (node (lf 131403384971431) (lf 94569274638376) (lf 131403384971431) (lf 131403384971431)) (node (lf 130306155323589) (lf 1130511268542185492) (lf 130306155323589) (lf 130306155323589)) (node (lf 7584161865) (lf 7969732108252646506510) (lf 7584161865) (lf 7584161865))) (node (node (lf 909820592747806859) (lf 3457393) (lf 8707908152260916215888) (lf 909820592747806859)) (node (lf 135801968320663) (lf 13422411848) (lf 135801968320663) (lf 135801968320663)) (node (lf 64327403610181) (lf 1130537659237564472) (lf 64327403610181) (lf 64327403610181)) (node (lf 7449960527) (lf 1153035863748902932) (lf 7449960527) (lf 7449960527))) (node (node (lf 117657878806662) (lf 810740302842593320) (lf 117657878806662) (lf 117657878806662)) (node (lf 1441187618913452064) (lf 7379517379178834346028) (lf 1441187618913452064) (lf 1441187618913452064)) (node (lf 6510288981) (lf 8707538817509052563464) (lf 6510288981) (lf 6510288981)) (node (lf 1103514964915290292) (lf 972891874627551264) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1384489) (lf 1080971125167358006) (lf 1384489) (lf 1384489)) (node (lf 44535120453641) (lf 963875879145553984) (lf 44535120453641) (lf 44535120453641)) (node (lf 1153045214564909264) (lf 8781587002582412951560) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3187075) (lf 8707800042780114944038) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9463472261) (lf 3408207) (lf 8560181070686570725444) (lf 9463472261)) (node (lf 16308953267) (lf 105564659515436) (lf 16308953267) (lf 16308953267)) (node (lf 61028197556239) (lf 1130538756467507222) (lf 61028197556239) (lf 61028197556239)) (node (lf 7449976939) (lf 129751902421006) (lf 7449976939) (lf 7449976939))) (node (node (lf 5301985295) (lf 3539325) (lf 9003074085033454960744) (lf 5301985295)) (node (lf 4362543145) (lf 16912449614) (lf 4362543145) (lf 4362543145)) (node (lf 134704738771141) (lf 1130534361642156102) (lf 134704738771141) (lf 134704738771141)) (node (lf 62129722695761) (lf 7969876227838769135638) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 19193315342) (lf 864785697394393132) (lf 19193315342) (lf 19193315342)) (node (lf 1614019) (lf 900815588220796974) (lf 1614019) (lf 1614019)) (node (lf 1827037) (lf 7969732104954111623176) (lf 1827037) (lf 1827037)) (node (lf 1112522164304265398) (lf 140753326932000) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 128105521160359) (lf 918844288233209928) (lf 128105521160359) (lf 128105521160359)) (node (lf 128106595147973) (lf 954875276826361932) (lf 128106595147973) (lf 128106595147973)) (node (lf 1990851) (lf 1153056753664835592) (lf 1990851) (lf 1990851)) (node (lf 3375377) (lf 130854232637496) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4764852231) (lf 3277145) (lf 1153040265016705092) (lf 4764852231)) (node (lf 103916265447573) (lf 117659421818926) (lf 103916265447573) (lf 103916265447573)) (node (lf 7583965263) (lf 1130533259848810532) (lf 7583965263) (lf 7583965263)) (node (lf 68726792233005) (lf 8707745986390446866446) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 5435924489) (lf 12080144436) (lf 5435924489) (lf 5435924489)) (node (lf 1548459) (lf 6715425583125804515368) (lf 1548459) (lf 1548459)) (node (lf 65426915254295) (lf 1130533264412213352) (lf 65426915254295) (lf 65426915254295)) (node (lf 1085498367919587536) (lf 936839987327189024) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 88255274414891845003001860) (lf 107214061289518) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 112713432342661) (lf 7896026217641687826484) (lf 112713432342661) (lf 112713432342661)) (node (lf 8389369941) (lf 114358336749576) (lf 8389369941) (lf 8389369941)) (node (lf 1693417238545760312) (lf 130852890460196) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 11611234443) (lf 963882476215304259) (lf 11611234443) (lf 11611234443)) (node (lf 128107132035209) (lf 1080987063388209230) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638241477) (lf 17181016076) (lf 15638241477) (lf 15638241477)) (node (lf 3326245) (lf 134153707094086) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4899020805) (lf 3309923) (lf 8781623065464292442182) (lf 4899020805)) (node (lf 65424767508503) (lf 112162400469046) (lf 65424767508503) (lf 65424767508503)) (node (lf 131955422757064) (lf 16845946950) (lf 131955422757064) (lf 131955422757064)) (node (lf 139104396091565) (lf 9076770939857856561166) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 945853788350218387) (lf 14228676692) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 12953559213) (lf 9298059825442386935848) (lf 12953559213) (lf 12953559213)) (node (lf 135804116164759) (lf 639585916024897544) (lf 135804116164759) (lf 135804116164759)) (node (lf 68727329415253) (lf 1098979471933243424) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 88859811084653856798556166) (lf 963869287243235380) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 127008023060679) (lf 8265006136212335362102) (lf 127008023060679) (lf 127008023060679)) (node (lf 1585320401323098192) (lf 7674728314962298044424) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 9445872513900345000124) (lf 108862791794726) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 103915460010125) (lf 963886881576763476) (lf 103915460010125) (lf 103915460010125)) (node (lf 59928820162629) (lf 1130534357481406472) (lf 59928820162629) (lf 59928820162629)) (node (lf 7986798631) (lf 738668406630514702) (lf 7986798631) (lf 7986798631)) (node (lf 3391797) (lf 130857453863016) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1335443) (lf 3162439) (lf 7969930289725995352120) (lf 1335443)) (node (lf 855780147877691534) (lf 105564391079976) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 121509793800333) (lf 1130534358286712852) (lf 121509793800333) (lf 121509793800333)) (node (lf 132506789404873) (lf 91268994875406) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 13758472331) (lf 3252619) (lf 8781713142954398154832) (lf 13758472331)) (node (lf 9076626847213796245654) (lf 131954818023496) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 102762089264516544363790356) (lf 1130517868833275972) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507192090799) (lf 972859988789952534) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 963870385950048390) (lf 900827139132686376) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 141300197728441) (lf 954857684640317484) (lf 141300197728441) (lf 141300197728441)) (node (lf 123709622509781) (lf 828737101985218568) (lf 123709622509781) (lf 123709622509781)) (node (lf 7986896951) (lf 1098992666072973344) (lf 7986896951) (lf 7986896951))) (node (node (lf 31338833174537) (lf 105564055650368) (lf 31338833174537) (lf 31338833174537)) (node (lf 48933703852101) (lf 8855401031261475225664) (lf 48933703852101) (lf 48933703852101)) (node (lf 1892581) (lf 8560262102494514708488) (lf 1892581) (lf 1892581)) (node (lf 3350935) (lf 1153035864956862502) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000375941) (lf 3178833) (lf 1153030369411907652) (lf 10000375941)) (node (lf 31339638464533) (lf 116559775957036) (lf 31339638464533) (lf 31339638464533)) (node (lf 12322920481182758551566) (lf 2056224) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 16040943819) (lf 17181032462) (lf 16040943819) (lf 16040943819))) (node (node (lf 9597698182) (lf 3441023) (lf 1153056760509939822) (lf 9597698182)) (node (lf 106115288703145) (lf 138552693194836) (lf 106115288703145) (lf 106115288703145)) (node (lf 121510330671253) (lf 1130522267685158992) (lf 121510330671253) (lf 121510330671253)) (node (lf 132507192107241) (lf 7969930271034297679894) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 6510092321) (lf 94563235029036) (lf 6510092321) (lf 6510092321)) (node (lf 1613893) (lf 7822338317239982850094) (lf 1613893) (lf 1613893)) (node (lf 1827027) (lf 91268592222216) (lf 1827027) (lf 1827027)) (node (lf 7986913369) (lf 140753998102560) (lf 7986913369) (lf 7986913369))) (node (node (lf 128104447385737) (lf 954873077803057219) (lf 128104447385737) (lf 128104447385737)) (node (lf 114912455614601) (lf 1135019264605536332) (lf 114912455614601) (lf 114912455614601)) (node (lf 7315726437) (lf 9395503116) (lf 7315726437) (lf 7315726437)) (node (lf 3162391) (lf 114362363281476) (lf 3162391) (lf 3162391)))) (node (node (node (lf 9597689991) (lf 3473755) (lf 1153052359644790852) (lf 9597689991)) (node (lf 134702591025301) (lf 100067638165556) (lf 134702591025301) (lf 134702591025301)) (node (lf 6510223437) (lf 1130504672680280102) (lf 6510223437) (lf 6510223437)) (node (lf 110016824868412175078228012) (lf 8560181040999756775438) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 10035389081661311385608) (lf 13087719478) (lf 10035389081661311385608) (lf 10035389081661311385608)) (node (lf 2056383) (lf 7822230227550390878248) (lf 2056383) (lf 2056383)) (node (lf 12618104419557713690646) (lf 140754334580840) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 1990771) (lf 13153894432) (lf 1990771) (lf 1990771))) (node (node (lf 99517145063557) (lf 1135014320159031342) (lf 99517145063557) (lf 99517145063557)) (node (lf 8412670172896167502018) (lf 7822320306140008218676) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16980386013) (lf 130851011411976) (lf 16980386013) (lf 16980386013)) (node (lf 2072701) (lf 8560118002699601379364) (lf 2072701) (lf 2072701))) (node (node (lf 8633859947400709554314) (lf 1135019267223158860) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8560226109437932765320) (lf 8855446079352376918102) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906676901) (lf 1153030365653811212) (lf 15906676901) (lf 15906676901)) (node (lf 3309863) (lf 127557308317776) (lf 3309863) (lf 3309863)))) (node (node (node (lf 110512261111941) (lf 3228009) (lf 1153049061244076102) (lf 110512261111941)) (node (lf 11437512781245968695318) (lf 123157516910646) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 5704933395) (lf 16846258284) (lf 5704933395) (lf 5704933395)) (node (lf 139104127393965) (lf 1153049057485979662) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 14295408787) (lf 15033983072) (lf 14295408787) (lf 14295408787)) (node (lf 1548469) (lf 1080956277062484008) (lf 1548469) (lf 1548469)) (node (lf 9076798002144061571270) (lf 6789041405042750504968) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7852433461) (lf 972885277557686304) (lf 7852433461) (lf 7852433461))) (node (node (lf 96218610196615) (lf 1135006073083625524) (lf 96218610196615) (lf 96218610196615)) (node (lf 1035945575462789314) (lf 9298059833138968330294) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1585320401054597152) (lf 9002893888271801679880) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3129462) (lf 129753513033766) (lf 3129462) (lf 3129462))) (node (node (lf 846771849111306380) (lf 1135023662652096579) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 100344827939109294114947140) (lf 16845471756) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15638257863) (lf 891790796242812942) (lf 15638257863) (lf 15638257863)) (node (lf 3359035) (lf 130857722298476) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 1138821) (lf 3375425) (lf 17181818990) (lf 1138821)) (node (lf 1433647) (lf 1135024766928781398) (lf 1433647) (lf 1433647)) (node (lf 114912724082885) (lf 1130531059349127182) (lf 114912724082885) (lf 114912724082885)) (node (lf 16577781959) (lf 1071934784021987342) (lf 16577781959) (lf 16577781959))) (node (node (lf 109962438189190) (lf 3309933) (lf 1153056757825585222) (lf 109962438189190)) (node (lf 105015777091735) (lf 12885540928) (lf 105015777091735) (lf 105015777091735)) (node (lf 16309215443) (lf 1130511270958104632) (lf 16309215443) (lf 16309215443)) (node (lf 9298226494919463764140) (lf 1153055654555844622) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 954862087049461892) (lf 16912769148) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12953575607) (lf 6715398563727063498796) (lf 12953575607) (lf 12953575607)) (node (lf 9076798001593970114710) (lf 9076437670186895654920) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104664461525) (lf 936857579513495584) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 127005338427527) (lf 100066497511478) (lf 127005338427527) (lf 127005338427527)) (node (lf 1646665) (lf 1008906378532208694) (lf 1646665) (lf 1646665)) (node (lf 141302345474265) (lf 8707754990291166740488) (lf 141302345474265) (lf 141302345474265)) (node (lf 141304224555201) (lf 7674674288259443916838) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 2483101701) (lf 3342663) (lf 9076734934150581715000) (lf 2483101701)) (node (lf 8781505959233624260750) (lf 117659019165736) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8707854109071898132620) (lf 16845553686) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 128108474212521) (lf 1153012773601722382) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 13758734477) (lf 3219847) (lf 1153055658985029712) (lf 13758734477)) (node (lf 3825655861) (lf 123158993305676) (lf 3825655861) (lf 3825655861)) (node (lf 119311307530437) (lf 1130537660042870852) (lf 119311307530437) (lf 119311307530437)) (node (lf 131957436268718) (lf 101165136543766) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 14765490324) (lf 1134999476013858856) (lf 14765490324) (lf 14765490324)) (node (lf 140750441922744) (lf 819750794927980590) (lf 140750441922744) (lf 140750441922744)) (node (lf 119311374647496) (lf 1044909887320227848) (lf 119311374647496) (lf 119311374647496)) (node (lf 7986896983) (lf 1071975465952673824) (lf 7986896983) (lf 7986896983))) (node (node (lf 57727112224777) (lf 1008911880586788928) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729259970569) (lf 8855355999663247949896) (lf 57729259970569) (lf 57729259970569)) (node (lf 1925351) (lf 9076842994153359736840) (lf 1925351) (lf 1925351)) (node (lf 3547567) (lf 1153056755678101542) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221798021) (lf 3391829) (lf 9002947964452679057476) (lf 13221798021)) (node (lf 93091568025198314593337364) (lf 98967723868206) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 62127843434573) (lf 138004547862560) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129722712109) (lf 9002839848374808018958) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 1006739465) (lf 13087604776) (lf 1006739465) (lf 1006739465)) (node (lf 105565532881064) (lf 138553498501216) (lf 105565532881064) (lf 105565532881064)) (node (lf 9002984002601856041108) (lf 140754334384208) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 141303419363537) (lf 8707836062781040951318) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1351843) (lf 810743601377476654) (lf 1351843) (lf 1351843)) (node (lf 97926681115943860034904130) (lf 1008901980485697582) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 2056395) (lf 7969741112153366380552) (lf 2056395) (lf 2056395)) (node (lf 7852597337) (lf 101166076067876) (lf 7852597337) (lf 7852597337))) (node (node (lf 8560118005452542083208) (lf 1135017068199903304) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 128107132035269) (lf 8855401037858544992332) (lf 128107132035269) (lf 128107132035269)) (node (lf 7315693637) (lf 107761535320076) (lf 7315693637) (lf 7315693637)) (node (lf 3490079) (lf 135253084520516) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11208351879) (lf 3473761) (lf 8707800060372300988486) (lf 11208351879)) (node (lf 9002857885867424759956) (lf 116560312827956) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 7584096337) (lf 1130533259983028262) (lf 7584096337) (lf 7584096337)) (node (lf 139104127639757) (lf 8781587005880947834894) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1204243) (lf 13423370312) (lf 1204243) (lf 1204243)) (node (lf 4362575925) (lf 7822284270745919422504) (lf 4362575925) (lf 4362575925)) (node (lf 135804653084887) (lf 1130538762373087342) (lf 135804653084887) (lf 135804653084887)) (node (lf 16443662515) (lf 15838576672) (lf 16443662515) (lf 16443662515))) (node (node (lf 8412526040113757855906) (lf 918833290969448500) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1630279) (lf 7896125296833490157620) (lf 1630279) (lf 1630279)) (node (lf 16980353229) (lf 7305739390291907379208) (lf 16980353229) (lf 16980353229)) (node (lf 14020088509751603462204) (lf 1153030367264423972) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 11068532865973856059428) (lf 123156241842254) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 5302231115) (lf 1130504670667014152) (lf 5302231115) (lf 5302231115)) (node (lf 7449944167) (lf 1153049057351761932) (lf 7449944167) (lf 7449944167)) (node (lf 3440941) (lf 17181573200) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 1138823) (lf 3522881) (lf 7674728341350577111096) (lf 1138823)) (node (lf 1360147563759878158) (lf 1135039058432458864) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 112713566560397) (lf 1130494775867523092) (lf 112713566560397) (lf 112713566560397)) (node (lf 1908841) (lf 90169483231246) (lf 1908841) (lf 1908841))) (node (node (lf 13624254603) (lf 3342703) (lf 9002983999846767853648) (lf 13624254603)) (node (lf 135802102669463) (lf 131954281152576) (lf 135802102669463) (lf 135802102669463)) (node (lf 1744981) (lf 1130531062167699512) (lf 1744981) (lf 1744981)) (node (lf 7584211023) (lf 17181081620) (lf 7584211023) (lf 7584211023))) (node (node (lf 118209782145171) (lf 878296496611885096) (lf 118209782145171) (lf 118209782145171)) (node (lf 1581121) (lf 9297942734051098345516) (lf 1581121) (lf 1581121)) (node (lf 5973401685) (lf 7305586267904576503816) (lf 5973401685) (lf 5973401685)) (node (lf 1135041812513980628) (lf 1071965570347876384) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 8486285992611741450374) (lf 963877534855512118) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 40136939708425) (lf 900825483825446976) (lf 40136939708425) (lf 40136939708425)) (node (lf 1013431976714764496) (lf 7969930263337716285448) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 141304157438144) (lf 9002902911963730853926) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 2483200005) (lf 3490125) (lf 9003074058645175894072) (lf 2483200005)) (node (lf 12148170899) (lf 95669054717996) (lf 12148170899) (lf 12148170899)) (node (lf 61028331806791) (lf 1130531059885998102) (lf 61028331806791) (lf 61028331806791)) (node (lf 1049465172316979368) (lf 114358739402766) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 122887) (lf 3441021) (lf 9003074076237361938520) (lf 122887)) (node (lf 35737953542185) (lf 14362001486) (lf 35737953542185) (lf 35737953542185)) (node (lf 117112149942421) (lf 1130522267014070342) (lf 117112149942421) (lf 117112149942421)) (node (lf 62129856946281) (lf 135249997512726) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 157232310435854) (lf 878300894926897196) (lf 157232310435854) (lf 157232310435854)) (node (lf 581699) (lf 864786791201767470) (lf 581699) (lf 581699)) (node (lf 761931) (lf 90169080578056) (lf 761931) (lf 761931)) (node (lf 135805928259798) (lf 1099005860212703264) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 92919941079177) (lf 1135012667535679552) (lf 92919941079177) (lf 92919941079177)) (node (lf 57730333745161) (lf 1135017065582280776) (lf 57730333745161) (lf 57730333745161)) (node (lf 1990891) (lf 9076870015751124008968) (lf 1990891) (lf 1990891)) (node (lf 3260681) (lf 118759604551736) (lf 3260681) (lf 3260681)))) (node (node (node (lf 4764803079) (lf 3424599) (lf 8781623064364780814404) (lf 4764803079)) (node (lf 134702591025331) (lf 112161863598126) (lf 134702591025331) (lf 134702591025331)) (node (lf 5436465225) (lf 17181925408) (lf 5436465225) (lf 5436465225)) (node (lf 68727060930605) (lf 7674728318260832927758) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 5435940873) (lf 11678277678) (lf 5435940873) (lf 5435940873)) (node (lf 172627352502314) (lf 7379481348182792060968) (lf 172627352502314) (lf 172627352502314)) (node (lf 48934106587207) (lf 1130537661385048152) (lf 48934106587207) (lf 48934106587207)) (node (lf 141303419314385) (lf 140748494503968) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 29140078370853) (lf 918829992434565166) (lf 29140078370853) (lf 29140078370853)) (node (lf 97926681115943859833552900) (lf 9298113871936450363438) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 6510321741) (lf 101164197019656) (lf 6510321741) (lf 6510321741)) (node (lf 1693418338862825528) (lf 118758262374436) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 3154485291) (lf 112163272900684) (lf 3154485291) (lf 3154485291)) (node (lf 128106595131529) (lf 1135023662652096590) (lf 128106595131529) (lf 128106595131529)) (node (lf 6778560549) (lf 127552744914956) (lf 6778560549) (lf 6778560549)) (node (lf 3227941) (lf 127556637229126) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13356032135) (lf 3162467) (lf 1153035867104346182) (lf 13356032135)) (node (lf 1499191) (lf 138550545711156) (lf 1499191) (lf 1499191)) (node (lf 132506252353741) (lf 140754334040102) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507057823949) (lf 8560262105793049591822) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 12013707411) (lf 639043) (lf 12013707411) (lf 12013707411)) (node (lf 8389107765) (lf 7822320299542938452008) (lf 8389107765) (lf 8389107765)) (node (lf 135804250415255) (lf 140754334695542) (lf 135804250415255) (lf 135804250415255)) (node (lf 2007157) (lf 2097184) (lf 2007157) (lf 2007157))) (node (node (lf 1368103) (lf 107214463942708) (lf 1368103) (lf 1368103)) (node (lf 98531217785703672605851654) (lf 8265105214304626065460) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15034212566) (lf 9076626821371245559816) (lf 15034212566) (lf 15034212566)) (node (lf 141304224653501) (lf 1153049058962374692) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 95119232770189) (lf 138546787237955) (lf 95119232770189) (lf 95119232770189)) (node (lf 1053954476615417994) (lf 1130522262853320712) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7449927751) (lf 7674521152677973508110) (lf 7449927751) (lf 7449927751)) (node (lf 3506479) (lf 135254426697816) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1204363) (lf 3260741) (lf 7969885253729721565240) (lf 1204363)) (node (lf 105015105872015) (lf 95668786282536) (lf 105015105872015) (lf 105015105872015)) (node (lf 114912724033677) (lf 1130512368053829652) (lf 114912724033677) (lf 114912724033677)) (node (lf 7584161833) (lf 8560027918612425900046) (lf 7584161833) (lf 7584161833))) (node (node (lf 1155085) (lf 3482023) (lf 9003056057440805912656) (lf 1155085)) (node (lf 7010591510958326464662) (lf 116561655005256) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 48933972254741) (lf 1130538758749208632) (lf 48933972254741) (lf 48933972254741)) (node (lf 61030076637231) (lf 8707836061681529323540) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 117659959222418) (lf 878300894658461736) (lf 117659959222418) (lf 117659959222418)) (node (lf 175926223011872) (lf 8265006130714777223212) (lf 175926223011872) (lf 175926223011872)) (node (lf 5973385289) (lf 9076473698983914684424) (lf 5973385289) (lf 5973385289)) (node (lf 1135041811574325428) (lf 1044949469739221024) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 31338833174565) (lf 1135007172595253302) (lf 31338833174565) (lf 31338833174565)) (node (lf 57730333745223) (lf 1008911876090347584) (lf 57730333745223) (lf 57730333745223)) (node (lf 1153045214430691536) (lf 9002947931467330224136) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3195139) (lf 8781587019075087368230) (lf 3195139) (lf 3195139)))) (node (node (node (lf 10000343173) (lf 3457359) (lf 8707755023276515573828) (lf 10000343173)) (node (lf 16308920467) (lf 109962706092076) (lf 16308920467) (lf 16308920467)) (node (lf 61028197523471) (lf 140754333909014) (lf 61028197523471) (lf 61028197523471)) (node (lf 16040960235) (lf 130851414065166) (lf 16040960235) (lf 16040960235))) (node (node (lf 5301723147) (lf 3359103) (lf 1153051262549065832) (lf 5301723147)) (node (lf 106115288719541) (lf 117661971955796) (lf 106115288719541) (lf 106115288719541)) (node (lf 119311307415701) (lf 1130537660177088582) (lf 119311307415701) (lf 119311307415701)) (node (lf 1657386792662171728) (lf 7674737329858134196246) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 532513) (lf 900827139401121836) (lf 532513) (lf 532513)) (node (lf 1630403) (lf 8855337970971087274030) (lf 1630403) (lf 1630403)) (node (lf 1810643) (lf 8560027915313891016712) (lf 1810643) (lf 1810643)) (node (lf 135805122822326) (lf 1108016358136594464) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 128104447402121) (lf 109962102161480) (lf 128104447402121) (lf 128104447402121)) (node (lf 110514274869385) (lf 963882476215320652) (lf 110514274869385) (lf 110514274869385)) (node (lf 1990819) (lf 78074720927756) (lf 1990819) (lf 1990819)) (node (lf 3457297) (lf 135252279214136) (lf 3457297) (lf 3457297)))) (node (node (node (lf 2617434119) (lf 3359067) (lf 8707908145663846449220) (lf 2617434119)) (node (lf 134702859493557) (lf 123156980039726) (lf 134702859493557) (lf 134702859493557)) (node (lf 53331750395977) (lf 1130537657895387172) (lf 53331750395977) (lf 53331750395977)) (node (lf 110016824881924623630630988) (lf 1153029266276384782) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 5436088333) (lf 13087703092) (lf 5436088333) (lf 5436088333)) (node (lf 2056381) (lf 7084360464600666636328) (lf 2056381) (lf 2056381)) (node (lf 65426781003799) (lf 1130534363923857512) (lf 65426781003799) (lf 65426781003799)) (node (lf 1153054011731837136) (lf 972868784883023904) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 88255274414894044026257412) (lf 1008901984982138926) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 125908377215173) (lf 7822284277342989189172) (lf 125908377215173) (lf 125908377215173)) (node (lf 8389369933) (lf 118756383326216) (lf 8389369933) (lf 8389369933)) (node (lf 2072827) (lf 134151425392676) (lf 2072827) (lf 2072827))) (node (node (lf 15772000427) (lf 1080976071694614604) (lf 15772000427) (lf 15772000427)) (node (lf 128107668906121) (lf 1135039055815114830) (lf 128107668906121) (lf 128107668906121)) (node (lf 15638241445) (lf 7969876222341210996748) (lf 15638241445) (lf 15638241445)) (node (lf 3162407) (lf 135253218738246) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4899282953) (lf 3342691) (lf 9002983994349209714758) (lf 4899282953)) (node (lf 65424633258007) (lf 12214452278) (lf 65424633258007) (lf 65424633258007)) (node (lf 131956429430988) (lf 16846028880) (lf 131956429430988) (lf 131956429430988)) (node (lf 132507057627309) (lf 1153040261392826382) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1220629) (lf 14362001475) (lf 1220629) (lf 1220629)) (node (lf 1581245) (lf 7822338313941447966760) (lf 1581245) (lf 1581245)) (node (lf 135804653068487) (lf 6051171642093026263048) (lf 135804653068487) (lf 135804653068487)) (node (lf 8389566549) (lf 140749836845088) (lf 8389566549) (lf 8389566549))) (node (node (lf 88859811120682653817520134) (lf 963877534721294388) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 118210990497927) (lf 900819986267308086) (lf 118210990497927) (lf 118210990497927)) (node (lf 12986944727638820388896) (lf 7969876220142187741192) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 9445872513899808129212) (lf 114360350015526) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 130304812884133) (lf 1080980466318344259) (lf 130304812884133) (lf 130304812884133)) (node (lf 44535388872717) (lf 1130537656016338952) (lf 44535388872717) (lf 44535388872717)) (node (lf 6912794663) (lf 9529720846) (lf 6912794663) (lf 6912794663)) (node (lf 3424565) (lf 134155988795496) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1597587) (lf 3211591) (lf 8560226100085774745656) (lf 1597587)) (node (lf 1071961176664260774) (lf 109962437656616) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 130305886822541) (lf 1130537656821645332) (lf 130305886822541) (lf 130305886822541)) (node (lf 132506789404841) (lf 7231871352502177021966) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 112711552835723) (lf 3375481) (lf 9003074071839315427408) (lf 112711552835723)) (node (lf 9076653869361651826838) (lf 138551887888456) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 102762974726248130400632852) (lf 1130522266879852612) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192058031) (lf 1107967979624333334) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 12684796045) (lf 918826693899681832) (lf 12684796045) (lf 12684796045)) (node (lf 106115624304824) (lf 963864884029276204) (lf 106115624304824) (lf 106115624304824)) (node (lf 119311441764553) (lf 882780298318970888) (lf 119311441764553) (lf 119311441764553)) (node (lf 974951) (lf 1107999865461932064) (lf 974951) (lf 974951))) (node (node (lf 57728185999399) (lf 105558351306816) (lf 57728185999399) (lf 57728185999399)) (node (lf 57729796874309) (lf 8855446067257749012544) (lf 57729796874309) (lf 57729796874309)) (node (lf 1925349) (lf 8707836055084459556872) (lf 1925349) (lf 1925349)) (node (lf 3416479) (lf 8707836071577133973542) (lf 3416479) (lf 3416479)))) (node (node (node (lf 11074117765) (lf 3211601) (lf 7969930296323065118788) (lf 11074117765)) (node (lf 64325255864357) (lf 117659287601196) (lf 64325255864357) (lf 64325255864357)) (node (lf 12322920481182758518798) (lf 138001863180320) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 16040943787) (lf 7231952417295469838350) (lf 16040943787) (lf 16040943787))) (node (node (lf 95667109314694) (lf 3473791) (lf 95667109314694) (lf 95667109314694)) (node (lf 864792845495992488) (lf 123159664394326) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 134704470204565) (lf 1130531063778312272) (lf 134704470204565) (lf 134704470204565)) (node (lf 141303419363565) (lf 8560226081394077073430) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 303139) (lf 107213927071788) (lf 303139) (lf 303139)) (node (lf 46734412161093) (lf 8855355985369596788782) (lf 46734412161093) (lf 46734412161093)) (node (lf 1827019) (lf 6789149491433807593480) (lf 1827019) (lf 1827019)) (node (lf 7986913337) (lf 91270471270436) (lf 7986913337) (lf 7986913337))) (node (node (lf 128105521160329) (lf 963880282359513160) (lf 128105521160329) (lf 128105521160329)) (node (lf 128107668906183) (lf 7896161338824648720460) (lf 128107668906183) (lf 128107668906183)) (node (lf 7852597349) (lf 1062926485121400844) (lf 7852597349) (lf 7852597349)) (node (lf 3277079) (lf 118760409858116) (lf 3277079) (lf 3277079)))) (node (node (node (lf 10134560903) (lf 3490139) (lf 1153055658179723332) (lf 10134560903)) (node (lf 134702859460757) (lf 105565196386356) (lf 134702859460757) (lf 134702859460757)) (node (lf 7583965261) (lf 1130511269750145062) (lf 7583965261) (lf 7583965261)) (node (lf 110016824881924623227781164) (lf 9076689875064563744782) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 1225023080049508360) (lf 12886237248) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 1466539) (lf 7379517376979811090472) (lf 1466539) (lf 1466539)) (node (lf 119311441748167) (lf 1130534364192292972) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986913395) (lf 13288128544) (lf 7986913395) (lf 7986913395))) (node (node (lf 125906229469349) (lf 878307492533633076) (lf 125906229469349) (lf 125906229469349)) (node (lf 7822338331541218279556) (lf 8265042163909842763828) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1843421) (lf 134149546344456) (lf 1843421) (lf 1843421)) (node (lf 1711436585663037532) (lf 7969876235535350530084) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 1417261) (lf 1135019264605519939) (lf 1417261) (lf 1417261)) (node (lf 8560262138234951729288) (lf 1130484879457419272) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16443547845) (lf 8707800028486463782924) (lf 16443547845) (lf 16443547845)) (node (lf 3326247) (lf 129756331606096) (lf 3326247) (lf 3326247)))) (node (node (node (lf 92368171745412) (lf 3309929) (lf 8781713137456840015942) (lf 92368171745412)) (node (lf 101717107957927) (lf 131953610063926) (lf 101717107957927) (lf 101717107957927)) (node (lf 102158438002440724053245970) (lf 16846274670) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 9298240007368016167116) (lf 8781713106670514438158) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 117110136283283) (lf 16107044899) (lf 117110136283283) (lf 117110136283283)) (node (lf 16980091061) (lf 8855392010868080934952) (lf 16980091061) (lf 16980091061)) (node (lf 8191327264458147414166) (lf 7305550239107557474312) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 68727329169461) (lf 1044942872669356064) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 127005338443943) (lf 1135014320561684532) (lf 127005338443943) (lf 127005338443943)) (node (lf 963880284776317062) (lf 918834384776822838) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 123710025179345) (lf 1153029265873731592) (lf 123710025179345) (lf 123710025179345)) (node (lf 3129454) (lf 130853024677926) (lf 3129454) (lf 3129454))) (node (node (lf 1062952877763674276) (lf 1135023667417153620) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 100344237589254090412032012) (lf 1130517865075179532) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15638257831) (lf 936826793187606542) (lf 15638257831) (lf 15638257831)) (node (lf 3391803) (lf 134156257230956) (lf 3391803) (lf 3391803)))))))
set_option maxRecDepth 524288 in
private def p34740 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbdc19248918ab611ac211488585f20c92419c8b910651eee44687ba91032274442486f8dc61c3a427c55d05fe21363ab87768fdb229c40a47e58c1606423d1c7a3106d1f5e45687e48f5343bc43247a5909a22e445447958f42213a370c5690d530bdc094465d903221843e9461385ea4532308c815114e214a21fc56921890fa62b5865c84fb2054453887a83a311bc235858b08821e9413e81d08423185c7fa41d195e6156c1f487870d4e1aa434883f103a22ebc0588211218a2c62108c1cf0c9e43ea0e8c691016a1dfc45b88bb117e1ea43cf87a3112222a444d87ed106e1ae435b820f087e10f430b86110c260b2c0e8852f0a6208443b187471fd51aa659c8b3501661a3c86990c516110fa63c686a707e20fa45c781370d511976182812887d302cc347877f116e1ea444886b70d72184c3088617117e1e8c41b87ed11761e7c44d875d087e10f429883e904222cb409b911e84230cbc108820f0282016c16681cf0cba22043ca87d7103a21bc0bb83710b3609bc39184cd0dba1b84399874721612bce5d68b37016a1a643bf88b7117e1ea43d1880711521fb441b843d0a5e2bcc5c8820f059604dc18b4af38f0e2ecc5b18b6105e6434418f8af3056e2dec0b8821096c71be4177876284fb11bc2358a9d0ab611ac23787a522261e1c779827d05e60c7c86882b70c624314220812722a604a412e81050112106451b8b63175e2bb45d4864f0c2e1bdc85a4b638d1e2df45bb8af4938f0bdc18f427d84fa156c235846f0f4a444c3c382f7138d2b2e05990d2938f0c7c15d8631218a454c0948419146e271c3278ff30c2e2b2a4e3c9c716c62bd40b290ff8c2e053c7a84b7d8c9e434c0668d5a84fb444c17b87a5222609f4151831e96ef2df4391917095972bb457a8acb15b22c5634786f905de193c8af876084fb156c23591130f0e1e94103858b063e09f40ca82c284fb1104094841714c209f43918a7284fb431413e8b77162a2df4347911d0c9e1fce8b186b684fb049c07b90c5045609f45d78b190df20bbc32782470ec21fdc45188ae84fb08ac1f8911d22ce22dc45e86110c261ea43d087f30ff609f413d8057028205d43eb8795102643fc37c86fd0e8e27241a38fbea1ff049c07b824705da43fa8bcc7590dca15228bbc6010d4145d63be8247116e22e43f9517383a6087a8b7c5fb0c553bce88987870f4a11bc235858b1dc63bcc868916f1dca45cc775873d1dda17ec31585a10e961cc415d8edaa2e7174c38885a90c5545be3a387410e9a3bac7768edb0dc60aec388914f8b3a1cc2779c58b1dc6444c3c3846f08d6156c22086311dca1d3476d831d153a3b8c3188ee50e8e3bac8a7874d1db6049c12e916e8c6718cc3a387491de118ce779874b1e4518c6318859d0c6545c630b91669deb3bd4794874d1e5d45be3478ee31dd245ac8b687111dd61cf43a39166a2db16a42d786a0a2d716742cf86a0a2d3180439851678d1e44748b2c6b922c722dc45c8890a2c31adc44ac7a31129457e454915d8f5222dc3bf515b8efa452e86b88a8a23b1a3c3bd511585ea0c7a889c46b222611bc3c6846b0b16156c2209115223a431418281291636025c174831710161e8c3db914b01c14476220911ca2b30ba4865511da23a2a528abc2a122ab0b7c1135153814604a288ec68f0efe22dc88e8ee2a2a3052c0a682e4a22b44545c8514f975a2bb430b8ee50ba618ca8a6c1d30405432e34790caa29702cc5d6514987da15228a3c2d5043d45163ab83030cfa1de28a1c73d0e763c8a8a0c065017944fe8948314a27b1e8c3db80e0a27744a4189513982b20bec0fe513790121fd645687f4a26b0ce419d8548a267143c23d849ea1e343c435d512b85d6193c89551318c9e07aa897c22d225b074c17d82e4a2570ac437c83130ec244a68778808a1a70bc432788938d6e224444987a90f3e20cc45590d2a24f04a409282fd020d4496115827ca247174c31551218bbe0d8a88cc7cb21ab22943eb47a588de11ac86a87a52231447e347877f1e4e22dc88ec7a9100e224418c874d0d711e963d286a90616030c5bb911b8e460aac3e3c77d218e0c62354c0c10d4e030c59a80b10d22381a353c6a70b4e1aa23d2cbad016604cc3e387a511821dfc3be86990e462cdc1858b7aa23344645c88bad060e0c245bd80c1166e1a6405987231c0e382c30086a8a233445418480c101862cd488bc0b11bed44565c780c38166438a060c0c1001e030a86ac46f08d6110486a9113826e2a0a888c8c30626203e3d3880e8fe31e9c3f8510f8d1e1c8c3bd510d8f2a21bc2cd510b912e22fa86ac55b0f0e0c2486a90ff05e22a7a884c77f220f083c45f9105912e1fb286aca9d153e43543d488b722022cd4881c6910efd4406347877ea1ab224486a8b35218a1a4458c864f0d6d435634780b30efe435432790ffa18a28da87ec3090f1943ee35b90f9841e22443f5c8b90fd543de0768020a1eb120426250f38d6e1d94878c89321df22b445550ed80ba02f2875c31721d304cc873c80721cb22e43e050e38d1e43863bf90df8266437646090db90d61f1a86cc7b521af22e445b50d5916e22fc3d487a3115220dc869c7650a5e10f2868c2bd219f0bcc18f50cd85f607fa865c77f21930c5c863c8b71172201a862c0a721870c0409450c188a215ea85fc3eb0841) (ReplayFast.packedGroup 6 0xbd421f922702420f341e783c9013648d4919c07b238a48cc05d41938c12064a917c30d02420f341e783c900f601f421f922ea46b48b490c5233861244540d9821ea3ef47dc38792318dc63eba917c5950f120bd47f59227242e48645be922d15661a6452c4b7d86122df2916d22924573f8c7ee87471fb548a606886b31c6548667f080d11c6d0c3618083c9079a487c09083cf066a01ec03e8b910a6a15040949217087e0c348a892292432176c17281d30daa04dc915430d80fa01ec1e483cd0242487c5c885350252165c21f9227242e0f3c16d81ff0bb648a40a481c304420c3414491e4a4572a3c5428a4b0d22117c0588e669723157c2c74121866a01ec03e81210b66167c21f830106ca1594094812701362e42914c335231e10fc1808feb0136049c5c88364a31f0cd42ac855b06c9165e04d918e82430f341e4833500f601f4090922b0c0248b417a80890b2e06e415d81ff03fa1cc420f809b0b6e1b8c9148020a45b165490f522b87920f3409085952456165c90f522b87920f342ca921f07920f3c03d807d05ea022419281b9061207fc0fe841f0136489c915459785aa0b6c19245958b2e14d42ca480391860b3c40888028ff7228c3fd522b817e4792914c3350b42122c1b2856501fa1312913c3350bbe0d942b284bf024d489638891e4a4431c548f2518f8bc60cd421f8365231e1db62b2812682431db403d807d024210fc18081270252026c910918f03fd488e2ce86a2a31f0cd42f1918f01fa0d92910c301024e10fc19a81d503a603f41b2859d0d55487e09c8137151904863b68120a4371cc4397829509fd048603e83350aca10fc1b285e30b4a177c2ce85a10a6e0f341e783c900f60c040ff820505be07540e9812101ea486c90f828f0e61487e8e291e5a3ca034471c8e330e7638ea90dc1c303260a547d751f7857a1c5a7fcc0c91b951dbe24186ec8edb1afc2ed83cd079e0f2419a807b00fa093c21f83650cfe1db43b78ff9036606e435085ad23ee1e1c2c7853d0d4e13140e981fd242e087418581050581485e04580bca3ef1dbc3b686bf242e47dc90d51e5a3ca3f7290ec0d101ae36da90dc75703fa0b9490cc09b024e03bc0104ff9a2ee3ebe7d78ff883ab052c0ea8020a42f0c6c3c952158bf21a82909c27302ed4846184831ea41f081c352520d802616e2905c5f706df0cbc1b752098c061a82903c32f00b60dc2902c22d05c9480e0a486050b71480686a87aaa3ff03cc271848ca3fb06cc3028061031d47ee45387aca3f3435443c483da3b220f240ec81d114a1eaa45bc8b7117221128fbc1d30d4d47d600b80bca3e71cec64151f18e7633128f7c3ad07262faa8f6c1d3043947ae64a823d183d47a624d91e7915e21264518848a3cb3f8c39d8fe4a3c70cd41e691e180760d8a8efc73b1e39471e2dc87590dd21522127c5d90d7e1da433f824f083e471c34051dd879618aa455c5f90c591e7e455879f10ca15e2450c8af0ea21e863d088a0a3b70bac3b0434b865a0d2a1b5c32f06d54766452881ca3af3b34772819b1da147561398adea3a704fc0a951cf80be02028e6c0d301b2372a87ec21d0d4912a62fc862a849f473c35f85d90ed21a0433f87690d7e1e2c2c385810f1a0bd42ec824f0846151c353916d21fa44540e991cc849f0bd42ec841103e645e438787110952152416e831f049e434417287590e1e148c04391d1987a31dc06c8be4a39f1afc2ec87690d0219fc3c6878b05ea156c8e3858f03e61504353916d21fa44548e6c711049e0b928e5c32d0b820e7c1a551c9892e2ae28e3c78d05ea1a9c8b690fd222a074c388825b03f947160e980910175470e3858774a3830f9c2a783fea36b46d42bc51bf8ac20d4421151bd817204ca8ddc7070e0216e28dcc2f10caa1d928dbc57b236b0c5c202c86910d62032200c4010a5e1012879c5570c9a43ca8d9c5670eed4296228868f21490ca63ab87750eee1b8c2ec85b8864f051c01c85e104b606e40b5408986520b4419340878112001404351b1808a0d7a3ccc017002202f23cbc0030f321e5a8d7c08f081602a21c2c06d070946b62bd91ab8efe46a686b8862870b0cdc27d86070709469e27d91a09ff33fa47d887451ff13ebe8d38faf0e863fba8d3c74d0e823eda8d2c5d506b9468e0a4828b036a06428c0c337230112ee25c8524895b12b425d8548a3430a548c2519f8122084c05d519d8ba618b28cdc60723331b8c1478734a32f08d41725195845a0a628c9c045020d464617583169cf703b408c4e49a32239ec73a874d1c9146468c88e6f0e86390a8c8c7450e8239128c7c335028e011c010518d890215228c5c5db08360d928c4c1d303f930266048548a30f178c02383609033218440c47cd914e1f328c2c6e30e69460e2fe9170a30313b41dc8382a2ff03bc17247d589d61cd23cec79d0fa921564468854a2fb024c05e517b8a920b5c095437f866e0dfa8b8c337070143ee301860b043d3bce19b90fa8f4f1f242bd87a710d91f0677987c0a2bf1a2c111511f8876442e3d187c4906f442c41b51138c6e1a8287dc60b070143160a48192a16b03b408950b188d6163a7f5c55f21853bce45c88628207040c5c8c0fd00412e3e2d7871096fb074c1114b778ac2130a5b0c33707092cb63d4857a96130cdc305838495e7052430581929137)) (q (ReplayFast.packedGroup 6 0x1c3a8fdc1db05c920568fd8814a50300a48f0527f828217d413c8176a4fb1b8c3975279808a49e293dc1410bee05da8d1c5ff234549e61e58362a4ef0cbc0a085f702ee0dc413784cd0e6949d6412926702e949ce19785f309a20dc2938c4cd0e6549be00280150bbe12d41b1526d8f5601e2935c7ed103d49a625c825d020d499e43087dca4cb14fc21052638b5e1aaa274c4e909c61522930d1d910f1497e34085af0e1d478619685cb092a0d32282c337076e4782281c5030a7a1412779c06f1de549762408500a4b71b8c2ef85b8a4b3125c1a652578bbe12d48f15121866a4482925c279249549562f984d906e1494e43f80790f6321843d8525180be021214fc60700c60e0a14ec29d05b20a7a927c035246549362e9862ea4970504921524989da0e0a923c009000a044a922c0050229490e2f5805702ed0df619b837ca4830504074827102ee48fe086888d8fb61efe44687bea47b06fc91dc3d7010d09b6034838084d309b41698268a46f1df491ad0dd026148c62ac922f8ada163a3f2c06f0fc948ae2b284c4a44b13ac1be471788d61c5a90cc3c70baa18aa589c2eb05ce0ba4589411b806a01fc00780a8822f046c0088116855f0abc8f251f5828e00fc0b251e5856a297a6e8cdcf1b961acc6e847178ab2148c2c747138e2e16843894689802e027489346858d12167c34250d388d6156c21547e9912e1fa27fcc6f90dfa2e62737c12501da449a71ace35156611245544e3588be115455041218f1a1652048c09102420bdc90f4dcd8bc605b23b5c295051e070a257c4af0a911cde347831d88aa434a144c6e30e21048604883cd079e0f2403d859502421e1c18e82f31f5e0a241abc6e30bbe1c42144cdcd242e3fe2090c091079a0f3c1e4807b00fa048418282fd05120d5c918871085130a2439b43578abe177c1ab82890eee47d48934289a42e3732090c09102420f341e783c900f601f40d982890e6f1ddc2af8125017a005c89384bf1ff10a2616a82d1242e0874144922d060a0bf473785df0e221c5c2d485af06a21a1c35586d485131ab473785950ed61e32048c121079a0f3c1e4807b00fa1cdc71a81b301220a2435691e50bbe463c0949217024e489c25f825d083e1c548b69218a3cb1ab42ca8e6f242e04a42ae878c8513165419a828906a20d4c2ad8129242e48a49168127013a1e0c01080fb0e2e39be91580d11c7238cc3a38e308513157c09492270b1e02a490b85410ada02348f2873305070a2414182e4812338d415d82bd172216543c48787063614d42a0856d22a21ccc7379225017a005c04882e5043e45b411c52258e6608948b5916d244939be2ca87870182049c8f285df097e1c5a71ace35063e0c1c2af858f0ada1ccc7d74e358abe163c094856d242e049c8b48e6f245a38d420f92271b9948b609b8a8ea45304dc46f522186160a5a737c55f024e04a42ca83350f0637342ef9227097e1c5c04e870f01f616dc0104dcd9b9a0344723ce6f1c8d45a607681149cf316742cf86a29c8f390c72287471c8d39be737874d0e9239ca737ce6f0e9639e284bc13914ad2ee622a846708be2ee2847d08d21121abc8454dcd9b9a425c844874b203d054e09f802b03c6054a6e6cdcd211e1d2480e4dcd8e9a1d1c8124737879a0f3c1e4807d0e6e37340948569244e48aa6e6c1290ad237326e9c6e322d1373606b8dcd1b9e489c6e9521d81da041a7fcd22b01ae373c6e68dd38e8e374a3bbd21d1ff238ba39bc121079a0f3c1e4807b00fa1ddc39b4e35a442034471986b51c694886717812d1d55486690c92290ed91dde90f83070612462c91687770032051c2db81490b4a16b405481c30e620d4415e9220a45b0cd42b2841d06ca489c2d0859d0e6247928c5c08b01751dde09382dd066a462c054802106a20d4c20f80fb02da48b438b87150eee1b8c18d8faea45b0c2418391e50326070c18d86db24721a9c91a518b824e0c2418382dd05b2005c04e922723ca462c1ab810502da064c0e1831b0eea48bc2d386010d0e1b54916522fa3ca1cc42d786870d561b6c916d219245a48e28c5c33506ca041c2f182bd04c91cde09083cd076e0f3c1e4833500f601f439b85db083e0d9405492270aca022c0468127020a487c18f82bb231648ba919c08b01511cde39b8325243d1cde39b921ea3ef1d5c3c74737a1a20c7c15d8737231647dc0549227011648be39991e4a3ef0c7c15d90d106a20d4c20e8127020e03bc17287570e6648ca8c5d18b23ee48bc08381270a6e14ec27e915105ca1bac11c522f8902044c27f51f78a7a14d42a0812722a20b9485a82390dd6140a8c5c017091202a420e812701da03bc27f854105c91cde86883350296023401080a9061a0d4c20e87370f3248e43c291f702722ac45358ab901661bf471c4737824e03c4076830d05c60c7c15d90d10d5a1cdc3c5877922da1c5239bd18b0a061e6490c922d0dc61c52399c7330b521cda8c5d18b245d48ce8fb921723c948be53e8ab9157e042c2878eaca317119c3b6cfdf1fc21abc7ee45978cfa1e2a186c0fd0ed90486917830d05ea04841e783c9066a01ec03e843f244e462c2cb809b246e48cc91c86d50bb60d948f28565024e03f401085b7029216b439882bb038548e609c8ac4a31710fc19a8123025212f48c583650bc6081291bc07d061a) (q (ReplayFast.packedGroup 6 0x46128d0c609234118ee17281f30c764d129abc30706414d562bc93538ffe2192076c0ed23254d463598f54a69f076c2dc534d8e863d629a5c4bf06c94d262d3867ea68f18fc9a2c08d03b94d0e8b588aaa68317e42e886bd0c594cfe2b49320a67b0fd48e5533b8ba218b23b8c55d0ee14ad602b92b4a6733d6c7a9824f1ead4cde2ad8420a66b1594261533384de046207fc0ff01e9496e016925aa6631b8c97b532f8b960d32996cf4f09aa3d62995c2d105414ca62ea8360a64f14fc2c953258bf618ba991c1bf010d4c7698e8f4d01a23b32990c2f7024d4c7698e8f4ca63f1b0c315531da2a637d2593cb4502162c9a98dc5fb24f94c6611980f4a387470c7a353178ad2049298ac02d0bd2496c989d26b06e14c4629f858ea24312fc890530f80c60dfa986c3ed0129455e1859156a6170b7c150530384fa49da966d2770b8200c443d87ed06992a662888a98a54b17a41b752778b82186a93ad26724f5496e1fb91caa4b3176c1b04f658d8618c2709ce191c2610cc7b244a9a2d612a292ad16d25ed486e3c48088a3bb157c0924e19886210bc70c51c39ea2067c79f51c18c0a063a447c635111d0e0e3058382a2a7034470751318bfa0e0a875c05b24ed3bd6304921a917304ec8da48ad826e43aa451c5ef24e9093e31b824e913b0bc489846338c663bd244bc335260521de19a925a90eb016c9524873865e4952435c05b25990abe18782ae90d31d5c8e14861888a470242fc5d523b921762b4915282a304fc0a84157827e055a0aac13f02a90d1e196834686930cb41a4434f865a0d3a0bcc14102f10dc6197837082eb05040ba4173828205ca1b6c32f06d90dce197837290230e8c92c47c990221f223dcc8110f7120064358800907321ac434482f90d620e2402c86b105d1ece40287b288ff218423f400390c2000a412c861104920b644b882c8f6f225c3db47f791461fda3f0c8a30fc11ffe45687fe8f3722b43cd482b915a20aa421c8b91085210644e88408b3721dc2cd485b90ea166a42cc8730b3514ce42d853290af2174299484390ae14ca400c85f0a651ffe42c853288ff210c23f42cf90020b3a3cdc7ff059d000e3cd8002a4bf1da42ec925ea61316bc34053078c060df2918c51d246149ee02d927aa53b0e6494e426d866e09b26e6c1471b991dbe3ac876e82a717240a951ff867647fa905c05b241546ce3ab91b2a3630cd48d85115861244528d2c335234946060369180a33f019c8cf46ed8eb21bb20eec14b03b9063e0a4818e831b05240c643ef86720fba982c13b026105b60a3816c82d7051c0b54167828e059a0b4c14702d1062e0a4818a86bf0cd41af4365866a0d92321c75b0c851dd63ab87748ee71d5c3b947718eae1dc21c1c337070508e60a68238891b0cec2464165828e05923bcc7570ef10d8619a836086bb0cd41ae48a78c0e229a8d1c06b23452bce0378af2a30f0cd48c351458ace4512981c41706c14c0616f82db05314bfe10d86a6a33706cc971420589f6466a100c20105aa081297ec3b722e1490e0318b60911b015c0a092ab111a490a92cc03124b14a8e03191fd8c0645c214fc3c1066e13ac14f512f8bb64a8a10cc30b225d06460d98061029247f4302821504320642943c06103664a1a3efc8050fbd4ad60cf92b4a5f715a41f684268323064497cc27f05c94bde300872ea3f347e430d52f580760f3492852f380fe001c05f5261a4c2186a978c27509b22de2977c28d05894bb60a4828d0c120632344c5690d114a1e0a49286a44b181c91252e790ca211e4568846a4b30cb42e09258a30b0cbc9734b098c120a348c244bd80de2c22257c4bd095d4bae0a0820902e90d36196834c82ef05040bb52b5828217ac95a52cf85fe0b9293ac141259e082493a419380d6052414a8192a507176494152e382924b8a974c02500f14b9e2698370a5cb12dc29347e582920a343f252e385161f92970c06916c14b7e371928f8bbe4a3a943c609250d4b76304872ea5b71da433f4815902a01e294fc4f7253d4b663ef859b100a21da924c06d249112ae2558548914f0cdc03684fb070521c634d859b1112229c438524180ae490296bc56109894b562fe8381866e018c1c04883914e220a445c89d111548fe02780e904f2136491f927aa5a700dc042488f8d361f7c402888ea4f3175425b92788ffb22e43fe82cea51317f494452d181d2125c01880f8a59f17bc21b836ea59b09c493d52cb806e0202964c26f258f1b8c39852c5866e17f41e18380a58705243f244cb806e01fa263c4c70a6e132a956c05b25594b062e986c311550d8e19a8362a57f159409252bd8ba64aee2fd862ca5730b7c10e52b785aa0872452c5ff036e0f3c94847bd914a1ef295ac27102ed4a8e19a804125454ace1478116a563097425c8714a55f095412682e4a55b49cc933921283f707ec34052138282484a955c0e9021949262fe8337077e4922954c28105c94a9e10380bea54b0cbc13c925524f6499e9338824a547107c1b052a1883a103c2a452898baa4a2294fc4f10a914a760279272a5371da43c6529985220a4c1725297914e21c42cd529582920642949c5fd076a4a462ea862ea51f12fc12e8714a51b050402692138bea484a945c6370d054a261da862aa50f0a340c85285865a00a41a65279866a49e2941c6e30ed2) (ReplayFast.packedGroup 6 0x1f8e0e786910162520c10787eb0fc5528617c884ca93f0be43c38324a93b157c2c854998e525262a4dc0670315525e30b8ffaa8731e2c04453d985da053c159824891271a3c44947f1841e1fc421e4a938f0e1dd442685d927b21a0a3d0ca930f42525a9f6c78710992a7e2ab876490071c8c11588030ef929860be818305851e869f68a3714c21e8454f4a61a7ce025c17b855f05e2193c53088b10fd2520ca1c8a4c94c31d84a1186f9152e507c53054398612193c17888a91162435c3f4940b03da29cc18f90cf057629840a78a1e8f430be43c39415152a50e45269101039e02e488347518ea21e843be549982161e0486e8134a92f2a4c9f682f7146e2a743c49415152a293405c8699039e441c3c48a95282a509c526515f8156457aa4ac5dd02cd1fbe86d87eea9270c1c4e354058ab25012a48c14f03ce09161668244a91f05ec10f548d84560a9c122548b85ee0c8aa44c7850111521e2a685150ae952162f085dd0ef1520e0e781eaa903053c12247678caa155c3b3547f860a21328dcc55723711f9e3fb87e6a8fb0f9c201547b8ada164aa3cc68f059d51de0c192208ccb19c433285b8a8eb0c1c192547385760c7a45bc47b0a1e1c8424f88b70ef951c686b9458a86f0c0ca1b546fa1ae4402a36c22d04cd51ae29f8426a8d3176c1b1513ba2761d8a549c1371525513e11586ff289d519e189940da81a201a894d1290ec951962a18426a8c70f9c1fe4a9395262a0aa30c16f04f5513e177944ea86f1574a1b545f8c0a0632a2ec55f024d1d3e391877d0f421d3aa2dc1991ef550de3c19436a8b31c843be545791522d8aa2ac0b90269514e0fe94518bba05aaa27c2470fee22bc3b1544d8c2e1aeaa25d0f10ebd51260ac94470ed207faa23c15904c9511617a9414a887120427f544182e209ea5bcc7210e462de2a1fc3e7087950f60338020a8771a4416754398d221a3c59a53f78b424fdaa10c4750b292a4e54993ed82722a6a549d42105ea2a7421f855f152650e43c38a9f0aae1934a1d88a921ae1dfca05868b0d2229cc5268307222a074c10f82bb27da09fc50f82e50c2e31eaa1dcb630ebe298437b941f152d50e61928309149a02c40608e3ca8430bd409c8a9b087e1e245498325152a0c2418380b307ce1124526942114e550de33a884ca86b1c8ca0d940aa86715545b147f384ba1c4a167c7f30efd08361679105041950c617c9414a85f14442be50dfa1be1df2a16c60706f950ae05c8699087a20d441d87a30ffe1f2445f813509ae1e0241bc837087150863918699284150a61f39424a84f1a643bf54258efe20dc21e54238aaa1bdc3b15421887a20dc3c0541f820a049aa0ed14b0ec5506e3a887a18f4222f2a0cd14b2815505e40088c09093212424d541586120c92a09c0f72823157c99041e183c21e6aa07c7290ef9503686b940b8e461df2a04c53d0981501e200809727cd50162b6851d0b21456e391915b16c5500e2ff818c8fe31fc441d54018c0e0e02402c80511654ffe2f081668eab22bc3d08754a7fb0c1c44d53fb83fa075c33f53f9808a49629fbc5af0cfd433e18382b7219d4fd625c8712a7e7010c0b253f182121c6414d53ef82f608729f6c2bb0c614fae3d1843aa7d3175c0b353e78abe1aa29f2c55f02513a96036837e9a871edc3e24d0f9d4a343c02d80591a19343e7528d4300ae343a752c04b009a013c75253e3809a0e642fb881d80f220741b853e18bae4f7e01c8168a1ef019487b53dd8bee05d2967c7150e1e08b496744a39086211425153d1843602fa8fec45508be4f428f0c06923f9205640a91e0a65f126499753db8bc60f1444b51c180ce47029ecc5af0e294f5e3fe87e303d54f5601f8168a7a7201c18b53d186964f3e935920aa773178c9dc46c58d8a48629d5c04327554f362eb88aa8dcf1b9c11c53cb8bc6011c9b253c980d60a2c94a53c780861784130816aa78b2acc2228ac4a78701041af53c18bc6011c1b253bf805201e29dec0f109194eee2d7859f0e294b8e0d692e2a773011c1b153b789ca137c2a440f981f205529a2c20926894ed61d88896a76712dc8d852618bce1acc2179260a76317541e38896a243011489048978082225a9d7c403275b20b442b536783624d9a9d5c1bb0bae4ea612c816aa74708fc9d153a780da460a9d2c5cf06954e562fe9394a74717340aa53a187d6190a9cfc22d05351f462fe826c81f31f4407c539d8baa0f2c317539b84e22b7a9ccc1950c614e5e1e88630a72b0eec13653938c16063a0fac25303e94e46030807ea71f0184042538d87a6021a9c5c27114354e2618390d0a70f0bf4091538587ae11e2930d26106dd4e0e1a5827d0c354e0602b827102ed4dfe2f0816aa6fb08b4185829aa6f714d428053798b3a45c29bbc2fb22994dd62eb8168a6e70c24868537184b2048a9b7c559098614f42c7536d892e0d320fac1f502c94dae269839106e14c7e2fc931ea6d3173c8e9865d06994d9e2ff85d726cb4a540c7816b043205a29b1c5e302d54d8617a831f05b6080a9afc5e302d14d7602f807ea6b71f340aa52c580c64b123e8c7bb0fa14d6617e8569024d4d162f581a102e910ae02681a125d11096212853908554cce86a930324f6005c99953038bee016c86a92a7a54e05d28e0c21b238112ce981925a895712cc255518580b2)))) (q (q (ReplayFast.packedGroup 6 0x4fc409855e98a6e150c21455e7856a0c62af2c14d2b85457e3bf915f0265578e10c91f71909578629a946a8f231e4477755b385d656cc18b55bf814e56fa89ed13d0f89577e0608df6abbb08bc8964805a3722014abf54c582025312aedce2929363dc2aecc0b3172d462e8c5800524650a6e14d806b031d575e07d8101004157561558a7caba71584ac555d186a21092ae7c2b5145155fe2ab86552afd573600d80bcab9718dc0ff55c986a6490aae3c2df05aa4d3aae2c6f71e75282e1328267008605a2504ca09141616e2ae1c22f0041570617d912d22a208c42dc555780c2555aadfc569025556f607d8020ab77490c002803b16c20f82adcc21f2b5e088aadbcf171e9a066c76a55ad824e56b4094534fa2a24d3c17255b581662e1a9bac03f26e956ce40490ef2a9d56c603483deab5f019c94a55ad807a02a2ad5c1711da156a60598dfeab4f36f477080cb1bed47168e2918b2271569606a8dbcab4708c417255a1866a0cdc1ec559f816204ca705ce031c161d04700559d8b42167439a558785f6561aacdc0b101662d1aaccc065017d565e0208364ab2b15a479084190251564e2b4812908323b82ac8c4771dc1490e1f1924307b1563e030818a9793029c5e4558d88ee2ee47f3558b86a21082ac4c0b30265561e0ff958584960b92ac1c64f1dcd5606082812aaabf1594aaf557f813251f6224947caafb075c9d0557b8602029c10155798602029c8a6557785d646e4abac8b52ae7203c18b541f85fa507a878c64d08be43c454f55718a861082ab7c2fb020a029c0954a9f8c9a2a7aab6c2fd024d55ae17d81632ad3074c0ff55558d3a1a7c2dc51fd88ca47f2a9cc3092aa91b9e1c686e6aa3f17aca8f5501809a5402930c39324c112ce1cf84b2a62b0e4c98a4689800e1a22a63c5df298d17362e69538aa4b013ca9254db888a536a3b0c2b30ec1511e17d944688570ebc215536b80b24daa9a2c04d26894da60199368a6db00c49b64a998a322a6223fc33308fd4e9601993a4a7bb016c9ee5281874a4a02997c031265d559e02f91688ecf0bc43b3541f8aca507a8d0c4ef234107d601f81f4a44b0cdc912487380b221ca077c25101dd4d2e2ef934aa6bf011c9af53ed85f24fb2a5dc56b29754f860de93e0870701bc1c14dcd808e3732ab2c757060a1de433c86670a92121c2dc4245a1ca435c3be81310e32042428041e5848a0792ab1d187225e07f2ab0c12929d602a2aafc1270252022c081555d82f64882aadc55b08de1632aacc2e90621531e1ae8569298d555e02e822081c704cc6a180e2aaab451c19048858f0a2212aa9c5792aa346a43be53ef86164fbaa1ec21f0446022ca1e554f85d6508aaa6c677040537c62688df0aa9715a409455498cfa46ca20dc40d08361522373c0290b8217a403c87ad0f561fb48ec834d0a1e543a077c0ef0dcd4d2e022934aaa8f00cc2e7834caa8b33ec71981a11c39550e1cc83af1cb955067078e1d033233eaa9fc4eb0e6554f63b4953b8b161e2aa9cc24302a954de392927aaa6b1fb4a975533800a45c2a98d26f22e147e68fc81749147016c451520f8bee016c86a920ea3a700cc2e791d2a41b0054906417d82fa0872a84c3c72a1154be2e0834aaa5b0ec4a954b2d965a1d92a95c415230d54a601f9528aa3b1744a8e55298bba07e40b44b27841210dc59340f98b9a090c07c5527a232474aa92c38f06dd548e01a8082aa4313644f2551f8b7a068430d50e7a1ce0c529c9c06f2725202e3f4880aaa07176c01d83c92a055476364862caa3717fc31655198bfe54625c7cb8f0d014306860946f10c554660da862ca9c3010ca705517836218b2a8ac5af0d0d544e35f8601222554463019112a41f483c0ba550f809e0dc2a86c6372405542e19a833707bd54262ed9502aa0f0a3439855058bb60f14a81c41506c154060ce8078a9ff169c34354fd87a218aaa7dd11902a553e61fd83a706951b162fc86c4a557012c95554f78bfe063aa7ac4eb053553ce1db83b5038921a62b182ff10d153c6305806f279519be331866f0b7153be19d833709fd53b60a58149043953ae1f4803d295553a6236835507c5539e23686730ace120428f83512992130485f91baa9cb140c28384810a55538e240851f098553861308224a9bf076411154dd866a0ce421054db8a9e51f2a6cc7030e1216e2a6bd40b235215e2a68c1cf016a5342a6ac5a90b3a1c52a69c3e307b617f45b054d18d324422a67c139299b02cc22981330f8215f2070c57d01c21ee63dc886ca99701dc07254c98c3a0dd41ec54c78bbe44841b194c5814604aaa61c5430a7e1402a60c13303db1f042bc41e983da0b2c0f454bfa08236441c79064a5171b0494547a1826e1e82a5ec17b04411e863d08a82a40348040bb54bb860a1dd2a3fc56b28fd52ae2b594aa9edb0ba4a414f459a723db40d08f44844b17840b64221844a0b6c11054b98ce61082a58c1c929620702a5bc17b053952d60bd94b3a602087aa58c5d702d952be2239478a95b1c8423d83e70aa6505c3be54ab860a049aa48c30507d210648d9420f81721a6410747618df20bc43278761115e22c43fb87e9292152a6863877c97631be437e8bb0a7db15749f651078d32441c3c047e78dfa4f643f381e4a94f18240c654a58aa22d8aa51c48901e9224e05984551125) (ReplayFast.packedGroup 6 0x37dc0d98b8d819e346a154cb03058a0aa2581c65b2bb6596c5c68b02acb70c24442565985d207aab2bd21700d201741ee5655845a0084a6c86012c61594e3588fb4aca3088c10f8067242d2f56007800501512c0e5ea80b31605593e17f870b0ac61de2b26c5610852150c26455dbabb62b1a9d2c3872749576eaf690cf2bb657b2af5cab90a2e2a6aaedca7d02a2196c52082f10612507c55c95eb2bb50aa61548edaabab5754546564b8b5218b2b24d0b5024d484617992109b5f0dd41f04d079b5e10cc683564783b202749865641812e5902b22c8931561590e2188fd8ac8303dc095563f8d1602ac110563d8a3e12045bbc35116ed58ee3048734ac731c8cb1bc0b321bd58d60a58149043d58c60c1947700ca0882a76c0bd29d958be02e9216ac5b05fc11051fb8eb647eab14c2132441589e3478455059d5876240851f2c3315841a884c09597115456556178b4e1a02af5d0d72bd657d6345877eabd7439486b81332bd602ac3fe81cd044557ae3be82770261568e3ac95a2a31b15848c655e3800a02faaeec00700fd526ea4d94ba9b6f58746db80c7019e372a405c80b0fd553162b482fd2989057617e810102b9431e86387eb85d20c5a097d0e50fd604bc105810902de0a5aaded41f05fa15a442e86892b7a55b2aedc8a928454fc687290d727e11fc605a869908920f9c3f855d981ee52aa505c2650bba282aae7c2f1284556d64608780ab571c8ca23c0b121bd35266a180da9a7f159c33987789a5b05bc14c4b7580ba01fa440c3f527491f3e2b084208e13181c398417182e2576a34ec1a51ef5196669f8d2d034a35220c6c5450a76130a0a8c69d05f615ac0a887790cea0634a5d4151887e0544a23418d831a1e4a2ccc847093d054634e87090e162dd433a95f501420d945ba81590d3a19d4a3f86ad032a1d740ef823b1dce3b3476e85c902a21f3c44085990cb20fd431a8ee10d8e3ba2a4dc25d2955516e22f943aa8931e4c4264b758d3a2dd433a9447831a197a5bacb750d3a0beca1cc56b295609743bc54298e463bb25c3cb871ea2516c6ac4b87970e06840d38f3e95d3187436a4923889250a2154c2a912462ba29b8c05d00c20872896c45f2b212dd60c686d39db6573c54641f983f204aa0c6c2fb0d3a063415e831f057a0bec16c82db289202220c6c69d0eae1b4c0c68309225a0934a5542118eae561a0c6ca290da60adc5ba937128be06342ff821114ad4dc636982b72b56295a91bcd631f0606647ad51c585f6092cb164b879a5e066c69e4b7596ea221434e4b758da60c6c77746d3a22a1b4a595c5ab0b621a82581d0df0e462e1a491c2ad14f90846562869104211b4e3698923219e2caa569c719021248da491c69d0f231e143b9c67528fd1b4e34e937115a6567c86d88c11606248449182fb0f0a19d48d983210ee6528416d87030e1214e439187810d161b5c36986430b721874239469d8f221a748e2830906162dd439195d921bd4d2e39090dea38b57b434e8307238a0af4a4d869d060e471452b82bd2c514716a1c869d060e577457982db05b20bec0ef95b5032a0564a2381ff04c619dc2ec934b01121b2436681cb00c2471486285a92b361c3c7018dfd1bea37fc6fd848f07264da2aeec69d05b60beca1c95b502b207fcadcc1c30d920222adac69d060e29f4b0c95eb26e30ab476d51c580ba471234ec7910d3a2a325dcc68f1e711a76b1796310292585c0e982fb2c4e1a742d586052b6a50f49b881fc8d3b58bcb0b81d32bc60adc15e9631029256bc94a95b9002a1a7423b95a717723b82adac0fb2bba438e29d956c971b030c5584b87971a2e1cada90e2ac670e346c05631ac5e585c8b982fb064a1e2c0e986bf187a561ab17d1152c2d58ae1168296ac2f585cb1595ed057a0adca4dd49b222e295ab15ceef2c561e3a201c45f080558b60f882e4ac57585c15e82b714ae58a651495abab5629f2b13c2fb02020284091562580fe588401b8122ac473b446fb82091dd1588601a807e9b6f33ec6db80d51c5d587e5f28c71035231eab0eccfb19e2032c6aa561b8c3e16e2b0cc72321bd585e3c882fb063e2a32ab7c0350101340e2b2956e99ef33dc67e81a51a0558562fd8730ac1f185435c4b2bac1e2caab09c48d0a91584686d88c10ef948d6a07810b2469583e5c08b8c96072b4c5c08b02ac1b1a645ea52f380ba4bcab05c05f023157fe0e9821d22e602ac34590e0abb70ab4aed55c180c24a5234ed1390d3a1a7caaa87592b812e06348959f21ba1dfa3c8c30f17021e42af1c2fb2b7e029c12c81fc97032e04563556ba48e4d7289cc6712ad52e06b0581d305f6578c0ac81ff0c8a44e405395ff05d6575418a88071012435c87787650aae1df43918b80abc7573cb0595e3058a3b6ab05cac714ae58261759607862e58164039603a1ca567aac0c5652b015806a538af3031601ac28155ff8616074c17d8159057205ec0ff91730d7a070a154ca7d055228a2afec2eb0ec557ee8fb8c4eabbf1a9c774465f8f263bba32dd59b2bbd166632f85990cb557e63008738abef1c643458780abeb056410055f385561c8ca54d4a9062957c633b820097931154af74bb997722f242248bd4abdf56247b6c0b32279202e4058f6c82bb057413151b38ce646caaf6c78f1ddd57ae0588ad28d77185435d53f18efa)) (q (ReplayFast.packedGroup 6 0x18bab8dc60b0b715c665ea8128ae2715aca5582612e253d7620f8f5c95ef153c2a68af6ae2f3f041c78fce83f30bec12c81f8adef5bd46bb96f71b395c566ac8d51071a354a117c22f09915c4e17f8778aaa355442bd571185b20b44132570f880a0c62b86c017001202a2b7cc1472df15c2e2b58778ae13068462d558185fa5602b83cee5034e3b3207fc48501fd5c1668d8ee503423b423b7c2310edd5c0e1d3903eae0319d4b2756ff867616d42d5873109f95bf6aeb8126adf701041b156f5adea412c1c79070adf3052c0ff56f7871a360ab7ac39b074e40ca59ec54f0a9a2cf2b79c5510a9a27fab78c5dd0d0d5bbe305866eaddb15ac1f4808b2ac15bae6aa819d1eed5ba62e985d704c95b9e2ea8362a8730bfca1c4b998aa215345cc55a5860e0c2457949d38a9e15344e9554985fe53643bc51cdab4a55248e680d719e15b967a78f790332355ab71c567084154562d09514adc30bf4af2826704ca051caeb56df8ad21082acbc1472b2d08be8c3826881ff08bc07f56dd8b4a16cc34356db8bba4f7aa7fc59d29fd1dbe382876eab2f05240e05585a0c642241cd8d8e9f13176c1ae4f5d8bb6565a7a1c03704d53d06031803901052e366fb8b8d1dc107b60f681309a6f144428a8ab684a7094cac24d3194360aac50e46599a6e3d04698819b034e19627a0cd370352067c32c4d319a6206847a04d379a6e3d0c0cb81a30cb13d0e7c481991ad934de7ae8f43033a34dab6cc519143d5b5e2ef870eadab179c30d55a59dc2569468d4f7badaa3dc47bd81a91a795b56b6a8d59033e353ab6ac1a1033a3ec2b69c5a909195b460cb8eccab870bf48a895c305c95b3e2d4859d0e1d55d617595752bf95b36aa782eb227d5b2e28a8a24ad9315ec3e08132978b15442a7854d17895b1e2b8921ead8b145454456c3821604d2888d11128b15b062da85a30e2952569af949523ea1092b5fc56323761dd2b5ec48104895aee8a58764ad5b08acb5656b9a3ea4fcc0914bdb85ca09fc10e4b738bc21c425b6cb6d17b62dca5b6c6f916d95a9e73b8e4b0e963a1a67bd69919ee16e2b22c0650229578e6e6816d0bba1082aeec6b51fcd563600e8118aa9347346aa53d780ba577405e52399b7a346c0638df6a41b001caf14e45800e001405e4e178cb6582a708c03900fd33de906801b01752e8667b81a91c2d2e7e7088e45034e33da58bc0b52d4d0b3e777921f24720b3c58b9549288a51fc3228a5728b62a9a58bc2cf05f250541f4809728fe1914044949b05f2295c5208a6b162e51d453e4b17839e08ac17693d6859f0b3c7778b17026e2e8258bcb172b1a2e7a58bceef059e2e7c09b8b16ab1b10fcac64b17962e2e5c3279626973f0b3c7778137173d0b3e5639645288a0b3c91c50f9859643e2167ca570d2210fc553845f0c9a0b3ab5bc64d28b5591691c8a41158e193c1789644a47348e477755bf860256fab5ac26f02f15ace0d08f82ac9b442c21e55db8616576a9ffd3ff292a47d46e693f32c992db637b8b6ca5b3053c766424785ce091a588c2e705d22c420b9c14125b205cab58c2eb0ec948ce1f494eb2ac248cca6f56afa58e1b8c77b51c78c0e471ab56c1cf05da1e6ab55c6772af55aa61e992caad4f1a6421e52638b52498aa30c2ed28c15a960038017020d5a8e2b78548acf352aca758106aabb02acb3c4d2d861605ecaae8ad3053108a63e187c50f3644141148d2d041555261819548ad4306b40fe54ed8032004ca76569f86060b92b4ec5df0e29586e312961aad37177433f56998032004c05d5697802e004405f569589061cd25edc6fd17b55a4e181867d05524512b48c17b061657fab47c17b2d1b0c2c8b9448b89161bb2b45cd631baa03547f35689a1361d24853515fa1ca435c8af568785ce59a2b42c6a71c6d51ce1839472ad0714bca12568185de2a7ab06c1470292070a21ec3e7089210f20adc15b014a08025a9d60d16a659fe3478b46ac1b1a44b06567d85ea0c92b3dd471100d51863919460acc7070cb3181c8acf3042438c868b22ad5186153822b0efa437c40188bd015607343fd9461043959de1849472aceb06148ab5673860e0aec19046fb89a604c2379c6f30df6166ab38c5fd0b7159be37194d50e6159b60bd9156acd70c2c0bd82bb2cd6436c460877d0efe1c6434594b2acd70aec0998131015604249f782df2ab959a61588314accf0aec0445665843e0b5418f5663807208925c7c5d9171d59762ee965cacc3074c8a681ff007e175c0b5565f834e3ec2b2ec03902d5576e87290d727e20b7c8af55d5a2965162ae8c46d2ba1385e0d18e16ab5f17fcad74ef78b3a1c423b5c04726c51b4e2e987108cb70024008807e8553080c0ff8151807e4dfa07dc1510cb6576c3ab82ff055208b4185856b29560b940ec956101f60a8c15b825d1a7e3bda07dc1512bb60bfc2b5865b05520c2c116875705ca0764ab094ab01f647ec8a894eb0da655740bd90cf053257543b596559a7e1e4a3b5c30b045a05ec14c955d29c21e4c3b4876b2caa1b3ca6e55d5a95603eca75856b05fe52eca7088fd065200842fd805f038d1b4e15490cf0da52c0e19d833509810aa6aed83e91606576caea82a91def1e4ca4d8ef685532c0caea95db0552196c0a894eb295615ac17f8edb293609743bc8d3f0d7e1b3491982211dc2) (q (ReplayFast.packedGroup 6 0x722139d79318e2305c16b82dd05c209cc30f85fb0c420a643ee96150642260a539c72119dd260e53982ab15051f760a385d72ce25d949dc8c7507320e54b0a804705c60b5c1708cd3198e49e425a95092762099c1018dcc84e7051c2eb96712f2631c45bd8c170eb61d64bb585b918ea1f741c7950f19060b8416e8299032a09ccbca86290e46260abcad61518dd09ce139872124e9543e3ee838f032a1d6416b82dd0eae1cbc39884cd04de49d44738629256a31ba93ad275240d1f760ca875918be17dc3ee8ca90e5e1cc426684ef04de30b493d92672a1d1f7662f85f7032a4a343ee8825009e1c8465583712c2a0e543678c9caf27305c5f2579189de1cbabc5c6cf17f559c63ad8759066e59c2bbfc75b0a8e150429d8ca919360cdc8e3577b8bc61d643ab92f0aee71d245fb57558e862fe2b67c7570e765d0c64a84b52d9d53e63ab953b2e852cde3478b368047008c2de94f8a77f1cfc3a28cd919924bc625a870ea4831d6c9044d0f874e4efa61ac04d066e1d6c3ac81472ed616e42f08c352f261ce427587590a8215143988500986b30d43ac8cdb1942336439c802900f213ac3d68cc90fda4a0261ac759186a336c6508739074a13ac6644c358eb20ebc1d38ca90faa327a60ec39b074e326a5bdc2e105ba0a5c60b81950a8215140e48c2b186a179430f86210bf217f42838b7b2c2a33ba5bdcd0f05c60b7410f82e1052e31c463a8c1d2eca2dec9788c2496f709cc43a8b7b16521a446184c1d85c60b7410f8c1d184a31a413a84d916521a445c54c1da4261f744128c1d184d2ca63908b28983b09cc26c9755171649043a2868f183a49e46665765ac2a32ec648ccab071e2fea61ac14705c20b7414b8c170392175c615875b0eb25dac2dc81c90a82151419b850705c20b7414b8c91186a5d94bb98bf919720e3c6545773931e09cc13c8c28aecb2f8c630838f18bd324619b82e105ba0a5c0ca83870c523244b0a8c6f0a82151419b850719de09cc4c7c721131d585616b82dd0eae4ad618f878c992331746148c8910ea325a61ac5410a8a0cdc28382e105ba0a5c4c189c10e52325c6368271186930b66168bef195e0e3c64f4c2d985a2fa41cc8c9a985b0e2c1d28bea98571d64b0a4c17832a06bc0dc92b5070e5dccbbd977f2802305c17082dd052e15042a284ff0e65305e1c3803905ae0b8414f8c170bc64ee492b84b704ce05b46159791191130ae14f8c17096e495cbb282e105ba0a5c1c382e305ae0e4c39984cd1856324464586452ef130ae3a48c6b183e49046194c17aeca0b8416e8297182e0e346158c5f190e1d643ab87490e621ccc653859d099a1c3c92084b91829305ebb282e105ba0a5c3ac8757191231846168733099a490460b87490e6232dc2ce978789721c3abbfd773256a06e4bc3977f2f2a5e5cbc5874319115e2e1c6978aaf2f32e41c68ca8af2b495cbb0d761192e5e4e3a48ceaaec31d0cbb057918e9232dabc7ccc52f1b1d0c645578b99525e263a18c86af0f4ad403182d70a760e1c9658126af0b32643a18ceeaf0713b47525503aec6540abbdd77b25695e06bc08393073e326abc0ccad071a3272bbfcc75072e540ea818c8caefb1d34657577b870e00e48e75779912e080abb9c1bd18f54ad60de8c7b2ee606e40d7819525695dde3d08c3aaeeb322402d8c5cae871d0c3a08c8ca56b435462d8c71256a309c3a18c830e9a31e414f84ef18ea5d0c3995773837206f43ab881318f631c43a48c810bc21d0c641874d18f2495c639886f0b82123c1a684b900623042bb8c6b318ea5dbe3018c7eaedb1674397576b8eb61d640a383350bc616e2bb4c5c5092a0fd41a357678e86339abb2c5e90bd63182bb1c74d0e82325abb0c73b1929540e3a18cd099233244a818c8aaebf32c4650838f17e15d762e085bf194d5d6e9dc846b27815cb617c972caeb316149db57578bbe43d2596c45b0c9a2cb2baac05909b20dca8fcc5eb23f156d68de869921b656d2a43c551290d5d4e28a97518a9a15e2ba7c69123595d36178864f16595d2e05984532d915d2601485c706995d1e1e99522ae8b06bcb10415184b60542929c029035217a4929927689ef13dca16574384de49eaba0cff11fb20e2c7e44887ae62221ab9fc26f21aa49eab9ec05d0101481e2fb9206ae7717bc8865739847e411a0abc03302ad5cdea2184810a6a1302b9ac53d0b195cce0d18f52ae6320641a7572f8ac2130232ec033274619741a7572d8f0e1dd287ac5590a3a43d2874d0e90631521e17585792aa6219443690ef101e2286afe873f0629126e45095fc87e7145437b855708f6521c4318865108e43bc24d875f07e6210ab95c6b7112a219ab8bc2f90f0a46ca189c2a5062558d62fe837c880b15f42029668a743199c9d047078cf21c1c3bc55a78a2215e25d0c06729ed2e7e5d08b9eaa7b5c5c1d3839b1f754716407831883f3471429d81f88eef1ddcad355198d9a54f2373c04f0dcd173601785cc8917174ca8c4237846e122aab2c0271e9950f62b5956495271574549533380ca4cca871d6352879079617681e4965b1544596425384b2438c12955e585fa575caf2826aa35746ac2bc56ef866e0524b7757299aee0e7c6ce572784ca4484131572585e21d8ab91cd5503323ddab7dc5d52df55c862ef8364ae3f02c4a60571dab2e) (ReplayFast.packedGroup 6 0x1d6c3ab86cb0cfd2fb65f68395071e32725f6cbed07122fa2bcbd573070e55348c3815f2e3630b45f58c9b074232b4bbd8cbaaa9b5c6cab9815f070e0194bcb86312a9a4ec463a979b97ca5e661ca8c76af2f5c6cab9815f05ae0b7461697952f2e5e64192977b8b165deabccc75719761b3c3c6579780ca5c6cbca957302be30b4bcb846f272d5e5eab9971b2f2a3244bbdc7572ef55e5603285470a76108ca948420aef71b3c3c55773aee22fac65683ab195d5dc6bb88bed07222fbabb8c395073232f2aa6c0650a8e14ecaa6935f08461b2c214554d85c60b5caa6571b98f6057cab98c1d070e461c8f7971b2ee22fac1cb8bef0b162feabb8c39b075e32bc2c58cba983b30745f5838d17d15c6e21f971aaeab1b34192571baae6057c032935f185a0e1c16b853b024e5ae4082852aa3df47bc5f6839b19595b3e0328086aae701941c38086aa5b0bac658c1372ae520766588ca1071232fa0afc38702be5c6ca96415f903a5d541d683af00ca057c9af976b2ee21d0c39d96cf2666330c3108cceaee3150419b81470a761d6c2a385e3238e01949af8cd10c4233120afc759193e5d940af8ca8aecb1d0c39d8c872666329aa96c1472eaa2fa42f18541066e14ec3ad8547238e2fe41c387d517e25d94a968becaecb0e1c9dc83a917de12d439d8bf6aa5b01949af85e305c60b5ca969778aeab20741d3838717ca5c6e0328f40a9eb050436f82790b364efe3ef8178903b31ec3eac1470bae59c21c1c7590c0e1f520d8d2c329ea0e0a032c065103a31d2032c065035a06c40a38c170bc24efaa84c04b1a1d4efe63d8c710e923202981c75b0d5a1abc3508c7ea5bb1e8462252cd992a1d1c6464c6380524cf260bc75b0eb20cdcb8d4b73990e32843a48ca6903b207460b92dd17d2318c03281b117e217a40d68be7032a1d643ab93030e922fdc5fd8b730e1e0984b0a848f17be1ab4966530380ca06c460b881d17e206b45f385e12ee54b7603281b1182e20745f881ad17ce5dac304975498c701940d88c17103a2fc41b381ad05ae0b841c3838d23de0e5c5f48bed17de4b749dc481d86ce01940d681b1182e0b5c1708c63103a0e1c1cc83952ebe4ee46648cbf25bb12d425b82672a11494e16b82dd23e3162c663c31f23ed31b63ad86050d561a8410d8c07086232fc3638cdc903b01940d88c630eb61d6440e85e50be617bc66d8cd70e6205ec355481d80ca06c40d68c63191e013c0ca8c6d0bc2178c66c8ca10e7e00a440e4c6d80ca06c40d68c63191e013c0ca8c6d194200a46638cd90e7e207666d8b7b099a2072663c02900ca06c40ca875b0eb21d5c5b9870f02b2123c03c87ad0fda5d241a48cd507e21a1a636c065036206b464787590eae5dac30493bf19b5318e0328c632ed6182463687490e9a1d0c668977b19d531b60328c632ed618240d696cf192d318e03281ad18e2318c03281ad18e631b41cd804f24a61ab4b0a8cec98db013c0ca87590eae178468787ad0fda1c3c247928498c701940d6874918e12dee3ac92dc8b7f16fc631933318d61c2439d8c6c8e131d640af45bf866e1d6c2a385410a76051c3a08c6d238e17843a38c6a80cb019462d42738eb21c220ddc38d265d019660b806517c9057e30384eb0e5d01960dd806521aa21e40af819504e60e6c02685eb2666320439d93030642320a0afc06521aa21e43ec87ed037617ac13981950eb21d5c0af8b7b2eca331cbb585e3066a1d6c2a385410a76051c8f885bf196e333c8e3874119d52dee5bd9765a66631cc63c92811901543e6538747193d4a162e083a725092dee3ac8757198e543c5bd83b118e9543ea968cb727b71d1c6574b7b8bc60b8c16b853b0a8a4ee444b84c504062dea0afc06521aa21e40dd85eb04e6065416b853b028e4ccc0af83350bc65daca8791f12a124f6c12c812aaa7f1cec800550f8b7e32028f8d1f1075a5dc430d51f18eb6151c2a0853b195a330c8e391f082bf09cc999806521aa21e43ec87ed03760654bae815f2a1e0eb41d38c9caa1f31cc2f5861b005254bc22f8c7682bf09cc99980650fb21fb40dd815f077231d20afd75d02be0e9c942848f0a56162c642415f8eae326c653873b195632a42c5953f05761e3a032c1bb04e601941d683af074e0e6c63c93332a1e057c6398335028e5d92bc9c73b19cd5d963ad85470a8214ec63a8c81238e47caa87cc7318ee54266e68621808e0b8c16b862080cb065413981bb00ca4d162f5804d02ee09bc3ac8c73266632049a2873b0e8e320c63c87312a7e4c0c63a534590fe1ec468753338eb21d5c6634065837609cc0ca875b0a8e1d642a0853b0eae051c19a85e300ca471c641873b26650196032976b0bd601343ac875718ea4c0c999ccc719014c0e3ab85bf0e761d1c30d8c8318f21ab43008c8518fe1e2c930858b18ed0196bb5804d10f247640328c7f0c06180463a8c83254a492c94e8c2718f24c0c6028431018e31dc9ed8bfca607476490384cd266501969a28c0500ca541463b406590f217ac0328bfd01a630f2032d1d90bc64f6c9da808b18f231d48c2930300ca309aa82c0d9187949c63d591d924e2481a93ac0651cf5331e12d8b7296f709646e647dd8eb60b8c16e860323c2087435541bb84e606ec63d4621a7b6541410143218eb21cbc39884cd04de49d2139c273182e))))) (q (q (q (ReplayFast.packedGroup 6 0x6ee03291c118b606ec03281a117ca0174708434998fe067cbca8c73085e0d245778c7d17631d6c3ab969a8693067cbca8c7306922ec463980652a522f645efc3f717f92f66639842f033e5e5463d85c106ce057c5d183dd17be0d2c3f68bd897bf0194a94802d17f92f6621785ef02be019440f836f009238425d8c19f2f2a31cc1a486d495eb0fdc4e743498bae10bc3ad8757069219fc63e8aef87ea1ac45dd43498bae057c3ad8759028e1ab457783f507ee31f4032952906912bbe5dd8ba3139e18742dc41bb837631ca56ec05508624a9248ed765195109f699e827d0bd21ad493b47bb8bba31f2373c6f715e906ee0dd8267833e31da0ddc1bb07ea0fdc13343498d92300a133c06517fa54a463e41bb80ca067cbca8a20833f067c284818d123a067c284950f033e14242a2853b098224740dd834906ce057c03286e70f762b7457783df0072099c3a385e9183e204440991d917c52b7624a849717ee099c60f47bb97be2472190c747064106ee1a487bb1942067c284836703760f7c0af853b0eae15140c684c119b22ec43a584950e7a2d746478cdb04b25e9a3ddc1bb033e14241b387590a8215143a38741031a2fdc67581a11dea31aa0ddc19f0a1206340cf8509069214ec2a284c10376328466c87bb0e96323a3ddc4950b9614241b3815f0a821d5c2a2826718364db440b87bb15ba13fc61784d325a21be45ec4add807201949ae41bb833e14242a2853b098200e40af80650bd25d740dd8ca715ba2f8e8c2935d18652f7e0dd8321033d2b760af881f0fda4db460f826706431d3464a426780ca5e920ddc747033f06ec0cf826706421d24646432184ce067c0dd83210376494a463c2d705ba331a190c7491931099e66e834919b6332465081bb02be1d6416e82e104ce16743978731099a13bc617829706425e7c5f8432180b2057c01497a100f21eac8ec837106da17bc6368cd684cf33741a48cdb03763324650819f00ca1d6c3ac814704ce0c8430485b92f42231a190cc8f02be019416e82e118ca0c845f883d32e3630bc14b97a127350c8602d8029033a0c843008cd71146301c93690d523b221ac93d9207185e09bc266927484cf323c65086ef00ca1d6c3ac82d70a760b842a2814704ce132460d816b04821264006803915ba16e45f88609033a31920cfc19f123b0d2463d419f833e17042de975d193e328ca8c8caa833f2f8c43d887910fe1fb43d8979d190233740af8065028e17849e3819f17be32a460a891d07a62fa402792e8923b476486a875b0eb224742dc86090c02317c652920b0d324f725efc065278e17840af87590eae1c3c247834d250a00c49c68bde97c75e742f4815f00ca1d643ab8c810bc24f1c0cf861b0d5a30b4387848f19563084018834d10361ecc5f18bfb07a61e846274be3809e343a0cfc065278e17842f481bb19ba057c3ac8757033e325c6438c1300621c3c247834d102647645f191a116f630a4266805906e12f8e2f4836702be019416e82e12eea31741b881a1099a2f9c399971b052d067e0af81a9033e4cbc5f183d32eed4cbe2f0815f0eb61d643ab8147265e2fe4304870f16f616e428f88e6a65f057c9974c258f4230f20ddd333190233746418c790692309463d81bb18b64efe3ac86092a0d06ee999975d0d5a057c9df815f00ca31cc0dd8c11275216749c697a917c94efe2f487ed10f6186c0d08be5265f30f41e987a0984b31e41a4815f0eb61d6461697ab2f4e17a4a9d872f0e621334277826f051a309402d954d240e1a8c4138207277d309662f8c0f184a4cbc02c9312aa7731e4616860918de18043048c792666057c1a48c2d2f565e9caa6826f0e661334a9d9206aa9b31e49998c2d2f5a016c0af954d254a54eea9d881eaf5b54ec3ec554d80b631e4999975d0bd230b40af81792f5a553443d953b8fda54eabd6c69319d15536aa683d32ae633a2bd3cca118364cbc40990d523b25eb42f286090c02319466b805b240e482c26697a70e655eb63ac872f0e621334146920718c95eae1a4815f00ca4ea412c859d05860a349c68c7b17f631bcbd4c1a106415536aa6861aaf4f09bc34c8178af4b00e412c97a38cb6041a66eccdd26660d2463d97438e76320266ec34919ba5d0c664579d999e06362f0818c99bb5e741a4925319b95e860af961f2f3f0f4c96e579d8e8631c2a7cc73b185a53e2bc2c7570f15475614c819d23a95c6e01c83d324a155365fd81a118dd54ee6768cab037630829d4c043275153e69998ccea9df1c64a7c9784985b1d5ca9d4a0394061a3c4f24349aa9a0f4461685d702be53bc0c68349193e333cb8d8c1927561cfc646571b8be6013c997881323b21c841b84349a9de1cf461694ef2a9a0f4438c85d7031a1d1494e881f0fda057c6538c9506924eac24b8c1e869300a4ba483492e360fc4bce57978e7a3202bc5cc11278e3202a77d54d07a2175c0c680650eb61d642a08147190617ec398872f0b7218b4a7786cf051e31e4640874b1f715c6e6708ccb0e7a4002946c19d2519063603287590eae4f1c0c655738d321a445d64c2d985a0f54aa6d54d0d9e3212aa6c0650c6130b62eb80652f1630b45fb86310c5a0f442fd8bef0e7a2fe2616c5d700ca1d643ab93c7272e06360c6870e82bf0e1c0af95732e3655348c38c2d2f2e2fb4bbd8c90af3b) (ReplayFast.packedGroup 6 0x96c646976b0bca057c8c383c9078e0ec42388bef199232bc5d880250352013c66580790b7a1ec443f95030c3618043578ccc8b7f01940c6935f0b7e019419093c7069230640c6876b04b63234bb585e502be461c1e483c707622fbc6648caf004a06a402780790f6221fc23b86ad0c3616f466586cd19a516fe17182d7082e10541014321869201940c685e30a761d5c2a28321275213149dc975b278211b42df878b19a516fe032818d06920c842f193a90a761514262975b27720f1c9e0846d18f61d5c3a3878b19d90c861a4818d0c420f1c19092cd191d0c860c68621078e0d2419083490b7d0c863a48321199d16fe2df8cd88c4301940c682d70bc64d7c17185e7aa565de22dfc74b19910d260cf818d00ca4d7c3108c76833f06340328349033e0f34043419f833e16fc193cc710e9a31e20cfc5e7069206342f180650a761514193819e8f770edc9874727996a339c2688ccc8dcf31d464184d118f1179e0c685e30692478c63c818d0bc616fc3ac87570e1e1d1c64045bf869206342df83cf18f516feb67834986922f922b9c7ab2e7e49c21a4c065069231f4a9480d517f90d26a828be500ca06349af864505c60b5c101962f180a034461e41b18c061b520cfd3a90989063660a87d518f6051c60a8349182e178403292c3033e1f540c6807303621104bca815f0ae60fd464085bf2c3e0a348f945bf95d61cec1f18709190515ce0a38c150692305c2f087d516e630541a4806525860a3448e434998e606c40cf815f031a30543ea8c7b0d6a318c3f6887b1835067e63e834903620194a948bdf028e30542ee87d5033e2f8c650434998e630543ea8c7b031a00a40398c150faa06c422085bf07c65e540af85c12396204c3f690d510f615cc2f38bb106921ab4b6a45e78ae630540c685e718ce17ac026817704de1c8c1c190008bcf30540a38c170bc22bba2dfc1b108825e540af806515d615ce60a87d5031a051c63d8c7d0342177460b8c5a831b067c0c687d518e9063660a857318f606345f24349866e1d6c3ac81470bba5dbc2dc418d8b7e0cdc0d884412f2a1d640a3818d0bce1d1c3a08ce119d62ec41a486070cc9179e19b875b0a8e150429d81471996333c2ee873b238e33422dfc03900ca1b9a2b9c33703621104bca815f0eb61d6429d8545028e16fc2f387271942335c1fa86030b72178466c87bb1992130424a8cc90882150429d8c450b1e15cc5e047bb87824b72373c0630dcd1c9e01c833700ca1d6c3ac814718fe180c2dc85e100c632043a38c790dcf0f0404245e78b7e0cdc3ad8759028e2fc45fa86030b7217845fb873b0e8e2fe43848bee8b7f2f940af81b108825e542f385e10d621a2c32284410a76151463986d519020fd45d383c10b7e31e22f3c03903621ac4345864508825e5403282dd028e305c0b48c730daa45cc1fa8b3f0d322eea2dfc4c1092a2f0a0d8c1b11829099e64482dd05c217ec2ff8cb923aa31820d8c7d518f6099c0cf85e70362326c65292410d8e32aa0d8c5e704ce06c40cf86e70e4e2fac64485bf2ef91c9e3ad87268dcf1d6c373872797d22fd430186a10d8e2fea373d333033e2fac65b93db0b7f057c1e987a1188106c660a85e704ce1eec2de815f00ca06c499985bf19ca1b9c3568ce9185a1d1c66646e78eae1c9c63481a12a3e1d1c43d8ccd0fda0ee437397488e4f4b0c14697928b7f1d6c30186ab0d42081c3568c072e12057c2df804d23f106c62f382670e4e0ee43ee83b90c1e057c03282dd05c2324c0d4891b230206c414b8c3118d22b7c13a8c349237181cbb34727866e179c133875b0eb2051c39385e50b7217841908c8d0e925e72393c60f00e6587c3dd85bd02be1c9c3f6887b0c364c0c3038fae8e4f0cdc3ad8759028e31fc63c8603250216e42f08c808bcf099c3dd85bd0c1e057c03286350d5e179c6078c15183e31cc5f28c712c3e0cb40148c290c361fb443f87b12a12309c3938c790e8e2044a808c0319011c9e1dc84ed1236229c57892970e4e320a601c065028e17849e38c029853179c35785bd02be051c43d861b2a3e06a462e8c170bc232543a38ef30772323260fcc15181e1eec3578c1f10f243540af8be5180e316c0d09344983f1eec0af8be5180e306ea8f8c5a982b067c63a4c0f833e31d45f4c06517d1301e03285410a8a182c961806f25c60a348b88b6107721402601cc17181d1eee0cf8c750faa31ec19b875b0eb2051c3dd86030b721a842ee86c719c51f7677987dc95df338439d870920011eee0a38aef18061eec60b4c0380ca316c0d08be517d30ef47a04aef95de067c0a38ca30bba2f8ebb2977e95df2bbc19b815f0eb6151c2a0853b028e31fc63e85e70bba49dc8e386ad190653bc642874129f12bbe0af806510f61fb463e952917fa00b4a9783f117621b346424267833e32b43ea8cbf04ce067c65687d5197e0cdc3ad85470a8214ec0a385e1238e4cccbc743498eb61d5cb78426799861cec3a38cc50e1232f20cfc19f04cd06ee3ad9214833f1d6c1a4819f0bf21a843618c84833f0d246398aef07ea0fdc0cf8065037654a435f8c02837731cc57783f518f9067e0cf9795176233540dd8bd98eb60b8c16e86a10d4e181410e4aef98f60d24639819f2f2a057c03287570b8206ec602843115ba2ef440f87ed2a5e0d1c01886f72f15)) (q (ReplayFast.packedGroup 6 0x2fec62f80bd189930fe6458bef980e30fc2d885a3066e0cd41ec846b17de19fc6498c6d133626c432689a10b6216ac350868f2176337c5fd4c6d88d6110464689f118da51e2649c9ad1426323609b818c97df0cd419b83d9180e30fc3ab8c8d135a27b409b8bee991b30fc19a833707b2324c3478c8c9927268409b8c8f8eae2fec7774c8d866a0cdc1ec875708822fec3bf947f117e19148b04c1997f63ce2607cbf1138a26ec34785b10b561a843d08c19181e3c6a603cc070f06322c19b833508e20f62645cbf118b9301e5f8859508de11c44da8c07191602647f58936991716542388dc118bf2fc43d04c078b2a11c45f8855f0b2215043d08c06987f30fc62f8088991302c44ad4c878166273a636c4411426319c4f04c6b98d2276c32a894098d31934327893898cf19344f88c6587ce318e34780b32849317e3c38c3f18be318418f82dd17f5318616b8bfa98bf2fc419b833507b231764e587a1031931365f88c03137530fe19b801f002a003419a8c3f07be01fc15d8c452c1615b4b7f4c45988a1ccc62688f8989f188474e4c4d91ba1c940858eae95df2bbc7e64c45866e0cec621c56d09fd30fe5f888e698631524617c7570f1930b67e88f4b03c63722614c30923d92fc66148c31072230bc5f883351f792fc66148c31072e30bc19a8fc1070e2fc46164c31866a30bc19b8fba985f30b4614838b07460e741c383371f963f3c63a86cf186130b619b83352e8130a619a8c2f185a30a261ac55d0ada1632616cff1185a0e1c5f8c5ab0b462fc2616cc2f066a30b2611c1e3184530ce2f8938098632fec23c4c2f866e3f32616cfe9071a3efa614cfdb07123efa611c3fb12712ee600f800d066a0cec5dc8106983f4b9c24e4c1badea0e641d783a5206930561c583971af12ee62b284c092ff27fc37e897e940710641f446fb874636122f3d3132a5d07ee37b8f32831b157c3ae8bb90df630542f385ab0b46007c00a800d0b6a0cd40fd8bc10a46148417082d7031a1c3c397878d189a049c0838265057a0adc94a8e7b131e30ec13c8c2283f72ee437d875d0bce280c2d885ab0b1e1a842b68bc3183607ec7764c1b866e3b7a0fdc337066a0f6c2d885a3183627b44f284d109b23c9c74e86b12ace3c9409281fb024d306e218842f182e381a501c5b10b560cdc5f18f151e0e163c350856d1e362f0c78f84d11405305e00a95cc8bcf179c2d885ab138a306460b86a113761a3c78d4c19938a16c42d583370d4226ec3478f0e982f179c6074c158bce0cdc7898f210b2a303c19b8f130b6216ac00f80150b6a14843978f3d0d42045479c8ea1085e548237dc55f17721bec2ca8f21066e3c4c61e875d0bce16ac2d1801f002a0ce42da833b0a9215b460785230e5e1c3c08a8f3d1e763a8426c86f713e9303e4dd8431085e438237dcbb9187a1bea59fc55b29b91bee5e08337066a2cfc37d83d90d863ba237dcbc10bce0cdc19c833b0abe15242b6877f13822f0c460872121b63cac37d8f10967f0cdc76f8339066a0cec6078b3f085e157c2a4856d178627943908f02981f179c7708339066a10bc4dd8c0f0c8a0fd4b6f89ce981f0cdc19c83350676157c2a485810ada0f645e189e50d921c848004be98dee312a5dcc5e7066a2fa45dc846f136a26ec402893706023fac60382e3031a313c36681fe980f179c4dd801517f6485c601c0b31c192ee65f485e70b6216ac4e28c0317f626ec3508bb898072fa42f389c513762fe62d885ab17f12fa62d885ab08d611c45f489db139e2fbc5fcc6a10d1e31225f4c75d08d616c42d184710cfe2fa419a86550c9a25044f6830117de0b8c0c681fe97df11c42d885ab0d420cdc00a801b17f63c4c79c8437017a38325f4cf35188e2fea2f3cbf90bce0cdc620838d07122fdc62245e797d22fe419c833b17f6179c2c085870a91179e19b8bef17ee179a5fdc3390676160c2c4854897d32fe419b8f1317d20e2c5f18f2c97f32cfc19b8335187e3c1477c839117823bf25fbceef070e16ac2d1862b0d9e3b825f8c6cf0c552fbe1ce83891e112fa619b83351e0a0e24789479b8b56168c3154145874e58ca0a1c143028a1e6a5f3d0d7284d2f8e5b98c4317823c825efc56116052cfe5ef8b3f066a160c2c48c3f22692f7e19a8efa978716ac2da872e9783161c2c091349763114c4e74ba7974e273c22d89ec974f111422889da96e7162c2bf8585189e44d259fc3351e092bc623695a08ae710bc2b9449989320d3a577cfef09b23ab2575c28525f12b7ea0f886e923b0184969491b85ee5052440ce311aae03347714877aa7a5c523eec2f10c9e15443b247d585ee557a3d8c5d90ed20a222f3c5e71e463c541c98f088c43188474c84d51e21188626984d11d3d179e2f38f17072e3c1a2f3c3a907223c2a2dfc5590b1d16f6044831f05f21e2a2b9c389279e2202215c637244619fa1a4c03306990c862ae972c833f181c43b415fa9e201961a4819f02be32f40c6976b00ca1dac2158c8b04b6330c3a3873d064110ae3a2874d064333142fd8cbe82bf01940c685e326be0b8c16b85e7031a0c842de80650ed6096c9e3976b02be0f241e383b1085606341e385bd0e9a31ea215cc13191e2f9c64497630c12317421581a10ae516f61a4815f0b7e16f40e88cd28b7b16fc0328321278e0d2460c818d0ed6) (q (ReplayFast.packedGroup 6 0xbdc09386970b560cdc2da83350db20224192923d27560c1c397882f0c52263c062903b1e2241b46c583a10f41031634b9005002a006c0628e3b122710dc0588954921f00542d590c50036031434b8337217a421c7658e89164e3e9a417c01500360314478882f12265344487482f802a16ac8628b2b0d2e0cdc62f8e130d2e0cdc0cc882f1ee9317e2d585b50e5e1a5c4c78d0696575c8c7a646978b6216ac595869711fa32e43c48c5e997b452c8dc4cb999721a5c47e8c19031932e6485869711fa157c595801b286e0c1465bc783236656b2503c57f06570cac5034cb585ba0b5c1924bb99ee2066c7d846978d2e2ee409c8ee083230bd40c846978d2e2ec622e8bb0995f04e4acf4cad88ba118c4da4cabaf0e098a653d04920de0e3c6cd4457866e0cd422b8fdd1f7a0e347e54bb98d2e2cac36386c1177211043458139235925ce1798972977351fc63048f591ae0bbc19a88bb118243bc41c94330ec615d447a86ef0a122ee42634c5f92361aaa34bcc5f16560ce419a86972dbe1afc7f346979656317c236813916561b1c360947f0d161a5c2a891ac992335fc6488d8c8d2f1a5c4e54c5f86720cd422096df165619dc322844107f2317cafa88bb21de15443b282f108a624fa652c2f112ff5aec3bf4349869225fa648c38d1b5131ae2d885a319221a0a509cc6b1426251432889e09943284ca4b8928993f10fc23b4c9ba97612e4a554c99ae5615f24c7c723131d325e03281fe832330a40c89114983b3074baf4c9580ca0b8c16b81fe992744f40994c918ace1a02475c90b11d623c440288ca974f0ce419a844108422e9a4e0c4671381323e17591b68d2f0cd434b8f0499170cdc19a8c8b297e0e34646c39b1ae9322e19b8335206205148324577a6a615da637c38718dd321e08284c898df14ac5f84c6d888a15ea634c51511e9319e339947e98c315442a789e08f831f042bb4c5f88a627c262ed47f060a119caca48f98a2223e23b9c77307d131662d185b518ab1c44a0f870e988b01949b24c378ad60c14a3f91b318410fe62b383f8984319d4ab04c0f860a15ac603c01b2ac1269619c83350cee26925fdc7110df23baa5fcc78517ef19d4a504bef8cea55a25e1c78b064929ce15e80888ee7003400d97170f0a1dcc05449f5866a0cec99a4977860a04aa4b9c2b726ad158e19a833b0e16158c264496585ce59ecb3448738f260b3a40dc2eb22751e763ab856b22690d2637b83488d2f0cdc7898bf7071a3cc2195c32b22690d2637c897286570cac3ab86f712150cae5e183351956172c03282d705c20cac5f7897304ca1a5c1a4838717f10d2626683351956019462c8033066e32ec2d5833b0692204c40d91d90f3a05540ca920718de4efc9e485068d2f16ac2da89f50e5e29ca195c33506761324082832b0d2e147c5fc89648d2f16ac2da872f14e625da195c06518b204fc19a8cab0b960cdc65d85b10b560cac00f80150b6a08fc64c8bfb070e147c1a4872f1026206467790d523b217cc36f887310b630dc08c828b04de31bc02d81792416081c34b86ab19d12fee3ab8bf90df2272a5fcc33719760cd400a800d010232425f7c06518b2007c006823b0486041c6104bc3866a32ac19d84c119a6125447a4a0786720cec67685489383114c4f649a58ad2029c214489988ba15ea267d1a90ae90fe619c83352971055e2af8bef02ae0fe423885950d861e0c2c7856d1786133c3648b3f0f12005400d80bd026e26844cd89a5089202cc3908e6a899f06344f88a070e423c7c79b843321bd0fe60ab8bf107f216543c18c5c87f3157c0ab8bef17e20cdc00a833500361b2c367846f0b221e844da89bb0ada0f9c4e080bd016656247008dfd1bf638143e184cf07f21ffa0abc1570eae2264603846b17f6003400d8bf907d202a41818c0f183304dc4714c0f82ae15742c8856d003e00541928307023a31125fcc157191e22625fac5ab0b4618b24f2c7211ce922662d885ab02ae1a842ae875717de168c19b801506720cd419d801b0b2a1e1c315862d07b606540df81b70a9215b45e180bd0442241444c89a112aa04dc5c0489997e20cdc44c84550d1e41a484690a3255a3e5a44cc4550d1e408a417c82f086e10bc710482f9f2e10c4712468d87ce1124a1540c981920334679443d9a0a034c6dd4157920a16c42d586a117de183c5f889e50882303c0ab89cb13e227841ea868f0d1a20bc21e8bf9183120be5fa8bfa8d1b3ce46d8843d819a1ae421e882f1131055e2d885a3181e19fc4f285ab0d422fbc3078bf118be26ec4e783d50c9a055c5fd900282af193419b833500ca2fcc66f8cb319463154027868d06de173c878881f05de0bc43e6815698bf006c5f88bef0b6216ac35089e5181e168c33f818d0abe00543d080bd07aa1a3c633858318c2317c89a4c679b6203347414c5f80ca0b8c3478cdf03fe31aa607c9e50b562fbc2d1846b0c55279662689e513e21a3c2d885ab0d42168c33f89e1088e42744f8844718cd27962d885ab0d42168c0c6855f0b1e15b45e18c17189a19fc4f28c0f139e193409b945b13422df44aa4c0f866e1a3c62f864d190e303a4f2c33718d240044f2868f18bf427483f84311cfd279639089e4989b16c42d18b3f187f10fc3404c0f88aa399a603c79b17df301c5f78c0f187e1d5c5f780150036) (ReplayFast.packedGroup 6 0x1e7406287730656007a22bc0e114060d2200fc44111fa007c284857d10c6435c459845686930cac0628c6f06920384473846d11d50d2619580c511fa5bcc0708441027215ec43190e50692562449f4349818a23f4070844106565bcc09c857b10ca43bc2d585a30b6a1e2c1a4862d194116d63ee82f1284627e21a4c0c506561e2c53985a30b6a1c3c1a490088b633eccb998d5a86570cac2b282f7003656b2195c56501c2110406288fd0b4616d4354941f012e0cac2d8877308da1c44581850902723bac2be88670f6e1e6ca6588e68f37245c37c89288b6316c400a800d065601fc17b8565024e0384354841917ea25343bc84b92a161e6a2d8c0c511fa04e417b85b086570bdc06288fd065604e42d8d4150b610cae17b8565024e03843548419065644d4062892b08da1e2c3bc84b9120924ae2b2832b226a24ac006801501020cdc19a887711cd24ae07085ab0b461b3ca7e80e10d9e2416062801f060e0aec2de48cb9e4e3c2470088a31dad007e2d585b50e620cdc00f80150226140c2b748b391fa1104634857d10c6435c459854d281643044c448b3a81626323cdc0c508f11a768e18bb9032e1a722d8c5ab0b6216d42d18cf70d2e0cdc79c8f131226383222bd40b1329038646580e10673031409c88fc81c3115c19c833501c2112e2b4842281c3112c07089051166031447e84572e2e0ce419a96df0c8a14243cd48b3866e005419a83d907b618a4b10479ba99a22cc4f84687886e37fa230c697066e3c4c2178f3881c3115c3568461012e031447e86970b62168c19c83352dbe191434088f101c214246348bdf0ed24292070c0c511fa119c19b80e1193210dc7e5444b91ce1a1c495879b0896322a495c457002a4b2c99f446186720cd42118c6b0849112e06288fd089611844f6468788ae1a1c47348b385e21b462a8879f0ec91a1e19c83352dbe0bdc2b480c511fa005409392cb08c60cdc19a8c8b0d92329a22bc0c511fa24ac65684571fbe16c42d186870d05115e49786450d2e1db4497892b0d2e191445986d1126e031447e845713b51b463c286d0916724bc4598a12925f191449580c511fa1a5c2d585a312721b5c3c28c610c5e272c5f8850912a225142ba886310ca435c877940b16c624cc9c4892e92a3031447e89390c8a1a5c36b87851256272c5f885090b4616ac3178c6112a227842ba886310ca435c877940b16c626149c4896892a3168c49585ab1272191434b86d70c5e19543c280c511fa272c5f8850918c215d443190d7281626644a0c2bb292524e6495879a926f24dc4da8651138924ae2d885a3125624e434189511fbe25544a08fdc92ab1a5c7f04941801a006c05486af13b6250404c8dca92a324e44958951066a0cdc1ed93e11e9a16c42d18683001a006c0548dcb1196078c7ef4951801a006c05483d70b62168c49c86831256303c5098ddf1b26034c78c494d818a1e2a49cc939001a006c05491cc9273003400a88b30c5201fa495c0c5176223f2343c7730d0d22ce34b85b10b461b6436a87850d0d0cae2d885a30eae0cac3438c7d018a23f4459898f0657031447e88b312560cac5f882dd05ae14ec19a8339084224e44dd845318ed24e657886c9064924ae29d87570b62168c34094dd12a922ce45980c505ae0b743ab8bc29167305c17182dd0d2e088c459844106562fc43ab89cf0d9a31f44a68af112b624ac4a894d112b924ae49c892b07ce281e34c80b52849254632a94d112a1253649b89bb29a225324e7c3370d2e0cac5f889cf1376302c65d843719d1273e34b88b306561d5c2d885a315e21a1c57a8c0b19d2338c21b895a91671d5c59f80c50f163212195c5410a7616ac45989cf07a25dec59f91230655273e45982d705ba1d5c2d885a3139e2c9c459853b066e00540068339066a10a463e8ba7070e281a5d3c3f1066a31cc19b8c7b18ea171c0328697002a17a46288c7f00661abc9c18195034e5d1c5f24b27964e14ec35449cb936a24dc32a89ca967f0b5c16e86cf06492c9e006801b01512bd619b8c74940f020460e49cfaeaa1a02459cc77018a23f422987570a760cd419c89cf0842191428480c511fa27c449f855105e21d944598839027215e24e7c697066e1d5c06288fd0b62168c006833500361a1c054898f1966337c6518cc1180210bc57a498f801a006c05480650eae0cd44ad84531e9a32746118bfe92b727c44e78655127d25562d887570b461a1c29d8ba714263302062c5b10b46055c06287890f0e161c2c0858b12aa1a0459f8a1318fa44d24aac2f502ae03142c085870f0e1e242d885a312aa10fc33f4955a26a243e1718c96818b157c062482f87260eb46b9411d860e527a062c5b10b460bdc09380c5121e047439ccc3f0cfd04764aa879d0ada007c00a85a302ae16d419092b129160c1c08e85ab0e7220ba4aac1570b62168c2da8309288a522c34092b10641243e17b812727ce055c2d1800d0b6a006c48793ed018a1a5c0ab801506720cec00d80bf12aa27b44ad8c890d3230242bf8c4d1cce11244ed4955802a006c05f898f12aa02cc34b8e8292ab263c00d8015017e1a5c4aa80b11d05263e348868f12a9243e1849445291602a49588a07167d031600a891b196a44d42b685ab003e16d4062967d060e1ce408e882f931e243a062ccb5226a055c2bf856d1236)))) (q (q (ReplayFast.packedGroup 6 0x22cc3ac806505c607fc3ad82e10b72189446b829700c253dc111924f0b9a28c246bc00d0eb21d6cbbd86c90a76151c21088b30b721894ae085738d861b24bbd85730fb922ce4b1896712d6110c63b424385ba0b5c18f806505c6151c3ac853b0eae08ec3698243114e49e4bbd8c2f0d9207fc21097192596090a453c2dd05ae0c7c384472780ca31c4628823f19011c262a0853b0eae1e348fb86cf0b1d090e032824318a6315c1208c0c848747ac11f8243182509ce2e882728b9b01946288bfd03c631f22b9c57318e90d5e2ff81b72b8109ce36486808377229c39381bb190a09cc62d835717ca14ec2a2854103660184a918547123a45ea1abcc3d0f420e6c7798c7484e701940b78273038a09cc5f28c3d06ae31e41d787a086af30f43ee827317ca066c2c5835718ea1c246418c3d02de0b74170852909da309c150827902722b8a1abc39b0f4109ce3ee819b0bd61d5c61288d711661e2c36386cd18fe31f41398c790a5214ac266835718ea016c1c68c73103a12dc6408c110b9a1f2c86a91d927ba1a641b943578336018c38484ed2ade320c6138bfd29f6492a139c757072e0e8c3a0874718ea31cc6418c8104e60adc1ab48e380c600ec04048d7a3ee22ce2c58c79072e1d0463a940119051c9e3938c24914f06ec63d4727837631ec0dd872718ee0ea463c472798ee1c9c1cf870918e6320cba1881d8eb21d5c2ef92f08f6f5e0440e472798f631dc1c98c748dcf02cc58541bb801a32140dd85ff036a547431886cf0a76151c3ac875b029216e42ea84210d863bcc63b8c7f18ea1edc63e8c73085e0fd45d141bb990a1d6c17182dd037617f439386e70d9e5dec90c8631037e31e46398c3d17ca0e943d047278bfa478436190fc8dcf17f42a3853b0a8a1b9c39392932a3a4934260842118f231dc63e8c7319020fd41ce849517491c9e37380650eb60b8c16b85410a761d5c45981bf032a019463c8c5b18ee314463f8be518fa17c402683ab0c6a17240678c0500d244c439388a71906235c391814102ee26043ec871b252d235e3ac875705721b4cbcb472780ca3144013804d0a8215142808c2b04de480403c46e78dce06fc8e846e78e1249242fe92932a3a493431785bb0a76151c21082e105ba0a84032875718b631dc63e8c5118fe320c6398c27190205042f8863507ea00cc19682790dbe2e0c42d86f72e6106ee6428c750dce5dec0dd86310d8648f4393457398b631dc63e8c7f0ae631ca3eec06518a11c9e393879d80ca316c628819917c91c9e17182dd043e2f94bcc8acf0e4e2bb20ddc00d2ef631d43ad82e30eb20b740df81bb0d86187c312821f0b722f94bcc89b712961c9e34c8c7e837706fcbbd8c7503765e6c17182dd043e235c63f46e7990a1d6c3ee8c850f3a31d445c81bf0a820b8c63f82dd043e151427e87270dce237646e86990d1e2d4246ecb450d222f4a46bd573166e2cd2393c00d0a8a150427e875b0eb21b3c30f86252ee216e44df89b712961a6439348b98c621b0c36785450a8213f463c86e718ee31fc1c8842f175522ce2e886c90f161a0433f81fd0832163a3eec6c324291e762a0854518561e7414784ff18ea0034bbd879d185617ec3ad8759184a1f740df82bb17da47dc2ea851d0b72002c1b147ddaef64e743dbcc73071231da3cec7590f3717ec39747738eb20b741708299052e17ecbc8469780ca1d6416b875705c2174c65586d28d0f2b541558ad68b6b00dc8e745a388a615ea2bac4810a3a13022b1c467236d115e023935f26ee4d8a0f4c14f03d1101650e82b114310fe67ae969d0ef10d2600685dd2a190cee004924486730b2418a4335a84e43748de418d85ce10120abc4d91e11006e11693f0801b0cd447e8157001a2dcc0c687571782006a0c6c157031a2f041a4400d801a306219bc6f70aaa22da19ac3350a120cdc634810513e90cde19a88f9067215d419a850902720cdc46b82e7062a115c403433587f23164006856302720fe44d885510af221948778b6312be15c43c783352b8a268a19ac3350676159464343f9801a158c2da81390b4615e42be854f08820fe44cd45a38ac604e42d145b5827200342b189ad08ce15f42d1c86321ca168a2b1c139290e158c2da97530af215f44ff89d30882119c1fc89f88b6b04e443190e52b1223c22b1c139290e242c09c856306725c3c2be844108a625bc173840513820fe45d845ab9e361a1c78345a3801a56244d04575801a238a2b1c1050ac5115e87290d708ad118617588b888af1df438c850302124c120c6c1570d2e0cdc0c68be31882312421789f08693055c0c68be308c227c219cc00d11c60ac446b40c58a7615042c9401f8dee22da00dcf2108c223c200ac0ab2c45003606288fd02721a5c00f801b002a02f45be80c511fa00344e08337087e11dc6ff8f1b12263c1a070c30701c10cae1849172801b1dcc06288fd06560ce400a800d0692007c17a8307063e0aec03f90cf0b4605acb3e86970b56006c4d28c610af621948778457017a2df40c78b2b0d9e475a22bc92916c6245a1a4c77312161dcc06288fd0656007c4d28c6111ba502c46088f51072507c63485748657007c06288fd087e2ec2070c2b7273d007e17b83490ad6301c06288fd02720bdc1a4856b08ae1de419596c1018a1dcc00f8307056e16f200fc34901c2) (q (ReplayFast.packedGroup 6 0xa642d285b70aea1d5c62a45758b4a002c0a58013029a006446b82e5060a0a222b7c0b1128d005608f85a50b6e0ae400a87110aea3baa00ac57500160064464811f05720aec6de80a90ad2052c009801d0eae52ac182967922a20a0c18582872d3200540408915123224442588927109a2e348d785490b0615ba493c419171924460058019122202a248cc5ad002645c42814915a956002c00e926912210056b4c800b00320c14a5580a90ad216cc2d6801d06a2244493484b1122a1404a6186ab0ada005420c846d289100560a496e30ed20054706491580160064a5584b1003a49a405483512d321d5c2b48915124e24640df8b8c924f46bcb51491986a216b492149158b5a004c23594d3037e490a488c3050b6616b40a48d3f1c121a8c00ac015119d15d600580191192047c15c82bb1b7a02a42b485ad0026007437789110eae0c143bc9679297634fc8a8841f08320c2c3c996990aea2e3404081bf0a46490a488c11f057208f2486c92d0df2250a11ec8d30df2241a08fc11f1332243208fc8c91b7a246476d800b0032249c2d685a50296004c2db814d028e30f476689110616229c46b811f122a08f47454911923e2442493c919132a3b6a48cc5a50b6e246418282fd1332249c5fd89149233266448c85ad0b4a16dc0a68911061630f445349198b4a0524005814b002616dc0a6814712320c1c17b82b705ca01fc3ab8c3918762f8438881991896245437c892692330a8c4cc89192c0a5562464c9351192026404b969912fa0b4488b954b129d25f649a96991192025c005801324721ddc04091170132253c235809707d225f4af6853b134125f604b83e90d5257b249ac30b29d923264648999121a25f415d8935057224b41738311100e43944cd49ad816243a24bec8c91db5247eb4c91169193232448f81471dce078c766491f93320a8c48f897d054605240a381c1118925f62d985a50016004c040807f12fa26b434089b1860a45424bec2a312f926b62d985a5028e1d5c61c868103c6311a48fc0991332025c0a4800b0026051c168830b2d32247c0e0960d0eee0f54040491f812e552c48f497d8c52583237ec97d0dfa27ea4d2c2d1052d25c637b897093470c1c4d0c2f722a1266eac4893a9333052476881471d9a06540058013033201fc68d49958292051cb688ed0844f0c2c113498f888e50fa4c6c5fd25c126260bd9194930b2614815873d205d261639f8745215d260623384531565116e2b8845b278a2aa222dc45108b62a824b7ca23018628aa4b5c2230ee608724b4cc151ae5258e8af8862921f0194171890f03fa1afc3db495f82160a9c392912492bb08b4a3b495b83b64e824aad58908a63db24a8c54f129b11748db494b8ba621ba216c42d085e1ffc45d877a928b0bac8948316927f19f4abc479f8a9a1e7ca19449fa5ce127a49cc0b3026e43a249bc1372c1124ce17f8774925f009c0cc804d2a4e05da0fbc1f103ee0b9241ec39308d220f4952492b80ce4f42006c08b007a0032494c05d25952476300884d0c6e0ca248bc2c71db5244e034837e92170d540518422920b1b3c31848fd8c02204c86a91d9241e16bc87548f98c72023c1f7400d801a43da3eac00d0fa923d600696fc91e30034b7048eb801a5792473c00d2a91235e00695c2918f0034b5f48b9801a575a459c00d2b79229e006934e903b0034ae347b7801a438a3b9c00d2a19199600686648e4f0034a1e4709801a555234bc00d29cd19be006866e8b9b0034a6c4103801a040a0eac00d03a916e60069202870700348dd4329801a0ca2193c00d0b710086006802085c30cbcb9d42dda2e2169c1f742678f160b3a121c06325f906ee64281bb0486099c1938c2524a60b72076c4b701d90b762e697830b9a0b74170829707061a5c40e8709198a0e7c65447098e120e7cbc64709903a5e2234bc5cd05ba0b8414b83832ec11a1e25b91928b9b019417082d723de183c3db92570eb20b740e1831f25ea47dc14b97610e621ccc2ce923123c50c9e1938c248ae701649304327990a06ec121826705ae0b7419391f10c1e3bcc3db803b00c20202193c2431de647bc64282670b1606ec463426783760c9c121cc7b037632143ad87590eae090c2b986d304ce5decb0a868700ca31c4628872717ca31dc0d185cc8d0f0034acb961a8b9b2b641d0839518e64a4c63a42678eae32140dd82d705ba099c2e68625256917362a287570eb215cc369853b04ce175426086310d9e31e46408c770e4e31cc5f2849507562d72133c00d00ca1d6c3ac82668ae70034032875b0eb20b5c17082652dd21a5c133c5732ce216e42ff8267038218c2133c5fb0d9e5dcc30f88b904ce2faa2b9c5ad2e39090e63d81bb190a019416b82dd05c20c7c12182650d2e1c22121c00d190a06ec63d824305ba0b5c18f875b0a8e1d6429d87570ae6017c453977b185e1e3c36485cd084222cc3b985b90c4a1a1a3b9c53b05ae017c30f8687a5a6049a2e6c00d00be1d6c3ac85d500764bd41b188a50c3e14743b9958d0b7115ce64281bb05ba0b5c18f8709001a0b743ac8c850376090c16b831f0eb630bc2b985d5114a173430f88d30b7117363b98c7123ca1a1a2b9cc8505ba06ec16b831f185e4b542e685ff0ae517360068c850376090cbbd82dd05ae0c7c61786c90a76151c21086c325aa) (ReplayFast.packedGroup 6 0x1b240a5800b056a0acc46980bb11bd002e0058013002a065403f89ca8177433405d443d81f200540ca85ad01760bd446480f90636268211ec14f03c903e600a81950292002c009814700fe48da017c02f01f1006617391b6802b231400a843d2451005600a88c5087a16b42db823d283e006415c87311dda006415c82a30e46228c46f423d8b4a16dc388823d1dd510f62d280bb002a16dc21e89ed057a1c44478823d201123c62d285b70e2202ec18d88f1047a32024f6c0bb05ea5be40a481472b7127a60a78e1a93cf3d144f38fa3033236924f3c1a70336352a4f0cbe7100d23c618091508033169400580130b6e006438788f093bb15442d149db88ce5d324ebc7211dd9274ea0e9458939f47fc2a4481b8562206a280c4810a3a14024e5c149028e15d24e2c5670ef1270636c86370db526fe290922e937717f40368b60936f08cca51498780de261a4dac1ad275126c62f193a8935300ec1e6938e934f1334955492b811624aa07cc0e901f11f3e23587ce93470c14b85499d8826101c25385489337096c9bf4997896e3d7240ac029074a20524cac009000a04623dac5610f6907de03281f6921715a4485412f8f0604ba24cc031093126461cc8c14828b0e7c0a2498b873a5da24c4c0612e89261e0329366920f1564483497d87262b72383c5670e0d0a262e98288903b0b6c40e48f9882223e24bcc66b2af925de1de92a282e306540b8496f86162f6a4b3c2f9152523d617e88f492af04ecb644949827653024a3d76b27952076171881c910b0c1c4424931846a1bb20c6c54f1442251c09c88cf002a252433997172c9e24c434b895715ca2bb456d84630a3206324abc949128e233c00a89310d2e5b64a6749319262289a4a4c13912dd251e09c88cf0a9a2bdc4a38aff01862be24a3c3052e2e34fc5738947159a56fc9e38af911b60cd456849478fd6201c872958915f1250eaed880692770c14aca947e92631444a678a22923f50bc480d47110c523b6229846715f9233e2a88a2c909b121426145b383a65aaa21ec01508790a963ab969e803b250c18a4015802a213446f4015909a00744b388cf002a16ca123c2a50456091a00ac305003a16b42db891f002a1cc4a1489908b67007446783e9012e16cc2d685a50b6e28245e489e6919f0c142b58147003223b446795ad17de2402467c3e9012e255421f80151276431c467490191da0c142b58019120256b448fc6752df1240621f80152236252449894d1130d23b647682e907d2025c4aa801d13d224ec233843f2b2123b618b880721ca562447648db86062fba426c019109a1e14b8b82f90ad62fdcad6484d909a0c2448087571346252446d85ad0b6e1cc4a14490191b62134184891e91b70074426813906125a642d985ad0d4616942db8957141202c43488e36919f502c4c3401d80321574182801d286e32da00ec01d109a233c18792290616236c18c880721ae251c3be48cf803a0c3c91489011702233a14cc1372c0d007600e878711bd053612e82c0803b52ec18287570b4a002c00e85b707d2053414c89a3282202ec044843f293649a494782c328421c540ca8387091e02ec0ef81471eb64da47e44299860a0fa40a6947f0c8a0a624bac30b05410a6614c89a8829b1e0c0a6497185ce25424b3c139026e269a4a9ccaf016244f2464d6f92a3a232246dc2ab11b5253e15c8988928f1c8c46d4943900e439486b8910926b0bac158913f16c524b63d495a6924f1914b5849218a42165248cc5bf0ab2502248ac5512bf92446099963f0efd243687794a4920f15b428e858c91af15442bc48a393165b344cb479d84123dda37ec3db037e0f622b7c56b12ed07461788b2c817707442b7801d03a20c1c00981130612006405d85ad0b6e1cc446d814901621a0670e8e3b04f237aa2b7c309119d151e34c80b92931151625392a083a326843ab890713421e742d285b70eae1c4445182d7064a07443c58c810df20c7c2b7855105e21bf40dd85470a76151446b96dd0d9a1a048df48d78df21d5c37e81bb0a8e14ec63e865512ce1ed6236958a8d031914b6e8765083e22a426090d70a3e51644ba456f8b4a16dc3ab87110b5a051c4bc856f18ae053c49082bb0e6226443918cea83a3268416b832511461e742d285b713421d5c38885470a7616cc3c481bb0d020e1c63e87b503a210841a886fd1901228e3ce85a50b6e26843ab8711121a32023ced0d1118a26840a488a30f3923260a4814718f631440cd8c5a9147002c009807e8f6b1ed4507865113b91ed632a864f13ad1bf637e86f912e11a361cf93828aeb3d1c6a781991ee115be4bc86f9141910f62d985a5087e0c0433f96f88533589c4ce40c9819210f20a6c00b003250dc8d980a8825f1574aad846f0ce651aa08fc5530d19036e2358594802b002c0098019002a0a6437788f1002a15d445188c9023e01cc49694ed029a251c2b781cf01b604bc3da48a38aea047c03982990dde0054464814706165c442b789471a92567a426c757136115d60098019017a00540a482990aea0c2c0a5821c8aeb051cb4c8575016202cc4a945759bf208fc6fa411f823e0054acb4299802a047c14c830b0016004c2ba80812b2d15d60a4814703820e1cb4c81950b6616b40a4960d0c520f0c3518ed11bee3ba44518ede85333bac0a48015029a))) (q (ReplayFast.packedGroup 6 0x20cc4259413093920ce419844d065a0cc441b93e690670ff42508833111a26ca419c4a108b2113c4e644a18946147425088f28a6715b43c4846f0b2512862ad844d0ada0ff429984a10882164c3c387891392119450844a18a6611342ad932101ee128c284832d106612843778321121120ce2268845106624f43c38908927b156c2b6859329222b344f745338946142429948f98ab611bc2c7488d889226e241dc279111920c648180c311dd128e2b684a30abe16442c7844d106223a49f380970f1211041968333066220ec2ab8adc9077284422389ee889b11344704837905a025c1ff48318aba1e1c2c844a38ada156c2c8858f10621104226832f0662128c41b899e89470ff40dd84410ab615b43c393e72642102c07b8549090220ec4f784a313c520c61fe81bb08de156c2b6844d13561e1c50893e72642102c07b85490902128c4fb444d927a113449e88f912da20c4474890311e611bc9188adb11ed23e647c890312f61e0c484497b88de157c49e85930ada319c50248f98abe24f441883fd065a0cbc4ec89df15b61e0c3ab83e9295651fc4ea88f927f215b42a4903d09be27ca4b6c517139524f61fe88e48a0315b4280444d91de113441d49258f862b5a42bc1bb0a9120ee1978331106d20d61be837f0b3a00141b0483190ae25ec1fe8831106a270c56d9231140120d64188835142620ea418c83112f6240a418c441106a215c3c19437026e249449e809910d20cb4a3f8645080204dc414883121ca203cac4968712d920d642b8acf088227f42ab8333065e0cc43ff883513a223ba567d23115c6155c47b8acf141d27f6220813713f92b8e1fe89c9246228165028adb8a26283a56bd58911dd27f649289ee92b30ccc198895893e7157456b49bd86be0d744c9c00526f1215e4c98adb07fa26f44bd89f714260fc428989f30ada11642af85910f06215c4fe4adb87fa145c4724ad78f061642509c509142614744c9c8f312f60ff419983310aa6240c47289cb08b224243c183e928fe025c4c94a138a12284a4c9c645275d2496059892492f7111c4774959a82e509a4a7c7892cf924961978331223e04ca3e4d0bf01f10ff61fe87c90f061e1c19888ef016629cc4d58137066a562486f895921ca1c64391880713265a1c185897b129e579c4924a738d1e1154a1247c98f920cc456d844108d611c44e68c6313b128363479424888f0cbc1988447106f440434788368f930ff453987c908e220ee3c185948f930fc41fe832f06622b5c57188ef087620d441d882b0f9204cc09b8a0d11c12b8e05988ee95bb4eb41ff4adb94e6165256cc471137d2a4e2358a9295a30bac18a49af8aae19344a248018dee55d21feca7315a20ff423885950f1223821fec9af15a2200453983fd0ab611ac4df8ad915b5128e19683330662155437b84a295b723dc28788f295b310fc56a853f08d6507c1a895d312332e3c48c43fd87fa2b5e56b844908aa276256bc9cd08be27aa1fec8e9065a0ccc1988557108620a41fe83ff0c9a025c9f389aa95a32b445398595026e0cb41978f1307623c1256ac55b21612b4618789af10021e342388a73159e152c2ab8555137e163c29e8ad115aa19148ed88a921ae516447b4ad58a7e11c447495d311e52b4637788e92c3223ca567c3330662210c3ff88a9117657f439e877c935f27bc568856d140a29cc567859528b222fc46087a321b60cbc19880b32b1210ec09b8455135e1e245084ad194e62e44567c33108820cbc059843b0f4622fc238910114212b36197833113a302cc21d485786660cbc19889d113c6155c05993eb10ad2a4e2af89be9003283c47b89091002501429988f29003283c47b88011211272e19683330dee15548f4954e90032004539853311e60cb41978f091dfa0ec4918480194e60ccc198813711c21e2448189cb1002230488088ee9397240c196832f0aae155447488f311de11ac38b83510d1e14fc819904f2a225b7a450c2eb1141212642489ca94e714242908a13941e23da299c5550a65283e199832f0e42136c424c795117a5162299c32d06660cc437b88490a65283619693ed0c8a501a296c2f324091286250852d0949282605880b31691280e13c892e93ff07bc12949fb8dde5c924fcc22d28da09ac15c93d493eb074c169823303fe453401f802093e327c482c838f20f927c61d3839b20790abe157840493db23242978a069133155c44c49cb8a5a1c8426d46678cce03e24d0c3050ad648ca35cc6b922c61dfa4ccc2ab054e297a4cac069226124762ae877891eb016c1c5927324d6551a478c6cb22dd23ae20a8f8891cf15448ad48df86160aeca5a48d385d6521c2a883150e8a1d2ca0e877c9193114c463c699235923162a7889891730c14b7648b385d246da3f8c1cf0fe1228e4ca92508fab03ec5af42d985b24552006d10108aa4592005c00b00191c9e005891c833f002c0cf470980161f5234bc00b2ce119be00588f48ccb002c47545cd8016239a2dbc00b118d16b600588b88b4b002c459443d801619921c1c00b0e4d0ca60058708864f002c34b41f7801619ba0a5c00b0b99040e00581028293002c1c1414780160ca207cc00b064d00860058020817707dc0b4401580ae49fa009c0471335002e00a800b087a48a44cc400b829200540a3869d01f216b40ca85a50c5a) (q (ReplayFast.packedGroup 6 0x267c18481d313a9267e09c899e941f2bac4e88329043d2816194822094030044002810693fb32bc0588d4893ef218c4fad0d7281629ea2b1c0970ac527b655f89d592c60afa4e5c0372f45267e4cf90e510c60afa4cfccaf14a925ee46e86a71ccd24ee560868f155d09d613a81371515249619486d684eb194c13a8925127625d63c18c669277194c13a8925286e24ea4b8c18512e924ee5528a3f155e02644184925924a2b02496c46b06a2148c1ed492581862aba453d157030a229a474c0b32b121a3cb264275957e04e413a48b39a6e23a213ac93b124a2a2c13a8653116619cc4d1892d0fd6201c40690e521ae457441c877d28161a2cba9871912b656240999305170a2f2c05581092cea0522496cb1f13aa24b4a6748b38ca6249413a893b0ce62a2c459898f2c9e437c87482b10e8a533c5b448b3916615345e588fb169922ce4b8845311f622cc5864971963e2f2c1748515236924ee21f8924925b43a43a290de924b249454582bf10da203c3f58a3e924b194c13a86751516249415f886310da435c407877d0efe1a2c1f487232d0e025c2b188db03a65944b89830b16a9158e4a98a54857f231455241ab82de0acc0d5427584ea2e6c09b827517ba2e6c07d8b6f05ce27b2050c0a1004109d609c82bf173a09d459187eb100e43944e542bf8ca61e4c62e84672b2109d64cf86530eae24fc13a8bc7118a218c86b877d057e08644f142bf92e22e7213ac653133e24fc182897b0f2651fc33482750a9a153c5df88690b6e2d9c17382b1003a3ee40c2817f057d09d6329899f12f624243c987570af6158c431886d04324394407873302620c6480582751259158e2b1974b05ce2da22bbc7931275121624285768dd31ba4079848c93df11dc3c98f2093db432c5e84971978e25c45b849eb8616523a4f1c7231715278694c86eb2c75277e2d0930893bb156c2c1846b10ad276606086a7131e237471b49d581662c7a4d9c68b2ca10ffe19f83fe847b0acc11e46bb88ca1aea001c00310b51ea62a8857b0f5246e24a2c0c11365235617888e091171c8c59447a78f4e32ba42cc0b111a920c622495ee8ca72b0c4498137112620c48729589155d192609b89af0aae0bac4a29575062e194c324880721ca435cac4877d0efe17b436f869b111621624e8c759232d27360ac90cc939756245e949c993c2464209dc13b29e905ce09d81728de704ec37948598276216242dc13b10b526e609d92968b3704ec2cd489982764432001c13b00051e5e09d87968d2702d434989b89127226454589c9139620dc560843f147e0bc43278893155d272e4e48a8b11322a944e58309129e2abc4028a3e93972b0444c8a8b154a4f9c04b8829155d272652a8aaf09922a9421f94d1147d270e18482f503a64aa488a44038c9a100a4dcc64d08be43cc87c86b69367263c70649ab81862d12414c64d0aae51f4a378828933f030435388dd1c0e263e05880b3168903760998d4301b9062630e81890c1925ee0618b9492db0f64303924292b34f0c8d891dc92873c142c58efc927b029caf8492d971643045c244c989922c5a492c45308ba2eda484c4531211240ea0f891491f7114c4f64899957e2b0c2a88899243e5d2c557487182760bc42a8857b235a218c43290e521ae43bcac4877d2e4a1d9436f85ed0b8a192c4384899957e04e4481830902722b0c17b89c711f628fc0e9843f22be2a94431889891f70bc447d88e121ca435c8af8ab712220764a0f856514c2040c09349159a6e149477149039586240c52a490988ce2f4a481d60311f508a6acf80b1039e437c38c822891f7218c4ee8aae91ef1bdca25481b8df2206a479c43d13e923be34980b9237a442c4c748e98a4a3cb2472c2e92192509a470d4230f525d4a46bc80710c622a418a88d70e96245246ac0c11c19234611682b91a592236194965090970bacaf9484583a60c2c10c95ff2b46079664a8185087906ae0a781ab0e764f64b2081e49087053cb5c8ecc906f1e2448d457781fa2dda262c7872889127616d93f080370adc00d44518bbe0d72223c2f90b6d111631186da87fb0adc908432d8e7a1d8a09dc13b07f9091e89b824682770cb409d849c8667250c3f54331860a15dca6384c50add028e04e80a300410cbe2e985d1134504ee2228909065a20dc196851911ca0ccc198832f11d2153c421886311de25642238c6d11a2240c09d965b11c10cbe193890311de44043478451117e1e8c19748378a2223da419c041244d20c640391908943073c884449d8a2a23ca222c55106660cc409c87ff12490cb61fe8833141e23dc1fe832d121204e4222971710610cb648483fd295603dc4708445027a0cb441b884508a61284231832713710cb609e832d087215f4436880f2d0e2352196c32d027a15f2196c0f710ca211c479832d0666153424e4577808a4484a3489a2888b0ccc198844511d2153c2bb444591d21114477484588a6278a41bc32d0666153460f975089931e8c45f9426887312042b284390e16593c0829581225e13221fec3fd11f513167ae89a2887315ac240870b020a147c262432f865e0cc421c4577827215da419c13906620ccc2a89354894715444968b628943119c22989ea889b040c95f43fd889a23dc1fe8adb11c9113625088e909461474479844d0946142419683330aa6) (ReplayFast.packedGroup 6 0x4af407c85e123ad027e088809f014a48e4708820084b7111c4fe857108ee0fc422082bd035e04e426686a70f16096cb0094a70a123bb42be85e710c6282486b91031dd22c2e3478a5084b706348a2867d08820bd459a825b063e4d8416d80972d26593c5a280731616039212dc18d166a0b0c12d964f23ae0f545a2c881128a23ec0618a58966b0f4c1e89704831b063459a4b41888211b45e2857b10c6435cb64940b0162292259fc5150f4e294a4fec0c102723b843bb8b8d08a6117404b8073087e27f259dc53524c927f64fe8b3a966b23b45734b2787c20f6c2ea88aa963f121c20d42bd818215c459382bc919705ac319c5a1229d0af615e807302721ddc04b8ee108a6118c4fe8b34857b04e42b88b8d2472029c2394203abd25cba0e4c1a91aa906be22382f50272065415e831f05b62cfc1c380c1168252243148b4508821b34363846d040627340ff8097039201cc03d83d3077a06bc4658b0b061b0c3405041c98392111c17a831f2b4a110409c85711692147c58f88330c652d265e293c10af60f7c43185090f3f4394657879e968b04e421f86811dc12d0609c8571193e030421f86a70d0237fc78d8a090d222b7259fc447057a04e417a831f05b62cfc2b88b4516823b825a2c43f12992d06366957b08e52cfe2b887c188f21f02594c481165a2ca40404b37a4b244843bc4b2d807600dc2614b2980be018ca214565890e159258fc3df08e526de08789b68acb1cac49842bd8ae2159415e851f163e2c9e21f8472961b477c78b47c194223b8215ec5650a12111c15e81390ae214ac58f8441161a1e142368bc50f821e7a586cb1f0ae2327a585c945016603722b2c44705ea04e421f8b0b161a18a45938565061a04a405080c106ee01ec1ef888110663b943a38eea964f111c5858791087e04e45e28b1f088215ec43190e51dc62c8eac48944963f111c15e8b0b0f2210fc15d81391dc2114c22e8b7f177a239c5b24b0d887e15c42398139129a3b82585c43f02722c0e2b8845b2b21276605889d895ff5bac7d64afd9f063fec0cd8f5a95f31d643358c9495ef074c17a94530c252bd67788d25033a3b5a578c59d26912bb69fd8200938315442a78aaa8d571b644e086aa8f831f04657479f94a6291c3cf8a5a95cf1e9c50b4ae5ad2e48340834ae3840617740fe4ae18aa2153c5a04add94b229444748a4e95b70ebc1d18d7495af030c54345e7870e0f4c1dc83c507a233d46fe8dfb1c06013c2f980290bcd284e0598a1295a70f6401d83e0959f14dcab8409f8222043c04f49538c0e17ec1f0470d8e1a254a566c5fd0a0527be2b889ee94d3159c2e64a1381622cba508c45308c6119c5d641d59fce38f40678d62813f075404f802093ef0c0409349f18bea173c50149ed9b2236543578d9293ab18f404983ee933327544cc8a7093ab26644ea49e38222043c01049d981662d2a4eac2b114b926ae7fc8b590dee2d5a4c7c503131e01a44cfc0a12185263e29b937a8cf708b4150466b8cf619ac07c41d583aa00824bdc5b30181183628183d70c191ee6a5f8145191a40c2072c57d0f7203924aac9f11921254e1ac972e83ab0754986494d88c6114c22e8ba291bb00dc2b748c98e3258da050c09b0141111e2b881392bf610fc46e8447283e2454ba5941f087e232443190e5195e2514a6b8a51043229da4a2c5151559111e223854b2186025c21f854f12aa2a8248ac54f0a9a2a8a223d74b087e29942238aa09213074c185967904660a9246ec139087e23742a78a8491bb5d2c54348c9918a15e428a8bb48d03114c22e8aa08ac72a844648a4e888f0b9c4a642bf855a51020f2c1e515d508a62648ab283d3292c2648a86831702c428a94c08237194c13a82f903d21e14a3a86530ad609d40f48bf929561e14a5d94e10d525c5c5ea91691172596c39982290236062c4c795410d022b82114c65303d209d4b8b856b17f20be43548785295652eca759227294219845ea970d1172596ca44949b24d259e4223861f04522afc2ca898f08e255bc1bf8881128a1e844c8954319fd08a639981391dda382c058888a83d3194c13a82f903d2276432982750ad607a4a5082f92ce61ccca0a82292922263c06088dd0d4e25ec74089e308aa2aba114c64515822a94a2d8a5483d3194c13a8787157e09d432981390ad61aa43c3822913aa24242b182f903d2027415f8a69144e210c51f42bf861215ac3ab866f045a0adc296818328ee2b4c98041e98272275411482750ca615ac35480970f0e24242b1830905f21d5cad682bf011a219429687d7147e2b045348a27154a19440f449098e662afc09c8eed13c6119c4fb857d0af6063453d86170e8a1cf43a745638ac6242455f422984ea194c3c389d529d652ac2b586a905f21d5c4a08733157e04e477689e308ce3b8448a91af0452564c4d184b12d4508a613a86530f0e08a455f8139061227542b586a905f256b404689ec845309d4329878713aa15ac35480970eae2afc09c899f013a284418382bb1426254c2338b2316e22d44176822892a72afc09c895313562d42509c2bb060e19bc296818103ba4c042d785a70e5d28463998eed1116278c2338952933f09d43298787133d27661928089060e526c1614563957e04e42b1499f933e2afa4eac65304ea10fc4ea944513b127563c38abf0272)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xba409e8317100e439454287ff15410cb6175948711a6235c40490d721de0cb43be4477812e11da001c1390b2e000c486caa901862a82450c90d10c9000e450891b000522863c28597138223bc5504613950e201454840e5a22a0bd40e980e515c6184c57682c30cfe06b431b832a8b2f04e42cb486790622ad22cbc59710ce11744f7486788ba000c2cb809f0a9e15ec4318867112a435c3d4910103fa28ecb358651289a288a3d4c8ef15650d1617483448b2f1ea4450809f000611742a7857b235a5544b64868b0156233c43190e502620424436880f21ae1c642cb87eb0bcd233e18589a08b2f165c51a966d2bce2852450c09f0a9e11742bd9551119e219443690ef101e22843f58a448f53000cb2d809f0006153c487845d0f5223bc55a490f8a9e291422e88c52aa2218c432872321de28cc5b195db056e28c2471c69f2c59071e0bd81c691970c2c90248598d3e243a3bdc17b26164fba052c065014919b63ab8305061608b417281d923f615ac0c281830b9a052c23b85ad0cda27e2124c7f504911d568af94568ac71d545b144cfa9561d5c17b83070a5a45fcb3c40038272000a00dc4cf0ef5000e00d8a4f0036000c47d8b811775000e001801b0ac6154447d8bbd0f0a21622b1c5630037117400d45158a2a28f200dc8e3013e232c2a780030af6218c43290ef00361ea452d401ba1ae502c5878b07294a0c1c00d8b0492af507c529479d9fc21e747174951948646e4564494d8c9a194452249278a322932487c61d0db1232e22e854f013e232ca3f86450af6218c43290e51056238c487809929b62942487c6e70265238e2a787a69197000c3c2854f121e249c465886311c5249e86b890f284e232a487ca512182296247ec5190a2a2a5a479c51514a523c60228b368f4f04e43d348ef82725d2a0c4c3790311100e2ab84028177177405d48e38a9e31b209dc05702750c36180830c918f142cba848938eba224a157c30f055d14b6183852c90c3174447847cf86a21f3a3ffc1372b111e7e04f811a8eeb0edc471468d80ba58822b7c1b3135112662e5849881cb44540e9830905ea039223ec38d11f905c61038170887317043464345827a254209dc5f502750d0e64a958684fb0e2413e40b9860619d43bc400381722a8422980028173117400140b785fe052c3ba401991de2a1a001c79f0172231c0018ae10031014632696b08033323c52d4003918e02e43cf8a4f119a153c00c857b12ae46b4aa88a4710c621942f6871b08724394415884714a604c428a805114a20f9c001847d0ffd000e2a780b70d2a000ca3188610c8a025c4d1856f0dde03dc2524003868a0d0c00140b98f3e02e42a78447866a2a8205cc79f118e15ec436880f0fd6255c05c8447147523768778926919f2a1454887a91469232eba78ab2918f2a1c5258a850f3e153c463479f827a1e7a446c6f90dee299a3cfc09f150a292c338ca350fe22a1a2f3c72314e1165ea058a3288ef16b42b7404382da010c01f856e88b715aca75812917aa02021b9c03511b902960e980a4857b069c7ad42838512140a12dd1872ac607fa129c5f5140508e60e9818515f22baa11ace31019e355a119c35507b9027e04f81391ddd08462fb837284031cec85341fda81629da0ebce0f1c66066c70e41af9eee066c7ee419183ae572a0c6c30713a102960c1818d05c9027e223809f0612074c17a81390ae206440fe8613192a07fc0529115219e0aecb2896932cc21dac3c586c70402595c59d81ae814b0644223809f0ae207f430981d305ea07fc1848139222a594405286c70402086c18495fe840330a44c48b8c814b07f430981d30612594405282f503fe1e2c8b5821102d606b46148799046a0a920c8c447013e0c240e982f5027215c411c9115219e0aec0c882011c8a1e644878af70506283cb288eed0ce21b1c36181ff05521dacb2b894d161908065be8c2904fe08020c8c239088e027c88a82bb219e09bc18481d3040e0bd409c81df0ae21e2c23b845b0eae0a9457581910506270c119832b1daa39147768e9b22d622ac02b85f502f22bdc0b595b70fb207fc7a687cd2956263c8e989971df508e6223809f0612074c17a81390ae24454340823904b6094cad19139111a462212dd11506120bd4161825b035a0cac3638ee084b7074c8c495690d7e594211cd1150612074c3c584770eae0a940c88799046a4abca5542358612074c17a82c3047245b419596512d41080618481d3054a080434f878a84030c240e982f523f60b9435086bf192906465be8191171907f633b8596835f44540e982f50506270c4b78aeb29ca4784195418d846a0614479409f857a27f404f846d0d9e111c3c28441035e0bd409c81fd060e433c18f818d27264bb414585030a12147c2be879f10c50636220818d166a5c148eb8ee307920ef401c937f26ba140c38c944715c25cdc59f41fd827206bc4fe8447013e1e1415e81fd2c02147c5a041fd827206bc4fe8441088e027c3c282bd08da06343678b352e0a475c1de956b0072140c38c88cb1dc6511c570941f167d06364678ae6813f030404f40e584a607f204fc9fd0ae211dc22082bd035e111c17a813904b60c1c867831f0d4e1e2c0c689790cfa4514b4982df013e08049c992ed0916140c28483d32472025c0a8970701c90806150872b0e5a) (ReplayFast.packedGroup 6 0x59f416d83070182037452895ab14ed03761f384492b1202cc6ff87c501ba11c43d1825b162e10ec6fd838f149909ee04c8229003220dc13d8a4f0f12226c550830715f256d213dd3e72316025c88b883114a1099652d87f11569098e15d921a83d31c8451f41598e422b0a05bc78927f902661148019013202dc0ac8a85286e2a442ab81e90bce437c105c0b3150d07a60e9830b0eaa07a452f415982b250dc555884b14ea5a44105415982b2081c131820b10962364324420b83a60c2c8af880704162b42131c5572d22074c49a884b14ba29dc3ff89cd11ba1f0a0acd437156a11241f3815901661a2ca12420b855e07a617d884482b3074c0ac8a8106165a448af8a2d100e579a0acc7230556437c3be80ab117a230c11087fb101e05bc19c827a816f08a400c8099286e02dc5558aa1149e272454240b783d208a400c8099286e02dc0ac88cd0c92296a0acc937145a02c415a90e8816f50dc05b8a5b0aae24d44258a4714920bec0ac822d0572099437795fd115204f6872958914a102de49b80b12b3e0c0486f90e90f8a0a6438c872305460ac488282cb150229bc105822d02b205bc0e18263053a070431485b4813308a400c84c5013202dc5428a212bce201c8729589154102de04c8a39150a1fac40390d728b22a942b6880921de02dc555954f15461474b5e40b7950a1e0ca3f8661016d026609e8a350c2604f451a80990f060c14a3f86450cc22a1c1f384492b1202cc3e187c501ba20ac3d1947d080210ec2a9838f15122a0c2db847110b105fe722973c827b1f1c09e8a450aae200440d82a6827b1f1c3f5880921de46e404c8866816f1fac40390e521ae24440bd817f016e04f23c0d67b0fd519c6571837c898b08a400c84c50ce2292c51795770f8e296a338c7810ce11f1e3c18eee8f031e04acf87c50f462c5c51d478185d20a6205bc55d016d13165428a39149e239455042a79462507c51e4229803208a415384c52cb62b1c553855701f629ac0e983090ea9131655380e114ad0a9e15380fb14d50a9e55382a714822b1c37c8767116220b4abf8ab0854f0064114965b14ae29041148aa7054e2b1c2628a6b0e9f433c53e8cbd2815131652082f1039e08ec37c876711520bdc3fe822b14fa25044218a28854f295c11480190f0a0a9c535897314fa1c8cada8ab0854f295c4428a7d054e08ac39196ad11761f0c3fc87810266082413d43198fe22ac2188d40d2d0d08a654680fb14d60b9c1588311100e4394ac48ab081c31324558401980322a9c8968ac48033038400c8319098a08a452c949f15660c1c57b95b484530c64262822886330c640578a5914862aa423bc7f115650c6605782298f0e2a5a057c7872861006607080af0032290c1148a59151e2394559422980322a3c11490d70efe1df43458723119e29fa114ca43100e1faa00cc2290632292c00c8a84863308a418c8a4f14721fac40390d722050c661148319145e1a44aef4319845219441f4809710162432114c229150a23a4543422993de08a4181c0c3147508a632891590fd6201c40490e521ae1f5c09881330efe1df408480ab0d161c643918a770616455cb36818322be576ca6f81cd058e11dcb2c40af815e0c0c52c822915510c0e0578b8115b902be057830314562a3caf3880721ca1ffc559430381c202bc56b83030eae074c061874f0632201c87290d7026251643be810904ea1c64391850114ee0864484474f856a0abc15588ca815f02bcb4881fb94fe1c8c4da90de815f02bc5429691160a29d446182ab238902be7778ad708be3b842c584751fd6025cb48845f032a1f1c30783d5078e030c0fd8a7719261d3c7718d1b1dba02bc40a47c79dc63b943a0874d0f8d2c16b48877d15f31c8c53a4af78e4629fa50dceed22863ca43a08f2e9197232c50d4aeda08242241d28d9095cf0b1c46582c495c7244c4fe4a978d4e2b8479c4969adee306c4b44a179ab23f041d28fe893fb180c7798220921b52bc528442b87c617f41ed4405880a0acc8f241fb94ee0aac543413d93320b047dc40e1827a03843c5413d81c22a9c5638ac50c9a04f448d8a570d2210aa070c13d13fa243434280e11552560c51c40e1827a243434289fd142e290c4a886551152439486b813128b2502c3be8109158229fc38c850101c22aec38981fa942f27f448686850c9a3b9a4dac0b31565243648689fd142e155c4da8a03940629624dad3e70136504418481d322be4454aff88a916c629b44da825d17d24aba215cf3508563ce250bca9713fa193422f945b15c622a445890d7112a502ca268a491282285a571c64d0aae5a043af8a470dee255a570c69116152a5e0e9830913fa19342ab95ff22be22a4b40875f27ce504404d86f7136b0c244e389b514c2040c53349b58612271c0e98c3d255d1dce0e9965122d645b43b989b503fd280e19a8ab293fb2b2455588e9156926be3098a84827b26bc09e89f981862ad209ec9af15ae04f44d749ef9472456455049af95522b2454788ff126e192209ec2eb135e04f24e1d70d17aa045200dc721003526a62d6812a93430ae4b1549978006046a4c7d11514c20caa459c571116526260ec88ca92df1c84aa9490f9202231246bd17f020d12eea5584bb1dc5234ea75921d2955165e39989d6827b432c55040038b2e027c51c8003150a)) (q (ReplayFast.packedGroup 6 0xb26169932a855f0abc56d8aec855f0e741d483ab1af10a9e6c89585072e3602152d7291b1d09ee022836084cb01b408a425b8c0203e2126c6c3044107ce4fe917083cf1cec7ac41e585a626920edc22b0e4645d20e5d0e521ae04cc09880ab021252f4afb80ae832317eca8e418d8d2259fa00ec17b0039049e385961c823f076c8bb411d85ca085415040e18cf229a2057c30b0ef5028695c82a080870c142b5948500850266390941b28b1023616f823112d5007e16f849c8033006404c80a1003e15b40468789280a0384551855f27ce504441b949d1542164c07b80af149e14242208aab284e1bdc5038555117614c42cc40e1803e02343c494050abe20dc56c80c10f4225640728e57067e0a92057c03d286e0c84b8692692435023600f80af1552023455087870d1e02cc8808aab0e6e29cc45d8a390a5e43bc5b18a63283e2a8c37b94230ebe0b2c322910903ca293a057d3e7012e007c08f94052462507c3c38441023a02bc55980b3099220144918a5914861a2c4c7830c815f155c414864d015e2994177968112fe22a4458868b21ae22543be940b289a1c64070411d956a0f9c08e411fa7ce025c00f808d0f0e38d408f83e70992047440288291486296405981d3061226cc491411d823a2b2208fcab3155a2ad42a986f70c9a02bc3af88a91162435c44a877d0efe502ca2687190d16038653b88df144502362af856d293a164c2908474803f007c3c4808d01c22a8455280b327ce20dca0f8a4f0182298c2a38a75060e098c4a78a2123ea27a451c40e1803e1e2404688370236507c06080e1024e253c18380e50e661c8474440e5816202cc52840e1803e20dc0709437129e0c1c15740e1803e20dc9f3808d17aa03841328a4481c30bdc9f3878927da0c8464d825a811b0234552801f106e2a84527854714ea0c1c4a794d11471023600f808d061e224ca08883701ee0cdc13d81e6811b007c41b811b011a2af455a811f14b5023600f93e70f1250dcb8696792936486a00fc08d0ca6007c5548aab01c2507c53180e50a5e2a8408ec0b314e50386046801f1556194c551941101ee0cda00fc08d0ca6007c0708ac90aae507c0728a6c81c3023400f80e127ce025ca0f882903960bbc53240e58df20bbc4e940e1a83e29bc22f865302b2516445e87fb12be2a044a08a2d0c2e459c55a401fa7ce504401e80f7012e0bdc0468653003e0634057830901c244540e987732ca230a48b58799020e27fc1a181910e7102be41496b714a1007e55d8ac90aa6007a046d3ed0f0e19140468aa901ca326c2ca8441287602bc52740e5a82203dc5518aa515520c843778aa11c6a22dc059868f2d05023604687871936046c2ca811d288a527c353830701c9047608d832127da17643c382f92516505408e80e5849a0a9a046c11b27ce1e1c19093ed011a511433481f30112133ca4d94d50d46093455d8a59023e2aca046d3e706424fb42ec87870aba0be43ab95ad0d06259c04686370a5a505412680e514850afe2ae87870b250abe55a8ac314b6151c54041cb8c9a155c54f897f11521a3c86b81ca854f2acc52c854714fd09363998ae1217a08a63908228844f503c86e96c28397516455740e1831a072c0708ac0839706342ab894d01c228fc49d8ca4831b2ad456194ad157903862ab9459055e22ec51e884701c1049eaea824c814302640c682a70396049c542855f15b22a0c22c8feb012e15b454383e701661324a128a4b0d16074cb28830b14e2502c45d88bf118220ac3d190db014210ec09a8a8906ce042428e94428397049c2af8ad9146a15b45428a870166184c2af878313e60c14a7583e9295651fca5d88b908b6164cb8686cb29c249a45cf81cb1439049e5428275044e50dc54885570abe0c0409380f728b222ec8778b6314be507c00f8a88844f28d44d7855d0f062a1c5428a350fe2292c2248275060a0fa4a3f8c37117202ccb868bd5011a1c8408a82271cd637cc360810b119e29c2113c7570e4e1ccc94c8226855f32f4a2c42a7826e0062152ca5304f71324556425b90661654238956f0d961e841bf8954849b155c8dc8b63146108a63918a7a83cf294452994ad14a9063600c8137150a48b422f8c65150d039623b8a5881c31bdc89940dd8b163efa050c55307ce110c1ff40998142026455380e5158e0374520855701c229f4391940b117622f487787fb16c629aca0f8ab928461bdc164875f0c8a063451482bf14ae079618481d3068644520c6d0d105b62732070c2f701ba29042ab8307219e0c7c5358b631152435c3bf868b01c2295c0e9832b031a0792072c0a101322a9cb2d879114ae0c6452040dd8e9e29ac37c87671152435c06e86f90ece22bc3fb88a921ae0bc432a855701ca0b340e78a5712fe1df4345871911be28a4159948081cb1d9c45887e905e219540f3814f128228a206ed40b14f9028690f8018813302644398aa7158a2ac40508ac70d26295c1f382f501ba28a49b9947314d60394b408097116220b420140a1958a21cc04c8aa715620f9c2648a570612074c152911503a60c243ab82f507d252ac126917f0142298461480ab14e503762ab864d08be185c878944b05de1bdc535941f157102665628aa714821944b138ab080330064114809904f603743c4944481bb03742238a4e81bb0bd43c493e7012e) (q (ReplayFast.packedGroup 6 0x11e2128c55104a10b6623f82d88c9b07dc2368426825747d49f9812a822b017c08a464ba3ea4fcc092460d94aa259452545ed866a2eba179c55505e5171618594b28b2f1554a27447f96f611fa2bcc00315490abe28482ae8a6304dc3f5452f8d020062296c8fd2bd5135e4e080188993007c59244c5847614c204fc23b013d12961858a0e88ff0b7c4f0400d8d1e00320b8c26f02e1110e4c29000886b04e4b8f43138bb21c42123c24706250ff60bd966286f759ec18b432daea62c72179c6ff2866479c2524251914215ea0f6c60725c107a67558fdb09a63f2a0e4cec32122134c8364187a8b2046a0acc59d0885052e40e864282871bdc4e940eb83923f72070cf811abe06847fb408d9d623fc426a900a80a3014411d852d0ae20234afd821900a2165c3cf408d80a21e7c11d852d07fa165a028d41f00a2038411d852d040e1ab40018d3701d62454046866d2356554ca60955d03d90236001808d0a9e15e4aa988630e4227d2070d41f00a2050c07082f30989038647e846d047614b417f8d3f0ce60384381832912b62ba40a54143a83e061a075c2f30af2219487791ab2aa607b4a6085ed02b207a417886d10ec6050c32585c50dbe216c4dc88890d3610d49aa80eb09ae508c23f4187830e0bcc11d852d0af2218c87290d7026204cc3be810901561c649ac96470b5a098417994d704a10bce2a8854d157909465408a7911aa28ca0c3c051047614b417f8d3f01c21c0c194818726b2094412e811b0c9a58c42cb418785fe014469f823b0a5a1c0c070832912b6052c9ac825d0a5e0bfc69f86ef09924d6412e823b0a5a1c0c070832912b6052c32681870a9a0cb453c418786f6061c2b8894903da554c05581090e32238c179860d00e114be185866d0ca91326b8b8339a99e2a1a130c30b030619ea0e8c1850cf50236001833915490146046826113820744ad3886510da43bc407865f099214bc3f58a4500a228e20e8c003154a2b0451f81d115850986046800304c2197e867808d0006155a32ac72d232903862ce859f01c1194685f86a08633587412e963c824f1e64b22408d9dde15c40468319219e155c04685710f16049c3e0464d8ad21a24337408d8ae2197c867808d0aaf165c08d42f38a56021c7788ed71d3a2bd49c5408d847614b418482f3064a08ec296808d26e608ec29683090aae467c10d96510dc1155ea628b750ae21e2c11d852d24221b842ab94392a5219344c08b2a8c9b23b4770408d847614b418482f3064a08ec29693730ae21e2c2b39785047614b418482f30c9a271433c808d14160adc17281d9298a19bc370855702d210443288221030e57045c646518ae25e14455821523ae5b2c771852b09d24edc1c3951311da3c1c7768e9b10ea3b52326c5710f161da4a1c8571047614b418485bc8c7f5bdc4b48c1b13221bea31bd0931d8a134c8374613872a41c211ac2351fb5179e29b9464857b3fec15e8d628b7300e47a145b79ac65acc7fd45a3844208742fc881c8b373f9cb218e3c887711b442c81f7087624922cbc4cd0b2d166675e84d920c50c6618c878e8aaf1b8420c94388aa739dc83c84312125151e2e38635110e195a298c1390a5914be4a88aa88a5b027c2668571120514562298ab4899f1c84a2344c9951e28d44ed8a90867348d453a42618ae21e4c130409f813e046a130c8691165062e28c8a94813f062c00f83390272007c13080032e2e027c2a88344813f567c87288630f8643bc0019717013e1e9cb8f85a308c6142408284812c7a4b5c5d789fb1631098600f80032e2e0984264433982720ce42b880c10f1602c47064339800615c40608339024e284423c80b11bfd0ce6264854d17020ce2264d71f098b23bc4a2418b831609d224ec54f0939062e0c58002893b11743d3418b831609d2230c335179d0d1619a8ab484c30cd4130418bad8e062c00f941f013e0d1428a94d112890d16b8f854d0532533c1748b1c8317007c230941f068a2e640c544618ae20c641a2854d03150d1619a8b92867f1a442504339866a2f32130c5510a9a2f3a00fca47068a04e400f8997027b243c527401f803e5c5c52d81390ae204f4517809f1a0625ecadf833f127a149452980e504c21bdc739413dae2e296c17888e114a6041419c85510af204f4431401f82722c0c00f8461013e1e7c681833f08b625ba230ca59145e276c52d445b8aa215345a7401fa83e1d5c4798a532ea2218c86b877d0e46292415b801f0a590fce31f85b886730ce419f434588b60d143cf849d08c2296c527845d07e6255a230c46108b51276b6383450f3e5c042308477967a0b32230c43f068b0d142308509124e11dc236827511e615841a884812c3a5324386870503ee1f22230d41f098a12742648a5b0aa2118224ec49d068913162628345949628bc1a28a4e898b15c418c88f3098913262298b2e898b15c418c849d2d8e03046fb86e714260ba48da84530a9a2d0a24ec5712d8e3b8c770846d0a5507c60f881ef084911de266833e88b715c4b63865e88b316a477b44478fbe166a222c0172cf1110e31195c8887711b42224403885a136a200c43f14690ffea078a7087cf51643cf401b8a22006a1a1c73311163bb219fc51114a90ce6b1e8926865b0aaca1a431985fe1c2cb2a8868859b2404ad342cb8aa20cb2152c2af0549) (ReplayFast.packedGroup 6 0x1c1e3838e5307123972383c39f07263932309c1bf0c610a9e15387070c261c2c6c1474fa0021ce680286b11fc91cb62d0976c8e4f4d447a8445988b249f208fc21d023e0882159c5110566127a38bcff30d623fd2386d1011445028618580a08cf317c49754579892e15e2333c6790ccd10ae316842b0c611a46559869114a11c2e38383931b391c1e153861307520e446c24613875a0eac30942a7854e56141d7839920c91c161e0930e84d709ac11682c48e0348c44df83628dff0f2c31841458dfe1ee40a2882e8dff1ee437f83a10712361237fcd79072a40d229cc539264d1bee29c93108da3120424481068d830c2c45346a38aba24ca350d0032bba3fea24dc6f70aaa126a34dc7cf0a7e1c5a064c0c91a5236fc0638e048d27294407287368d131674b0b44db88f6573c3d284da8ca3444c328468188de1b6a33ac789282919b61b993908cd33c640698dde8c970964325465f8a5e1184a6885468cab11b4133463b8f1e1c4c2a78f3a8563145415885110c43487c07d461185e25064a11460d8df214422bec3cf00760d8a2bdc1b3272115e61d188110c22146a2bbc9a3060a18ec1f441d186161cb40e8400380062d4a0c6c003031915c600187d48aa3000c41e454f80062db22a6c0032391151e0018a408a5f000c52b451b8006146a28cc003157114560018a8c8a23000c535450b80062afa26bc00314f9133e0018ac4898b000c56344bb80062a6a251c0031641127e0018a28893b000c5804469800611a223bc00315f5119e0018b4688c7000c599446180062ac222ec00316d5116e036805f07b9114e02e95b0887b31ec0d38be48033000c00c4435903a088a1f3c7590eb603e21a2c5d72a2d056e33b815a8673157cab641578c42055c776432d86a2574c3b484c0831306242984317826e26aa188cd5f1c72033477543038ad2028c010865502510b3e04780a8859b3bcc5c342af882e4f0a152c2a5055e0b3457683a120950b361d697028597353c7d680d51b890aa60018b1084cf000c13342519c523eb40688eda84933b9450b87a0848f0b9c12341fd80061ffcacf8b4683570a8c04c40fb800603ea0c5c00310e501e61c380788313201c87287fe830f000cacd4149a1ce567a09ec10b0e5237ca09cc6910d322f5a05cc721013f073c883405180060b3a00fc003172d006e87d826c800704e400d8051000629bc2a888ef14c9000e00f82cb003e000c00d83111501007e001809f08a6007c4738a76813f094400fc01b1522145400d8003003e0c24540809f28c2291204fc09f0036007c3cf85b30e52135caa840038172000c165801b148a1fac40390e50036562455a4003803e006c0a48653030e0bdc05c813d04a259ac22980030ad2007ca5288a9115e22c487290d70fc21fdc3f4877d122228ec0d58a22830f061c2298a86830f094409e4149894604f605c801b00a2007c5488a4505ee59ac4218a2c8173007c185809f0036074c2d984d70a5e258c2bd409f8172260400d8ac9013e290c47f801f040e21c205cc09f08ce02e42a889db235a1a3c51d40b9803627e204fc43f1605006e028801f0036027c49f80b90316201c87290d72b1207f205cc01f013e24fc00d80510172062c403813d21ae114c2318149030e0c9c54a414980a2006c00f809f127e062c09e8453101a20e44a29751155904f6182809f017234fc124801f0e0e1c04194895b029219cc403880d21ca435c41c877d0afa1c64284818915321334ac4813c831357440c484850145092604f8051003e24fc00d818b100e20348728839164615f20c5c7eb03160c5a05cc98100360c3c2bb809f8036000c08d805112ca0b342a78a628037092400d9717013e02e41938a8715061464a6740b98492006cb8b96c50671027e2b882490036046c288809e8037092400d965b003d006e542845d0a9e000c08d82a900a20924182856b003e006c34580b9119e007a124cb0306062a3c0fd801f127e290c0288a6d2cd628ac0a782b313020144536801f127e290c17680430ae2247c7a6811b065a11e4559961d2c7a562437780f704921f0a196cabb0a9a1ea2181c30316060144196801f08ce15dc184893f018629dca308a3a86070c0c028832d81862992181cb03065a007c49f89410606014400f893f00864b640618a22865b2c0c233857685530ffc54291a9118902960e9830b13a20ca40e9830b13a245cc0c280a5087a07fa0c5c2e7146102e633a80b903a65a3c154413d955e0c9c0c5409f860a12ec69f401f803e027c52d8551099d027e32f809f195e1f0c877801f066a2994a528344803f0cb428583e7003e046c0018327124e533c528401f803e5c5c09e401f899a183400f43e7860a1d74196848f0a161ab4657849d0162436c460877f098a0f9c021865f023615e419386731a7e03047028df5295644846fd80330a8d0cb6196843508b6133a21ac32d11f6131423b84610aa2251421a4477995e1f0c87788fb068a50cc532432d88ee142c339971713461bbc24f832d099e153452944cf91de2942196d717195e23ec8728945100e218cba8832d0fd62e4a24fc79f2b7e03dc24f84cf003e259459844778006046c26784768a17142c52c80c30a1629422bbc5710aed197e65790db11825162285cb8111f62aca24fc54d118e11ec285849e8cab0b54986447f8a3e)))) (q (q (ReplayFast.packedGroup 6 0x1104006910f117e2254b0740b7801a09bc2af80b70b1e15b408d8117281e155c39987291182436c08596c301a23b0a05bc0b70032157c05c878f026611942af80b900321e3c099856d057e48c405b843f018a28ec55a8aad0c2a193c2aa88f6818b02e42af80190f1e06ec2b680b7001a04cc0598a7307ca152427080c30e46037c23b40b9801a046c394826f022e155c399810b1d86503c46090db01a25b0a05bc0b7001a09bc05c811b022e1ca408587331d8502e605c8019087e290c006856d24620afc55d8611159102e605b800d04de00642af88370a660304072811b022e042c6f740b785ee02dc0728675136902de006826f0032157c05b8133089e2acc41b85330182046c08b8733027902de006826f27ce00642af878f0236045c2ab87330e42042c06c813d2c5e345a006c0b70172006421f82f7018a28cc00694731429031605b80b9018a003630b800c818b031405b80b90d1e1ab40829373018203943538e830f0e0c740f540c5816e02e434782f7018a297422a94d10d72291c30b96771431031605b80b90d1e006421f82ed018a04140d58b1503d7250454041ab816e4f9c04b82f727da1e1c3229673282a1f8c5244105816e02e4347870d117e115405988950d6e1cdc32293ed1459031635682f7032a053cb5c90ff26863d5205cc0b727ce504404b8a77060e02e4a4f8ab48173006421f8a3b01ee0bdc178864f0fc61a4cb3b8a230ec2299408285a5056e2ab44ae83370222046a05bc1ab003210fca0880f70abe0bdc05b8a7f05de28ac1f081330f1e11ac08d80b9039a03143c38ac9066e2aec291941f0d360d4448c40c588d60c1ca0893e7007a0bdc4b980db018a148c46b40b9a7ce006421f8a43012e504407b80b912e6036c536852305da053c3f38aba81734f9c00c855f0f1e046c21f8a43012e504407b878728b22b2445d82f1066e1f5c55d81eb0c8a1a6a05bc019087e157c41b853301ca046c05b8a33017229220d5c0190abe0bdc55987890a665c5c2378a7712e6046c55a8595060e299428483230df206aa1f0c387089e02cc38b808707c228ac318861900ee35621f0c3e100311c5e00c82f705de0f8641b846f018238ba177d47314fd037e38b82ef01be29fc3d48a7685df0e1ca0893e7007a5cf404080630032021c2af8837243614cc23780e5037e4b941f040df870e50449f3803d0102021c039809705de1db422780de8f531854006476d9566119406fc7230efa436406f42ef85ee03940598309282a4dcc9b8878714ca073455a82ef10051c5e1c38941010d1c06205918c8d671594395917929860fb44f1466f8eda1ea438b4243a31e1c020afcef30762182c121815f239910766aa8d590d6635720afc15f00321074037808b014e19bc6e647a98eda1acc35a8ffc846b38cc6ac80cf1fb906b6305806f0ada2d820afc15f035a011c30582431de60ec412883b3046a261c3d4874d1ab11ea630582431de60ec43d48e2f019a2e323d4c60b04863bcc1d880d917190d0eb1183428f4f002400880848f4b185409947a3a9aa45c2215c42b05491e8630585ff02890f8e0e092bb05390a9615283e302651e463c88fac8f3f35740cc8f7e8f231acc7da478f88d626fa3bdc55d067d1dce03291872772101c8c64767837e241213bc8770265087625e92e10439083613c827704190da61b481328ebf0c2cb32470788d2154441f80012a6919de3908fb68c7f2c7c0fb42ad9a620ad41568a7087bb0bfc1ee43e18e0e393c72c838d1cc50f763c191b2854f0f841538132828b0f740a281328b7b18fc099433f8eba15c43aa86ad01f6487c19f83090b7a50e4324c6452c4e118219fc0fb212e1d743aa833f0bdb10fc00c433f81620cfc2a3457181f6433c90f453b85fa26a225dc4a7159d0a662188f0e826704cc25d87a105321e2454e80c315290afe3c39491057d13e64c496a4826704cc54142998f423bba099c13303122a52099ca37026614ec27c8bb305322ce42d98018853314ec09987a10bd904ce21f82eb0ae204cc4b08b5b05321922304c6770d0115c617384f9153a00642d98299149914ee00c84f9097625d421f8b1b09f206245d645378e4209d227cc0190f4210fc0618b190f4213e2099c7a1047615c43d082eb0a6e0c5440396cd21ca1e841878501026602cc5d445378f420c3c15182b51306287c1168d2d126e2932280d0e521ae04c43be945902121c64280827489fb0fc400c44f9a2b22a52186c5372e690b5e9dc97268227044c16b853b051601acb244113a3461d9c27e83e10ebe13cc27c83e302264a84145806b216a4c5a089d1a30ece13f41f1828b00d6182494a90c5035a0a2c03581130f3236dcb868301061a3d74ab444fd8ece468c27e8ef3054d0d7e1b0975706bd13f6779828b00d6182494a81ad0ebe491c85a811309fa005c25d941105824b1c33246098ece1d7c8d1828b00d636bc3058609054e13f608980f309fa15b425d47678366021c8cd91a315a615ea3b1c71314351d7e25e828b0e661d7c8d1876307c22de43d08eec8ec70a2c0d98e168ebf468c1458387054e06cc45144a380fe021c03183d888ef358406c8fe488bb02cc23b845d029e128a3adc78318691d562678621898a091e00c97170c420064b8b85150a22135c33989a30dde576412344ab812612aa385c2df2c51) (q (ReplayFast.packedGroup 6 0xc4290931d00ba0f047a583cd1e9200b47a680851ea21f7435687270d6a3d6c7a985810b0e05e403e81b302363cfc0f38dc301160084a898f5909b23a8c0798549082227520f3d25b102611f486a95371eb105e67a6868d2382370c79f925b08fa093c0f340d7a63a3d340ca868d1b86035c766402d81123d340428f5107f60f341e0931d1e923d2c01681950d3a1a348e08dc326a23d541fb8192805b02147a8808907f60f047a585e9079a3d2498e8f471e9a05e43468dc3005a12cc13e87270e924ce20bcc0851ea202241fd83cd1e9217041e08f4b006214847a38f4d03861d0c3a48f591eae46849988ea30ae63d52056d3511eaa01562178550806302240188f4b07820fea018c4131e923d340428367028a00c498e8055015a05e41b7c68d1b8505e602a80851ea20fdc0bc91c126a23d540c9c42f07b905e60428f5124b6204c86a80550bd23cfc34e805b01ae4bcc07d82072d6a0b0a056cf4d08263d240428367028a00c498e80551ea217a424e80ad1b86496c25988130d5a1c9c86a91c11e7e49ec23e87251eb102b60188f4d08263d240428367028a4c74346805580ba02147a885e90b8202240ca807d00aa02b443d88790fda435492d8dc30116008400092611eaa5a5c495820702ea3cfa000c00109fa472a056c195010a3d442f485c101120e1c393845506de016402d8ea31e7e06cc10d8f4703264d3202ac5e90b82207c41287ed10fe0e1c22f8525091e0d1a018c413010a0d9c0a28f491e9a02247a884cd0062065403d807d00aa02b440f87ed24b6370c0458799004102b62f4837106d600042248455087101568a98ecc8063022428f84cd082602141b381451ea217a47a48f4d0832383c02a897d262a207c4138dc30fbe00d49c88f3f028201fc32d80d101f6017c08382b31d463a347a3803101d20b0c3cb826f015a05e220cc089099a02147a885e90d1a370c92d93151026016c8ec8f3f06d647042178f54882702241e683fb9a5e0a7e3838f4c8483104c20b8124811302240428f511a5e0eb47a683a71e92006420b8dc301a63b32044c0851ea202247a3829f1e7e15bc1208f48853f02147a88529053e3a8c27684ef1e963d641c68f4924ae1cec7ab429f8dd21d6c14f8f4924ae3d5c37485290fba0fec7ac84e70ec10fee042873b1ea10a7e29480851ea21ba41c68f4b053e018c7ac956f1b861d6c247851d1eb600b42e087a50832133c00a86cd0fb23d4c3f683fb069d1d6e3ad852a8a531ba43ad85288ec3267400c46e9810a3d447a6839f07263d247a59257053e079e0f38f5681130a8c042808884830e347798f4a81133d4404381c300c23bcc0408f4b00760e347a440858dd23d2c1e88d2f07ae02147a683891e9200ecb9e931c810b1d6c1e88d2f010a48f47a382410d9e0224158424187a234bc9c2808587a234bc1eb86e91e963d341c48f49010a0f4469783d70dd23d2c7a683891e92495c7ab92791d1a3d1c13482410a2102161e88d2f114a3cfc01d83d70dd23d2c0df939d010a17e402e8f550442383c70c820908cd0f463838f4d0dd23d2c1e8838f1e924ec493c9317257e46923adc58b1eb51ca63f6834a8e2f03546e1470781b23b32374c3bf258a34bc3838f4d07421ba49498f488e1b00141b14707a58a1c5c69746e9832a492475183bf258a1c340da8f3f0e0e3d6400a87db0f7e09e469783a10dd23d247079279132a269c7464717a72a383c0668ecc8e1b3bcc0e04707877e4892374c1bf019e34ba35dc6cf1eb519e67908f05073e0e2433c8f308d3706cc0da82a688e311c434d44a18d3212820a1c5550285128e25182a4841f073ca2a87ef041d1a8e03b849e8d3714843ad46938aca199a33cd6351e2519d62ea931e8c3711ac8df425b8dc6096a30cc841074918561de83b726dd17362e68f0b1e460e2c77f46138c6a04ea2e6c5cd072e0e8c77c45cd9e120e3477e457d8ab2538a299cfc11f9e0e2c7f4451b9f7e0e5c7dd45178e4252a2289cf7507163dca1c3c3870c3511a61c3851a868f0e1c1a3434d870e0d321a5c38706950dc61c3837086df0e1c1b7436b870e0daa1b6c38706d90e961c3846882670e9409943a7874e04ca1d1c3a3026501de03b813280eb01d40994341868204ca227c44f0265143628b813288cb119409943a1874204ca1cfc39f02650eae1d5813289eb144c09944778a1a04ca1cdc39b02650e661cc8132872f0e5c0994395872a04ca1c9c39302650e461c88132871f0e3c099438d871a04ca1c5c38b02650e261c48132875f0ebc09943ad875a04ca1d4c3a90265106630c813283fb04dc0fe43e18f223ec210ed0fb04390f761c98706873b0ba48884345826e26b20acc46d02b10cde1ea876680a7014c33c43238bfe0d1218ec77b0b990bd627a86e885df0f7419f42bf8baa15f215bc6a3067d0476185811c844f157c8ee8037224d07ae9879635054906ae2ea827a82af0e74099413d9f5a3ecc35a8fb0820b2bbc26984d11d5d037e1ea8612818b055c62740b99d522bbc26a8fd6816f074c17a830905c9003600c80b708de02e455980b3001a0314113811a818b006405b846b037611bc05c93e708324fb4564843f148600342b687010c222aea05cd3e7003202dc20c93ed08d604cc006843f017228ec55a864f2816458c35d40b98d1e006405b846b0266) (ReplayFast.packedGroup 6 0x1d047ac874d1e8e02d47ad80d700ae34bc07483b11e9215e46878e8d0f5a09743f687b11d9a3d4c0118dc3023603341bb92171c1d03a60008f4f0e8e3d5c3a08f590e9a3d1c05a82051d46181c371860f01ae015c69782a5251e3a3401280e900f21eac3de92c9021902d60008f4f0e823d643a38f570e9a3d1c3078f5b01ae015c7a583df054e01f41dc40ad832a104a02cc3851eb1015e0798057079e3d440008f4f07f6016475180f300ae0edc7a583cf1ea201247a680011e9e044c00c8f3f07e2016c05687471eae1d047ac828f1ba501660798057076e3d2c1e78f510bd200ec06b80491e9a00047a7805926d61d1c7ad88231eae2154234874d0e82123c7a38f5925065c8496f8f5307e23a3435a85510922124c216405781ae01247a680f300023d3c7a4817907863d447ad874d0b821d1c3a08f471eae3d6410292871d463cfc2f580570af23a3401b825d0f623d4c1fa86b5032206541c3887b10f221f43f690d510820d1c0ba83a5091e081c05a81072d2e383a0c8c0011e9e03cc0bc83c31ea2035c7a485791d1a018c26541799e92035c0248f4d01e600047a78f4b07b206cc0bc8f55085e0dac40f87ed03da093c7ab873d13163d647ad81911ea5093e0f68f4b000203cc02483d90366035c7a681791eaa10bc1b5882310aa20844208ecd1e92174c1278f4704b61ab4358919d1eb63d4c2d485a70ed219fc369870f0632194a12dc0491e9a03cc1d283f706de454a127c5d301ae03cc0008f4f0e8a11a47ac8f5b091e1b8c95e870f0f0602220f6cf4b000203cc02483d90366035c7a681791eaa10bc1b5882310aa3d3c37e86271e8e1d143a5801908d23d647ab848f02362a4c0444179800203cc02483d91e9e05e437e86271e8e1d143a580191eb23d5c7ad86e304b6093c31e96e32ba61c3a0bccf4b000203cc02483d903663d2406b8f4d1e9e4d047a981791eae1d2c39e898b1e8e3d64409928723b23cfc02d837082f3012400080f302f20f620d9c0011e9e17cc2f785f71eb23d5479f81b7250e3d1c3a58f5702f34b047ad404980023d3c07983d51ea20fec079807d003203cc1f883d51ea20f247a483bd1e9601240ca81b31e7e035c0008f4f0b821d047ac805b0bd20dc440f88270fda1f7c1a3881124f61d1c2478e8d04de3d5c12e966e80930fc407983d51ea20ef47a585e903da204c8ec804902f20dc402c805b1d460a2c79f417980023d3c26884d302f23d62024c0f3077a3d2c0008f4f009213342698e171d45012607983d51ea20ef47a585e907923d240008f4f02360dc402484cb1d1a58f42a641ed81e60f547a883c91e9217040008f4f068e204424784951d1a3d5c12e89ca81e700047a780f31e960e5c7a883911e9a1aec0008f4f01e63d2c1c88f4d072e3d447ad81ed066e3d1a0f6c0011e9e03cc7a583971ea20e2c7a485d522de1d147ac41198ada4632079c38100023d3c2fe86071ea21d047ac40d7899a00047a784f501ae3d443a087470e9a3d647ab8f4701e62c2479f933100320fc42358f4d263a07b47a5805b015903ce266800101ae3d3c7a887411eb21d347a380f309ea143c28c801906a2158408c8ea309a63d2c30383bd2485046602f828f023239ec42640d780023d3c27a850f099a106414f83c3079e3d2c26884d31eb23a8c2fd8519003215842248f470e963d5c99880d6883300047a784cd083200047a784f5003211ac7a684cd08723a8c2698f4b078634bc067898d1c1d10e60008f4f099a10e47ab874b25663d1a21cc4cd26350a7e07980011e9e13d428784cd0a3200641a88561087217ec14f8ea308923d1c3a5931b1ead0a7e07980011e9e13d469784d31e960eec14f4449a3320a3cb4a84c0887300047a784cd08333d6499684d11d4626ec7a540f39a5e00047a784f50a1e13347a887410e8e1d347ac8f571e8e2c2479f81c5170e013400c8a2501e60d447a444138fca2e1a06bc0011e9e134c75184cd01ae3d440008f4f0e8e1d347ab91991e8d035e00c8f5500020f3c1ea8f4d085e118406d86fb266e1b242fd84cd00023d3c99d80d71a5e0f0c1ea931d1e96134c0938ea281af06542fd84cd00023d3c2098f4b09a63a8c00c80d71e920f1c20f87171e99035e014804f00023d3c40a80791eae1eac37190d501ae1cd2209cf550bf60eec25e92e11e9a3cfc707822108660824528429584fa3d2206bc26f052a035a186c30d18850fee3a68f4687a73d6c1b380011e9e3d3415385d506da208c42a84690e96123c0448f5686db0dc41b685ef0bee10c47aa8f3f1c1e1b0c97f43c58d36546a1dcc36700023d3c2ef8089091e11a442891d906e217a42f785f71ea23d5479f83c70d364b02044c6e3011221ba13ec3c7053d079e000836700e60cf41ef85fb1e9e4af43168f57092a4a0440b885508d21d2c26684d31e8e56740bcc28f1d45022619f8714810b174c0008f4f0c5a4af42d48f5909a24a74411885508d2123ca6a833f0e1d00060428f51011200041e98d2f078a3d241dc8f4b009e00c4079c0290b82343c00c87ad07e21ca206bd27b1e7d01f6235801880633d6c0448001010a3d442c58617099e00b6236801880030fec01680891e9a02147a883cd07824c747a48f4b00ba17042f480d7006212cc1c38dc310f621e4346808b0fda43540d98f3f00024a9a018c0d70112))) (q (ReplayFast.packedGroup 6 0xa4c3568bf90eaa0ac490f83e901360294264846305ce0c5440390e503f9029646d85e101490a4e2678293212e030c2334293927e0062101c2030016131a148cfc91fb20e3c6b1427d9e0e3bec1c68f168457366c1c7906e83c300340f0846109ae142ca0788c121b602ccb6141e1a19e14442f681e1098a08ac285423d8a22151c00c8195029e4ffc012422ba8b21be42a388bb0fae1fd487797250a960bdc32f96770d52127c04b823c83c317b42a384610a16006419f85672e2e0be428881fb08aa197c390868f223a459c45d88bf0c1e185c44a849f0d6e19143bc86ef03c20aec1fe41e18fea0bb426b822b03c252320a1c2f1028507ee0fd827d245909ce1f5827285131b8cb4e41fb83f6290c559827d03122a3a0fdc1fb156609f4547958914064394b4888072bce28aa13ec00d099d097ea0f82c084b7355c1c78fbe849f14cc28d838d07463f3210ec2d1256d081675884d31fb107b6016847283cf053c01241d3857605ec3af41c994ce297cad98a6e83670c2c0e99370833b07242cc84d509a23ada0c8c191033a135426c8e5a833b37c46f641919cbe39d42698df282f31514b734177855a0942089cda9074635fa079cda31b520e5c6c6408f9a420e2c68f4059811e0162074cf17074e3bea06bcd890712365a05ac6eb0e5d02b623b8f2c81131c8408d405988160fba02bc0570756055c6a840579aaa04cc7de4027804a04fc0138057032a06fc0da8085011202b41cc81331fae01647ba8fbb0ba617d49d886c51fb237247e986cf2246169c05a8fd1185a17240a98635125e1f2c38e8898815b02142868d3d1aa6358447a873d1aa2358c6af85d527621b14367912319e235742d380ad1ab602d620a92da815b17dc02d813f0b92054c31a87cb21aa0b8438e817681130214012813f0bf621840448d3d1aa6356c02d85f7071617246a893b10d8a33c46ae81530c6a1f2c86a82e102ee1b741378730811317ec1cc81331f7648643678fd8810b02146aa83991f9502161c883ab1aa5015e043805707560e647e589051fb1015e6a9839100ad01667ea873d1fad009e2fe802725260e0402c83ab02663ef44828fc880b335440ab80579aaa24146b140278bfa00940ca81bf036a009c69e80571aa2055c01985cf1aaa4e5467d80590c56167c2e885d31ab6357c03c92091ab901e609f85f100a618d43ec87df0de64d6a02cc1bf0d9e358a02bd2890d5a015c6aa8059225e356c3e88cfb00f2357433a8d6280f310cc2f880530412223a02cc0570bfa09b46db4057a5124ec49ca86c50d9633c467d8d5d1ab6054c88c8052804f06d41d5813300ae009c7b98f770d9e4a22013c19500ae04cc1d580271f7a4e547158059018e371a02cc5fd0d9e448c7e2873d1f8e143427a8059003214b455b840b09e2277202cc4f7003206ec3809634804f009401385fd027e4a242ea86750d5a1b3c3648fe11fbe17c431a85c900b201041b083f10fa238bc02987d911061f344dc865702aa1b743ae86f104761c447f140599b96031c1368e2e80af04cc1d58fc91fce4ec49ca8dd5018e38f2012c0011e9e015c6978023075e0eac1cc81331ea23d347a58f490bfa1aec90c40238046015c69780011e9e012c026804f1d463cfc7a580251e8e468c7a8874100b1009602b8d2f009a3cfc0278f4b0c16012c75180011e9e1d2c3a28f57234e3d62011c0571a5e008c7a8829500ae34bc0148079004a00047a780891eb21cf47ab8f5b0e8a3d1c0118f5101ae015c69783bb0d9e3d2c24580851e7e06549f1402580023d3c0448f5900463d4406b80571a5e0094247846910a2476494e80ac804b008c7a88025015b3d2c1dd80799e9a015c3838d2e804b00047a780891eb21cf47ab8f5b00463d4406b80571a5e0d9c94e8019104e11ac3d98f4d07b60d54012819525823d542178a93155d00960008f4f01123d6439e8f570e8a3d1c06b80571a5e01e40128e8d0236097490e85028113008c7a880d700ae00047a780ad01e6006404486290c4611b405a8a27093e0f6c7a3847106a21d2c4378f568113015c69780231ea209f402b8d2f01e63d2c00c80ad00463d4406b80011e9e3d241ed8029102a079c23580791eae189c04487af091e03a2079c0ad00463d442fd80d700ae34bc0008f4f0fba0ed47a48029102a01e47ab87af0ba61b8c42a80f908d2123c24b894b01121c54746855d05fe097498d92c709f611c494f83e30c824a62056c0231ea217ec02b8d2f00023d3c3ee8195016a3d1c3a5819d1eae3d6c79f85d30dc64af407c80f3076a4b0c9c980ad05260a4440e878323f64b3c10e828904be15f2079c0231ea200047a78195016a3d1c7ad874b1eae4af43678f4d25823d5415a80d700ae3d2c07983d3085e1e2454340b59eb602d47a5801907e2008c7a880d701e617541e392bb1e9a1ab4361836d1eaa2084217861881e73d2c02b8d2f00023d241ed86cf03cd02d60118f5101ae015c69780011e9e0ed47a480b51eae4a0424a881701d3215423440b580463d441da92bd015a02d44a58471263502d695e85592636538c238825d051102b60118f510bf61b8c2e980f900ae34bc1da8f4900520eec7a680d700023d3c044848f08d2214c3f6834d0b8e03647a980fb0cc20a22011c05700023d3c307874d0e823d1c7ac80b5015a00047a787471eae) (q (ReplayFast.packedGroup 6 0x17542ce826d052101d62ce862704da01242ea80751f1a06dc148407580b2189431384790baa037202cc59d0c4e09b42ea80591f76189c2e985d50a1216741368059000601e40a0839900e901e602485d5036e3dca02cc59d0c4e09b4024862508ea0fc400185d70baa174c2dd8195071601340db8f850e963e3a026c1330a1201640a040498c4a189c23c80030baa174c2ce81950092162c03c80b104da01347f68fd507163f12026c5d10baa11d423c855b027205bc2e9804d00ba0fd405f404d8b3a09b423a85d70baa01340ba813307321d2c80641758b3a09b41f885bb00b201d63a58d6480b30e2c24a8d330cba359a026c5d508f2162c2ce826d011e174423a855b0272175c209804d1aee34d46c1803327461f2c86a886b27ba34441039598809b167413684790b06162c23a83f10bae17542e885d30b3e01d402680d302ea375c7af903300b24e8c1de87cb21aa21ac9098eb520a6080c17a41758b3a09b42eb838f1ec637649d187cb0fa6435440c84a9093241d474885f100164e0475c408f811e34944a1838f1e11023e047813307323be2058c627009206ec31284790b1611d42ad80030bae17542e9859f0b3a06540588e39038205d46fd8cf5026638020e0c38107ed05d60ba8d011c2a39447218075009a0e3c06993a31cb636e43e5963500b2435494f92131ce905d60ba81330e9638fa0bac74b19f905061fe83fa816318942e985d10c4e11e402480e500f205bc1fa40798c4a189c23c80490b16189c312800302de0f4c06085d30642000c2eb85d50ba2174c31286270b3a07041c083f71412276417b831f28e60b6c31981ff0886193c05886e6809305bc3128627000612a403c80492a72030209cc093011610a2024c59d0c4e01e41368625095211e42e885d30ee2050423a83f10006175c2ea85bb032a05d48048049057635c46d88d7f1a76363431a803327461f2c3e990d505c2206409c93dc8093012402e8fd91f923ee411f838b006605541e387d32d52206424c8e8e82eb01cc03a82bb02ea417c1c7908482eb01342dd8175202a3d8481e93a30f964354909927b20c209bc3194175809a05041c7908320363d9c2f8863527461f2c3e990d5113220640ba8139869e1bd409c40798c4e189425485d10ba6000c2eb85d50b76065421c844700f236c46d98dad1afe10b469d407980ea033479d8f391e6a01e476744479a12392cb538e571d0e0e3c39f8e61244a3a2221cc4a90ba2174c2eb85d50b76012471e90031f924024803842d806601e220cc33b239d104e6b59011071e405a1fec3fd1afa0e2c6c443fd873204cc81c43fba0a241dc1c78da087ef38c4715838b1c590fd6254878d123a0b448a343d386120c7c25491468423016c10843b9877240fc6ba839920610ee61dc8133071e418a1dccd810716363a09fc3b92085015e272837c800706d40df82710bae17542e885d30c4a189c2dd8195004a000c7de8fe300ae3f6c7bb8d55078649247558fdf1f7a04fc0fd92251fca1b7c2fa89f1002a191c22340038006175c31385d5037e009c12d93951101000e312862707f6189431383f507ee39e49ca83d30006401a1fdc58b08f10fde9ca81b5095208821fac1bf0baa189c1fa858b05210fd6312862708f1096e013825b1f990f8e1c78fcc87a718940da859f07c60f4c2c583d487c749240da82710ba2174c31286270b763f7c7f18eab244a3f942548f770f3a184c7f043d581ca38f21e9d20904410f2694f942c878f1e347f843c39aaa0e3c7e543bd8b12215a1dcd067071e364a1d2cd23071e3c1a1c2c6f90ac509c600c82710baa18941c286270bae174c76e80d1004a0e940df8fc51c563ea4494823f04d229b21d2c5d504e23b7406c8d50870f347c1ca8ef884e3189c1c483a10ba217542208625070a113c21285d70ba616741c3827100490e1e1d0838104da33ec0688d1a84e33f546a981bf036e00d48e78fab1eea3aa411f827114da2e24b8889a0870b189c232437186e20e241ca8d7a86e340dc1d08d868087010c2c585cc86df10cc2178dfc84f709ec257818b8b3a062c007917084d709ac163435986b235c48148395075a406c949902c86db347c1cf8d2686d70db41b583a1073e35b21b6d00f1ad20e9c80f436b9aca0eb480943599ae240541d09028869b0e8477f43479b3e0e548394337866e0e241ca8d7e866f36341d0903c81af035c8358d97071e411a18cd0950742369218ac39f074e364a17cc2f9062a0e5c1cd8d9e862b361c1d7907285f33694855839920f50bb66958f05071e3c4a15dcdad21020e3c82d42a9853e367c6bd83a31b490a7e14f904d075e415a14fc3a7026642aa14ac2951b0e367c1c58d7a852b0a548268399206d0a56099838f20e50a4e7a69565006635d206bc0d720720e546be40d78742035a13ec2ab28cd07f68138d6f072a40620f3c39b1a45062e2cf835907dd03a60748d22814b42b41d690928137026c82a90930742368a04dc09b20920eac6bf409b82ae04cc6cd404384fa010c77f83891e15010e1cf83931df10076a3f809b0a5e010c3c28515243e0cfc154875d0d5a1d54158801d122d010e0c5852f01360cfc28880a50a8e0cfc021830503ce03bea39849e814b268c184833f060a1d5ca5580ef05ca0734288854705da200c26b409b93460c142b5833f0eba) (ReplayFast.packedGroup 6 0xbbc1588515003e487c288968703920d1440382750a5e0c9c0e582c70275009e02880270f25027e92a82d880e70a942e8842a804f00743c54001804e0034039941f0a560004006801d005a099a000c00d00e603ec06680d9000238ba039c001004e0034039851f013e147c230844f016638ba039c001001a01cc00e854f0e260c42000c027001a035c081849f001a00742848097027e0bdc00c856912f604ac0828000827f0acc267849f098a144428c85550c2e0e12081c027001a147c35140d780320bdc42e800d020603ec99f80d70f32041a06bd33f004e0034039801d0a3e1c2425c84b700d2063406b809f813e11e2081c00d0206009c00e82f701b204fc0608309063e0a8c26b84c50032144499f86f901ee4fd42cb8fe30a32027c23f413fa6e60302081c2f72cee0302049c06922f9009e013800d00d7006421f933f0ad20c1c2b88941138e192c09f402780320034039801d05ee10fc370933f10ba027401390b500d601b40818093039a0b0c0cf8225097e0714133862904b5073617b8027087e4cfc0818093216a01b4035885d001a01cc00e81cd0d460d4432a83da839b01cca584103801a025a013c43f001a040c04b802682070034037c9c70612197a013c2f710ba4cfc370800d003a027421f80730586067c38982250206073444081cf06ee01bc01381c4839f5abc28141cd80ce01a414181c4833f1b44039818d06221e6405e8069020e5874b978417010a3fb20c6c60d0989061e28180b90235007617b801d0eba0c94183800d0c42014200ec787030e081c00e87850c92133a0c3c0c10f0e1e142678187040e192400e41878f0e1e142678187031a5a12049d33f10ba4872045c093011622420abc3af075235520a7cd591fba0eac7f44133a4be1a4a089c3af02664162077c1131b45038e1d5839102ae35ca001c631000645ba02cc33700b1037675d84d5210d02de21385e7084a530c1f5819f1885027e04f82df016d027e0f6809f2d5603bc0a7802d08820374071966681df053c04f802d0d4659ac32f40b7829e00b416a80b700ee03ba05bc14f05aa027c0168441016e0374b3980e38d8e074c0e640dd81f6021c07180dd08ba009205bc2e3013e110405b81cd830e038a0a7c09f08c258e426b409f83da10fc04f82f7005a433ca398087093e1a8c11e8208813f07b4b8b84c5087e151c17884610166135c0a790970d32073c107820d013d053e26b81ed2e2e131421f854705e21b8448d83090d8e59440e6814f1006507c28842098a5614b46ab42039fb20e347e4418183020a8209fc13f004907264b28510829314840f08523005a142413a8209040605240e4896504164d2a0a4c203029108264ba80188407080c0f082750bda516445d90ef026e2a44ae78a348407078409b8a888293078413a94590292230c544952d157905260f082750aae1c84a2c934b1dda22ec45e88c30e5a43bc3ca880f10de039446881491522579c51641498e4211ecaa785550dee2a1c2018f1c803f025c90f8149040652acb528209003a0cd400f4149a43e18ec90f94ab05625a94104801d0a220b9c0a44209860a15ac3398c208407487c31d41ff80d205120e0cf6500064c7a0bac5590a4612dc25384b5045d05be25893bc812f006417e80fb0ad204a404b921f2ada10fca0f833f02de133c02884c50a8e146432782f10aaa1d9445887e9113a520c0e6909724220c24bc292ae82df487c867941f0d5a1d540a7c5470a32184426b41419b8a3eb40658e28827f127c082c511029e151a06ed35f27d2059c0b2899301b902e608280b88277021c3518d1c82730dc409f412d858e0daa06ecd511aa60e346ac408f880e011425796e680f318c4001862a80a74174841838f1b61012626c8ea6800709c42ea86270092000c0db8ef300e901361d28efa8007175c13880491e9a000c2ea85d10ba61894313859d032a01348109043213e3e5401993a30f96435403c838104da39948b5805280f3000c13880490ba2013481085d3213e175c7a681950baa410c01993a30f96435431380dc809b18948b585d704e201247a680030baa174c313859d0b760654026838104da4e9c1498079025a023c0298e411cce30cc6f7408f9f0e3e646a281331f264894047405380a63654811928d0266428c912908c825b3e2c82280531c9d01e63ec87cd02aa01e43ec87cd02aa04b48128f871ad2408c7208eb3026618d4104813b203a4894813412d847e365c73480cd1e3901362eb82711e9a000c2ea85d3032a04b43ec87cd009a3ef2096c00304e21754313819501bb3eb47de8f771f960e2c02d886b24f63f6c9098eab04de3f94277959c811f1cfc7cd4079ae72403a03ac3c31f7901661159048809b00cc7d693a31fc501262ea862700920164026807500f23bcc14840799a9a389c0668ed880eb013402480dc809b016402486270c4a11d41f884790006175c2ea85d30b3a16ec2c5804d036e0e042898f78809b162c0ca8075009a388c76b80cd1a8d013602693a700f233e468c812d1a1901e60998e1f019a3b4a026c58b011e013470f80cd1a8101d62c581951de622040268d5107323eea02cc6250c4e11e42ce826d00b201d403c858b02720f8c6ab41398c4a189c23c80790b16016402481b71ef101e6024807901bb06dc7c140b19f220e3c6a640798c4e))))) (q (q (q (ReplayFast.packedGroup 6 0x419a047c02b011e0be41c680f18032034e12080cb84560b849d984b7082e101c064846a811f00ac04782bb0529023e047802b019603c40698f0d07323c92078d3b124f20c1a065d3b11bb60e646f1822f1bd1023e065802b052a0be49d88bf3060e023c1128dac811f023c0d540cb845e36b2064c04501e2449a015c02b067a032415480cb045e36b41d3822f216d032e064802b062a0c62064c02b0bfa3bcc13680c9021a032c0e0822101c9043606485fd0d9e01e2065cd0507423992064d63505ce17f4136918301920c7c107824709be096c03c820f000a003c235828307de19048d7859f13ee18bc4e68a008097083c12d402b80563fcc02580190056032cb1a9183000a5b9c08c840705ed012e01590570bfa006423f802b20ae17f41368e550096033c82140cb99aa328c2ea8696809700ac6bd8da50baa17f4025953306c1012e2fe85d517e658d48c1826d000a34141b18119080e103c6c980cb19e500ae307804b1af62fcc0158d9f0752364c0868dab2242342c0e6820b080e062c77990011a96055426682e70ee615244f384f3107634520e6c5df08a20d840038005106a0b741a140e789ee062c303942d01ce45c4002835e8317082c20383c882ab046c75284d51a29043601587471b3d00ae00c810d05b24ee469c85c309da3454275900109be0b9c5f9860f254233cc779802b1a96279c00a87d90f9a055411d873b1b5649bc3d1410d86fe12d42398daa8097012c14f40e784f646c2025c3ad075e012c84580e7106a244c20b8e71018e378a073c3af075a012c8458ccb05ce1dcc7b481a701ce0ac42408549080e062c1b08007000a0b72073c9bd1de63e7c1578de305ce1334665820b080e152494f84f320023b1c13c80150fb61efc95580c71d2e39c402281cd04d9012e1d6801908de125426682d909d613b49dc90011d823d34ab28ef30096170c0d38f9504f200543ec87db0f9a1efc0aa92ab021a08ec74980e70d0d125600c846f06fe12d484f8473a44a54fa1bfc37f06fa1674386446f84560b84203846f08d6137c1bf837d00225b4a14fc3ad0c1e0a7c821822f20b50e361c690571af60e6c81b438d88e60e9c1c68d8689270ac44fb92bf254202a2248c48b21320ebc6cc448b87520eac6d3447f850601e21c7d061210e0e3c6da445d88ba3f7223ed07d075a363223dcf2307263c5207fc11701fe0b0223cc30b023d035e163867b0589021604280d688ef11dc23c8d8d0722366a23cc3ab073241ba23bd0931b460e5483c42498562082c9e14027804e092215dc22f057510de21b900288df0ac42374473a0f60e3c6d244379ff61abc80343979e023be421b8dfa804f0e5c1cc8026872f354c1cb8d5888e30114183446f85c2129c235446d845e11a2089c5fd00f103be0778113215a0e9c82a446988d241f481e83a71b1911a6234838d073635fa235c07d0a9111a66d4838f20b104b6202812c88cf52ac4fb868488c727dc07e899e88c33ef47e083931f75117e18384ab089911767e5838d1f7909267f48d5707363f3205dc0bb0491108e17382b116510ee6105842508461b2429f823c81c70ee407183b908ba35dc1c48d8288bb0ee41ca83a12065052e07c83290295020e01d8063076e020a229cf7d0332356a121c5d5048511261059148888f01e40018acc86870b9c256408b84420b9c1a1401f8116007a05bc0b7003d110e427801e88731dc400f40438086007a0bac175003d05260a4801e885b185400f430d861a007a214c61b003d046608c801e835b06b400f44139526007a113c227003d100e280801e87fb182400f435f86be007a1fdd47b003d0fde5c8801e8487090c00f43f59242007a1f1c539003d0f7e37d801e87a71a0400f43398672007a1e3c975003d098e131801e87872b6400f43bd92b2007a1d2c8f9003d0e2e41b801e870b2b5400f43818f9e007a1b8c9bf003d0dae483801e825f04bc00f40db81b6007a1a7c5bf003d0d1687a801e867f504400f4335aeb2007a193d75b003d0c96aad801e86434f9400f431fa80a007a188d421003d0486090801e860f477400f42f7a462007a17ad0d3003d0bbe448801e85cf15b400f42e38b02007a170c57f003d0b6628e801e8587148c00f42b38a42007a158c559003d0a4e3c1801e85231e2400f428388de007a138c46b003d099e2ca801e84b7164c00f42478b22007a11fc58f003d08f62c6801e845f162c00f422b8b0a007a112c583003d083e2af801e841b157400f420b8ab6007a104cf0707523c2a103c391072e3c5a05dc0bb1f7e0e9c6ab40bb875e0e8c6a8403995fa16dc01c9451045a02ea0f6d2e1097a08820edc5fd1de609b411041d394762a1c532912b1569073e00f855b0bf219420e6c59d06c501f600f807d0375072e04985488393517400f419f88a6485a0cbc2750e6619da0c6c3df0b7904fe7f5801e827724b400f400d801a007a095c0250aea065c0d18d3c820b1a74b2e8f7a82070a9407dd35f170d02160428d57072a3f3206bcd551fb60ebc04296351fb9025e21784311f6a4704714406f9b5a42841ca908080d73dcc0cc8d5080a3500c579958f054d009e1d78fce803f007c2628019004e10fc035933f0a8e135c07b82f100de0a8c04b85110df2076a013c01f098a1454175921f27a643943ff8460803f00640139717048e) (ReplayFast.packedGroup 6 0x181c1bc81f1002e099406b897105b6030404a41f1832a0e1c32c4157808e058c05d803f0416065417782f507da07dcb77837902ae0b3432c415785de09c41e083de817702ec01f804703ea07c402380bb007e055c0fac19504e20edc1e080350945058605d803f02c207c615984bd170d058e13882090522180c21d86aa82c302ec01f804702af0e140d68b8681eb082c07a40bb808e0ed42fe82710416065405d80f581f242fc331862c81770efc1da82710ba22cec1c2403f832a00fc023833f0176055a05fc78d0b6d02ee0ca935f136256fa01fc195008e0cfc0ab827101760de401f8e11054900fe0ca859d06ea0de401f952905de0fb49d4860b0c0609c410583c1017e14eca4a40bf832a54a417783ed0a8609c405f82c7058a05840fc82872632008205fc32b017e36da01fd3a904e20bd4b6f8acf007e0fb40b581690042092c4ff80f5050e045a05dc195008e09c4158833f02ae019410580f90bba0bd459d81f5047e0acc97080bb097a058c0f88c2915cd058e2ee82f504e206540fa81628177011c0ca820b04e20cfc0ab82b101f2177417a8b3b047e0acc97083c103ea4e4c05d8163a92a09640e440bb832a09c42ee82b102c60b1c05d95450d4a19bc50442b184160ac219fc271041617f41da85d701f20ac61f590bf2a52112a0abc19502ae018c708415782ae011c13882a502be3dea0abc04707820acc25e8f7a808f06547798157068a3d040238f7a82cb03e44bc8168808f06541a28f4102ae011c0028e4502c907ce141820882cb3bcc0f98394808f10fc02340bb85220ff2023c195068a011c0b28259067d011e0ab8345008e3bcc0ca8f411ef5011e0ca83451e82055c02382b1048202ea158c2e7032a0d1403282c5058e0ac42798449298a278a158c345032a3d040ab8047017606541628f411de6489415880c107290d160ab8ef3032a021c5c341cb85ce01b427981cb03e50b3629d82c685630c2c06b4157832a17f431785d702ae0a0c03c4157a58a3bcc595811300ef113c1a64047832a4a4c0ca8083008e105416693b900fa053a023c19501063bcc0ab80771aaa2e1c779819501063dec02393b9133626c403e8345072250b475282b10235055e0ab819501063bcc7bd93b5059a0c9c023899b1362115c1a28913072b0394aa242cd832a020c16641579de6065404185e3170d053e0ab814e8723055c7f4438d8f1a0af21c3c665058d0db621e8030834b0db401281a3034a35621b6c0252cbe353a071c3db01c5055e0ab8d57075a3f6a1b1c20b07ce2d8407c801107d6584a1b0c43908860a22102c2051fe1037606e907886bf0b84204846a840f4c3c103435b841608fa1acc5a12c950d3600c83c7156a003454381cd126e29442d9834794761fac40395b308062ab21a1c28304cd0c5601d808100c2021c0e1831527710cf623480031b690c7e141847486330ce41634315862a046a101c2031ff50a0e1418018862b0b6421142f987ae0e1209fcf5d058644ba04cc01902920e92016c2c704ea18a4160802d064204fc1f482d305a20b5404c86bf13d60be4161834f07be46fc06094ff05ba025415d844d00f60a9a17cc2c706420b5416089eb060e00b4572877681330fa4151802d04ce1424161831701310b76a7f95150e5d0b3e15984bc857706b45b0806d0541052e0fb814a85630eac24583a909aa344a104c2910db1081e104820708f50926471814a8413082478441e7967608fa0bcc2490f3505d60ba81e6809b05e402642978e66180439786eb052d0aa684390a9072a36d214fc20f07850a56391849a84f7083c14883fa84d311940fd424989061b8c91541cd826e2a1a0bac175072a0eb478541a79aaa069c7ee40e981d207341b641e79e0e079c78b41b79e423cc41c98f12815327dc0548306825b03041ea410f836e05fc110410d826e2872076c0670179010603e810d025a09041738111021e03b410781bb077a010418340eda76603b402285ad01460922020c041081e0d8c2d089ce849351a497d424180fa149a096c10d025a4bd48e6412d821a01f412493c3081e06ec2748116821b04b403e87a7021a4942096d783028901f616c81e105b209d4120807d0586021c284812d04d2507c202412d8032183c3d281fb0506507c09642698ea651c444f424185b202220e6c0e9075a0d3203ec2c3094e12dc03e82e30376073403e82c303760b8c25b84a704770ac495f89f70a92010416741cd88920d6c24941759a4e0e4c690407d80fa12dc19f407d803205d403e82e1133905d60ba84b7096a56fc9af823b02ea12dcadf935f096a0b0c0e641c1848211f40e083951b51090684d906f0736366a0bac4b7096a0b0c8c3817504770b1c17e826a83830e4c23e41758586021c0ba81c0839b021c13481c1880a0d6209cc6a724aa028203ac13900e9062e3908a8a82f30e1c1c483a11a4105561c4839f1f9d04e609c83890742354a09ccd51072a3eea004c009021b00d411340d9adce01be020847080570554086802b011e04e406c839507323304845806f05c605e4334406f811e00ac03740d982aa00ac047906701b23c320bcc04126525b9c25d92a082ab00ac0478139021a361c6c98391068e49e45f980191b5a0b8c183804102f10436047802b021a361c6c983931b49043608683ad072a41ea086d0950736)) (q (ReplayFast.packedGroup 6 0x3d3200fc1950026010403e93b9000e082c0d2836d003e2e1c30281f70db60a4416282c725de0a1413f843f06720bf409492af023a4d1a00fc1f30daa0b1ca6294688027065400f802900564a442ff834d0506004c003844f165500ae0ca801f00520a0c003803f00e9007e0ca863104e21bfc00f8023058a004c003802b268607ec018828d0f424cec3a7403184e2001c01f83f1165600c43228032806300c422986b1009d00ae0ca8631056614dc00fc195003e18c2009c02b06460154009402b80aa0654003820b050600a401582410d920fea02ac6450bae065402a86310c5a22ac0fd8271056617ec044873880ab01f41418029277210949ba81ef2af500a614183cb013d004e0fd8055000e00fc0ca86ad002601ac02d8fd11efa00ac7f982710dfe3f7c2128fc302a200a47ff85cb23f901ae00381951ef618c415981e10045016e0ca95290bba4ea402d938702cd016e0ca807d000e19f402d8631272e0acc0f095290f1a5a2a02dc1952a52001c01f80951b9e0c9c06a8fdc80271ab402a8007007e065430781a11ef602547be801326be1dac8a2809703f101560ca807d000e00fc1f88d531a7a356c02d85dd2a5201ac19393b926be0f2c33e866b1ab21c3c07080550c021cec6b040978b6e0c6c05f40559ab235546ae841d00a901ae01f8007032a02540358283013e01d204ac14504e209da035c195012a18c2019c6ad0882038c0a28097032a18c4018806b0b9e4e94019881323b2114c99d85e50142354c8fe8d3c814306647ba80392a49025e0ca93411156356c7be85d703320f42027c79f0061008e04b804f0046028203fc1950279008e1388007032a033c03f91c104a2068c0d48023064608d2067c1fb000e00fc0ca80cf030a060c075813d828a251c0d240eb832a0c8c99d85b1004a068cb298fac819f0c2c7bd812b0b8a087c2eb85fb1039028604b8271000e1a9c0508aff019e07ec0608ae11c6d02860278271032a0284a8d8ba101d6101412840eb845a0bf4b7440a18d4e025c003803f04e205140d280a103f60f846e880d501d502860ca80a726bd025e003803f04e2025c050811f0d4e09c40ca8007007e013c04b84050142047c03f91c117b208b4185821505fa0b9208fcd5d1aaa10bc6a940a1856a2a1a04bc0071a9d01fe0ca8f7b279a04aa027c195055a01fc1388007032a3eb40278fb5059609440fd83e10d6256bc7d995290255013e1388fad007e3eac0038d4f07e2065459382b3009e0f2c0ab8fa90b76175cace8029069604ac7db8813012e17cc8ec9524809f353c0278fad032a06947bd8fb10692025c09e855080ff06541568271000e00fc6a78fab1f5a01fc7da8e7928be22ac7bd407f885e033c53b817114a101267d580491f6d001e0ca81cf000e01fc04380a101764bcc08f865b022a00fc0a083cd06a203b497b86d5083e089a0a0c0a1032a073c04380bb007e05241ec411f84ea5c5c32940bb839e058c04f40a1832a001c01f80a1017607ec32d8087039e0f641a886a7044e041620f866e817706540e7820b0176096c0508087079a2cec1f182ef2a5200d49c88afc817702ec03f819500fa196c24680a1020a07840ca81cf0cde0b8c32d807d0416089c2088c30820b001c35340bb832a001c9798087079a02840e7803f14121a9c1f88e331c6e38ac71781931c5902860ca8631032a058c0e783d7017602841eb8007032a01fc01f868d257603d632d811b022a03b6072819081430f5c0ca8163039e082c2e881e6813f187431180f480ff01fc0ca82b3010d01fe1738195039e0d6a01bc03706aa00d4569890b06e656fc139842480bf0a7491081e5013d001e05080070076065401f81cf010e4e4403f8b75079a0d4c110805f065206c413a80b908f257e2050c309000e00ec0ca803f010e4e4403f8b75079a028402f811f030d0286148843a800f06540e7803f000e05840ec83d9003f0acc0f0400783b200fc0ca81cf02c20f6415983f1000e109401a868d2c424e44110845b003e4bdc050401f858a0ab47d88fa91f5638a47d6813d08620f72003c1d9003e001a01ccf75085e3dfa003c195007e05840e781d907b2001c076807d043a0414162830b045a050403f85b90bb21c3c3b48038828306540e781d9007e05841ec82b3000e0414162822101da116c97b8260820b001c0ec803f032a073c0b083d905661a74b6d8e1103660ab40cb40ed832a0b1c0824007832a073c0309621000e03b41638405028103b6a629390800f06549c8800701d907660ca808682c3073c0b18160839f09c40434163879e021a0b0c16102ae058c11083570bfe0c2c21a416384161a34212844b0a7e0be412d86c90c61058610585d116761094346962100c208840b08f6504b5058631181ce82af0ca40e7401f803e43b205dc3df0895020e6a984d11ac1011e110830b043e0b7c0ec914112e100fe023803f032a020c0b0409584e2473201fc0470176065404a8157007e07c40b183c1170d07c620984bc8363082c1b8416384e20f7c17741578bfa0ed499d82f4812b02ec0238271012a0ed41df83b8812b02ec023815706a604bc1ba860b012904be10580f907d6193204ac04702ae0d441a980bb04e20254af081b106c502560238163032a055c041803f0cb20b14163822d06a20d4c05d83b3025e1c3c1aa840d03ee) (q (ReplayFast.packedGroup 6 0x43ba800500460d34227906e800b000404381bd062a1dd4001820524ae09a4b4490288007000401d973d0102021c07882830622105c19082d105aa05f40964001802a007c11580050b3a000406588970249000600a801f04560b840dd80010c1e000a000c01f002a0a0c002822b05c206ec75880110002000e234803100d2485c722879908be449a000c01f050607ec089800309520bb41c780530d1e1c840e68001023500462d48019000e07ec6d48d7f022612a42ff80b11b1a0cf4029868f04f20142002c015003e08ac14181bb00f2009c234847506fa45c416c833500220014205912680630a0c0fd87a51b523cc40668e7c804f007c0788014803f005400f860f0382009c02b8d9b073e35fc30781c100aa149c2758db522e249bc0184057874e0eb4824922521521ceca9890a680ab0dac1be4027803e183c0e080150376181c02a83a7075a412485480270401015630781c10c0e06ec6cd8db5073e35fc01380318e7636ca013c59d0b5212d4a6a870f0a4e0d741068443081a4eda00fc0151d62007c6cd8da9006217fc2fc85fd0bf601746a68db1066e3634154842f234a136413c807d032a009a018c01f1b5200c46cd807900ae3634136801f1b5201e403586bd1b62366c02a8d0880d7007c6d480311b3601e402b8d8d00d647840ea406b803e36a436b807880af0d9c011833706d64692018c01f1b52005403c8d9b0376015c19b8d8d0062008c27082e725425a2a02bc0150416015a02ecd9b0b5217fc2fc85fd0bf6001c6a68db11b1a0aa413c842f00a31364013401f802a06ec758805b2136017493c8e9500320144837806b215200c42d485ff003e48fc7ce403180a2217c01182e706d618fc018850680d706ec00c805120de175499285fb0006008c173836b0c7e138495096e7277242841b08de102b63d340f1886f148a28f437b90a680bb01642fe805d04da02cc7364065832a001c2d0862e80bb01641a6811280b701dc134405780ae096a02ac4330699005600a84770136015402d805d21360eac6d4405d875e0ea46cd405b88ee026c02a80a51b450156b1a82e706d608f410591a4802b06ec758805501de016c6d190ad073641e402e90b3063e101c20a84171de6023c6f28fa1034200543ec87cd02a6031c7b58e77064e0464489405d9b460e6c02e907880b7015402d806501e60ebc1cc907c80cb03bc02ec1bb01cd016e02a80ef1d62016c26a811b05ce140c92e832711d60abc0478ef300ba1d046d4405d875e3dbc6f38fa50b92078c129405b9b6a0ebc85c405580aa0a0c02d805d0236010c00190b280bb0a0c223405b80aa0a0c75884d3088e046a02ac2830226111c00180dd023501468c19635000a0dacb73404f80ba07fa021c4d909a23b22020c267001e0dfc98780ee807f021c254810f025900e603691688067106408d8029000602e2007c00f005200e419382af11d609d40fd85ed00662ab40e680ac8073003c0148311082a105c0fd85ed04ea00a4a0f947f1b9a074c019c36921020da48808f671bba23040f190db0ffe28d2007c0330a4e06ec01484b7094e09d4007803905c600fc1b481cc807f09a48374039a57e4a8411d400f806606ec2938029096e129c0ba803b0102003c0db82e3092500ce29381bb00520b843b040298052093c1178202805311840aa845c804f49ec933821080470d341b4811a80430d9c14180430d860d341cb83890b55004e1b4834c8017002c5c38195000e004c15984bd028a069416382c5051a1dbc14587590416008415e82e30046106c0648338804708c43ac85e70daa1bb49318257023900860a282c7058a0a3414582310eb2107c36a926305fa0472009c2a729d2082c0d684bd0d664b0a005c195000e0d642d0800b002600840af935f0ed600cc00382fb0eb216a40ca802300fe08640338176804708e41624021828a0b3c2154013801606540038359034a0b1c162828d0026008c1c681830ede1d642d785a90e060adc18e813305fe08dc25e898904660082011c013032a001c1ac81a50eb216bc2d4818f001e0e340ee82ff15d5004e0ca800706b20e3438191448017065400383590b5216847bd82c700160acc05f8703228a004c0a28b61000a05a45c34013832a03ea005c00b000e06541ac8f7b058e16bc2d480bf0cfa0c72005c007032a0d640814007832a00fc0038013004e002c014827101c60a9c2ea8b270c5a546c0118953058a00e49af804701820394aa04039858a5a34019c0c1014e36da014c00b005100c6b7d85e68017004c1058283047e004c005803f000e0a0c015c2e70109002e0038013007e0a0c153861d01c61754097840f029603e40fb835502760d34013820b032a0dc4133872f0d860a4c32181652dae0b7c16d82d5005609ac01880d72dca2cac0058e13023600e40cc808280630a9c8d18ba101da046a015c19502560a6c028402783c2104c0138013032a0784173863105220c92014d399004f001c009803f054e09c40134013800e00fc0098029028a09c42364029805209c40694029803e0acc0f08029003e00ac0ca8319004500a60ca801f0056008c16282c7045a001c009802906a64ac49d48255170e2bac14592ef050a467c1f98007002600a436082bd0aee1e32015c149003d00a6032836c803f004c0ca807d000e4ee400f8269034e) (ReplayFast.packedGroup 6 0x49c29f853d044a0b8c09080070c520ae4389921d126227dc01b815904921d8c18b80e5026e062c7424017a872234a009c00f0a7e14d400c8271121610842138353014e004c00b878d29560c14a1c89a307f2041c16082c7051245b43cc801bacda009200bc2e3001e0a8c1738275000e18a41498017054e0d9c00a81370aae0ae45898516802b0b9c13a8a91031628d400a8a88802f001c007850501220d34173827511920312009c01904e214d429f842104ce0f2c36d85350a7e09c4210826707961a840fd400f8a7e006c014800f0f6a0062007c01b001e004c173853d003e559c5bb8016803f006c0078029000e01ec009853f003e12140518428803f004c00780290036007c133800700f618a417382750a6a0a4c231804f05ba0f6404880c4809f0b9c29a853d0f7610b45b084c10b5209741894029803e006c29a853d002614fc1338121065a006200fc0450037003c1739323261e007c007801305ce4c3c13a9323005205fc20c85350a7a2cb42bd8267040e507c160801b02420d3401cc44f03d1006e1738535052652ac18283e9245a04e408288f08027003c17382e305861064000400f8072003c17182c30001003e01c800f044a0004022800f801e004c01c82a5009e006a023c2e70a6d006e15382e706fa244c13a801b000e238c07284f513c9006e15382e7260e0a9413a8121003644bc1f4400f80260b9c00782a7054a013ca16400f85ce14d429e800f285a181c1d8927d0981003e1738283044a004c007804584e20062009c03905ce14d429e80130506011c022931b0bf64864260404785060eec0894045844a0b9c01f82748027097c1738013131a00e402280e30baa030402883c5003204ec03c84a9008d01461858541000e06d416482a105be1292022c2e7002626340718045000e18a404240458baa0142009c2e70a6a14f4009872d263613040228051a2de013e1a88018808b0b9c00981790a7a14d498d84c1008a1ccc1468039000e18a4a1681ab00e203f4181401380720b9c13a804f01fe0b1416081b500a6014430f862900260df406e824d01d90146944805080a714d429e84c1029a130a028c0710032028cac0404f80720b9c13a804f003201440ce813b04d1014629a853d02264a24260853f07024a6c06d404f85ce001c30f8629015e0df407640438c52001a002c005044100e600c82e7022e0a1c140828f0072013c13a813b00860b8c17087210551013e17385fd0575010e01c82e7022e0a2c093813b0057010c112802a8087099c14184a9044204b201cc2e70032010c01c83511d4a0a9c00fc283003d010e17182e105865e0c0e0403985ce14d429e84c30072063201fceb101ba134c02190b2806f0b9c4e1401785ce14d419d9567022a005c054403195222b2c51a402583f603043538ae101ca38da00ac50f09b5001e018838b000d002e2d5836f0532381a004c0632c49001e00c803105060024003808727ae002c15983f50176005401b83d927220d4c5024015810e1dd403183752c4207dc17a400780120a7c018800905ce083c14181bb000e00fc19280010396138c02c841b25221a7c36b40078062001c0dd810d00120b9c1078283004a03a40ba801509be4a84094403f800e002401882830d86076c01a810d009900d60378242804b0a0c0a74007801200c42d983c70506001c2d085a9009e002c14f862f034a0b14163872b0aca1dbc3f98338801700240188283010e196c9eb83f500161dd403180a32c4a0bd416882d50d7e088a005c08705661d64173848708920a0c27f803713c655aa004c0310b660f1c1418275007e00d400385a10b52013c00480650d8607b4005865b02c648ecaab80a30771002e01a834d050604ec012811f034624e45488a3502862a22004c283006216cc01a80070b42013c004800b048219c4153404fa92a53140b44035806a0d32004c0310b660d340048035943a062450a4009806216cc00385a10b524f7c9eb8087069a0a0c00492432b760edc0274009a7ae0d34141807d006a0024027d39100a100fe1a68283007e0d0c02793d7006a166a028c025035e075c2188f7503363f3a027c3d305065a2c0ea809d027e013c05e403f8506083c1a1824104b60f2c1df834d05062cec9a08fe7200e10bc7ec403b85060fda01ac3c1010d00c6006802f869a00bc07281370bda292c2508a34805f03041a680b31bed009e32d8114803f0894007401b83f609a484789ed092213541d78ebe802b3bcc16882d500360872008c2e7041a091ca5d947f0bb20c14000820d0eae0b6427684e9066218e43418409082201642da8122800b1a9c8b6830b0b45000e2848a3d14660a545224001802200141418003000207ec00c820b1ff63f2410183a312ee4c3c7f8843709be0d7a008c00500020a0c01f40058006000413383e30032082c22583fb006a1c1433c81e12e7a166c0e64003800600043ba8087000a06fc7ec8ffb07263f9a002c001007602040308087000a000c008836b057e070a008c011000200ecb9e800500060764758931d002a495c293848f00b63a5401790a6802b000c13340118032000c105801107f600043ba800302364b9413486368023000401d973d0eea0014001834d002249e4186855309ea046a008c001010201840e18086800b000400281b9010d001600193b906d6)))) (q (q (ReplayFast.packedGroup 5 0x9d439080151dd9002e007801501ca011c004800503f61df456b88c11186436c40781312bce0424005817b0166288a00ac0b30399003e02396110012001409a810900320094005817b030616942028e2880170b9c02f4009800a0b9c13a80c1024e002c00784bd001200549be94b7080a0122004c0050182003c10d8009050639143cc8213042e1edc03382e7097a002c29f8535224e00641149581237e266404081fc801f002c17381270156001413a829d002e08a43be88c121b65b0c007401785ce02ac9a58274802b0b9c055827500274d2c1738275245a07343479499001f04dc538400b85ce049c72280c1000a1ccc396830b0016004c91081e52c5602d42fd800f2d1e05b40e3962f0641003e17380050e66049c0608013244202d42fd830b2c561cb438c8e4501562dd40b58659001d004e00282e70e660304093800b00121cb438c8e45015606140bd81832722546c62281a5001f043486f400b81820b9c399830b04360a5a004c00705ce52f44f581270e150016173800f000a149c13a800900160a0c1a6801306fe07aa009c2e70a4e004c20c80388027038c06c82a680170b9c007852702421e34020800101be044c31881b5024e00aa004c2e706620024005822503d600cc071400b8012099ca48831080130a0c1498266800b003c00280090526526c2228c36801317b40078013000a0a0c0038629002e0b9c00482e30d7e002c00a86fd054e2b4c7ae85db06ca01ec2d2802c802b003c00280130506001c314801700120b8c35f800b06ce04dc00a400b800e18a41a6828305ce002c0d6808b05721d8c4b68dcd29e500260028283001e004c0038629002e0a0c0048eee802f14d43cc8e45224e3d74b2b40099fce034471e4005802600142f6868905ce277c397827513ae48b40e6868f003d001600282e30026003c173949b29760b0416388d32cf253543cc911324fa006a002c013001e0b9c002800902420fa47ae86fd2a22005c0f68024802f06b409083e90bfa067c11080248013004c1388009060a0c0434240098a6a004c1388467044a001400782e704ea0c84004949b2976234ca6a93bb1402051c5b0803e801300f400782e704ea4fdc578872f002e0ae490e8a0116c202e2002c045001e004c16382fd06423d7419c8101058a0b9c090807309464f5c3368009065e4aec00280f4802f0b9c13a81170e660232009c01305ce045c1458127002e00a415c833904b2009c91b810d1806288a014c00f0026005c29a82e7067639bc08b828b0a7e0b1c90e89f7006e09c421080db2bc60f2c1e681c4803f04dc0184017801e004c00b853505ce0cec7378117051e) (q (ReplayFast.packedGroup 4 0x6541798341069a113ca688695149605cc0bd8f988017002c009c2830012000c13d8a7080170a0c15981bb05ee001c13182b9045a057417e8339002a00ba004c13700020a0c004834f05b200143298019001610fc589837a8017507c004c0010016001c14180190132082c1d2825b0a4e004c1a6844f1e0e005c15c822d0a4e0a0c17e833900120b5c4948020802f000404c8019069a113c00282830e263c744468189087e291200ac22d000e0ae40bd84f913c64882009c20b09be000414181bb069a113c2a480932b51002e0008283041e08fc187801305b2507c4cc82290015004e0018005150229e4175954f196222d2007c2910095000e000800305220a0c025400982ea00d4026400380120aac391800b00020a0c17b826f00320e941558005087e000c174827c801700040028019074a142404c86530a4e0e743a8843f283e291437c8a30801300041378005003202641d287230a120024329802307fe22f43ca810b09b900260028a9100320a0c17b8a89281622ec87795cf080100160008283041a0a4c12d400185ce0784005834d0166002c004800505ce09d400c83c728b2230486d81350212003c17181490001003e1a682e7001e010c1b4963509ea396a007c2e71c92391c3968adf08b1002e17382750016004c173800b0e66) (ReplayFast.packedGroup 3 0xacc13880150cce028c0044011803a2ad2005c719001659b416340038006004200bc00303f500060008244802b00041c1401380021522007c00303f62a4454387371469002e17f822d0eae074410c91fb063a0a4c0994009841602da003c34d0d210016372816e80070004141800f0032000400280091522001c28480030ca610fc04c8a350046149c178941f14be1be442489d2800f000401d400380020a0c1fb828305ee002400280070a120acc00587130026098c54889ab00322a242f68a5f146a50cc45490d70efa1dfc38c871b0e3e000c07b89b703920c1c05182d305a204440c04003800e098c00482830006))) (q (ReplayFast.packedGroup 2 0x73400c8a3b127e001c07290e08003077c0088ab5039a00240008003150e006400b805b05d214c43d2880704fa2e0420186b921ca435c456813114ee2944345877d01560424185800b0665002608d81cd0f022a1a000ca87056614c440390e521ae0004098877d0a86122424381090e32140c1ba83770032) (q (ReplayFast.packedGroup 1 0x3400b80190bda1154506868f001e0f9435c87572956589c00987a50c8a104c00289a28007000406180168003003454381cd0bda0d1c55a8001003a) (ReplayFast.packedGroup 0 0x41e00040598003026e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34740 : (runProg 6 (evenMask 217) (s34740,get4 s34740 0) p34740).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1.H1 := by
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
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
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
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
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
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
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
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
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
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
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h8 h12 h15 h24 h60 h63 h64 h76 h78 h79 h80 h88 h103 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u29 := Z1466
  have u93 := Z1467
  have u31 := (R u63 (R u29 (R u15 Z1569 15) 29) 63)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u15 Z2398 15) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s34740 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3594,(R (R Z7680 u24 24) u88 88),(R u1 Z3 1)⟩,⟨(R Z1144 u88 88),Z4679,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1947,Z6084,Z1947,Z1947⟩,⟨(R u113 Z2612 113),(R Z7075 u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3810,(R Z7790 u64 64),(R (R Z189 u72 72) u76 76)⟩,⟨Z1389,(R (R Z5000 u12 12) u76 76),Z1389,Z1389⟩,⟨(R u109 Z2110 109),(R (R Z6484 u24 24) u88 88),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2782,Z7168,Z2782,Z2782⟩⟩,⟨⟨(R u78 Z502 78),(R (R Z4106 u12 12) u76 76),(R u78 Z502 78),(R u78 Z502 78)⟩,⟨(R u93 (R u78 Z1534 78) 93),Z5403,(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨Z2238,Z6741,Z2238,Z2238⟩,⟨Z2978,(R Z7449 u80 80),Z2978,Z2978⟩⟩,⟨⟨Z970,Z4475,Z970,Z970⟩,⟨(R Z1814 u103 103),Z5675,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2467,Z6848,Z2467,Z2467⟩,⟨(R u63 (R (R (R Z3237 u31 31) u47 47) u61 61) 63),(R (R Z7575 u24 24) u88 88),(R u63 (R (R (R Z3237 u31 31) u47 47) u61 61) 63),(R u63 (R (R (R Z3237 u31 31) u47 47) u61 61) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3645,Z7707,(R u65 Z34 65)⟩,⟨(R Z1197 u88 88),(R (R Z4943 u12 12) u76 76),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1971,(R Z6232 u64 64),Z1971,Z1971⟩,⟨Z2664,Z7099,Z2664,Z2664⟩⟩,⟨⟨(R u78 Z290 78),Z3860,(R Z7811 u64 64),(R u78 Z290 78)⟩,⟨Z1412,(R (R (R Z5021 u12 12) u76 76) u103 103),Z1412,Z1412⟩,⟨Z2160,Z6548,Z2160,Z2160⟩,⟨(R (R Z2834 u103 103) u127 127),(R (R Z7306 u64 64) u80 80),(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R u78 Z715 78),Z4294,(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R Z1654 u88 88),(R Z5483 u103 103),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2273,(R Z6784 u80 80),Z2273,Z2273⟩,⟨(R u63 (R u60 Z3005 60) 63),(R (R Z7467 u64 64) u80 80),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z999,(R Z4524 u103 103),Z999,Z999⟩,⟨Z1831,Z5745,Z1831,Z1831⟩,⟨(R u113 Z2508 113),Z6866,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3333,(R Z7617 u64 64),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3691,Z7742,(R u65 Z68 65)⟩,⟨Z1323,(R (R Z4961 u12 12) u76 76),Z1323,Z1323⟩,⟨Z2030,(R Z6316 u80 80),Z2030,Z2030⟩,⟨(R u113 Z2726 113),Z7120,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),Z3885,(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨(R (R Z1462 u76 76) u124 124),(R (R Z5043 u12 12) u76 76),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨Z2183,Z6612,Z2183,Z2183⟩,⟨Z2869,Z7372,Z2869,Z2869⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4356,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1726,Z5557,Z1726,Z1726⟩,⟨(R u109 Z2320 109),Z6808,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u60 Z3060 60),Z7490,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R Z1036 u88 88),Z4568,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1853,Z5797,Z1853,Z1853⟩,⟨(R u49 Z2525 49),(R (R Z6945 u64 64) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3460,(R (R Z7646 u24 24) u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3756,(R Z7768 u64 64),(R u65 Z117 65)⟩,⟨Z1353,(R (R Z4981 u12 12) u76 76),Z1353,Z1353⟩,⟨Z2047,Z6416,Z2047,Z2047⟩,⟨Z2762,(R Z7144 u64 64),Z2762,Z2762⟩⟩,⟨⟨(R (R u8 Z377 8) u24 24),(R (R Z4079 u12 12) u76 76),(R (R u8 Z377 8) u24 24),(R (R u8 Z377 8) u24 24)⟩,⟨(R u93 Z1495 93),Z5357,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2218,Z6680,Z2218,Z2218⟩,⟨(R Z2916 u61 61),(R (R (R Z7426 u24 24) u80 80) u88 88),(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨Z926,Z4429,Z926,Z926⟩,⟨Z1761,Z5613,Z1761,Z1761⟩,⟨(R u109 Z2360 109),(R (R Z6827 u24 24) u88 88),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R (R Z3180 u61 61) u64 64),(R Z7530 u64 64),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨Z1102,Z4616,Z1102,Z1102⟩,⟨Z1869,(R Z5972 u80 80),Z1869,Z1869⟩,⟨(R u113 Z2557 113),(R Z7015 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3510,(R (R Z7663 u24 24) u88 88),Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3615,(R (R (R Z7686 u24 24) u64 64) u88 88),(R u65 Z21 65)⟩,⟨Z1167,Z4694,Z1167,Z1167⟩,⟨Z1953,Z6156,Z1953,Z1953⟩,⟨(R u113 Z2616 113),(R Z7079 u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z3820,Z7797,(R (R Z193 u72 72) u76 76)⟩,⟨Z1393,(R (R Z5005 u12 12) u76 76),Z1393,Z1393⟩,⟨(R u109 Z2122 109),Z6500,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2786,(R Z7172 u64 64),Z2786,Z2786⟩⟩,⟨⟨Z512,(R (R Z4115 u12 12) u76 76),Z512,Z512⟩,⟨(R u93 Z1581 93),Z5421,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2242,(R Z6747 u64 64),Z2242,Z2242⟩,⟨Z2990,(R Z7454 u80 80),Z2990,Z2990⟩⟩,⟨⟨Z982,(R Z4484 u103 103),Z982,Z982⟩,⟨Z1819,(R Z5683 u103 103),Z1819,Z1819⟩,⟨Z2475,Z6853,Z2475,Z2475⟩,⟨Z3310,Z7582,Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3671,(R Z7711 u64 64),(R u1 Z39 1)⟩,⟨Z1254,(R (R Z4947 u12 12) u76 76),Z1254,Z1254⟩,⟨Z1975,Z6252,Z1975,Z1975⟩,⟨Z2673,(R (R Z7107 u24 24) u88 88),Z2673,Z2673⟩⟩,⟨⟨(R Z296 u72 72),Z3873,(R Z7817 u64 64),(R Z296 u72 72)⟩,⟨Z1418,(R (R Z5025 u12 12) u76 76),Z1418,Z1418⟩,⟨Z2165,Z6564,Z2165,Z2165⟩,⟨(R (R Z2838 u103 103) u127 127),(R (R Z7334 u24 24) u88 88),(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨(R (R u78 (R Z721 u77 77) 78) u80 80),Z4308,(R (R u78 (R Z721 u77 77) 78) u80 80),(R (R u78 (R Z721 u77 77) 78) u80 80)⟩,⟨(R (R Z1658 u80 80) u88 88),Z5526,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R (R Z2293 u76 76) u124 124),(R Z6788 u80 80),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R u63 Z3018 63),(R Z7471 u80 80),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z1009,Z4538,Z1009,Z1009⟩,⟨Z1835,(R Z5761 u103 103),Z1835,Z1835⟩,⟨(R u113 Z2512 113),(R Z6873 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3341,(R (R Z7633 u24 24) u88 88),Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z88,Z3710,(R Z7747 u64 64),Z88⟩,⟨Z1333,(R (R Z4967 u12 12) u76 76),Z1333,Z1333⟩,⟨(R u8 Z2034 8),(R Z6336 u80 80),(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨Z2742,Z7126,Z2742,Z2742⟩⟩,⟨⟨(R u8 Z355 8),(R (R Z4062 u12 12) u76 76),(R u8 Z355 8),(R u8 Z355 8)⟩,⟨(R u29 Z1469 29),(R (R Z5052 u12 12) u76 76),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2187,Z6632,Z2187,Z2187⟩,⟨Z2877,(R Z7382 u64 64),Z2877,Z2877⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4374,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1734,(R Z5562 u103 103),Z1734,Z1734⟩,⟨(R u109 (R Z2328 u77 77) 109),Z6812,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨(R u60 Z3067 60),(R (R Z7502 u24 24) u88 88),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R Z1040 u88 88),Z4583,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1857,Z5807,Z1857,Z1857⟩,⟨(R u49 Z2529 49),(R (R Z6973 u24 24) u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3467,(R (R (R Z7651 u24 24) u64 64) u88 88),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3762,Z7772,(R u65 Z127 65)⟩,⟨Z1357,(R (R Z4985 u12 12) u76 76),Z1357,Z1357⟩,⟨Z2051,Z6436,Z2051,Z2051⟩,⟨Z2769,Z7149,Z2769,Z2769⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4087 u12 12) u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1502 29),Z5368,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2222,(R Z6700 u64 64),Z2222,Z2222⟩,⟨(R u113 Z2933 113),(R (R (R Z7430 u24 24) u80 80) u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z932,Z4436,Z932,Z932⟩,⟨Z1770,(R Z5626 u103 103),Z1770,Z1770⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6831,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3195,Z7547,Z3195,Z3195⟩⟩,⟨⟨(R Z1118 u24 24),(R Z4634 u103 103),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u45 Z1885 45),Z5992,(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R u49 Z2578 49),(R Z7030 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3531,(R (R Z7667 u24 24) u88 88),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3620,Z7690,(R u65 Z25 65)⟩,⟨(R (R Z1173 u24 24) u31 31),Z4715,(R (R Z1173 u24 24) u31 31),(R (R Z1173 u24 24) u31 31)⟩,⟨Z1960,(R (R Z6188 u24 24) u88 88),Z1960,Z1960⟩,⟨(R u60 Z2633 60),Z7084,(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨(R u65 Z232 65),Z3826,Z7801,(R u65 Z232 65)⟩,⟨Z1401,(R (R Z5010 u12 12) u76 76),Z1401,Z1401⟩,⟨Z2140,Z6516,Z2140,Z2140⟩,⟨(R u63 Z2796 63),Z7258,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨Z558,Z4258,Z558,Z558⟩,⟨(R (R Z1627 u24 24) u31 31),Z5438,(R (R Z1627 u24 24) u31 31),(R (R Z1627 u24 24) u31 31)⟩,⟨(R u60 Z2248 60),Z6772,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R Z2994 u124 124),(R Z7459 u80 80),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z986,Z4494,Z986,Z986⟩,⟨Z1823,Z5713,Z1823,Z1823⟩,⟨(R Z2484 u80 80),Z6857,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨(R Z3314 u127 127),(R Z7604 u64 64),(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3679,Z7733,(R u1 Z44 1)⟩,⟨(R u93 Z1287 93),(R (R Z4953 u12 12) u76 76),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1984,Z6280,Z1984,Z1984⟩,⟨(R Z2679 u124 124),(R (R Z7111 u24 24) u88 88),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R u15 (R u8 Z308 8) 15),Z3877,Z7828,(R u15 (R u8 Z308 8) 15)⟩,⟨(R u60 Z1426 60),(R (R (R Z5031 u12 12) u76 76) u103 103),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2172,Z6580,Z2172,Z2172⟩,⟨Z2843,(R (R (R Z7342 u24 24) u64 64) u88 88),Z2843,Z2843⟩⟩,⟨⟨(R (R (R u15 (R Z747 u13 13) 15) u31 31) u47 47),Z4322,(R (R (R u15 (R Z747 u13 13) 15) u31 31) u47 47),(R (R (R u15 (R Z747 u13 13) 15) u31 31) u47 47)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5535,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 Z2306 45),Z6795,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R Z7478 u64 64) u80 80),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z1019,Z4548,Z1019,Z1019⟩,⟨Z1845,Z5772,Z1845,Z1845⟩,⟨(R u113 Z2516 113),(R Z6880 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3357,(R (R Z7637 u24 24) u88 88),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3725,Z7751,(R u1 Z99 1)⟩,⟨Z1343,(R (R (R Z4971 u12 12) u76 76) u103 103),Z1343,Z1343⟩,⟨Z2038,(R (R Z6356 u24 24) u88 88),Z2038,Z2038⟩,⟨Z2750,Z7130,Z2750,Z2750⟩⟩,⟨⟨(R u8 Z362 8),(R (R Z4067 u12 12) u76 76),(R u8 Z362 8),(R u8 Z362 8)⟩,⟨(R u93 Z1484 93),Z5333,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2197,Z6648,Z2197,Z2197⟩,⟨Z2887,(R (R (R Z7411 u24 24) u80 80) u88 88),Z2887,Z2887⟩⟩,⟨⟨Z905,Z4388,Z905,Z905⟩,⟨Z1749,Z5573,Z1749,Z1749⟩,⟨(R u45 Z2332 45),(R (R Z6819 u24 24) u88 88),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R Z7506 u24 24) u88 88),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u29 Z1057 29),Z4595,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1861,(R Z5823 u103 103),Z1861,Z1861⟩,⟨(R u113 Z2549 113),(R (R Z6978 u24 24) u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3493,(R (R Z7655 u24 24) u88 88),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z139,Z3767,Z7776,Z139⟩,⟨Z1368,(R (R Z4991 u12 12) u76 76),Z1368,Z1368⟩,⟨Z2073,(R (R Z6452 u24 24) u88 88),Z2073,Z2073⟩,⟨Z2773,Z7153,Z2773,Z2773⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R Z4092 u12 12) u76 76) u103 103),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1509 29),Z5376,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2229,(R (R Z6719 u24 24) u88 88),Z2229,Z2229⟩,⟨(R u60 Z2947 60),(R Z7437 u80 80),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z941,Z4442,Z941,Z941⟩,⟨Z1789,Z5639,Z1789,Z1789⟩,⟨Z2435,(R Z6838 u64 64),Z2435,Z2435⟩,⟨Z3205,(R (R Z7567 u24 24) u88 88),Z3205,Z3205⟩⟩,⟨⟨Z1128,(R Z4644 u103 103),Z1128,Z1128⟩,⟨Z1924,Z6008,Z1924,Z1924⟩,⟨(R u49 Z2588 49),Z7061,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3543,(R (R (R Z7672 u24 24) u64 64) u88 88),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3639,Z7703,(R u65 Z29 65)⟩,⟨Z1192,(R (R Z4939 u12 12) u76 76),Z1192,Z1192⟩,⟨Z1966,Z6208,Z1966,Z1966⟩,⟨(R u60 Z2648 60),Z7091,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u8 Z263 8),Z3831,Z7806,(R u8 Z263 8)⟩,⟨Z1408,(R (R Z5015 u12 12) u76 76),Z1408,Z1408⟩,⟨Z2156,(R Z6532 u64 64),Z2156,Z2156⟩,⟨(R u63 Z2807 63),(R Z7298 u80 80),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R Z562 u76 76),Z4270,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R (R (R Z1631 u24 24) u31 31) u64 64),(R Z5465 u103 103),(R (R (R Z1631 u24 24) u31 31) u64 64),(R (R (R Z1631 u24 24) u31 31) u64 64)⟩,⟨(R u60 Z2259 60),(R Z6780 u80 80),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z2999,(R Z7463 u80 80),Z2999,Z2999⟩⟩,⟨⟨Z992,Z4508,Z992,Z992⟩,⟨Z1827,Z5736,Z1827,Z1827⟩,⟨(R u49 Z2491 49),Z6861,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3320,Z7609,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3686,Z7738,(R u65 Z64 65)⟩,⟨Z1304,(R (R Z4957 u12 12) u76 76),Z1304,Z1304⟩,⟨(R Z1998 u47 47),(R Z6296 u80 80),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u113 Z2713 113),(R (R Z7115 u24 24) u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3881,(R Z7842 u64 64),(R u15 Z320 15)⟩,⟨Z1441,(R (R Z5037 u12 12) u76 76),Z1441,Z1441⟩,⟨Z2178,Z6596,Z2178,Z2178⟩,⟨(R (R Z2865 u24 24) u64 64),Z7363,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u15 (R u8 Z786 8) 15),Z4336,(R u15 (R u8 Z786 8) 15),(R u15 (R u8 Z786 8) 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5549,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 Z2315 109),Z6801,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3051 u127 127),(R (R Z7485 u64 64) u80 80),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z1029,(R Z4559 u103 103),Z1029,Z1029⟩,⟨Z1849,(R Z5791 u103 103),Z1849,Z1849⟩,⟨(R u113 Z2521 113),Z6894,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3399,(R (R (R Z7642 u24 24) u64 64) u88 88),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3735,(R Z7758 u64 64),(R u1 Z103 1)⟩,⟨Z1347,(R (R Z4975 u12 12) u76 76),Z1347,Z1347⟩,⟨(R u8 Z2043 8),(R Z6400 u64 64),(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2756,Z7137,Z2756,Z2756⟩⟩,⟨⟨(R u8 Z371 8),(R (R Z4073 u12 12) u76 76),(R u8 Z371 8),(R u8 Z371 8)⟩,⟨(R u93 Z1489 93),Z5342,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2209,Z6664,Z2209,Z2209⟩,⟨(R Z2891 u88 88),(R (R Z7422 u64 64) u80 80),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨Z920,Z4407,Z920,Z920⟩,⟨Z1755,Z5606,Z1755,Z1755⟩,⟨(R u109 Z2356 109),(R (R Z6823 u24 24) u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7510 u24 24) u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u93 Z1082 93),Z4607,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1865,Z5841,Z1865,Z1865⟩,⟨(R u113 Z2553 113),Z7002,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3500,(R (R (R Z7659 u24 24) u64 64) u88 88),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3793,(R Z7781 u64 64),(R Z165 u12 12)⟩,⟨Z1380,(R (R Z4995 u12 12) u76 76),Z1380,Z1380⟩,⟨(R (R Z2081 u72 72) u103 103),(R (R Z6468 u24 24) u88 88),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2777,Z7160,Z2777,Z2777⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4100 u12 12) u76 76),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1530 93),(R Z5390 u103 103),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2233,Z6735,Z2233,Z2233⟩,⟨(R u60 Z2959 60),(R Z7444 u80 80),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z962,Z4450,Z962,Z962⟩,⟨Z1801,Z5666,Z1801,Z1801⟩,⟨(R (R Z2458 u47 47) u64 64),Z6842,(R (R Z2458 u47 47) u64 64),(R (R Z2458 u47 47) u64 64)⟩,⟨Z3209,(R (R Z7571 u24 24) u88 88),Z3209,Z3209⟩⟩,⟨⟨Z1140,Z4660,Z1140,Z1140⟩,⟨Z1941,Z6024,Z1941,Z1941⟩,⟨(R u113 Z2602 113),(R Z7071 u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3574,(R (R Z7676 u24 24) u88 88),Z3574,Z3574⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3596,(R (R (R Z7681 u24 24) u64 64) u88 88),(R u1 Z18 1)⟩,⟨(R Z1145 u88 88),Z4680,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1948,(R Z6100 u64 64),Z1948,Z1948⟩,⟨(R u113 Z2613 113),(R Z7076 u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z190 u72 72),Z3811,(R Z7793 u64 64),(R Z190 u72 72)⟩,⟨Z1390,(R (R Z5002 u12 12) u76 76),Z1390,Z1390⟩,⟨(R u109 Z2115 109),(R (R Z6488 u24 24) u88 88),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2783,(R Z7169 u64 64),Z2783,Z2783⟩⟩,⟨⟨(R u78 Z503 78),(R (R Z4107 u12 12) u76 76),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u93 Z1535 93),Z5408,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2239,Z6742,Z2239,Z2239⟩,⟨Z2979,(R Z7451 u80 80),Z2979,Z2979⟩⟩,⟨⟨Z979,Z4476,Z979,Z979⟩,⟨Z1815,Z5678,Z1815,Z1815⟩,⟨Z2469,Z6849,Z2469,Z2469⟩,⟨Z3304,(R (R (R Z7577 u24 24) u64 64) u88 88),Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3647,Z7708,(R u1 Z36 1)⟩,⟨(R Z1198 u88 88),(R (R (R Z4944 u12 12) u76 76) u103 103),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1972,(R Z6236 u80 80),Z1972,Z1972⟩,⟨Z2666,Z7100,Z2666,Z2666⟩⟩,⟨⟨(R u78 Z291 78),Z3861,Z7813,(R u78 Z291 78)⟩,⟨Z1413,(R (R Z5022 u12 12) u76 76),Z1413,Z1413⟩,⟨Z2161,Z6552,Z2161,Z2161⟩,⟨(R Z2835 u127 127),(R (R Z7308 u24 24) u88 88),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u80 80),Z4296,(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,⟨(R Z1655 u80 80),Z5495,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2279,(R Z6785 u80 80),Z2279,Z2279⟩,⟨(R u63 (R u60 Z3006 60) 63),(R Z7468 u80 80),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨Z1003,Z4528,Z1003,Z1003⟩,⟨Z1832,(R Z5753 u103 103),Z1832,Z1832⟩,⟨(R u113 Z2509 113),(R Z6868 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3335,Z7618,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3704,Z7743,(R u65 Z69 65)⟩,⟨Z1327,(R (R Z4962 u12 12) u76 76),Z1327,Z1327⟩,⟨Z2031,(R Z6320 u80 80),Z2031,Z2031⟩,⟨Z2731,Z7121,Z2731,Z2731⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z3886,(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨(R (R Z1463 u76 76) u124 124),(R (R Z5045 u12 12) u76 76),(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨Z2184,Z6620,Z2184,Z2184⟩,⟨Z2871,Z7375,Z2871,Z2871⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4362,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1729,(R Z5559 u103 103),Z1729,Z1729⟩,⟨(R u109 Z2322 109),Z6809,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u60 Z3061 60),Z7495,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R Z1037 u88 88),Z4575,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1854,Z5798,Z1854,Z1854⟩,⟨(R u49 Z2526 49),(R (R Z6947 u24 24) u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3462,(R (R Z7647 u24 24) u88 88),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3758,Z7769,(R u65 Z118 65)⟩,⟨Z1354,(R (R Z4982 u12 12) u76 76),Z1354,Z1354⟩,⟨(R u8 Z2048 8),Z6424,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2763,Z7146,Z2763,Z2763⟩⟩,⟨⟨(R (R u8 Z378 8) u24 24),(R (R Z4080 u12 12) u76 76),(R (R u8 Z378 8) u24 24),(R (R u8 Z378 8) u24 24)⟩,⟨(R u93 Z1497 93),Z5358,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2219,(R Z6688 u64 64),Z2219,Z2219⟩,⟨(R u113 Z2921 113),(R (R (R Z7427 u24 24) u80 80) u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z927,Z4430,Z927,Z927⟩,⟨Z1762,Z5615,Z1762,Z1762⟩,⟨(R u109 Z2361 109),(R (R (R Z6828 u24 24) u64 64) u88 88),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R (R Z3181 u61 61) u64 64),Z7532,(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨Z1114,(R Z4623 u103 103),Z1114,Z1114⟩,⟨Z1870,Z5980,Z1870,Z1870⟩,⟨(R u113 Z2558 113),Z7017,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3527,(R (R Z7664 u24 24) u88 88),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3617,(R (R (R Z7687 u24 24) u64 64) u88 88),(R u65 Z22 65)⟩,⟨(R (R Z1169 u24 24) u31 31),Z4696,(R (R Z1169 u24 24) u31 31),(R (R Z1169 u24 24) u31 31)⟩,⟨Z1954,(R Z6168 u64 64),Z1954,Z1954⟩,⟨(R u113 Z2617 113),(R Z7080 u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3821,Z7798,(R u65 Z221 65)⟩,⟨Z1394,(R (R Z5006 u12 12) u76 76),Z1394,Z1394⟩,⟨(R u109 Z2128 109),Z6504,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2787,(R (R (R Z7190 u24 24) u80 80) u88 88),Z2787,Z2787⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4116 u12 12) u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u93 Z1590 93),(R Z5423 u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2243,Z6759,Z2243,Z2243⟩,⟨Z2991,(R Z7455 u80 80),Z2991,Z2991⟩⟩,⟨⟨Z983,Z4486,Z983,Z983⟩,⟨Z1820,Z5694,Z1820,Z1820⟩,⟨Z2478,Z6854,Z2478,Z2478⟩,⟨(R (R Z3311 u124 124) u127 127),Z7589,(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3672,Z7713,(R u1 Z41 1)⟩,⟨(R u29 Z1255 29),(R (R Z4948 u12 12) u76 76),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1976,Z6256,Z1976,Z1976⟩,⟨(R Z2675 u124 124),(R (R Z7108 u24 24) u88 88),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z300,Z3874,Z7818,Z300⟩,⟨(R u60 Z1420 60),(R (R Z5027 u12 12) u76 76),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2166,(R Z6568 u64 64),Z2166,Z2166⟩,⟨(R (R Z2839 u103 103) u127 127),(R (R Z7335 u24 24) u88 88),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u78 (R Z722 u77 77) 78),Z4316,(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨Z1659,Z5527,Z1659,Z1659⟩,⟨(R (R Z2294 u76 76) u124 124),(R (R Z6792 u64 64) u80 80),(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨Z3041,(R Z7472 u80 80),Z3041,Z3041⟩⟩,⟨⟨(R Z1011 u24 24),Z4539,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1836,(R Z5762 u103 103),Z1836,Z1836⟩,⟨(R u113 Z2513 113),Z6875,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3351,(R (R Z7634 u24 24) u88 88),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3712,Z7748,(R u1 Z90 1)⟩,⟨Z1335,(R (R Z4968 u12 12) u76 76),Z1335,Z1335⟩,⟨Z2035,(R Z6340 u80 80),Z2035,Z2035⟩,⟨Z2743,(R Z7127 u64 64),Z2743,Z2743⟩⟩,⟨⟨(R u8 Z357 8),(R (R Z4064 u12 12) u76 76),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u29 Z1470 29),Z5317,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2188,Z6636,Z2188,Z2188⟩,⟨Z2878,(R Z7397 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4382,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1735,(R Z5564 u103 103),Z1735,Z1735⟩,⟨Z2329,Z6813,Z2329,Z2329⟩,⟨(R u60 Z3068 60),(R (R Z7503 u24 24) u88 88),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R Z1041 u88 88),Z4584,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1858,(R Z5817 u103 103),Z1858,Z1858⟩,⟨(R u49 Z2530 49),(R (R Z6974 u24 24) u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3488,(R (R Z7652 u24 24) u88 88),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3763,Z7773,(R u65 Z128 65)⟩,⟨Z1358,(R (R Z4986 u12 12) u76 76),Z1358,Z1358⟩,⟨Z2067,Z6440,Z2067,Z2067⟩,⟨Z2770,Z7150,Z2770,Z2770⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4088 u12 12) u76 76),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u29 Z1504 29),Z5373,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2223,Z6704,Z2223,Z2223⟩,⟨(R u113 Z2934 113),(R (R (R Z7431 u24 24) u80 80) u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z933,(R Z4438 u103 103),Z933,Z933⟩,⟨Z1786,(R Z5627 u103 103),Z1786,Z1786⟩,⟨(R u109 (R u78 Z2365 78) 109),Z6832,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨Z3197,(R Z7551 u64 64),Z3197,Z3197⟩⟩,⟨⟨(R Z1119 u24 24),(R Z4635 u103 103),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u109 Z1905 109),Z5996,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2579 49),(R (R Z7056 u24 24) u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3536,(R (R Z7669 u24 24) u88 88),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3632,Z7691,(R u65 Z26 65)⟩,⟨Z1186,Z4716,Z1186,Z1186⟩,⟨Z1961,Z6192,Z1961,Z1961⟩,⟨(R u60 Z2639 60),Z7086,(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨(R u65 Z233 65),Z3827,(R Z7802 u64 64),(R u65 Z233 65)⟩,⟨Z1404,(R (R Z5012 u12 12) u76 76),Z1404,Z1404⟩,⟨Z2149,Z6520,Z2149,Z2149⟩,⟨Z2797,Z7267,Z2797,Z2797⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z4260,(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨(R (R (R Z1628 u24 24) u31 31) u64 64),Z5441,(R (R (R Z1628 u24 24) u31 31) u64 64),(R (R (R Z1628 u24 24) u31 31) u64 64)⟩,⟨(R u60 Z2250 60),Z6773,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R Z2995 u124 124),(R (R Z7460 u64 64) u80 80),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z988,Z4499,Z988,Z988⟩,⟨Z1824,(R Z5725 u103 103),Z1824,Z1824⟩,⟨(R Z2485 u80 80),Z6858,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨(R (R Z3315 u124 124) u127 127),Z7605,(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3680,Z7734,(R u1 Z45 1)⟩,⟨(R u93 Z1292 93),(R (R Z4954 u12 12) u76 76),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1987,Z6284,Z1987,Z1987⟩,⟨(R Z2680 u124 124),(R (R Z7112 u24 24) u88 88),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R u15 (R u8 Z309 8) 15),Z3878,(R Z7832 u64 64),(R u15 (R u8 Z309 8) 15)⟩,⟨(R u60 Z1428 60),(R (R (R Z5032 u12 12) u76 76) u103 103),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2175,Z6584,Z2175,Z2175⟩,⟨Z2846,Z7345,Z2846,Z2846⟩⟩,⟨⟨(R (R (R u15 (R Z748 u13 13) 15) u31 31) u47 47),Z4324,(R (R (R u15 (R Z748 u13 13) 15) u31 31) u47 47),(R (R (R u15 (R Z748 u13 13) 15) u31 31) u47 47)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5537,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61),Z6797,(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61),(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61)⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z7480 u80 80),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z1023,Z4555,Z1023,Z1023⟩,⟨Z1846,Z5784,Z1846,Z1846⟩,⟨(R u113 Z2517 113),(R Z6882 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3359,(R (R Z7638 u24 24) u88 88),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3726,Z7752,(R u1 Z100 1)⟩,⟨Z1344,(R (R Z4972 u12 12) u76 76),Z1344,Z1344⟩,⟨(R u8 Z2039 8),Z6360,(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨Z2751,Z7131,Z2751,Z2751⟩⟩,⟨⟨(R u8 Z364 8),(R (R Z4070 u12 12) u76 76),(R u8 Z364 8),(R u8 Z364 8)⟩,⟨(R u93 Z1485 93),Z5335,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2198,(R Z6652 u64 64),Z2198,Z2198⟩,⟨(R Z2888 u88 88),(R Z7413 u80 80),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z906,(R Z4390 u103 103),Z906,Z906⟩,⟨Z1750,Z5577,Z1750,Z1750⟩,⟨(R u45 Z2334 45),(R (R Z6820 u24 24) u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R (R u60 Z3077 60) u64 64),(R (R Z7507 u24 24) u88 88),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R u93 Z1070 93),Z4596,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1862,(R Z5824 u103 103),Z1862,Z1862⟩,⟨(R u113 Z2550 113),(R (R Z6979 u24 24) u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3495,(R (R Z7656 u24 24) u88 88),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z141,Z3769,Z7777,Z141⟩,⟨Z1369,(R (R Z4992 u12 12) u76 76),Z1369,Z1369⟩,⟨(R (R Z2078 u72 72) u103 103),(R (R Z6456 u24 24) u88 88),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2774,Z7155,Z2774,Z2774⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4095 u12 12) u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1527 93),Z5378,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2230,Z6726,Z2230,Z2230⟩,⟨(R u60 Z2950 60),(R Z7438 u80 80),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z958,Z4444,Z958,Z958⟩,⟨Z1791,Z5645,Z1791,Z1791⟩,⟨Z2453,Z6839,Z2453,Z2453⟩,⟨Z3206,(R (R Z7568 u24 24) u88 88),Z3206,Z3206⟩⟩,⟨⟨Z1131,Z4651,Z1131,Z1131⟩,⟨Z1930,Z6012,Z1930,Z1930⟩,⟨(R u49 Z2589 49),Z7066,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3563,(R (R Z7673 u24 24) u88 88),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3641,(R Z7704 u64 64),(R u65 Z30 65)⟩,⟨Z1193,(R (R Z4940 u12 12) u76 76),Z1193,Z1193⟩,⟨Z1967,Z6212,Z1967,Z1967⟩,⟨Z2651,(R Z7094 u64 64),Z2651,Z2651⟩⟩,⟨⟨(R u78 Z281 78),Z3835,(R Z7807 u64 64),(R u78 Z281 78)⟩,⟨Z1409,(R (R Z5016 u12 12) u76 76),Z1409,Z1409⟩,⟨Z2157,Z6536,Z2157,Z2157⟩,⟨Z2810,(R Z7299 u80 80),Z2810,Z2810⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),Z4273,(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨Z1639,Z5469,Z1639,Z1639⟩,⟨(R Z2264 u12 12),(R (R (R Z6781 u24 24) u80 80) u88 88),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u63 (R u60 Z3000 60) 63),(R Z7464 u80 80),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨Z993,Z4520,Z993,Z993⟩,⟨Z1828,Z5738,Z1828,Z1828⟩,⟨(R u49 Z2505 49),(R Z6862 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3325,Z7610,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3688,Z7739,(R u65 Z65 65)⟩,⟨Z1307,(R (R (R Z4958 u12 12) u76 76) u103 103),Z1307,Z1307⟩,⟨(R Z1999 u47 47),(R Z6300 u80 80),(R Z1999 u47 47),(R Z1999 u47 47)⟩,⟨(R u113 Z2714 113),(R (R Z7116 u24 24) u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z3882,(R Z7845 u64 64),(R (R Z347 u72 72) u79 79)⟩,⟨Z1444,(R (R Z5038 u12 12) u76 76),Z1444,Z1444⟩,⟨Z2179,(R Z6600 u64 64),Z2179,Z2179⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z7369 u64 64),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u15 Z787 15),(R Z4338 u103 103),(R u15 Z787 15),(R u15 Z787 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5551 u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 Z2316 109),(R Z6805 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u60 Z3054 60),(R (R Z7487 u64 64) u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z1030,(R Z4560 u103 103),Z1030,Z1030⟩,⟨Z1850,(R Z5792 u103 103),Z1850,Z1850⟩,⟨Z2522,Z6896,Z2522,Z2522⟩,⟨Z3417,(R (R Z7643 u24 24) u88 88),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3737,(R Z7762 u64 64),(R u1 Z104 1)⟩,⟨Z1348,(R (R Z4977 u12 12) u76 76),Z1348,Z1348⟩,⟨Z2044,(R (R Z6404 u24 24) u88 88),Z2044,Z2044⟩,⟨Z2758,Z7138,Z2758,Z2758⟩⟩,⟨⟨(R (R u8 Z374 8) u24 24),(R (R Z4074 u12 12) u76 76),(R (R u8 Z374 8) u24 24),(R (R u8 Z374 8) u24 24)⟩,⟨(R u93 Z1490 93),(R Z5344 u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2210 u47 47),Z6668,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R Z2892 u88 88),(R (R (R Z7423 u24 24) u80 80) u88 88),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨Z921,Z4408,Z921,Z921⟩,⟨Z1756,Z5608,Z1756,Z1756⟩,⟨(R u109 Z2357 109),(R (R Z6824 u24 24) u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R (R Z7511 u24 24) u64 64) u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u93 Z1083 93),Z4608,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1866,Z5845,Z1866,Z1866⟩,⟨(R u113 Z2554 113),Z7004,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3503,(R (R Z7660 u24 24) u88 88),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z177,Z3794,Z7782,Z177⟩,⟨(R Z1382 u31 31),(R (R Z4996 u12 12) u76 76),(R Z1382 u31 31),(R Z1382 u31 31)⟩,⟨(R u45 Z2084 45),(R (R Z6472 u24 24) u88 88),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2779,Z7161,Z2779,Z2779⟩⟩,⟨⟨(R u78 Z491 78),(R (R Z4103 u12 12) u76 76),(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R u93 Z1531 93),(R Z5392 u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2235,(R (R Z6736 u24 24) u88 88),Z2235,Z2235⟩,⟨(R u60 Z2961 60),(R Z7445 u80 80),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z967,Z4455,Z967,Z967⟩,⟨Z1811,Z5668,Z1811,Z1811⟩,⟨(R (R Z2459 u47 47) u64 64),Z6843,(R (R Z2459 u47 47) u64 64),(R (R Z2459 u47 47) u64 64)⟩,⟨(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R Z7572 u24 24) u88 88),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨Z1141,Z4666,Z1141,Z1141⟩,⟨Z1943,(R Z6028 u64 64),Z1943,Z1943⟩,⟨(R u113 Z2603 113),(R Z7072 u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3575,(R (R (R Z7677 u24 24) u64 64) u88 88),Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3613,(R (R Z7683 u24 24) u88 88),(R u65 Z19 65)⟩,⟨(R Z1147 u88 88),Z4687,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1950,(R (R Z6124 u24 24) u88 88),Z1950,Z1950⟩,⟨(R u113 Z2614 113),(R Z7077 u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z191 u76 76),Z3813,(R Z7795 u64 64),(R Z191 u76 76)⟩,⟨Z1391,(R (R Z5003 u12 12) u76 76),Z1391,Z1391⟩,⟨(R u109 Z2116 109),(R (R (R Z6492 u24 24) u64 64) u88 88),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2784,Z7170,Z2784,Z2784⟩⟩,⟨⟨(R u78 Z504 78),(R (R Z4108 u12 12) u76 76),(R u78 Z504 78),(R u78 Z504 78)⟩,⟨(R u93 (R u78 Z1536 78) 93),Z5418,(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨Z2240,Z6743,Z2240,Z2240⟩,⟨Z2982,(R (R Z7452 u64 64) u80 80),Z2982,Z2982⟩⟩,⟨⟨Z980,Z4480,Z980,Z980⟩,⟨(R Z1817 u103 103),(R Z5681 u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2472,Z6850,Z2472,Z2472⟩,⟨Z3305,Z7579,Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3649,Z7709,(R u1 Z37 1)⟩,⟨(R Z1199 u88 88),(R (R Z4945 u12 12) u76 76),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1973,Z6244,Z1973,Z1973⟩,⟨Z2667,Z7103,Z2667,Z2667⟩⟩,⟨⟨Z292,Z3866,(R Z7814 u64 64),Z292⟩,⟨Z1414,(R (R Z5023 u12 12) u76 76),Z1414,Z1414⟩,⟨Z2162,Z6556,Z2162,Z2162⟩,⟨(R Z2836 u103 103),Z7323,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R (R u78 (R Z719 u77 77) 78) u80 80),Z4299,(R (R u78 (R Z719 u77 77) 78) u80 80),(R (R u78 (R Z719 u77 77) 78) u80 80)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5516,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R (R Z2291 u76 76) u124 124),(R Z6786 u80 80),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨(R u60 Z3009 60),(R Z7469 u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z1004,Z4532,Z1004,Z1004⟩,⟨Z1833,Z5754,Z1833,Z1833⟩,⟨(R u113 Z2510 113),Z6869,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3337,(R Z7622 u64 64),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3707,Z7744,(R u65 Z70 65)⟩,⟨Z1329,(R (R Z4964 u12 12) u76 76),Z1329,Z1329⟩,⟨Z2032,(R Z6328 u80 80),Z2032,Z2032⟩,⟨Z2734,Z7122,Z2734,Z2734⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R (R Z4058 u12 12) u76 76),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨(R (R Z1464 u76 76) u124 124),(R (R Z5047 u12 12) u76 76),(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨Z2185,Z6624,Z2185,Z2185⟩,⟨Z2872,(R Z7376 u64 64),Z2872,Z2872⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4364,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1730,(R Z5560 u103 103),Z1730,Z1730⟩,⟨(R u109 Z2323 109),Z6810,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u60 Z3062 60),Z7496,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R Z1038 u88 88),Z4576,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1855,Z5800,Z1855,Z1855⟩,⟨(R u49 Z2527 49),(R (R Z6971 u24 24) u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3464,(R (R Z7649 u24 24) u88 88),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3759,Z7770,(R u65 Z125 65)⟩,⟨Z1355,(R (R (R Z4983 u12 12) u76 76) u103 103),Z1355,Z1355⟩,⟨(R u8 Z2049 8),Z6428,(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨Z2764,Z7147,Z2764,Z2764⟩⟩,⟨⟨(R (R u8 Z379 8) u24 24),(R (R Z4083 u12 12) u76 76),(R (R u8 Z379 8) u24 24),(R (R u8 Z379 8) u24 24)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R Z5365 u103 103),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨Z2220,Z6692,Z2220,Z2220⟩,⟨(R u113 Z2927 113),(R (R (R Z7428 u24 24) u80 80) u88 88),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z930,Z4432,Z930,Z930⟩,⟨Z1763,(R Z5617 u103 103),Z1763,Z1763⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6829,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R (R Z3182 u61 61) u64 64),Z7535,(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨(R Z1116 u24 24),(R Z4628 u103 103),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1871,(R (R Z5984 u24 24) u88 88),Z1871,Z1871⟩,⟨Z2575,(R Z7021 u64 64),Z2575,Z2575⟩,⟨Z3528,(R (R Z7665 u24 24) u88 88),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3618,Z7688,(R u65 Z23 65)⟩,⟨(R (R Z1170 u24 24) u31 31),Z4702,(R (R Z1170 u24 24) u31 31),(R (R Z1170 u24 24) u31 31)⟩,⟨Z1956,Z6180,Z1956,Z1956⟩,⟨Z2626,(R (R Z7081 u64 64) u80 80),Z2626,Z2626⟩⟩,⟨⟨(R u65 Z226 65),Z3823,Z7799,(R u65 Z226 65)⟩,⟨Z1395,(R (R Z5007 u12 12) u76 76),Z1395,Z1395⟩,⟨Z2133,Z6508,Z2133,Z2133⟩,⟨(R u63 Z2792 63),(R (R Z7203 u24 24) u88 88),(R u63 Z2792 63),(R u63 Z2792 63)⟩⟩,⟨⟨(R Z536 u12 12),Z4254,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R (R Z1604 u79 79) u127 127),Z5425,(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨Z2244,Z6766,Z2244,Z2244⟩,⟨Z2992,(R Z7456 u80 80),Z2992,Z2992⟩⟩,⟨⟨Z984,Z4488,Z984,Z984⟩,⟨Z1821,Z5698,Z1821,Z1821⟩,⟨Z2482,(R Z6855 u64 64),Z2482,Z2482⟩,⟨(R (R Z3312 u124 124) u127 127),(R Z7596 u64 64),(R (R Z3312 u124 124) u127 127),(R (R Z3312 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3675,(R Z7722 u64 64),(R u1 Z42 1)⟩,⟨(R u93 Z1281 93),(R (R Z4950 u12 12) u76 76),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1978,Z6260,Z1978,Z1978⟩,⟨(R Z2676 u124 124),(R (R Z7109 u24 24) u88 88),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R u8 Z303 8),Z3875,(R Z7822 u64 64),(R u8 Z303 8)⟩,⟨(R u60 Z1422 60),(R (R (R Z5029 u12 12) u76 76) u103 103),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2170,Z6572,Z2170,Z2170⟩,⟨Z2840,(R (R Z7336 u24 24) u88 88),Z2840,Z2840⟩⟩,⟨⟨(R u15 Z729 15),Z4318,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5532,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 Z2298 45),Z6793,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3045,(R (R Z7473 u64 64) u80 80),Z3045,Z3045⟩⟩,⟨⟨Z1017,Z4540,Z1017,Z1017⟩,⟨Z1837,(R Z5764 u103 103),Z1837,Z1837⟩,⟨(R u113 Z2514 113),(R Z6877 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3352,(R (R Z7635 u24 24) u88 88),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3716,Z7749,(R u1 Z91 1)⟩,⟨Z1336,(R (R Z4969 u12 12) u76 76),Z1336,Z1336⟩,⟨Z2036,(R Z6344 u80 80),Z2036,Z2036⟩,⟨Z2748,Z7128,Z2748,Z2748⟩⟩,⟨⟨(R u8 Z358 8),(R (R Z4065 u12 12) u76 76),(R u8 Z358 8),(R u8 Z358 8)⟩,⟨(R u29 Z1477 29),Z5320,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2189,Z6640,Z2189,Z2189⟩,⟨Z2880,(R (R (R Z7399 u24 24) u80 80) u88 88),Z2880,Z2880⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4384,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1736,Z5566,Z1736,Z1736⟩,⟨(R u45 Z2330 45),(R Z6817 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u60 Z3072 60),(R (R Z7504 u24 24) u88 88),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z1042,(R Z4591 u103 103),Z1042,Z1042⟩,⟨Z1859,(R Z5819 u103 103),Z1859,Z1859⟩,⟨(R u49 Z2531 49),(R (R Z6975 u24 24) u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3489,(R (R Z7653 u24 24) u88 88),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3764,Z7774,(R u65 Z129 65)⟩,⟨Z1359,(R (R Z4987 u12 12) u76 76),Z1359,Z1359⟩,⟨Z2068,Z6444,Z2068,Z2068⟩,⟨Z2771,(R Z7151 u64 64),Z2771,Z2771⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4090 u12 12) u76 76) u103 103),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1505 29),(R Z5374 u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2224,(R Z6708 u64 64),Z2224,Z2224⟩,⟨Z2942,(R (R (R Z7432 u24 24) u80 80) u88 88),Z2942,Z2942⟩⟩,⟨⟨Z934,(R Z4439 u103 103),Z934,Z934⟩,⟨Z1787,Z5633,Z1787,Z1787⟩,⟨(R u109 Z2409 109),Z6833,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3198,Z7552,Z3198,Z3198⟩⟩,⟨⟨(R Z1121 u24 24),(R Z4636 u103 103),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u109 Z1906 109),Z6000,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2586 49),Z7059,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3540,(R (R Z7670 u24 24) u88 88),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3633,(R Z7696 u64 64),(R u65 Z27 65)⟩,⟨Z1187,(R (R Z4937 u12 12) u76 76),Z1187,Z1187⟩,⟨Z1962,Z6196,Z1962,Z1962⟩,⟨(R u60 Z2645 60),Z7088,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R Z244 u77 77),Z3829,Z7803,(R Z244 u77 77)⟩,⟨Z1406,(R (R (R Z5013 u12 12) u76 76) u103 103),Z1406,Z1406⟩,⟨Z2150,Z6524,Z2150,Z2150⟩,⟨(R u63 Z2801 63),(R Z7271 u64 64),(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z4262,(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨(R (R Z1629 u31 31) u64 64),Z5444,(R (R Z1629 u31 31) u64 64),(R (R Z1629 u31 31) u64 64)⟩,⟨(R u60 Z2254 60),Z6774,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R Z2996 u124 124),(R Z7461 u80 80),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z989,Z4500,Z989,Z989⟩,⟨Z1825,(R Z5726 u103 103),Z1825,Z1825⟩,⟨(R Z2486 u80 80),Z6859,(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3318,Z7607,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3682,Z7735,(R u65 Z62 65)⟩,⟨(R u93 Z1293 93),(R (R Z4955 u12 12) u76 76),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1993,Z6288,Z1993,Z1993⟩,⟨(R u49 Z2682 49),(R (R Z7113 u24 24) u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u8 Z310 8),Z3879,Z7834,(R u8 Z310 8)⟩,⟨(R u60 Z1431 60),(R (R (R Z5034 u12 12) u76 76) u103 103),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2176,Z6588,Z2176,Z2176⟩,⟨Z2852,Z7355,Z2852,Z2852⟩⟩,⟨⟨(R (R (R u15 (R Z750 u13 13) 15) u31 31) u47 47),Z4326,(R (R (R u15 (R Z750 u13 13) 15) u31 31) u47 47),(R (R (R u15 (R Z750 u13 13) 15) u31 31) u47 47)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5543 u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2313 109),Z6799,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3049 u124 124),(R (R Z7482 u64 64) u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z1024,Z4556,Z1024,Z1024⟩,⟨Z1847,(R Z5789 u103 103),Z1847,Z1847⟩,⟨(R u113 Z2518 113),(R Z6883 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3392,(R (R Z7639 u24 24) u88 88),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3729,(R Z7753 u64 64),(R u1 Z101 1)⟩,⟨Z1345,(R (R Z4973 u12 12) u76 76),Z1345,Z1345⟩,⟨(R u8 Z2040 8),Z6384,(R u8 Z2040 8),(R u8 Z2040 8)⟩,⟨Z2754,Z7132,Z2754,Z2754⟩⟩,⟨⟨(R u8 Z366 8),(R (R Z4071 u12 12) u76 76),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u93 Z1486 93),Z5340,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2199,Z6656,Z2199,Z2199⟩,⟨(R Z2889 u88 88),(R Z7415 u80 80),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z907,(R Z4392 u103 103),Z907,Z907⟩,⟨Z1751,Z5592,Z1751,Z1751⟩,⟨(R u45 Z2335 45),(R (R Z6821 u24 24) u88 88),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R Z7508 u24 24) u88 88),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R u93 Z1076 93),Z4599,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1863,(R Z5828 u103 103),Z1863,Z1863⟩,⟨(R u113 Z2551 113),(R (R (R Z6981 u24 24) u64 64) u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3496,(R (R Z7657 u24 24) u88 88),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u8 Z154 8),Z3773,Z7778,(R u8 Z154 8)⟩,⟨Z1370,(R (R Z4993 u12 12) u76 76),Z1370,Z1370⟩,⟨(R (R Z2079 u72 72) u103 103),(R (R Z6460 u24 24) u88 88),(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2775,Z7156,Z2775,Z2775⟩⟩,⟨⟨(R Z455 u77 77),(R (R Z4096 u12 12) u76 76),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u93 Z1528 93),Z5380,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2231,(R Z6733 u80 80),Z2231,Z2231⟩,⟨Z2952,(R Z7441 u80 80),Z2952,Z2952⟩⟩,⟨⟨Z959,Z4446,Z959,Z959⟩,⟨Z1799,Z5658,Z1799,Z1799⟩,⟨(R (R Z2456 u47 47) u64 64),Z6840,(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,⟨Z3207,(R (R Z7569 u24 24) u88 88),Z3207,Z3207⟩⟩,⟨⟨Z1138,Z4652,Z1138,Z1138⟩,⟨Z1936,Z6016,Z1936,Z1936⟩,⟨(R u49 Z2590 49),(R Z7068 u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3564,(R (R Z7674 u24 24) u88 88),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3642,Z7705,(R u65 Z31 65)⟩,⟨(R Z1195 u88 88),(R (R Z4941 u12 12) u76 76),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1968,Z6220,Z1968,Z1968⟩,⟨Z2660,(R (R Z7095 u24 24) u88 88),Z2660,Z2660⟩⟩,⟨⟨(R u78 Z282 78),Z3854,Z7808,(R u78 Z282 78)⟩,⟨Z1410,(R (R Z5017 u12 12) u76 76),Z1410,Z1410⟩,⟨Z2158,Z6540,Z2158,Z2158⟩,⟨Z2817,(R Z7300 u80 80),Z2817,Z2817⟩⟩,⟨⟨(R Z564 u79 79),Z4276,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨Z1645,(R Z5481 u103 103),Z1645,Z1645⟩,⟨Z2269,(R Z6782 u80 80),Z2269,Z2269⟩,⟨(R u60 Z3003 60),(R Z7465 u80 80),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨Z997,(R Z4522 u103 103),Z997,Z997⟩,⟨Z1829,Z5739,Z1829,Z1829⟩,⟨(R u113 Z2506 113),Z6863,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3328,(R Z7611 u64 64),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3689,(R Z7740 u64 64),(R u65 Z66 65)⟩,⟨Z1321,(R (R Z4959 u12 12) u76 76),Z1321,Z1321⟩,⟨(R Z2001 u47 47),(R (R (R Z6304 u24 24) u80 80) u88 88),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u113 Z2719 113),(R (R (R Z7117 u24 24) u64 64) u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),Z3883,(R Z7851 u64 64),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨Z1450,(R (R Z5040 u12 12) u76 76),Z1450,Z1450⟩,⟨Z2180,Z6604,Z2180,Z2180⟩,⟨Z2867,Z7370,Z2867,Z2867⟩⟩,⟨⟨(R u8 Z797 8),(R Z4339 u103 103),(R u8 Z797 8),(R u8 Z797 8)⟩,⟨Z1712,Z5552,Z1712,Z1712⟩,⟨(R u109 Z2318 109),(R (R Z6806 u24 24) u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u60 Z3055 60),(R (R Z7488 u64 64) u80 80),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z1031,Z4563,Z1031,Z1031⟩,⟨Z1851,(R Z5794 u103 103),Z1851,Z1851⟩,⟨(R u49 Z2523 49),(R (R (R Z6934 u24 24) u80 80) u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3422,(R (R Z7644 u24 24) u88 88),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3738,(R Z7765 u64 64),(R u65 Z115 65)⟩,⟨Z1349,(R (R Z4979 u12 12) u76 76),Z1349,Z1349⟩,⟨(R u8 Z2045 8),Z6408,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2759,Z7139,Z2759,Z2759⟩⟩,⟨⟨(R u8 Z375 8),(R (R Z4076 u12 12) u76 76),(R u8 Z375 8),(R u8 Z375 8)⟩,⟨(R u93 Z1492 93),Z5345,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R Z2214 u47 47),(R Z6672 u64 64),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z2893,(R (R (R Z7424 u24 24) u80 80) u88 88),Z2893,Z2893⟩⟩,⟨⟨Z923,Z4416,Z923,Z923⟩,⟨Z1759,Z5610,Z1759,Z1759⟩,⟨(R u109 Z2358 109),(R (R Z6825 u24 24) u88 88),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3158,Z7516,Z3158,Z3158⟩⟩,⟨⟨Z1091,Z4614,Z1091,Z1091⟩,⟨Z1867,Z5853,Z1867,Z1867⟩,⟨(R u113 Z2555 113),(R Z7008 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3505,(R (R Z7661 u24 24) u88 88),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z183,Z3795,(R Z7786 u64 64),Z183⟩,⟨(R Z1383 u31 31),(R (R Z4997 u12 12) u76 76),(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨(R u45 Z2090 45),(R (R Z6476 u24 24) u88 88),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2780,(R Z7162 u64 64),Z2780,Z2780⟩⟩,⟨⟨(R u78 Z492 78),(R (R Z4104 u12 12) u76 76),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u93 (R u78 Z1532 78) 93),(R Z5393 u103 103),(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨Z2236,Z6737,Z2236,Z2236⟩,⟨(R u60 Z2962 60),(R Z7446 u80 80),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z968,Z4462,Z968,Z968⟩,⟨(R Z1812 u103 103),Z5670,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R (R Z2460 u47 47) u64 64),Z6845,(R (R Z2460 u47 47) u64 64),(R (R Z2460 u47 47) u64 64)⟩,⟨(R (R u63 (R (R (R Z3234 u31 31) u47 47) u61 61) 63) u64 64),(R (R Z7573 u24 24) u88 88),(R (R u63 (R (R (R Z3234 u31 31) u47 47) u61 61) 63) u64 64),(R (R u63 (R (R (R Z3234 u31 31) u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z1142 u88 88),Z4667,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1945,(R (R Z6056 u24 24) u88 88),Z1945,Z1945⟩,⟨(R u113 Z2604 113),(R Z7073 u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3589,(R (R Z7678 u24 24) u88 88),Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3614,(R (R (R Z7684 u24 24) u64 64) u88 88),(R u65 Z20 65)⟩,⟨Z1148,Z4688,Z1148,Z1148⟩,⟨Z1951,Z6148,Z1951,Z1951⟩,⟨(R u113 Z2615 113),(R Z7078 u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z3816,(R Z7796 u64 64),(R (R Z192 u72 72) u76 76)⟩,⟨Z1392,(R (R (R Z5004 u12 12) u76 76) u103 103),Z1392,Z1392⟩,⟨(R u109 Z2121 109),Z6496,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2785,(R Z7171 u64 64),Z2785,Z2785⟩⟩,⟨⟨(R Z509 u76 76),(R (R Z4114 u12 12) u76 76),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u93 Z1580 93),Z5419,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2241,Z6746,Z2241,Z2241⟩,⟨Z2989,(R Z7453 u80 80),Z2989,Z2989⟩⟩,⟨⟨Z981,(R Z4482 u103 103),Z981,Z981⟩,⟨Z1818,(R Z5682 u103 103),Z1818,Z1818⟩,⟨Z2473,Z6851,Z2473,Z2473⟩,⟨Z3306,Z7580,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3651,Z7710,(R u1 Z38 1)⟩,⟨Z1200,(R (R Z4946 u12 12) u76 76),Z1200,Z1200⟩,⟨Z1974,(R (R Z6248 u24 24) u88 88),Z1974,Z1974⟩,⟨Z2670,(R Z7106 u64 64),Z2670,Z2670⟩⟩,⟨⟨(R u78 Z293 78),Z3868,(R Z7816 u64 64),(R u78 Z293 78)⟩,⟨(R u60 Z1417 60),(R (R Z5024 u12 12) u76 76),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2164,Z6560,Z2164,Z2164⟩,⟨(R (R Z2837 u103 103) u127 127),(R (R Z7332 u24 24) u88 88),(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨(R (R u78 (R Z720 u77 77) 78) u80 80),Z4306,(R (R u78 (R Z720 u77 77) 78) u80 80),(R (R u78 (R Z720 u77 77) 78) u80 80)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5524 u103 103),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R (R Z2292 u76 76) u124 124),(R Z6787 u80 80),(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨(R u63 Z3011 63),(R Z7470 u80 80),(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨Z1005,Z4534,Z1005,Z1005⟩,⟨Z1834,Z5757,Z1834,Z1834⟩,⟨(R u113 Z2511 113),Z6872,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3339,(R Z7632 u64 64),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3708,Z7745,(R u65 Z71 65)⟩,⟨Z1330,(R (R Z4966 u12 12) u76 76),Z1330,Z1330⟩,⟨Z2033,(R Z6332 u80 80),Z2033,Z2033⟩,⟨Z2738,Z7125,Z2738,Z2738⟩⟩,⟨⟨(R u8 Z354 8),(R (R Z4060 u12 12) u76 76),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R (R Z1465 u76 76) u124 124),(R (R Z5049 u12 12) u76 76),(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨Z2186,(R Z6628 u64 64),Z2186,Z2186⟩,⟨Z2874,Z7378,Z2874,Z2874⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4370,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1733,(R Z5561 u103 103),Z1733,Z1733⟩,⟨(R u109 Z2325 109),Z6811,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u60 Z3066 60),(R (R Z7501 u24 24) u88 88),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z1039,Z4582,Z1039,Z1039⟩,⟨Z1856,Z5803,Z1856,Z1856⟩,⟨(R u49 Z2528 49),(R (R Z6972 u24 24) u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3465,(R (R Z7650 u24 24) u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3761,Z7771,(R u65 Z126 65)⟩,⟨Z1356,(R (R Z4984 u12 12) u76 76),Z1356,Z1356⟩,⟨(R u8 Z2050 8),Z6432,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨Z2768,Z7148,Z2768,Z2768⟩⟩,⟨⟨Z406,(R (R Z4084 u12 12) u76 76),Z406,Z406⟩,⟨(R u29 Z1501 29),Z5366,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2221,Z6696,Z2221,Z2221⟩,⟨(R u113 Z2928 113),(R (R (R Z7429 u24 24) u80 80) u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z931,Z4434,Z931,Z931⟩,⟨Z1765,Z5619,Z1765,Z1765⟩,⟨(R u109 Z2363 109),Z6830,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3183 u61 61),(R Z7538 u64 64),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨(R Z1117 u24 24),(R Z4630 u103 103),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u45 Z1873 45),Z5988,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u49 Z2576 49),(R Z7026 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3530,(R (R (R Z7666 u24 24) u64 64) u88 88),Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3619,Z7689,(R u65 Z24 65)⟩,⟨(R (R Z1172 u24 24) u31 31),Z4714,(R (R Z1172 u24 24) u31 31),(R (R Z1172 u24 24) u31 31)⟩,⟨Z1957,Z6184,Z1957,Z1957⟩,⟨Z2628,(R (R Z7083 u24 24) u88 88),Z2628,Z2628⟩⟩,⟨⟨(R u65 Z227 65),Z3825,Z7800,(R u65 Z227 65)⟩,⟨Z1396,(R (R Z5008 u12 12) u76 76),Z1396,Z1396⟩,⟨Z2136,Z6512,Z2136,Z2136⟩,⟨(R u63 Z2795 63),(R (R (R Z7237 u24 24) u64 64) u88 88),(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨Z554,Z4256,Z554,Z554⟩,⟨Z1606,Z5429,Z1606,Z1606⟩,⟨(R u60 Z2245 60),Z6770,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R Z2993 u124 124),(R Z7457 u80 80),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z985,Z4492,Z985,Z985⟩,⟨Z1822,(R Z5709 u103 103),Z1822,Z1822⟩,⟨(R Z2483 u80 80),Z6856,(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨(R (R Z3313 u124 124) u127 127),Z7602,(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3677,Z7724,(R u1 Z43 1)⟩,⟨(R u93 Z1286 93),(R (R Z4952 u12 12) u76 76),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1983,Z6272,Z1983,Z1983⟩,⟨(R Z2678 u124 124),(R (R Z7110 u24 24) u88 88),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u15 (R u8 Z305 8) 15),Z3876,Z7824,(R u15 (R u8 Z305 8) 15)⟩,⟨Z1424,(R (R (R Z5030 u12 12) u76 76) u103 103),Z1424,Z1424⟩,⟨Z2171,Z6576,Z2171,Z2171⟩,⟨Z2841,(R (R Z7341 u24 24) u88 88),Z2841,Z2841⟩⟩,⟨⟨(R (R u15 (R Z745 u13 13) 15) u31 31),Z4320,(R (R u15 (R Z745 u13 13) 15) u31 31),(R (R u15 (R Z745 u13 13) 15) u31 31)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5534 u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 Z2299 45),(R (R Z6794 u24 24) u88 88),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z7476 u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z1018,Z4547,Z1018,Z1018⟩,⟨Z1838,(R Z5766 u103 103),Z1838,Z1838⟩,⟨(R u113 Z2515 113),Z6879,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3355,(R (R Z7636 u24 24) u88 88),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3719,Z7750,(R u1 Z92 1)⟩,⟨Z1337,(R (R Z4970 u12 12) u76 76),Z1337,Z1337⟩,⟨(R u8 Z2037 8),(R (R Z6348 u64 64) u80 80),(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨Z2749,Z7129,Z2749,Z2749⟩⟩,⟨⟨(R u8 Z360 8),(R (R Z4066 u12 12) u76 76),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R (R (R u29 (R Z1483 u13 13) 29) u31 31) u61 61),Z5330,(R (R (R u29 (R Z1483 u13 13) 29) u31 31) u61 61),(R (R (R u29 (R Z1483 u13 13) 29) u31 31) u61 61)⟩,⟨Z2191,Z6644,Z2191,Z2191⟩,⟨Z2883,(R (R Z7410 u64 64) u80 80),Z2883,Z2883⟩⟩,⟨⟨Z894,Z4386,Z894,Z894⟩,⟨Z1737,Z5570,Z1737,Z1737⟩,⟨(R u45 Z2331 45),(R (R Z6818 u24 24) u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R (R u60 Z3074 60) u64 64),(R (R Z7505 u24 24) u88 88),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R u29 Z1044 29),(R Z4592 u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1860,(R Z5821 u103 103),Z1860,Z1860⟩,⟨(R u49 Z2532 49),(R (R Z6976 u24 24) u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3491,(R (R Z7654 u24 24) u88 88),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3765,(R Z7775 u64 64),(R u65 Z130 65)⟩,⟨Z1360,(R (R Z4989 u12 12) u76 76),Z1360,Z1360⟩,⟨Z2070,(R Z6448 u64 64),Z2070,Z2070⟩,⟨Z2772,Z7152,Z2772,Z2772⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4091 u12 12) u76 76) u103 103),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1507 29),Z5375,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2225,(R Z6712 u64 64),Z2225,Z2225⟩,⟨Z2946,(R (R (R (R Z7433 u24 24) u64 64) u80 80) u88 88),Z2946,Z2946⟩⟩,⟨⟨Z936,(R Z4440 u103 103),Z936,Z936⟩,⟨Z1788,Z5638,Z1788,Z1788⟩,⟨(R (R (R Z2433 u79 79) u103 103) u127 127),Z6837,(R (R (R Z2433 u79 79) u103 103) u127 127),(R (R (R Z2433 u79 79) u103 103) u127 127)⟩,⟨Z3199,(R Z7556 u64 64),Z3199,Z3199⟩⟩,⟨⟨Z1127,(R Z4643 u103 103),Z1127,Z1127⟩,⟨(R Z1920 u103 103),Z6004,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2587 49),Z7060,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3542,(R (R Z7671 u24 24) u88 88),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3637,Z7698,(R u65 Z28 65)⟩,⟨Z1191,(R (R Z4938 u12 12) u76 76),Z1191,Z1191⟩,⟨Z1963,Z6200,Z1963,Z1963⟩,⟨(R u60 Z2646 60),Z7089,(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨Z247,Z3830,Z7805,Z247⟩,⟨Z1407,(R (R Z5014 u12 12) u76 76),Z1407,Z1407⟩,⟨Z2151,Z6528,Z2151,Z2151⟩,⟨Z2803,Z7273,Z2803,Z2803⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),Z4264,(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨(R (R (R Z1630 u24 24) u31 31) u64 64),Z5459,(R (R (R Z1630 u24 24) u31 31) u64 64),(R (R (R Z1630 u24 24) u31 31) u64 64)⟩,⟨(R u60 Z2256 60),Z6777,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R Z2998 u124 124),(R Z7462 u80 80),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z991,Z4506,Z991,Z991⟩,⟨Z1826,(R Z5727 u103 103),Z1826,Z1826⟩,⟨(R Z2487 u80 80),Z6860,(R Z2487 u80 80),(R Z2487 u80 80)⟩,⟨Z3319,Z7608,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3684,Z7736,(R u65 Z63 65)⟩,⟨(R u93 Z1299 93),(R (R Z4956 u12 12) u76 76),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1996,(R Z6292 u64 64),Z1996,Z1996⟩,⟨(R u113 Z2708 113),(R (R Z7114 u24 24) u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3880,(R Z7836 u64 64),(R u15 Z315 15)⟩,⟨Z1440,(R (R Z5036 u12 12) u76 76),Z1440,Z1440⟩,⟨Z2177,Z6592,Z2177,Z2177⟩,⟨(R (R Z2864 u24 24) u64 64),Z7362,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u15 (R u8 Z785 8) 15),Z4332,(R u15 (R u8 Z785 8) 15),(R u15 (R u8 Z785 8) 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5547,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 Z2314 109),Z6800,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z7484 u80 80),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z1025,(R Z4558 u103 103),Z1025,Z1025⟩,⟨Z1848,(R Z5790 u103 103),Z1848,Z1848⟩,⟨(R u113 Z2519 113),(R (R Z6889 u24 24) u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3395,(R (R Z7641 u24 24) u88 88),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3733,Z7754,(R u1 Z102 1)⟩,⟨Z1346,(R (R Z4974 u12 12) u76 76),Z1346,Z1346⟩,⟨Z2041,Z6392,Z2041,Z2041⟩,⟨Z2755,(R Z7136 u64 64),Z2755,Z2755⟩⟩,⟨⟨(R u8 Z368 8),(R (R Z4072 u12 12) u76 76),(R u8 Z368 8),(R u8 Z368 8)⟩,⟨(R u93 Z1488 93),Z5341,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2205,Z6660,Z2205,Z2205⟩,⟨(R Z2890 u88 88),(R Z7416 u80 80),(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨Z908,Z4402,Z908,Z908⟩,⟨Z1752,Z5601,Z1752,Z1752⟩,⟨(R u45 Z2337 45),(R (R Z6822 u24 24) u88 88),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7509 u24 24) u88 88),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u93 Z1077 93),Z4606,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1864,(R Z5833 u103 103),Z1864,Z1864⟩,⟨(R u113 Z2552 113),Z6994,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3498,(R (R Z7658 u24 24) u88 88),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3774,Z7779,(R u8 Z160 8)⟩,⟨Z1376,(R (R (R Z4994 u12 12) u76 76) u103 103),Z1376,Z1376⟩,⟨(R (R Z2080 u72 72) u103 103),(R (R Z6464 u24 24) u88 88),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2776,(R Z7157 u64 64),Z2776,Z2776⟩⟩,⟨⟨Z459,(R (R Z4099 u12 12) u76 76),Z459,Z459⟩,⟨(R u93 (R u78 Z1529 78) 93),Z5383,(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨Z2232,Z6734,Z2232,Z2232⟩,⟨(R u60 Z2958 60),(R (R Z7443 u64 64) u80 80),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z960,Z4448,Z960,Z960⟩,⟨Z1800,(R Z5664 u103 103),Z1800,Z1800⟩,⟨(R Z2457 u47 47),Z6841,(R Z2457 u47 47),(R Z2457 u47 47)⟩,⟨Z3208,(R (R Z7570 u24 24) u88 88),Z3208,Z3208⟩⟩,⟨⟨Z1139,Z4659,Z1139,Z1139⟩,⟨Z1937,Z6020,Z1937,Z1937⟩,⟨(R u49 Z2591 49),(R (R (R Z7070 u24 24) u80 80) u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3566,(R (R Z7675 u24 24) u88 88),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3644,Z7706,(R u65 Z32 65)⟩,⟨(R Z1196 u88 88),(R (R Z4942 u12 12) u76 76),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1969,Z6224,Z1969,Z1969⟩,⟨Z2661,Z7097,Z2661,Z2661⟩⟩,⟨⟨Z283,Z3858,Z7809,Z283⟩,⟨Z1411,(R (R Z5019 u12 12) u76 76),Z1411,Z1411⟩,⟨Z2159,Z6544,Z2159,Z2159⟩,⟨Z2820,(R Z7305 u80 80),Z2820,Z2820⟩⟩,⟨⟨(R u78 Z714 78),Z4278,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5482 u103 103),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2270,(R Z6783 u80 80),Z2270,Z2270⟩,⟨(R u63 (R u60 Z3004 60) 63),(R Z7466 u80 80),(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨Z998,(R Z4523 u103 103),Z998,Z998⟩,⟨Z1830,Z5743,Z1830,Z1830⟩,⟨(R u113 Z2507 113),Z6864,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3331,Z7613,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3690,Z7741,(R u65 Z67 65)⟩,⟨Z1322,(R (R Z4960 u12 12) u76 76),Z1322,Z1322⟩,⟨(R Z2002 u47 47),(R Z6312 u80 80),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u113 Z2720 113),Z7118,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3884,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R Z1461 u124 124),(R (R Z5042 u12 12) u76 76),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨Z2182,Z6608,Z2182,Z2182⟩,⟨Z2868,Z7371,Z2868,Z2868⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4340 u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1723,Z5555,Z1723,Z1723⟩,⟨(R u109 Z2319 109),Z6807,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u60 Z3056 60),(R (R Z7489 u24 24) u88 88),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z1035,Z4566,Z1035,Z1035⟩,⟨Z1852,Z5796,Z1852,Z1852⟩,⟨(R u49 Z2524 49),(R Z6941 u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3427,(R (R Z7645 u24 24) u88 88),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3739,(R Z7767 u64 64),(R u65 Z116 65)⟩,⟨Z1352,(R (R Z4980 u12 12) u76 76),Z1352,Z1352⟩,⟨(R u8 Z2046 8),Z6412,(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨Z2760,Z7143,Z2760,Z2760⟩⟩,⟨⟨(R (R u8 Z376 8) u24 24),(R (R Z4078 u12 12) u76 76),(R (R u8 Z376 8) u24 24),(R (R u8 Z376 8) u24 24)⟩,⟨(R u93 Z1493 93),Z5353,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2217,Z6676,Z2217,Z2217⟩,⟨(R u49 Z2895 49),(R (R (R Z7425 u24 24) u80 80) u88 88),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z924,Z4428,Z924,Z924⟩,⟨Z1760,Z5612,Z1760,Z1760⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (R Z6826 u24 24) u88 88),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R (R Z3179 u61 61) u64 64),Z7524,(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨Z1095,Z4615,Z1095,Z1095⟩,⟨Z1868,Z5964,Z1868,Z1868⟩,⟨(R u113 Z2556 113),Z7011,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3506,(R (R Z7662 u24 24) u88 88),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),Z3799,Z7787,(R (R Z188 u72 72) u76 76)⟩,⟨Z1388,(R (R Z4998 u12 12) u76 76),Z1388,Z1388⟩,⟨Z2107,(R (R Z6480 u24 24) u88 88),Z2107,Z2107⟩,⟨Z2781,Z7163,Z2781,Z2781⟩⟩,⟨⟨Z495,(R (R Z4105 u12 12) u76 76),Z495,Z495⟩,⟨(R u93 Z1533 93),Z5399,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2237,Z6739,Z2237,Z2237⟩,⟨Z2965,(R Z7447 u80 80),Z2965,Z2965⟩⟩,⟨⟨Z969,Z4464,Z969,Z969⟩,⟨(R Z1813 u103 103),(R Z5672 u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2466,(R Z6847 u64 64),Z2466,Z2466⟩,⟨(R (R u63 (R (R (R Z3235 u31 31) u47 47) u61 61) 63) u64 64),(R (R Z7574 u24 24) u88 88),(R (R u63 (R (R (R Z3235 u31 31) u47 47) u61 61) 63) u64 64),(R (R u63 (R (R (R Z3235 u31 31) u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z1143 u88 88),Z4668,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1946,Z6072,Z1946,Z1946⟩,⟨(R u113 Z2605 113),(R Z7074 u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3591,(R (R Z7679 u24 24) u88 88),Z3591,Z3591⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34740 ok34740)
