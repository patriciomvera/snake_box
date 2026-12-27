import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s39019 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 2072701) (lf 936849886690279432) (lf 155653)) (node (lf 12416524455) (lf 1080953531236483100) (lf 127557308317776) (lf 12416524455)) (node (lf 44535120453641) (lf 6641584557038233780252) (lf 44535120453641) (lf 44535120453641)) (node (lf 7047258181) (lf 9150548930943806783542) (lf 7047258181) (lf 7047258181))) (node (node (lf 4899020807) (lf 3375389) (lf 9076770938758344933388) (lf 4899020807)) (node (lf 1974447) (lf 963870381587324982) (lf 1974447) (lf 1974447)) (node (lf 112713566560397) (lf 9298167905236374257692) (lf 112713566560397) (lf 112713566560397)) (node (lf 136904835899561) (lf 8855401037858544992332) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 82814444134824463330082835) (lf 3391821) (lf 828752501456273430) (lf 82814444134824463330082835)) (node (lf 135801968320663) (lf 15033720928) (lf 135801968320663) (lf 135801968320663)) (node (lf 52232775720983) (lf 9298239969427482083368) (lf 52232775720983) (lf 52232775720983)) (node (lf 140203907735783) (lf 1130481581190922252) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1564815) (lf 3219847) (lf 8560262118987189125158) (lf 1564815)) (node (lf 1581247) (lf 783718697226534928) (lf 1581247) (lf 1581247)) (node (lf 2056403) (lf 7527136372163099492404) (lf 2056403) (lf 2056403)) (node (lf 69827109511283) (lf 1130537660042870852) (lf 69827109511283) (lf 69827109511283)))) (node (node (node (lf 1335443) (lf 14093884496544365527102) (lf 8560181037701221892104) (lf 1335443)) (node (lf 8560118005452542083208) (lf 1008898686447255592) (lf 135255500439656) (lf 8560118005452542083208)) (node (lf 114912455614661) (lf 9150368772665060474908) (lf 114912455614661) (lf 114912455614661)) (node (lf 16443547813) (lf 8265060184905422045248) (lf 16443547813) (lf 16443547813))) (node (node (lf 1138699) (lf 3309863) (lf 90169483231246) (lf 1138699)) (node (lf 16308920467) (lf 963875879145463872) (lf 16308920467) (lf 16308920467)) (node (lf 5436432399) (lf 8264952085320225423400) (lf 5436432399) (lf 5436432399)) (node (lf 15906726059) (lf 136353804124246) (lf 15906726059) (lf 15906726059))) (node (node (lf 99516339626117) (lf 3277145) (lf 114359276273686) (lf 99516339626117)) (node (lf 1116994424628740264) (lf 17047249022) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 135804250415303) (lf 100067235512366) (lf 135804250415303) (lf 135804250415303)) (node (lf 1657386792662138960) (lf 1130538755930636302) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 1351717) (lf 1597475) (lf 1107994372333289542) (lf 1351717)) (node (lf 1581247) (lf 1135002771930857488) (lf 1581247) (lf 1581247)) (node (lf 1826911) (lf 9298077846437966217268) (lf 1826911) (lf 1826911)) (node (lf 136905775440087) (lf 16846094424) (lf 136905775440087) (lf 136905775440087)))) (node (node (node (lf 11074084997) (lf 3326211) (lf 129751499767816) (lf 11074084997)) (node (lf 1351821) (lf 963865983540813870) (lf 1351821) (lf 1351821)) (node (lf 128107668971721) (lf 9371765730346996776988) (lf 128107668971721) (lf 128107668971721)) (node (lf 15638257863) (lf 9150593972437638709312) (lf 15638257863) (lf 15638257863))) (node (node (lf 9887797112474035109892) (lf 3359031) (lf 7674521155976508391444) (lf 9887797112474035109892)) (node (lf 101716973625493) (lf 13422362691) (lf 101716973625493) (lf 101716973625493)) (node (lf 7583965257) (lf 9298023796645367906344) (lf 7583965257) (lf 7583965257)) (node (lf 132507057873101) (lf 9371954913417183887446) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 14429642887) (lf 3260771) (lf 1071957877390688292) (lf 14429642887)) (node (lf 1548459) (lf 1135030262339436640) (lf 1548459) (lf 1548459)) (node (lf 66526963769431) (lf 8855337970971087274030) (lf 66526963769431) (lf 66526963769431)) (node (lf 16577896691) (lf 1130534358420930582) (lf 16577896691) (lf 16577896691))) (node (node (lf 25841275035655) (lf 548880) (lf 7969885260326791331908) (lf 25841275035655)) (node (lf 11953940559313576148996) (lf 1144014369366392848) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1585320401457348696) (lf 9371954894725486215220) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 2039929) (lf 8707493781512778776584) (lf 2039929) (lf 2039929)))) (node (node (node (lf 2617434119) (lf 3244301) (lf 7969732107153134878732) (lf 2617434119)) (node (lf 11142328850567594852366) (lf 12080144436) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 15772246155) (lf 9150503880653881835548) (lf 15772246155) (lf 15772246155)) (node (lf 66527500509225) (lf 139651399532616) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 11745222795) (lf 3547567) (lf 7969876226739257507860) (lf 11745222795)) (node (lf 11437512784544503578646) (lf 963882476215304227) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 123709085556937) (lf 9371864816135868874792) (lf 123709085556937) (lf 123709085556937)) (node (lf 1957999) (lf 1130484879457419272) (lf 1957999) (lf 1957999))) (node (node (lf 1286173) (lf 3408241) (lf 8707908128071660404772) (lf 1286173)) (node (lf 1581245) (lf 1144050655733727352) (lf 1581245) (lf 1581245)) (node (lf 136354006221000) (lf 8265105211006091182126) (lf 136354006221000) (lf 136354006221000)) (node (lf 13724918087124272316468) (lf 1130538757541249062) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 6715398561535624495238) (lf 878297595318222876) (lf 7969930297422576746566) (lf 6715398561535624495238)) (node (lf 127008023060679) (lf 1117004865827602448) (lf 127008023060679) (lf 127008023060679)) (node (lf 1876163) (lf 9371846809433940754486) (lf 1876163) (lf 1876163)) (node (lf 136905641238713) (lf 828744803935240200) (lf 136905641238713) (lf 136905641238713))))) (node (node (node (node (lf 1106053) (lf 14020088513050675216444) (lf 1071957875511640072) (lf 1106053)) (node (lf 128105521160359) (lf 1134992876326379548) (lf 135253889826896) (lf 128105521160359)) (node (lf 48933703852101) (lf 7895963154052764991516) (lf 48933703852101) (lf 48933703852101)) (node (lf 7315693605) (lf 9150593966940080570422) (lf 7315693605) (lf 7315693605))) (node (node (lf 4899086345) (lf 3490077) (lf 6051198666989325418510) (lf 4899086345)) (node (lf 1974465) (lf 1116992774085738550) (lf 1974465) (lf 1974465)) (node (lf 114912724033677) (lf 9372026939125384740892) (lf 114912724033677) (lf 114912724033677)) (node (lf 132506789159081) (lf 8855446073854818779212) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 12013723795) (lf 3359055) (lf 9076545764274534137878) (lf 12013723795)) (node (lf 9076626847213796245654) (lf 16107044931) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 65426781003847) (lf 7379508373079091216430) (lf 65426781003847) (lf 65426781003847)) (node (lf 1144046262788374758) (lf 1130512367516958732) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 1843357) (lf 3441021) (lf 127554489745446) (lf 1843357)) (node (lf 17114325175) (lf 11274616848) (lf 17114325175) (lf 17114325175)) (node (lf 6510321741) (lf 9371810779537410097204) (lf 6510321741) (lf 6510321741)) (node (lf 69826975260759) (lf 16845930564) (lf 69826975260759) (lf 69826975260759)))) (node (node (node (lf 872488965) (lf 1148555360443678942) (lf 7969930263337716285448) (lf 872488965)) (node (lf 10994736874783047434250) (lf 1134999476013858856) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 119311039013063) (lf 98966515908636) (lf 119311039013063) (lf 119311039013063)) (node (lf 7449944167) (lf 9371864829330008408128) (lf 7449944167) (lf 7449944167))) (node (node (lf 9597722763) (lf 3162411) (lf 936849887092932622) (lf 9597722763)) (node (lf 64324987297813) (lf 1008911876090257472) (lf 64324987297813) (lf 64324987297813)) (node (lf 7449747471) (lf 7084369471799921393704) (lf 7449747471) (lf 7449747471)) (node (lf 1941613) (lf 136354475212896) (lf 1941613) (lf 1941613))) (node (node (lf 98966046916740) (lf 3539291) (lf 127553416003606) (lf 98966046916740)) (node (lf 499763) (lf 1080981571400237142) (lf 499763) (lf 499763)) (node (lf 118211661586583) (lf 9371765740242601426990) (lf 118211661586583) (lf 118211661586583)) (node (lf 132507192074449) (lf 1130511268542185492) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 88255274414891845003001860) (lf 95668450738192) (lf 1071971072872398928) (lf 88255274414891845003001860)) (node (lf 565315) (lf 918833285130780688) (lf 565315) (lf 565315)) (node (lf 778327) (lf 131953475846196) (lf 778327) (lf 778327)) (node (lf 140204310421687) (lf 1130534364192292972) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 13221601413) (lf 3482023) (lf 6051171644292049518604) (lf 13221601413)) (node (lf 1941645) (lf 1080959579020197934) (lf 1941645) (lf 1941645)) (node (lf 8560262142083443769540) (lf 8265006121918684200988) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040911015) (lf 9372026958916594040896) (lf 16040911015) (lf 16040911015))) (node (node (lf 13758472331) (lf 3359035) (lf 8781388850795878055956) (lf 13758472331)) (node (lf 134702322458773) (lf 1008916278633300040) (lf 134702322458773) (lf 134702322458773)) (node (lf 7583965201) (lf 7896107275837910876200) (lf 7583965201) (lf 7583965201)) (node (lf 15906726093) (lf 9298276023513268551766) (lf 15906726093) (lf 15906726093))) (node (node (lf 1543675913) (lf 3211625) (lf 8781532974780047196196) (lf 1543675913)) (node (lf 2056383) (lf 1144037459110920259) (lf 2056383) (lf 2056383)) (node (lf 8120901719) (lf 7896125293534955274286) (lf 8120901719) (lf 8120901719)) (node (lf 16577880243) (lf 891802890870751259) (lf 16577880243) (lf 16577880243))) (node (node (lf 30239724199943) (lf 123151745310736) (lf 7969930296323065118788) (lf 30239724199943)) (node (lf 125907571875973) (lf 1116998268757737488) (lf 125907571875973) (lf 125907571875973)) (node (lf 15101321433) (lf 9298276004821570879540) (lf 15101321433) (lf 15101321433)) (node (lf 66528306077785) (lf 828740405888663560) (lf 66528306077785) (lf 66528306077785)))) (node (node (node (lf 10134560903) (lf 3244303) (lf 891813890684928012) (lf 10134560903)) (node (lf 16040452267) (lf 1008905283517022260) (lf 16040452267) (lf 16040452267)) (node (lf 59928820162629) (lf 123155772080156) (lf 59928820162629) (lf 59928820162629)) (node (lf 108807751456828358694338600) (lf 9371909869724328706120) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 44531361898509) (lf 3260741) (lf 7969885233938512265236) (lf 44531361898509)) (node (lf 101717107957911) (lf 1080976071694614604) (lf 101717107957911) (lf 101717107957911)) (node (lf 123159329734856) (lf 136350717116456) (lf 123159329734856) (lf 123159329734856)) (node (lf 8523751535) (lf 138001058430984) (lf 8523751535) (lf 8523751535))) (node (node (lf 10478164980977407000588) (lf 3195253) (lf 9076870031144286797860) (lf 10478164980977407000588)) (node (lf 16980091061) (lf 1144052856904466556) (lf 16980091061) (lf 16980091061)) (node (lf 761939) (lf 9371909855430677545006) (lf 761939) (lf 761939)) (node (lf 139104664576181) (lf 138003206307928) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 8486322024707295297670) (lf 900805692213452828) (lf 8560262136579375169606) (lf 8486322024707295297670)) (node (lf 1035945575462789314) (lf 16107044880) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1892547) (lf 8855355989767643299894) (lf 1892547) (lf 1892547)) (node (lf 1121531563521933496) (lf 82472499068936) (lf 1121531563521933496) (lf 1121531563521933496))))) (node (node (node (node (lf 1597573) (lf 1139548161054703804) (lf 7674728314962298044424) (lf 1597573)) (node (lf 15637749925) (lf 1144021518205829148) (lf 9003074076237361938520) (lf 15637749925)) (node (lf 48933166948361) (lf 6641611578635998052380) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906709733) (lf 9372026953419035902006) (lf 15906709733) (lf 15906709733))) (node (node (lf 110512261111943) (lf 3227941) (lf 828752500919402510) (lf 110512261111943)) (node (lf 3691421747) (lf 1144014371850010678) (lf 3691421747) (lf 3691421747)) (node (lf 121509793800333) (lf 6641611585233067819048) (lf 121509793800333) (lf 121509793800333)) (node (lf 8855486620552901755048) (lf 9150666036628746534988) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1946329107) (lf 3244369) (lf 936849887629803542) (lf 1946329107)) (node (lf 101717107974313) (lf 16644595832) (lf 101717107974313) (lf 101717107974313)) (node (lf 103367511432038939215151126) (lf 8264952088618760306734) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1144046262788341934) (lf 1130537656284774412) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 303139) (lf 3359103) (lf 972885284000301124) (lf 303139)) (node (lf 1581121) (lf 1144006672784883728) (lf 1581121) (lf 1581121)) (node (lf 6241755165) (lf 8855337974269622157364) (lf 6241755165) (lf 6241755165)) (node (lf 69826975031351) (lf 16845946950) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 1409392645) (lf 9408965512754617893054) (lf 114358336749576) (lf 1409392645)) (node (lf 11745452171) (lf 819750800632234030) (lf 11745452171) (lf 11745452171)) (node (lf 119310502125705) (lf 9297969746852769595420) (lf 119310502125705) (lf 119310502125705)) (node (lf 7986864231) (lf 136352327729216) (lf 7986864231) (lf 7986864231))) (node (node (lf 1155085) (lf 3408175) (lf 107761669537806) (lf 1155085)) (node (lf 101716973740181) (lf 1116998271643877440) (lf 101716973740181) (lf 101716973740181)) (node (lf 12322920481182422974478) (lf 8264961092519480180776) (lf 12322920481182422974478) (lf 12322920481182422974478)) (node (lf 68727060930661) (lf 138554572243056) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 5838659603) (lf 3440993) (lf 135249997512726) (lf 5838659603)) (node (lf 516147) (lf 1135024764781297750) (lf 516147) (lf 516147)) (node (lf 9076798002144061571270) (lf 7896071250339426730030) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16175177961) (lf 1130537656821645332) (lf 16175177961) (lf 16175177961))) (node (node (lf 15369314469) (lf 105564055535632) (lf 14497022040) (lf 15369314469)) (node (lf 1614019) (lf 1135006070465789968) (lf 1614019) (lf 1614019)) (node (lf 17114603743) (lf 8265105214304626065460) (lf 17114603743) (lf 17114603743)) (node (lf 140204310192311) (lf 1130538762373087342) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 7231862348606289805445) (lf 3178761) (lf 7969660049559096819724) (lf 7231862348606289805445)) (node (lf 1433647) (lf 1135014320159031342) (lf 1433647) (lf 1433647)) (node (lf 8560262142083443769480) (lf 9371810766343270563868) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 9076870068535266164902) (lf 8855355999663247949896) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 13758603405) (lf 3522875) (lf 882806691967041556) (lf 13758603405)) (node (lf 9002839869819446395028) (lf 1117002666804314179) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 62128917192781) (lf 9298059825442386935848) (lf 62128917192781) (lf 62128917192781)) (node (lf 139104396091597) (lf 9372026976508780085344) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 153933104447496) (lf 3342697) (lf 8707755005684329529380) (lf 153933104447496)) (node (lf 1126004373065187498) (lf 1117024657037197379) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 8120901705) (lf 9298077843139431333934) (lf 8120901705) (lf 8120901705)) (node (lf 68727597867123) (lf 101166210138139) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 88859811120685952352403462) (lf 136347495456784) (lf 8560262135479863541828) (lf 88859811120685952352403462)) (node (lf 1026930679425286276) (lf 13422362640) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15101272273) (lf 105565330604086) (lf 15101272273) (lf 15101272273)) (node (lf 1693419988130267224) (lf 78074452492296) (lf 1693419988130267224) (lf 1693419988130267224)))) (node (node (node (lf 11208351879) (lf 3490065) (lf 12349177868) (lf 11208351879)) (node (lf 12819226767) (lf 864791194952532022) (lf 12819226767) (lf 12819226767)) (node (lf 59928551661581) (lf 139648446742556) (lf 59928551661581) (lf 59928551661581)) (node (lf 132506789404873) (lf 9372026963314640552008) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 10035389073414974177288) (lf 3211591) (lf 8560226080294565445652) (lf 10035389073414974177288)) (node (lf 135802505339063) (lf 1135019264605519939) (lf 135802505339063) (lf 135802505339063)) (node (lf 1080987069898653896) (lf 8855401018067335692328) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 69826438324271) (lf 1130522262853320712) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 10537312397) (lf 3252619) (lf 972878685722574886) (lf 10537312397)) (node (lf 1564735) (lf 819740897712504848) (lf 1564735) (lf 1564735)) (node (lf 1827037) (lf 9372026949020989390894) (lf 1827037) (lf 1827037)) (node (lf 139104664461493) (lf 138005085356148) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 57727112241161) (lf 10940022812) (lf 127556637229126) (lf 57727112241161)) (node (lf 1035945575395639430) (lf 1117010363385823248) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1925283) (lf 117659958689846) (lf 1925283) (lf 1925283)) (node (lf 1121530463204868280) (lf 90169080578056) (lf 1121530463204868280) (lf 1121530463204868280))))) (node (node (node (node (lf 1597575) (lf 2089087) (lf 8781532959386884407304) (lf 1597575)) (node (lf 12416524425) (lf 918826688060915747) (lf 135254426697816) (lf 12416524425)) (node (lf 57729796874249) (lf 95667980976156) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443613413) (lf 109964048269376) (lf 16443613413) (lf 16443613413))) (node (node (lf 900812293645844612) (lf 3162407) (lf 8560027918612425900046) (lf 900812293645844612)) (node (lf 12148170899) (lf 12886237248) (lf 12148170899) (lf 12148170899)) (node (lf 8707800064226900869260) (lf 8264925063722461151272) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1925227) (lf 9372062994310682837068) (lf 1925227) (lf 1925227))) (node (node (lf 3557007381) (lf 3424599) (lf 8560172038198548529174) (lf 3557007381)) (node (lf 136902151184565) (lf 16913031292) (lf 136902151184565) (lf 136902151184565)) (node (lf 135804250415315) (lf 9371756733043346669614) (lf 135804250415315) (lf 135804250415315)) (node (lf 62129856946257) (lf 1130531059349127182) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1351843) (lf 3473791) (lf 972886383511928902) (lf 1351843)) (node (lf 175926223028284) (lf 900815587817930768) (lf 175926223028284) (lf 175926223028284)) (node (lf 15101304989) (lf 7896125296833490157620) (lf 15101304989) (lf 15101304989)) (node (lf 136905775538359) (lf 1130534362850115672) (lf 136905775538359) (lf 136905775538359)))) (node (node (node (lf 4630683653) (lf 3219847) (lf 118756383326216) (lf 4630683653)) (node (lf 1941675) (lf 918829986596020270) (lf 1941675) (lf 1941675)) (node (lf 114912455598217) (lf 100066027552796) (lf 114912455598217) (lf 114912455598217)) (node (lf 7986798631) (lf 8855401031261475225664) (lf 7986798631) (lf 7986798631))) (node (node (lf 42332338626565) (lf 3375413) (lf 8707836058382994440206) (lf 42332338626565)) (node (lf 134702322573461) (lf 1144019869408149568) (lf 134702322573461) (lf 134702322573461)) (node (lf 6510223437) (lf 7896071247040891846696) (lf 6510223437) (lf 6510223437)) (node (lf 110016824881924623630630988) (lf 139654889193596) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 12282159251) (lf 3539297) (lf 8707610890496253411364) (lf 12282159251)) (node (lf 417835) (lf 1144031961552699459) (lf 417835) (lf 417835)) (node (lf 9076798002144061472918) (lf 9371810776238875213870) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1990771) (lf 1130511268676403222) (lf 1990771) (lf 1990771))) (node (node (lf 15369412773) (lf 109964249595920) (lf 15973417070) (lf 15369412773)) (node (lf 1613893) (lf 12214255632) (lf 1613893) (lf 1613893)) (node (lf 2089183) (lf 9371909858729212428340) (lf 2089183) (lf 2089183)) (node (lf 9372063017957968232630) (lf 16846340214) (lf 9372063017957968232630) (lf 9372063017957968232630)))) (node (node (node (lf 4764803079) (lf 3326217) (lf 7231799293808627335180) (lf 4764803079)) (node (lf 61026049777679) (lf 918833285130903604) (lf 61026049777679) (lf 61026049777679)) (node (lf 876619) (lf 112160655638556) (lf 876619) (lf 876619)) (node (lf 66528037642341) (lf 123158724870216) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1140973575) (lf 3440961) (lf 1062950677062189076) (lf 1140973575)) (node (lf 30239992635415) (lf 13690830883) (lf 30239992635415) (lf 30239992635415)) (node (lf 53331750363153) (lf 8265060171711282511912) (lf 53331750363153) (lf 53331750363153)) (node (lf 16980484325) (lf 9372081028500401651824) (lf 16980484325) (lf 16980484325))) (node (node (lf 153937533632520) (lf 3342701) (lf 114360215797796) (lf 153937533632520)) (node (lf 4094074909) (lf 1135039060579942512) (lf 4094074909) (lf 4094074909)) (node (lf 136903762043081) (lf 131953073193006) (lf 136903762043081) (lf 136903762043081)) (node (lf 68727597867061) (lf 1130522264866586662) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 127004935774343) (lf 139648916504592) (lf 8707908145663846449220) (lf 127004935774343)) (node (lf 6912925767) (lf 1135017065582231568) (lf 6912925767) (lf 6912925767)) (node (lf 106994141370981130044981282) (lf 9371810780636921724982) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 136905775456473) (lf 7969660047360073564168) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 13356032135) (lf 3408153) (lf 7969930265536739541004) (lf 13356032135)) (node (lf 131403384938639) (lf 12215148598) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912724082885) (lf 9298122869240100470812) (lf 114912724082885) (lf 114912724082885)) (node (lf 136905372803301) (lf 136353133035596) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1204243) (lf 3375433) (lf 118757188632596) (lf 1204243)) (node (lf 100617327796375) (lf 1144026468625399884) (lf 100617327796375) (lf 100617327796375)) (node (lf 14430134419) (lf 8855446054063609479208) (lf 14430134419) (lf 14430134419)) (node (lf 7449927727) (lf 1130537656016338952) (lf 7449927727) (lf 7449927727))) (node (node (lf 990895282651824268) (lf 3449251) (lf 12349390886) (lf 990895282651824268)) (node (lf 4228309039) (lf 1080949679992307728) (lf 4228309039) (lf 4228309039)) (node (lf 1827027) (lf 7527091336166825705524) (lf 1827027) (lf 1827027)) (node (lf 1117027414004498612) (lf 1130522266879852612) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 1333122667058069512) (lf 963856087936163868) (lf 8707836094666878156880) (lf 1333122667058069512)) (node (lf 57729259987013) (lf 1144046255204073488) (lf 57729259987013) (lf 57729259987013)) (node (lf 8929278100447367282850) (lf 138550679928886) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2072827) (lf 8707610875103090622472) (lf 2072827) (lf 2072827)))))) (node (node (node (node (node (lf 286725) (lf 68727329366109) (lf 972878683709308936) (lf 286725)) (node (lf 11342766217) (lf 1080949679992627228) (lf 129756331606096) (lf 11342766217)) (node (lf 57730333745223) (lf 7084306414808068325404) (lf 57730333745223) (lf 57730333745223)) (node (lf 7047258149) (lf 9298122883533751631926) (lf 7047258149) (lf 7047258149))) (node (node (lf 1140924421) (lf 3391773) (lf 118756651761676) (lf 1140924421)) (node (lf 16174817455) (lf 1008906383028650038) (lf 16174817455) (lf 16174817455)) (node (lf 130305886871693) (lf 9371954881531346681884) (lf 130305886871693) (lf 130305886871693)) (node (lf 128108474212521) (lf 9150548943038434689100) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 10134659219) (lf 3457357) (lf 7305649325995941199894) (lf 10134659219)) (node (lf 7010591510958326464662) (lf 15033172035) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 65426915254343) (lf 9372026945722454507560) (lf 65426915254343) (lf 65426915254343)) (node (lf 140203907735727) (lf 1130494775330652172) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1826959) (lf 3375485) (lf 8707836071577133973542) (lf 1826959)) (node (lf 17114341567) (lf 864783491727163408) (lf 17114341567) (lf 17114341567)) (node (lf 2056395) (lf 105565196386356) (lf 2056395) (lf 2056395)) (node (lf 69827109511255) (lf 1130538759554515012) (lf 69827109511255) (lf 69827109511255)))) (node (node (node (lf 1597587) (lf 115457101795695841518534718) (lf 8707754990291166740488) (lf 1597587)) (node (lf 1400875) (lf 1008913530189774888) (lf 130857722298476) (lf 1400875)) (node (lf 119310502125765) (lf 9297942725255005323292) (lf 119310502125765) (lf 119310502125765)) (node (lf 15369543845) (lf 8855355995265201438784) (lf 15369543845) (lf 15369543845))) (node (node (lf 1006739467) (lf 3326247) (lf 828753600431046670) (lf 1006739467)) (node (lf 8929043885775664726162) (lf 963877535526600768) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 7449747527) (lf 9150395800859894513704) (lf 7449747527) (lf 7449747527)) (node (lf 16040943819) (lf 138552827412566) (lf 16040943819) (lf 16040943819))) (node (node (lf 810733704834072708) (lf 3359067) (lf 8707836062781040951318) (lf 810733704834072708)) (node (lf 1116998273120780456) (lf 1008923977362178134) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 119311441649815) (lf 7896026214343152943150) (lf 119311441649815) (lf 119311441649815)) (node (lf 1657386792527921232) (lf 16845488142) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 10773132748219717271556) (lf 131954482479139) (lf 13289062470) (lf 10773132748219717271556)) (node (lf 1581245) (lf 1144009971319816208) (lf 1581245) (lf 1581245)) (node (lf 6510338135) (lf 9371864822732938641460) (lf 6510338135) (lf 6510338135)) (node (lf 136905775440055) (lf 1130533264412213352) (lf 136905775440055) (lf 136905775440055)))) (node (node (node (lf 13221568645) (lf 3350935) (lf 130851011411976) (lf 13221568645)) (node (lf 1941669) (lf 1008901980485435427) (lf 1941669) (lf 1941669)) (node (lf 119311039013001) (lf 7527136358968959959068) (lf 119311039013001) (lf 119311039013001)) (node (lf 15638257831) (lf 9298167925027583557696) (lf 15638257831) (lf 15638257831))) (node (node (lf 9887797112474236461060) (lf 3424567) (lf 82473304375316) (lf 9887797112474236461060)) (node (lf 134702591025317) (lf 13423370312) (lf 134702591025317) (lf 134702591025317)) (node (lf 5436416017) (lf 9371810772940340330536) (lf 5436416017) (lf 5436416017)) (node (lf 16175177963) (lf 9150666042126304673878) (lf 16175177963) (lf 16175177963))) (node (node (lf 14429905047) (lf 3309923) (lf 12349374500) (lf 14429905047)) (node (lf 2056381) (lf 1135030259721961539) (lf 2056381) (lf 2056381)) (node (lf 6510288983) (lf 9298059828740921819182) (lf 6510288983) (lf 6510288983)) (node (lf 16443662547) (lf 1130537656955863062) (lf 16443662547) (lf 16443662547))) (node (node (lf 56628003282983) (lf 1597456) (lf 8560181070686570725444) (lf 56628003282983)) (node (lf 11953940561512599404548) (lf 918839882200645648) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1585320401457348688) (lf 9150666023434607001652) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 66528440393833) (lf 9076428662987640897544) (lf 66528440393833) (lf 66528440393833)))) (node (node (node (lf 4764917767) (lf 3293453) (lf 8781388846397831544844) (lf 4764917767)) (node (lf 11142328850567594819598) (lf 13087703092) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1053954476615417994) (lf 9298077833243826683932) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 108807751488355205487820872) (lf 8265105225299742343240) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 11745222791) (lf 3178821) (lf 8560172037099036901396) (lf 11745222791)) (node (lf 11437512780695877238806) (lf 963882476215304259) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 132505178579145) (lf 117659019165736) (lf 132505178579145) (lf 132505178579145)) (node (lf 69826572574827) (lf 1130485978969063432) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 33537050976269) (lf 3457393) (lf 8781695104366632828964) (lf 33537050976269)) (node (lf 16980123837) (lf 1144050653250650179) (lf 16980123837) (lf 16980123837)) (node (lf 1117015867454570696) (lf 8855401021365870575662) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 13724936101522781798452) (lf 16845684774) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 8486322024707362447522) (lf 878301993364799516) (lf 8560226107782356140102) (lf 8486322024707362447522)) (node (lf 118210990497927) (lf 1135019264605519888) (lf 118210990497927) (lf 118210990497927)) (node (lf 1876131) (lf 112162400469046) (lf 1876131) (lf 1876131)) (node (lf 136905641107641) (lf 7674521149379438624776) (lf 136905641107641) (lf 136905641107641))))) (node (node (node (node (lf 1138821) (lf 14020088513050138345532) (lf 1107986672530669576) (lf 1138821)) (node (lf 128104447402121) (lf 1135014318951071772) (lf 8707908156658962727000) (lf 128104447402121)) (node (lf 57729796874309) (lf 8264898035527627112476) (lf 57729796874309) (lf 57729796874309)) (node (lf 7852564549) (lf 9298167919530025418806) (lf 7852564549) (lf 7852564549))) (node (node (lf 40134926016521) (lf 3522845) (lf 6051207674188580175886) (lf 40134926016521)) (node (lf 16174817449) (lf 1116992771199623222) (lf 16174817449) (lf 16174817449)) (node (lf 121510062301325) (lf 9298275991627431346204) (lf 121510062301325) (lf 121510062301325)) (node (lf 136904835670185) (lf 9150593979034708475980) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 14161207443) (lf 3408207) (lf 91269531746326) (lf 14161207443)) (node (lf 9076653869361651826838) (lf 16107724912) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 65426780905495) (lf 7527082325669036064814) (lf 65426780905495) (lf 65426780905495)) (node (lf 9372026984762366017710) (lf 1130517865075179532) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1843393) (lf 3473789) (lf 130853024677926) (lf 1843393)) (node (lf 1564847) (lf 1008898681950502928) (lf 1564847) (lf 1564847)) (node (lf 8389402717) (lf 7527172400960118521908) (lf 8389402717) (lf 8389402717)) (node (lf 69826975260727) (lf 1130537660177088582) (lf 69826975260727) (lf 69826975260727)))) (node (node (node (lf 1409359877) (lf 1148555360443678910) (lf 8560226073697495678984) (lf 1409359877)) (node (lf 1433771) (lf 1135014319756378152) (lf 1433771) (lf 1433771)) (node (lf 128107132035271) (lf 7896017197248293535772) (lf 128107132035271) (lf 128107132035271)) (node (lf 7986815079) (lf 117660629778496) (lf 7986815079) (lf 7986815079))) (node (node (lf 13624254603) (lf 3244331) (lf 972878684111962126) (lf 13624254603)) (node (lf 11363464594523139899412) (lf 1008913531800387648) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 7449665551) (lf 7379517376979811090472) (lf 7449665551) (lf 7449665551)) (node (lf 68727060930667) (lf 138553498501216) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 98966516703364) (lf 3318163) (lf 129752439291926) (lf 98966516703364)) (node (lf 499755) (lf 1117010366271782998) (lf 499755) (lf 499755)) (node (lf 135804116164759) (lf 7379562416274619760686) (lf 135804116164759) (lf 135804116164759)) (node (lf 16175194345) (lf 1130522263658627092) (lf 16175194345) (lf 16175194345))) (node (node (lf 10773348927598900822020) (lf 107214061027344) (lf 1107999869891428432) (lf 10773348927598900822020)) (node (lf 581699) (lf 12080021520) (lf 581699) (lf 581699)) (node (lf 8523604055) (lf 136351522422836) (lf 8523604055) (lf 8523604055)) (node (lf 135805995245751) (lf 1130537662727225452) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 11074183301) (lf 3514795) (lf 828740406157099020) (lf 11074183301)) (node (lf 15906349221) (lf 1116988376039227438) (lf 15906349221) (lf 15906349221)) (node (lf 7969930299079227113608) (lf 8855301932278463594524) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16577781959) (lf 9298276011418640646208) (lf 16577781959) (lf 16577781959))) (node (node (lf 10537246853) (lf 3391803) (lf 90169885884436) (lf 10537246853)) (node (lf 6936804533563976614036) (lf 1008916280780783688) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 53331750395977) (lf 8265042157312772997160) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104396091621) (lf 9372081014206750490710) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 5972877333) (lf 3228009) (lf 107763145932836) (lf 5972877333)) (node (lf 1466539) (lf 1144037463741677664) (lf 1466539) (lf 1466539)) (node (lf 66526963769417) (lf 8265060175009817395246) (lf 66526963769417) (lf 66526963769417)) (node (lf 16309182643) (lf 891802894427799588) (lf 16309182643) (lf 16309182643))) (node (node (lf 56628540203047) (lf 131952334995472) (lf 8560226106682844512324) (lf 56628540203047)) (node (lf 1026932878649893058) (lf 1135012667535654928) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 15101321425) (lf 9372062981116543303732) (lf 15101321425) (lf 15101321425)) (node (lf 1693419988264583272) (lf 8559928836122088685576) (lf 1693419988264583272) (lf 1693419988264583272)))) (node (node (node (lf 11208302727) (lf 3375377) (lf 936849886958714892) (lf 11208302727)) (node (lf 12819226791) (lf 1008905279020490804) (lf 12819226791) (lf 12819226791)) (node (lf 44535388872717) (lf 131951865233436) (lf 44535388872717) (lf 44535388872717)) (node (lf 108807751488355205487591464) (lf 8855446071655795523656) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 44531361898505) (lf 3293509) (lf 8560181044298291658772) (lf 44531361898505)) (node (lf 135802102669491) (lf 1080976068271767619) (lf 135802102669491) (lf 135802102669491)) (node (lf 131955422757064) (lf 138549740404776) (lf 131955422757064) (lf 131955422757064)) (node (lf 69826572574767) (lf 1130511267736879112) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10478164998020038606868) (lf 3277173) (lf 134151425392676) (lf 10478164998020038606868)) (node (lf 1548445) (lf 756690501989793808) (lf 1548445) (lf 1548445)) (node (lf 761931) (lf 9150593962542034059310) (lf 761931) (lf 761931)) (node (lf 139104933028069) (lf 138004280049768) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1384489) (lf 900827138327379996) (lf 8781623065464292442182) (lf 1384489)) (node (lf 963880284776317062) (lf 16643981328) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1892515) (lf 9150503894947532996662) (lf 1892515) (lf 1892515)) (node (lf 1121531563521802424) (lf 828752500516749320) (lf 1121531563521802424) (lf 1121531563521802424))))) (node (node (node (node (lf 1138823) (lf 1139548161054572732) (lf 7969876220142187741192) (lf 1138823)) (node (lf 101716168319113) (lf 864783498371137576) (lf 129756868477016) (lf 101716168319113)) (node (lf 57729259970569) (lf 6715398554930970476572) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443580645) (lf 9298276005921082507318) (lf 16443580645) (lf 16443580645))) (node (node (lf 110512261111941) (lf 3260709) (lf 7231862345302922264590) (lf 110512261111941)) (node (lf 3557187603) (lf 1144021519950659638) (lf 3557187603) (lf 3557187603)) (node (lf 130305886822541) (lf 7084333443002902364200) (lf 130305886822541) (lf 130305886822541)) (node (lf 9150634525732254580904) (lf 9298239989218691383372) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 3556941843) (lf 3293521) (lf 1044936278686892054) (lf 3556941843)) (node (lf 136901614297269) (lf 16912449571) (lf 136901614297269) (lf 136901614297269)) (node (lf 103367511432038939215052822) (lf 8855247898978539700270) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1144045712696983726) (lf 16845471756) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 319523) (lf 3383707) (lf 1044942878038360132) (lf 319523)) (node (lf 175926223028284) (lf 810743593928343568) (lf 175926223028284) (lf 175926223028284)) (node (lf 8389369885) (lf 9298059832039456702516) (lf 8389369885) (lf 8389369885)) (node (lf 113038991888536552793096246) (lf 16846028880) (lf 113038991888536552793096246) (lf 113038991888536552793096246)))) (node (node (node (lf 2483134469) (lf 3162371) (lf 8560262102494514708488) (lf 2483134469)) (node (lf 15772016811) (lf 864786796906020910) (lf 15772016811) (lf 15772016811)) (node (lf 128106595147913) (lf 9371756723147742019612) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449927751) (lf 138551351017536) (lf 7449927751) (lf 7449927751))) (node (node (lf 15944059559947) (lf 3457327) (lf 108861181181966) (lf 15944059559947)) (node (lf 134702591025331) (lf 1135012667535654947) (lf 134702591025331) (lf 134702591025331)) (node (lf 12322920488879407054862) (lf 8855256902879259574312) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 62129722662989) (lf 139654083887216) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 3691175943) (lf 3473761) (lf 828753601907441700) (lf 3691175943)) (node (lf 516139) (lf 1135024762163740739) (lf 516139) (lf 516139)) (node (lf 8191327264458147414166) (lf 8265006131814288850990) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16175177937) (lf 16845537300) (lf 16175177937) (lf 16175177937))) (node (node (lf 99517145063557) (lf 105557613084688) (lf 1062977067757174888) (lf 99517145063557)) (node (lf 1630403) (lf 1144013269854748688) (lf 1630403) (lf 1630403)) (node (lf 1843423) (lf 8855401024664405458996) (lf 1843423) (lf 1843423)) (node (lf 135805189939383) (lf 16846274670) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 1105927) (lf 3211529) (lf 9076464693983683182604) (lf 1105927)) (node (lf 25841409253391) (lf 1144009973803499566) (lf 25841409253391) (lf 25841409253391)) (node (lf 8560262142083443753096) (lf 109961632350236) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1908841) (lf 9298077857433082495048) (lf 1908841) (lf 1908841))) (node (node (lf 918820095354028164) (lf 3350935) (lf 891813891221798932) (lf 918820095354028164)) (node (lf 9002857884217955877012) (lf 1135017070347386952) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53331750395921) (lf 9371846801737359360040) (lf 53331750395921) (lf 53331750395921)) (node (lf 16980517101) (lf 9298276029010826690656) (lf 16980517101) (lf 16980517101))) (node (node (lf 1261056275651919880) (lf 3178861) (lf 9002902910864219226148) (lf 1261056275651919880)) (node (lf 4362575925) (lf 1117024662070427760) (lf 4362575925) (lf 4362575925)) (node (lf 12691900407449987498056) (lf 9371864819434403758126) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 66528306159669) (lf 138001058676774) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 100617059377319) (lf 138549404860432) (lf 8707836088069808390212) (lf 100617059377319)) (node (lf 1026932878448541828) (lf 1008916274136809488) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1013431976714764496) (lf 8265006136212335362102) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 136905775554793) (lf 828743704423596040) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 13355835527) (lf 3522833) (lf 7969876222341210996748) (lf 13355835527)) (node (lf 16040583343) (lf 878307492667850806) (lf 16040583343) (lf 16040583343)) (node (lf 100344827939109294114947140) (lf 8265105201110486532124) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 136904835915977) (lf 117661435084876) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1225023080250851340) (lf 3260743) (lf 114359142055956) (lf 1225023080250851340)) (node (lf 101717107859607) (lf 1135019269370642508) (lf 101717107859607) (lf 101717107859607)) (node (lf 7718232147) (lf 9150548923247225389096) (lf 7718232147) (lf 7718232147)) (node (lf 7449960495) (lf 1130531058946473992) (lf 7449960495) (lf 7449960495))) (node (node (lf 12684861589) (lf 3277175) (lf 1044936279760633894) (lf 12684861589)) (node (lf 4362592311) (lf 864776894657298448) (lf 4362592311) (lf 4362592311)) (node (lf 1810643) (lf 9298276001523035996206) (lf 1810643) (lf 1810643)) (node (lf 1135043461982863588) (lf 1507355) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 57727112224777) (lf 10469531676) (lf 129755660517446) (lf 57727112224777)) (node (lf 1646665) (lf 1080987063388209168) (lf 1646665) (lf 1646665)) (node (lf 1990851) (lf 123157516910646) (lf 1990851) (lf 1990851)) (node (lf 1024123) (lf 828753600028393480) (lf 1024123) (lf 1024123))))) (node (node (node (node (lf 1204363) (lf 14093884496544902529118) (lf 107761266884616) (lf 1204363)) (node (lf 15637881001) (lf 918841537642201128) (lf 9003074085033454960744) (lf 15637881001)) (node (lf 57730333745161) (lf 7895990175650529263644) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906676933) (lf 8265042170506912530496) (lf 15906676933) (lf 15906676933))) (node (node (lf 900812293645844612) (lf 3211559) (lf 8781388847497343172622) (lf 900812293645844612)) (node (lf 16308936883) (lf 12885450816) (lf 16308936883) (lf 16308936883)) (node (lf 8707854109071898132620) (lf 7379508369780556333096) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449976939) (lf 9372081008709192351820) (lf 7449976939) (lf 7449976939))) (node (node (lf 29139004465157) (lf 3473751) (lf 107762206408726) (lf 29139004465157)) (node (lf 136901614280873) (lf 17046683683) (lf 136901614280873) (lf 136901614280873)) (node (lf 119311441748119) (lf 7084369475098456277038) (lf 119311441748119) (lf 119311441748119)) (node (lf 62129856913489) (lf 1130533258372415502) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1368227) (lf 3506559) (lf 1044943977549987910) (lf 1368227)) (node (lf 21475369022) (lf 11677319184) (lf 21475369022) (lf 21475369022)) (node (lf 16980353229) (lf 8265060178308352278580) (lf 16980353229) (lf 16980353229)) (node (lf 140204444672231) (lf 1130537661385048152) (lf 140204444672231) (lf 140204444672231)))) (node (node (node (lf 4630814725) (lf 3227907) (lf 8707908112678497615880) (lf 4630814725)) (node (lf 11476967565) (lf 11677491246) (lf 11476967565) (lf 11476967565)) (node (lf 128107668906181) (lf 7896026204447548293148) (lf 128107668906181) (lf 128107668906181)) (node (lf 6912794663) (lf 9150548936441364922432) (lf 6912794663) (lf 6912794663))) (node (node (lf 42333143965709) (lf 3391797) (lf 8781623034677966864398) (lf 42333143965709)) (node (lf 103916265447589) (lf 1144019866924638272) (lf 103916265447589) (lf 103916265447589)) (node (lf 7583965261) (lf 8265006128515753967656) (lf 7583965261) (lf 7583965261)) (node (lf 13429734148749317144652) (lf 8855446079352376918102) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 14429642899) (lf 3162467) (lf 91270471270436) (lf 14429642899)) (node (lf 94905178124558540946620442) (lf 1144031966183538774) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 9076798001593970114710) (lf 7527172397661583638574) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986913395) (lf 1130522263792844822) (lf 7986913395) (lf 7986913395))) (node (node (lf 8412526037914533249156) (lf 112155286855696) (lf 16376070260) (lf 8412526037914533249156)) (node (lf 11953940561512800755778) (lf 1080963973643681808) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 1843297) (lf 8855446060660679245876) (lf 1843297) (lf 1843297)) (node (lf 9150697582724241866934) (lf 5460866824533992112136) (lf 9150697582724241866934) (lf 9150697582724241866934)))) (node (node (node (lf 1543626759) (lf 3522827) (lf 7674521151578461880332) (lf 1543626759)) (node (lf 11142112669538808283150) (lf 918841538447507508) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 614411) (lf 7896125283639350624284) (lf 614411) (lf 614411)) (node (lf 66528037642313) (lf 131954818023496) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 3154255887) (lf 3473729) (lf 1071957876316946452) (lf 3154255887)) (node (lf 65424633159703) (lf 13691543628) (lf 65424633159703) (lf 65424633159703)) (node (lf 62127843385361) (lf 8855355982071061905448) (lf 62127843385361) (lf 62127843385361)) (node (lf 15906676941) (lf 9372081032898448162936) (lf 15906676941) (lf 15906676941))) (node (node (lf 237595) (lf 3162479) (lf 8560262117887677497380) (lf 237595)) (node (lf 8389107765) (lf 1144046257687216240) (lf 8389107765) (lf 8389107765)) (node (lf 136904298930377) (lf 136351119769646) (lf 136904298930377) (lf 136904298930377)) (node (lf 66528306044981) (lf 1130531060959739942) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 100617059360903) (lf 139646432993296) (lf 127556503011396) (lf 100617059360903)) (node (lf 5839052807) (lf 1144024264971190288) (lf 5839052807) (lf 5839052807)) (node (lf 1892581) (lf 109963377180726) (lf 1892581) (lf 1892581)) (node (lf 136905775456441) (lf 8559955857719852957704) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 7305658333200028598407) (lf 3424537) (lf 9076734909961325903884) (lf 7305658333200028598407)) (node (lf 8781505959233624260750) (lf 12214362166) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130306155323595) (lf 9371909845535072895004) (lf 130306155323595) (lf 130306155323595)) (node (lf 132506789388489) (lf 138552156323916) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1543675923) (lf 3457353) (lf 8707908119275567382548) (lf 1543675923)) (node (lf 135801968418967) (lf 14362632278) (lf 135801968418967) (lf 135801968418967)) (node (lf 1089988771729391762) (lf 9150593959243499175976) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 8523735087) (lf 1130538755527983112) (lf 8523735087) (lf 8523735087))) (node (node (lf 1237135) (lf 3506553) (lf 7969930279830390702118) (lf 1237135)) (node (lf 8523341879) (lf 1116978477548142608) (lf 8523341879) (lf 8523341879)) (node (lf 1827019) (lf 7896026217641687826484) (lf 1827019) (lf 1827019)) (node (lf 1135041812513980596) (lf 1130531062973005892) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 11342766245) (lf 963877533110681628) (lf 9076770976141740277840) (lf 11342766245)) (node (lf 40136939708425) (lf 1135043453861691408) (lf 40136939708425) (lf 40136939708425)) (node (lf 1876069) (lf 139650191573046) (lf 1876069) (lf 1876069)) (node (lf 2089211) (lf 91268592222216) (lf 2089211) (lf 2089211)))))) (node (node (node (node (node (lf 155659) (lf 14020088513050675347548) (lf 1044936277747367944) (lf 155659)) (node (lf 15637749927) (lf 1080971123422527516) (lf 130855843250256) (lf 15637749927)) (node (lf 48933166964745) (lf 7527028272577902870556) (lf 48933166964745) (lf 48933166964745)) (node (lf 7852630117) (lf 9371909859828724056118) (lf 7852630117) (lf 7852630117))) (node (node (lf 4899020805) (lf 3440925) (lf 8707908114877520871436) (lf 4899020805)) (node (lf 1581225) (lf 1080963977066709046) (lf 1581225) (lf 1581225)) (node (lf 121510062301381) (lf 9150666010240467468316) (lf 121510062301381) (lf 121510062301381)) (node (lf 136905372803273) (lf 9298122895628379537484) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 12013707411) (lf 3490125) (lf 9076536757075279380502) (lf 12013707411)) (node (lf 9076653869361651925158) (lf 15033983072) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 48934106488855) (lf 9372062974519473537064) (lf 48934106488855) (lf 48934106488855)) (node (lf 140203773485231) (lf 138001058463756) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 122058542596238) (lf 3391869) (lf 118758396592166) (lf 122058542596238)) (node (lf 12819292335) (lf 900812289282998288) (lf 12819292335) (lf 12819292335)) (node (lf 1126021967398977738) (lf 8265006135112823734324) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 69827109511223) (lf 13153894427) (lf 69827109511223) (lf 69827109511223)))) (node (node (node (lf 7158066364012550996100) (lf 140204310388959) (lf 8781541966586139164680) (lf 7158066364012550996100)) (node (lf 3154468875) (lf 1080971124227833896) (lf 135255768875116) (lf 3154468875)) (node (lf 128106595147973) (lf 9371729701549977747484) (lf 128106595147973) (lf 128106595147973)) (node (lf 9003074085041038983332) (lf 9150503900445091135552) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 2885787659) (lf 3375401) (lf 8560036925811680657422) (lf 2885787659)) (node (lf 1482805) (lf 1008911876090232867) (lf 1482805) (lf 1482805)) (node (lf 5436399631) (lf 9297969753449839362088) (lf 5436399631) (lf 5436399631)) (node (lf 16040943787) (lf 139652339056726) (lf 16040943787) (lf 16040943787))) (node (node (lf 85771907383428) (lf 3391835) (lf 118757322850326) (lf 85771907383428)) (node (lf 1116998273120764072) (lf 1080981565829988387) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 135804250415255) (lf 8264961095818015064110) (lf 135804250415255) (lf 135804250415255)) (node (lf 132507192107241) (lf 1130485979774369812) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10773348927599102173218) (lf 136350381572163) (lf 972891881070067792) (lf 10773348927599102173218)) (node (lf 1581241) (lf 864790088797028368) (lf 1581241) (lf 1581241)) (node (lf 794719) (lf 117659824472116) (lf 794719) (lf 794719)) (node (lf 136905775308983) (lf 1130534363923857512) (lf 136905775308983) (lf 136905775308983)))) (node (node (node (lf 10000375941) (lf 3416479) (lf 134149546344456) (lf 10000375941)) (node (lf 1548429) (lf 1008901984982138926) (lf 1548429) (lf 1548429)) (node (lf 128107132035209) (lf 105563585773596) (lf 128107132035209) (lf 128107132035209)) (node (lf 16577847527) (lf 9371954901322555981888) (lf 16577847527) (lf 16577847527))) (node (node (lf 10537246859) (lf 3473719) (lf 828752501322055700) (lf 10537246859)) (node (lf 134702591025301) (lf 963880277192015907) (lf 134702591025301) (lf 134702591025301)) (node (lf 7584096337) (lf 7527172394363048755240) (lf 7584096337) (lf 7584096337)) (node (lf 139104127639757) (lf 9298239994716249522262) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 118209782145159) (lf 3342691) (lf 7305793448880598712356) (lf 118209782145159)) (node (lf 1564851) (lf 1135030264486920288) (lf 1564851) (lf 1564851)) (node (lf 66526426882121) (lf 9371846805035894243374) (lf 66526426882121) (lf 66526426882121)) (node (lf 16443662515) (lf 1130538756467507222) (lf 16443662515) (lf 16443662515))) (node (node (lf 30239321546759) (lf 117653516083216) (lf 8781541999571487998020) (lf 30239321546759)) (node (lf 125907840344261) (lf 12885426192) (lf 125907840344261) (lf 125907840344261)) (node (lf 1585320401457315920) (lf 9298239976024551850036) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 66528440393817) (lf 6051171642093026263048) (lf 66528440393817) (lf 66528440393817)))) (node (node (node (lf 4765048839) (lf 3162383) (lf 90169349013516) (lf 4765048839)) (node (lf 11745452199) (lf 963869287243235380) (lf 11745452199) (lf 11745452199)) (node (lf 1679437) (lf 9371864809538799108124) (lf 1679437) (lf 1679437)) (node (lf 108807751488355205487820840) (lf 8855401035659521736776) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 95667109314694) (lf 3195205) (lf 107762072190996) (lf 95667109314694)) (node (lf 11437512784544503480342) (lf 1008918477656555596) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 132506252353741) (lf 123156577386536) (lf 132506252353741) (lf 132506252353741)) (node (lf 69826572574823) (lf 1130493675550572552) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 51129237020685) (lf 3482023) (lf 127554355527716) (lf 51129237020685)) (node (lf 1548469) (lf 1144052854756982908) (lf 1548469) (lf 1548469)) (node (lf 136354476007624) (lf 9150548926545760272430) (lf 136354476007624) (lf 136354476007624)) (node (lf 139104933028083) (lf 138001864130628) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 8486285992611741450374) (lf 864780749122306076) (lf 8707800060372300988486) (lf 8486285992611741450374)) (node (lf 127007083520135) (lf 14362001424) (lf 127007083520135) (lf 127007083520135)) (node (lf 1925351) (lf 7896125297933001785398) (lf 1925351) (lf 1925351)) (node (lf 136904835801273) (lf 8707538817509052563464) (lf 136904835801273) (lf 136904835801273))))) (node (node (node (node (lf 1204357) (lf 139104664527037) (lf 12349145096) (lf 1204357)) (node (lf 12416524453) (lf 1144003926019784732) (lf 127557845188696) (lf 12416524453)) (node (lf 44535120437257) (lf 8855193845887406506012) (lf 44535120437257) (lf 44535120437257)) (node (lf 7852564517) (lf 9371954895824997842998) (lf 7852564517) (lf 7852564517))) (node (node (lf 4899282953) (lf 3178789) (lf 82472901722126) (lf 4899282953)) (node (lf 131954281660584) (lf 1135007172595253302) (lf 131954281660584) (lf 131954281660584)) (node (lf 130306155323533) (lf 9372062967922403770396) (lf 130306155323533) (lf 130306155323533)) (node (lf 9150666052579048063176) (lf 9298167931624653324364) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 945853788350218387) (lf 3457359) (lf 882806692101259286) (lf 945853788350218387)) (node (lf 9076653868811560468630) (lf 16644333688) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 103367511432038939215151174) (lf 98967723868206) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1080995317913796782) (lf 1130531059214909452) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 15033958556) (lf 3506557) (lf 891820490707484740) (lf 15033958556)) (node (lf 17114325167) (lf 1080956277062172688) (lf 17114325167) (lf 17114325167)) (node (lf 6510321693) (lf 109963242962996) (lf 6510321693) (lf 6510321693)) (node (lf 69826975162455) (lf 1130538759688732742) (lf 69826975162455) (lf 69826975162455)))) (node (node (node (lf 2483101701) (lf 1148555360443547838) (lf 8707800026287440527368) (lf 2483101701)) (node (lf 1400971) (lf 1144006675268616232) (lf 1400971) (lf 1400971)) (node (lf 114912455614601) (lf 8264952078723155656732) (lf 114912455614601) (lf 114912455614601)) (node (lf 7047274567) (lf 123158187999296) (lf 7047274567) (lf 7047274567))) (node (node (lf 13624270987) (lf 3309867) (lf 1071957875914293262) (lf 13624270987)) (node (lf 11363716799950764785684) (lf 1080969474624847936) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 12322920488879407054918) (lf 7527091329569755938856) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 62129722712141) (lf 139653010145376) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 1237015) (lf 3375457) (lf 130851950936086) (lf 1237015)) (node (lf 499739) (lf 1117010363385823299) (lf 499739) (lf 499739)) (node (lf 135804653068487) (lf 7527136368864564609070) (lf 135804653068487) (lf 135804653068487)) (node (lf 16175194321) (lf 1130531059751780372) (lf 16175194321) (lf 16175194321))) (node (node (lf 12148088997) (lf 107214463729680) (lf 13960151120) (lf 12148088997)) (node (lf 614467) (lf 1080962874132037648) (lf 614467) (lf 614467)) (node (lf 1040479) (lf 138550545711156) (lf 1040479) (lf 1040479)) (node (lf 140204310323415) (lf 16846258284) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 13221666949) (lf 3547567) (lf 5534689831825006821388) (lf 13221666949)) (node (lf 15906152589) (lf 1116988373153112110) (lf 15906152589) (lf 15906152589)) (node (lf 8560226109437932765320) (lf 9150449837458353291292) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16577781927) (lf 112163608428616) (lf 16577781927) (lf 16577781927))) (node (node (lf 112710479093893) (lf 3473723) (lf 828753600833699860) (lf 112710479093893)) (node (lf 9002857885867424759972) (lf 1080973869248479267) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 62127843418185) (lf 8855337967672552390696) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507057823949) (lf 9150666047623862812768) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 5972877321) (lf 3260777) (lf 7969885242734605287460) (lf 5972877321)) (node (lf 2056371) (lf 1117024657037197347) (lf 2056371) (lf 2056371)) (node (lf 6510288969) (lf 8855355985369596788782) (lf 6510288969) (lf 6510288969)) (node (lf 9224480056519836713138) (lf 1130512369127571492) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 88859811084653856798556166) (lf 131948912074768) (lf 8707800059272789360708) (lf 88859811084653856798556166)) (node (lf 918844288368394372) (lf 1144019866924613648) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15101305049) (lf 9372080995515052818484) (lf 15101305049) (lf 15101305049)) (node (lf 1693419988264583256) (lf 8781289765007005958152) (lf 1693419988264583256) (lf 1693419988264583256)))) (node (node (node (lf 13355786375) (lf 3408145) (lf 972878683977744396) (lf 13355786375)) (node (lf 11745419407) (lf 1135014320561684532) (lf 11745419407) (lf 11745419407)) (node (lf 51132727140365) (lf 136349911810076) (lf 51132727140365) (lf 51132727140365)) (node (lf 108807751488355205353373736) (lf 9371954905720602493000) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 44531361882121) (lf 3342661) (lf 108861583835156) (lf 44531361882121)) (node (lf 105015777091751) (lf 1117004865827602499) (lf 105015777091751) (lf 105015777091751)) (node (lf 131956429430988) (lf 139649252048936) (lf 131956429430988) (lf 131956429430988)) (node (lf 7584210991) (lf 1130512367248523272) (lf 7584210991) (lf 7584210991))) (node (node (lf 10478164998020038606860) (lf 3309941) (lf 891813892429758502) (lf 10478164998020038606860)) (node (lf 2072765) (lf 783712100156669968) (lf 2072765) (lf 2072765)) (node (lf 680011) (lf 9298167915131978907694) (lf 680011) (lf 680011)) (node (lf 139104933028021) (lf 138004548485228) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 22542605918217) (lf 918820090991370268) (lf 118760544075846) (lf 22542605918217)) (node (lf 1035937878814244998) (lf 16912449552) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1990891) (lf 9298077847537477845046) (lf 1990891) (lf 1990891)) (node (lf 9187586568371679461560) (lf 7969732104954111623176) (lf 9187586568371679461560) (lf 9187586568371679461560))))) (node (node (node (node (lf 1204359) (lf 1139548160517701820) (lf 8560172030501967134728) (lf 1204359)) (node (lf 128105521160357) (lf 900812295390167080) (lf 130856380121176) (lf 128105521160357)) (node (lf 57730333810761) (lf 7084333436405832597532) (lf 57730333810761) (lf 57730333810761)) (node (lf 15638241477) (lf 9372062982216054931510) (lf 15638241477) (lf 15638241477))) (node (node (lf 92368171745412) (lf 3309861) (lf 7305649321597894688782) (lf 92368171745412)) (node (lf 7717969971) (lf 918841539252813888) (lf 7717969971) (lf 7717969971)) (node (lf 8707854109071898132676) (lf 95668786282536) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9150666052579047833768) (lf 9372026965513663807564) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 29139004465171) (lf 3342673) (lf 1062950677196406806) (lf 29139004465171)) (node (lf 136902151184567) (lf 16912769148) (lf 136902151184567) (lf 136902151184567)) (node (lf 103367511432038389123694614) (lf 9150395804158429397038) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1974385) (lf 1130493675953225742) (lf 1974385) (lf 1974385))) (node (node (lf 352291) (lf 3408255) (lf 13154844740) (lf 352291)) (node (lf 175926223028284) (lf 819750793317302288) (lf 175926223028284) (lf 175926223028284)) (node (lf 15101305037) (lf 9371846808334429126708) (lf 15101305037) (lf 15101305037)) (node (lf 140204444672243) (lf 1130531064315183192) (lf 140204444672243) (lf 140204444672243)))) (node (node (node (lf 4630618117) (lf 3187075) (lf 8707836055084459556872) (lf 4630618117)) (node (lf 1400997) (lf 900815587817930787) (lf 1400997) (lf 1400997)) (node (lf 119311039013061) (lf 7084369465202851627036) (lf 119311039013061) (lf 119311039013061)) (node (lf 7449927719) (lf 139650862661696) (lf 7449927719) (lf 7449927719))) (node (node (lf 42332338626571) (lf 3506479) (lf 9076734911060837531662) (lf 42332338626571)) (node (lf 99517816152213) (lf 1135012670153392192) (lf 99517816152213) (lf 99517816152213)) (node (lf 12322920488879407022094) (lf 7527136365566029725736) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 68727060930637) (lf 138555109113976) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 5838659591) (lf 3490145) (lf 7305658340891777351716) (lf 5838659591)) (node (lf 516123) (lf 1135024766928781398) (lf 516123) (lf 516123)) (node (lf 9076798002144061571222) (lf 9150449847353957941294) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16175145169) (lf 1130494776001740822) (lf 16175145169) (lf 16175145169))) (node (node (lf 125906229469349) (lf 107215269134352) (lf 15570763880) (lf 125906229469349)) (node (lf 1663171) (lf 864791188308672528) (lf 1663171) (lf 1663171)) (node (lf 17114587351) (lf 9150548929844295155764) (lf 17114587351) (lf 17114587351)) (node (lf 9372063017957968363734) (lf 1130538762775740532) (lf 9372063017957968363734) (lf 9372063017957968363734)))) (node (node (node (lf 1006706695) (lf 3227913) (lf 81373255860236) (lf 1006706695)) (node (lf 61026049810471) (lf 864790095440904244) (lf 61026049810471) (lf 61026049810471)) (node (lf 1663051) (lf 7896107269240841109532) (lf 1663051) (lf 1663051)) (node (lf 66528037642343) (lf 9371864833728054919240) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1171471) (lf 3375425) (lf 936849887495585812) (lf 1171471)) (node (lf 9002857885867424645268) (lf 1144024264971190339) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 62127843418129) (lf 112161460944936) (lf 62127843418129) (lf 62127843418129)) (node (lf 16175177933) (lf 9372063005305799114848) (lf 16175177933) (lf 16175177933))) (node (node (lf 153937533648916) (lf 3195245) (lf 9076689887159191650340) (lf 153937533648916)) (node (lf 4362575901) (lf 1135039055815114787) (lf 4362575901) (lf 4362575901)) (node (lf 123709622509769) (lf 117659421818926) (lf 123709622509769) (lf 123709622509769)) (node (lf 68727329415221) (lf 1130511269750145062) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 100616656707719) (lf 138546787147792) (lf 8781623064364780814404) (lf 100616656707719)) (node (lf 1630279) (lf 1080973869248479248) (lf 1630279) (lf 1630279)) (node (lf 843877) (lf 9150449851752004452406) (lf 843877) (lf 843877)) (node (lf 136905775554777) (lf 7305577260705321746440) (lf 136905775554777) (lf 136905775554777)))) (node (node (node (lf 11208417415) (lf 3391763) (lf 107761535320076) (lf 11208417415)) (node (lf 16040452239) (lf 900819985864613942) (lf 16040452239) (lf 16040452239)) (node (lf 100344237589254090412032012) (lf 8855401011470265925660) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 136904835915945) (lf 123158993305676) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1225023080250851336) (lf 3293511) (lf 8560262109091584475156) (lf 1225023080250851336)) (node (lf 135802102669479) (lf 1144026466477916236) (lf 135802102669479) (lf 135802102669479)) (node (lf 5839151123) (lf 9298122875837170237480) (lf 5839151123) (lf 5839151123)) (node (lf 8523735143) (lf 1130533257969762312) (lf 8523735143) (lf 8523735143))) (node (node (lf 14832345237) (lf 3342711) (lf 1062950678270148646) (lf 14832345237)) (node (lf 4362592303) (lf 918820090991050768) (lf 4362592303) (lf 4362592303)) (node (lf 1810635) (lf 9372062977818008420398) (lf 1810635) (lf 1810635)) (node (lf 9298276040563618513076) (lf 2056376) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1333088032240467976) (lf 13087506460) (lf 130855172161606) (lf 1333088032240467976)) (node (lf 44535120453701) (lf 1117024657037197328) (lf 44535120453701) (lf 44535120453701)) (node (lf 1990819) (lf 131953610063926) (lf 1990819) (lf 1990819)) (node (lf 1040507) (lf 7674593206973476683784) (lf 1040507) (lf 1040507))))) (node (node (node (node (lf 1335435) (lf 14093884496544902529086) (lf 7674737322161552801800) (lf 1335435)) (node (lf 15637749897) (lf 13087604776) (lf 129757942218856) (lf 15637749897)) (node (lf 99135164195684672269221896) (lf 8264925057125391384604) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15906676901) (lf 112163071557696) (lf 15906676901) (lf 15906676901))) (node (node (lf 109962438189190) (lf 3227943) (lf 9002749776382260445198) (lf 109962438189190)) (node (lf 12282388627) (lf 13087801408) (lf 12282388627) (lf 12282388627)) (node (lf 8707854107422429315212) (lf 7527082322370501181480) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040960235) (lf 123159664394326) (lf 16040960235) (lf 16040960235))) (node (node (lf 10182836931262867980292) (lf 3490135) (lf 108861718052886) (lf 10182836931262867980292)) (node (lf 864792845495992488) (lf 17046986878) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 122610110881991) (lf 7379517380278345973806) (lf 122610110881991) (lf 122610110881991)) (node (lf 62129722695761) (lf 1130534357884059662) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1400995) (lf 3539327) (lf 1062958376059502662) (lf 1400995)) (node (lf 21475369020) (lf 1080959575597105168) (lf 21475369020) (lf 21475369020)) (node (lf 14832738461) (lf 8855355988668131672116) (lf 14832738461) (lf 14832738461)) (node (lf 140204444672215) (lf 1130538760896692312) (lf 140204444672215) (lf 140204444672215)))) (node (node (node (lf 9463472261) (lf 3293443) (lf 127552476479496) (lf 9463472261)) (node (lf 15906201765) (lf 13087653934) (lf 15906201765) (lf 15906201765)) (node (lf 119310502109321) (lf 8264961085922410414108) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040927463) (lf 9371909865326282195008) (lf 16040927463) (lf 16040927463))) (node (node (lf 81000833945388945089052676) (lf 3424565) (lf 118756785979406) (lf 81000833945388945089052676)) (node (lf 103916265447573) (lf 1144021520621748288) (lf 103916265447573) (lf 103916265447573)) (node (lf 5436448785) (lf 8855301938875533361192) (lf 5436448785) (lf 5436448785)) (node (lf 13429788191944845590604) (lf 9150593984532266614870) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 118209782145171) (lf 3195235) (lf 891813892295540772) (lf 118209782145171)) (node (lf 1564861) (lf 1080987068958376032) (lf 1564861) (lf 1564861)) (node (lf 1777753) (lf 109962840309806) (lf 1777753) (lf 1777753)) (node (lf 7852679219) (lf 1130531059885998102) (lf 7852679219) (lf 7852679219))) (node (node (lf 1368103) (lf 112163272884240) (lf 16510287990) (lf 1368103)) (node (lf 11953832472922519257092) (lf 1116992771199516688) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 12986944728738600517712) (lf 9150593965840568942644) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 9372063017957162926262) (lf 5534653800828964536328) (lf 9372063017957162926262) (lf 9372063017957162926262)))) (node (node (node (lf 2617368583) (lf 3178765) (lf 82472767504396) (lf 2617368583)) (node (lf 11142328850567594852390) (lf 12080021539) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 15772262603) (lf 8265060165114212745244) (lf 15772262603) (lf 15772262603)) (node (lf 66528037642281) (lf 136352864600136) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 3154239499) (lf 3506497) (lf 1098979474081218580) (lf 3154239499)) (node (lf 11437260579116744491030) (lf 13690830915) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 62128917192721) (lf 9150503887250951602216) (lf 62128917192721) (lf 62128917192721)) (node (lf 16980484301) (lf 1130480481410842632) (lf 16980484301) (lf 16980484301))) (node (node (lf 221203) (lf 3285391) (lf 8781623046772594769956) (lf 221203)) (node (lf 8389107741) (lf 1144046259834699888) (lf 8389107741) (lf 8389107741)) (node (lf 123159866687688) (lf 138550143057966) (lf 123159866687688) (lf 123159866687688)) (node (lf 68727329300533) (lf 1130533259983028262) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 127005875364007) (lf 139651063988240) (lf 129755526299716) (lf 127005875364007)) (node (lf 6912794631) (lf 13690830864) (lf 6912794631) (lf 6912794631)) (node (lf 1925349) (lf 7896107283534492270646) (lf 1925349) (lf 1925349)) (node (lf 136905775325369) (lf 8707529810309797806088) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 1122313) (lf 3490073) (lf 114358605185036) (lf 1122313)) (node (lf 1433769) (lf 13087719478) (lf 1433769) (lf 1433769)) (node (lf 114912724082829) (lf 8855446047466539712540) (lf 114912724082829) (lf 114912724082829)) (node (lf 132506789388457) (lf 139651667968076) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 3422724115) (lf 3539273) (lf 127553281785876) (lf 3422724115)) (node (lf 105015642742935) (lf 14362001475) (lf 105015642742935) (lf 105015642742935)) (node (lf 1761367) (lf 9298167911833444024360) (lf 1761367) (lf 1761367)) (node (lf 110621361578709332567834670) (lf 9127026696) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 1564823) (lf 3539321) (lf 8560226090190170095654) (lf 1564823)) (node (lf 8523341871) (lf 1134992876326060048) (lf 8523341871) (lf 8523341871)) (node (lf 2056415) (lf 8264961099116549947444) (lf 2056415) (lf 2056415)) (node (lf 1135043461982748852) (lf 1130533261996294212) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 101716168335525) (lf 1008913529384468508) (lf 118761215164496) (lf 101716168335525)) (node (lf 48933703852103) (lf 1144050653250650128) (lf 48933703852103) (lf 48933703852103)) (node (lf 7315726437) (lf 8265105215404137693238) (lf 7315726437) (lf 7315726437)) (node (lf 2056435) (lf 882806691161735176) (lf 2056435) (lf 2056435)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 14020088513050675347516) (lf 1062950676256882696) (lf 77978150488493595035746308)) (node (lf 101716168335497) (lf 1116978477548462108) (lf 134154378182736) (lf 101716168335497)) (node (lf 57729259986953) (lf 92369446043676) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315693637) (lf 8855446061760190873654) (lf 7315693637) (lf 7315693637))) (node (node (lf 2751602697) (lf 3473693) (lf 134149814779916) (lf 2751602697)) (node (lf 1974441) (lf 1080971125167358006) (lf 1974441) (lf 1974441)) (node (lf 130306155323589) (lf 9298239962830412316700) (lf 130306155323589) (lf 130306155323589)) (node (lf 136905372803241) (lf 9371909871923351961676) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 14161191059) (lf 3539277) (lf 90170020102166) (lf 14161191059)) (node (lf 9076653869361651925142) (lf 16107044899) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 65426915254295) (lf 7084360467899201519662) (lf 65426915254295) (lf 65426915254295)) (node (lf 140203773452463) (lf 1130511268005314572) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1581213) (lf 3416479) (lf 8707908129171172032550) (lf 1581213)) (node (lf 1564855) (lf 918826688060915728) (lf 1564855) (lf 1564855)) (node (lf 1810525) (lf 9298023803242437673012) (lf 1810525) (lf 1810525)) (node (lf 66528440148023) (lf 13154345028) (lf 66528440148023) (lf 66528440148023)))) (node (node (node (lf 1089541) (lf 140204310388927) (lf 108860778528776) (lf 1089541)) (node (lf 7181033515) (lf 1116985074618228776) (lf 135255903092846) (lf 7181033515)) (node (lf 110514274869385) (lf 7527082315773431414812) (lf 110514274869385) (lf 110514274869385)) (node (lf 1892455) (lf 9298077853035035983936) (lf 1892455) (lf 1892455))) (node (node (lf 80396297311661228071944203) (lf 3457321) (lf 91268994875406) (lf 80396297311661228071944203)) (node (lf 33538661720085) (lf 1008911880586788928) (lf 33538661720085) (lf 33538661720085)) (node (lf 6376005647) (lf 9371756729744811786280) (lf 6376005647) (lf 6376005647)) (node (lf 9224444023324234301610) (lf 131956428636256) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 98966516703378) (lf 3490139) (lf 8707908120375079010326) (lf 98966516703378)) (node (lf 516157) (lf 1080981565829988419) (lf 516157) (lf 516157)) (node (lf 135804116164807) (lf 9297978763947629002798) (lf 135804116164807) (lf 135804116164807)) (node (lf 16175194349) (lf 1130494775867523092) (lf 16175194349) (lf 16175194349))) (node (node (lf 10773348921001831055364) (lf 107212852920336) (lf 1044949475108126800) (lf 10773348921001831055364)) (node (lf 1597507) (lf 900818886352863248) (lf 1597507) (lf 1597507)) (node (lf 8523620447) (lf 123157382692916) (lf 8523620447) (lf 8523620447)) (node (lf 140204310421719) (lf 16846225512) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 11074117765) (lf 3449251) (lf 135249057988616) (lf 11074117765)) (node (lf 1941693) (lf 1008913530592428078) (lf 1941693) (lf 1941693)) (node (lf 128107668906121) (lf 7896071240443822080028) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040911047) (lf 9298239982621621616704) (lf 16040911047) (lf 16040911047))) (node (node (lf 112710479093899) (lf 3506487) (lf 7305649324896429572116) (lf 112710479093899)) (node (lf 103915996881045) (lf 963880277192015939) (lf 103915996881045) (lf 103915996881045)) (node (lf 6510223377) (lf 109962437656616) (lf 6510223377) (lf 6510223377)) (node (lf 16980484331) (lf 9372026971011221946454) (lf 16980484331) (lf 16980484331))) (node (node (lf 963870385950048390) (lf 3178857) (lf 7969876235535350530084) (lf 963870385950048390)) (node (lf 1564843) (lf 1144037461594194016) (lf 1564843) (lf 1564843)) (node (lf 5973401673) (lf 112161863598126) (lf 5973401673) (lf 5973401673)) (node (lf 16577880275) (lf 16845553686) (lf 16577880275) (lf 16577880275))) (node (node (lf 56628540153895) (lf 123156241842192) (lf 108864805060676) (lf 56628540153895)) (node (lf 112713432342661) (lf 1080969471201902608) (lf 112713432342661) (lf 112713432342661)) (node (lf 1585320401323098192) (lf 9372026952319524274228) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 66528440295513) (lf 6124958618387998687240) (lf 66528440295513) (lf 66528440295513)))) (node (node (node (lf 9597689991) (lf 3211535) (lf 91268860657676) (lf 9597689991)) (node (lf 11745452175) (lf 1008905279020367907) (lf 11745452175) (lf 11745452175)) (node (lf 44535388921869) (lf 117658213859356) (lf 44535388921869) (lf 44535388921869)) (node (lf 108807456308923179341512744) (lf 9150548940839411433544) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 9346855575561) (lf 3227973) (lf 7674737328758622568468) (lf 9346855575561)) (node (lf 101717107957927) (lf 1008918479804039244) (lf 101717107957927) (lf 101717107957927)) (node (lf 132506252353737) (lf 131952670539816) (lf 132506252353737) (lf 132506252353737)) (node (lf 7584211047) (lf 1130494775062216712) (lf 7584211047) (lf 7584211047))) (node (node (lf 10478020865789331144716) (lf 3178869) (lf 129753378816036) (lf 10478020865789331144716)) (node (lf 12685058205) (lf 1144052852273938499) (lf 12685058205) (lf 12685058205)) (node (lf 778333) (lf 9298122879135705120814) (lf 778333) (lf 778333)) (node (lf 136905641320629) (lf 138001998348358) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 8486322021408760414342) (lf 878307490923020316) (lf 114362497499206) (lf 8486322021408760414342)) (node (lf 127008023044231) (lf 15033171984) (lf 127008023044231) (lf 127008023044231)) (node (lf 1990887) (lf 8265060179407863906358) (lf 1990887) (lf 1990887)) (node (lf 1121531563521933528) (lf 9076473698983914684424) (lf 1121531563521933528) (lf 1121531563521933528))))) (node (node (node (node (lf 1335429) (lf 1139548161054703836) (lf 7305793433487435923464) (lf 1335429)) (node (lf 11342749833) (lf 1144000075715338268) (lf 8781713147352444665944) (lf 11342749833)) (node (lf 57730333745221) (lf 9371702679952213475356) (lf 57730333745221) (lf 57730333745221)) (node (lf 6778560549) (lf 9298239977124063477814) (lf 6778560549) (lf 6778560549))) (node (node (lf 79791760605864921497911300) (lf 3195173) (lf 6125057700878335901710) (lf 79791760605864921497911300)) (node (lf 1466419) (lf 1135014320695902262) (lf 1466419) (lf 1466419)) (node (lf 130306960629957) (lf 9372080982320913285148) (lf 130306960629957) (lf 130306960629957)) (node (lf 9150666052579048063144) (lf 9371954907919625748556) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1220629) (lf 3539279) (lf 891813891356016662) (lf 1220629)) (node (lf 106115288719541) (lf 16643981379) (lf 106115288719541) (lf 106115288719541)) (node (lf 103366625961301253300994070) (lf 7896017207143898185774) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1144046262788374702) (lf 1130533258238197772) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 1335331) (lf 3539325) (lf 936856486981271620) (lf 1335331)) (node (lf 2089151) (lf 1134999473395925008) (lf 2089151) (lf 2089151)) (node (lf 8389369933) (lf 7896107282434980642868) (lf 8389369933) (lf 8389369933)) (node (lf 69826975162423) (lf 13288562758) (lf 69826975162423) (lf 69826975162423)))) (node (node (node (lf 4630585349) (lf 1148555359906676926) (lf 9076734907762302648328) (lf 4630585349)) (node (lf 1925291) (lf 810743593928343587) (lf 1925291) (lf 1925291)) (node (lf 128107668906183) (lf 8855247889082935050268) (lf 128107668906183) (lf 128107668906183)) (node (lf 7047274535) (lf 131954281152576) (lf 7047274535) (lf 7047274535))) (node (node (lf 909820592747806859) (lf 3359023) (lf 12349194254) (lf 909820592747806859)) (node (lf 101716973740197) (lf 1080971125838446656) (lf 101716973740197) (lf 101716973740197)) (node (lf 12322848423588385046542) (lf 7896026211044618059816) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 68726792478797) (lf 136355548954736) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 3691175955) (lf 3408225) (lf 134150485868566) (lf 3691175955)) (node (lf 1007677) (lf 1117010368419266646) (lf 1007677) (lf 1007677)) (node (lf 135804116066455) (lf 105564793733166) (lf 135804116066455) (lf 135804116066455)) (node (lf 132507057856721) (lf 1130534358286712852) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 11342749829) (lf 100060054863888) (lf 1044953873154637912) (lf 11342749829)) (node (lf 680003) (lf 1116991671687872528) (lf 680003) (lf 680003)) (node (lf 15101321431) (lf 139650057355316) (lf 15101321431) (lf 15101321431)) (node (lf 140204310323383) (lf 1130537662861443182) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 13221798021) (lf 3383707) (lf 828743704692031500) (lf 13221798021)) (node (lf 1062952877562298508) (lf 1135002774548742190) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 8560262138234951729288) (lf 9298023790048298139676) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15503777959) (lf 8265060189303468556360) (lf 15503777959) (lf 15503777959))) (node (node (lf 13758472325) (lf 3506491) (lf 91269397528596) (lf 13758472325)) (node (lf 9002857885867424759956) (lf 1080973874818842696) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 44535388905489) (lf 9150485872852442087464) (lf 44535388905489) (lf 44535388905489)) (node (lf 16175177957) (lf 9298240000213807661152) (lf 16175177957) (lf 16175177957))) (node (node (lf 5972860937) (lf 3309929) (lf 8560181053094384680996) (lf 5972860937)) (node (lf 2056363) (lf 1117024659922944112) (lf 2056363) (lf 2056363)) (node (lf 8120967257) (lf 9150503890549486485550) (lf 8120967257) (lf 8120967257)) (node (lf 2007157) (lf 16845668388) (lf 2007157) (lf 2007157))) (node (node (lf 88859811120682653817520134) (lf 131954482479120) (lf 114362363281476) (lf 88859811120682653817520134)) (node (lf 8412634141899923931268) (lf 918844280247222288) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15101305041) (lf 7527136373262611120182) (lf 15101305041) (lf 15101305041)) (node (lf 1693419988264484952) (lf 9076437670186895654920) (lf 1693419988264484952) (lf 1693419988264484952)))) (node (node (node (lf 10134610055) (lf 3457297) (lf 1107986672799105036) (lf 10134610055)) (node (lf 16040452263) (lf 1144013272338382900) (lf 16040452263) (lf 16040452263)) (node (lf 59928820162573) (lf 138548935098396) (lf 59928820162573) (lf 59928820162573)) (node (lf 136905372803303) (lf 9298239987019668127816) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1224988445433233416) (lf 3162439) (lf 7969930269934786052116) (lf 1224988445433233416)) (node (lf 105015777091735) (lf 1135019267223158860) (lf 105015777091735) (lf 105015777091735)) (node (lf 131956429430984) (lf 8265105207707556298792) (lf 131956429430984) (lf 131956429430984)) (node (lf 8523735147) (lf 1130517864806744072) (lf 8523735147) (lf 8523735147))) (node (node (lf 85837127663780156267462668) (lf 3162487) (lf 936849888703545382) (lf 85837127663780156267462668)) (node (lf 16980091037) (lf 810733698323546128) (lf 16980091037) (lf 16980091037)) (node (lf 104576584825608356753915930) (lf 9371954891426951331886) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 136905641205941) (lf 138004682702958) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 57727112241189) (lf 918841536836894748) (lf 8707908146763358076998) (lf 57727112241189)) (node (lf 8486466154191170060422) (lf 17046683664) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1925315) (lf 9371864823832450269238) (lf 1925315) (lf 1925315)) (node (lf 1121531562716496056) (lf 8707601867903835865096) (lf 1121531562716496056) (lf 1121531562716496056))))) (node (node (node (node (lf 1335431) (lf 9335178535360133824700) (lf 8707745983091911983112) (lf 1335431)) (node (lf 128104447385737) (lf 900827139132686376) (lf 134154915053656) (lf 128104447385737)) (node (lf 48933703852041) (lf 7527055294175667142684) (lf 48933703852041) (lf 48933703852041)) (node (lf 15638241445) (lf 9372080996614564446262) (lf 15638241445) (lf 15638241445))) (node (node (lf 109960357789828) (lf 3326245) (lf 7969732108252646506510) (lf 109960357789828)) (node (lf 12282405043) (lf 12885426211) (lf 12282405043) (lf 12282405043)) (node (lf 8117504253868195217548) (lf 7895990182247599030312) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9150666052578913616040) (lf 9298276018015710412876) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 1946329093) (lf 3359063) (lf 12349259798) (lf 1946329093)) (node (lf 136901614297257) (lf 16912449603) (lf 136901614297257) (lf 136901614297257)) (node (lf 119311441748167) (lf 9297969756748374245422) (lf 119311441748167) (lf 119311441748167)) (node (lf 62129856946281) (lf 1130511268139532302) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 417827) (lf 3441023) (lf 936857586492899398) (lf 417827)) (node (lf 175926223028284) (lf 864786790262095888) (lf 175926223028284) (lf 175926223028284)) (node (lf 16980386013) (lf 112162266251316) (lf 16980386013) (lf 16980386013)) (node (lf 136905775538391) (lf 1130533263338471512) (lf 136905775538391) (lf 136905775538391)))) (node (node (node (lf 2483200005) (lf 3195139) (lf 8781623031379431981064) (lf 2483200005)) (node (lf 1400973) (lf 918829992434565166) (lf 1400973) (lf 1400973)) (node (lf 128107132035269) (lf 7527091322972686172188) (lf 128107132035269) (lf 128107132035269)) (node (lf 7986798663) (lf 8265105220901695832128) (lf 7986798663) (lf 7986798663))) (node (node (lf 15944059559941) (lf 3522863) (lf 114358739402766) (lf 15944059559941)) (node (lf 134702322573477) (lf 1135012667535679552) (lf 134702322573477) (lf 134702322573477)) (node (lf 1712209) (lf 105564391079976) (lf 1712209) (lf 1712209)) (node (lf 68726792429645) (lf 139654620758136) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 5838921751) (lf 3514795) (lf 7969741127546529169444) (lf 5838921751)) (node (lf 1007679) (lf 1144031964036055126) (lf 1007679) (lf 1007679)) (node (lf 9076770979996205891734) (lf 9298023799943902789678) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1085498367919587536) (lf 138001058545686) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 12148056197) (lf 109955995164688) (lf 15839199340) (lf 12148056197)) (node (lf 1728707) (lf 918834384642424848) (lf 1728707) (lf 1728707)) (node (lf 1827031) (lf 9298122882434240004148) (lf 1827031) (lf 1827031)) (node (lf 9372063017957968363702) (lf 16846323828) (lf 9372063017957968363702) (lf 9372063017957968363702)))) (node (node (node (lf 2617319431) (lf 3293449) (lf 828744804203675660) (lf 2617319431)) (node (lf 34637770711055) (lf 900818886352863267) (lf 34637770711055) (lf 34637770711055)) (node (lf 630859) (lf 9298059818845317169180) (lf 630859) (lf 630859)) (node (lf 62129454243881) (lf 117661166649416) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1140973579) (lf 3408193) (lf 1044936278552674324) (lf 1140973579)) (node (lf 1499191) (lf 1144024269602144328) (lf 1499191) (lf 1499191)) (node (lf 62128917192777) (lf 7896125290236420390952) (lf 62128917192777) (lf 62128917192777)) (node (lf 139104127590605) (lf 9372081019704308629600) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 153937533648904) (lf 3244397) (lf 108862657576996) (lf 153937533648904)) (node (lf 8389140541) (lf 1135039058432458864) (lf 8389140541) (lf 8389140541)) (node (lf 136904298930391) (lf 123156980039726) (lf 136904298930391) (lf 136904298930391)) (node (lf 68727597867109) (lf 1130512369261789222) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 127005875314855) (lf 138551552344080) (lf 118760409858116) (lf 127005875314855)) (node (lf 5839069255) (lf 1117002666804314128) (lf 5839069255) (lf 5839069255)) (node (lf 942183) (lf 9298023804341949300790) (lf 942183) (lf 942183)) (node (lf 136905775554745) (lf 7674512142180183867400) (lf 136905775554745) (lf 136905775554745)))) (node (node (node (lf 13355901063) (lf 3277077) (lf 108861046964236) (lf 13355901063)) (node (lf 96218744414351) (lf 918834384642531382) (lf 96218744414351) (lf 96218744414351)) (node (lf 100344827939109294114947084) (lf 9150548916650155622428) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 128108608430249) (lf 131955086458956) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1225023080250834952) (lf 3342663) (lf 8707836061681529323540) (lf 1225023080250834952)) (node (lf 135802102669463) (lf 1144026463994478659) (lf 135802102669463) (lf 135802102669463)) (node (lf 16309215443) (lf 9371909852132142661672) (lf 16309215443) (lf 16309215443)) (node (lf 69826438291503) (lf 1130534357481406472) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 14832345229) (lf 3424633) (lf 1071957877524906022) (lf 14832345229)) (node (lf 8523358271) (lf 10469212176) (lf 8523358271) (lf 8523358271)) (node (lf 2056413) (lf 9372080992216517935150) (lf 2056413) (lf 2056413)) (node (lf 1135043461982863540) (lf 1130512371275055172) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 1333122667058085896) (lf 963856087935901724) (lf 8560262142076933308496) (lf 1333122667058085896)) (node (lf 48933166964805) (lf 1135039055815114768) (lf 48933166964805) (lf 48933166964805)) (node (lf 1597603) (lf 136351656640566) (lf 1597603) (lf 1597603)) (node (lf 1007731) (lf 7969741112153366380552) (lf 1007731) (lf 1007731))))) (node (node (node (node (lf 1597579) (lf 14093884496544902398014) (lf 7969885227341442498568) (lf 1597579)) (node (lf 128105521160329) (lf 963862685005930536) (lf 130857453863016) (lf 128105521160329)) (node (lf 99135754491495030974873608) (lf 8855220867485170778140) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 16443547845) (lf 7896125303430559924288) (lf 16443547845) (lf 16443547845))) (node (node (lf 109962438189188) (lf 3260711) (lf 9076536752677232869390) (lf 109962438189188)) (node (lf 16308953267) (lf 963875879145439267) (lf 16308953267) (lf 16308953267)) (node (lf 8707854109071898083468) (lf 98967321215016) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906726091) (lf 131955757547606) (lf 15906726091) (lf 15906726091))) (node (node (lf 99516339626131) (lf 3211609) (lf 7969930271034297679894) (lf 99516339626131)) (node (lf 1116998273120780468) (lf 17046683715) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 122610110881943) (lf 7527091332868290822190) (lf 122610110881943) (lf 122610110881943)) (node (lf 1657386792662171728) (lf 1130537656418992142) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1466531) (lf 112161125400643) (lf 1071965575314260038) (lf 1466531)) (node (lf 12953575609) (lf 1116988373152940048) (lf 12953575609) (lf 12953575609)) (node (lf 16980353181) (lf 9150503893848021368884) (lf 16980353181) (lf 16980353181)) (node (lf 140204444672183) (lf 14496522328) (lf 140204444672183) (lf 140204444672183)))) (node (node (node (lf 10000343173) (lf 3318163) (lf 9003074032256896827400) (lf 10000343173)) (node (lf 1548453) (lf 963865988708352046) (lf 1548453) (lf 1548453)) (node (lf 128106595131529) (lf 9297978754052024352796) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577798375) (lf 8855446067257749012544) (lf 16577798375) (lf 16577798375))) (node (node (lf 9887797105876965343236) (lf 3522869) (lf 9076842997451894620174) (lf 9887797105876965343236)) (node (lf 134702859493557) (lf 13423108168) (lf 134702859493557) (lf 134702859493557)) (node (lf 6510223433) (lf 9150449844055423057960) (lf 6510223433) (lf 6510223433)) (node (lf 139104396091627) (lf 9298167937122211463254) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 12282159239) (lf 3228003) (lf 972878685588357156) (lf 12282159239)) (node (lf 1548467) (lf 1117015860944044099) (lf 1548467) (lf 1548467)) (node (lf 53332287348809) (lf 8265042160611307880494) (lf 53332287348809) (lf 53332287348809)) (node (lf 7986896979) (lf 1130533258909286422) (lf 7986896979) (lf 7986896979))) (node (node (lf 30239724216359) (lf 1335312) (lf 7674737355146901635140) (lf 30239724216359)) (node (lf 97926681079912863791333380) (lf 1135007169977434128) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 12986944728738600517712) (lf 9298167918430513791028) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 9372058511608756486326) (lf 828739306377019400) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 4764852231) (lf 3195149) (lf 7305649320498383061004) (lf 4764852231)) (node (lf 11142328842320922066958) (lf 12080930868) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 13758980235) (lf 8855355975473992138780) (lf 13758980235) (lf 13758980235)) (node (lf 62129453998121) (lf 138551887888456) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 9961448974183116652550) (lf 3522881) (lf 12349243412) (lf 9961448974183116652550)) (node (lf 11437512784544503578662) (lf 13691805772) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 101553901350691461164236816) (lf 9298077839840896450600) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 9298240007368016167116) (lf 1130481580922486792) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 221195) (lf 3375473) (lf 118758262374436) (lf 221195)) (node (lf 12953559221) (lf 1135043456478969976) (lf 12953559221) (lf 12953559221)) (node (lf 136354476007638) (lf 139649654702126) (lf 136354476007638) (lf 136354476007638)) (node (lf 13724936103172250681444) (lf 1130537658029604902) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 127005338427527) (lf 783715955829489692) (lf 130855037943876) (lf 127005338427527)) (node (lf 98531217821732469624815622) (lf 1080976068271767568) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990885) (lf 8265042165009354391606) (lf 1990885) (lf 1990885)) (node (lf 136905641238745) (lf 81372987424776) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 1140924423) (lf 3522841) (lf 8707836057283482812428) (lf 1140924423)) (node (lf 1581231) (lf 963870386754863158) (lf 1581231) (lf 1581231)) (node (lf 130305886871749) (lf 9150593952646429409308) (lf 130305886871749) (lf 130305886871749)) (node (lf 136904835899593) (lf 8265105227498765598796) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 5570207763) (lf 3375437) (lf 134150351650836) (lf 5570207763)) (node (lf 135802505322647) (lf 14362894422) (lf 135802505322647) (lf 135802505322647)) (node (lf 48934106587159) (lf 9371954888128416448552) (lf 48934106587159) (lf 48934106587159)) (node (lf 140203907735787) (lf 16845438984) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1826967) (lf 3187075) (lf 114360350015526) (lf 1826967)) (node (lf 12953575607) (lf 1144000075715018768) (lf 12953575607) (lf 12953575607)) (node (lf 1728715) (lf 9297978767246163886132) (lf 1728715) (lf 1728715)) (node (lf 2023543) (lf 1130534361507938372) (lf 2023543) (lf 2023543))) (node (node (lf 92919941079177) (lf 1080949679992365084) (lf 8707908152260916215888) (lf 92919941079177)) (node (lf 57729796874311) (lf 1144052852273938448) (lf 57729796874311) (lf 57729796874311)) (node (lf 7852597349) (lf 8855401025763917086774) (lf 7852597349) (lf 7852597349)) (node (lf 2056427) (lf 891813890416492552) (lf 2056427) (lf 2056427)))))))
set_option maxRecDepth 524288 in
private def p39019 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf7a9cfc21901394e7639d8792a49b002400c924ca737064c06d81cca73305c49cbc009272b00540925393848a08dc1a8539182e206329c7d29311e14e361628128a71724ac45053898af612529c3c5ed0e15147e2f687128a37147c28d8584a70b19a49c1d319128d4e062f68772a6ff0ea430583c0a6fb1edc38285f88a732fd43748bfc8a6f14dc2bc8538a48b01e4922537b8e82187c2fc5379876249329bbc04502e24cfa9bac2db11394dce31b850b07bd215e4958856861701a404d430986120d1418553718c261f7c349536f8c261f8434953698ee60a6c3bb489d83264da2434c0df113a25c4434536d8a460fba9b5c5f50bce09b403881e4a6d318bc03081cea6cf1d043eb87ba87d30ecc1f45365843e4d8e223809c85ab01cc1f642d185aa0cfc168529180f24a429b0c52107d14d7e08181228efb1d6463647778efa177c3bb535d89c2165424f535b8eb238ca9acc62d0cd14d5e30f8774a6ab0e14181535391a625420d3c1910066069a9a8c10302514d3e93783510e920a8a3dec7410ef11ee63dc85e70f794d360cd81e98c9a07a29a5c0e5045a02a41275349876216541e953478d6a480a468c33b11c223429a2c5b70a614d0e1708997118725e446153418f6e1ed41808532a67f02a40694969930225a299ec19d045a009299dc60d26514ce600b85f8a65300b49945337875601941ef47638c1a06ac3b19335912625ae4ae896aa6670a5c1a85331809a0492997c19b0c9217e2996c10b0a3613ea995cbab0eb22fb2994c191080207b402b81a7111f023c44793279302214a992d249128d244e4958912a47b1fcc91e5323876210f402183d0a64317e43fe87470b094c7e0c880330c0606aa98ec63d0d1d26260c8928b035526161ba8394908b2614422892f0b8125de4c487cd108f211c4bb43bf87520efa98dc88d263325fc47753178322069a403c7f3100d4c5603480968e871ff43a153138752180420583bea6232184448530f8e1a08ac1a8530d84720d423a1c7430b094c2e300840f0cd14c260818124a60f115c2c48474a60b16e41c7882ea6074be42e053018ff616d43d8882ca5ff0e0c3fd879510594b361ba92cca5fb1fd43c1881aa5f7170c97cc39925ef24d449b88dca5eb16c497852f38b1e1ad491e52f18ff60e0c41748158b362052977c4c502571ba490241278ff2204c40a87410c3217e2002c127001a04aa000c005000211ac05e409f8332010431082c3042606ea04ec09f00120272976c069013920e602683cc906f001c41c8836a5d71a8c23143f180ee0fc2974c7fb0f2a20b42bc874ca5cf170c41092e5a47224b243dc97910f50fc61d9852f0c960fc2971c38d10614b8630a83caa5bf066c179820903cd4b7630181a6a5b7066c10082f303cd4b66386869d049d4b5e39a842b0d294b560cd8643040a0792969c29f06a14b4614b8304a59f013409452cd86ae0e62965c97f128d4b261b5818ca58f040c0a348318ff620c21f5c3b307d525b630d848f07a5256e4bf895a907f20fc4b652c58a521612961d2bd12914b06311804f079d4afe49588eaa49f1cd492752bd9302223a1f5c52308520faa95dc42b2573190495852b7820a0d4244bc04b059204a2421c843112d09ae135826506a124864ae8920a56b0ecc1f552b187660fb2922c3b3256120163f98804921b491448652b38ff607a4324864d10614ac632783eca55f19340f352ad833607a2955c16103192426484899312594aa632592a787660fc2952d28d0b854a8e1d9864f07e14a860cd864f03d14a7e2ca84e1092d4a76354871e90c325c4430529b9326242243bc95d10ed255e4b88956a5331d043b948bf8b2a125a426c84d117d4a5e2cb8369252b1fe440a529393022392948c64f03cd245e4c98916a51f220c497484990922432946d23b125d247649b891c9233211c48c528b91d624ac44a491f91ca260448f482b8ff620aa944c8e513022522695c37706fa34aa91bc5d9246e254a943c75906b620224c8c9910e3d4a1645e897913114a0e3228708a50318fc34646978bb61eda34ac6950bb61a5a93fc5e70bda1c2293ec5db0bba1c2293dc889131949e632287b6a4ef1ba493992758e4226464c8899312bd258e4248962a4e71fd42d686e9103549a61ac9268a4e30ca4170526f833a067c1a852358fea1ba491a526d8ff20db436e8816a4d7197439052518fe64942427c84f11820b82934c7f30b261d64404526786e6494a932c8d71107261c44148a9a4ae0e52438c8dd01e6212e4258870906b20d445482289177261c45d5263876a0edc2c25261819e06dc127525f852e497262bc35706aa315a92ec22b06ca0d4292dc15b0b2605aa92cc10f02a9495e91d88d6a4ab0d9412781ad051934761ba83731a39494e14882e0a4a3164c404524f84360a32926c61f07a1492e446924992fe2262388d23107351c3e38785e50e21491e1ca88df909a237a45bc84d116d24ee41a893b0bb149164b28998a4870984920c99911672594459523f84c2257c457c993115d48f638f880b12c248ee4c38984a473264c4c8523792fe24ea91ac3770b5a2084919c399246326444c988d49113212c444522f81e621b6441898710d948b6262839d8b4a170a1cdc39d064e0e6a915c15b0b1a0d540b545c788ba12522e2c5c70ace1712914c3730735) (ReplayFast.packedGroup 6 0x1eec3da838702cb16e40c2416388be02ba07fc83d114103f625284a1094e453c7a48f4b20be4514863913501460ea49be819300ba238c473883310ca218407f80fd0002037c0b2816304a6095c46753ff9066238a9d1d28927454fce055848125d54f264a4929328154efe489894ea7471804333538ba7164e9a9bec46b26254dee3f887410fdd4dce93f87b4a6831294251909aa60f09bc97ec64903c94bce32783eea5bb19041f752b380ca4e8a406c61910194a1e9319410932719149be49878c9a4d024c0c6452831079e10081e68ec706443b1497f8fe64bca4bcc645281925ce0cd92b292e30ec4a264965807a50a24aec0672851251620193fe928718f49f949418c224efa49fc3b126f524de03293c8926b0eac9b9492b83224b72494c5ab25f9249e25c930682d7056c0b541a5832206920d5c1910355068e0c881a2835306440d4416d82b605b20b7c15b02dd059e0ad816682d3056c0b443bb87520eea1dec3a907790f0e1d483c283a3064c0e843df87560f7a0e6c193039920763fa881c90471fd4411481f8fea207a40dc7f5103523863f9928690131fcc404480b8fe6202a410c7f510410f0620783c0814f2384053488b91c2222a43fc8e110fd21ce4708872915724dc4554905926e24d2469c937120921f649b887c9083234c420485991a6216241ec92b107923d649588f490c724ac431490392ca240a47dc96511f5229e4b288a690df259443748bd92f222f243ac98710e9216e4c3885a8203261c0804901930e2402456c993115923064c988c0924b25744b9483b92e220ea488c9711221217e4c0885e906725fc41945d9928a1762491c9430bb123364a085d8919724fc2ec456f925215ba456c9230add22ae493856e90eb24942b7433b919a0cea42dc8cb067508a64568228907722ac114410190ea0402053c85b014d001e41d8006906720cc003483d907a001a420c841000d514632383e8a89f01a49ea53a780ca4e9a9e0c40527810b561d982d4834f18240d3532d876e4cb2975c3b525d520563fc881490730ec441c43eb80ee0faa4b6c3b112d94b861d892e0a5b701d496d474d8ffa1d32414c7fb105120b63fd882c905f1fec41741e5833607920f1c19b03c5118e1da8462837706640dd41e1833607821e6c3b107990f4e1d883d28d4f1ffc35348138ff2204a408c7f91021203e3fc880e87df0ecc1f742a3833e0a8a27dc3b709f5205e3fc8816a4a30d7492843cf87620f3a1e5c3b107950c0603a8300a7eb192c9fa52df80ea4b7a96ac07125a94c061c49300a60b1fec98252a180f24a82960c3b1258149b62cd926c80bf017c032908ea89b12241e7544b86960d1c18254498e2a1c22a0bc40f282d4bb610c92eca55f081c94841cf8c5e064c95781cea88f01ac0cd820304da0792a22c7a50fd9510e38b8662919f15bc19d88cf124d51063e1939ca87f010c213809aa87b01b495843c180720f02a1dc647256150e634e86dea85701aca1552cb8086112244cc62d11324b2c9ac5437a4ba0a32a1ac069012950ce146925f870a497aa18c21927b9233e49b88cea75b0a9409448ef80d6081c9da48a391a6228a44cc1930756226447781cf275a0f7aa17c03f262950b622f849aa857080c04a542984320252a13c067012d509604a942380160392a10d3250ccd507e021843d061550760a3800d0129506e322869d0bf150661d8874126f61c143df541780724c2c94483c0a55f4c94334430183360c04957541583360bd432681e283cf066c0f381e505ce09aa9dac19b27694d86325936087830ea430083c0a82749941c953fd87564ff29b3c64d05ea4d9aa08c7430b0a042c27d540f820e1612a06d3870f69502e1d483c0a8131f8c2b054078326073aa02c36906a1500e13781e8a803039c04741e980ea066c18081e8a7ff17fc3e49358a523066c94853fd8a0a0f7a948c2f325214fee03992a6a76b19349da53f980f24a8a9a9c85926a6199a9e3d35310b114b629693c6a7ef228c2ec88d312894db603b936ca7eb0ecc03b852f07dd4fce10e93f2a5cf169c97353f38e561a424aac98112a94fc6305876090cb25fc43253ef807e026a9c0c61527014fb602180969193264c464833aa76f19049db53eb86ca0b4a9f4c5ed0e194f9e01f809687db0ecc320843307d94f960cd929092eb1e4c4ba88a2a7c71e9418453e18f4a14da9efc21f01390f461d883d0a7bb00fc04a53db8bba1c329ecc63f0d1d4f5e2bf857b0a614f5601e8094a7a700f404b53d1887e4eea9e7c2f706454f361d28237064a0c8c1c382bd857a0ac41a853cb8d361aea9b6c641076610bc9b652d584da4b529e4c3ab05b64dcc9d3938ba71623d2248c491090216129dbc615276d4f1e2938584a78b094407253c38f2a17e29e0c05927414efe10287310d1d4c36212869092eb234c4ba493d930224f42ec480d8dbe203498648eb8336079a41fc83f11d525be4bf896ea77b190421293bb8c2a1a4a054c0a901c94ee60b88124a76f109434653b585ea079a9d9c3a9005e0f029d8c69d0e194ebe392863d0e194eb627e93a585ae051a9c0c3b127494c9e9c086de91cb4c9c47253ab805e4dfa9d4c1930c720b6c0e753a5809a4e929d3c1930c76073a96fc64325bd4e9621d83d0a7470eac0c9863b039e0f7c16b84fd0f754e861d586370a06)) (q (ReplayFast.packedGroup 6 0x2632a70c8a91011537e0ea8302a9bb0e5492b880aa9b71ba44c854d98afe126aa6bc36d11a7165c409447391a611ca942c35b250a2022a6ac5972971534e32481e2a9a3191409354cfa4722082a66c8df12f9532e3748820a9931e0c40f47238cba1c8aa63c1ad059953163a782cea98706fc16f54c188ae12caa5fc6eb132152f626a897ea9771d646c654b98da64a524c8c99110410cee14881bf067622cc12e54b78a821712a5ac64b07d152ce48684aca9631bec41054af8f0a1e4476154ad823205aa942d285055952ae4ca923b11c152a6410890d096505be058816ea94f16b4a4e52278f0a489aa52c847132d528e455899aa9431e4440f549f826e0b82a4ec37b29371e1440f4475a92611d2a4cd27d0c7a1a42a4bc64303c522de45b890ea92b52340a854939206221aa48c91d1335234e469898ca91f118c2c2548d910621e2a45c0772569095e2198256a61b185498654898c760732a02c7790ee60a5ca025487820a0a8a13cc07104f152161c7882ca90716c441654818e521a4284ec071213922e646488b9055951fe15281a8a7d3179c9f454678c46519a10ac04b0429428630790a0a8fb0d44a3dc7450545454e311804f22a551e603a82f311d551de42b8054a8eb012c31082c9037551ce02483cca8e3108c1e8546f8c46013c1e9546d81564baa9a9c62d080e00b43019352a8d7041c27d54018bda17743bc405580520154a00546982060b04094529183fa4a42a33c04f07a14d4e9a9808e8a3b147428b8584a8cb11e42c2546384da02a2a30c3a50319517e12c849ea8b717442ae49718c2a10dc4b85459809a4de24b8c04912e1085610a861728af0b040dd545580ee4ae2a29c60f077d09ae320826aa8671cd421b8690a863117435353fd8c821a429e6c297060d0bb63f284410d2909ae21582d483cf08fc0f385db03760abc11a826b06a20bb40f053c58c9e07929d6c23506a14e9627e85d10ac54e8e1df92890ccd4e3631081baa6e700ec1fc81a925864d629a0c5710a694bf62ed92b0a547010404d516991da210c0d45163808250d28aac60f262e4a2ca05515391d6079492f81baa2a3188c0dd514f888602728a6c7350d210fb603683eca28f01b495c51458082025289ac06727b9440e2168096a20309d407250c784ea02a2850c03b275a06a224fc62f03e2073224cc4990aea127a84fd249213e4e9c00d93a4a13f18ec0329249278a073213cc2790c924ab284ec27925f905ce092812902e64cca84bd3a326f942561c38306a127252494984bd2625017e03193fc800342848ac84a500be0002848c505220100068ac84a50001422e2e08875125d422608192cea0c70a5c16550498c9a07927a6c18d040f05c41684001a8a651540008f4d040e01aca29904901292fc62a18bf09e9b3d3489e50618a0e1e4a82fc9490cc5412602192a308913d36000806b25453c569448662919f19149b94725a4fa4c721dec63d0c221c943474001a14200048ac84a500bd03e61d280dd864650cc192405fa8a610cc8ab4001800212948ac4001a2764564a29800128ae017c07c80dd229e10c48ad40dd877a1f0478a84311e9a440c89e83a528b6037486393cd20be03a4a1840dd8c5e0ea402e819301f600e4467905f22a24c4c4719249106603740e84f15a29a01b483140f9a89e03e407490610862417a02fd15922ae01b402f48f380da025207ec469262503e607c9135086244da07cc3bd077201a44798431229e417c01a88cf01f203f40a3913d007e0bdc9c691550f86454a479d06322990ef61de843128b10ef68a68427228d017e2549163254e1f1c325864722d10006a2b945307e645640008447086610fc8a28f15211e425c84a909300be18ec1de908b0a0a0f7c47888f3252624940a59089007e025400a9091268241249e6909f0fc242729a0c03526fe4e3484e43bd8c7601a4a27943520920034013846b028e0b5c1de88e32492074412893410c7a1cac38693b1051a1a941d1824ea28b45642529144a2bb1cac98e5145a8a600042198447229a515c8a2803d289e440c9ea801502964572a08c5b30ba54516a298001086610fc8a283f322b2417c2358035014603a4a0883bca8bb0e241a8545b85ae0b6c19187dd22a950c6051937d006a11aca08c8e710c202fa8a8c46904924542467c3a900ba064c4674001a1420004a089158a773165c407515da772431a8a4c61b0dbd426e2fe871d0cc5000689d9453084e01b41f9915900024264849862f0c0242444b2904926fa4a4c4a486630e36426c864c647254d0006a29806d086245648a1800120c712a4953864722b900068ac914900da50c40368965075201740c984a922c64a9c32390c920c600e41e080e9014600028a4d453084e45640369148a8b310f48a254578432450aa2ac43122ad4e762ca8494a2c712a4953864722c5000647188e7106621840888000a29312a495386472291233e0518035119d4df601a937ca13f1f043ed909f05b64e72a29d0a1013a12848ac8219094a44f2a26c33d061950660218615079d50462529156a81b0a5c16653ff8c7e1f6c349538f843a027296ec04300da025a7a5c03926fd3d2614c810c92a30a7408648cfa7fe4df2432d38f07bd19b648888e68cd721044a845d58cda175433544a7928e198a250c06d2569095e03692dc84a7) (q (ReplayFast.packedGroup 6 0x632b0bccd909925502b09ce8901a231f2b00d60106ca0e6c46b923b2c26585c0d68ea72c320634b0ec0d1049e08bcb0dd4852b124c12b0cc3572c0d58563229614ac2f0d943fd8323052e0e24a42930506a21ebcb0ac22f0e19584e3fd925f04fa0c8ab08c2af06a1583e370960d8b7220a2b05c76112d62332b03d5091ce9580618d83570736235c46d923b10de0a343fd838d2c0e580cb00818cac131c1c2fc560384560e341b2831b0ff63a2466c80870992580ab03d5091d4d5806115836501a25802b02c22b06ca12f4b01c0f70162580692e95ff855e093aafec7a90bf157ee06d95f9897a03d223bc4bd08ed57de1179430abeb0dcc45455f3899257b438f55f18e0a50c2af7c79f290957b63709304abd3220caf455eb870e0d42af4c8d70735579e1c5827aabcb036c13055e38afe1252a84c6b52a1157861e28624abbf17e4ad381dd060957761a5824eabb70ad412755d9931e237c1cd55d7849e08ac14655d5810e055aad3c7990f4617e2a5fc1710595425614b909483fb0df4a5f41e783fa079a973c7f525cd4f261fc93c8ab47106cad3515383fe454aac0c62f2b0155761ab955ca6e7183c9b950978816425aa9cc61f2a7153a61be94e8a88718a4a2155a18bfe568aab2c60d2b41552625c9548a98f1854ab254ad86b252b2a2fc365298d50ce30a9432a6a707cc9a9515580ae517a0afc03b22a9057601c940a8203057408040a782be029a114c195045120d60ca88349077065441d54a186f65282adcc3692b7156de1ae95b6a8c701c4a3154538076514aac6c2052b1952260329488a61b190498655d388224eaaa38c04d28e14d861d993609283190c4a0493580c624d2ad4c2b92b51574630f95a4aa53167ca945419887e5062979c07925e5506e1c192f1283620b2ae7c17928b254caae6c58909a2170aa6dc5a7098a536aae5c58d06b2153c2e0928f2aa553161ae8593110648ec0b594c524a14d560e99354a94316aca5055c98b560ddc3c195170735571e2d88389105957162ca84e50ba554e61e5859d2a7156c62c895b0ab87169c2e055c18aee05e2adfc5a30b1a1702381c703260956f62a185c4ab771704972881ea90b16e4a4255b98eda2042adbc59302d94d36038934cab6b0134a7155b38dba2052ad8c0bb02d956be2848874a7871e6c9e155ad871e16e4982882d0e024f0aad5c11f267905961c78164891f11fc2478584a79318b4017860105ca4d642a4886528150b9601793c885c70b9419882e28dfb1a6c37e55a9820a51ea24fc057093d569e30093ab0f923c52850d2bd2141569602683d2a88717f4a215147887e451a963c069258d454e035864d22a5398e2a8854f0a92398a993c619264d568e31587c30cd1568615481a8ab3f0024958559d8552327aacdd24d2561566610682cea84350840e653d984364f62ac9c60f2b2545a6307803b22d1564e01d9592a2d34dfc1549168ab2f00ec3079316ab2b11ac5db533980324ce2ac9c3bf25164c5aac8c601077d55b6210956ca54b4a94405558f8e4e563a9f8c7b1061920fe41f93f0ab1f192413793b0ab1b1cc4321957aa7a318fc9e853d98fb64f62ac5c7310c224ff2ac4c6450e19561e01f8124ab0b185c39a82110d21215605e886110a955d630f9574a497492c98b42ed8e6a086c1765583807a034a447c88f262d18d631a871b081607bc84b55818bfa07c4333557f8b260d7440553c580f24f12abed3b50a6955ee3088690aaf31e7429855698c36010c21c9568a75f1a749d755778eca204aabac435079555ce98880bea6a701649a9557180b20f7aab7c69d265d55b630d9568aad718ac3e38668aad3121c1e7556790861762ab2c43b0fca1a4aab1cd97023231624c4c989077d558639484eaaabf11c420983be91cb0efc472808e8d9b190c0f246c18d821b342fc555d8b165372aadc5b70f4a050c29a555986de167ca9492950eca551aaabc3971187230c46c55558ffe1a8c2c255538b1a52b2aa8c13b02820092aa7c5a70fea056c2c68874aa9b159429b554b87620ed424a55498b1211daaa3c6cb0d7e17e2aa2c7690ee217e2aa1c5a729364b942e05541810e03daa9fc5a30b4e38f2a9ec5e70bb61de248dc8491235526e1bd949aaa771714079887390e624e2a9cc61f28b20f44a9bc0cd02f154d62bf857b0a6954ce2778498aa63472c81583fb23c554be206840b207954b68e7901b0832476a455c7f3115554ae34f8462aa530dbc409546da8da1612a7fc59f29fd44e67f7916103e244e2a93c38d2a4b1e742da882caa471b4424a552183a60c22a8fc7032a3922ae455880aaa3b0e34417551b8df60982a8cc3952a2f48c440f52438df6490c41155158c9a078aa89c58b11c154461b19294aa1f15cc29a550d80e20782a85c5b525e122de13088b70965531608794c4a70f179c9c355098b1e202aa83c74709f554163a49486aa071e7c4165501915e0982a4dc5a7293553fe1b79294a9fb0cc4156447788ae11daa7dc76d102553e61bb86e9132316b44c854f7907a248aa7ac7a90f5e53ce36786c30bf153262d594c8a9e30ddc40f54cb8b5a532aa77d4910a2125ee482897aa9db1bac4bf54d18b2e0db42d88389252a20b441786c729a153561b694d4a9d706b416554e98dd62082a73c297059d53962bd849aa9c7186c1e848ab9156) (ReplayFast.packedGroup 6 0x3d2b68c0db04c55b361528207013a5b34b67c08720195b3666580892019577e14b967f24be1ff4aef56cba4b64944b2dc10f2cb55b2601f82caad8f5b040a35335a66a1d82b62c5b9071e09e2b61c01102495b0614c810305955a4eb498e0aad7f0d5c40456bd8f6220c2b5dc76d2a515ae636995b8ad6f02c40b356b5a826059ab59c36904860adc40855df852e497c1c287ff2bbd5ac61b295dd05955abe073900cad5b587c8bc52e38e0e4b8ab55c76f036a0b42ad6d3050dfe56b273fc4d51cfd5aa64808476ad4f1dfc41856a5a4c6049a0d9c1b305955a8e36b8816ad430e342dc92630bf253d4383827aad3f504cad849738162093a13cc97304f25832b4ecd57037e37cab4dc38f2d3316e4a6989732c195a5e1a3824e902b1b4440a569586aa56c2b49ccfd037e35b2a58c5ad29615a4663f95b11d155a3e34587f0ad1b519cb45c5730afe1272b44c19f15cd5a1e67c950919b15a16405927b2b6d5a0e2b894e4967b2cf40c256818ffe08bc1a8567f86ca06e43b782ccacfb595c07a565d81a25972b3dc77f290959961b28351059606dc99e564383721dbc168562b89860f5c2574825918222bc0df882484ab0ce412a82deac4f0a6492e561d8b260d74b21816aa9eb038cb3253cf840e4f3c6d394f51d5954de0909536a9eb589cb0e8d3301b60a5c3fd838906ca0d4411795ef1c822a9c5559305290a1ec4a7a95fd1c6e19ec0dc85490abe58ac855562785020a1cb135673a89e0612b13cdd31a66036c1c785b906ca32ec0df8087260a09e48518ff30e4e589c03381b70129590e93d9250ac63138caf9c6d50e6d260606a8164904b530c19c825a840f3ab46d393cf104a2604b398207031a58c49828701071e1fec1b28351297e08bc116926f0b725214b38893f0e82590c2f086cf0cf606e4165872d023e05d40908499004a118caf9567186ca08d416656438ee659c2a5fc365047652fab18d3050e021bfc14d834b071e1fec1b2926f290a1eecb219679267217e400f963101ca42bab21c7010dfe0a6c1c787fb06ca49bc2dc817701960314a3692632aa214642fc94f302ca19ec0dc962b8e5a58aa103c38f0ff60d9493785b925d24c140c686ff0e02081cb38876f2b5a008cb214207871e4ba43fd836524de0d2c14c96430ede06e41039678ac8752143ce93050e021bfc1c785b92672590c0a38184acf30d9436781b9049d590e98287010dfe56b499c9642a8db05dc068946cacef01d40f25673ace64c12b3ac773059d59ce2dc87010dfe0e2414b83570ff60d94937818d290a1ea4b38874f127e57643d883890ff60d9493785b90e021bfcaf788090b0e498cafe867b0abe1cb4b10566f823e0484012561d852e0e343fd925c930320943818eac904b369c7568981260a5214b3a87fb104e0d94b398827104a1914753829b051a06b43fd836524de0d5cb22839911ae48eca84818d06ca1fec73a961d0b3a1a7436d966eaceb521441387fb052e0d94b39d61506a159c61b282cd059e06e40ba966fa4c617e24b9c1e912e601c40b2566b8ff61aa436d86c92cd54f6e2ed93da84f309e44b98075030959b636d95e0909f0a3c427566b90164f0c2c39262acd3132407a566786960d04166566581c200924c0cead1b4e4f3c4c0566385361d3241fc83f1e9559861b9839890fb055443e88dca5d30a6c3b392e89e9b127421a849a967b035407a498193024c12573c299004926064c0838d0ff62b9c36d8f4c95cf1c1438386e1071a1fecb3086a915ce4e441ab8b3d13fa13242c9923c95cf16745735661871a1fec7a6c18d04560d942ce80d124ba093c15a817895cf1c14383838d0ff616e4931939093031c141c6827d04ea260436f82430c32186c308818d05a213b409085b9290a06141f89435089926063708ae704560d944c0965f0372184c7a6824eacbf1c14383838d0ff64e424c0c27504fa13b44c0539186ca4974937829b0bf12b9e1ab8ae693030e342dc9485030a06341c687fb24ba0a6414d83f106ca49bc92f87050e0e08acb2f85e10372093c9c8944f01960314168844d2aa22602b2fd3390bf2051c1d88525089157ce3fd882d0b0a13ec1f1851908912b9e59e94bd15cd4f3e6d38ead279e57cab2ec59d02f1596e3a782d2abfb1ebcafe5659ac42002402192a708a1595e42588dcacab01242295653851e0d2c16f81bd04f5594604395faac8b0dd4b22564f80e6113ab26c071276923ae03888eaac97021c07a53cfa79e59263939304ac8f161c405564586e63492b21c01f01c9590614d8350ac5b0ec41d98448a79f58b49e7563f837e3822b1ec5df0bb61eeab1dd5dd05a558e6325836524de0d44127829b0532032c06287bb07c600929e7d305050e0a04395872d06ca1fec2dc838f290a58949e781852c560c8c980855eac6f0d44937822f0bf158d699c80e4ac673364ad88c0aac63036c523562f810e33eab16d3050d0a0a0418d83650ff61cb41c794852c4a1f74b15816507e211442248043286958ae9a5962700e61142b14d43502c9589e033934aac4b0d9415793acac4701241e955f3abe638b2246c48d09d95886229844900da4a9ab0fc06b03c15866a1a80952c03019c0b255f3ac021aa41cd88db12c657cc75355ab824256aab09c7fb071a584c0c6961786ca05e4158925cac2702c4b09961701a2)))) (q (q (ReplayFast.packedGroup 6 0x36c7e64e1b852e04fc09c8e1b0319398e1b2942b189306dcb6446999a66534cb4d961f20121bec722420381de04cc1468d33154e2aac5a28365040639141be8699052e0c14181877f027e04e40a18e370b56386c6248e3f903e53144ca4e1b86ca2b2c99e802506a203142c1817b015d2b2e1b281b702420b2a34cc0ef026634cc65d80871ba6069434c8aa580ce509234cccbb1ba619860df80db2145080e0778cbb010e2a9c5558b4506ca0a9440c87fb279e386c04e81a51ba60a5c1828e092d020d443d895fd1c8208d4b33855f1cc619843099032834b06fc7f941338266080c10280ef050a0a1c71f8d33155606b40f583651596391437581a5052e07540eb82cb2d021c2c7d9818d2b560d420d2ce3f1a6639143758aa9154a0d941528dd325423bf49c387ef034a022470d85591c6e1e4409b913100ea5b1a0d2d03d20863fc481390470c061924385862d0f16069434c9566a70f34cc1be81bd0efe495640e899911665b4277ecdd31c7e34cc72286eb1c821e148dc91bd0c923bf2565c285154e2aacb628acb1c824c0471b855f0a9246c2704c2970f3e0c12099c0ef050a2a9c55581ad06ca382414b8acb060609e41658e410272050c71b855f0a923e841a881330319382614282871c1220640778e3f1a663dce375870f23713826704828501de391469982851c8252143ce8e371ba606b409b925504423dcc34580891c3549560d681eb06ca0a9410e92552d824aca92ad10b03964952959c069028d495698281652252441c0338603034a4af44a4866907e6025c00591009ee7088434587d91c36151c81c4e0981de0a146998dd3050e38fc3e08e0910321e1437591bd2372191477ed3870f6d3826142828701de3914a4293052c2a38240778e450ff60d94a4293052c2a0d4414d81ad00fa088432287c1154e2aac0f582a5031a02240418e1b22f2450c0d18683111a17e492493190d3a4accb1c91a29c130a140778e45260a52143228285050e38fc5538aab035a0634806821d236a196c70d8091012638249d89254968b03bc72183a516893b5603a93069cdb01a403381849c0f01a4a0e4b4581de390c703838119fa2d145a0836504fe0a246b68ecf010e39ac14b96811cda3b5c3758ed51da659fcad38307060a04fc09c930720863ecc9ee96649dab19748da91b90c7a1c2a736c365052e5a045a28b410ff65214af783512bfa3b4c11a96670c2619748da4e6bad26393eb56900c9c130d940b880c515ce0b2a703c0ef050a390a6efc01301a5332e1f9866895970a5ca2f83652cfe1d9cb4085f92b4e075c1824279827e537a077c39101de3aaa103d43512ba0612077c35701de332c13c40ef81de09f456582a5040e03bc1ab8ccb031a02741cd88d711b648ec4378ddf1c0e542467280871c123a3c77f80d10b3a0e2cb0b4e09aa1205841b287fb071a4974158965d2c06584c35496469c0f0e6c46d886f11ae48ec1ab836519f23b4404387fb071a4974158965d1d12163c40586a92c09377e56582a5040e0274077832324be3964672808b1dfd2b2e077827d2d992b260439686900f352c0df8de685b316aca7440ef999603bc1ab8279a46a3a9a099c121267903be665818d06ca0a9410396f301de0a5c188945f06ae57643a78809100e161c2c786a91cea0344ae740efac8a5bcc0d681eb054a081c099831b043608641008e07031a332c1ab839311ae48ec46c887b11b621bc46a82a5040e1fcc1b28df3207a3bfc77e8ff11ff6180c6ef862f034a2234448924910c203bc11188c905b23964b7581568267591466583570726236443d88d724765bcc0d682a5040e06341b281331cda382403e8ead01121fec7358ac9159654242dc838f1c9e09e41a880d104420a6c92a86810cea1b242fc4e09835a39b47048eac9cdb0d9411b82392cce1d3c75388092a12161cae78e749c131fec1b285b9071e49bc1a88e09043a4032704ce092c0e3a9a704c3652cba034408782b924aa0564b35853d0fd904ce15282070266381e0448e5882670634665964506ae0e4c46b923b2de606b48a18f751ee6236c43788d503d60a941038365201a087410191b522f2180c31781a5111a224492488610266377c9829485071e03bc322926f069608bcb3894bf04723a9c49f95092a6639d26efced11daa196c73640ef91821fcc0b09485071e1dfc1a8828f01de2322099ce071bbe196c70440ef85c204b40998165039a035411280ef01ea00ccb7280c0ade70a34665c28119955bc61c5925caddf04b40c256d58c06036cb6a80ef0cc64b0c98f56d18df65b42b76c7a502860c1a665ceab050e332ab75c5511d51332e6658d572dd30d5cb73c377073234fe46a92392961332e6728ccb054a081c04e8d3f06265b3a69fc39b054a081c6728ccb052e236c46c88a710f6211cb738d6f1a7e35ac04383890cc215440fb87cf02ae06f43bf812d06195b9e46d886f054a081c67280872daa3962b72c58f08de202ab71c78b0f1e129e49d84a6adbf00240f04ccbadbe332ab70c09d20195b7eb2283570726235491c94b11aad5b6ea8a92a103c201d429b4ccb854a081c04e964506ae0e4c46d886f2d9a332c04396daadbb06fc09b82e2adb75b646b796d51cd95b663fd838f2d364c14b128ffb0e565b5e7f881ef2079332e64c8ccb01125b5606d96d38986) (q (ReplayFast.packedGroup 6 0x1354a765713803a003c0695711808e0114165570f8efe0b82b86d06b2002039c854570b86ee532aaccd59905a558263829608ae130b3c02582cc9d13132425e8e88ae0f41c4b57d6af215d5c1604480f4ae070fcca29570187c21142118c231018e058a67cc08719f152761bb85ad072e48c4a4e56ff86ae48d2b7ec5ed0bca1eeab7cc3772df15bee1ab96f98b5a5bde9198820adeb16d441849918f22208a09fc6e90992264209cc13f02720092b20c7fd2c815bce1b494faaddf021c65d56ed810e32c2b75d26f2dad5b6606a8fc8adaf167ca7f9395a72a1a7498256d581aa5bba4c0c12d13015b463a8893aad9b398c04b55378b3a0d9ca9b56cb8e821a5c3b9549f8f0e527aa48d4910a195b2627c858483670d9c09081b2ad8f21ec0aa56c3870e5bb2a81c3892a055b061658621059d34fe1bb8d3f07354a1e0bf9286ad670e1c18256ad80ee051ab53c37d01b61bec2d684bd08ae22da13cc38704f157ae14b95eaad4b021c67e54f786ee0e620e5c1cb039253dab4ec08702b15a1e4409685a47252c61be94b0ace3019c04a566b8b6e0612b32c79f060d591e2d4929b122e15b6259856d0a2158e634287f0ac67495c928551b86fa036ca8d561786fa1bac1305615810e3262b02c87b02a53f262db8143030938361bc837d1c1925e632687b6914b03b47e440ef81de22944bc9528a9bf04b40aa4979a9be09f407788a506ca167c4bc82c502f20924a7f497981de58144528d5712f20604b09c0db215d581e2dc92628d3318f434c560581de2294b01c6d329fd573e06d80f2914b22940c6486d90da03daa46d48d02b1377e9ea803d1bbd56ae04e809500da13b422454a98b5a52a2a6fc8a501de0634ad594df050225e2ad5c38b29bf03bc452818d29fe1b4c14653958ff2521498285b90c8a5a928b9c08703e9229614283a5114922d61b282af1169229613f88a4a2e317a42f78708914b2294672497986ca56cc3fc9602914b03bc45295cf06ca0e0c3fc8187290a49bc4bc82972d02584cafe8011004604924bcc38306ca0a240c389792b9e20ac3fc926f2d8a021c8b8829b2d6658140c385b91cc64e549ea80952d620044a0d517186ca0d44b098235272a58124bcc7f906ca0e0c93781870b72573c3b695b92b564ba4121829928365b0c16848a599ca0e0414480ef0ff20d94ad98187114a0a5cad593932c264e548b8897929be05ec27680871f923efc074900092f30a5c182924302f6050c4bc80871fe6402412c8fc8a2e3352c60e80bb20e1229607787f92c0e355cb67961f013a4e54b09828f1be60de40df90cd114a45cc753865d1d51229603e8653088e07dc8b888a50296230416e561386ca0d4411a82caa72b4f7401f9394ac0f03bc3b695b92b56090c14c82d1024a00fcb6756059fd640140f78ff2ac07167ca9494ff0d8e092440682b902f15806324870aab9f0d943b886d910215706321868eab570d943b695b904860b32ab3c01303c105a605d8168aa670d74ad8525b8dd646e2099c35d24b503be0778e2d070204ca41dc4f70f2e1d9cb3140079076001a7f3c791026e3f9a099c0ef026638b2a0ec445013904ce13f8132a82b12f40439000a79f0fe480e5243852e0c0a7efc57302f1398e03496009c830d74b654e1b82923cca5a2c35d0b265a124c1c14b1fbd22d611e83508f1f260c91c94a08d3318fc418413381de04cc3c78201282a0e946998699290a391234cc1bd0d311e3e09980ef0f1e0c3c1888d33051a32ec04388b5168a1cac9828e4518931bec8214b45861e0634a9980ef062232ec0438aabadae3fea45ac78f02660c3c077831306220a345a282a5013a4f3c45a8e41052e0c340a18e370a921e0c2af9218916b0c3c699837d052e0d943bf82f7283a06142be85a101b60d4411192428f1f04cc73183a50646398c70d80ef02660e943c780871a66374c0df828d2db23124722478f82660e940c695331cc6386c07780870f8234cc6e981bf06f20a3438a8b45054a02749e78685283a036cb688aab214a423c45a878f10965b52a99c3652c4a090416095c0a83b019ca11895c9cc703bc1428e2c9c3704cc07783a51975080e1a88583015d04ce70d8297040604cca0e8e632d9d537e14b8365060e19340f28015001201c40c2857d06a208d4a5fc12505955256326807103c9507664c81bd0d3233fca4293051c7f0c0484e81648d330df434c4e1b840604ccb0f81bd2d365b3c64c8cb119fe31261bc869890571a3c98e863f10552d2e31f87b696471b84b534a2189f616124fec10f2c85080e101828902662d1470d8297060a0c0c096813f0272050c624818713fa5b3c1b282972d02288c5108c9919de33ec6058549283a5314232899510f2291c67f87fb2bfa0d44b3281b9267a043c02681530abe475c044959322bd291e1be94c893fb0a5c1818c49060a1dfc1b296811c1259fca4a8b232b4e27f45234b23a4de021c77f49fd96962c8c4fe837d0b5638faa4aca231442569aa12c35d292a496aa0ec35d02c258cc93d9686a70f0ad41a8525589b603d2851c29906a13f369d8934a9c37386cb4e91789dfb06fc8bc4e1b82663392624c36500d2312404a4aab8df6495234cd6d1248252c2101c0ef026632ec6998aa715560d9404382030d320a5cb408e631c360c1c32681e500e2059472287130df6) (ReplayFast.packedGroup 6 0x201c131882b047e090c0c68e8b03d603bc1c1972b2a2220442b886210f7a20b2415c8071d1607ac1319485260a38fc0c682631d1607ac077972b105600146dd8c691b4d36ee86690d703de4312403c807031935ae36c876b1021201e1d282632bde3a2c0f5827f2d3603bcb9596f7000a3b4c63488071fa64334b7681bf2c2920ae1c183631056184c308881099f3042462ec749054530762d680db2e2d09de13b830c959318643bd48a1a94a1f3a371d24104bd0ef6339844e85d30dacb2e42639d5a098c76942e789da3172131c3bd06d6098cb8a80ef05d21fe4b7b859f2a5253fc60e825104560e2c1a884ed1d1209240bc95a905ce40c4b778c7f19f10b9e17391ac85d33a9c1de82632e2a307437182e92dde5a941bb83530732235c91d8ac885d30e2c115825106d603bc27684c91f2640c41a891ad063a0b9e16b809d07e60c9417482e705d61f04890917f2412018431c81d1113e228449088f5126a479c21891fd0a0e154a371cea72e2a098c37196ef18ff0d4c91a46e3877a0dacb2e810f183a0e2c11582632e2a03bc371831d1eea403489a8351002a038c0358dbb05451b8e0779715077a30741b5965d01a211941c5822b04a23a9c16b972d1dfe0d44937829d053e04a49678011004e012c80d824f1fe20ea436d86c90322183c3bd85f9208a189c0ee8ffb201a0ba41758fe9208e018439d81d111364a4c95e893d28a64c5c37183f3155652648214c1dae2a098c14643bd84c6063216cc0bb10da56c2131c2631d4e5c540c396f710020d8460e827f074a0e0474583bd236a1974b178d6b05b258fc72743bd98fe585437591b9077a4c74309881098ff403404e844518bb3a248d642d998fe35ac1ac82d884c7061cb8a8262987b07bc815499186f6264260ec36104fe56cc74580ef000a31a462e83a5100e3f4cb7696150dd606fc86d94d32199201eb0f8ddf219a413c40380bb183a06fc61e4c5d86c21fe41bf83152d7a56cc745808718d203bc0028fd3013a377c827972f18ba135486a8443088a1fbc86c84392b554366008804321a211c486c86c70db2569ab97c0bb1ce931a608c8c6884c73a2c1d28262ae5b4f7401f801502515cae1318e8aae2b07acb8a572986a60ab2b8acead2e2a3a9cb93c3770736235491c94caae4b050c9f1572382f609eab90c35729795c7e1ab880aae3b1e5c27b8530ae371e5c3d094f2a643192c99057178df6221a28fc5e70a3d5c5674581871c5950e693e9438adef0db4ad956d9abd252b2461d66111860b8aabbc36d2aed5af6937836d16815a661b68350ad27187436f46558caa1c82b48c0ad08c54e561c787fb24de4e5494a5669803600540724df386ba37cab19c70d2c19584e0228122aaaf0a7c182548d86ee5bdaa3ed031268743cc0a49120a50b1ff41508350a4cf006c00680d2a2a3006c0694fc986a653da4c8c5ab13213dce1aa969e9daf1a2c95c4ecda82652b2745c18d050a3392443c457097a12ca16ccecd1d165a4405d84d51102221c91c886f05b203ccb6c8ebc9da703bc6d34ecf81ca061208dc1370235382e368880e81ff0eac07f4dbd899212b2438c871073532062cd8c809b7749fc13d4d118b2211da641c3631025320636b876b101d31f61c496bc985b19042fc497d8012039245cc3871f9103fe03280ff29110ceeb63888486674544735411b86f61e449a194a0822b045408d884086630cc4130426384fe098a132c2652895098e19d80ef0512098c6df8c811d9e5a9408c83332bde4c04a428ed31d7e1dfc32e854902b221fc4be87ce866703bc6df81192d4a35b47678ed70dd61c3c06d8d1084c70cec0778333117230b463e8c832bde521463f87a904c5320e63e8f73190522e619d80ef0b2622e4af79301290a1ea46dd8dbd04c658bc08c900d1cc644d26deccf91d9a3aec08c94ad0a9252326ddcdbb1b7a36c4043865d0a9240348da9363236122e619980ef1172164ca5683331c16221c437808701b659a289ad00d27ba437a768c1192849382e7688cf902321c3c06d86fb1a2342b486d9135201122e66dd8f731b810cce0778e0b1a21098e3ac865d237622e48da425f84c60ccc12f51519116263c9344f518e9e1faa19dc33b031908a643182289dfb555c933433b87460cea735c5932959383639593049be754cc93d95088677339419d818c9afb0deca65433b84fe0cea605c04f22a10cee19d96a51cd50cee6f9833b01de302c6be87591c1606fc8bc8e4f2a2a078c32187e92c5d382e60e96150232403486f93dd007e00540914d7d81de3bf46884c0ba3760cee19d818c9173184c3ba48b186ae2226b198392867709fc3a780ef07020a246be82230676328464c8cfd1962302c1ad829106f21fcc0ad811911710cee7059699260a1b8419d969322f10cee07788890fe603bc7068379037e0974458923b250a0d6c7a8833aa50b49446164e0d9a224a1460e4e0b81de51f46df8d6d1902382c76b8ecf06b238340ad87f52e2951f6077971711123bf677e950d2c2535f6077947d0e9e03bc6be8ca119fa32c49428c0a9afb03bc6be8dbf19025a4c08c8f53219a56a41a84d7d8e9e03bcb8b8efd111335f461e92510b26263444494aca8fb54340f08075030a00542be947cae33003400a8094ae2f344460e8d25250b0464148859325095c56375833aa9db))) (q (ReplayFast.packedGroup 6 0x9248384ac58c764cda4c4c7db232a1f648d8863f07e65b82475c21d229920768e783f723cd071e3ec87db2362071c30a87db2f251e76319893a8af35e440e34395807606aa0e3c6810cfe331c0e386810cfe1f6c6b592f4838f5e6430a86110c2e17ec3ed89890fa61f6c33f86170c2218542bc97991c320d5c2fd877f0f3a071c8ca91bb236e450c1bb83a90eaa1ad43558191072a514c46a88e3247224ec372881c8f3b46548db91430d6a564a0e3cac52f3218fc3e987db0cfe185c30886150d0217ec8ca91bb236e450c1d487550d6a1aac0c8945311c624ec4759179038e365427e879c91d723ac9f29515215e468c13784ab237136560f6863b201a095c8d14ac58cfe1e7c730877f0fa61f6c2fd867f0c2e184430a97990af25e7c70c87a50f3e36541ab83772f422b145638395232a46ec8db914311aa1d5435a86ab2472514c40e88e30dca24eabd0c67f0af238643bf979c9b2b3654bce8d8eaf3f0a942fd8989a32a46dc8a186b5007626223cec79d0f4a1e7c734479d9bba1e746f0579d86ee16aca8bd5172d115e6e03593eeaf335e4433f86791cb55e564418132af231f643ed86150cfe465431f91b12dc30fdc208900d287a468ab67c4ef23f94bd65ec80872dc115e697a97910c2a19e433f87db0fb25b3c72d8be901165e6226cc5790ba5132e26c8bd509962f7a26cc4d909a63942b67c6810cfe027297ac63f0fb6177433c867f0c2a1a04bc8979b013a5e5497a979d2eb6137427791aca5eb09fc97a870d2d9e2e6492d8bdaaf3b05cc5e944d789ae13745e7579b8fb61f648d8579183165e42bccd79320714bd697a979784fe1c32bcac09d2f2740342089194af231f643ed867f0cf21a048d8976902e62e2a9c4c5952712174abc7c36310215e362cc8178ac770d940d6963aabff0d941a595feaf170a4408d574b8b4e0d5cba552f986ae4be4ae157538eda5d4abc4c4c50dd248b4bc3c71f2f0b258c49957838b1a2ddabc0c54f0b895dfe1b188149d5b3ab446e577d872244d2bbdc64107d15de697b94f6a8631b14a18577786a60e5a2a0c5a30a821702bbac0710d995dce1be95baadaf0dbcb6b4e09862638220b4c59102d14f2602c93c89ad70db46b555f1846657c2ab2c0372ac9554e1ac95529133019444c509f80de427a455c35711554a962c592a4aee3153470c576f86f6346aa09c35528255db63d28530a99f169ca6785c0aebf148cbaf576b86ee0dd41b98d28aed3153466357118766066cb885767ae5a4604bb2d013081640cabb1c58b0b1a282aa09d41302d95cce30a9732aec3187c1e9575f80ee0fbabaec64f0bf144de2499136aeb715345e85759860214c28bec1f303da45f2baac76f2ea95d5e92183ccaeab06e4312572fae5a404cb979032aea70da440b54cfa99e24b2ba8c5a729e15d3e1a2833d05995d362d3974b86ee4beaba4c5c52e8f4bdc1cd5745820e0492ba1c59f102d5d0622683b1078a17e2b9fd46f08995cf61bb92e6a09301c48244bd78a9a153c5eb573b8112055ab9cc41323915cdea33824109315cd6682854b19a55cce02483d0ae630d540b6572dae5a47441fd91e8ae5f0fe480f572d880e104c8e0572b8b123872b8bc5891a8d5c562c58b18ad130d5ca7b4efd86ce59bcb448efcae23193c3605049aa1a41249e656ef8b122f72b76d2c1079620e430f82d0add7184c30b82ccad8318541e856bd8b1638cab55c37726055a962a18e2aad370ddc836567d8a863a8ab3ac58d0b123162921c04f248559762c48adeac7f0da4aa28816ab77169cadd563799c23374aa18cacac5f0a641a6829b1441588e1b39689059e0b340cc966eac2b167424a5611ae22034aad9c58b0b1a162463155ab8b1616245f14bf18a9e2fc2a70c365059d530e1b29636a8bb162c2c68c6ea30347848fb84072051456e30d83caa26f186cb115133868a0cf41694ff780da4a8a15dc2bb2c213fce3fd829728b93fae8da8feb03de07cc7f94feb9fd607c48994feda2b63fb40f781f31fed3fb67f681f1226d456e8ad903303da4602a52c54f0a9a333a96cc61f0ee5490e1b28049009a58ea920c34b06820b4a89ac5bb0319436e0378071248543662c585891c4d2b9e1b3926f15ce0d42866c9050b8543162f385db0ee542ae0df916ea0db0d5ca70504f8a9e38c27e9c37929853f362c585891cf53bf60bc80250ae60432769d6c12ce93ab648285c49d4f150c2a78ea09d17153c3e74e89acfa0e6a71fc5430a9e38ea67cd0ab2006039c836497b8f9a25ec2e24c5d86ee201e91994c884c7098c0c247bd8c421dd2175ceab0eb2369a173c6210ef5098e17d835083f70c6cb5541d5871e1fec1b796ea82e7098c1c785b9260a52143de87fb1c7e05cc146822b04ea0dac1a8818501de0bea0d7c38f2bde54940a341738f7a098c1c7836b04fa4c14a4280ef02e633e40b2958918ba5a020b9c7bd04c60e3c1b5827d260a52140b982eb100d05ce13187fb0f7a5214982838f04fa03bc1b58cf902ca1914173907103aa07ec10781af046a0c0c806829d01da46b427681732cb9075613e81d506060d2c96c41d584fa07547e642e78f7a03441734cf986d633e262ed66918b933e640382fb85f633e2727c3731df938fe0c387bc9b774e340dd861d102125f601e933e9057002c4be4807ad0256223dec18d074a) (q (ReplayFast.packedGroup 6 0x129e0cc87fd0ffe17e43c08fa70ff634a41d586370f02256ca19893d0e2e129c5a98559159d24f61218fac80071e0430e80031f5a1c5c7d340038f0218844ad861d0bf618dc69480031f46198c4a39319126a12ac79f817b1e35000e3c0862112b617ec31b83ab1a525eb434d80031ef63e04331873b1292251c49e9319032624d42558f551e723c5c136967680071e044d1862112b634a40018eaf0ab2396a4adcfa70dfb1f0c7db40038c4217ec4d187811a525eb47d3869b0c6e0eac3fd8663128e4c644ad89350956000c49d873b1e863c7c0378a250f1239c437e8d030886094477c81e5145707c47af4a259cca55c42218ef8800718dc33189492526000c5a68acd2b22156c23284ec934718dc3bf878107aa0eac69497ad0afa16047ca8f790a6218044d1861d0c423e5c7cd87170d361cec3e186631292251c49e931903262d3449a8f590fda51e479d49a38c0234a43ff87fd0ff606642fc84a704863e5a253c7170d36268c5ae8b290f061e242534781afb61104a0e861707565eb43fc82430e6a289498e868f2b82189c31f8a2b1e5e5ed434d8f992f861e047c18fb51f3a3d84ae981931d5e3ac4b6888e2af87181c3028f808f031a6c2be83d50b0218fc29886270ff63e841d5850327823b0c7638b2511ea1e0449157b58b0215f41ea85311f563e5cbeb92249f335f6c2208617283a090cbd68735263a1a3c31f8a2b2f6a1fe43fd86e91cfa1ad475c4f2f8ffa1fe43b94a2b9a525eb47bf8f991f523ec40178607278223c4949937f02ba3ebca3a8f2e944b5ed439a82432fb6507430b97ad0ffe1ff43fc81990ce617e451297dd0dd25f0cbef8a2b010e286a515c7f90d6a021c51557df93ae1ad44de57c38ffe1fecbe157dd8ff62c82512c9cf010e28929d5cf8927563edabedc7352f6a13aabecc6ed0df639c2a0ed7ad283a3bfabebc7c50a063a82a40c63d29015ed62c1857704865616120849c9a535ed469483f328ce5612beac7e50ac95f4e2c18577092e093424a57b587e65eb404e40ff832603fa9fbc5830aee090c120849aa5471f043fe87fb1ef24a8cbda8f82a5471f043e18f652f563e02777c69b0e2e1aea694cd2907e6519c7c44d2987661ffc1a785830ffa15f41a485770ff60d340cc83a92f9218042098eef2eba4c842fc86270c8e4a8c029807700e601b41f38ee3061a09ec76f8ee71df63bdc16d82590326348c69481d10dde1e249fb52a3af92104c1f98eff2f5a4a8a777d7c90816103c20983f32f5a5f447fb8eeeafa3188430e85db0c020ea41a4834d05aa4bf4029807700f201b47718ee71de23bd477c8edf0c5e5f1477b869b04b25f3c77d97b906065e62be7c1930e760b6c2ec97cd91460742be5d7ad01355f267d397c78332185c61657c58ffe1fec323872d0e115e663fe87fb0c965e62be1c7091f5103f601780fcaebb1ffc3fe83b32eb95f062c5974aaf7f1abc001893caf7b1ff43fd864d0f695eee0259468af731ff43fd87dd2f695ede1fc8f4aaf571ff43fc97aaaf6b192c29087b4af671f2498557b19f021f247bc4f8d8c02104c9d94f8b9f161f0c7c647bd8ffa1fe416187e30f795ebe3fe87f905cf0b0c17357ad841a3dd2bd5c2c30f795ea63fe87fb0f6a1edc27e82d727155e9e3c18fb8a7174e2c56257a58a4a1ed2616c7ff0ffa0ecc61657a3805203b404757a19a8a1ba46a0555f805217f4aaf579f88e20efabccc5210f7d5e4e2fe87170cc95e463748fb2ab0b3e44a7dcf8907f63bfaa44c5232915514e2ac8530a86718042ff8f80a843519c270946ea29b01948a6533780860f3297cc4d10d6a4a9297ac2b5290d49763178668a29b18bca105147ab864bdcb3050af86ee162c97c4d958dd64b9a4c4c3690b2e53ea474c3831059214601b860d035520761b2925d2d021c32108c211103a409a102c20523ce471c20491ec903b471c20891ec8423084481c83fb23ad08461fb84052035081610291d707ea47f2102c3d507fa20720afc5790fb618fc3ec91b102be0814108900d228e468c1fe933684230fcc20291a327ea0842102c7db02be081480682ff887e4e3a102c7d90fb646c4108815f0fb608148d1842527e908163ed820505fe45e2102c20506010bfe0af87db0c7e0bfc4298851257a4924474907112e246b425284a3215e46e403790c691d3057c3ed863f11d207aca1992f5235923a6a44825102f642bc25284ab235a46e421b93af2b0a46dc0d3914285ff4bd48d6914d12e250cc83881eb00a9057e3ed87d923623654806815f0423053488b415f8fb60bfc8d691950fb236544c4857902be0fc4225415f8c7e4fd48d1815f0d221cac25191b882bf07ac108815e85ff1f6c8ca89890af218fc39a82ff0d2256140f5815f82be450a17fc7db232a1f648d887d32376365480695d311c64c644c485790f8210ac34591a305fe2b148bc814d0602445a17fd00d2ba623a44b5860b1eea18fc27e8505222e0c048bc945322865e4402581bb054a0b1c15a82350ec20d4439c82ff071e1efabc8d00d2dc3053c86f545383da057a6cac9890fa61f6c3ec91b1232a46ec2bc863f1b2a4cde8d688eb888a23aa6cacd9509fa095c8d18505222e095c8d192f5894a45360bd90ae9b2b087430583ed234636541dd88e326322b148bc830100d6445c9ee814b21bd3656234846b236e) (ReplayFast.packedGroup 6 0x3e241908a2505ca000c3fd88f504ea1c3a47ac4a51e31000e17280032fa60f5469497ad11ea394422680412ce223d412084a512d23c0247ac2e500065f4c49a871d1f590b965a68a2505ca1ffc3fd8acd1f4e129473882411e0607c476e88f51e0939c61208f00969b1c547d389698ff61ffc5128acd1f1212949be9293129225a2566c26f1457192438949699eea3e24300862d1a523c8c47a8968944b128c7d949358ffe1fe4b4948f580822572172cf8905ca1ef60018f928f0300d4bcf42e585ca0c86234846b0641129e1208f0e864309041218f0e85cf4f5478742e580065f4cbd68cd482bb1a14b1640039a525eb4001815d094e18b4172947506021f0417393c92616505c4a38ee12632010431687bc85cf0b9400197ad28ea3ca4173814b1e710b9e17280032f5a51d47949163029e3baa172c4a70c5a0574001853d0f020f54694943305ca5ec433489472632017c79c853d1a525eb47958cc685cb000c29e84a70c5a05743c083d51a525eb41738cc7089e01041728321128a1f244a3941726321ef602f94351e490c863168f310782238c98c88f485cf000c29e815d0f020f5469497ad198e113c738853d07aa15f42c0853319c6141479b415d8f023e9c0ae80030a7a0f543fe857d0ff6160417387c10f921f1c1808ef91f6a07c44c38f5e8603188479742e78c5a05740018d292f5a0b9c77581f11eaa0c841218f7f1efa510c4a393192782017c7c183011e710b9e3c080030a7a0f540ae844f0ffa1fe43de82e70486000c29e862d0f020f540ae844f1a521fec49a8fab1dea07c4ad18e611eba0c843748fa8926b000c29e878102ba0f54227862d126a28945158ef8944b34a42c185770ff2397c51286b52b0a3932512d5a31dfd24d600183211dfe34a449a8faf28862524949955f09563c44a318f1e926b18b4ad187150e2e3b547d947bd84863db469485830aee090424e8f0508e239320aec15d013e3dd20aec0030f0205747b582e51e5a39c40a58f3c82bb000c0208d292f5a18b4a1987bd1f02057447ac05f286a3d0a0aecd2911e24a4c0ae8f311ee20b96bd682e48f7b24d456687bd11ea34a4316800300be23c494997ad05ca2d3247ac0031a5218b402f88f5129e16041ea857d0a7a04b429987c90ffa0d243fd834d06061efc3228f6f288628923decacd00061f24a1980412f5a1ef4a1a8f368f7b18b402080031a525eb43ff87fb1dc639c43de82e51e4a0f0494989490cc6510c38a92831e8139c602097ad28692b3673880030f022b32771d4351e712b363e488650afa0f5429e85810a6201a47a28503159939c62be83d5000614f42c085310f921e042828acd8fce3a8249ac06b10cb0104bd680948f7b090c79f43218e5a3b52001cf751f421ef47db80031f723e843c08d290fba219449a8acd06423cb2566cf7b0c162d4c7ad80650c76064c1d587f90ff63d2c471924926322b34562864509fa3e943dc82d703a21bec3798eb72da23ae249ac7dd16a624d47b14b538ffa1fec32682f50f6d24d638a81bd0f7a50cc31687dd1a525eb43fd83211dc62b1427e87b905ae39c49d381f1126a2d4cbdb9293129225a4221856096a7453c7754935a29e3b82432cfa10fba1e0469487ff0ffa1fec19089350c5a3c343da87b709fa149416b82f510ca01945a98ac50e1623dc12897cc90cb3d547938f351e96018c4324f0d8c9a3d8c322864d1f421ef469487810fba0c8449a87fb16a60b5c3dc84fd1dc62b125a9cfa10f7a39c45a94ee39dc623c2738cee311352d4e0328fa10f7a50cc3168d2903a239c45a989491dc74a4c5a64e718dda3eca5a9c7fb12d2110cbec8fb2926b1fec7bd8f2d1e96238c9249319159a189c32686451eb63e940328ac509fa24d43dc4acd8ffa1fec3da87b709fa0bd45628f5a86431f743c08d292f5a1ff43fd89a3058217ec2ed861d06421ed417a84fd229e2b347bd8ef31f463d6c0178ac511e24a4c12083bf08e23c32566ceff1ec607c4bd449699ce2199a49ac2d703a21bec1ddc6ed1d650b9602082c12e3204a2001c78107aa000c38a8f7507760b947ca8f1b089d0b961dd8f7500061c5431b87811a521ef42218f8905ca3bcc77c86010f86198c4a4894725264c64bdb89351dc25eec77142e580063e243c08fa70c6e34a430082e512d10eee7ba80031f420eec7c449698e2a34a456686628777129c30087151e765eb45a987bd0c6e0eac69483bb13463d8477c8ee10f863c547a543bb8c0234a4bd685db0c3a51e41dd8ef91f563d7c9d992892b010eee300873b0f86198c4a4929312d23e34a0583bb0ebe5efc77a4f61998e021c5e84f3b8afa1dfc2c083d50a76516a795d163089d3c6e0208f790c0218dc694809f1f361f0c3318949128e4a4c98c97b7126a3caca348f3a9dab1ffc3fd826f2c012d4e02084430615000e00187811f4e3e847d98f89159a090c7d687fb24fa180469497ad16a6090478984712b22238c9499319129224d49ac8f471e363d8476a8f629ec307c4a1a8efe9e371ffc3fe801100824cbc738ceff1ccb07c47b14b53806a09047894acd959a256a001c4a700061c5c49e40038006176c2538fa1159a18dc3c08d292f5a256ca19866312923dd494989a3169b3edc7c497b71e65268e0259456894f1e047d340039346000c2538acd8f7a3dd2512c2431ed9))))) (q (q (q (ReplayFast.packedGroup 6 0x17442e485cd1f26498a39ec5b324c51b9e0088161003e2b0c60380d3168a2b7c4e186e70176139c83e46e7938637cc58546558766006400883b109ce112c224868901290f7614b830f29890e9e1d983b72af104565a28593073a3bac56f8ee1168a2b0c1d383b5076224b44978933127222bc94d8883247621bc4b181332b6e4944abf810f01621e043a7860b0d52238c4768499093a268427185771616270c35580b30b4a195408a87550e7a298cb1d8a1d07ba036c376825f01ea07c439043dd86ba056c3f98a3d106a09fc92f88d1153a0dcc53e41158c1620fc49d81150dce03641ee84b48cab2c2c4d083a70ea224ec37386549dd73b84775892f1ddb220c91d95b708e255fa775cb450b260e7223ac0bb08e93b8e05d89c29dc30ec45a28b8b02c251848ca4b8b9dc2173c5c54ee18762473a728c10f0265301e2708c06968b2b0c7288b451609394625c8e510b263b8c4978ee09dd3131c4de4ee3898e12dc1d888832b6e02c491d957f0d5212644de4ee18a7a3b7e2d285c09ca339445a2c01102c2007c25b8c0701a60ec44e18adf01762d1483a4e519ca22c1276ec68b0129301e2ca8c069ca312dc1d885a51ca224bc441923b1ce256dcabf80b10d52126456f4b2f8a9e150c5974ed58a9e2c42738c35d1ccb220c91d96e52b6d39462c985c11a5312dc1d883b30892153c5888685245a2c2a5a2c46b08d22d12670d27b2afd33163a7810f2c39320e3fd85b124c5301e1da83b12a96125c35480b116892e2e1d88f890b96498a5a6c3b30762105c20291be959b00f4b2a4a258c8a1c9c9d8496f888a1cd434a49698232301a49ec2012769223e02c802d111d24d6301866691eb010c9bc47818c0e1e02479c03b28150c062cb8c828007000c18048a981de2e2a432c7a10a611ef62828f4680075eb40018f750c46268ca10946f05d2518235cc35d115255fa253c43f01390c0600193f728dd0b9e2638b8c81fb39947d340a99f66128c7c840039a525eb40cc80a9096e000c03e87bd2f8e0b9c18093c50c9e4f9403c975d05ae1884983826d248a4a9c22984fd0a42129c07e8f7f09523c5a07ec0fd11c64a4c4b789490d723ebc2548f1e8d731ae42548fb10c56510235ccf1d1e421f0ca2144a79f4a12a478c43018f7a5f1c7d382e7000602a4694871d06023d5431781f100ae56044a39249280e129c23782411e0d129e16b87bd2f8e000c03e80a9096e5f4c69497ad0ff6331467084530a7a5e649518f8319ba1e442ac8cd6860334a400182e701521c7407e9293129256047b142e7848602a41738f7d08d6129a173c9350f7a5f1c4798003005e01f43de97c7015212dc17384532fa65eb43fd86012626238c949924912920c0467082430c020c043de80031a521ae47ae862f00ae4974a0382d70f0a5e6491246b98c020c043de8d2903325d743108fab2b424894bdc8f6c86031ef400180a91a525eb40f882431eda3d74bd797b900f24c1c7d592251f5218ac3e1871b0cc50b9e3de97c7000602a425b97d31a525eb466282431f4607c49228f5c8007000c17397c71f210b9e3de86b9127a0b9c1218ef485cf01b412182e71e1e5eb49ea42e785ce25a443282430ffe3ea432383010c0202a425b97d30ff611ac9be9293129251240cc87fd0ffe0ecc32385f90c423eac0368d290cc618bc47a8f5c92d30ecc3ff87fd03323df47bf861d0c8e17e2173c2e7126b090c7be42e79a5218a4054871b0c022194180866312924a4c9be806d2f5a090c1734301876602a425b97d30ffa06643e0830112d21f243e38fab1f6a24d432594f292d30ecc3ff85830afa15dc0cc8f971f3618743e193211f39219603680412f5a219249ec6b911e7090c7d146b9af5a1ae402088f291eb0664bae86212f5a4f9432792a711ea3da43e494451cf123d6bd6857d0b024a44abe48658862026a35cc6b9076602a469497ad0ffe1ff40cc8ef31dee3bac32385f90c423be443288f50e3a17f49be92931292198c3178ee700f24c1a432c7c30f923bec77897b91dd11ae60548d292f5a1a6c38c88651de63bac2fe862908d2090476e937d11c6239c949895712921ae484d84a91dbe24f4773826d278924f677583a9032624ec77487512f5e3be2432c06d10c902a63de97c90f7a02a47c986fdaf8a3eca054cf93127a2b340548a251dfe1bf4949893d0bfa34a47b2878104823c1237ec6290e2e17f469481991292198cac08f532eba18847b887c9248a10a47b440a9959a2894314893d0e2e17f469486fd1292251c949924912d202a4775878111eb090476e40a9a52624f42fe8d29015245547aa878104823c0a054c93d25265ebc69488f50bfa3d7c0548251093d02a67c08f1f0f0201cc0548f1091eb4a4c3a793aa8dfb24f42fe8d290cc61f04bd583b3127a34a43ff85830afa15dc0cc86fd169a1f247dc93212f722d4c7ac958111ea4a8a5a6cef91f6a56045a98f5e8dfb1f04bd586fc959b2894314893d0e2e17f40018d291eee3bb47b38acd25262524ac086631eae1f045a997ab1f152b36694878104823c22512c0031f220104036842d2f9525a6bd6857d0b02193c9f2807925220bd495892a7085214d247acef108525f423dec0031f21175e9bf92892f650c863008f4b107e4a4c2eb905e85cb01ac04a40038f7a1ffc3fd8a25000618f439587088007) (ReplayFast.packedGroup 6 0x29f6102883514f93c9613f818c89af5bdc26b4f1b8b9a3c6a771d7870b892b7e1d983b1239e479c1fc9200955f54bca964a8f864e5422102c12b040a29f60c685ef0bd25e5a4fdc5a71641278e5b48099142108162f785e90e1204ac3fd82050bef13b42dc8f24840b04ac58285e90bc20ecc1d8917100463cb422584490d1e087c5c591ac80472c442dd802300320e3c78d85f72bde54940d78187040a166c276801f0022034c4fa8b0b155e2bfc4f1813714f9278e82d8ee315bd0816588838f1e36161c2fb95ef0b724bc4a928023003206bc474877f030e061406a89e301322a3c59a820501aa1b8479e49e38dc228144fd89e3098a3cf62d18543026e3bae2df8eddac8e24b22fbca9d0bee3cc42dd818d16220e9c2dc87fb0b763c942768ac3165317a41d9801900220ec4b1089ad9dba112a2fbc023003217dc7568f1b0b0e3cc429e8edf125e48ec499886f226a16ec2ae81af0ff616e47928f03071e2c442dd83b30762061406a8aaf09da113403e80f5137a275c4d69508955f13447754a8786ae54222fbc38f2a4a57bc5888b29155e2a1c58885430b463c6c2c385f70b8224e446f96611df20d545ac96d714093cee1ab93029e730d4cb304f358b1a3ca2797c54326053c865888b8b898a2e2a4d6c35506ae0d4c4d389d72d7626b2528c4ed23f927864f0809914a1135e04c89d68997132c26884d69d9f101c8084ead8fb25212588cecf0bee3cd4b6b8f351e423cbc1c887031622153c7568b189e6f53f41cb4f1d86da4a52569c4b70b0e2b4c78e4f35aefa3cba798c38f2a493cbe1448a9c9d9f008c00c801f0b721c0c1c781af1d9d3cb61d38ac29e57036c4434f298b7e3c9e94795529e4b16749314f218b3a3c6a774c4b91dd13c7e08c81549e3b16342c489ee9e371fecb034f198da253fa78bc73509dd3c561b686d310213c461b694b89e1f166c5694f0d8efe4f32403c377100d3c261b781789df70d7c77d4f078b365bca167c76d06d20b3a782c29707125992403c353100d3c0e3fc859f24c53c06932816a9d5b2b7c4e18a3d153a134c75692cc9df70a5c18782ce9df30d5cb304ef786fe0c0a778c31b035a0b42776d28f0b893bae26e89bc9dc319747454e71aef2570a704cb19013227d2670c3572d55320e1bb95ba980f1cb49824b8b898e273a5a6c3891c1126e626985c281e304b40a4818501aa03c232ad2e50b7904ae4dc865502552b5ea6a8a0a95a70ed41d89522937304ac4dc873515a51cf62cb87f90e7904ae0958ce10256165ca084acf86aa48d2468c5970dcf16c42e9412b825623444f583a713ae1b9c4d348d1825627ac1d38acf11a216c42e985950bde178436f8b1915ae1b9c4f74ad789924d1a468c7fb11a127ae2cc8c8292c35aa44b0412b959e27ac1d38ad70bde17a43848b4d15e62da425d812a969b2b5c37385ef0bd21c240c48e7114212b3e1d38b8a93d70e9c56b83b50762165424b80d113d62b3c5ac8c07140927ae1d38ad70bde0ec42ca83b5092e03442f4870913d62d345b48c0714212d367388c07169a275a738c9a7169b13240954ad78bde17a438485e1169a1b7c2708acf15ae1ba47d988d0969b23442f785e90e122d342708acf2f222b5a5a6c5ef0bd21c245a68b8b96b21b9c0c48a04969b5e445b48af90d6a3eb24dcc3b1076626e42248b4d171623443fc85cf1906062c0c489e7140a2844b7f8a0a97170ec41d989b908922e2c670c7f911a12e2e1d883b313721124270844f003e0584ac1809915e6275c05d8f1311a126e61d383b30032004456984b711a22e2c7c88fa11f4e025c4dc8eff010e4f22569c3a72822165c2cc89eb95a602644f54b4d87660ec42738448968b1dec3f84a1b8b5e14ca1d3c3a71435298e01180110251296eb968405083610448e14a2387ee100c80a4a1b87620ecc10849a1881e4082468c3b5076e23421e1c3b3076e5db2102cb5909ba275a08ac5952a95026608a809907860ecc1da83b7040a20d42e485cd07ea3e442c24205840a0f0c1d98fa107ee3e42102c3b3076a0ec41db820511a3173c2e5858487870ecc1d88b8b096e08141d885c90b9a3e249314099822a0ecc1d88099078614f410243c3822a0ecc46883c3081a0fd41d390268787234404c89a107862c12305c413279d0f0e0f583b10b8a24bc441923b1dda04ccadb92512afe00c4058860b0d5212641e188ed1086069c8ac8e6b035a296a468c0990762473c1d983b1238e04541f983b10802234480d49a1822a0fcc00c80110136026408a89a11435287620483f72039286e81883b314360fd48134a1b8762406a4d0c099022a0ecc1d88a1d134224bc50d85c5081a10048e34a1b88222d324d0c1150762220c91d89a12b6e55fc05886a90932023450d4a1d822a023451149a1876239c477691ce8a973384099453f852e0d94a7543a787e6234204ccb05096e0e9c4978883247604ccadb92512afe043c058874f0d52026450e963b0a7d026625b89a1074e24bc44195b7247655fc09983b124a2270c302803108ca04541f985e90bc20ecc00c801103d6022c04c901b204e0f0c1fc88e7207a255c34894810e2a4f2c821453faaa6298a1d3c1150b2617142e1853d0a9614fc2d085a716222bfc1d38b20934304541f984e891a300640088096907f06540cb885a822b04543738b04906b)) (q (ReplayFast.packedGroup 6 0x16047a38535061a141c16d8e0102961cf43f343ef8a7a20d47dc80031e9e15f42c089691f4e180c1f7956b128e49244e18f470a6a4dd49798f62938720d44b483ef1eea25c477f89ad25b63d8a4d6c0031e9e3ee47d386032ad6252495e802d03520a944a392490c5614f47ba8057029e501c79982d728b201349af87e7030e0c7a4b8c07727d90fbe41a8fb912d23e9c3e3862b0a7a3dd42be85810836105477f8f9300da50ecab482d507de3ecc7d68f230a6a5e4c95789471ec6492412c805d039925a63ff87fd0c2a4ce495848358c9620d4a1e8efe906b4fd47a38f752f7205347d0473da8b23cca2f9c7fd06921fec1a68305060618fcbd245e18ffa1fec5a545a18022066c3ff87fd08060fdc7d38f890c8618542fc449580063d3c1fe840307ee3e4c7d38f8912e255a478981a71f59123632287fd0ff649e43df84fd07be100c0af8fa687873dd400881eb00063d3c3ff87fd0afa160404e8eff03e607b47d38f6325aa066c96f86432b1a3c8c7a385f90c2a3e241e182ed0e6a3e840ae84111f7214d42838e5687873e247d685830aee3e4c24a80eb081a11a45e743b780060d3c1a1824e873b131c1ce43b389ba4bea1d8c3832de90e9e1a583410595057634a863f038e1a42095c969193d0456672854319c50266b528e2c8047008c04c907908d241ca04cc46f08e24722011d1f920fe11ac8e9401f86aa598200cc78329e1004600f83b300222c1409580190b3220d42e480a924c500660088b05025620d400c8011160a1cf425b84c9097a2af408a86d513d5006600889d7160900464ee89f50132270c00884b709ba0574585401196ba00442dd80990a7a0e9c76a8a9514c600641d8971500465d3459043b186ae0d4c536401986de0eda008c099074e270c76a802316422d741b380110b3e580c40b86a916161374a7c401196ba026476a802316420ddc2d38a950a7a0ecc00c801107622c64b8a835707861a2c04a844b096e4bea1e1c3b30762112425b974a876f167c7819603102e05e42db848d16510e9e04c83a71daa1d3c5ae809900461db458c8a9516425c542d396bf131a24144e743a78132150c1d38f030b6e2bfa1d3c3b70e9e0e9a1dbc0990bc217cc59787750b6e3c0a1d3c02316ba026429e83b3076e150c1d38a6d16d22cd41a985a706ee0e5c46a923929e21dfc9a243a780462d7404c853d0b165afc4c6898f120a237c77c83a70b42169c4f383c315250e9e04c853d074e0ecc00c80110762170c25b8ac3135a112204cc099153a27744e189fb141628f45024a0b962228448578a0b2e8e570c56985c493f734a457c8b59162227ea5accd2913863ba45ac4af99a523c0c2d097470b8217142c484b717162c447878af89a53270c85797472b86171458c965d096e13747878b0a96bb026454e4b5996ba28f626e974893f72da42c5974713f617024f0c58b1e7527762dd80992555273e29e8d290b8526f626e85c482bb057476a49ab8b6220a24d3c35529ed135e1c4882e8133007c04c84d713c6277226bc18b160a026426b89bd0b12278414489cf0b4e170c496923929d209fc4d544d78132061c26b89a68133007c04c89e38b724bc204cc09913c30a240c58b8b1609026659089e3030e0264b7b827f13c102661448a0501325bdc5ac49e393c60a2458549e384fe278c3758a3c93c70a240c5801f09da48124f0c18b160a1374bb189e315462782774c01f260929ce1bf8a729677169ca744af38a9e17ba56bc0b12a752a8e1be8d949373169c4dc4a958a7a3cb2539c30f279927be55581ed03e646224f3c5a70b462cea4dac0d52a7521168f39205095642da2f4c37d0df6036ca5443b5908a202a102c3ff0832403a00fc3b5160a06241da8b05003e081427286d50229007e00f82890409007e00f85e913de164c5518af28bd3007c2c785911546282a00fc011003e29cc54a89e701a626d405d83b5160a12f42f44abd93de02645794a7394e62af455189e2957b0ed45828f1b02552a8e1da873d160929ce1da8b05154629cc4ebc9a701321cf44eb4a73957a2b5c04c8a7295af0ddca094abd897a27ba551c3b5160a20d40954a73876a2c141028a7329aa2bca539c3b5160a081405d8ad68bd304ac2e8812b1e1617342e49262876b17a41da8a730b123bb454a4a73876a17a43708abd1dd23c842d3973d25ce170c54a8a73125a2a8c45c929b01aa221a790c9bd1e7a26d22f4c5e9050608120aec53d074e05745614eed9dd22af41da86e12cba5cf2774c3b51dd12b7e0948178957b081458883b515f212e41028b111e7e0ed456f8011003e2af483e80d302c23c8255ec2051622277479f8abd076a2be405d8eec9e7f081458883b515f212e42d2820516220ed457c85892e8e170a539c37706f629ca551c7f50dc224b449792392536208440d833506ee2a5455184572b5e12b279ec5892e793c8655e8eed830e2842704c37b25cd17be77695528bd3081458885ef0bd21c4a2fbc5a71e510ed610283b5076217dc56f87272c292b7e39682048bef5bdc7044205840a2c148b88f210bed29f68dd91b50f8646f2102d1711e36081250bc5a50b7d27ae502809916b117de53e8a1722e227ac3fd85f6942f45c453e89eb160a008c2f785e90bc20ecc00c801107621c34137827d22fe1a3c04a8adf2402113481881f1142d) (q (ReplayFast.packedGroup 6 0x3dd42be858100de026c3ed87e5015214c47d08349080a0fdc77f8f89043e010c185409b80de017c7d380371f223dd42be87fb0b02026c10481c71f4210141fe8eff1f26087ca0c93d10d2a3414b9a84e50a62151476041c7838e017c7d38f75006e3e4403782090c2a15f43fd858127fe3ee41798f470a76142c67b42099f120fd41fb8f9305da3e8204dc06f00be3e9c01b8f911eea15f42c082090c7e178404d82f70a66071c1f7420980de017c7d380371f223dd42be8581041214c429d81c7076e0bcea0f8eff08020bb47c942099f720bcc037805f1f4e00dc7c88f7505ea0d2410443efa98e0eda1a4cf471f720d241a684050b423bfc7b1830d043e0b6c65742f585e601bc02f8fa7006e3e447ba92df1ec60bd46798785274e226c95e85611f42101424a8efe876f4d94a7d42f580be3e9c01b8f911eea087c77f840504110bce02f8fa7006e3e4427e809b1f72140c104c5611f41026e3fe87fb0c7e1ed2037c05f1f4e00dc7c88f750ff601bc27e80a901363d8c10497bd19a65e9c667409b9eea017c7d3821b013502a63ed87e51f72140c7d0409b8022017c7d380a91f6618f403784fd006e3e440018f4f0ffe1ff43fd8a1519a617e42fd86151f12026c44d93a705ae1e443df8fb88153017c7d380370ff61b840e38cd301521ba47c987351999071e02f8fa704363dd2037c05f1f4e00dc7c88f7500de071c7d9863305e623dc45182f51ec601940e6821b0ff61bec66942f58afa160496f853b0a661f745a942f3958a0f7c7b1806325be3d1a0e3c01100de017c7d380371f223dd40018f4f0ffe1ff42be85810c7a086c50a936f0bf23edc2fd86151f1245a4799809b11e22b147b192df2f3614ec0e38b5281374a4c479406f80be3e9c7ba821b1991017e01b8f9107563dd40018f4f032215f43fd85810c060fbc7d0840305e63ecc02f8fb90a62140c3e38e691cce026c66483170dd21bbcb718ddc80bf3dd40018f4f00be07bc0f98f6311de3bfa02fc2f31f6600dc7c883ef1f42100c7ba87fb00be2d4c7b1806f0f720b5c17b87bd271501be01b8f9107de3e8420180031e9e3dd42be858109fa14cc56292ed076e00b477f405f880618b40018f4f0c061f043eb86691f6e25244a392bd2632559402f84ab1e663d1c791810305ee01bc44c81471ec613f447795711dfd0bce01b8f9107de3e84201862d1eea000c7a787fd0afa1fec2c0848d1ec61924179898705ea23bc3eb87bf1dfe3edc27e81f32ae24e0c4a2448d8806000c7a7860303de01942468fb92ad64e0c9d0448d80ca000c7a781ef080618b430186452f521f0492e81cf128e0b5c98c848c87df0fbc39e8efe87df3dd417987dd16a63d8c04d80371f2218b40018f4f005a101cbd486451f66128c7c983b7274a55c21dbc0031e9e0d0e1f588f085e7026c01b8f911eea15f42c08fb90e7a3bfc20382f31e8e14ec2858937199208047b142f3806e3e4439e8eff080e000c7a7802d1f72026c30182f31ec60edc9ac834305ae4e9c44d83eba57a24aa1dbc40700b2000c7a7802d0c5a251c4a792492632215c24f9571011e13f406d909f1e450d0e01b8f91080e000c7a7802d0c5a180c3fd83430f0e55c498d931686874e2c3c18de085e7000c7a78603006e3e447ba87fb05e60804203862d19a632ac3c88785270a55c204dcf7500063d3c0f983ee806f0f0c7ba83b71f420d0c01b8fa70c824db49c094c71e8e3ccc10f81491dfd00de1a18f7507d600dc7c984191dfe01b40218219013500de7ba83b71f420d0c0018f4f0c061bf47998037257a25244488957106a3ee4be28fb312d218ac0018f4f0c06194c3ff87f92aea256c33297930e2a45247d6496980063d3c3018465090e3bbc7d646fd80063d3c3018343076e3e842c1857728e2186c41c8fad08ca25a4789849b034e22444ab8eef0df925a61a1883907d612247c984191dfe01b49e943eb80063d3c3018343076e3e8441a8fb91eea160c2bb83eb12d23d1c4d680371e6651c430d883909364e649e981711dfe0014016947e935b223495e924912924dd4ad08f631f6e066c30f975c806f000c7a780370ffa1fe40d49565054a3edc3f1935692d30edc7d08343106a3ee47ba80031e9e5d7c29185db281251c47db8f332b424b0cab243eb8e7a3bfc1f58f471c360d0c1db8fa1106a3ee4a2c94711f6e176c41c95a105aa12244a78f2328ee3c4a1f5c3b707d63e821a1c3b71f4220d47dc8f751f120d0c4b482ed1f4e18ac0018f4f0c1e17442b287c10cd2252495e959692d33e4c39e8eff068625a478983431f1226b423482491f5926b600195931e9d25a67c98f890b0615dc05880ed08d6125c5e7473da73e3dd21a1cf891eea0d0c7d3841307df4e7c77f43439f120edc7d08f7506863bfc2068f930ba25f521a1c641076e3e847ba80031e9e0d0c1a6806d043e4fbc9b88f3305a656747db43b7906a3ee42be8349069a160429e83ef1f120edc7a385350a0e4bcc7b1830d05b6377420784111f4e095c77f43b787de20d47dc83b728aa3e9a1dbc0031e9e3e2401d8f750ffa1fe431587c7081e175ca0b930b1f6e3ccc4a482c5020642840228ac9076d0fbe41a83ef0c9e19047d3873d12d2106c77f897180864c524b4c83507de193c320873d1ec626b44b88efe8e7b3ee47d387c71ec614f42be8349069a) (ReplayFast.packedGroup 6 0x2c549348889131a0ddc1b98905163a29e42a08ef715f5048e4f8812314be1634667922b16a6220c1b9892f14f22a5456d8afa800f06fc0e2800682472c04010cb15024627c45448b15004226944f8412390f20086091830513e22c540d7800f0042049459b82bf145a3cc458e412393e2048c5448b14824727c4091877f14fe521458e4a7f96622c52091ca7f060a27c458a8123035e0d540078021024a2cdc3a782bf11123ee41b8926e966f06bc0cf819905a60cf4a9281af06262cda5b0c5ad29e12d7ea8785d294ff048c0d787d7001e008453f4b378b2606740cc8b3115220dcc515941306ca1aa44b94b3186ca28b2091c5e3001e00842fa8b310eea048c6678ddd21fd2cc60078021166229fe0928a7e9663178c2fa87729423164c1aa8399142241b2537c733049d26961b289a4860b0c144f88b1514de386c1b28a889657583413a8164951333cc667961c94ff067c0cc93ea94df0c141c785f5035e1fec2f185eb033e256a532c7130e6d28463a788d714220b42531d70b296229224d2c19f03321ed61668cc505950c1618281af0bd617d43da87bf062621e23dac305035e269418d8021002e1ed40a389f10336003c0cc836514c62a345988b6514521e4409b9105221207b4a148fe694c706bc58e8a2d86ee0d540cf81990b262224b2d8a14934b0c1443cc1af06ca2cba3dac19b062621e2182c9f106aa063c53f830506ee1ed44d28b5f165616ac4fd89a70d72222446a860524722084a78869b0f1a1e24b05487997160c223dac30506ee1ed45318b308f6b0c141bb8355033e06642c98a6d111228543a78759021e4fac53243058bea17ac3da8b65166e2d842c9819d03320c14441923b2b6e55fc47080b10d523cb4537430586aa066c0cf887911ae0e5c1b88305061a04b4199854902ae27645378087062228b253fc9f106aa067c0cc8a7f16ca2a445b08373003e222446b874f0eb2220c5378133021e4faa53fc377134e235491c8a892992529c53f4a89965652845444f3b8b625712799c5b12a3d3cb61b2824e9dcf07bc7734f2186ae57d44044f1ba51a1502787c58b2d7d3c2e2f185f506220c5c3ba4f098a9e550a781c5490f0e1f3277ed039224a052487c4ef7870e066c0cf814327e1382e2cd8e0a9ddf162c2e04eed8b4e2082774c7dd29093b562c58ecd91ba39a6482839c9ccf1f34a66839a9caf0d9cbc64e1b8ff60e3c93747cb8efe1f2a667cccf14bd285e2638a169c03167c7844de190421c642e14ddd962a33ce6798a5e9a53102c9d14cf38eb22c32672c38106c649ba669c55b2d1d333e08c89f09717066c00b8021033e5acc0a341af831606ba55fc19b033e3bda0d7ca5f035e2afc54c81891e622e2a655c8d7134d2e2e58a89f113f62c720d7c189035d2b4e3c89252835f2afc58a89f114be00840078123153227ec58e8593295a220c46b8017004257bca4281af15a63be453f401d802e007438180e495a704642f5801721be1f749538ad295b7066c0cf838702861e941864abf9716008400781290ab6005c52f8abf012e26fc044818913e22da408c8adb1f752e2e0c48b8a95b702ecb7b8ada971727c44df8021001e048c52f8b8b0232437a5f9c4e10ba52e2eb7b8b8b01762b6a5c5c00f002e50a45b4811920a23eec0a6904d0ff205f41b6926e96d35bdcb894b5d8b2e571427286d129c92d667ba926e96a70d647664b4b931e2cd646f9776965f003c010819f033252fa594c7f906de49ba549ca9307352c86272849886831afc590882f0ae215ec94a83410d4d2c8619e8347252a15d43534a058f5a281258cc4bb29812c4632093fa961712fc2628bd4960b444486a814920012bfe07a88730b85287652d9767143a2be6511900e95cf12e45f940d380260024069433b867604ca569d0c321f214148764233846650c2564c87301e92b0e2a185c08d3b1a744164abd89f204ec29a4011803600540084a9d8f5a1e9c1da4a958a8656fa549d2f70b8129b61bb8a63a992292e91889a6947f4acc006931494570d5ca6e4a1586aa3c044d34a11821e5e52505d65701ed28162da882893f70ddc4fac3530b263b324f5c5b10b2e20b434e882e849700b40f680572496501a11ec23d04960d424e3c173138d279e4098571105a49bc37e48e5806a502a42ac02f081a015c47240558146039c42a805493bb0db4abb8d6b252a1b1c1da469d8c8a4a5434e812693af1e7cae349cf823257a40b349c380e64ad24d6c55b0d0a1f9a4c9d2571df1261e30086290e2e11c49d149698f763fcc3da4817809244dc1e9861f102d02ae34f80ab08c50046008962292b70044a614935802258fa495c0111df923de0088ae691e70044b374139802204e2451c0112e352266008960891230044a7a48578022597a41ac01127211ef600895ac8f3b0044aef473d802257f237ec01127851b06008956e8bf30044a7945e58022569a2f0c0112835168600895508a8b0044aac449f8022551a24ac0110d811236008954487df0044a6843c38022264a1dbc0112679049e0088126876b00442fc4025802200921a4c3ab0f390c2e95885e508c50bd618992d085e718ec264909312690bb65258a33147e572452942098b16169c1da41c78ffe1fec51540a9a622030204dc04d2d8101be2c9941280bf5f64bd040378786017c7d380371f22)))) (q (q (ReplayFast.packedGroup 6 0x7f458a400f803a063c13f801d0716048c0cd800f002e284c010926f1c9e06747b1418f84fa0072010c0210b764b22091c0210b160e6c46e89051ebe48b44e5402183fa271c5ac801d04fa0bb40c7819f071606642f885eb0bc617d44d48835004206bc3ba8123156a2ac43ac916a831f007413e81fd16b2063a0cfc9c716b2007413e82ed03360c148bc801d04fa271c2f585e30336003c00b819f033250a44f7868f2de206ba182c01d071607bc5ac81fd003a09f417685eb0bc6003c00b89a90042279455a8305285246d44d281af0d1d0c162f885eb0bc6066c0cc89ef0d1e20d40d742ed83fa066c00780171c9e3d8c0c7819d83da3db20c7cf6b142500765ac82ed031e00740fe819d14e22a445468a31150a4b347b588d5150648e459d419d83fa007417685f10bd61c2c1d189c7060a06742a08a4f16ca496c5ab454195b6162c1ab955d20da0e643a788d5247215042d390af2ea2526cba688210a7a1dfc38c87eb169d150656d8357073223744828f5f13b10676176801d074607f44e3830515b60a3410d839b11aa235c91c923b0a820d5caae8f0f0d521d3c4cf8b5b2a122bd40ce818c933f0d5c2c585a7215e5d44a4d974d104214f43bf87190fce2d3a182c01d05da2ae41828aad136228cc1be858b14bd15065278b6516762d5a1d1c1fd003a0bb414685f10bd61c2c0c785f51ed629fc55c8305031227941d189a506362ac43db922685db0bb40fe818b1c360d941d1c1af133d0c160c781fd156a293c54682850a8206fc514419d81a20672176c2ed2592386a176c3a314d1063e0c783a31c360c120c7c2ed031e0632182c5f10bd6007438583a507420e8c55f854102f649bc7b88fb304b2277a176c187070e26a42f885eb003a0dac4f8870b05ae07f42f1819b001e005c0cf828d1ec63ecc18282ed02f60c3418193d928523c2c51b42ed91723dc412c82ec860b00dc1f98e4f03363d8c0f582d7033e1f0418b868b060605ec7d38f710c0601740e7418f803a07f40c78305074a0a34188899e946f3bfc7b18e4f1f4e3edc2ff862f049527c63fd838924dd267e7b58189156a2ac452a833313c90c160c781fd03163dac0c489e5156a2ac44d2833314a9063e0d78189060900760c782870512066c4cf89b11466284c4f88a71037e007406d90a693e30a244cf818f1c360dac4f2838f033e17ac2f187fb0bea256c52a81fd156a06344eb8333156126a61b5926e933f063c4cf836b1c35267e14481fd1491063e58e818f05122a620c7c1fd15b626a40c78f6b1682169c4cf89f106aa16344e9c4c725f5267e7b58b41133e2bbc2c497471371063e0fe8f6b0512063456d818f133f034436a819c831f5a2446b923b11aa48e41ab89a90e2a063c4e98a3715ca267c2c597511e1e3cfc51586310e76181437892372795274eb4488dd120a163c4dc8b00935307f44e996e913513dc6791926e96b30e945ac4f6d9dfe50a47ba4f6b831200827b4d7471ebd3d96269974c9ec31d648364ed59daa4b327afc58b07392d661d083a316b13d761b28ff29eb721ec46c839a9eb31ad44dfc58f06ee28aa0cec19d03320dac12741fd83fa26fa450d3e52eb10bf63c194c90a92228217cc2fd05f20d427abd31b07bd3d5603c943a9ea7188c4d14f4f8f320a7c1834f4b8fd6057c3f84f458b6657124bbc58b0eb225dc4704f4386de5d0a407c6130c22203a161c2c327193d060068009028d3cfe2d3948c857f0afcaa94f3d9e4e48b2412c379104908f6001823c8033169c00c4a23880a288a305c40b0c153cb600191529e0b00fca1a4abd8b6e2af2008c00d002125be1898f0490a308744b743958c1e0e52241c2a910a102ae24180aa9def1b24afb4ee580063b92727c0031e9d072e0c981ca9bbb0d14b294cf3a2b65d5a672c2432e6d333e1a98e4e916b000c45a4cc58b5258aa5c5c0032c491e76189879c84ab0de412a41e78006079a15dc00305752da61b69394968f16d454e882c95d30a7c3a6469d8d3a4bc2553c36f24da1b7406882e928ea575a53cc3832a49243e2c58cea916f0dd42b3856b096622dc487832b248d29a60ce819f0ff60e0c1a84a638ff25a62529c3570b1e5372524c021031929161c68350945b0ddc35c4a0d806655cc98b48558c1e2152500c5912825277e52486e914a52636148972883fb1fe41b6926f14f20dc45c5836d033a06641c58387148a29a42638a63049e1aa436e8a2d131a280450681fd146e3dcc4ef4a0d95ea3dcc5064a0195d23dcc5004a2d957228cc55681fd8b4e07f24c6cb8b145a2c742d381fd131a1624574498d8b4e07f44c64a2d9716294c51b8a311492169c2c48a2c94c709245314a6986da06740cc86d3049e298ea7f8b68948b298c5c58b4701de29a455383530726235491c8a4497170db470d4b3781ce40c2522d4b114892cc626395ce965f20541b7818c96530d64ad84b0d8b2e174a531c18b153253545314afb86d257aa56dc37706ea294a531c7f9033a067c1cd88d524720db470d83510716298c58e4a89abd25a524e7c355139d29fe5568a330dd62ae253cc7f919c926365948387131a2a1252fc4dd1b2928b626e898d8b86222649c887991be48a2091c12314a915060cd836107423d8c937430586ca0c4c59742bf910624bc54a412394be048c01089f116023774586858d06aa) (q (ReplayFast.packedGroup 6 0x24e446f839b153523ee1d783ad26060cd419b908a90ff061c54d48178b72003a28ac41d1605143e1b7859f102e380402695d107a6186c7a144b18fc6204a23ac1d51691107620e8a8488e711741d1441f8d321a3220ec41d08e62b0220ec41d0aa211d423989c109862b7420f84e513820ea41d589ec883f2704261841d0f822c2432d841f07520eac90691ed276e475a20fc5d107520eac8f391cf276e480220ec47515ba107c20e84730b662c3c2ab8189158227042878b1709620e3c57e84c314bd12c64e08473158216cc57e8b1f13e6056c2c989d514f60e1c258450f88e62b042d9881519020cf42fc84b195fa2c7c2d584c30a1d107e20e85b308ea571456e441d961211cc20e89b713a2130447c89db13ae26bc2d983af07560eb41c78f31105e520c4e286e10efe16a409b84ad1236145220ecb090992062420e8a8d0b6611cc20f8ad115162d8c1c38a5f26022cb220fc5b308e62c7c1c78f3113ae2a0452f8a74883b2a341b9847309920ea41d5841d15a2281c04483550726236c43788fb01ea107c06d865f149a09f4513441d86e611cc26483ab075a10744f48ad506aa3cc41c98ac7260a23542d486e1253612b220ec373099210742588f31163d12c604483a907560eb459c89f906aa4c141c986e111aa236c94d88fb0962107c06d865f148209f450f441d8112151c09b841d02ae21fc47e4a5f8b52143a47cc5ad07560eb4541450f875e0eac1d68547083a23e494d8917095e5b542874a5987d24ad42ed8009079d28ee32582d494730f341e5800925f911d62398ac1031227cc4e084cf08e910761d483ab01121072501c5dd08c527b68e791e701124b7481849d58fea0ebc1d685ab294652824e6c7f5075e0eb42d68a5e93770e3445149b386ae12ec376897e88e728ec2738473150a12dc4e684e115d611d40c48a0288e728ec27384e1096e2a141c883a9075a27b44dd89b313b62a744ea83570b1e11ca4d9c5ad1365283e3bf8a0893db2a1454689ed14722a740c48a0e9473165c5428a3b09ce13845b48a70941304dc66749ed950a2a3451d84e709c20ebc1d68a0915e22bdc3f983570ff606244f6815b0b2628e479889d715c629dc2d48373153128e65568a9114b229a4966801f147129a62c988d7247629a2548d5d924d128265428a3b096e11d450483570b1e2ad2546c377151928260c48a08947716cc5488b0d147529c61aa8a7108ea2bdc91a8aea947728ec58b4abf843608642294aad95da2d4426a8474952328ec542853d0ab615545878aad06ee2a4457e4aad962e2c7c54ec59716d1213646f884d1e6d2a461d783ab0b561e0ca4894c894772afc54885550ab61fcc54283af075a056c2c98a9d163e2c3c57e87fb066629845568a3a953b2a7457e4abf93822a145488abf06ee2b6c7a28f7315b92b6e5428357246a2c2255fc9c115222afc5428add097a11d255fc5950dce2c7a55cc2972d852a36a65890d15192ad61d483ad09aa11ce35a84732a1128e653b925f14712ac6aeb865d010e2abe0d081f894774b3400f8a3b24be29ea556c8d50b5222b254ec59306ee056c1ab87f3075e0eb42d58a99915a23541cb4a91831227ca546c5ad07560eb43748dbc950b062c54d447587520eb4b4a859108e9273627389cc93670eac1d689b3139a29c4541d70b0dd252ca53fc59517e529c65388aeb099226ea538c4bd09762732534d71f15ba1ad45844a5fa946532a52ac6b52afd09960e98317070a099413d4a5385b6092a527c0db06ea131c2d288b725f60e741959501125915ae2d288d511ba4a6c48284b30ad616fa129c8b904a508ee11d82ba915322a45c1890f1926277c6614a498e9e48ec7874a378dfa0612519c54f2e9128c614b8311036609e40124a2988f2503c96745e993be15ac2f44a1393ba4a3c59449f186f206fc12d49ef8b1e26e243cc879133927ae1d683af10e914362b485670f0614324f2c35302325ad2175c2eb1d511f46022915102491b962c594ab2935016e32e80870e461c840ab80f503f207dc3e887cf0d361b9402d860d2f9d277e1be84c70df64b9a4eec5891371003e1c183630b36003a4ecc5070a06443a4e5d18505b644924e3c22b04f526c646e890511aa48e41bb85a70b163784aae49a9a4725c2a4d2c6b514a5267ea6584c924e925666c6811918a523ae31f88eb0af221423e2c73b0f8a418249fd3350351188e311820d13451a7e10791448d3b186434f83a2801f003c34e4935801e2d1a495c00f153923ce00789dc9147003c4f54899801e30b2448c00f12691ef600797408f3b003c4954775801e23ca09cc00f02711cf600788a28e17003c44c46fd801e22422fcc00f0f7917d6007879c8be3003c39e45eb801e5a822f2c00f0df9178e00785f88bc3003c2f245a1801e17822a2c00f0b4115060078544893f003c24f4495801e1252246c00f09190fbe00783ee8787003c1e143b5801e24fa093c00f024d0e8e00783b4804b003c012406180c24ea2182c95910864c5a176c457198907f61a9974c835f16bc953419fa272067c8c381ed2075067e0f981ef1ff1067639894fe8337450480481ed22ed0666a968aaf2402104c818418fa2f2450c0f6900c824746d48bc81ef228500864f78aab227607c48b2401d8b5e155cae2400f803a0a04007401786e616944e9400f801e) (ReplayFast.packedGroup 6 0x220c91d813324a2043c3a78efb1aaa0cdc5f28f5f125e48ec928957f0c0a1aa43a788830266044408795b7016e02cc05895332c76072c37686f30df23b0c59293cb0ea248da0e5c33717ca036c7af893312c624b494d84c70b4a12cc22c8ea10ea23a7c935866b039632ba530cc1b18ee31d426e97811266258c376926b050a30224bbc58b12ee0ccc6d249779b6a16942638ea71e5125a62a78976909759044b4445b830e116a335cf5f01b624b4457825e88b74c142dc88e92bde4bfc3fd828908b60e04ac486a506c219a6b4082632cd20a8a22dc58b0512212c98286e117ca1374530835d247a1aa418c87c1050a116c64b8087201a398c34f93d527ba5ac222dc3370b1613741ae923d0d6216947af80db125a24bc49988af2536220c437896304be12cc25a95b7026603d439081930c5e116c03280b702220224043866b0cd1298660d84dd1ebe036c4968933115e21bc4b1828504be03d439081f11811212e2dc88e90efe57bc5f28d631bfe2984263884a94c329a46d98881052223047e9828519e1212eaf78dff260a16e497f88e907022f946b1879b0efe1fecac480db0bba256c142828f19e2021c7e980f51096231a52fca4b17ca297c0c38ea5098e169c2c585c3125e220c91d8a611482554c4ef8d0e9483290463b4a618b16169c2e1892f2476220c5308c1b1aca04cc928854f2a86043c3a78efb1a4529862c589de94bf2f9452f8289030e298253ac4dd09a63a02538c35b25f129865308a6b89ba3a7a530c58b14c231ec6dc8f271ebd29862d385c3125e220c5348aa314c129a66d9955318e9298660d95531a1d297e263818706320d7c2c58a5f05123d7c496892f126648e4441923b298a229cadb813324a255fc14b80b1021e1d3c354963b2d6206845348a611ad2325c69180871c121c5c0fc4a61967633dc5308e0494d3358c6ff8cf114c306fc8b94a5f8b16306c4ef8c7a949709fc5f28a4b14be0a2476284dd1d925e044998963260a1b84390865d14c1297e0c38d672bde380c2dc88e90efe31e452f8db72aa60a4444088c11fa629861428cf494bf57bcb628e031ace2f9418c828519ea021c0d28e631c0e0254a11816494972f947658a4b1d8a297c13f8d6694bf13741be8d950b1a297a525c2831495297e0c38c789497292c7654a4d898e17a2525cd6717ca061c63c858d13bd29064708c2a944f0a5ca624a078f3626aa4fcc36d114527ae00684fa8f6b0d940d682970f692736b5882cb0db64da24d8c377246653a248dc6d90e1523f632287f92762562440e95b9052e5bf22b7c4b90df65cf228ac4c50dd25cf220ed2f72d110ebe13e8aa6875b26c4b4443ab8c96281a19bc337075605844fc43ab939a15bc47e83370a2a16340ad841d075e0eac1d6908b12363e7c7c784230aca29e42ae49cd8b4a14522b7c56f163d26de30f83ca91fb15bc28a88fd136d15be28a85a7066e16341d783ad0fea056c84589b70a2a0cdc2c683af075a1fd40ad85a7211615bc44594ad144e27341bd89eb14c229ec0a187a514e5273619b85150b1a056c52089cd161129061448a279536145419b83af075a553c655456f866e14542c6815b075e0eb43fa85a70add281e95383f100e605924f9c7e90cf22ba41d146bf8ff25bccadc83690eda15cc2b886cb0d7e279c2f283450e9a20a4380849e93b71e843cb83a293ab292ca78483187121ea441849c189ee598a1a0c6ff068123e61ba8f72866f107419b8b0290ff16aca4645418d160c7223ac5b70a8a06121d4cb4b2e3d0cde4f9833708ea281c4e08b170752275478c8b09030e23e454d43a98a9a27ac4db887f1582169c3fa837707522c2426283b30b860cb44ed43a987520eac78c85410a1e0f848e34a07963e11d40ea8b1693d7150c57e49db93d624ba4e8c7430745272606380cd0049271630986111e8526de2a78b0e91fb150c58f8a7915f911d623a8b1f066e153c587833708ea150c0c388fd071e162c2d295ef2a4a2a04550837306ae4bea47ec54f0a8623f426389da91fb2c3c26389c491f71aa4aae447591fa061cbe08a9a866f27cc23a8515066e061c8578a9a866f27cc0c38b1708ea14544f98a9b066e23ec47ec4c7138123ee2e2892d24725c2c4e8433795ba16242d3833688eb27cc20e88fd11f626dc23a8b42936f27cc47e88fb13922c5c1b78187153626dc40a8b09147a2702502c701140927264f988fd11f6281c0c389c9156d281e4f9818713e627240ea8aba9393169419b49bd86e64c0a47dc87f11f610745a48b3f030e2aa44e480ef14d61d641cd841d167e2364423967b0f9923f64f988fd140e289c4de8f31030e2a824dec9bd1e622cca4dec9bd138b3cc44e249bd8a2a3cc44de8b270e064c1452086e1149d26f62c583570fe60ebc1d689bd1272237c1cc83350b4a422a513c9f3140e2d9c20e8b49030e2aec47dc5a511f5287e27c813b023e3d22503c1d5163d27e620e818c93db169425749e9a90a149429791ec93ab107458189b78b122b7247ec8fd13e523ee2c5835711f523e626288f891fb14540c388fd153526be2c58f1b11c123f647e89af0b16270456e8b1706de26da4e8cf19161126de51e8815161126be2d183378b8224e446f83af075a0cdc8458335065a0e5a19bc337065e0e5a48dc3a9075e0eb47c38f85211523f62d185890b82))) (q (ReplayFast.packedGroup 6 0x18de41e89228bd708d411f835084c3137473f40079d46072c5428261000e17ac31b8956916f0ddcb7d463783120d5c4b982810c6e0ddc45b8ec68c6f164cb6c8357073241b446b874f110604cc08788b71b660d9492f82970c6d25ce63d9235050231d24abc1cb04c2001c54285eb12d60a044ab496b86ee0dcc7024957839609840038a850bd606241ab839911aa48e44ab8df112d63b1ca578b6092d70d5c2f58aac92af0d5c1cc88d72476235491c87c1116e2c947638dff18ea16b4a7888210dea164c5a992512afe1e2c377860512a71d844b588cc916f0d5c5564803ae1631ea3e5c7fd25a51e4e1b580d105d20d4497a824e8bd708ac0c485eb06e637c47ae8c670b265b646d245eb86ae2f941cc88d9108e236c4b1879303123ccc115827d0bd63d74401859318ea31dc60488b71856197437087590f95200e1ab839911ae48ec4418a9b148117ae13e835717ca0e6446c884711b6258c3c981891e6617ac2c98c7518ee302445b865d09921c8c37088030f971f2cb0645eb872209f43c9832306ae2f941cc88db12c6235c4418189071a3ccc2d885eb0dc209d40c28f41286a22dcb579730916f31d463b8c090c9b132493545eb94561aa4af883570732236c43788d72476220c46a88c103120e3479987fb0b2a08acb06877f2c7a22dc54d8365106a5904b138a110c9a06dc2f548b798ea30ec6048a410992021cb7880f501aa37723c9c189071a16c43fd85950456275ca41951d0f2a1c2c2bc86db0f260dcc61d85932db235ec1b296f103725d5412793f32c5d1e4e1c694830f2a16c4a8e870b0af20eac3bf89d714f606241ab839904a22f9413e827504de02740c2812d116e30242c98792916f0e440438aab201a06e418e479391ae220c46a88c11812332465797310266022417180b3016e044407f9026866f1e4c49288cc800f098414081cb04c20624542800717ca0cdc54683772d123dcc46a89a91d01001e0c48be50456254c2c996d9000e0dcc1cd88d711065a546cc8f5d1bc9001e2c996d902b61fec11583570fe60e647b98a2b116e235446b8ae11d02366435588c111063d74b7888572e6204cc6f2828f2c1a02cc05b811104fa23243bf8cd7000e0b7a4a9c35718b631d4aec9508916f164c1ab83991ee628ac46b8d990d52220c1b281b912e65cc219bcc5b18ea3d6463d4261866e2a140e58261116d1aee35d88cb92ae232a130cd5504c24b3446a923929623a92130d3050dc252141d58be506ea1b5427287150b2a119496688d511ae236c4578883247621bc55885932e6204cc928957f016202cc05b81110c0a126c22f80db04be09844fb8193044e1aec4a9931910662b1402980e521652ac60c48c6693ef0224b6948b7866e2a140e58d55116e0d5c96688d5247227dc556d2351d4927dea588ec6916f2f940c488b70b260dd44fb92cd145641b446b88db0d521d3c44189632e6204cc058810f1d422a6c74f86ed099249acb1d8ce2954f17c4a4249f797ca062445b859514f64c14a4295890d921a8c2c98be506ea0e44966906d11ae236c3a7888310de5cc409980b1021e126c25b89f7151758ec14649f786ea2d4c6c780db2e0927ae4f583d0916f0dd4232835713ee31d491a80db0dda13249668c7b116e48f446a88db20da1aac35888af10de258c12f826101ea03cc39082250112020c31780c118aa217453d893b0ea231da19bca8503962a9c545405b866e016a003c337000d210619b884090670cdc41948cb866e232a491c3371245176619b85d8919b0cdc466493b866e24ea41ec337107920de19b8836954f2a9c7398be511f23552554c22d027129de2738a76954f2adc5f28ab5259a236c43781892bf6021c1438c0895172a140e58be515522a9c5f28aad0b262f941c88a8b1be64b34b6c83751d06235c46d8d9920da28ac44188a706ca1d3c3549413026602c4087963b1562335a55bc18918b52ad60c48c1a95532f941ab8aa9155a2a2c6f98375259a235446b88db246a036c37684c9115e2304441886f151a098407a813313ae521419c81492e1e3792556ce8111f2358a554caa717c92a0e06d86ed15052a9e1ab8aa7031231d460d8c5b29da31ea553d3050dc2062463a972118b52a165428e2a9543052c9064a9b8b2652b46d24a9981124952547c55b2c712a367638df31d0d2a2e6b18df31a912a160c581ca95071ad426a897f0e3e0cac193923e9503115424d4a7b8b2a138453bc55b0dcd29a618d828c920748bcadb44778d6a163c23b88ff120648e44c58a8f2995298636a80d12d05297e044903094971124325962092ef174481c490d8ba2475a0e5c1cb1d3922f6ba3839c83973a8c0e58f6917c922161ba8d688397072c715463780060b4a22dc6f5103618dc25643318dda293a0a3d62724be051a156ce050a2a37fa141c4c71465072e5f281cb1d7e0a0c0b985b925e2061c38186e118e6358406d859306ba03bc6d894ad0232220444288af118222f422d8ebd0eb20ab419c833088b752143bf87031ac257bc1458dfd19de0a447e9428383962f940b981cb1d820a0c0e58ebf1ac2061c22d466b983a2434a58445b97ca31cc2c980ef1b6252b4440923905123aec2d694e8839709fc5258a5f030e116c14481cb17ca25dc2c58c7718ea290426e928d2f01072e22d828917ca29845f28f5f125e) (q (ReplayFast.packedGroup 6 0x16ec2db836b09fa0cdc1c5822b0a36050c09d817b143a032c13e831d050213b426390b720fa3e4c073835104c640c4a3d809d0ab21faa50ec13b06d6151409480c502f215d4057451b89fa0c0c3e0824b066e0e2c1ce893911be24cc43785b7030a035413e82810752131c07a8087196d0ea61bb968907320d4c28a8dc4866f0e7449c88df125e48ec49692390b4e2b1c55583772ea20ea453588210c620b5c1ab880b1e1e4b34302869b0e7628bc19b43b38a762b64299424b8766580c2cf87f90b6e0dac12588b90a3604ec0a0817d15ba002c0658e0100960a34aeb822b0d8e2b9228dc24b0766580c2db818507160a32125c5bb0606580c27683b30b4e287454684c7126621bca94817b0302035428787650a36002c00480cb01ca3804115947514c64564136948701ea45fc16b87a52412473c31c860f04952876a94817b030216ecb0184ed0a1e167c1b587650a36002c00480cb15d60394700822b14c609b4a4393e309621f841cd845311ba132c866451bac06167c3fc94ff11e61b1c3d0851b0e1e59a456e807300e214dc3ef86508a3716dc0708ac10df90ece2dd8303143a580c2cf87f90b6e13b41d988b915c604ec0a0817d15ba002c0658aeb1c0209f454f8aed2c06143c2cf87f906d61d943b5947b2d020e8c231880d0cea161428d80230a52113cbb84ae3898e2a3449692392c06169c2db818506e20e2c40f870f0efe167c3fc94ff11e642dc363867515c22b8c5688adc95c7032c5758b3720f928761d988b92c06143c2cf87f90b6e16ec2768ae3027605040be8add0016032c5758e0104fa2874576cf430d8e08e4572c46314c6161427b9486943b580c2cf87f906d61d943b5947b2d020e8c23186750b0a146c2948453143a2b92571c5bb2c0613b4287859f0b6e06141c5870f11e61e8433a8ae115c62bac56e80970ab22af2575c0cb007e3802571c37703322b8c1f08ae58996017cb9e4ae38a6e113429e805f299d2b861f381d90ca12b760948025018a380256dc22f049d0ece13e966929fe0ecc40c8a11a84604a21d9c2491c010c0e45e83030b76131c5638325050213b48d6430384fa2b1a14ec29d06050ea61bb85a714220d4c1d983a88e9b13dc3a64ad98a7a2b563bf8c82940754a4a00859f0ff216dc5018ad180362b0627c948e940754a42cf85b729fe1b6436387790e86118c055800b02523802150c22b071616dc3fc859f2a522b04531947b0542006c27c877914061612565ca4d1ab92b1e5268d2e8d6703143594ac186d608ac1c287cb2a5253fc55dc6d90ef12ade2a78eb6956b01b48814a419f9a29042a795431bda15bc6934ab1898e5f02556cfcd117928467e68dad1422365a4dcd2cd245235fa378ca4d1aba3be469043a986a60ddc2d38fcd13722b646f18d471cf63c841d4948d0eba1d543784aab9f9a26e45268d4693730ddc4dc8b3512712a7e4ef8d2c951b277470e4a758b1239f2535cd170ade3682520ca4d1ae528461ab8f6493ef5d444ddce69133525866538a4d19210b760df82dc8763534ca8a83b0915b162c2d286ed0b7a5e1493546f797c213445fa46e397d62fbc5f68bab0dca2ee21b1c6fb0dc652c2130c2610512016a130c0070b760d8c37b855f2dee2f942dd826114a10d8e003805b06c62f94b7b871104fe16ec13082ad1d3e3a945518d5486c757bc02d8383000e0d8c3fc86ad0b72521498292ff111223f435286689033005400481289007052486f426184c229d475d4711830e016a37bcea71d39016e003805b29aa1bda179c03b05e51bde37b96f7000d1bde74f896117ca22b437b871118b62b3c743471195121c4440146f79ce6001c02d8819115a1bdc1b689ba8def2584003805b0b2e2f945b486f71ee631ea4f7c77f1ccd25ae49d894692c338e45f2800700b6387c54e8e3d0312311c3748591017613542cb836d252a1aa44b0871e915b062402d48899ad617923a3c29d2725016e02d80070e7f580c0c646b381960092356cd6b0bd34c14a4287950e15116e3a3810b09f50ab62c6858918b5016e0c6805b02e62f9202dc0070bd20ebc5f289ef14d6016c15689f714210ab653582ad1d8e3a042d3837713ba162497d893906a6237c6d992290bea37fa156c59f055a22f42c48e8718fe3662156c5f52ea625ac35482ad0b12536c74342ad873a2224156405b94d6094471c8e1f1c7a54fc2c485c3126624c443788a712c621ec423845b1c7638fc02d827d1971116e2c485c3125a4a6c91c87f5153e1f046be94cb08ae49ccbc4845b066a22b435986ad0e7e0cda4d8c6d90d8e0e8a2f4ca4117ca17a471b8ebb1ac203bc6d88ec106a616b44d845e994820a34003836d0ff22f942f48a8d04f22aac5564279862206b414b82792bd52a365208be50bd22ab454689f6955b358c5268ec6951b2f9400385e90b3e2a3436e975315570cc46b48c7f1a1d2a6e1a989b0951b2f942f48a8d1ad2348c6a4922925ee2772546cbe50bd229ac546922911aa48e459d8ea4951b38146f28589154517a65358d310bd238f2542c311035a0a5c7f98279874e09e4565822d023e0092520c9ef0319284671c8a331d8527de7538a3c93df075400349a98b4a036c3768b1892e71bd437788ca92af54cc94789ee91d71fac3f888eb02b92216566933e8def0ddc44246f18dee1bc4465c8cb2795) (ReplayFast.packedGroup 6 0x4849f383b7057a0d4415a95a9049e13c439887e88de354c43058ecf237d1846993832305a1054e1b5824b02a605e41088a1f028205f40bd89b90de2050c40f861115632ab455b8b251a7118467e685bb0b4e0e74520892d098e413c5939239210642f48fe88210956039c27491ed085a40e20a9c5bb0422287c0a0817d02f6092c4dc86f1028604b41b5810f02421dd41db8b150b06118415e8351056a093c0a9828104fa13b436f80950c22186c22984f082a7054c55b91b082a73f341ce893110f629048279083217a039c0a94a4195622902594c377164d1bc61b582110496287c0a0817d02f626e451781790aea2c540a185b7103e1bc417d4b2581b642f240fca1f049615d458a81b70ae6050c2db836b04560a0413e824f114250e413d46f19f9a0e7449692390b4e16ec37884c7164e207c3bf8b2509d25dc48fe4b2786fa5dba592c36b02f215cc58f85308de33f341ce893911be1bc258fc1b706d605e42bb883b07c22c7c3b783a312b608bc159824f0fde1b0c345828c963f06dc16887e706361a141464b15828215141db80ae945f20ec50f81410496050c1b581210eea0edc057858308c20af41a895a9145e276c2bc87f0945f4f5c3f68b17257126e670081212a520edc15c8a628497031451742118496084458a424b8422092cb7b8e3505d216dc58f8b2513720e2c3a68184964b084458f8ab702862c2258fc5bb0422092c06882e9163e5bdc71a88190b3a16dc1b589b9071608ac0c28af10252012c13a824f1dee1b6c4b0955b27c21f2c5608b029373284445c89b8963f092c17480d10422050c09d817b2dee2b9471a803f2e0e0c7413e89b9937223744828f5f1d7126e6bb5977713723462577c31d0fe12b7e2b984f915bd13c62dd84f109962bba58ed2cf007e113a58bc6730cfe0e8a58ac53d1c6a2c3e263974896130c7c8d84a37871628da56ed1b1222e05348064a0389ee14d2125c21104960bee5568e3484070dac09d814102fa05ec2a282fb076e0314101424b8496280a439c5c510e603da125c5bb0496167c1b596030962156427684cb2359092e2cf82110b763c442768add05422adc12584d323f92b76a7f86c70db254a42cf8f1111e6276c55e8b090a6e0f9c1f08add09962bac8fe9121029a40c2584c6c70ff2050c0be947b10192b2e3cb89b0877b167c3fc836b14c6093c15186c709ee523a125ce291d2a0cc46a9421184960ba42dd836b2dee084456583bd03022844115874d0aca0fcc580810506a209f41928f7496030ba42328129259e00fc025827d04da0c940c791952b26450a3a6c22b03020ba4068859d0b6e0dac3a684f9020a4a1455e8aed0a660d44325800307461b6c127474d85d2119409492cf007e012c13e826d064a063c8ca900d2362450c2089592877b1ddc06885b70b7606141a2834706e20e2c57e89bb0efe1d34584853d0aca533c3708ef7077a13e429d842907c2108c5808498877b0ba4068836b0252012c12786a90daa0ef409f8e2e961322e455e8b089377169c4dd881e96130c7c17480d1025200fcb834acb8422092c17488190b765bdc068859d0b6e0dac5658559006e4f9c5818aed16120604508822b05020d44277810502524b3c025827d093209b436d89db0a764ae40cc8021198d2c262ac853d0b6e16ec45c818506e20e2c57e95bb299e1dfc57b853a960715fc27c92cf2d16125c36a84ee95ef20649f392b12572179c2ed877b28e21fa418e828709de066402f4acb8422092c17488192dee03442db836b15960604508822b15e204a40258275049e3bdc36d896113b64f843e583a30ef619043f34af185d2206406885b706d613e4082955b06a22584001824e94232064b348a1095970ba440c80d10b3a169c2db836b117206141a3837107162bf44b0824f15b2012c34f877f0f4204a440f84f913362bb4299890513b64ac42e18579078a12dc22949618db61b244ed85350a6e13dc28dc77b15e9084612582e901a2050c09d817b025200fc57885bb0b6e092cb7b814302fa05ec174813b02524b3c02582110a4a148c29e803f025a20640878559159612dc27785c5050224c457e8735050e21ec0f0802112c207f428d4acb85d24b3c08780d106d6126436a823915960cde13e831d066d2b2e2d38afd0b8224c449c887b11be0ea428d421185d2012c01f80d104222bc21dec3772aba2b2a108c2e9103203442ce836b0b760ef43bf852f0a561e5c3d0821115da0e8c36d85790932093c2278625045613bc3eb92ad1a562bf4143818f2ed256ea1dec0d10b3a16ec57b853127ae5c74b4584970daa1b6c36484ef077a0e8a57bc2e9103216742948aed15ea2bdc95885e70bb61dea57bc2e92b521d3c068859d07c22bdc24e874316031b6c1d14af781a2169c1b5858306a208ac11c8499096e2bdc57e85c3125e48ec7198d8306b6202257ec58b15952bdebe08aca95eb1fac3f38ed706392bc618f970695df40c485b80e720f92bb6aaa8ef695cb05040bd854515c70edc0b14ad98b6e2af429a92cf2d152b061f083a295571dfcadd4a9f898e46b2546c4e91609092e12585892e563f346cb83772eee235491c970b2c0639da535c14102760edc50e4a2f8196151228dc1530112386219bc30306a20a8ca3d85df0bce5c743f485590d210c0e2c09453006d092e12583030f82)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x32c01280730a66160406a811d146e02c4308836b046e57aa308c4c716662adca9d4177823a16ec1088a1f00c6031406580250b6e054c51b817106d615941f18177117206141a2884505f60934a7f432180f6525c22642fb85960c8c048820100f505de03180d50a7a02c4263953a823b084450f8063019616dc0a98a3702e204742ac9473064104761b5821102a6018c0bb8171143e03140658025023a3f342db8a370c2201cc29b93e105f518461b5821102a6018c0b88a1f018a032c01285b7146e22e40c283450482184217dc77f167e0bea308c5bb05a60b2c3f087d7063614dcb6d83e300da008427484c72ed247f208ec83b0eda5d4c36c86c7136209344ed83e705a212c429b406382a6084450f85b7126e018c221811c89e32b242e2444386d605e42bb8e01050228dc13e925f036e1844aeb411d926e018c70084c706d605e42bb85730b76054c1088a1f0b6e13f4278853d0aca171449689311182211c4228181105604742148443088214ec3bf8877035a08d42dd95eb06a22ccc556828f1bb234e47e988a890ef1dfc2dd84ed10560dac0bc85771c023f34537834b076e0b4c038874f2d9600843e68279115227dc682411d898e43cc2dd84c7224203ec83e8565054a058408e9159046a0aec54f411d80622ac48e78395112621dc08e4845917226ea278c5b70a6614d41ea877f069e0354039890901ca08b4af5434f917227b2031c5bb126e13c42b285b702a6084450f8121146e05d41b58845030228cc03184ed168e0d2c1a7822f045a0edc23180710b0a146418689ba80c714f426385c5125a4a6c2dd80d50aca0fcc2db8a1f024228dc15284fd224241f45a191590066239459691e700c62ac48e7860f072a223444a9319257e0f7c1df86330b4a221a558c3d31562176c2ee87132409239638788e524092d0e1608a9e91cb0fcc0198ab1239e183c1ca8895257e2392558c3f307a610ec211843d0bf648048f39031035618a498d9570946706040ba87f90a1e54a44dc82b90ed21dc44ad8a331e2213b2519c06700e611343388677051921162db81530422287c0908a37126e22e442289bb96660bea422c5bb0b6e054c0c28347126e13c42b28211143e048451b836b2a52225c3b4824f0da626c4276870f07c2131c42244f18b7616dc0a98211143e048451b893706d613c40c08ab1098e26ec27684e914662cb4299858109ee2d0c5a3cb3514dd2d0e1a583b700ce113c338867b12b52cb6090836b00e60f841db9641166a29062f1824e946716ec27484ed098e3f341e995d128de10dc21084392cf2599c29b82872c9a1dfc01088a913ee28cc68249bb9f9a16dc51b8f9323fa413c55b8377148226ecaf5877f076e01cc29b49dfa09e2adc28a89df1ab12ac62dd87f90a1e54a44dc82b9112e1da43b882c500e6019c038895b0a6e18fc22782211fd6529427484c7234913c62db81530422287c0908a37126e22e427889ed96662ac2278c5b702a606141a38211143e048451b836b0a1e54a444b8769049e1b4c4d8828d0b7613b44f684cb09e2017c52891cf271e103c90049ed87c219dc224493782a6084450f85b7126e27b42ac8b410fc62d04190c5bb09d2131c19090f28fc728dc13e81b7013a0142190c5bb09d2131c8e782a5165a017c38a91ad0f821f943f192010642481a02fc70f00be48125a0c36b2a7233ca596c4c70b7613a48d6831b0fca02740cc49ed86d624dc0bc85730422054cb5d85b72ab614cc29a877f165a03541ea85bb12120a0427684c723fa43cc0a5912092133f3459f8aad098e38a41ce8457121227b259fcb2913752cb62db836b02f215cc29a877f1f9a06141b889bb05f524de2dd821102a6287c2db817502422cb42ac803710722cfc0c084e9098e44848e78b41045e08b41db846300e6019c038858523ce40c48bf851907f64824043893696830af48d64b3f965a15642dd84e9098e41f485b80e7166f40c49cf91ac965b16ec2db81530422287c0908a372d7620ec5968181167e01cc03380710a6e14cc3d08581166e0d2c4ad81b92cfe15e4010831b155a22a259bc21102a65aec5968181167e01cc29b85b7143e048451b836b166a093c39e8b36967f084450f8121165a06042db8153146e5aec1b583b7166a4d2c59b87310e7a2ce63f382c50fdd2cde146831b1e960dac3b782b92d021b7a59ac003270d2cb6108812102a616dc0c28347143e28dc5928b2d0f3a0f4c1b896bb1f9a20ec59a82fb0b4e0e744dd892d0efe48e429b882107ce0f8c03686e1267213c42f186a6966b16dc0c283710afe2cd429983e300da13c259acfcd0b6e16ec2bf95350a661dfc39e83e309d226ec5568e292ee2008a596c0af2a6a11844ed4b25868e0d14b3f967914d1054e2dd8211143e0dac0a1814102fa05ec12581530a7a2c942b289b9165a05e42ba8b15036e2cd459b81b706d608ac140827d0c22093a59bcb33155a131c69c80db216d2cd6221843500a12cce7e685a7073a29044968b272472208437d8d352936346a596ca1f028205f412589b9025a043c7e6839d2d8e24c2592c1530a46092c0bd8211143e0a941b587c10ab22c940bc8575162a06dc2dd84e9098e456485b907d23ce039c8188043013a4e3c8e781eb26e64802592c5b702a6148c29283030ab2092c0bd817d0282050c1088a1f06d6) (ReplayFast.packedGroup 6 0x1dcc38784fd07e619dc0618651069e0c1443b895d0b0a14648d8904f156e5dacaae94db17ed030e0eb8201269a29f45e48bfb2ed65572050c2e9023e54dc2db817b146e06041b5806700e20b0c050815309ee590429d87ab2d960c8cb3340a18b6e54dc16183f305d203441b584fd01425904127834f0db61b2433b93388143004c174811f146216dca9b8053058628dc068859d00c605840f583f3054a13f411c82870e1e028429b85330efe13dc3db86270c22413c55b839b24625d42050c1eb07e6119429e8f4d0afe14ecb6580a10b8a06640619067210e419499d90768333409c251904281875e8c014885310be030a050c92d127248e446f839b179a2f24a4d8bb480c70dac2db8211143e018c06882e92a6e2b9451b823d014206141a381630eea0bec0d1806d07ce0f8c0cc82c12e0d06662dd856508ca093c36a86db29c60a343c0868d09de07ac8af91d70332564a17dc6dd24da225c12741a380c60ba410880d1014216ec2db8a1f2a6e2b940c2834702c61dd445c823d146e0dac0bb81ad0346159404e96db00f5068e03182e9042216ec1b580d1143e54dc57285b7146e08f40508185068e058c3ba8177037206b445c859d03460766121828d09c6126c24c857f0a6614ec991897900f5068e2f385ed09ee078c389853300f6111cb18828c82ef16dc0c28347049e1b5436d86c9051a05dc03d8091273e553494c974e82ef076410093392e9e13dc3a0853a8143084403195370b76287c1b581810142030603982fb076e5902050c5bb0422287c03195370302035411e85b701a22b9451b82e90b3a1194152836b02c213f40bb877513720edc050845f2c822cd49a586d50db61b2414683a303d6189c3c080c107e60ad2060c4c709e254ec01480c110ba218c98c88952ae2068c8ab434f83d6088418282bc82ef018cb7b821100c60604174836b02ee0d3611a8b3486875a2c2994177847a01c403380530422287c0319537030203542db80d115ca28dc152836b09fa0b0c1f981770bce17b427b829b2c821c4c299853b0a7a1eac3a082cd064607ac11c821b068610d426391e722fe18ec24e434387e611341a784b709e254ec014834311e20d345628633231505de2db8063042254dc0688a1f15ca08f4029806700e20b0c1f980130302035451b82e90b3a0a9427e815303d628c40bb85370f6e49e4313863f2c6218443c0cab715fa277a308d1ed22be420c1ef80332636068a0bbc1eb07e6014c15284fd0a7a05dc3db92790c4e18fc1108305057a08e41a78435098e1276278953b22b2479c0148f5703450d3e1f9844d096e13c4a9d8029068623c4ab8834da3e247cc8e3898723e90d0e94992bd0346459c3c0914a860b393c7898f631f223e9c0198343158905de29d857f1e9a1b5436d86c90e1e4ce433b865082a703440a985370a6605dc2c088770db60f14b45415385d203442ce81530a322bb40bb87b321b64ce416286db078a5784220849882ef0dacb658323059a0d340bb41538a7615fc0a98f4c85870ba4068859d08ca16ec2b285330afe0b0c27787150daa1cb41438735093a00841e897690bf60c1211ec5b700c603441088a1f2a6e2b9451b82e90b3a20ec11e8185068e2c940b18775069e0f8c1f383d126721b2422e849c869f018c174821101a208f42db8a1f2a6e2b940c2834702c61dd41b58a37164a22e42ce830390760c0c16481ad05820d3c2ac85370a665b6c4ed857f00f61b2424d843909390d3e04e807b2a2a078c32187e88607093c36a86c90e1e0a344ed93390cea2b8211ec21100c63c1c41d85bb143e060411e82fbaa6e0ba4068859d06d601cc3ba83b708be2cd412786d50db61b241d183e1056b13bc161423d8422287c0319537030220ec2db80d115ca28dc174836b047a0bec1db934b0daa1b6c3648a69051a276c1d193cd060619d41a895a90fd108f617480d106d606e415a823d2d02276c29b853b0ab25a3217dc211143e018ca9b8181107616dc0688ae5146e0ba417d85370a664f843d0857f0b020d3c158c611056256a4b4781768c230dacb40895b162e1dbcb36434f80e2019c17480d10b3a11942dd8345058605dc277895b0e2a1b5439687350bf60084bb48305a2be420c909921500660c149e542fb8422287c0319537107616dc0688ae5146e14f41a282fb11ba241426385c4868b01c4033801306360a1c110870f0d0219d477b963485f7156401b807100ce084450f80632a6e060441d85b701a22b9451b836b05f61f543ee82cd0f4a05da17dc5bb0b6e018c0688211143e54dc5728a3705d2167429d857f058613bc39a8021073622a2161c4972b6a126a0bbc34b0f26054e36a828c823b0b4c3eb82ca80c7131c2dd811d02ee16dc0a98211143e018c0658a370c220d3ca9488b9018a00940b880b105f606b4161834507c601b45464345adb614dc03d877f00fa21cc55b8a4d2e2e2cfa17dd5290ed20dac17d83e7136253fa17dc5b7030a0d141658769117214dc17d8979273e01ea308c177023a16ec1088a1f00c6031406580250b6e054c06a818100e6019c03885370a66160427b86110a1e54a43b888770f6e18fc22784e9098e05c4422823b160921163db863f0162211411082b3272521de14b87b312b521163db953b064618fc7f5844f2ed118462db815302ee084450f8063018a)) (q (ReplayFast.packedGroup 6 0x2f14a58817680a3054c0398a1f0d6606040a98431084607640db812100a1076603180a12b560ac450f8153085210bc29183e10b6e01cc1b58a37076e59040ec81790aee57ac5f781d7178a178cbb587370dc2533a0ecc06301420ac450f81530b6e148c51b8521165a075c14683112799054e0a980a100c60dac11e830c82a7076416481530142018c186d6ef05621ddc5f78b09242e050c995853715aa2f22164c1530142018c1b5823d847a032c05080632dde0ac41258537143e1bf416442b18a9e2faa11ed6ef0b6e05ec50f85330a6e15cc3bf817902421bf40d8904f156e2e6c2b78bdc82a70284031823d0196092c0a981710a7a5bbc5f785a70b8224e446f85b7056214ec27c86fd178a0ddc0bb83058df6533a158cbef0a7a1dfc28c81b119061bf44a882b082a7018c11e80c501960284b77853d030205ec50f86fd004a06c403380710efe07f40eb828706460a1c29e824102a508f603180a12dde0dac11e81790ae615c40bd8bef07662f12181d32b17d508f629e806301425bbc11e8bef0b4e170449c88df060a0a040318bef01425bbc1d48302860b08f45084303979a2f1c5e58ba51786169c538423d80c60284b77853d06d608f40bc85730ae205ec50f853b08860b263bf81b0847b047c090806301425bbc29e836b02f616dc0c086fd03621dfc29d858109ee08f41db82bd06a257ac15c821103ae0a1c10087330e624f741e9844c847b5bbc0d8877f0242019c03881fd17de075c11e85db0ce20f4c328844d0dc212dca67973d164d08f61b585e3050e0c8c108895b0372054e0c7815284230d2caed42018372599cb3c41fd852e0c320ebd6ef03622fbc5dc878506f614e4a6741b197de320cbb98b9681435bdc05041a38db61b241d1410595c60092050c1a3020a028445c80630dc606c40eb82e910324ac42f385db0f42146a0ebc06303625d6c05088b9020a068c3718bef018616dc17485bb0a4614840c2837107162bdca6741b180c6034405088b9020a068c3718bef05d220642db83e10ab206c40818ae50a5214bc967803f00962bd40eb92ad04fa22820ebc0c3178a075c3f7818f0d162e220ebc7e108a612dcbe081fd176106c62ac83e105d2206445c85b701a216741b58185068e258456c824f0a4e1e5c57683a3162e18840d88aee8347041405088b90b6e0ba4068859d00c654dc08f8ae5146e0614950834706e2058c3ba83e707c6068c41d8b2507a20e8c364968b15d9068ebad80c30b762fbc2b290bd2b76533c8c289cb04b22e52082c2e90402028445c85b7020a08f4b8e9487034600dc068859d00c60dac40c80c32eb62fbc108810315ca05f4a1792cf00960d4411581d6847b02840828201034622e42db82e901a21674031836b0a7a206406193e717de08440818ae502fa4224292804b03ae08ac140833683af034411e86d5050e126439a831d03c23fac0eb42118b6e16ec0c283712b761dfc581853a83470ba445c85b70ab25c74a4380d106d608440818ae502fa068a15ad681162d084617488190ab222e42db80d106d60ad429983c712c25a2a100c105014222e42db82e901a216741b59537023e2b9451b8185068e2c940b183030ee907662dd8564820b028403188b9020a1b8a0bbcfc9172504162dd80a10b6e0ba4068806306d654dc08f8ae5146e06141a3837102c61dd40bb80c317de04145eb8aab2a9904160dc81ad05d2034405085b7023e54dc5728185068e058c3ba8a3711721674082853d0a6613dc0ec410581420ba40dc81ad059203442db811f2a6e2b940c2834702c61dd41b88a3711721674add877f13820762061c58b17d90286b7b85bb0142030c082821100e60ba4100830514220a042778ce4840316dc2dd82e902f603442ce82010f422c0c29a43058142030c082821100e60ba4031853d27ce284495c924504fa00840a9421180e605ec1f08559040306041748a11040208ac0258af1025108060c085b705d203441b58a110456093c36d86c912c21f2c1d14105818602842dd817b020a15941004105820a080610082e8820b0fcc0c082e901a216741b584290846284424b822b1602160c95b40c3818600dc17480a106d60604108804b025204149d642b58b6e2b7c29942b1979a2f2c5e48bb50dca2e9211ec5bb161613bc8f39031239e0fec02f4211818616ec174817b014203442ce836b042228442db822b049e2c0c36d86c913b614ea108c0c30b760ba40bd80a10aca08063a68a1081870ba40bd80a10302206406185b705d203441b585590a6e4f84299971d2a0a13e456f81a3ad022c5c58e40c381420ba40c080c3064a068c082966906d608ac7ba835083470fcc1748129160220aa061c2e9018604a413e96688187002c13e80e4814316ec0c080c12dee0282060c2e9023e54dc1b580c081430ba40c0836b069a0ba408f85bb2a6e16dc0bd8a37030203442ce836b0142030c0d187752696117c36a82b48347018c0c0817b0142030c41d82e9023e54dc2db8a3700ce01c41a281a303af2e445c08b83170a243c37d84bf2e79068e010818f0fca1f6c29b415397222e0c8578b8e818720ec2db82e9023e54dc51b85590a6e14cc9f087a10b020ac2050c2e9023e16eca9b85b702f628dc0c080d10b3a018c1b580a10eea0edc9a5845f2c821aa436a86db0d920e8c15a828d03d6) (q (ReplayFast.packedGroup 6 0x8844e28699125658ca065c0d5142238040588870818b01441c780a101820a842cf85b50ff603142638ad1019608ac0a9c15302ca22e450e824b0016380402583bc82a7038c101815285431b1ca008f42840705ec1c7822b14c616d413a8b2b18fa5412065c5c5126221ec050805101960594096824b24b23802065c0a1018203545088ad71c010316b0180d105d20ebc9368a112a7a50040b288b90e1a29ac18f960d15d6149467c40c180a202840788a1f071e167c2da836b0b760304062853d209e080c52786e12c1a1e9c3d689b111223d0c1179681056e1a9c127857f08c2032c12586b30a6601cc23a4203ae2e22f2078ca1f0b6a03c4065824b146d03c61b5838f045659043fd96f10b3e38040a2821112365832062c05101e2131c065838f018a11d406a8ad681e303c402882c32d8a16ec0509603018213b450f838f0b3e16d43fd836b1c02043c09081452c1a080c096814102f6151458a83b708c20a3459a82bd0e1a1a64110807d0736581446c4203947a0b0cb018df5098e05941b5859f071e38040a282c32d8a080c8bd91fb05b6447a078c5bb00a20284b0180c109da03c2101c50f0b76080c2b240f1ac0605dc2e2893110f624cc43782c32d8a143c1c782a50b6a0a848e491a522f60c8c0f581ad22b20e54446924905f602c41258171223e03c487742fb8b3e0dac700810f028a055403091fa8543580c0bb850f143e0b0c2dd85650542092c0b886b31cc60f8c582844d04360c8a150c5c5126221ec7008203021e537c0b2420386d6167c1c78e01028a58342da87fb01aa075c28e858509ee080c22689c5275e18f4108895a840701f427841d78d465a420a2c7a70f5a26c444882112d01030650f838f0b3e16d41b580d105d21b74936953715ca0bec3b88165045e030449581d6814302848278aad028a0a0417480d100a24c041509485063e28440b29707007e080a186d589105d0516050805100c63f3445e904e827b051409e8024859313b454f4063a90a1eb43d39301071e1fec031822b03b1028658780a085870e3c2da836b18fa1ec445c8a8502860ae684e81fc85430144a4293050dfe24ac0dc828126025b143d38701047a287c1c785b50ff60344a9b879315ca0edc395872d02ca398c03987bd058507660d187928143014405081d90eee0956980831f23750766718935b1b0505de26e84d31c4502860bb84c70b8a24b4460929b115e01440ec80a1050216d47128d350b4a036c44386e118fa58346ea877f04aa27c41438cbe814305dc26381d90b8a24c4423887b00a20e3c05080b1018a032c4da84748143028411ec38f0d861b3c49a40a186d60a1c050857502ea5214143877f0f621e9c3e683230e9e3b4c100834b12561bfc35340a186d605e408780a083b301441c785b50ff616ec2769305290a4c048fe91ad0f5a1464191881d28da57fc13e93b082ef287c028838f0b6a1fec1b585bb0b3a03441749537021e2b940b28a370182018c36a8211050e0d44b4083b71cc601c40eb892b03721ec40bb8323073a5bac7f5890e83af14ec29b954d0afe3d320bbc93110f60286b4e8cb680c70e3c3fd9305290a4c043d387ad2b12068c117879280a3018c5f78063014201440eb8177047a143c15c96032dde169c2dd81d90542237448285c32b9a2b9a15cc53d0b3e5d4c3b6883b0db21b1cbad89b113b619cc1f087ed089e14dc18d8aeb28690a861bb85152eee2eb211ec1d700c60284b7797472b85076628a8bde82ef018c158806301425bbcae1893911be24b491c805103b20a840bb41d983ae018c05080510ff2287cb778c830efe0ddca67836b03b2550c5dc88b9070e050c92f95eb03fa20ac03883b683b32f8429c82810ade2e7a0ebc06301422f0c2d380512c062f1cae6892d24724a6c6be8bb5117203543748b1882a71acc700405180c62fbc02880a100c6054cad5975b17da1074ae1415380c62f12057c313157101460318bef00c62fb45e280510ab20dac1bb80af02a61e9445c955b02862af42b993e100e61acc56f81791056012c11588fb049d054e0578063178a0ddc5f680510ab2054c1ab839711ae48ec787874f0fce15043f5415380c62f141bb85a703ae2fb2057c06317da2f1402880a102a60764057415380c62fb45e2805102a607661bb85a703af1dfca8b40af8ab202bc0be8559015e092c55e85b706d628bc0bc85730aea14c458a881f163d02be55e85b706d6061429b953503620d1c1f186b302f202bc3ba4153943e16dc2ac836b030205ec29b81b10a6a01cc2c086b302f2048459686fd076e29a41a882b90fd5014602880630142054a0d8c5732681054ead588b905622fbc2d385c11272237c0a98bc917f63be45de4153aa862ed4b448bbe80a316ec03182b100a215940ec806301420ac42dd80510aca05ec2db815300e60dac50f8b410d66475c84181b1001604843f180e4836356ac15885bb0aca05ec01b80730dfa0edc2749245036257ac8fe89cb2b29014603182b100a2075c0ecc7770606485a0ebc0a102f6054c2db8073143e1acc0eb8121088620aa0ebc15300e6018c05095ab0562287c359805102f606047d085b706d61bf41db81b12bd61dfc0eb8535165a3f7a028c15300c60ac405095ab0a4210bc028877717de169c2e0892d127248e446f817717d629f413e832482ef) (ReplayFast.packedGroup 6 0x29e43ba83a90e1e0e941d0836106a202742ac844308660edc77b8b170b6e5c721dbc0c30142080a1a8c05f00a229e43ba83a906c2063c2b78003046a185c1a885e3076e15640af87ea876f16ec27783bc87530edcb7b83a888871fc409184430c42178cb40400d848608d429788112b72298c00684ca87532e345c08b87172216241d444379172559c359414187c219cc0a043b7971a2e045c8890f0687131455142c997762fe4aa18bf483cb0014060877717d64cac87f41418f421942038c63914a5017e028827f00e201443ba82c92dee017c1b085b70702061c55284c711720614b0f83a5025a0504a278f05228a0794372812310a246b20f2d145139a1b3a038c79300a20a243ba82c92dee017c2db8381030e18cc3cb882b098e1e041d2817b0dc60d0c96a93c5213a54349b58071292a41247ba950b076e079429b85db0a7a5014a2e8a7d0bed0d0e2b7818f25ae10dc220824304820d0a371c0d5024a1b8c27887b79006445a3cbc3810b6e06141d2814101e2033cb83479380a20a2426385bb09de1e061d291ac8eeb0a140284765878e1132125c24b0a7514be3fc8243046a36ec29788108e9b153c73c4745831e4d8c0914729aa7a1a3a37bc5891cf11b9637185c5126221ec09581548dc7153c67446d987c218fc29b46cfa7ba451416846c388a2112c30a931c8d7b3404606953319b51a5e2ef86968d6722e4b6f84748cef19dc61046a790324f9a33bcc2311c23042299c4f70d6507a60f485328bef3adc35385f70ced1ace3d58ae88d4f3084642867f95463ada33bcdc31d6e2a8c68a405f80a209fc02f44cbae4a51ea1dec18f235a3394265405f80a20a241de855900a229e414284c70b7613bc04e8a5f00bd18ce00d800d2cd211d22bac5750fe118464088acb0fd515d6224857508a1110e3f784430fe116d62da91588bc71d1415b877a8b6b40040f6916e8aef1e842bc86908aeb010cbb0456fa36a40340f891788a8345648d381ef22dd14be15b8350856b19cc47985732ab61fac55e876d0eca51ec15a43bd8a820ef42ba852f088a2a7a297c57500a20e041de82850b6e2a940c2828914f215042dd87ef26f61e8429784ed03461c3c8db856f1d6629346ac452fa86a14bc965457580a20a2453c870f0a820ef41c085b706c216ec2ba867f05923bdc58b89db0ffa5c743f583e3084a4aec3a28351272608e424c42c98b76014414483bd059115d62db87ef0fe24dec3d0857503463bdc1d183b50c42113c1f1852f269606122bac5b709da114c228861f07a614bc41581848ae34034b7091b08adf46e438b91b48a830144142828914f2131c2dd84ef013a40c48fe805f01165da229cc1a306e1149e2ef85e70d21146e9fe8536895f0d2c1169610893b4dec5a244438c42276a20ed0ef2052052488f43bd874a01421d9c41b081e40421d7d74509210ea62688aa2869f1db41a782ce874f1124021845086e30d94930434fae124c221a6c5732bc50d1635a8b78866f1dbc33c87f086430dcc1ba8b9485f7192c31f845085870dcc7b942a198d653a460c42558b4a115c25c84ae84970db42b984f710262aec94a423da4021c5c901420397de2fa45518b9a82a72e645ed8aa317a904864aa86bc820b101c906405180a244d2078c10501920092060cb7702322eaa050c4c509722f7a03dc7fb04562912031c07b0642078c2ed83d280a30304031824b00a216d43fd85bb02ca08f407882c3290a02842b2851902a64c1409086ff03ae0a1c4958585064606e4b3c8175074d054e2da859d01a2138c5768499078a24aa0a2c1710401028602880630182092c078948505860a04b62823d02ca0284158871506d64c148c286ff125617ec0dc934b22be398c039903923da4ca49a991fd0e524832078c0a10182014403196030eee2fac995825480c7014403182a101e204862da87fb290a4c1428c946c81e303042dd80510496059403182a10aca0284b7782b1071e0dac17d859f0a1e380410180f1028a5832078c05101e238042cf85bb09da0e3c2da87fb06d6075c2c2851d09f20484731844d0c7a4ebc108881c82433804090810f0b7613b41b583b706a208449d7844d00fa054c0ac42fb8b76014412581650182018c15084ed014216d43fd9301290a4c1428c81d70b0a05d417d8a1f063e1ddc8dd91ad26561bda17dc7ad071e16d41b582fb088656249d885dd25322a2a17dc7a70ff6032c151968112550a861258051054205c406094850f6202841589125161243e450f86b30292398c81c42a180a2092c06080a105620bec15042038406284217dd4850f5a1ec41c785b50ff60dac9828b090242287c40e8a3727620842150c05104960304a4287ad0f620284158838f0b6a1fec9828b09143e110c40e93b12bfe46c2125c0a100a2092c06082b102860a1c19194850a4a46c2125c05104961494a42424b849605040a1813b00a20e3c05080c105621fec5848121076e0af48d8424b8142030415880510b760ba4276817b290a27a429290bd094a47f2065c5db0195054e43d89311dbd032e2ef85dd05464c3a062d07b205e039c85a40a1814203067988050814301441c780a101820a84b01859f0b6a1fec062822b075e2b440a940c5818a131c8278051071e028406082a12c0616d406581651172092c535831f2d8a3804575804b051a)))) (q (q (ReplayFast.packedGroup 6 0x1adc3a787510efe0d244a384af1bea0aa43338e8a895f0d8415c830f28190d1691d8883059e30bca898c848047008c1a284af17890b761bc82dc8edb45bc0f891a68d9b0d943fd876d2b7235ac36389e6895f061c13f800d00c60a241c184af13c623f4a4244af801a018c144858917ca150c2d185c11262211c43d892f247624b446086cd026e0a14a4287710efe0b8c0ab84af03e20c640af91b48ee32e3c5c68a5516d51b365b88bbf14aa2eea257c1bf03e23a2c5cf4345978a09fc0c3800d00c6008c5f2854306c216ec1a29485000a030487c855f0faa22243638810868b16242a185a30b8224bc91d8883125a23042dc8289068a554c14288e916da2dc45b5877f2db90d165d88bad14aa2dba167cdc52aa6321a011c0630ff61b3492f802317890b2e91d88831c810ae60d687fb06ca57ac1168389052e5a040dc81b70be204e4b0682b902c9008e0c380630d9a0a241678389001a008ca4288fd2609008e0318365061e0a242c485430b461704497923b052e0e243fd800d0b7616e4af795eb095e0a1411c8235059a0b2c3a7855f2ba2008c25b8771298a0d14402477197ee2fec2de8b8e8ca3308c97c8c1e89a3194426885ee8d9b018c00686cd030e2f945d287712bde2f223b8c9af03aa2f2a366c063001a2f942a185bb2bde0014060855f21f116f649888471266258c32e926b16463a2a284c6451095018e031800d0722142402d84d32e8e56f2284c00d00c62f9425cc589066b168c2a18a92862b0a5c1c38a63045a0d94b4084b8859f00345f241e195524252031c06303c238d20d9c297062206cc09c935483c30034031953f001a078402d8543059e2774496929b247224bc269800d00b6162419a8e2e859f16245e384d10b7a24b4497923925360cd20f0c281001a016c56381e085634adc09441e18a8607841408b9684bb157c528406380c60972154c1372ba909760c3825c8543220c497839c84bb2fbc269858904c2168c2a185bf125a24cc94d886f051209fc12e8c891352309212ec0bb2a820a146764063830e018a101c79129dd018e13085430b120a24031820309a2134c5bc8a95125a24bc91c8883294252b45dd827f04b9080e13f82610512169c2a185890b7a24b491c94a1040637d45518d208407098414480630406162415085a70a8616242de892f110624b491c95b102d2284c193810f29920aa46d48aa31a190aa61878297059e0ac2101c58904fe080a12ec7f906c22e745d68a472ee60c3caf58bf50efe512c142876d212a1fa403a86cc80c70a24130806309a2134c5fb825d16f1018e13085a70a8616242de892d24725284144806304fe1624154831512ae383c5518d26862b37d45518c1285532eec5518b9480c709fc130828900c60c542c482a18b4e150c2de892d24720a820fac5bd126221ec49988a7010e5a7457f82a904b207d218ac58912ae3ac45518d5c80c70d8413f85a70a8616242de892d247224bc3b88f3500c60c542848bf715462e82284d23b14aa289c5d64063a47614241ee80628ee32de45518b6c8a132e845238bfa80c7150c2d38063148e2dec79a8bae89730c4c3b6967f2e12178409c93cc866b1fd422b86e924e6532c2568509066a21d20f0c5890972078212ec25d15291d1626396ee89e3021c27846eba95a3602372ce251e12373a371d4ad1b2d1b3e63094ad1b3d1b2e46e890524591ace1c293328cff5b24012437f8dd60dfa33bcd0b295a305a32ac96b0ccd19466899553183d18863db900c8c23180c203888e8bef1924b3b45ef8b1219dc2f78d1714aa344a0f4c1e90a61178e63881191b5d0ac61588d5a84f30dac13c45d783da215202ac02900a915de2bb86948b6b131c58540a1898e0282163c2c7166908461b2821089970dec2654261801a09822b2c42725b9150603393d48a5f180469444cb826e2b4a221c40f0bad10de1ba83731a3d0ef61ba837717450d0e1a08369068612342b988110d96127c4959662876f0d5c1aa8c6287630d54a4643a186ea0ddc6a9439f86a64c0a12ec35d1cca24ba12dc25d0952096a1bfc54f299d0d0e1b4848d10250b2616986a92bb90ac633f8eae8497075489a41e386d21dc440841e18caa52c20a9c1d5031905061b983751a4d014641d876f07450036028827f0019018e5cf8ba12a262e4a006c0510512003202fce6d0d9d00360a096f70b7613b43ba800d278a014402f8063117205eca4a85b714e6092a031d3c52db65434b0f81e10aca002403a806280bf017c0a096f72dde02842dd84ed0eea00349e2805114f235ac1c0843702f62a9441597752a1a4f841e985590de2054a0a0c00d0eea017c028814103c60dfc15883b7077a22e2158c30f0741078e028805f0eea050415880c3001a54541d881e305924314321839f14fa2e7c1a18bfc873f00343ba8051073e543421b43bd828641221dbc77717d64cac8dd43a1830e0792006c00d00be01441d283a10b761dd45c483bd0aca1d141db8aa50d3e01040098474876f0904121856f0876110424c83b6877b017c158805107530e948d8435180860f4a15ac23503724d3a0a0c05114f2017c38780c317de050425b820282834bbc5f4400d80a229e43ba805f06c216ec1d083a50e1e0ea41a896f7001a13b405085b50a8202742238141056a1f4c30843b7814246b21a8c05f00a2) (q (ReplayFast.packedGroup 6 0x57ac350880c82ef150c0bb82a3059e201c176ca3d17510b3e51e8be085473a444038d9c82ef150c7128bc30f0605dc4bd427982d6003402d425d84f20a8c2a1816b02d20064011838704ba0da414b83131c3a59d41a78f0d190509762d3802304ba16346218c5f184e0ab61a986e929190976031892d125e24e491c888311be09747e4837729963672151c16b0032008c156967505450ab67118e9114da317a13cc16b0032008c0068e811c3e0ab428a416b830e0034011816b1ce659d4031892d247252846f1416b83ea05a400c8187004605ac167967500c624b4497923911062cec18a967504f10b3e011816b0a860b3c2c6978318c213743c185c5125a48e493942cf804605ac151c063125a48e473c878324e505ae62f858d152a24bc44194ad1b3a0c5462f8a95125a48e4748827f148e35320b4c023003200340b4858b1d263a142a1816b21b228f4ad5416b82d2061cad941698032003400381690046018c49c88df02d60e6c713416b8046150c0b583ad0517008c70e416b8b4e388c6708e9282d3061c00680230032001c031892d24725284497854302d239ec0b58dcf075a37a20b5c88302d62cec1d68c4304ba34b414b925f06ca000c165416b9c460edc7384169801a008c00c800700c624b491c94a102d237a459d827f1a3d05a60118019001a001c031892d247205a47498b3b054505a60118063125e24b491c8169167605ac145835f03c217d460b428b8046220c13cc27f0ced05ae031892f02d60d7c187829704fe531460b416b80c624bc44185a70d9e092cae5827f1a1505a64418c5f295a0d841ee8d9c8033006453a816a803309e40b5858702d2008c006871100325bcc0c38d972e563f2446e89050e8a56f200cc00d004605a40b582790e22150c2dd81870dee143c2af972b00320ddc4cb899b05fa246448286530a1a52dc1ea83ff096e112472642799f9a05aa101d4a1026e080a0b5c16b02d2003419a871082d705a401181871c3905a6b3a81690046003419a8e7282d359d40b481f50046018c497888302d65ae412ac6e318b105ae0fa8063125e48ec496923902d2008c0b582891c52310c71394a124a2373c3a7810882d707d4031892f1106008c144825c82d3008c0fa816902d61fe4031892d24720a247148e250dca291c14b96f11a5905ae0b48063125a48e40b58e291c4a291c1408d2c82d731640318931108e21ec497923b110624b446092390a8605ac74c8e9b02664944087874f1df637bc09b878702ae0b8c3e781f1051658da0b5d23b1106528412a94c9148e0c9c0b5810f04f20a8e13f8d5084f349443a78efb0502347a12ac35f1d2e0f746f5416980c624bc44186cf04aa05a212ec6eb18850956031892d2472291c497888318b252b41408d0a8497318c4d78c2683eb00340118e7283c30c4c513416998ca52b46d14147a90a1d0478a410986ca0e1c189829729ce5c2416696812cfe0b1c2f081e081971fec3cf827912de2d342fb960c80eb0cd402d40638b462b0a011c07500c6075401184b9001a001a053d2712cc101ee1b295ea80eb5df4011c0a70046092c0314023801a018c011858904c2150c26985a30b7e029c2dd892d2536245c498887b02d2095489a84ed2bde07d43e0838f0ff64c14370807b054a589c42b85fb03721dbc8ac888701aa05940968147256601d4a42877f0af214449038021206213cc041893e80f71c14370836b00f609842d185b9071e1fec006888701aa05947a0810901960a8c36f874b28da09f40dd95d683eb150c2d18d2f0b12134c0fa42558b721c0c98286e12a063cac68d82a9050e324a0b4c0a7004609842a1806302d216ec269800d04b905a6381858904c2150c26985a30b7e24b494d8169059e095469b42cf8e061c542c482610a86134c2d185bf1262211c43d892d122e23041678d351a3604dc1548f030f0e0b8c74585132e761d5c8a642cf8b1209842a184d30b4607d62df892d253609520b4d1350e0609843fd816904f216242a184d30b4616fc499886f196e594469741698e061c542c482610a86134c2d185bf1262211c496929b02d22acc7258d371b0e3cac06d86e10de61be4176960d0efe1f3474587530eb607d432a416984c2168c2c4854309a616fc496929b0e0605a412ad5ed1e5505a669a89af1a0d029e01182610a86018c2dc84d30b760d84053948501ee35ac97f85f90b4213b440887d523f903de1308543001a16ec2af91fd051213b2053c27f030e008c2dd828909da09842a184d300c616e405388e923fa1f748d640a78b1209842a184d30b4616fc497923b110624b44608255064e0ca405380f7183e13446118c210d6a527c4028c130e9e12ba07bc58904c2150c26985a30b7e24b494d89a918d5029e1308255065e150c2d184570b120cb484584f509e60ca4193832b06c2134c2df892f110624b446081692a66043c16780a71ae6527c69382b9061e418a053c5890a86134c2d185bf125e240405d89272a92181c4418169022e54cc22b893310de24b494d893913523cac06d8b550de61be407b80a70bb201fc42042cf8b12150c26985a30b7e24bc91d8883125a4a6c16789a90bdd09562c482610a86134c2d185bf1262211c43d892f2476220c496929b2b6219444d48f2b01b6321c4ff8c85068a1b8437986f904aa0bb440588092c1a) (ReplayFast.packedGroup 6 0x54c0cb8bf7062a2eb20cbc075072216ec59795ef077a16ec5d08bb117fe02bc0e5854301860c120a9c3d9014e054c03a81972bde3c1c6898a4d1b8d065e1ec80a71d62054e1c885bb00ea2cbcaf781530406345a0a9c5bb015e072cba3848c814f0f640a980a717ee127c5d640a787b60c845df85bb032e2ffc798948503961dfc09b84ad125a24e446088df014d12b60618062832f05dc130415387b2065c2568dc51a260e442dd8a4d02a6371a256ceb1093f3c1c03a4197832e01d424f96f71a2d127e03a8f071ab90f6e03a83910b762cba0cbc075032e0f6c49c88df24525bdc6bf43db80ea065c1c883db091b131cade43db8b76016c7988b2f040729346e6419787b65d1c2a185a31e0e018c2b48df92452080c09b88d910f63ae415481550bf2065c48743db8722016c7988f07149a3ae21ecc3db07b257bc2468d1904c2150c857448d8b1620042dd80af066a072a21bc69b11950f6e1ec95ef0b1620042dd92cd11aa237491c890500c652c40e580af07b50f661ec8df5076a09821ecc3d91e6216ec40081cb07bb162c19a43d9aed60f641ab858b072e235446e9239120a0f74a588d2087bb0e745e043d9900216ec1ec83dd06e60d5c2c587c11df2557479088d511ba1aa43029239120a10dc2d39147291a5d442e1854d0dc218c434d873b096e1cdc3b0868512ce28d449d4437873a2e8a1eecef911aa48e4a588bef0b163b3477c43db873a2eca1eccf3103960ed62d1837306ae162c79743b383e2423a197c34f065d0eb619f944c869f0d3c1d981f4869f102420a841720290d2610d8324868b46cc80381f122e90d0e815918108064072197d76520510bb6b2c976085d70bac8dd41e382064cc2050c1e3260a0bb438080a0865b5a0c24c83b51059074e0e983a2861f4fa441842fd92ce1d7a176ca050685065e08781fa832b06540cb88c8859f20bc41693e90c8a56243dd85192aa90b2e1b488a2855b0dec2d684ad1322208c1ea805b0efe155c29841d3870a074c18b85e12aad0a8e3cc82970ece598ca7397092e890a2e3808a0684bb0a5c16942558b2228520fad1cb23ee104481541cd864a1acc1914169ae5e296c57c4147a32a41c423591ac81ef1d6445840a1a90a051c3dd4075803205a40ea9135004705a400c81d5004659d403a81f50a86018c498887b17ba0aa41428cd480eb008c0b480190706028403a8bb7098e1b3407b416980ea0064011800d0b76072c2a18169039a09545f18e27147a3a4c26385c5126221ec154828719bd0956011801900ea16ec00681cb02d207342c580631272237c77c8e1c839b150c2d18ded1b9e3bbc1ab893911be261468f870304b905a60c385bb001a072c2a180a100ea008cad98063126221ec0b481cd17c60aa41428cde839b008c03a80a10b7600340e581692b66018c498887b0a860a2c2dd800d0396008c00c8075014205a409b85a30a8656cc031892d122e16e412a88e90efe14442798513260a0c643e0893110f624bc91d88c106be0a94abf9251298a18143b0828f12ce49243bf8157222e057c17182e100fa0164a01856f0c760de40e642558b7600340e5802300ea02840b495b300c624c443d854304aa0a2e5ba82a9050a301212ac02300ea02842dd800d039605a412a95b300c624bc91d92510e9e55fc35488830266043cadb80b12c76150cad98063126221ec09b8157125e48ec928957f0c0a220c09981112b6e00c4423892d11820a2c15480b300fe1af466e8a1910821aac3c387511d16176431782e285172f845ef8b870f0e3b8212ac5bb001a072cad98063125e006405085b906be0e0c9788701290a212c1a583a5298905a6ad98063125e48ec44185a31bda30dc5db95b7026655fc92880b1021e1aa43a7827f2c76347c6568087098e036c57f40a182d202840ea801882d3003405087110a86168c03a8019004605a412a8d791b4236042c583571379095638885430b46095409b8e1d06a60dcc79c930311aa15a448b967b0a2109566f68dcf176e162c1ad8a3d260637a4381843682d3061c050c0232cea0984031892f1106095203ac01900460034151816900b601d40f180a11272237c1cd8e1c80eb0a2c7e6800d054601d2145c2a3051505a60b4801903aa0064af782a30046003402d82ad0a86168c16582cf05062f8a167c5a30b1605aa165ce972e8e3bba156cd811c4a26bc71342a3830e05a600c8023001a05a415182cb03c60b3c62f8c5b1886150c15642cfabde163416785a305da05ac73c42ed859638720f1c341260a521438087a90be2127c0f142cf80b60b2e3fd83692bd6278c18794850d4a1ebc2f8848d03c61874b3342a3803257bc15142ad947a2dd2151c023001a16ec3a6855f000a558c87c427987b20f6c31b424b852e0ae41b282ca82d305a489a416b8a9e2a4a0b4d5b3004600340038063125e05a462c835f052e0c3ca628e7a82d30064af785b92b660034011800700c624bc44183890d9e092ca5682891b3a2ea426e85bd050a327200cc019004639f200cc01902d605a4011800d00b6150c0bb825d9bd2373c51e8bb682ef150c2d3837b0f22080c2b495ba82d305a40bb8315003205ac01182790a860a2c12e82ed0b4e0ab212ecd9d1f92237448280a1814256f20bbc27902d2008c00c816b04ba0dbc3fc94ff2a521d3c1c38177052e))) (q (ReplayFast.packedGroup 6 0x7a472441798dd238d202ac2a5001e0a0403a82a5001e015413380e301c2098427e838b0b76157c7538fa1020a54dc47b41058b760a94792800e80ab01d413084fd054a003c1c585bb00aa4c14a4282690e0e212c1b3835f0319015613084fd054a003c16e8231030e0c540d987b903d608c4a9b846509fa16ec2af8ea7217a041489282b7059a01540b890f92362052410c903880ab0584841879d00aa01b481c41059f4208c40d9859d06ce1194082817102f211f424091fd0b6a2afc8d8417982fe58bc9439598820b42f40f5836702c205e4841811f258e5ab481c91ed2362015410d8104862b0d9c2dd822b0abe3a9c7d081cd23610b7613084fd1d4e16ec2af83a903190b362dd83f3097e5b3a15bc4fd0b76157c753912523da142c90c428588a20e9cb3841d190d20742125c38b143e54dc37e823108e9080e2ef85db0f7d07ee1d2911683d321f491441e1892a171a0e7d2a103d1072e2c58eb0836b163460c4121aefe01d2053c58b1ab9008e1b488148023131c5cb400f8022343405381210022003c00c8b9b030e008c783835f001a09842a181cf125e24c443d8c191aba07840da400f80ea029c0908011173616ec0118a790b72003c0e585432a06061c0e7893110f606d614281b48047008c0068187173607ec0e78d5b04c224b491c8d5f0f0649cc6ac41fb8a9e150c6b241cf8b8a137460f8a951ac5008e01185b90b76003c00681cb0a86061c0fd858b00c624bc4988883247621ec60c824b2b6e04ccabf92510162043c354874f2c76073a0fdc5b9001e35720e7cb9b036b34841548c9482430a24053c011014e34ba008c011175600440538121036a16e41c781cf0406097c13080752dee07ec497923b110624b494d84c7056e37146e485bd050a329215bc4c704c2168c6d582b7026656dcabf9251022e044405986050ea236a452e80db0d5609e437684b4856f131c2a18c2f115a0a14600425f86c216e4a8192ff11d216e41c782218ff6586c117866884070a240e741fb80c62a542c58c30839f00440539135036b061c6c14121802204840da96f7003106d613081b50b16018c4969239039e29346d741cf97662cec5d64121814e00441448120836b080c5d84121974a29346c440cb8f0e209202fc33905b900460908011001a017c1af82890369028626380db0965017e03a93050b7223a414495890d461e6c1c787fb103a0d2c0c38285144a56e437095032d8a0c6453c8371014216ec0e5805f2f06018c5f4893312c6131439086530ade2e22050caa52c51017e2dd81cb2c5e131c3bf87c1235a5174031893312c624b4065871f0e4217f432988af06960dc414c81250a8616ec277848b07e65ac415b805f0ade0c5406d80a100fe097c09b81ce8197150c05080cb026e32ca050c0db2c8d004609080a7002216ec0c68367014200340dac38f260a5214ac48645045e212a0bac0d508e9028614380a0828b241450b40a184c2150c05096bd196e2f14065c0870629004609080a7028a0c6c00881970b76063413080cb2d8a1694b5e84fd0b7602642e0893310de06b41b38bc50b720e3c18a8b3100fa02c411093050d324ebc56d870c828b029c090828d002316ec0508f312bde072c0c696c5002205145da8dd71952150c043858b062900461b385f90ede19e42ee95ef1e6216e418d81fb036a0cdc00882cd02ea08842ae92b32c5e5924af0969102c90516a42877f260a1b84af796c50bf21dbc33c85bb031a3cc405081cb2c925d540dc9243028a1f742a183bb1fda243c1da43bb92ba58a21dacb83026e131c06d8edd142d05163b781452c850dfe1f887ee860b1e1c5e041218242029c1824315898e036c5648a16860b0ed418a837f030e01d42cd96f3191a2dfcbbf8c8909ba153c182437f862a0ed403a859b2de65dfc1be83bb149a2decbc1837f16f10eee0c383b5877638d218ac315076a0eee5268bc4876b38d418ac187001a0c541be80070a861bec5269783299d0c560068187000e150c5bf84c7060b036c2788285181d060e3c18791177904860538019024216340c18bef2962266c482922d17d25dfc5e241838242293478381832efe38d20c1c183045b150c13041838e1e16341ce892d2536293406d84c70b361fe42d285bb001a49b42af8769077612cc85d84552cd2060c5104121803204845f794b1133624142c6806304c1048609081610b7605ae144818c82431c3c18287c10b1a0e74498887b1266258c437892f2476220c496929b149a036c26384650b4a09842a1822d0dda592c54c84b509663b8c39084590bfa4d644a4816b02410c162dd858d073a24c443d892f2476220c526800d04c2150c11686ed0abe48520b5c16b050a38d2116ce4917f23b641ae95b70266202440580b1021e1d3c3548efb2c7638441548d0282d70d742c695bf125e48ec404874f110604cc087893110f638d45f78ced1df60aa46fd41638c0a1aea050c6bf0141054e1168162814f029c0a98b9a814f054c05382831ab5054e0a980a7060a0c5400680070b46030c0b54315801a2fc400385a306ea27845fd4305814e3b541418eb4832f0e3c36640a7814e054eb7b8074814f029c0cb858b02a60c145c98261076a018c5ca892f14920422182c58b0d964b320a9c153014d065e5f680a7066235720a9c2610a8628f2053c3d9014e) (q (ReplayFast.packedGroup 6 0x5212061c38d2905029e19782bd014e07d420691d0814f1064b9c40a1801a38b204cc00d0eee0baa031cceb0eb2327a02ac00d17cd00660068172802f1e3c4044011801a03ba007c18302890036007827f226a08b40088b0f001a01545d54011830e01546c1800d801e0a0404c800d1f92235446e9239120a0044050970b002d004600685a701323f240668353291a235491c94f10c62236c43788d7117601540088019001e200406187c10716029c05080e3160e37d4148878b098e1bbc03180c681c731fc04c40c79c02043c4c682ab0c1a24ec17e40c3872216dc05380c70185033600680991f92237448288d524721c44ade80c7898e0286b858be8801b003404c801102d200447598a3d17dd02660c3822d013202841ad82090d5201540088019001e09841b5822b01a20ba4127978b1ba2012c001838505610286719801100323c6405082608187167418f952929fe46b4a9e8619280211ec4e840a181420264bc58dd0814301540088019001e02843888e33014f22e40718143070a16742dd836f014e1e940ec84b12ab64f8455e953509ee272470092cf2d16125c36b86c5158213ba053c36f070a1674a9494ff280254f436b81270ef20a7c13b87ca81432f147198e2f0022150c26394ff0d5205dc7714099830e004471a400f801e028406180992aa6220c49780a68133033404c8c188143033406380110032026400781210b3605d42d380c32a2206d405086a9125e220caa99789183d05d60668099001e00446128d710b1a3cf2066c187018f026400780c7019a072c7e488d71106554c60c40c782ea031c0e580c3001e3f2446e8905014f0264053839c8397026469741758022026469c80c71aee162c45e8ba2818f05d406380cd813200446af40c78132003c6978c7f1ab1030e04c8b9a8143131c2e140998132293404c800f01422ddcb4395528143061c0508099001e52c44ca899d1106237caa98fc916e502860508099001e0df42d38261002200642a18f1901850286050809906fa003c37d8eed132a220caa98b768143061c04c85a70142003a061cbc501860e7a050cbe915362f1204cc00f018e02640c380c7001e03341ad858b0022028471a40cd818e003c0668187013302641ce892f0022220caa98c70819b16ec066818c81e7046463840cd81e603340bac0111e320062079c0c7002207a2066c0111d71031e0088bee814316941ba89d2813300442c68c7080230154150801106d616e4115838d0ff65214982827504c500460078011054101d61c795ef06da1ab4a4287950441005e0e5839c8023005c00883dd04c1005e13085a3001a005c0ea801106a659f403a8703260a57bca4286e10efe0c1c0618321260501d60ea800d2cfa004403a8a3d1d6101d60ea82610022030c19a401180223cc400b401184be016c00b81d50b7216ec5e2809900ea38bc38193052a065214370877f002101d600b81d504be5af42d185c11266258c5e285b9054a01d426e80a1071e1fec1b582e901a208ac95b81290096093c35486db0d921c7c2f2960e8143097c2d180750b3a1374b5e85c11266258c437892d25360a943fd82e901a20ad41ad92a51a5e1aa406d80a10dda12cc1348a80802f097c2dd818d03aa005a031c0b1019a031c0ba80f2802f0a0c1ad82bf00c60b742c5930117d6005c6fb4063857e0a0c2c5825f00b6018c49c88df07360b7612f8e30857f0a0cb3d896885073ad415a828317d90ad612f8e32854344d412fc27f04be205c03a425f84c2003c1508187056a0a2415f89af04be31b2150c18705ba003c637858d0542554a050c6ed1662028438f80b108aa1aa4b45858485bb16e415a828907060b74af788e925fe0d8411042dd85ba003c13082bf135e061c5bd42dd801e0a245fb82dd17f629e40c38007057e2df216ec18716fa131457942218b720882168c49509c6126a0a2c30517f903fe06d90a88023001c168858b1ba2150c2d18137028a0de40088a1705ba24b449880d71182245c43d82e30a22144c154815709ea020c07f4145826e150c9298145118d0b462d18d371bae036c1bc84c70a8604dc168430786a6150c2638a091a4e0dd406d856b07250b46168925285cf360c08c8c4485bb168c77542d1918a231c424891d0ad90b361d59484858f2ca469c83791bb102862d280a0857b14f41a742b7800617aa15ac2a5001d054e064815284f7000c15a4269890a28a2125cb1d025108ce374899e836706cc58d42318c964fea0f4cd5f1c6a0cc475941df8df61ba45ce41d99e9e54841848307213a077419f823307461dacb5141b38fea20fa0d5c73329fd05fe8cb850b235505de0bc8e2e82d3150c752411f83ba07f208ad72f02d2296c51189a080ab015403a4105880247a202ac2a5001e0a0402a40a98ae6536202ac0a9054a003c98287070716015497495ef0ff6041413481d881530154152800f0bea02a2078c7df05a102a623282a5001e0e2c078811502c254dc11580d105d2047c16282bd0dfa393c7918f131f6e028c019860d015206aa08ac05501e20c6489a40f1854a003c13e8055054a003c1c585bb020a0d9c12581872a6e1c4411580d105d2590408782c7023e575c37e86a9034603c40ef817f024609ec08a81b30dc23b8c0bb41b3898a0b9a0bfc6732932190c13d41779bea04dc2a18df502ee) (ReplayFast.packedGroup 6 0x54f4b5b832c817f0ad425a80bf031e2f640188b99179e03bc72e837501ee2e9c2c884b917b62fa41c88a01259a28ac83680b111ae11c43a78883050e04cc08782c9066e4b041919194831f02fc15a94d517d102fe07784b9031e376c0de8229017e3952114c1bd031e376c1aa96951106235c4c280ef006212e405f8d44837b2a240c78ddb01de397425c82b51caa39dc2d88389105e06f4729872d11a106f60188d3b06ea12e472a8a910b2641b423e81971b15063e1aa8373031d03be01882b5098a275c68e84bf18a60d540778bd1031f5a7c72640ef897e131472d8c53056a275c6ed839102d63cec29e855700b652142fc8ee90efe04dc5048e5f067627f46c640bfa6021582052ce6f01ee3642018c25109720ad41c580ef17b606243fd8f3317d227e46298c5717b2056c3f9818f174e497cb788ddb051e0dcc77c88d511ae2324441923b2b6e04cc543957f006202943558229017d063e25c8bdb09a20ad2077c4bf18a600dc26284c701de497c6c640ef98a613142638ddb031e39741b984d3003e235c91d888311aa245c46082b5071627e479980370b660e440de805b01de1364b1384dd0dfa11d40a9837889bb314c26c803706f208ac26e43799bb60dcc1bc44ddade20a6c29c41bd806e13740de96f089bb1e1c6c98a572b6e04ccabf92510b5204dc0888549016e02cc35586b10ea209e428944d3856a3ccc72d41bd851e527a0c7cddb098e549c982827502ca3d04b668165025a0ad41c585b3105a1dfc1b9803706aa0e6446a88c111860b840de828f2de209f415b818f193513464fa833306e639744eb8dda898f0e44263805b056a0e2c4fc811907365b6446c859310f60ca46ed89d71cba1524b4e827d19a1131e15a838b13f23cc472e8a911cbd131673084b989a212e42628e6f056a06241408c572dce350a25cc2b5096a269c5e888d7110612e415a8391098e376c46a92392942016c2698e5d0aae16bc26295c51cb5134e1ab949c898f2f4415a84c709a60d9414b89a711ae220c91d95b7026655fc92880b1021e1aa43a782d30972519c59044d386ae134c26883770732235c26cc88305250c4618887b489a7134c2688e5e89a70ad44fd84b489a30ad40c496f7056a314c262837729aa2f547b98e76898f396c262c4bf159e314a25fc189056912e6b4a8e4c896b062462944b38ae6136217dc5af16bd09de17d965882d71b4ca7f94d502d50036006827685db0bb4b1044b1a9fe5e3c9dc818c86f3396c72f89a51c990ce60c48a9d0672396c72f89b31c990ce679d85950b622a7462b89d71bb60de47989305290a001c370877f09620e6446a88af11820de409b8a0905c22e9c19c95e489630944b0d86a3290a1e6c1c787fb2c5e2072149c16112b204cc6c94169803205a2089c095013a01b4224410182620a4c08984f502010846376864c832f1d3c087833682df0d54b5f957f0e9e1aa4778945f021e05bc1084075832e01d21a1c07321910a862d6833e837f0a841a1873f037d12be06d81b487b312bc17e4329941e521208dc79102360ca419f4343851206fa14ec139053a00920dfc01917d104161a181bf020a0f6480f406380c633a2257c0870736236c43795f8895b0da40c244a188d64df433682ea893f183c0d4434f9b520464635423d869e08f438c871b24390c0e3bb800501820c0c86e448da332443c0a68ffe8917122c0da837d0305122e1bb837502e5121670e80bb188911f61aa8f01130911ee188853e85930d948368a2b0e9e0b2222cd129207a052487e4455a22240040a691a487bb156c22843bb8db60eea1d9c3b31f9642940f6909887670ecc7e381ef1f890ece0f983b287b71a8c24d43d9837e0ffc81943bb878a4d7212dd15922fa30f47fa41bf8686041420a83fd2041041620c84170209017e0df8379115e230402f825a86870d0c8c0841b080a478a0c7d485031e1f6c01043b5818e45721d4c431094109761b2825c873f0b4c14b8322873b1db4800438386463d74192436f93b246821b5c43b0d290da619e969686bf165c407420586be1bc4305820486c3186cad2435f8de20d7c20683f520410d7e80a840123850d3e911921f0e3a48121a5c36d0d8e2b6a186c59306ee269c45888d70e9e48ec066422f8b620d1c115822f061a520a066c0cd0fe10cfe1bb9518866f1fec15c924100f504a627c812880ef4fd403b943b2c190cd618d87ee8663156c2708b0c852b0b84317829512a50cbe00c805484cf099c85186fc85b3135416c422d83b219ac116432185120282008c01100a90c7e35a854a8633193ca23411f870a1ecc08f400d801a31a218ac00d2c890c1e0068d6c860b003452142fd801a3a32175c00d09bd0b8e006855285bb003469242bf801a379a15ec00d1ba50ad60068e588563003473a42ab801a355a150c00d1d550a7e0068e42852300347104283801a299a13fc00d1b3509de0068da684d300346c24261801a36fa12fc00d1b81093e0068ca0845b003464c4221801a32c2104c00d197507d60068cfc83d3003467f41d9801a33620eac00d19f5072e0068d4a836b00346994183801a39120bac00d1d1d05ce0068d6e82d300345e94145ac420f8c2244127a27e424489e412180ce593a070c0e1027101be1bb806e81df1eb497140e38ffa1ffc1d140cd82be3d44b5f40c782be))))) (q (q (q (ReplayFast.packedGroup 6 0x21c09b94a1057a06d41948174857b4004703911085230af42578291026e42a40bd91108bd7062419745e18c02225495e92bf12924c4c26a84cc8bb3155415845d58b2a50b22dac63d0d2a1a44a4c85790b69171625a84c31ced16fe8c79197043a171229cc539239d16862df821b0b4246b22e2c3fb200116fe2df821b0d0618542e29195082240322e2c21b0d063c5c2e891b08a1f143c2028411238d170e2e88977121a17061fd91ec8b7f1a0442844f38c7213ca2dec5bd2392404420291be8b7b16f420883fb23c116f680e83f7205116ee29694b48b731ae42388a008b6b26ac06193da8b4f39dc2618be88b431a0c33e85a10b4b13045f445a3881a41022d0c683097d0e7e1cf83248b3715cc80691ad080210648d193bd2369163689981fc8b173f6c1ff8fd48b13162c2c4840d081640122c5d18f2002104c8d345899ffa10648c94573a01a465420691ac81e31f94078456d8ada0fd4200901a8adb409c20691c68ad747548e28405203115a62b491d3083647622b4c4130822482a2afd1ab201610048d04553a01246a4200919e89a31344416455188460f322a7cc6f023236b2006c00d266e558c0608089098640c2006c4b70796176c1e68009266e4b8400692b10ba214ca2a6d20d083247f22a5c54b23ae47f420690388a97152c8e784172035152e1bc84112061151e04481568a87469c8c783f9232d14ce2848533080a101c9064539a0620fec8f34163a4a2058cabf4533a04e479c8f885d1083647b2273c431085e3faa271c4a3094a42b2148c4bd052105d625e817487b3060c27442fd853e0f640fa41b5897a09fa0c1c289030506ae0c3818385020a1c273801109c614e40c181ab180e122c1c981b503960bf4b74817487275ddc1c9835704c106d602a88d511b64a6c4378173183a14cc183417382e659440f4418380aa12dc1048291010e0a0425781b501ea21ac94d8c1d180e060a29fc37714010a863bf82a08a3314640da453989ce063228cc519052114ceb7482aa8a63180401a84c68a3319ac0c14063800a018a1eec0c707b9145604e84c12001144e02d84a1207114461c585b32ce5143e80d83f7204d143681e840f2035142681c903d0806409a27bc189002113d603693d4879f010c1e785db287900c60b8803089e7018416d897489e300241e8436f8a0a0dba089c113014d13be31095d1014d137e0c5805489bb1524aea44db8ab629fa26cc4c120610b661aa82d889a7282c1cd44d18a1220ba1f9c4d50d6a1c8a047c3f3011d133e1f98662899b0fcc33342eb87e60baa263c3f328150efe1f983be85c70fcc17143df87e60f7a042c3f30ba9008e04280228823104401144c58cbe008a209c4130045103e20780228117022c01144c3899e008a260c4c3004512fe26080228973154401144b589b6008a206c40d0045102e2058022810302040114417882e008a250c5470045101e2038022880b101401144038806008a200c40100450ffe1ff802287fb0ff401143fb87f6008a1fcc3f900450fde1fb802287eb0fd4011441b8836008a20cc4190045105620a802288eb196c011445b86a62132151c31305450a761c3829c88a7058417342f387fe0bca228c40b094111360f98610858f5dac163441d8a56116a165c2cb002110264c4801084f708fc13d42f383de0bca1ebc0e312b50dfe071883486f31024011434180b6544400341df83be2fa2081c1030682156c1bf43418ab60ce43f8433b87e20412081c1030312561a19cc44f020a1384ae843378dd233b2196c6e917dd0226044802284671974119413d8a661eac3a1953508be04f20d7c64f00f206ba0b4d70d02d2229482542b58a163f820efc1df0dda2e8a149d40108c50946a9e92b084531074114814b029e3f8a114d0ef218205347eb40a7814e114c01142118a9239ca102c4cd004503ce0798c32837b0f5c011418f9d6e1d646d7400f801e2f92095ce072ce20612031c7770256018c86e416f9ffe443c0a490d282d303ac0748fbe811b0234011410588a2041401141159e32143a07bc585015a0612077c44d040a008a065c115004502964c98a86804702940118e18814b062c05240bf81763442052c28902d100c69339612804713140528e5f017e397401883750046029425f8c570732236c4b188d72476220c62995b702664944abf80b1021e1aa43a794bb17a258ec1088cc6817f0ad44eb8ddb00620dd401180a5097e315c1cc88d910f6235c91d888318a61c541c883390a7a155c02d81371cbe2f4478f95d50b263ba4149816f198d00c615a84b50062008c0528d430736235c91d88830e2a0e44adb81331cd64944abf80b1021e34243a786a91515029654e82b480470ad40c480231cbe396c0778e5d031e0dd462980f70b2602941aa84c52602376ca4293052cc2504c3d687a70dc21bfc5e88d8d01620e8cb3c82230195029605280bf056a131401881bd1a81029605f82b5098a0e4402d81bd0149032e1ba88d5115e5792052c3750046314c26280ef1cba2f540528e6f0b264b348368a2b08fa235446b874f0d52043c44183372b6e376c05880db2c76032c66640238046396c05f82b5098a06f607785611e75063e0188d3c8047131498080311a3a314c1aa839311ae220c72d82b5098a314c1aa80bf01de139440a80230da2382c1a0833d12b2) (ReplayFast.packedGroup 6 0x16f617484970af60ca20dac5bd036a16f42e9901307ea407a2ecc3fb206d17568f5856b082240922e9c5bd080210348e045cd8b9a46bc1fb91928b9b0f541fc85cc8aef466c8c6840f2331146e34a85770af2146a2e8c0e917b9170e86f814b222d17062e184150b81170e2e183fd06f2470a2e1c5c32395173e20791f08b9b4644201918c8b970fe41fb920c8b93100c8ed45c58ab62fb22e1c3f723c517061028403081e46fa2dbc2eb0cda5c0a2d2c4bf0b4912ee25d8bdd099239da25dc4bd09762fa22bcc6130af21faa2dac4711ced081610291c923820ffc8e84205840a47841fc91f6840b0fd420591e88133081404c41f583ea02622d9c5d501310d7e1af80988b6316d404c45afa52e02622d3c5c30131167e669809889b7136c04c45118a2202621eec3dd0131167650d80988a6714cc04c459992ee02620d7c1af01310ce619c8098803b007404c4103820602622cbc8bf013116569ce80988ac7234c04c455d94fe0262259c4b301310bee17d809886630cc404c43bb87760262117c22f0131156e58680988187030c04c42ad855a0262145c28b013115664fc80988aaf243404c4555951e026229cca770131146653d80988a2b1b9c04c450fa9060262286ce57013113e679d809889ef26b404c44ed96ba0262274c8d1013113969c4809886030c0404c44e1a8420262265d5c501311306ae38098895f535c04c43ef87de0262256d3490131122e9ae8098889f4a7c04c443f8b5e026220fc55701310f6e2aa809887b3156c04c43938b6202621adc5b30131062e0c58098866f139404c432f89c20262194c5d301310c862e78098862b173404c43078b960262182c59901310bf62cb809885d3165404c41d583aa026216ec3552df10b2e2e48098857f026432485950d820f6c1d142bd8132165431e93af0b8e1c32158cefd0556260c7f442ab829e0534861429fa1c644640a591d0852701b4864419d833a0262148c5d1013106260c4809883d317140f48bdc8197113c0654283a516131a13fcee51dce3bca134c099020a12dc29942618d2a1684346425f8f32555a127d3bf099d08b68209203080247ca0bbc9811d11017602e939a81430284a6a8bc506da165cb7b92951c3a1aa45b48e3502ee16b41168c45017e23fc4839239111656c41938820845b0624050422190da56da104c0a10b6604b409b8185070e3742102c4f9143507d61b688d3252a26c43a08a0283d308142d341d9866e339a0eac1bf03962434209920c8397106c20891da837f143481c41b5882e0ff41bc900e83571a542d09280834b15b429c419d8ba203ba0c6c71b0c520bac9df84cc82eb4e5c9f3405582ea1a542d0838d250201544144187a41a5dec8f64175883e168434a4173871e0b2a08ad1b5232a0fe48d140ff8b560cfa04cc099065d034628791d70b8240e205ac07301dd0266144818d050e004202ac63d27b61a3200cd70b0dd249d2008c189002202640c4801901a2015424c86d5065d015600c809900aa0ba40688c0b078e4d4496785eb05021b545309669095901560c48055098206240c3801900aa022404e809920020c9418e832f070e0ba406880550b3a061c78c82810daa2984af78321091650b424c8393009a236c09c886f167902660c48187014206240c380550132027404484b71d12403406a831d11721c44250855d207102660c481ab065d006627b8189056203fc05a88b90312015404c8aa50502006204cc189065e061c0c480ff016a05cc0df81a5064a02647ba81430b6e0e1c0ba859f022a54a407780a70a2e147407b829282eb061c0d28325031202d40b981bf01fe22e406a805505fa50540ba40998312015400c819d013106960c48173037e06d40d241bf830613b20dac685065d069605a80ff02e615643d28abd0286062402a80a7259e12f411441738312015404484c309d22cda05ac18900aa061c38881a5010e02d419281b502e602742508563200506d60c482b082e706240c381a5016a0c9419781ab00aa021c8068173087e010c60582e5024505ce8d69195028e11a412491b6816b062438880ff030e02d4134827f065e0a0c3e0816b2bde098412f858f06ae0ddcbce87890f1a21fcb4d8a2b0d3603d635b8952816b062415881a50e2203fc2f58187031205ac07a8055097a02d207ac35306b60a7a05ad5ef036a0a040b595ef0736236c43788d70202021c26980b9016a3a240b981cb0b1e03d435781be839719ac18341bf8736235c91d96bf0d6e1d54bce878d2dd203641828636836b061c140851881eb021c0c3858f1016262c4c7886f11be03d41cd8281095d06960c4832f031205d40b581f482eb06240ec824f030e082407f858f02ea57bc0ea839b24ae23820bac18902ea015207fc187031217ac38a81bf01fe082412781d904420dcc1cd858f11aa3d8446081d5034a1c442658a092cf607a20d2c0551e6205d60f48281045903fe0c485eb030e0c7402a808702ea0f6407f8291036a0aac15e84bd03961764b6d81a4857b0154552961f097a19840e542ab863a015404383d901fe4004b0f90ab05550a4628a8054836b0a042f540ff87b2015415f84bd20020a0402a82dd154a03fa0bac18900aa021c2f58715037e20040c3831d0e220f641408291062a0e4c46a88db247221bc0ba82bf2bf60b720bac3d900aa)) (q (ReplayFast.packedGroup 6 0xc74703802700020a94286835b0652161c141829f07b2082482c42838c1e0a0c1ca43d98c064c7c96184ce87af1a140c1816f0892029c036820309ee0cf49538289157e0bec18e817d10761dbc1a3c2b307ad080e19e868502de060c10187a1068e029c2248145157e25941f8869f154a59ac39e8368868f080c3d0868503060d1c2ee861b14c90d1e101801d030651bc3428289067a1f5c0b7835107a60414415804d07e259ac8998277850e0c72101c68502de060c1018a4b06b6132c1a8827707a50cf60b781830ba605bc34287ef0aaa060c18282e90aea0fc4277833d050e377a19ec16f0d0a1fbc0c182e90aea0fc4325855505da0f64b358347067a13bc036869f26f629021ecc16f03061a142ba85550fde0fc4277828715490ece8d7814b2225082609b8209282630e212dc3b31fda096c28380eb01d23ef21d4c7ef0f460bb21b3c36723da173c8e343678b9617248eb42b588e22f145bb8bed00de2fba062c2b5018a03a40768fce856b3f0c829814f2101097e17e858a842f05bc2ad41e98c561994992806083bf0a44900417f86b606120b7c291001a1f941ec841f02de0ad40bf92012062104c1f491ce82ff05fc1f4817482ff1034205903c82eb406c20c91da82df0a4400687e507b24e7c26b40f196fe1e445b8400d852203c420f83d907525dec00681a50752077c00683d9083e01a451f809d27a60e1c10585a10cea165c12f847281e3107c1ec83a92ef61f64006818b0936016c04e868701e21a9c0f4816f02fe062425a40f18752126c1ec809d0cea168410b87df03be0ba400680f12cce5d3c0ba83672c820e8c22e8171092d126e20f83d907525dec00681a4875300341ec8589083e0ea41ec800d0681077e1ec829103be107c006977b0752162215ac41f07510996890840b225107a6888910f07ea44320efc3d9001a0a440d281df05220f6404e868703d246b20efc3d9001a0a441a041d38522479a0b7d0d521a20fd4869400d87b21764148816f266e4b84b7688390a460624006416f82de0f6414885d9033f46b48da83ff234505be17f93810c4205bc75683d90c2a062c0be817b033e526434886430799067e20f83d92d823d04024861505fe1f6418a82cb0522176433a819f0e1e154c0b481de833f09940e9819f2aa905be337841f07b25b0402487d90fbe0c54148816f1e821cc424d80a908ba27ca0b7c18b083e016c9c083d905fe1f6414885d90a86157c15a816e8bd713ec24845d9883e0f641f445d18bd6447225ac34f096a03022ddc3150b09168e7ec8fdb08063f521f3c45d08be0e8c1f380248b375c0c94583948b1710fc1ed83288ad3068c2724543960a10040b745238b16148c875840121e1148e2c585f10832439a1e6c9c705190d061a083cd07ea102c8f84341a39e0d0490044f18646166a268c39309a1135e27885ef09ae100481e44f1a402479c203903089af0ffc2f743f9813a166a185c30b0a850f368e791c707fe476a1a0c3f923cd0c2e18583f50816466a185d19307fe46320ebc7fb09ae1614aaa81d7154e08b61e2848a8047008c0e8822c85b7074401182db204640b41ff903a85b70b6c20c840123dd0b6e8ff840723c907461488023208247cc2029212833f4cb420e85d88047008c82081d10822067a0e8c5a32405067e148921281bf11ac2e840238616008c0e880df248a47741e682db28ce067a16dd245230e0b6ca449361224e4894030889b257a0fa421f851702921244a3390fb210a4584a3880290bf6176c0d492b1054a206216dd245230e0ba4905841723fe11e4128922505b6522c1a08507224d0b6e31c843f0b0a14a489382db00c2227c49281490f8a43eca2c921a879b00cc8ee430b947247720e8cfa31efa185444c40df8046405c81d80338c2a13c495c40238046405c77a8033206a105481681d1207e51647ee89b705d211e4128922501be10fc2c2852902963f920e8c033206a10548168ef503a2489412cc2510c964ac400483cc84a30ba423c85ba83a300cc81a8415205a3bd43298a3905d211e49228ff901be13f421f94670b0a067c29480811fc9037e1a0948b0a0e3f92019ca3907d2519c7f786030a463f9429092250a2e107c21f84fd1dea194c2488fc1248a00cc7fc819f00c2226c95e81a9054a020481f924d04a102063e181d08047008c20c82912405008e2b4841b01120204011841923f2037c21f8f97248a460c12c8839079a43dc005800902920c2c19092c52245096621f84fd083610648fc8f97011a02241748479066e16142968be90a52489423a912309e6052439d90f728b2484206fd2f3230618bca458a591386514489184892172483c83f82590146037a1f4d2b507d2176c27845698832194c2b482912399154602185508b17162c7eb45f78316016a061c0c30e1117c620383ff1fad17be8f88419204d07f619281fd06451636192858d06450ff61fe91fd207210048f643fd87fa105c20291e687fb409c1fe903083a31cec27940df81be04bc0e840df832620dc43380de8bcb04b417d45d9818649fa2eac63d04c1072e2f2960c837f06fc0e5920d0826475a2b5c5d50ad60fdc2ec40c3ac1a030c9f445eba2360fd4890445980fa51f420c84588b9b1b7c11c8a628aef17342bb45c1a5c20f2c99b83cd0bb6567c08242058b8208122e9c35b0651) (q (ReplayFast.packedGroup 6 0x190421f82830c2e03c40118261004603da141c69304b61a42078c27b2572002400a977b28aa491417481eb2b16165424c80f107ce07fc309828905064e642c683f884f707ac142977b087e09ea142d46703d609dc9228020850752d49b0843f065109ee9de825b261909de036943e84d74f5405342638972151a12dc16f0995095e0b78514836b112c0da4231a46a39f2114c1290b39082e317805719964f1c047420985d2038c95383a3002a117451042038bea308a100c1ab0baa58320ffc64104c1073e637877d1851057e10485dd27b60074389412786b61572031c06305d2152427e81870a02141c282813706b6062c0c49397039e07fc246836f1ece00fc9ee95872e8a07ac00d858502be11248cd847f233a1c7404284911292251c83492bd2492069c44e81271e5a45b20afc15f04160a746fb41ffa72e4aa49fc82cd061230e46e889d51bf5073e9cb91ab2552465a031c54909fa061c0e785010a0e141409b84ff03124e5c3e88005054a07fc22a919720d64f742b2825703d6463c8d380350c0214c447188ed2492210c44e81a900c645ba0ffc1890fa24e5c0c5835b09fa075c83492a920dd075e0eb8bdd0b8a2ddc5e2846f08ce11b40ad88aa83af12140eb80bb09aa31b40008c6a83af39e462c8de306aa57bc07f8e7c839f15248888189021e1f440029057039e2f7462c80ed284a39e42048e7a839f11ac237910d06c244520c3cadd030e010c0e783d10aca509c9bc853705fe059445c87f10d2d073e25085f6830f061c20783f7039e052c1d983ed221d073e0c383f7081e468c03693e707da435a0c3d10d029643449f3806d271e15da0c1c02309d5034e0de818680470cdc0c181d70312073c044808d00fa4b840ff802301a64e5c95d85a68047060c19b81cf011a02240eb81ff25c201f439780232ac24c140c5818917ba03042d782b50aad07fe25c8beb0d0e2e22069c183039e01f40eb872f00460a440c4833701122f7487083fb08e243a482880d32575075e1488183039e01f40ea8183066e073c148807d096e28e429941cf8306073c143809c839f0a440c18735066e06fc51c8508825705bc3f541258b82029a08ed77b01a103de0b781eb013a047407b85b111d603441d2924f248a09ac11595e681ef07ac04e80f7023b05bc0f581d502de1f8428d945501a103de0b781bf273e23aa078c16f09c901be1af872924d9018e0ff9158803b592400e405f891e0f4a00ece0d00be00741ed83930e061fec0c49485071e018c0c283152cd220ac092950701ee0394033862080c70e3ca42818900c6017c00e81830e6e1c0437f800102d603c41dd848b02f60e8c21e81e30e9205a415b806e81e3060ca42841d003a1cdc37f811d001603c208ec3930ff6118c2dd40f1830600741ed805f00c60a1c0b582cd03120004984817b286a05a4b9f806fad620c0a031c189030608dc122824102d600741ed87370e021bfc1c987fb000252141c7939309a21d243bb82630746431caf080d280bf0a24000805f050e08dc1c1405f803a0a243818001050e0c8c26082f707120f6c1c98185062a59a4a8381d6803b060c14483930e0600041948305290a0e3c00e93010c66017c1918abf04324cc408283f10561017e0c1839306520e3c39b8703003a18cc98084b3039e52143d386ff12560c1427c84e900020a1c13d806f00be189410083c900c658647f5406f910a377c19d816480bf1ddc96c96b1014e00fc089401d83061cdc3809659059a04147318287012900060c1816f0d0a00041c984f91e620a2c29c95ef2cb20bb400e84f70e6e209c1d583dd025608642aa401dacb225b4b1040018002060c0b784b3070e556c00e855509ee0c5c17b805e803b05bc0c1800106b6132c259955b0d0a007418983a8803b01bc342816f000205ac24e8317003901be342816f030600041ad84cb0966556c2ed82ec80bf1a140b7818306b606141188284803b060c0b784b30d0a05ac1ad83872ab60ca400e9659074e179c3d193f909ee0bd43bd401d895a044a000c68502d6060c000811d00de162c18284df01e21aa439b86e1003a2dcc5bf88b716f9007600e8bdd00be2ed429f8bc080bf05ac5f6801d17ba10fc0b784b306ba56dc440888324724a6c46b9661179a0dec2d68457050e0a0441182ad17062e5c3bf85e500bd03c6000806f003a060c2c5830509be2f740b580f1178a2fb45168bee81e32dcc5bf89bf16f901be08e800102d606240c58007178a2fbc5f685ab06ae01bc078833e823b0624000816b17da00045f7816f03060d6c1948587099603141ab811d16e23c843a782a109ed04765dc89fb06ee2f74058816f03063c8450a830d145a16e43a78bab021e1aa423784f706ca57fc8e7946f023903160c58bc4809f0b8c48f84c680030a04342816f03060cf410184f70002187c14181050512013c06283e102fa09dc41d8346809f060c0b78001040613dc30f820905f6013a104c82b041103167a08208809f05ac003816f0d0a060c10180010506041495084f70c3e0a7c1e38acd2cb2013402780c50bce08a412d877b066a12f466a429f82de060c10184f70002187c104428389ee187c0c1816f0086082625685d28003080c27b833d0d0a05ac0b787c103061c54053844900da027c1eb862707c2001c14482c7157e2594a148aa527ba) (ReplayFast.packedGroup 6 0x18042168fe9005e0cbc89282ab1e8e002c00480450096417488381f3024604f40839130827b14b4954412380464baca95912d22561c5c2da41078c561f1c66580fd87d6252207cd12501f2159488d840f07da44a207cd1251fd2104420d911b2252026e04d82b081ef142c281912481c305c43e8407b88f21d0c30f806f93d61612023c34105220d9a00dc711272d001e02d8301000d005621f813c8007000c0938015008e07ac037815d0b62583403d8be9065a062c00a800300de07ac00d8047011a0ff42d8856b206e121c25080f700b501ee04580030316011c289801503d6011c037815d0006006c070807b01ef000c00d801503d6011c037815d0a6e062c2d880f70c2a122427086910c860a3411583692e4503de00a81eb00de03dc34a40e1802a07ac03785b10316000c023801b2af6190c0ae853702f605f41e6407b80f606d2037c06f000600540c5804700360414065848709120382078c4a100b50386065810509c207acaeb836501c2022c28440e1800a2fa406084c50b4643d420290ea80df07ac00840158006011c00d801500dd01ee9a29733015101be01183fc802b000c093400f865e03c2001c047003601bc0ce82910316033c1e2806f02de011c0f5800f002a000c6058241046a58c403d82bf064615ba00ac0cf06b60f141ed81eb01c203e41379307057e071c00a85ea81f3003c03795f281c301bc0238020801f033c0b7800e819f01bc023801b09ad01be0c581eb019e01bc085843f004605bc00d80e127765ccc31f873101520fe429d81430645038606781eb00de006c02380230349033e0f5816f0d2a062c007406f804610ec07c400f83d6003c1918325052e0cbc02382e9051a0e14067943700de160c2cb82490b2901be0f5828d070a0a5ca1b857d01fa0dac194400f808e07ac007828d019e01bc1e383c5020e0a341c2915d0d1e0f3431f80e10611041e0f58feb01fa497c605406f801e07ac14680cf020e011c00d832f036a03bc2f9925f031201bc0438302819f0e14197826f04da07740ed8ef702a6068c1d1822d078a033c2ca80250b061d1a083c0472019003e0f5828d020e07ac197804700361b0c1ed827304de003c7f58725076a58f4287400f8036011c137812303d60cbc36183db04ea090413d8243077605a41b5870b07862fa41ce8345001e129438e90be824707ac7ff916d03da07c489e919b0c2e4c72083c32f008e006c0838fff232e467c0918145810e2fa2091c71b0e32466c8ce8243128244f40f6916c820f0cbc08391a909c607ac7b7828d008e09b4138819b047e09ec1e382671815041e19784a32359011e1ad81eb008e2a940a28185020e02740c5838702de0c8c21e84472c3e09ec091410783d6041a0a2c1eb013a50d41e3944f09161b540f5804703160a3209cc35d1c8d047e2a48eae821705bc2b040f9800219c433d811e808f07ac06482e9013a162c07c81eb013a03241ad838b008e14440c280691c0e50d48a283c70932165c2c1810b0456091c17c81228217111c2de404786b607ac04e804703d6019c8a2826d024603e60f580f9020f049c04e40f9874a07ac07c816f03d60c8c1928297013a10f4064803d0b2e160cb7840f982de0c8c1658385040d03c6174858a81930cbc04e4047888e157200dc0f10036108c093401b81e2032400d8047089e15ec2c181070aba193c0f5816f01f2139a083c0f10192068c245401b819203c4197801b084a10bc2de401b819203c40a283c5020e0f84327801a820f0ba41d1845d05a1006e0788001051207ac0a28277008e3fac19183c501920f1c19782e900365a0ca1682090c960e1c09c81fc803703c4000828903d6051413b804701fa0f14064842309da1dcc1e384950c960f94083801b09f6042a083c1eb1fd603f4012810702170d6c24741078646042c08383ad073d051607880c9008e122cb888021089e15ec218855c823f0ba41d181e10d1d0326078832f0192047c320842f0ad1047e0f584f50192011c078832f05d2029c1ed93f90492171c08f801d2c62191c1408712823f03f47f5816f03d60e9411b8245039a0a3207ec0fd04fd03260f58277008e03c421282e9065e033c0648423078a120408f93f90041047e21f970107c6038c33f40478482011c0788423065e047a086c35b0b09011e0f580f10516094c197814507ca011c8a280a6808f07ac2ed83e5008e268c0b7810c836f5724638410d83d60934227845f0afe062c1928323036e22d417789510049011e4d1832f091616541a6804704d6117c0dd816f004a0abc11d810d05de0e04191414581e20cbc1458253050a0e8c0f5832f0c3a122c0a2816f0372062c1924145828a09aa142c2e905090a2e19782e90c82109430b83a3050b11742e3824d0b2d0a0e1ab8355187d094e078825308620f6c9fc856e84f7090c120848a84a70cbc120811f84865a0c2ae40f181e20a7408f924503d63fdc2b7411f874a0a74078827b03d63fdc08f828b0522162208fc1eb053a3fdc078827b023e05bc0df411f83d60a747fb80f104f6047c2b081be823f07ac1918143053a07ac19283231fee03c413d9245053e0a0c142811f1476094a14fc1eb064649149b0838703f90a76078924503d60274010428b83d6027413d80f1037d0a161c281fc8507029c01181eb051903c613d81eb2ef6)))) (q (q (ReplayFast.packedGroup 6 0x7cc07e8944806b00c401591290052448403e800b09c2032a019c029224203e40159129081e100c20d911b223a0f3c7f4402b80524484011802b088a13aa018c02905224482015c0292242008c7a384eb0856110456e821b03f60a34015822b0fb60d241b281cc80574474898853701ee016a014c033097600d488d803d0052109488e84a30e5644b2014c4b7006a446c01e802b006600a488e810509461294896908d06a2176c13a815e805344a4022803d006a446c2138fe90056449401984b70e2a0ac402695d10062015c897905d0bfe1f240768029010a082c4a5910b122206bc175832908de25b48954045806612ea01ec033006a446c01e912908320ffc20a8fe9223a1544892403d806600d488d941914723fa4200911c806700d488d803d008a00cc88e84011fd2129c024c21f222d00ce022803d006a00cc88d4045807a00d488d912908320ffc7f492dd223900f601a911b0056049a01ac03d006a0ee425b840d0ba20fb47f4403d806a0114217911d094644b401e83b9096e1294846872b04ea0af2022c0451fd200f40078465006a0ee425b855d036a13940d78b112216423407585d70486441a022c03d006a111c093403d8976016401a8045007a019c22384b7096610cc2ce912500021a249ea905d08d6084473c404580b20de40249124807b423421984a5223900d6894803500a6423406f905d008a00f2029d129006a01640298319221618bc03684bb00be1c5482e869f212e07bc8834053806a0164894911d0c5a12ec38a803d0946129482e912d211a425c0f58275154900d625b826522520ee401a805320ba12642cb80ed01d215ec22f8fe9211a1574121843100ce0394883911d04da0bcc8854053806a132401e4035806a01e401e4035896e0994007846522520ee482e84990b2e00d49be845108be238c473871b10c244b4ac7910b0326023c02980a7211a028c05e8833022205849cb90c2814f019c05a408fa19244742529101211901e689480458e3a0924895403d807a011403c8bdd17d211a4895805f211a12a4393912c80f300f402291290c0212dc13284650b6e441c0078465225201e484684a5223a01b414993d5225a07ac0c64079841e1502022c4b704ca44a47f48059005e1194989866d05d500f625b826522520ee401e8465001e01e47f480ef005e03ac8468343225a18a429793f9008901e625b8265007a049c25b82650862447425184a5225a423403390c6807b12dc1328059007a10c488e84a500f100f602c803d096e09941dc844900da50a488b4079a11a017e0c4897c80b33fa402c905d00be03ac84693770562016482e80eb211a0904883860f26ee430c017840d02de0f6c25d8087003a0a2425e805b077e23b442181a9054e39e473e8c5d1c39017e7f48bdd08d244ac02c824920b90166076846b17b9012625b80490aa2446c1329365222d012625b911d0ba20ffca0c9128808b07c4885402b887a3fa4211911d086a44841ed8f470596012401580ed01d641748468491094644b413a9669030213ec3a59392805701241e28423087a10ec21a876508ca3fa402290c300560b2c88e8059225244847a384a3094a44b4846807900be44ac38e82eb04ea24545f48859003a023c28f800280f3108c88e84352242129484684a3225a01e413a966880f315fc21d912908464474316804908ca10d489084a3225a0b2c18a83db2a0e13ec89885e70bda1d0c061912f0e2a17fc3e1824f05d5012621e8fe90846447421d9129086a4484a379107094a42342268fe901da41740248189267d011621a91210846447421d9129009a01e402280ed01d641749bb908c80f30134165843522423d1c03c80ed20ba05c41d7407988ca108c88e843b225218b421a912100f244ac2fe871d26a60bac8838913129e13340f58f53222d01e602682cb1e8e123c025c1892e890116a3783d3220e186c9a9871d2255002e7f4810708523fa4892814f21863fa414891250836012c898864b0842446c197803120ba00a47a38add060e0c840058057008a442c3178443225e1d0403c852d28d6161203cc1230d3a02b4895908d08e2039c5ee4045809644c403c893c80630114018910b014e10a492240a7808a3fa4892841b065e0382022c0ab02e2194c05391251fd2448420c804500ae0484885813d001e124c9cb8005255244ac8648b3922621c7439b87c7023e3b0a09ed1251fd210649bb95d115ba423489780eb0f9217fc105802d0c46441a090c171035e15743e840ab9fd2448420c83db01564fe488540aba2421064211911b005e0f6c02280570ca63d1c3178315059605c49cc87d12e8a11942c2852f219202ac11e40319fd200c4083c41b01f30a4489240319fd207c4317832f08521084892911b005e110c8978add058a00c2025c42d08520cbc158804b01c2417202bc1f303e2441c88b910b00f2079a025c429085a10842159129224a1f1c1588fe901f2015c0f981f1220e445c885804b03cd015e2149125085644a4183842d0842446c158862b0efe3fa40178443225e015c88593f9036214d456e800b058a04a202bcfe9005e180431591250f8e332c4a4894724924af4221912f0562015ca0382d715ba07ecacb82c5063a083488340f9a252446c300802f024201e4846910b01ce07c4105400b81f210ac89484212236) (q (ReplayFast.packedGroup 6 0x519200cc4eb0249001e3ed8019043616c4b068527005a13ac001800727be16c404481d9208500b60b793df003500669ef8028800f1f8400c80070942194c0b780d28033137c00c402982de008c00d4019a7be05bc00d818302de4f7c00d802317d2086c29384b71e62194c0018b9100322e0a012c09301220092013d7450b39004e1aa81388017009c8d88009084e009c0059195085a46b421991b500da00ac9ee81eb007e004c34f942b228645e431780630e2200ec3008063000a2f9415285e10351009e0098009085a01b40058027029600a49ee93d521e641541d2805b026e152428384ff0a020d6c0c4855d03ad00a60048427085a2afa013c009084e10b455f80090866483421391d7085a47f4009806d00164f74089914527aa43e4013915f210603ec0c8937d11c60e9402d81351066028c85e83430632485431a918480270024216806d084e10cc005800f05f6004c9ee8113228a4f540148027005623bc017814b23fa475c8af9083005a4612017d0f321ca432c82a90cf005b12ec235862f03de1c5429740138012024c00991b100da50a2009c00b001210b4219842700da003c2c58305012600bc00982fd02961f24019802d0fa200c40a3403398b2587473d4031812650a2009c009012601b42198013005f50a48da401383d6002421682fb001e13f40368427002647f48eb84bb0e2a02144a492bd2362565c109915e8027004c004402da852170a009c09303d6004ca149194802718040098ccb010a18bc38a84bb235a23bc8bf4013929a2484171400980124e7c0094029954243f2009c0290042004c004802d007e2ad408a402d80420a44015c5c3236100a601082910012027410f818723610086004809d0042087c00991ad07da468c1fa91948043002404e8021043246b2010c01300120274010840b04324652010c009013a08648da40138012027410c80090aca004c17f819e8027002499b80090086025c035809d03d6509c2b282912ad21194244801309c20f442fd8021242647b485e9185241a420c8af862d0146069c506888d24920172010c009273e061a009c2ff0013002414880090016004c32984d7005200ac818840b2036194c26b816f0ac2519c27e8521208e491495880211ff6493404090448057002c2098419239e4d84904802b2b36481a015c4190826473ca33915903e605bc2b084fd248a02048bf40298026194c26b80090016176c01484130832473ca3884588053194c26b864b0c9e191c2f380372062410c7fd904708161c6c80d8029208a17fc3e181e9019e4b0401040298bb6179c0b7953d0ee615841e582fd0b5e11fc28e4013802640f40148013207a00240b79031005615b49c093bb04361882015c00902de004c81e826120620b547e884a90e56410a014d0310c7a19040cc40138012004c9008029270251f2014c009034a4d84904924522fe4ae48e7802f00160234a3e80610ae6206444d8215054a4af424f915880270024009802902de06940ff8641081a0b5485884a90e56477a014c401001600249c0816f0f6e0524876821b2779004e2068175002620e422c4013881a05d4004816f0016158426b8037087e148428b94672442123c8b2924500260b6a004c00900370ff42a5801b005200ac9008417207900ae20d8415206100a61fe854b0036153481c401baef610fc19482e925c1004e8c4860900e1002600481bf004600dc00582b128b2013400984a109720534003903d0a12411421f946704b255b42ff8ff1208e1f9c29a81d109620644315873b1d5e3ad409486ab054a254a009c1bf004600dc81c9217241a101c046808923da2fa4ab681d10e2e48547aa84eb28a2461412884fd01024862004c00907aa026c0684009801600a4009801b00124aea014d1ed2ef613f401181ff0f8240e40058add011a1f6c3f09219242e1cec92284f32309006e01196c101a207fc08e843f05622b743ed804b0a69004e0a69026801700a4890802300160cbc00991290036447495d81ff07da00240b78fe9224a1044b60911a803700a4890800b065e006c7f4840501f1006e00991290052448400580490191004e014912101f200a4890800b065e103c201841b223644742b28fe8801700a4890802b225200cc018912500163fa421c842d22364474300862d0026441c01d801b225e1f24221804f03de140c88b910b11de44c200dc029224200cc0058fe90872446c0099107007600ac894842d223a18b43008031224a006c86183c12526445c4a4802d2616013c0f784fd0a06442c9b39130805b002c7f4802b225200c48928029224200cc21c911b222e0f044719319085a447431685490f8e0f7c898806511de442a00dc013220e00cc014912100163fa4216911d0872446c0189125005644a401f8035012a0b9488581ef005a152400d9117058a08a201ac00b1fd2086488b402d807618b4300930b12924a4c263401380163fa4009912f013e445a009c00b1fd201040159129006600a4890842d223a18b421c911b0c0200c48928f470f9200b48618039282e013c0f584fd0a060c1c19080952e3259c489880132a0e42342c284ab25d644b2016c00b1fd2083c015803100524484019800b1fd210b4b8c824b0582445a005c03100fa0ac401591290052448403e800b223a00c406591252ba244bc01a9107005a) (ReplayFast.packedGroup 6 0x2ee06b80208173036401040b581b60082056c0bb004102ae05c80208153012470840a780923b62052c0491d65028e02489fe813f039c010407f80fe0082041c0830041021e0438020813701247074097809238ba04ac0491be902460248eb0811f01246ac408d809231aa045c0491d5d02160248e9e810301246d4407b8092312a03cc049183d01de0248c8680eb0124644407389920082037c0491ced01b60248291065e0984023c047005900fe01f8020803f00842c996d9120602c46f58d9f06e6007c515906d1d12235c354874f010e220c0368cdc80ab008464582c31c2500a602480211ee632244d28c8e8043062c5e28049004201cc2048be9175601d463f8bee80432fac024802917ba2fa4037804900ea2fbc02a8bb90ff200a45f4839117ba06240108b7700b616444d38a1511aa030445c88af00ca497c06a82232c2e2e6a03ac07300aa0fbc5dc4073809200a45f48bdd00df00f45f64055809201541b9802917d22f740c48b770b222d4c00f8bab11aa05cc91c970b17dd0156024802917d22f740528bec805301d403980790052011e03b80348053012403c80750ff601cc174805504ae3cc400380850052017c2f480810c7a4fa41d1845d01a20d6c037402986b60ba4023807b0051021602a8079010a011c47a8028810b01d403c800700be250c040cef7039501561ad804900f201d402a807900e600b6016826880fb06f425091ec806b0d6c01a407986b61574039d6f700e501d602480c517d206245f78b77065a0b72039cbed031201cc0b781e480e706245bb835b009205bc1b280c506ae0e445f48073171248d4001839b17de177c2f385ed0536235c1c7837f298a0c3c19140738b260c445dc83731df201c679086b92826235c3a786a90162220c036ce512c7501ae096800880cf003c00440658ff22bea031c5bf061501860b78334805305bc014402f831600ba02fc16f0af10006000807480bb0f6c36c405985fa2da2008c0110d1d015e0088c0c80a7004465e404f8022339a026c2fd1e39012e008869480930a1c00840458c321732021c16f0fdd00ce0b787f0801b0034066400186b6096c000401998da3dcc73c400182de00040038033001200643f793f506cd01061ad8c510b5a1ba43358b19182a03541c58185025a010c1bd8c351172016c494899710f61374020404398a219ac60a8233008100fe37484d50d6a04fc193897e807731344858849253648ec4cc895f0076010c62886e9299600fc1939509189d00ee60a803b0dda00fc6274043871a156462783f3008309f4601403f85fa4a6c4af84d5253a3c7201ed5d9150d00ee5418c14806f0d6c0b7858110ca038a01ac55d001100ce3438010806305dc0a84029800e1fc2011c21901b900765dc8c391bf2378c6f98df480230a04008401ba8aa4ae4039817e8033001c0b792e1136e1fc2008c18b0032006c676801b00223254a58899d11be269c65b401b806200a4043801100660e6c46b88db110648ec453801b003a0cccadb813324a202cc05b810f02221d3c3e481f703f2064c0d08483111a20cc0e281c11a420974686401d80320d6c011801d0ab63ae4019839b11aa48e41ad8023003a156c01a401b80660e6c46a923900320d6c011801d0ab6006c75c8035a962357200dc011005200c4019839b11b221ecb4e810f11ae220cb4a923b11aa0d540ad801b0032008c38a87f32b6e4944abf80b10e9e1d5c3a886a9006a000c0548039031e0d9414d9663298a0b4c01b8322807348e41bb85ad104206544b940359cfa5ba46a34033806200a4043801100320d6c011801d0ab600cc4ca899910de22cc38a8d2f01b657ec71a83632a36064c0e182271c6648ec928875102c500ce00c8d2f296238d2018c01b003200c4718401b8002006a008c0330736235491c8019002231c4a588c1880670044622401d802200cc00e8c448067007465b8033003a00a40088019010e34bc71a837d006a05ac71980390076387424295b104422204261923907b6532402d403b8006147c62440398b26027421e83db00b653244ca8883247656c40b6957f1c3a02c4354848a806b0d740b58e32806700740b78e30803b00740b7801900630e6c46a8d5b2d0a3ada00ec01d005200641cd88d5247200cc018816b06ea00d2018c01d005200641cd88d5247200cc6af8a6d00b60f6c01840358a7a0e6c46c887b2d3a04641aa88d7110656c400c80350b2622c435c95b70e9e1aa4058853d0736236443d969d021e006401180312dd20f6c73e8daf00b6000c054829b05920aa4b3194e11bf600de1788b8a806b0e6c46a923929623ae2019cc95296233b2018c023013a022c26c401d803a016c1ed801a803b05bc00884fd021600740188c8d1a7e3082018c01109fa042c00e81b680532f140118011003200a41ad855b00622dfc5b696e916f900c600c83bd06aa0e5c46a923917de52c45cd402980360f6c02d8001003200445f58021978a2ddc5368bee80370274011801b001205bc085814309e10066011801d290a027400d80090a4a042a003c16f000e00640148105040a010c04b8069004100be79880f0805305bc0038019005200b61b38971001100a625b8019000e05bc29940198032522c00440198052086400c4029813a0066003816f0052006421f82e9065200dc00481d50a52))) (q (ReplayFast.packedGroup 6 0x35c91c806f24da1da4001804f04fa52c40474009800212e40044011800212fc23a81df24190036003835f0021002e2cc9030801302240ac40078f8200060c580011c620004004800b001e001c00582e902de0624033817d005a006c02f8037083a04ac006938f01a10036003816f03c623d42b8400b9e6206240c5800b0306041c006400b8016041c79881890316003671a80971c3a03b406f8e328017005c0c4818b001a062c005810b002e06242048019010e38cc07680fa8033014c65a80c91981002e190801702de06240c5868b001a0c6c030859f0f421dbc07180510032040c56e800b0126009a00cc02b0ae204ec295802508c20432006c2e71b063874006831f012d00361ac8e1d001a1aa40268e32802f06240c58c44801b0304a4980be801300340c580010312002462280170192387200bc0a11c6500260c58001031231140c58001002e00240758e32802f00340c5805b0002062400c8133021e114c00f8e35152e0d9400b8dd106220a8c0018cb6802f0a942c9835d00e6062c6be8791002e26543a7923b1de255fc65b86b10d5649dc00186570e72254a00cc88b131e49443a7800d2afe1aac3588881247201cc0c5805b0b5205bc00081890012007c1978179152e38d44c8881b296237443c687891a5e042413e8953119a0b9c0028cb7124a43bc04387c51da100360c58001012d0026089800880030064014800d000206240464001803e11940178001012100be1aa815b014a0ddc2d683b1145a269c19f88b10dea181446b873b036610da006c019005200bc07c8033000e164c1cd88d7247649443a7800c80670d5c91a8189003e31c2017c019031200a400f8001005e323c02492352e16015419589990bea22cc0628c22805f0064014801f00020d5491a8eb8805300640008189031600fc02d80292bde00cc037804700ee00bc04d4047a90a1e6c3bf838f260a0d5caf787fb008e0dcc04a40478732235404a88c1026e28241708081051e034a019c029003252143cd877f0316042c0c48001007e03a4af7838f260a1fec02d80571cf600cc61b8373026e282477c8047184d00ce0c48e7b076e031ca42877f260a1b84af7838f00da164c91e86ab0d625b640ad87f3073241b446a88d711b61d3c46081951106258c019813302da1c8408780b100ca35e415d82c880cb04dc14a88c280af1b84af787fb00ca015c06b806d86e60072032c3570195015e61f8373026e28249148c31008f235442780d280530064000818900ae00a491a805506560d4c1ab8355076e030c1018c3080530624023802918ca3a6c2c996d91b4604242fa874f074241b2014c02906ea019401e8c8e80cb03240568d77139e17d46e64057831201bc02b80752bd2033a02bc06f03160064000810b007e016c0c4837701ba019406b8077014601e41ab858f04fa17d402b808129ee5a6c51580ff023e235c3aa875d0d5e1e3406680f70202248c05d80b9015620f2032c0190316000401f805b0b52046c04a403f83123cc401f80af00ca01bc036837700fa035c03b407d815e01bc04a81891e6202bc036858f06ae16b41bb82a52cc23c8406b833f2df2235c05186310f161bbc91d80f5101501b603a802f0151019602a8047808e01946f780c9188101961b989a51cf9015691a970b10f20a0a01fcf31007d011e74d8e1706e600a201fc047007e01bc040805500ee09540534055811a27ec052403f807e0edc118403f807e01241aa80ad246a273c6e64049986231fc647403f819200fc638404781de558c2a780c9007e03ca01ad5630d6a153a000c1890812041c01a84af000201343a786a9000a12dc02394f90bc6092482a8e7d015a31c2023c06f010203bc22d8907017e023201ac409031205bc0758035000e00b4002938f0ae100be1b980d6803f57bc798816f0a3200d40448a3f005e40e200cc08b00325bdc00f404586ca0e3c17494850ba603a4268852500cd010e148832f0085007e00f8019008a01cc75a82e9290a4c14322806d0ba61b841c787fb06aa164cb6c923d0d5236ac07480d306ca3d741b8829909a2039c29280e4803f01141aa92351d6d0026004805b291606f40e9807c803301141aa923500323a6406b80c901b602b41b98edb1aea273c70a822b00ca372a00cc073008a01640238e970b265b646cf80191a9e0dd405a847d20da065c00f40198b265b646cf87fb0312497c6f583730031011e02c87fb0312032406d80ad023a01546b989cf010e09f492f8ca2808b0624636404381fa011a01bc16f268a00dc4ed845d021900b6003816f005a4fd402140218092011200cc019004101060208020807700ec010403180620082011c04900450076024801c80270124009412384c60082090c04903fd047e0248144823b0b64010411580921752089c0490b49042e02484ba820f0d6c10b410586b607d207ec049040103ee110802081f30d6c26d40f789a60082044c089004103c602481aa81df01241a740ed890a008205fc0bf004103ae1ad833081d3012411740e780920d6c16740e586b628da070c35b15a1037e23b802081bb19ac01040db91f2008206cc0492bad035e7b9802081a7012440e40cfad2a0082066ce890041032ea5e8020819337cc01040c5aa360082061d6a700410306ad88020817b012446740b38166008205bc0b70041) (q (ReplayFast.packedGroup 5 0x27400184bf02424f7c0c18062801b0f6c0028013002a0174006821d04362b7200ac007002a004c1ed80050ff20584011825f085a0264ac3802a802b001425783db0026001415883db05fa0ce41f081048027001412f8005009a004c1ed8009000a1fe417e86c704720384002836d0ac605f40a18a6328f656a415985708027001c0098009000a1fe403484390d3e05f40118143027612bc83880ad06960134010919528f6450c152859a80270014124804c8013003c0008003097e12e4044800b271e000425c80110005001600180730002000c009801b002a0e6c46c884710f6235c44188d511820d540b080250efe007473387cf0cba196400f832f00122c4c6758027006205540b3807f010602cc0029159262e2234419812f026237e43d8805a800b06b4002820d21a9009e6758b130e9e0d540b0815b021e046408b81110a9e11ec0d6827d1bf245649f58d5d028206a43b1828f05be22343fb885b0392089441940098002006c00180130736236442380250efe00743e7865d003e0cbc00a887b11ae48ec44188d506aa164cadb8133101602c400486a90e2e122c2d9812d078e055c2a2809f2c8e016a00fc0130736235c44180cf24760d5473d85930266007c405401d80020054009839b11ae220c06788db114e48ec1aa81610a92016c3d880271cf600742c983332b6e04cc40596bf06e6365c058810f003e053c3e48aaf0591009e29e812700350096a428014803f043c00980030736235c44180cf02c200d473d8cd508f6164cadb81ad003a02c41b982c8803700040038015000612e407e8010802b0004009839b11b221ec00a801980d6048a00ac0010006004c1cd88d72476220c1aa8015024e003c197805b18ba2c6c75c85932b6e04cc40596bf016202cc05b81110d521ac43558751091601cc13c842323cd005600980030736235c44180cf06aa08c2009ce330006032470e8001000e000c1998013065e360c00a805b002e38d43c1817900e6481405e9208802f001c0224015801e004e003800100060ccc25c8011009604540788d832c1a0c4471a8179244e3742004c007021e059402180d526860332001c09700020024001808106660242001c001000e0024009815b06ca0054048804f0fe6164c1cd88d511ae220c91d80c12b6e55fcb5f806f01621aa43a887570006036414d8039298a029415c8322802b002400980910b260c4404a837300e25982004c097002e0004003816101de020417e8059014a29b44d38377142a021446a88d901ae27942b3923910f601bc05894f1001249b436e83bb0f0a0f6c2458779012a0f1c00a401782e602944d3837711aa) (ReplayFast.packedGroup 3 0x62c000800900063d6c00c40038002002400580030312001400781b700b5001600580050a7a049a002c009000a000c0c4800b065e001c0008017290a073c4f7400b800a000c0c4800918de316401e808c8013000c0c48c44800b062400180092dee310c0028173000e000403d803b008100260028173000631c4b93808c800b062402c8005000631c40468c7f1851001662280038002000c02d8009001a002c62e839b11ae220c0608e7d2dee0012006c35500170284002400980b20012001c0010006003425c801100120004001800d011212e425f800a8013001c004800d266e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39019 : (runProg 6 (evenMask 217) (s39019,get4 s39019 0) p39019).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4441 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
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
  have Z6025 := (m.poolC false [3, 63] [12] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 27] [12] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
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
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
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
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h12 h24 h28 h39 h42 h64 h72 h76 h79 h80 h86 h88 h103 h106 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u22 := (R u86 Z1095 86)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s39019 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3158,(R Z6831 u28 28),(R u1 Z5 1)⟩,⟨(R u88 Z1020 88),Z4174,(R (R Z7807 u64 64) u128 128),(R u88 Z1020 88)⟩,⟨Z1825,Z5075,Z1825,Z1825⟩,⟨(R u49 Z2525 49),Z5695,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u12 Z150 12),Z3451,Z7020,(R u12 Z150 12)⟩,⟨(R u88 (R u86 Z1231 86) 88),Z4491,(R u88 (R u86 Z1231 86) 88),(R u88 (R u86 Z1231 86) 88)⟩,⟨Z1957,Z5185,Z1957,Z1957⟩,⟨Z2669,Z5803,Z2669,Z2669⟩⟩,⟨⟨Z429,Z3672,(R Z7309 u28 28),Z429⟩,⟨Z1406,(R (R Z4654 u42 42) u106 106),Z1406,Z1406⟩,⟨Z2196,Z5413,Z2196,Z2196⟩,⟨Z2818,Z6032,Z2818,Z2818⟩⟩,⟨⟨(R u80 (R u79 Z758 79) 80),Z3868,Z7612,(R u80 (R u79 Z758 79) 80)⟩,⟨(R u93 (R u79 Z1582 79) 93),(R Z4785 u72 72),(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R u109 Z2323 109),Z5599,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3000,Z6560,Z3000,Z3000⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3235 u64 64),Z6850,(R u65 Z31 65)⟩,⟨Z1039,Z4294,(R (R Z7842 u64 64) u128 128),Z1039⟩,⟨Z1845,Z5112,Z1845,Z1845⟩,⟨(R u113 Z2557 113),Z5720,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z194,Z3505,(R (R Z7094 u64 64) u128 128),Z194⟩,⟨(R u93 Z1299 93),Z4531,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u39 Z1981 39),Z5347,(R u39 Z1981 39),(R u39 Z1981 39)⟩,⟨(R u113 Z2714 113),(R (R Z5840 u42 42) u106 106),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z502,Z3729,(R (R Z7376 u64 64) u128 128),Z502⟩,⟨(R Z1463 u76 76),(R (R Z4672 u42 42) u106 106),(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨Z2223,(R (R Z5525 u42 42) u106 106),Z2223,Z2223⟩,⟨(R (R Z2865 u24 24) u64 64),Z6164,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z883,(R (R Z3946 u42 42) u106 106),(R Z7703 u28 28),Z883⟩,⟨(R u88 (R u80 Z1640 80) 88),(R Z4824 u72 72),(R u88 (R u80 Z1640 80) 88),(R u88 (R u80 Z1640 80) 88)⟩,⟨Z2382,Z5623,Z2382,Z2382⟩,⟨Z3033,(R (R Z6652 u64 64) u128 128),Z3033,Z3033⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3327,(R (R Z6877 u64 64) u128 128),(R u65 Z64 65)⟩,⟨(R u88 (R u86 Z1133 86) 88),Z4399,(R u88 (R u86 Z1133 86) 88),(R u88 (R u86 Z1133 86) 88)⟩,⟨Z1861,Z5137,Z1861,Z1861⟩,⟨(R u113 Z2604 113),Z5744,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z272 u22 22),Z3572,Z7180,(R Z272 u22 22)⟩,⟨Z1347,(R (R Z4563 u42 42) u106 106),Z1347,Z1347⟩,⟨(R u39 Z2036 39),Z5371,(R u39 Z2036 39),(R u39 Z2036 39)⟩,⟨Z2763,Z5856,Z2763,Z2763⟩⟩,⟨⟨(R u79 Z556 79),Z3771,(R Z7518 u28 28),(R u79 Z556 79)⟩,⟨(R u93 Z1486 93),Z4702,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2248,Z5547,Z2248,Z2248⟩,⟨(R u113 Z2921 113),Z6280,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z942,(R (R (R Z4023 u42 42) u72 72) u106 106),Z7734,Z942⟩,⟨(R Z1736 u42 42),(R Z4848 u72 72),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R (R Z2458 u16 16) u64 64),Z5646,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3052,Z6726,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3375,Z6952,(R u1 Z102 1)⟩,⟨(R Z1172 u24 24),(R (R Z4443 u42 42) u106 106),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u109 Z1917 109),Z5162,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2648,(R (R Z5773 u42 42) u106 106),Z2648,Z2648⟩⟩,⟨⟨(R u79 Z340 79),Z3620,Z7250,(R u79 Z340 79)⟩,⟨(R Z1383 u28 28),Z4597,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2067,Z5389,Z2067,Z2067⟩,⟨Z2787,Z5964,Z2787,Z2787⟩⟩,⟨⟨Z671,Z3827,Z7552,Z671⟩,⟨(R u93 (R u86 Z1528 86) 93),Z4726,(R u93 (R u86 Z1528 86) 93),(R u93 (R u86 Z1528 86) 93)⟩,⟨(R (R Z2292 u76 76) u106 106),Z5572,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R Z2970 u42 42),Z6444,(R Z2970 u42 42),(R Z2970 u42 42)⟩⟩,⟨⟨Z983,Z4136,Z7769,Z983⟩,⟨Z1799,(R Z4873 u72 72),Z1799,Z1799⟩,⟨(R u113 Z2509 113),Z5671,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3093,(R Z6768 u28 28),Z3093,Z3093⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3181 u64 64),(R Z6835 u28 28),(R u65 Z19 65)⟩,⟨Z1024,Z4183,(R (R Z7817 u64 64) u128 128),Z1024⟩,⟨Z1829,Z5082,Z1829,Z1829⟩,⟨(R u49 Z2529 49),Z5699,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u12 Z159 12),Z3456,Z7039,(R u12 Z159 12)⟩,⟨(R u88 (R u86 Z1242 86) 88),Z4502,(R u88 (R u86 Z1242 86) 88),(R u88 (R u86 Z1242 86) 88)⟩,⟨Z1963,Z5189,Z1963,Z1963⟩,⟨Z2673,Z5807,Z2673,Z2673⟩⟩,⟨⟨(R u65 Z446 65),Z3680,Z7330,(R u65 Z446 65)⟩,⟨Z1410,(R (R Z4659 u42 42) u106 106),Z1410,Z1410⟩,⟨Z2203,Z5511,Z2203,Z2203⟩,⟨(R Z2834 u103 103),Z6068,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R u80 (R u79 Z807 79) 80),Z3876,(R (R Z7622 u64 64) u128 128),(R u80 (R u79 Z807 79) 80)⟩,⟨(R u93 Z1592 93),(R (R (R Z4792 u42 42) u72 72) u106 106),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2331 45),Z5607,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3011,(R (R Z6568 u64 64) u128 128),Z3011,Z3011⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3258 u128 128),Z6856,(R u1 Z36 1)⟩,⟨(R Z1065 u22 22),Z4306,(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1849,(R (R Z5120 u42 42) u106 106),Z1849,Z1849⟩,⟨(R u49 Z2576 49),Z5724,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3517,(R Z7120 u28 28),(R u65 Z221 65)⟩,⟨Z1327,Z4535,Z1327,Z1327⟩,⟨(R u39 Z1987 39),Z5352,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨Z2734,(R (R Z5844 u42 42) u106 106),Z2734,Z2734⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z3741,(R (R Z7387 u64 64) u128 128),(R (R Z509 u76 76) u106 106)⟩,⟨(R u29 Z1469 29),Z4680,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2230,Z5531,Z2230,Z2230⟩,⟨Z2872,Z6196,Z2872,Z2872⟩⟩,⟨⟨Z907,(R Z3994 u72 72),(R Z7708 u28 28),Z907⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z4829 u72 72),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R (R Z5634 u42 42) u106 106),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3038,Z6676,Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3335,Z6887,(R u65 Z68 65)⟩,⟨(R u88 (R u86 Z1137 86) 88),Z4406,(R u88 (R u86 Z1137 86) 88),(R u88 (R u86 Z1137 86) 88)⟩,⟨Z1865,Z5143,Z1865,Z1865⟩,⟨(R u113 Z2614 113),Z5749,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u86 Z283 86),Z3589,Z7211,(R u86 Z283 86)⟩,⟨Z1353,Z4570,Z1353,Z1353⟩,⟨(R u39 Z2040 39),Z5376,(R u39 Z2040 39),(R u39 Z2040 39)⟩,⟨(R u86 Z2770 86),Z5860,(R u86 Z2770 86),(R u86 Z2770 86)⟩⟩,⟨⟨(R u12 Z567 12),Z3794,Z7527,(R u12 Z567 12)⟩,⟨(R u93 Z1492 93),Z4707,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u12 Z2252 12),Z5553,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R u113 Z2934 113),Z6365,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z953,(R Z4031 u72 72),Z7741,Z953⟩,⟨Z1754,(R Z4856 u72 72),Z1754,Z1754⟩,⟨(R u80 Z2468 80),Z5650,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3066,(R Z6737 u28 28),Z3066,Z3066⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3385,(R Z6983 u28 28),(R u65 Z116 65)⟩,⟨(R u88 Z1178 88),Z4450,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1936,(R (R Z5173 u42 42) u106 106),Z1936,Z1936⟩,⟨Z2652,Z5778,Z2652,Z2652⟩⟩,⟨⟨Z357,Z3637,Z7258,Z357⟩,⟨Z1389,Z4606,Z1389,Z1389⟩,⟨(R (R Z2078 u72 72) u103 103),(R (R Z5400 u42 42) u106 106),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u39 Z2795 39),(R Z5988 u28 28),(R u39 Z2795 39),(R u39 Z2795 39)⟩⟩,⟨⟨(R Z693 u16 16),Z3843,Z7562,(R Z693 u16 16)⟩,⟨(R u93 Z1533 93),Z4732,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2298 45),Z5576,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2979,(R Z6508 u28 28),Z2979,Z2979⟩⟩,⟨⟨Z988,Z4151,Z7776,Z988⟩,⟨(R Z1812 u103 103),(R (R (R Z4885 u42 42) u72 72) u106 106),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2513 113),Z5676,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3100 u128 128),(R (R Z6778 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3206 u128 128),Z6840,(R u65 Z23 65)⟩,⟨(R u88 Z1028 88),Z4188,Z7824,(R u88 Z1028 88)⟩,⟨Z1833,Z5102,Z1833,Z1833⟩,⟨(R u113 Z2549 113),Z5704,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z177,Z3491,(R Z7084 u28 28),Z177⟩,⟨(R u29 Z1255 29),Z4510,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1968,Z5327,Z1968,Z1968⟩,⟨Z2677,Z5811,Z2677,Z2677⟩⟩,⟨⟨(R u12 Z460 12),Z3691,(R Z7345 u28 28),(R u12 Z460 12)⟩,⟨Z1441,(R (R Z4664 u42 42) u106 106),Z1441,Z1441⟩,⟨Z2212,Z5516,Z2212,Z2212⟩,⟨(R Z2838 u103 103),Z6092,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z3880,(R Z7690 u28 28),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1606,(R Z4798 u72 72),Z1606,Z1606⟩,⟨(R u45 Z2338 45),Z5613,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3018,(R (R Z6600 u64 64) u128 128),Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3263,(R (R Z6862 u64 64) u128 128),(R u1 Z40 1)⟩,⟨(R u93 Z1082 93),Z4374,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1853,Z5125,Z1853,Z1853⟩,⟨(R u49 Z2586 49),(R (R Z5735 u42 42) u106 106),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z247,Z3538,(R (R Z7136 u64 64) u128 128),Z247⟩,⟨Z1336,Z4542,Z1336,Z1336⟩,⟨(R u39 Z2000 39),Z5358,(R u39 Z2000 39),(R u39 Z2000 39)⟩,⟨Z2745,(R (R Z5848 u42 42) u106 106),Z2745,Z2745⟩⟩,⟨⟨(R u12 Z516 12),Z3760,(R (R Z7397 u64 64) u128 128),(R u12 Z516 12)⟩,⟨(R u29 Z1473 29),Z4686,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2236,Z5536,Z2236,Z2236⟩,⟨(R u88 Z2879 88),Z6224,(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R u86 Z922 86),(R Z4006 u72 72),(R (R (R Z7717 u28 28) u64 64) u128 128),(R u86 Z922 86)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z4836 u72 72),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2411 109),Z5638,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3044,Z6696,Z3044,Z3044⟩⟩⟩,⟨⟨⟨Z87,Z3351,Z6910,Z87⟩,⟨Z1148,Z4416,Z1148,Z1148⟩,⟨Z1869,Z5147,Z1869,Z1869⟩,⟨Z2626,Z5757,Z2626,Z2626⟩⟩,⟨⟨(R u86 Z293 86),Z3596,(R Z7238 u28 28),(R u86 Z293 86)⟩,⟨Z1357,Z4579,Z1357,Z1357⟩,⟨Z2044,Z5380,Z2044,Z2044⟩,⟨Z2774,Z5865,Z2774,Z2774⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z3800,Z7534,(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z4711,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u12 Z2262 12),Z5557,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z2947,(R Z6405 u28 28),Z2947,Z2947⟩⟩,⟨⟨Z962,(R Z4039 u72 72),Z7748,Z962⟩,⟨(R Z1762 u106 106),(R (R (R Z4861 u42 42) u72 72) u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u80 Z2479 80),(R (R Z5656 u42 42) u106 106),(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨(R (R Z3078 u28 28) u64 64),(R (R Z6747 u64 64) u128 128),(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3397,(R (R (R Z6991 u28 28) u64 64) u128 128),(R u65 Z126 65)⟩,⟨(R u88 Z1182 88),Z4470,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1943,(R (R Z5177 u42 42) u106 106),Z1943,Z1943⟩,⟨Z2660,Z5785,Z2660,Z2660⟩⟩,⟨⟨(R Z375 u16 16),Z3644,Z7266,(R Z375 u16 16)⟩,⟨Z1393,Z4615,Z1393,Z1393⟩,⟨(R Z2082 u72 72),Z5404,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2802,Z6004,Z2802,Z2802⟩⟩,⟨⟨(R u80 Z708 80),Z3854,(R Z7581 u28 28),(R u80 Z708 80)⟩,⟨Z1553,(R Z4756 u72 72),Z1553,Z1553⟩,⟨(R u109 Z2313 109),Z5583,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2990,(R Z6524 u28 28),Z2990,Z2990⟩⟩,⟨⟨Z999,(R (R Z4162 u42 42) u106 106),(R (R Z7786 u64 64) u128 128),Z999⟩,⟨(R Z1817 u103 103),(R Z4891 u72 72),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2517 113),(R (R Z5687 u42 42) u106 106),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R Z3104 u128 128),(R (R Z6805 u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3211,Z6844,(R u65 Z27 65)⟩,⟨(R u88 Z1032 88),Z4277,(R (R Z7832 u64 64) u128 128),(R u88 Z1032 88)⟩,⟨Z1837,(R (R Z5108 u42 42) u106 106),Z1837,Z1837⟩,⟨(R u113 Z2553 113),(R (R Z5710 u42 42) u106 106),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z190 u72 72),Z3498,Z7089,(R Z190 u72 72)⟩,⟨(R u93 Z1286 93),(R (R Z4526 u42 42) u106 106),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1973,Z5335,Z1973,Z1973⟩,⟨Z2681,Z5815,Z2681,Z2681⟩⟩,⟨⟨(R u12 Z471 12),Z3719,Z7356,(R u12 Z471 12)⟩,⟨Z1452,(R (R Z4668 u42 42) u106 106),Z1452,Z1452⟩,⟨Z2218,Z5520,Z2218,Z2218⟩,⟨Z2843,Z6148,Z2843,Z2843⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z3884,(R Z7698 u28 28),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z4816 u72 72),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u109 Z2359 109),Z5619,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3029,Z6640,Z3029,Z3029⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3320,(R (R Z6868 u64 64) u128 128),(R u1 Z44 1)⟩,⟨(R u88 (R u86 Z1125 86) 88),Z4387,(R u88 (R u86 Z1125 86) 88),(R u88 (R u86 Z1125 86) 88)⟩,⟨Z1857,(R (R Z5131 u42 42) u106 106),Z1857,Z1857⟩,⟨(R u49 Z2590 49),Z5739,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z260,Z3563,Z7153,Z260⟩,⟨Z1343,Z4550,Z1343,Z1343⟩,⟨(R u39 Z2032 39),Z5367,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨Z2755,(R (R Z5852 u42 42) u106 106),Z2755,Z2755⟩⟩,⟨⟨(R u79 Z550 79),Z3764,Z7496,(R u79 Z550 79)⟩,⟨(R u29 Z1477 29),Z4691,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2240,Z5541,Z2240,Z2240⟩,⟨Z2893,Z6256,Z2893,Z2893⟩⟩,⟨⟨(R u86 Z927 86),(R Z4012 u72 72),(R (R (R Z7729 u28 28) u64 64) u128 128),(R u86 Z927 86)⟩,⟨Z1712,(R (R (R Z4842 u42 42) u72 72) u106 106),Z1712,Z1712⟩,⟨(R u109 (R u79 Z2424 79) 109),Z5642,(R u109 (R u79 Z2424 79) 109),(R u109 (R u79 Z2424 79) 109)⟩,⟨Z3048,(R (R Z6712 u64 64) u128 128),Z3048,Z3048⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3359,Z6922,(R u1 Z92 1)⟩,⟨Z1167,Z4435,Z1167,Z1167⟩,⟨(R u45 (R u39 Z1885 39) 45),(R (R Z5158 u42 42) u106 106),(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨Z2639,(R (R Z5769 u42 42) u106 106),Z2639,Z2639⟩⟩,⟨⟨(R u39 Z307 39),Z3616,(R Z7243 u28 28),(R u39 Z307 39)⟩,⟨Z1374,(R (R Z4593 u42 42) u106 106),Z1374,Z1374⟩,⟨Z2048,Z5385,Z2048,Z2048⟩,⟨(R u86 Z2778 86),Z5871,(R u86 Z2778 86),(R u86 Z2778 86)⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),Z3817,(R (R Z7545 u64 64) u128 128),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R u29 Z1506 29),Z4716,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2276,(R (R Z5568 u42 42) u106 106),Z2276,Z2276⟩,⟨Z2959,Z6424,Z2959,Z2959⟩⟩,⟨⟨Z972,(R Z4046 u72 72),Z7754,Z972⟩,⟨(R u39 Z1782 39),(R Z4866 u72 72),(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u49 Z2505 49),Z5662,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3086,Z6757,Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3433,Z7009,(R u65 Z130 65)⟩,⟨Z1193,(R (R Z4486 u42 42) u106 106),Z1193,Z1193⟩,⟨Z1951,Z5181,Z1951,Z1951⟩,⟨Z2665,(R (R Z5799 u42 42) u106 106),Z2665,Z2665⟩⟩,⟨⟨Z406,Z3652,(R (R Z7277 u64 64) u128 128),Z406⟩,⟨Z1400,Z4620,Z1400,Z1400⟩,⟨(R u109 Z2122 109),Z5408,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u39 Z2806 39),Z6020,(R u39 Z2806 39),(R u39 Z2806 39)⟩⟩,⟨⟨(R Z722 u77 77),Z3861,(R (R (R Z7587 u28 28) u64 64) u128 128),(R Z722 u77 77)⟩,⟨(R u29 Z1564 29),(R Z4764 u72 72),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2318 109),Z5589,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z2996 u106 106),Z6544,(R Z2996 u106 106),(R Z2996 u106 106)⟩⟩,⟨⟨(R (R Z1015 u24 24) u28 28),Z4167,Z7798,(R (R Z1015 u24 24) u28 28)⟩,⟨Z1821,(R Z4900 u72 72),Z1821,Z1821⟩,⟨(R u113 Z2521 113),(R (R Z5691 u42 42) u106 106),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6813,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3175,(R Z6832 u28 28),(R u1 Z6 1)⟩,⟨(R u88 Z1021 88),Z4175,(R (R Z7811 u64 64) u128 128),(R u88 Z1021 88)⟩,⟨Z1826,Z5077,Z1826,Z1826⟩,⟨(R u49 Z2526 49),Z5696,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u12 Z152 12),Z3452,(R (R Z7021 u64 64) u128 128),(R u12 Z152 12)⟩,⟨(R u88 Z1236 88),Z4494,(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨Z1960,Z5186,Z1960,Z1960⟩,⟨Z2670,Z5804,Z2670,Z2670⟩⟩,⟨⟨(R u65 Z434 65),Z3675,Z7311,(R u65 Z434 65)⟩,⟨Z1407,(R (R Z4655 u42 42) u106 106),Z1407,Z1407⟩,⟨Z2197,Z5414,Z2197,Z2197⟩,⟨Z2822,Z6052,Z2822,Z2822⟩⟩,⟨⟨(R u80 (R u79 Z759 79) 80),Z3873,Z7613,(R u80 (R u79 Z759 79) 80)⟩,⟨(R u93 Z1583 93),(R Z4788 u72 72),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2325 109),(R (R Z5601 u42 42) u106 106),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3005,Z6564,Z3005,Z3005⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3237,Z6851,(R u65 Z32 65)⟩,⟨Z1042,Z4296,(R (R Z7845 u64 64) u128 128),Z1042⟩,⟨Z1846,Z5113,Z1846,Z1846⟩,⟨(R u113 Z2558 113),Z5721,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3506,(R Z7096 u28 28),(R u1 Z195 1)⟩,⟨Z1304,Z4532,Z1304,Z1304⟩,⟨(R u39 Z1983 39),Z5349,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u113 Z2719 113),(R (R Z5841 u42 42) u106 106),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z506 u76 76),Z3733,Z7378,(R Z506 u76 76)⟩,⟨(R Z1464 u76 76),Z4676,(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨Z2224,Z5526,Z2224,Z2224⟩,⟨(R (R Z2866 u24 24) u64 64),(R (R Z6168 u64 64) u128 128),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R Z904 u22 22),Z3958,(R (R (R Z7704 u28 28) u64 64) u128 128),(R Z904 u22 22)⟩,⟨(R u88 (R u80 Z1646 80) 88),(R Z4825 u72 72),(R u88 (R u80 Z1646 80) 88),(R u88 (R u80 Z1646 80) 88)⟩,⟨(R u45 Z2383 45),Z5624,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3034,Z6656,Z3034,Z3034⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3328,(R (R Z6880 u64 64) u128 128),(R u65 Z65 65)⟩,⟨(R u88 (R u86 Z1134 86) 88),Z4401,(R u88 (R u86 Z1134 86) 88),(R u88 (R u86 Z1134 86) 88)⟩,⟨Z1862,Z5139,Z1862,Z1862⟩,⟨(R u113 Z2605 113),Z5745,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z273 u22 22),Z3575,(R (R Z7187 u64 64) u128 128),(R Z273 u22 22)⟩,⟨Z1348,(R (R Z4564 u42 42) u106 106),Z1348,Z1348⟩,⟨(R u39 Z2037 39),Z5372,(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R u86 Z2764 86),Z5857,(R u86 Z2764 86),(R u86 Z2764 86)⟩⟩,⟨⟨(R u79 Z557 79),Z3773,(R (R (R Z7521 u28 28) u64 64) u128 128),(R u79 Z557 79)⟩,⟨(R u93 Z1488 93),Z4703,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u12 Z2249 12),Z5549,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u113 Z2927 113),Z6284,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z943,(R (R (R Z4024 u42 42) u72 72) u106 106),Z7735,Z943⟩,⟨(R Z1737 u42 42),(R Z4850 u72 72),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R (R Z2459 u16 16) u64 64),Z5647,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3054,Z6729,Z3054,Z3054⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3378,Z6955,(R u1 Z103 1)⟩,⟨(R Z1173 u24 24),(R (R Z4444 u42 42) u106 106),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R Z1920 u103 103),Z5163,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2649,Z5774,Z2649,Z2649⟩⟩,⟨⟨(R u79 Z343 79),Z3632,Z7251,(R u79 Z343 79)⟩,⟨(R Z1384 u28 28),Z4599,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2068,(R (R Z5397 u42 42) u106 106),Z2068,Z2068⟩,⟨Z2789,Z5968,Z2789,Z2789⟩⟩,⟨⟨Z688,Z3829,Z7553,Z688⟩,⟨(R u93 Z1530 93),Z4727,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R Z2293 u76 76),Z5573,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R Z2971 u42 42),(R (R Z6448 u64 64) u128 128),(R Z2971 u42 42),(R Z2971 u42 42)⟩⟩,⟨⟨Z984,Z4144,Z7770,Z984⟩,⟨Z1800,(R Z4874 u72 72),Z1800,Z1800⟩,⟨(R u113 Z2510 113),(R (R Z5673 u42 42) u106 106),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3094,Z6771,Z3094,Z3094⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3182 u64 64),(R Z6837 u28 28),(R u65 Z20 65)⟩,⟨Z1025,Z4184,Z7818,Z1025⟩,⟨Z1830,Z5083,Z1830,Z1830⟩,⟨(R u49 Z2530 49),Z5700,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z160,Z3458,Z7054,Z160⟩,⟨(R u88 Z1245 88),Z4503,(R u88 Z1245 88),(R u88 Z1245 88)⟩,⟨Z1965,Z5190,Z1965,Z1965⟩,⟨Z2674,Z5808,Z2674,Z2674⟩⟩,⟨⟨(R u65 Z447 65),Z3682,(R (R Z7331 u64 64) u128 128),(R u65 Z447 65)⟩,⟨Z1411,(R (R Z4660 u42 42) u106 106),Z1411,Z1411⟩,⟨Z2209,Z5512,Z2209,Z2209⟩,⟨Z2835,Z6072,Z2835,Z2835⟩⟩,⟨⟨(R u80 (R u79 Z813 79) 80),Z3877,(R (R Z7629 u64 64) u128 128),(R u80 (R u79 Z813 79) 80)⟩,⟨(R u93 (R u79 Z1593 79) 93),(R Z4794 u72 72),(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u45 Z2332 45),Z5608,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3012,Z6592,Z3012,Z3012⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3259 u128 128),Z6857,(R u1 Z37 1)⟩,⟨(R u93 (R u86 Z1070 86) 93),Z4308,(R u93 (R u86 Z1070 86) 93),(R u93 (R u86 Z1070 86) 93)⟩,⟨Z1850,Z5121,Z1850,Z1850⟩,⟨(R u49 Z2577 49),(R (R Z5732 u42 42) u106 106),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3521,(R Z7121 u28 28),(R u65 Z227 65)⟩,⟨(R Z1328 u28 28),Z4536,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u39 Z1996 39),Z5353,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2736,(R (R Z5845 u42 42) u106 106),Z2736,Z2736⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z3756,(R (R Z7391 u64 64) u128 128),(R (R Z511 u76 76) u106 106)⟩,⟨(R u29 Z1470 29),Z4682,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2231,Z5532,Z2231,Z2231⟩,⟨(R u88 Z2873 88),Z6208,(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R Z908 u22 22),(R Z3996 u72 72),(R Z7710 u28 28),(R Z908 u22 22)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z4831 u42 42) u72 72) u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 Z2394 45),(R (R Z5635 u42 42) u106 106),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3041,Z6680,Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3337,(R Z6890 u28 28),(R u65 Z69 65)⟩,⟨(R u86 Z1139 86),Z4410,(R u86 Z1139 86),(R u86 Z1139 86)⟩,⟨Z1866,Z5144,Z1866,Z1866⟩,⟨(R u113 Z2615 113),Z5750,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u86 Z290 86),Z3591,(R (R Z7214 u64 64) u128 128),(R u86 Z290 86)⟩,⟨Z1354,Z4572,Z1354,Z1354⟩,⟨Z2041,Z5377,Z2041,Z2041⟩,⟨Z2771,Z5862,Z2771,Z2771⟩⟩,⟨⟨(R u12 Z569 12),Z3795,(R (R Z7530 u64 64) u128 128),(R u12 Z569 12)⟩,⟨(R u93 Z1493 93),Z4708,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2259,Z5554,Z2259,Z2259⟩,⟨(R u113 Z2939 113),Z6367,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z954,(R Z4034 u72 72),Z7742,Z954⟩,⟨(R Z1759 u106 106),(R Z4857 u72 72),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u80 Z2470 80),Z5651,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨(R (R Z3074 u28 28) u64 64),Z6742,(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3392,(R Z6984 u28 28),(R u65 Z117 65)⟩,⟨(R u88 Z1179 88),Z4451,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1937,(R (R Z5174 u42 42) u106 106),Z1937,Z1937⟩,⟨Z2653,Z5779,Z2653,Z2653⟩⟩,⟨⟨Z360,Z3639,Z7259,Z360⟩,⟨Z1390,Z4607,Z1390,Z1390⟩,⟨(R (R Z2079 u72 72) u103 103),(R (R Z5401 u42 42) u106 106),(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2796,Z5992,Z2796,Z2796⟩⟩,⟨⟨(R Z694 u16 16),Z3847,(R (R Z7565 u64 64) u128 128),(R Z694 u16 16)⟩,⟨(R u93 (R u86 Z1534 86) 93),(R Z4752 u72 72),(R u93 (R u86 Z1534 86) 93),(R u93 (R u86 Z1534 86) 93)⟩,⟨(R u45 Z2299 45),Z5578,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2983,(R Z6512 u28 28),Z2983,Z2983⟩⟩,⟨⟨Z989,Z4152,Z7778,Z989⟩,⟨(R Z1813 u103 103),(R (R (R Z4886 u42 42) u72 72) u106 106),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2514 113),Z5677,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R Z3101 u128 128),(R Z6795 u28 28),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3207 u128 128),Z6841,(R u65 Z24 65)⟩,⟨Z1029,Z4270,(R (R Z7826 u64 64) u128 128),Z1029⟩,⟨Z1834,Z5103,Z1834,Z1834⟩,⟨(R u113 Z2550 113),Z5705,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z183,Z3493,Z7085,Z183⟩,⟨(R u29 Z1260 29),Z4512,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1969,Z5329,Z1969,Z1969⟩,⟨Z2678,Z5812,Z2678,Z2678⟩⟩,⟨⟨(R u12 Z462 12),Z3694,(R Z7347 u28 28),(R u12 Z462 12)⟩,⟨Z1443,(R (R Z4665 u42 42) u106 106),Z1443,Z1443⟩,⟨Z2214,Z5517,Z2214,Z2214⟩,⟨(R Z2839 u103 103),(R (R Z6100 u64 64) u128 128),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z3881,(R Z7691 u28 28),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R (R Z1627 u16 16) u24 24) u28 28),(R Z4813 u72 72),(R (R (R Z1627 u16 16) u24 24) u28 28),(R (R (R Z1627 u16 16) u24 24) u28 28)⟩,⟨(R u45 Z2339 45),Z5615,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3023,(R (R Z6628 u64 64) u128 128),Z3023,Z3023⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3317,Z6863,(R u1 Z41 1)⟩,⟨(R u93 Z1083 93),Z4378,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1854,Z5126,Z1854,Z1854⟩,⟨(R u49 Z2587 49),(R (R Z5736 u42 42) u106 106),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z249,Z3540,(R (R Z7144 u64 64) u128 128),Z249⟩,⟨Z1337,Z4545,Z1337,Z1337⟩,⟨(R u39 Z2001 39),Z5359,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨Z2746,(R (R Z5849 u42 42) u106 106),Z2746,Z2746⟩⟩,⟨⟨(R u12 Z520 12),Z3761,(R Z7490 u28 28),(R u12 Z520 12)⟩,⟨(R u29 Z1474 29),Z4687,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2237,Z5537,Z2237,Z2237⟩,⟨(R u88 Z2882 88),(R (R Z6232 u64 64) u128 128),(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨Z923,(R Z4007 u72 72),(R Z7718 u28 28),Z923⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z4837 u72 72),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 (R u79 Z2412 79) 109),Z5639,(R u109 (R u79 Z2412 79) 109),(R u109 (R u79 Z2412 79) 109)⟩,⟨Z3045,(R (R Z6700 u64 64) u128 128),Z3045,Z3045⟩⟩⟩,⟨⟨⟨Z88,Z3352,Z6915,Z88⟩,⟨Z1160,Z4418,Z1160,Z1160⟩,⟨Z1870,(R (R Z5150 u42 42) u106 106),Z1870,Z1870⟩,⟨Z2628,Z5759,Z2628,Z2628⟩⟩,⟨⟨(R Z295 u72 72),Z3613,(R Z7239 u28 28),(R Z295 u72 72)⟩,⟨Z1358,Z4584,Z1358,Z1358⟩,⟨Z2045,Z5381,Z2045,Z2045⟩,⟨(R u86 Z2775 86),Z5866,(R u86 Z2775 86),(R u86 Z2775 86)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z3810,Z7536,(R (R u12 Z587 12) u16 16)⟩,⟨(R u29 Z1501 29),Z4712,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R Z2263 u42 42),Z5558,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z2950,(R Z6408 u28 28),Z2950,Z2950⟩⟩,⟨⟨Z967,(R Z4042 u72 72),Z7749,Z967⟩,⟨(R Z1763 u106 106),(R Z4863 u72 72),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2482 u128 128),Z5658,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3080,(R Z6753 u28 28),Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3399,Z6994,(R u65 Z127 65)⟩,⟨(R u88 Z1183 88),Z4472,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z1945,Z5178,Z1945,Z1945⟩,⟨Z2662,(R (R Z5796 u42 42) u106 106),Z2662,Z2662⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3647,(R (R Z7271 u64 64) u128 128),(R (R Z377 u16 16) u24 24)⟩,⟨Z1394,Z4616,Z1394,Z1394⟩,⟨(R u45 Z2095 45),Z5405,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u39 Z2803 39),Z6008,(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨(R u80 Z709 80),Z3855,(R Z7582 u28 28),(R u80 Z709 80)⟩,⟨(R u29 Z1554 29),(R Z4757 u72 72),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2314 109),Z5584,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z2993 u106 106),(R (R (R Z6529 u28 28) u64 64) u128 128),(R Z2993 u106 106),(R Z2993 u106 106)⟩⟩,⟨⟨Z1005,(R (R Z4163 u42 42) u106 106),(R (R Z7790 u64 64) u128 128),Z1005⟩,⟨Z1818,(R Z4894 u72 72),Z1818,Z1818⟩,⟨(R u113 Z2518 113),(R (R Z5688 u42 42) u106 106),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6807 u28 28),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3232 u64 64),(R (R Z6847 u64 64) u128 128),(R u65 Z28 65)⟩,⟨(R u88 Z1033 88),Z4280,Z7834,(R u88 Z1033 88)⟩,⟨Z1838,Z5109,Z1838,Z1838⟩,⟨(R u113 Z2554 113),Z5712,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z191 u76 76),Z3500,Z7091,(R Z191 u76 76)⟩,⟨(R u93 Z1287 93),(R (R Z4527 u42 42) u106 106),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1974,Z5342,Z1974,Z1974⟩,⟨(R u49 Z2682 49),Z5816,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z476,Z3721,(R (R Z7361 u64 64) u128 128),Z476⟩,⟨Z1454,(R (R Z4669 u42 42) u106 106),Z1454,Z1454⟩,⟨Z2219,Z5521,Z2219,Z2219⟩,⟨Z2846,Z6152,Z2846,Z2846⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z3885,(R Z7699 u28 28),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R (R (R Z4819 u42 42) u72 72) u106 106),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u109 Z2363 109),Z5620,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3030,Z6644,Z3030,Z3030⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3321,Z6869,(R u1 Z45 1)⟩,⟨(R u86 Z1127 86),(R (R Z4395 u42 42) u106 106),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z1858,Z5132,Z1858,Z1858⟩,⟨(R u49 Z2591 49),Z5740,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z262,Z3564,Z7154,Z262⟩,⟨Z1344,Z4551,Z1344,Z1344⟩,⟨(R u39 Z2033 39),Z5368,(R u39 Z2033 39),(R u39 Z2033 39)⟩,⟨(R Z2757 u22 22),Z5853,(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨(R u79 Z551 79),Z3765,(R (R Z7500 u64 64) u128 128),(R u79 Z551 79)⟩,⟨(R u29 Z1483 29),Z4692,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2241,Z5542,Z2241,Z2241⟩,⟨(R u49 Z2895 49),Z6268,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z933,(R Z4015 u72 72),(R (R (R Z7731 u28 28) u64 64) u128 128),Z933⟩,⟨(R Z1733 u42 42),(R Z4845 u72 72),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨Z2435,Z5643,Z2435,Z2435⟩,⟨Z3049,Z6714,Z3049,Z3049⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3370,Z6924,(R u1 Z99 1)⟩,⟨(R Z1169 u24 24),Z4436,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u45 (R u39 Z1886 39) 45),Z5159,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨Z2645,(R (R Z5770 u42 42) u106 106),Z2645,Z2645⟩⟩,⟨⟨(R u39 Z310 39),Z3617,(R Z7244 u28 28),(R u39 Z310 39)⟩,⟨Z1380,(R (R Z4594 u42 42) u106 106),Z1380,Z1380⟩,⟨Z2049,Z5386,Z2049,Z2049⟩,⟨(R u86 Z2779 86),Z5872,(R u86 Z2779 86),(R u86 Z2779 86)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z3818,Z7546,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1507 29),Z4718,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2285,(R (R Z5569 u42 42) u106 106),Z2285,Z2285⟩,⟨Z2961,Z6428,Z2961,Z2961⟩⟩,⟨⟨Z979,(R Z4047 u72 72),(R (R Z7758 u64 64) u128 128),Z979⟩,⟨(R u39 Z1783 39),(R Z4867 u72 72),(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u113 Z2506 113),(R (R Z5665 u42 42) u106 106),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3087,Z6758,Z3087,Z3087⟩⟩⟩,⟨⟨⟨Z139,Z3434,Z7014,Z139⟩,⟨Z1200,(R (R Z4487 u42 42) u106 106),Z1200,Z1200⟩,⟨Z1953,Z5182,Z1953,Z1953⟩,⟨Z2666,(R (R Z5800 u42 42) u106 106),Z2666,Z2666⟩⟩,⟨⟨(R u1 Z408 1),Z3656,Z7278,(R u1 Z408 1)⟩,⟨Z1402,(R (R Z4650 u42 42) u106 106),Z1402,Z1402⟩,⟨(R Z2133 u106 106),Z5409,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u39 Z2807 39),Z6024,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R u80 (R u79 Z755 79) 80),Z3863,Z7605,(R u80 (R u79 Z755 79) 80)⟩,⟨(R u29 Z1566 29),(R Z4765 u72 72),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2319 109),Z5592,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z2997 u106 106),Z6548,(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R u88 Z1016 88),Z4168,Z7801,(R u88 Z1016 88)⟩,⟨Z1822,(R Z4901 u72 72),Z1822,Z1822⟩,⟨Z2522,(R (R Z5692 u42 42) u106 106),Z2522,Z2522⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z6817 u64 64) u128 128),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z3179 u64 64),(R Z6833 u28 28),(R u1 Z12 1)⟩,⟨(R u88 Z1022 88),Z4176,(R (R Z7814 u64 64) u128 128),(R u88 Z1022 88)⟩,⟨Z1827,Z5079,Z1827,Z1827⟩,⟨(R u49 Z2527 49),Z5697,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u12 Z156 12),Z3454,Z7022,(R u12 Z156 12)⟩,⟨(R u88 (R u86 Z1238 86) 88),Z4498,(R u88 (R u86 Z1238 86) 88),(R u88 (R u86 Z1238 86) 88)⟩,⟨Z1961,Z5187,Z1961,Z1961⟩,⟨Z2671,Z5805,Z2671,Z2671⟩⟩,⟨⟨(R u65 Z440 65),Z3677,Z7318,(R u65 Z440 65)⟩,⟨Z1408,(R (R Z4656 u42 42) u106 106),Z1408,Z1408⟩,⟨Z2198,Z5416,Z2198,Z2198⟩,⟨Z2828,(R Z6060 u28 28),Z2828,Z2828⟩⟩,⟨⟨(R u79 (R Z776 u77 77) 79),Z3874,(R (R Z7617 u64 64) u128 128),(R u79 (R Z776 u77 77) 79)⟩,⟨(R u93 Z1590 93),(R Z4789 u72 72),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 (R Z2328 u77 77) 109),Z5603,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3006,(R (R Z6565 u64 64) u128 128),Z3006,Z3006⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3254,Z6852,(R u65 Z34 65)⟩,⟨(R u29 Z1056 29),Z4300,(R (R Z7848 u64 64) u128 128),(R u29 Z1056 29)⟩,⟨Z1847,Z5114,Z1847,Z1847⟩,⟨Z2574,Z5722,Z2574,Z2574⟩⟩,⟨⟨(R u1 Z200 1),Z3508,Z7101,(R u1 Z200 1)⟩,⟨Z1307,Z4533,Z1307,Z1307⟩,⟨(R u39 Z1984 39),Z5350,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u113 Z2720 113),(R (R Z5842 u42 42) u106 106),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z3735,(R (R Z7382 u64 64) u128 128),(R (R Z507 u76 76) u106 106)⟩,⟨(R Z1465 u76 76),Z4677,(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨Z2225,Z5527,Z2225,Z2225⟩,⟨Z2867,Z6172,Z2867,Z2867⟩⟩,⟨⟨(R Z905 u22 22),Z3963,(R Z7705 u28 28),(R Z905 u22 22)⟩,⟨(R u88 (R u80 Z1649 80) 88),(R Z4827 u72 72),(R u88 (R u80 Z1649 80) 88),(R u88 (R u80 Z1649 80) 88)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R (R Z5632 u42 42) u106 106),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3035,Z6660,Z3035,Z3035⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3331,(R (R Z6882 u64 64) u128 128),(R u65 Z66 65)⟩,⟨(R u88 (R u86 Z1135 86) 88),Z4402,(R u88 (R u86 Z1135 86) 88),(R u88 (R u86 Z1135 86) 88)⟩,⟨Z1863,(R (R Z5141 u42 42) u106 106),Z1863,Z1863⟩,⟨(R u113 Z2612 113),Z5746,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u86 Z281 86),Z3577,(R Z7204 u28 28),(R u86 Z281 86)⟩,⟨Z1349,Z4565,Z1349,Z1349⟩,⟨(R u39 Z2038 39),Z5373,(R u39 Z2038 39),(R u39 Z2038 39)⟩,⟨Z2768,Z5858,Z2768,Z2768⟩⟩,⟨⟨Z558,Z3774,Z7522,Z558⟩,⟨(R u93 Z1489 93),Z4704,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2250,Z5550,Z2250,Z2250⟩,⟨(R u113 Z2928 113),Z6288,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z944,(R Z4027 u72 72),Z7737,Z944⟩,⟨Z1750,(R (R (R Z4852 u42 42) u72 72) u106 106),Z1750,Z1750⟩,⟨(R (R Z2460 u16 16) u64 64),Z5648,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3055,Z6734,Z3055,Z3055⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3382,(R (R Z6958 u64 64) u128 128),(R u1 Z104 1)⟩,⟨(R u88 Z1175 88),Z4446,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1924,Z5164,Z1924,Z1924⟩,⟨Z2650,Z5775,Z2650,Z2650⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3633,(R (R Z7256 u64 64) u128 128),(R (R Z349 u72 72) u103 103)⟩,⟨(R Z1385 u28 28),Z4602,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2070,(R (R Z5398 u42 42) u106 106),Z2070,Z2070⟩,⟨Z2792,Z5976,Z2792,Z2792⟩⟩,⟨⟨Z689,Z3830,(R (R Z7556 u64 64) u128 128),Z689⟩,⟨(R u93 (R u86 Z1531 86) 93),Z4730,(R u93 (R u86 Z1531 86) 93),(R u93 (R u86 Z1531 86) 93)⟩,⟨(R (R Z2294 u76 76) u106 106),Z5574,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z2973,(R Z6496 u28 28),Z2973,Z2973⟩⟩,⟨⟨Z985,Z4146,Z7771,Z985⟩,⟨Z1801,(R (R (R Z4883 u42 42) u72 72) u106 106),Z1801,Z1801⟩,⟨(R u113 Z2511 113),Z5674,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3098,Z6774,Z3098,Z3098⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3202,(R (R (R Z6838 u28 28) u64 64) u128 128),(R u65 Z21 65)⟩,⟨(R u88 Z1026 88),Z4186,(R (R Z7822 u64 64) u128 128),(R u88 Z1026 88)⟩,⟨Z1831,Z5084,Z1831,Z1831⟩,⟨(R u49 Z2531 49),Z5701,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u12 Z161 12),Z3488,(R (R Z7067 u64 64) u128 128),(R u12 Z161 12)⟩,⟨(R u88 (R Z1252 u72 72) 88),Z4506,(R u88 (R Z1252 u72 72) 88),(R u88 (R Z1252 u72 72) 88)⟩,⟨Z1966,Z5191,Z1966,Z1966⟩,⟨Z2675,Z5809,Z2675,Z2675⟩⟩,⟨⟨(R Z455 u77 77),Z3684,(R Z7343 u28 28),(R Z455 u77 77)⟩,⟨Z1412,(R (R Z4662 u42 42) u106 106),Z1412,Z1412⟩,⟨Z2210,(R (R Z5514 u42 42) u106 106),Z2210,Z2210⟩,⟨(R Z2836 u103 103),Z6080,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z3878,(R Z7688 u28 28),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u93 Z1594 93),(R Z4795 u72 72),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 Z2333 45),(R (R Z5610 u42 42) u106 106),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3016,Z6596,Z3016,Z3016⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3260 u128 128),Z6858,(R u1 Z38 1)⟩,⟨(R u93 (R u86 Z1076 86) 93),Z4310,(R u93 (R u86 Z1076 86) 93),(R u93 (R u86 Z1076 86) 93)⟩,⟨Z1851,Z5122,Z1851,Z1851⟩,⟨(R u49 Z2578 49),(R (R Z5733 u42 42) u106 106),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3524,(R Z7124 u28 28),(R u65 Z233 65)⟩,⟨(R Z1330 u28 28),Z4538,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u39 Z1998 39),Z5354,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨Z2737,(R (R Z5846 u42 42) u106 106),Z2737,Z2737⟩⟩,⟨⟨Z512,Z3758,(R (R Z7394 u64 64) u128 128),Z512⟩,⟨(R u29 Z1471 29),Z4683,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2232,Z5533,Z2232,Z2232⟩,⟨(R u88 Z2876 88),Z6212,(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨(R u86 Z920 86),(R Z4000 u72 72),(R (R (R Z7711 u28 28) u64 64) u128 128),(R u86 Z920 86)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z4834 u72 72),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R (R Z5636 u42 42) u106 106),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3042,(R (R Z6688 u64 64) u128 128),Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3339,Z6901,(R u65 Z70 65)⟩,⟨(R u86 Z1140 86),Z4411,(R u86 Z1140 86),(R u86 Z1140 86)⟩,⟨Z1867,Z5145,Z1867,Z1867⟩,⟨(R u113 Z2616 113),(R (R Z5754 u42 42) u106 106),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z291,Z3594,(R Z7216 u28 28),Z291⟩,⟨Z1355,Z4573,Z1355,Z1355⟩,⟨Z2042,Z5378,Z2042,Z2042⟩,⟨Z2772,Z5863,Z2772,Z2772⟩⟩,⟨⟨(R u12 Z574 12),Z3797,Z7532,(R u12 Z574 12)⟩,⟨(R u93 Z1495 93),Z4709,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u12 Z2260 12),Z5555,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z2942,Z6368,Z2942,Z2942⟩⟩,⟨⟨Z959,(R Z4035 u72 72),Z7743,Z959⟩,⟨(R Z1760 u106 106),(R Z4858 u72 72),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u80 Z2474 80),Z5652,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨(R (R Z3075 u28 28) u64 64),Z6744,(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3393,(R Z6985 u28 28),(R u65 Z118 65)⟩,⟨(R u88 Z1180 88),Z4464,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1939,(R (R Z5175 u42 42) u106 106),Z1939,Z1939⟩,⟨Z2654,Z5782,Z2654,Z2654⟩⟩,⟨⟨Z366,Z3641,(R (R Z7264 u64 64) u128 128),Z366⟩,⟨Z1391,Z4611,Z1391,Z1391⟩,⟨(R (R Z2080 u72 72) u103 103),(R (R Z5402 u42 42) u106 106),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R u39 Z2797 39),Z5996,(R u39 Z2797 39),(R u39 Z2797 39)⟩⟩,⟨⟨(R Z695 u16 16),Z3848,(R Z7579 u28 28),(R Z695 u16 16)⟩,⟨(R u93 (R u86 Z1535 86) 93),(R Z4754 u72 72),(R u93 (R u86 Z1535 86) 93),(R u93 (R u86 Z1535 86) 93)⟩,⟨(R u45 Z2306 45),Z5579,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2985,(R Z6516 u28 28),Z2985,Z2985⟩⟩,⟨⟨Z992,Z4155,(R (R Z7781 u64 64) u128 128),Z992⟩,⟨(R Z1814 u103 103),(R (R (R Z4887 u42 42) u72 72) u106 106),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2515 113),Z5678,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3102,Z6799,Z3102,Z3102⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3208 u128 128),Z6842,(R u65 Z25 65)⟩,⟨Z1030,Z4274,(R (R Z7829 u64 64) u128 128),Z1030⟩,⟨Z1835,Z5104,Z1835,Z1835⟩,⟨(R u113 Z2551 113),Z5706,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),Z3495,Z7086,(R (R Z188 u72 72) u76 76)⟩,⟨(R u29 Z1267 29),Z4520,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1971,(R (R Z5333 u42 42) u106 106),Z1971,Z1971⟩,⟨Z2679,Z5813,Z2679,Z2679⟩⟩,⟨⟨Z465,Z3696,(R Z7348 u28 28),Z465⟩,⟨Z1446,(R (R Z4666 u42 42) u106 106),Z1446,Z1446⟩,⟨Z2215,Z5518,Z2215,Z2215⟩,⟨Z2840,Z6116,Z2840,Z2840⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z3882,(R (R (R Z7696 u28 28) u64 64) u128 128),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R (R Z1628 u24 24) u28 28) u64 64),(R Z4814 u72 72),(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R (R Z1628 u24 24) u28 28) u64 64)⟩,⟨(R u109 Z2357 109),Z5616,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3026,Z6632,Z3026,Z3026⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3318,Z6864,(R u1 Z42 1)⟩,⟨(R u88 (R u86 Z1122 86) 88),Z4381,(R u88 (R u86 Z1122 86) 88),(R u88 (R u86 Z1122 86) 88)⟩,⟨Z1855,Z5127,Z1855,Z1855⟩,⟨(R u49 Z2588 49),(R (R Z5737 u42 42) u106 106),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z251,Z3542,Z7150,Z251⟩,⟨Z1341,Z4546,Z1341,Z1341⟩,⟨(R u39 Z2002 39),Z5364,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨Z2748,(R (R Z5850 u42 42) u106 106),Z2748,Z2748⟩⟩,⟨⟨(R u12 Z521 12),Z3762,Z7492,(R u12 Z521 12)⟩,⟨(R u29 Z1475 29),Z4688,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2238,Z5539,Z2238,Z2238⟩,⟨(R u88 Z2885 88),Z6244,(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨Z924,(R Z4008 u72 72),(R (R (R Z7722 u28 28) u64 64) u128 128),Z924⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z4838 u72 72),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 Z2420 109),Z5640,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3046,Z6704,Z3046,Z3046⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3353,(R (R Z6916 u64 64) u128 128),(R u1 Z89 1)⟩,⟨Z1161,Z4426,Z1161,Z1161⟩,⟨Z1871,Z5151,Z1871,Z1871⟩,⟨Z2633,Z5760,Z2633,Z2633⟩⟩,⟨⟨Z300,Z3614,(R Z7240 u28 28),Z300⟩,⟨Z1359,Z4587,Z1359,Z1359⟩,⟨Z2046,(R (R Z5383 u42 42) u106 106),Z2046,Z2046⟩,⟨(R u86 Z2776 86),Z5867,(R u86 Z2776 86),(R u86 Z2776 86)⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),Z3811,Z7537,(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R u29 Z1503 29),Z4713,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2273,(R (R Z5566 u42 42) u106 106),Z2273,Z2273⟩,⟨Z2953,Z6412,Z2953,Z2953⟩⟩,⟨⟨Z970,(R Z4043 u72 72),Z7750,Z970⟩,⟨Z1765,(R Z4864 u72 72),Z1765,Z1765⟩,⟨(R u49 Z2490 49),Z5660,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3081,Z6755,Z3081,Z3081⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3403,(R (R Z7000 u64 64) u128 128),(R u65 Z128 65)⟩,⟨(R u88 Z1184 88),Z4475,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1946,Z5179,Z1946,Z1946⟩,⟨Z2663,(R (R Z5797 u42 42) u106 106),Z2663,Z2663⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3649,Z7272,(R (R Z378 u16 16) u24 24)⟩,⟨Z1395,Z4618,Z1395,Z1395⟩,⟨(R u45 Z2096 45),Z5406,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u39 Z2804 39),Z6012,(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨(R u80 Z710 80),Z3857,(R Z7583 u28 28),(R u80 Z710 80)⟩,⟨(R u29 Z1555 29),(R Z4759 u72 72),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2315 109),Z5585,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2994,(R (R (R Z6532 u28 28) u64 64) u128 128),Z2994,Z2994⟩⟩,⟨⟨(R (R Z1010 u24 24) u28 28),(R (R Z4164 u42 42) u106 106),(R (R Z7793 u64 64) u128 128),(R (R Z1010 u24 24) u28 28)⟩,⟨Z1819,(R Z4898 u72 72),Z1819,Z1819⟩,⟨(R u113 Z2519 113),(R (R Z5689 u42 42) u106 106),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6810,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z3233 u64 64),Z6848,(R u65 Z29 65)⟩,⟨(R u88 Z1034 88),(R (R Z4288 u42 42) u106 106),(R (R Z7836 u64 64) u128 128),(R u88 Z1034 88)⟩,⟨Z1840,Z5110,Z1840,Z1840⟩,⟨(R u113 Z2555 113),(R (R Z5718 u42 42) u106 106),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z3501,Z7092,(R (R Z192 u72 72) u76 76)⟩,⟨(R u93 Z1292 93),(R (R Z4528 u42 42) u106 106),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1975,Z5343,Z1975,Z1975⟩,⟨(R u113 Z2708 113),(R (R Z5838 u42 42) u106 106),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z484 u42 42),Z3722,(R (R Z7369 u64 64) u128 128),(R Z484 u42 42)⟩,⟨(R Z1460 u76 76),(R (R Z4670 u42 42) u106 106),(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨Z2220,Z5522,Z2220,Z2220⟩,⟨Z2852,Z6156,Z2852,Z2852⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z3886,(R Z7700 u28 28),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R Z4822 u72 72),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u109 Z2364 109),Z5621,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3031,Z6648,Z3031,Z3031⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3325,(R (R Z6873 u64 64) u128 128),(R u65 Z62 65)⟩,⟨(R u86 Z1128 86),(R (R Z4396 u42 42) u106 106),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z1859,Z5133,Z1859,Z1859⟩,⟨(R u113 Z2602 113),Z5742,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z269,Z3566,(R (R Z7157 u64 64) u128 128),Z269⟩,⟨Z1345,Z4552,Z1345,Z1345⟩,⟨(R u39 Z2034 39),Z5369,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R Z2759 u22 22),Z5854,(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨Z554,Z3767,(R Z7513 u28 28),Z554⟩,⟨(R u93 Z1484 93),Z4696,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2242,(R (R Z5544 u42 42) u106 106),Z2242,Z2242⟩,⟨(R u49 Z2902 49),Z6272,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z936,(R Z4016 u72 72),(R (R (R Z7732 u28 28) u64 64) u128 128),Z936⟩,⟨(R Z1734 u42 42),(R Z4846 u72 72),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R Z2456 u64 64),Z5644,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3050,Z6715,Z3050,Z3050⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3372,(R (R Z6931 u64 64) u128 128),(R u1 Z100 1)⟩,⟨(R Z1170 u24 24),(R (R Z4441 u42 42) u106 106),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u109 Z1905 109),Z5160,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2646,(R (R Z5771 u42 42) u106 106),Z2646,Z2646⟩⟩,⟨⟨(R u39 Z316 39),Z3618,(R Z7245 u28 28),(R u39 Z316 39)⟩,⟨(R Z1381 u28 28),(R (R Z4595 u42 42) u106 106),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2050,Z5387,Z2050,Z2050⟩,⟨(R u86 Z2780 86),Z5956,(R u86 Z2780 86),(R u86 Z2780 86)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z3823,Z7548,(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1510 29),Z4720,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R (R Z2290 u76 76) u106 106),(R (R Z5570 u42 42) u106 106),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨Z2964,Z6432,Z2964,Z2964⟩⟩,⟨⟨Z980,(R Z4048 u72 72),(R (R Z7762 u64 64) u128 128),Z980⟩,⟨(R u39 Z1784 39),(R (R (R Z4869 u42 42) u72 72) u106 106),(R u39 Z1784 39),(R u39 Z1784 39)⟩,⟨(R u113 Z2507 113),Z5666,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3088,Z6759,Z3088,Z3088⟩⟩⟩,⟨⟨⟨Z141,Z3437,(R (R Z7015 u64 64) u128 128),Z141⟩,⟨(R u88 (R u86 Z1228 86) 88),(R (R Z4488 u42 42) u106 106),(R u88 (R u86 Z1228 86) 88),(R u88 (R u86 Z1228 86) 88)⟩,⟨Z1954,Z5183,Z1954,Z1954⟩,⟨Z2667,(R (R Z5801 u42 42) u106 106),Z2667,Z2667⟩⟩,⟨⟨(R u1 Z414 1),Z3660,(R (R Z7282 u64 64) u128 128),(R u1 Z414 1)⟩,⟨Z1403,(R (R Z4651 u42 42) u106 106),Z1403,Z1403⟩,⟨Z2189,Z5410,Z2189,Z2189⟩,⟨Z2809,(R (R Z6025 u64 64) u128 128),Z2809,Z2809⟩⟩,⟨⟨(R u80 (R u79 Z756 79) 80),Z3864,Z7606,(R u80 (R u79 Z756 79) 80)⟩,⟨(R u29 Z1568 29),(R Z4766 u72 72),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2320 109),Z5593,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z2998 u106 106),Z6552,(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨Z1017,Z4172,(R (R Z7802 u64 64) u128 128),Z1017⟩,⟨Z1823,(R Z4902 u72 72),Z1823,Z1823⟩,⟨(R u49 Z2523 49),Z5693,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6829 u28 28),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z3180 u64 64),(R Z6834 u28 28),(R u1 Z18 1)⟩,⟨Z1023,Z4179,(R (R Z7816 u64 64) u128 128),Z1023⟩,⟨Z1828,(R (R Z5081 u42 42) u106 106),Z1828,Z1828⟩,⟨(R u49 Z2528 49),Z5698,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u12 Z158 12),Z3455,(R (R Z7035 u64 64) u128 128),(R u12 Z158 12)⟩,⟨(R u88 (R u86 Z1240 86) 88),Z4500,(R u88 (R u86 Z1240 86) 88),(R u88 (R u86 Z1240 86) 88)⟩,⟨Z1962,Z5188,Z1962,Z1962⟩,⟨Z2672,Z5806,Z2672,Z2672⟩⟩,⟨⟨(R u65 Z441 65),Z3679,(R (R Z7319 u64 64) u128 128),(R u65 Z441 65)⟩,⟨Z1409,(R (R Z4657 u42 42) u106 106),Z1409,Z1409⟩,⟨Z2199,Z5510,Z2199,Z2199⟩,⟨Z2831,Z6064,Z2831,Z2831⟩⟩,⟨⟨(R u80 (R u79 Z806 79) 80),Z3875,Z7618,(R u80 (R u79 Z806 79) 80)⟩,⟨(R u93 (R u79 Z1591 79) 93),(R Z4790 u72 72),(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨Z2329,Z5606,Z2329,Z2329⟩,⟨Z3009,(R (R Z6567 u64 64) u128 128),Z3009,Z3009⟩⟩⟩,⟨⟨⟨Z35,Z3255,(R (R Z6855 u64 64) u128 128),Z35⟩,⟨(R u29 Z1057 29),Z4303,(R (R Z7851 u64 64) u128 128),(R u29 Z1057 29)⟩,⟨Z1848,Z5118,Z1848,Z1848⟩,⟨Z2575,Z5723,Z2575,Z2575⟩⟩,⟨⟨Z218,Z3512,(R (R Z7106 u64 64) u128 128),Z218⟩,⟨Z1324,Z4534,Z1324,Z1324⟩,⟨(R u39 Z1986 39),Z5351,(R u39 Z1986 39),(R u39 Z1986 39)⟩,⟨Z2731,(R (R Z5843 u42 42) u106 106),Z2731,Z2731⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z3739,Z7383,(R (R Z508 u76 76) u106 106)⟩,⟨(R u29 Z1468 29),Z4679,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2229,Z5530,Z2229,Z2229⟩,⟨(R u88 Z2870 88),Z6184,(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R Z906 u22 22),(R Z3980 u72 72),(R Z7706 u28 28),(R Z906 u22 22)⟩,⟨Z1659,(R Z4828 u72 72),Z1659,Z1659⟩,⟨(R u45 Z2385 45),(R (R Z5633 u42 42) u106 106),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3037,(R (R Z6672 u64 64) u128 128),Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3333,(R (R Z6883 u64 64) u128 128),(R u65 Z67 65)⟩,⟨(R u88 (R u86 Z1136 86) 88),Z4404,(R u88 (R u86 Z1136 86) 88),(R u88 (R u86 Z1136 86) 88)⟩,⟨Z1864,Z5142,Z1864,Z1864⟩,⟨(R u113 Z2613 113),Z5748,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z282,Z3578,Z7206,Z282⟩,⟨Z1350,Z4567,Z1350,Z1350⟩,⟨(R u39 Z2039 39),(R (R Z5375 u42 42) u106 106),(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R u86 Z2769 86),Z5859,(R u86 Z2769 86),(R u86 Z2769 86)⟩⟩,⟨⟨(R Z562 u76 76),Z3793,Z7524,(R Z562 u76 76)⟩,⟨(R u93 Z1490 93),Z4706,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u12 Z2251 12),(R (R Z5552 u42 42) u106 106),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u113 Z2933 113),(R (R Z6292 u64 64) u128 128),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z945,(R Z4030 u72 72),(R (R Z7740 u64 64) u128 128),Z945⟩,⟨Z1751,(R Z4855 u72 72),Z1751,Z1751⟩,⟨(R (R Z2461 u16 16) u64 64),Z5649,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3060,Z6735,Z3060,Z3060⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3384,(R (R Z6970 u64 64) u128 128),(R u65 Z115 65)⟩,⟨(R u88 Z1177 88),Z4449,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1928,(R (R Z5172 u42 42) u106 106),Z1928,Z1928⟩,⟨Z2651,Z5776,Z2651,Z2651⟩⟩,⟨⟨Z354,Z3635,Z7257,Z354⟩,⟨Z1388,Z4604,Z1388,Z1388⟩,⟨Z2073,(R (R Z5399 u42 42) u106 106),Z2073,Z2073⟩,⟨(R u39 Z2793 39),Z5980,(R u39 Z2793 39),(R u39 Z2793 39)⟩⟩,⟨⟨(R Z692 u16 16),Z3842,(R (R Z7560 u64 64) u128 128),(R Z692 u16 16)⟩,⟨(R u93 Z1532 93),Z4731,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2297 45),Z5575,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2976,(R Z6500 u28 28),Z2976,Z2976⟩⟩,⟨⟨Z986,Z4148,(R (R Z7775 u64 64) u128 128),Z986⟩,⟨Z1811,(R (R (R Z4884 u42 42) u72 72) u106 106),Z1811,Z1811⟩,⟨(R u113 Z2512 113),Z5675,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3099 u128 128),Z6777,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3205 u128 128),Z6839,(R u65 Z22 65)⟩,⟨(R u88 Z1027 88),Z4187,Z7823,(R u88 Z1027 88)⟩,⟨Z1832,Z5087,Z1832,Z1832⟩,⟨(R u49 Z2532 49),Z5703,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z164,Z3489,Z7082,Z164⟩,⟨Z1254,Z4508,Z1254,Z1254⟩,⟨Z1967,Z5192,Z1967,Z1967⟩,⟨Z2676,Z5810,Z2676,Z2676⟩⟩,⟨⟨Z459,Z3688,(R Z7344 u28 28),Z459⟩,⟨Z1440,(R (R Z4663 u42 42) u106 106),Z1440,Z1440⟩,⟨Z2211,Z5515,Z2211,Z2211⟩,⟨(R Z2837 u103 103),Z6084,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨Z830,Z3879,(R Z7689 u28 28),Z830⟩,⟨(R u93 (R u79 Z1595 79) 93),(R Z4797 u72 72),(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u45 Z2337 45),Z5611,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3017,(R (R Z6599 u64 64) u128 128),Z3017,Z3017⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3261 u128 128),Z6861,(R u1 Z39 1)⟩,⟨(R u93 (R u86 Z1077 86) 93),Z4369,(R u93 (R u86 Z1077 86) 93),(R u93 (R u86 Z1077 86) 93)⟩,⟨Z1852,Z5123,Z1852,Z1852⟩,⟨(R u49 Z2579 49),(R (R Z5734 u42 42) u106 106),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z244 u77 77),Z3536,(R (R (R Z7127 u28 28) u64 64) u128 128),(R Z244 u77 77)⟩,⟨Z1335,Z4540,Z1335,Z1335⟩,⟨(R u39 Z1999 39),Z5357,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨Z2742,(R (R Z5847 u42 42) u106 106),Z2742,Z2742⟩⟩,⟨⟨(R u12 Z515 12),Z3759,(R (R Z7396 u64 64) u128 128),(R u12 Z515 12)⟩,⟨(R u29 Z1472 29),Z4684,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2235,(R (R Z5535 u42 42) u106 106),Z2235,Z2235⟩,⟨Z2878,Z6220,Z2878,Z2878⟩⟩,⟨⟨(R u86 Z921 86),(R Z4003 u72 72),(R Z7712 u28 28),(R u86 Z921 86)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z4835 u72 72),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2409 109),(R (R Z5637 u42 42) u106 106),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3043,Z6692,Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3341,(R Z6906 u28 28),(R u65 Z71 65)⟩,⟨(R u86 Z1146 86),Z4414,(R u86 Z1146 86),(R u86 Z1146 86)⟩,⟨Z1868,Z5146,Z1868,Z1868⟩,⟨(R u113 Z2617 113),Z5756,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u86 Z292 86),Z3595,(R (R Z7226 u64 64) u128 128),(R u86 Z292 86)⟩,⟨Z1356,Z4576,Z1356,Z1356⟩,⟨Z2043,Z5379,Z2043,Z2043⟩,⟨(R u86 Z2773 86),Z5864,(R u86 Z2773 86),(R u86 Z2773 86)⟩⟩,⟨⟨(R u12 Z580 12),Z3799,Z7533,(R u12 Z580 12)⟩,⟨(R u93 Z1497 93),Z4710,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u12 Z2261 12),Z5556,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z2946,(R (R Z6400 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨Z960,(R Z4036 u72 72),(R (R Z7747 u64 64) u128 128),Z960⟩,⟨Z1761,(R Z4859 u72 72),Z1761,Z1761⟩,⟨(R u80 Z2476 80),Z5654,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R (R Z3077 u28 28) u64 64),Z6746,(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3395,(R Z6990 u28 28),(R u65 Z125 65)⟩,⟨(R u88 Z1181 88),Z4466,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1940,(R (R Z5176 u42 42) u106 106),Z1940,Z1940⟩,⟨Z2659,Z5784,Z2659,Z2659⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3642,Z7265,(R (R Z374 u16 16) u24 24)⟩,⟨Z1392,Z4614,Z1392,Z1392⟩,⟨(R (R Z2081 u72 72) u103 103),Z5403,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨(R u39 Z2801 39),Z6000,(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨Z696,Z3850,(R Z7580 u28 28),Z696⟩,⟨(R u93 Z1536 93),(R Z4755 u72 72),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2312 45),Z5580,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2987,(R Z6520 u28 28),Z2987,Z2987⟩⟩,⟨⟨Z993,Z4156,Z7782,Z993⟩,⟨Z1815,(R (R (R Z4888 u42 42) u72 72) u106 106),Z1815,Z1815⟩,⟨(R u113 Z2516 113),Z5679,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R Z3103 u128 128),Z6801,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3209,Z6843,(R u65 Z26 65)⟩,⟨Z1031,Z4276,(R (R Z7831 u64 64) u128 128),Z1031⟩,⟨Z1836,Z5106,Z1836,Z1836⟩,⟨(R u113 Z2552 113),Z5707,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3496,Z7088,(R (R Z189 u72 72) u76 76)⟩,⟨(R u93 Z1281 93),(R (R Z4525 u42 42) u106 106),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1972,Z5334,Z1972,Z1972⟩,⟨Z2680,Z5814,Z2680,Z2680⟩⟩,⟨⟨(R u12 Z470 12),Z3716,(R (R (R Z7352 u28 28) u64 64) u128 128),(R u12 Z470 12)⟩,⟨Z1448,(R (R Z4667 u42 42) u106 106),Z1448,Z1448⟩,⟨Z2217,Z5519,Z2217,Z2217⟩,⟨Z2841,Z6132,Z2841,Z2841⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z3883,(R Z7697 u28 28),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z4815 u72 72),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u109 Z2358 109),(R (R Z5618 u42 42) u106 106),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3028,Z6636,Z3028,Z3028⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3319,Z6865,(R u1 Z43 1)⟩,⟨(R u88 (R u86 Z1124 86) 88),Z4386,(R u88 (R u86 Z1124 86) 88),(R u88 (R u86 Z1124 86) 88)⟩,⟨Z1856,Z5129,Z1856,Z1856⟩,⟨(R u49 Z2589 49),Z5738,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z258,Z3543,(R (R Z7151 u64 64) u128 128),Z258⟩,⟨Z1342,Z4547,Z1342,Z1342⟩,⟨Z2030,(R (R Z5366 u42 42) u106 106),Z2030,Z2030⟩,⟨Z2751,(R (R Z5851 u42 42) u106 106),Z2751,Z2751⟩⟩,⟨⟨(R u12 Z522 12),Z3763,Z7494,(R u12 Z522 12)⟩,⟨(R u29 Z1476 29),Z4690,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2239,Z5540,Z2239,Z2239⟩,⟨(R Z2887 u128 128),(R Z6252 u28 28),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u86 Z926 86),(R Z4011 u72 72),(R (R (R Z7726 u28 28) u64 64) u128 128),(R u86 Z926 86)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z4840 u72 72),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 (R u79 Z2421 79) 109),Z5641,(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩,⟨Z3047,(R (R Z6708 u64 64) u128 128),Z3047,Z3047⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3357,(R Z6921 u28 28),(R u1 Z91 1)⟩,⟨Z1165,Z4429,Z1165,Z1165⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5155,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2635,(R (R Z5768 u42 42) u106 106),Z2635,Z2635⟩⟩,⟨⟨(R u39 Z304 39),Z3615,(R Z7242 u28 28),(R u39 Z304 39)⟩,⟨Z1360,Z4588,Z1360,Z1360⟩,⟨Z2047,Z5384,Z2047,Z2047⟩,⟨Z2777,Z5868,Z2777,Z2777⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),Z3813,(R (R Z7538 u64 64) u128 128),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R u29 Z1504 29),Z4714,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2274,(R (R Z5567 u42 42) u106 106),Z2274,Z2274⟩,⟨Z2957,Z6416,Z2957,Z2957⟩⟩,⟨⟨Z971,(R Z4044 u72 72),(R (R Z7753 u64 64) u128 128),Z971⟩,⟨(R u39 Z1770 39),(R Z4865 u72 72),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2496 49),Z5661,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3082,Z6756,Z3082,Z3082⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3417,(R (R Z7008 u64 64) u128 128),(R u65 Z129 65)⟩,⟨Z1186,Z4479,Z1186,Z1186⟩,⟨Z1948,Z5180,Z1948,Z1948⟩,⟨Z2664,(R (R Z5798 u42 42) u106 106),Z2664,Z2664⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3651,Z7273,(R (R Z379 u16 16) u24 24)⟩,⟨Z1396,Z4619,Z1396,Z1396⟩,⟨(R u109 Z2121 109),Z5407,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2805,Z6016,Z2805,Z2805⟩⟩,⟨⟨(R u80 Z712 80),Z3860,(R Z7584 u28 28),(R u80 Z712 80)⟩,⟨(R u29 Z1557 29),(R (R (R Z4761 u42 42) u72 72) u106 106),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2316 109),Z5586,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z2995 u106 106),Z6536,(R Z2995 u106 106),(R Z2995 u106 106)⟩⟩,⟨⟨(R (R Z1014 u24 24) u28 28),Z4165,Z7797,(R (R Z1014 u24 24) u28 28)⟩,⟨Z1820,(R Z4899 u72 72),Z1820,Z1820⟩,⟨(R u113 Z2520 113),(R (R Z5690 u42 42) u106 106),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6811,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z3234 u64 64),Z6849,(R u65 Z30 65)⟩,⟨Z1035,Z4291,(R (R Z7839 u64 64) u128 128),Z1035⟩,⟨Z1841,Z5111,Z1841,Z1841⟩,⟨(R u113 Z2556 113),Z5719,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z3503,Z7093,(R (R Z193 u72 72) u76 76)⟩,⟨(R u93 Z1293 93),Z4529,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1976,(R (R Z5345 u42 42) u106 106),Z1976,Z1976⟩,⟨(R u113 Z2713 113),(R (R Z5839 u42 42) u106 106),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z491,Z3726,Z7370,Z491⟩,⟨(R Z1462 u76 76),(R (R Z4671 u42 42) u106 106),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨Z2222,Z5523,Z2222,Z2222⟩,⟨(R (R Z2864 u24 24) u64 64),Z6160,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z3939,(R Z7701 u28 28),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u80 Z1638 80),(R Z4823 u72 72),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u109 Z2365 109),Z5622,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3032,(R (R Z6651 u64 64) u128 128),Z3032,Z3032⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3326,Z6875,(R u65 Z63 65)⟩,⟨(R u88 (R u86 Z1132 86) 88),Z4398,(R u88 (R u86 Z1132 86) 88),(R u88 (R u86 Z1132 86) 88)⟩,⟨Z1860,Z5136,Z1860,Z1860⟩,⟨(R u113 Z2603 113),Z5743,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z270 u22 22),Z3570,Z7161,(R Z270 u22 22)⟩,⟨Z1346,(R (R Z4562 u42 42) u106 106),Z1346,Z1346⟩,⟨(R u39 Z2035 39),Z5370,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨Z2762,Z5855,Z2762,Z2762⟩⟩,⟨⟨(R u79 Z555 79),Z3769,(R Z7515 u28 28),(R u79 Z555 79)⟩,⟨(R u93 Z1485 93),Z4699,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2247,Z5546,Z2247,Z2247⟩,⟨(R u49 Z2907 49),Z6276,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z941,(R (R (R Z4022 u42 42) u72 72) u106 106),Z7733,Z941⟩,⟨Z1735,(R Z4847 u72 72),Z1735,Z1735⟩,⟨(R Z2457 u16 16),Z5645,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3051,(R Z6720 u28 28),Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3373,Z6950,(R u1 Z101 1)⟩,⟨(R Z1171 u24 24),(R (R Z4442 u42 42) u106 106),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u109 Z1906 109),Z5161,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2647,(R (R Z5772 u42 42) u106 106),Z2647,Z2647⟩⟩,⟨⟨(R Z321 u15 15),Z3619,(R (R (R Z7247 u28 28) u64 64) u128 128),(R Z321 u15 15)⟩,⟨(R Z1382 u28 28),(R (R Z4596 u42 42) u106 106),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2056,Z5388,Z2056,Z2056⟩,⟨Z2781,Z5960,Z2781,Z2781⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z3826,(R (R Z7551 u64 64) u128 128),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1527 93),Z4722,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2291 u76 76) u106 106),(R (R Z5571 u42 42) u106 106),(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨(R Z2967 u42 42),Z6440,(R Z2967 u42 42),(R Z2967 u42 42)⟩⟩,⟨⟨Z981,Z4134,(R (R Z7765 u64 64) u128 128),Z981⟩,⟨Z1789,(R Z4872 u72 72),Z1789,Z1789⟩,⟨(R u113 Z2508 113),Z5667,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3092,(R (R Z6763 u64 64) u128 128),Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3439,Z7017,(R u12 Z146 12)⟩,⟨(R u88 (R u86 Z1229 86) 88),Z4490,(R u88 (R u86 Z1229 86) 88),(R u88 (R u86 Z1229 86) 88)⟩,⟨Z1956,Z5184,Z1956,Z1956⟩,⟨Z2668,Z5802,Z2668,Z2668⟩⟩,⟨⟨(R u1 Z415 1),Z3671,(R (R Z7291 u64 64) u128 128),(R u1 Z415 1)⟩,⟨Z1405,(R (R Z4652 u42 42) u106 106),Z1405,Z1405⟩,⟨Z2193,Z5411,Z2193,Z2193⟩,⟨Z2815,(R (R Z6028 u64 64) u128 128),Z2815,Z2815⟩⟩,⟨⟨(R u80 (R u79 Z757 79) 80),Z3866,(R (R Z7611 u64 64) u128 128),(R u80 (R u79 Z757 79) 80)⟩,⟨(R u93 Z1580 93),(R Z4767 u72 72),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2322 109),Z5596,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2999,Z6556,Z2999,Z2999⟩⟩,⟨⟨Z1018,Z4173,Z7803,Z1018⟩,⟨Z1824,(R Z4903 u72 72),Z1824,Z1824⟩,⟨(R u49 Z2524 49),Z5694,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6830 u28 28),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39019 ok39019)
