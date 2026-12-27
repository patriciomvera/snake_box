import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
private def s19725 : Store4 := (node (node (node (node (node (node (lf 1161938600137375748) (lf 131955757547606) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 61026184060943) (lf 130851950936086) (lf 61026184060943) (lf 61026184060943)) (lf 9076798001593970114710) (lf 3408159)) (node (node (lf 112711552868493) (lf 16375832692) (lf 112711552868493) (lf 112711552868493)) (node (lf 101717107957911) (lf 134153572876356) (lf 101717107957911) (lf 101717107957911)) (lf 1892581) (lf 7527046280379342618640)) (node (node (lf 118207768879251) (lf 114358336749576) (lf 118207768879251) (lf 118207768879251)) (node (lf 12819292335) (lf 7305739412282139934768) (lf 12819292335) (lf 12819292335)) (lf 1957999) (lf 95668115193886)) (node (node (lf 15302230181) (lf 82472767504396) (lf 15302230181) (lf 15302230181)) (node (lf 112713566560397) (lf 972886379753832518) (lf 112713566560397) (lf 112713566560397)) (lf 17114783987) (lf 7527091332868290822190))) (node (node (node (lf 11074117765) (lf 891797947497889800) (lf 11074117765) (lf 11074117765)) (node (lf 8781505959783715618958) (lf 8560172038198548529174) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 123159866687640) (lf 3522881)) (node (node (lf 783705509597364358) (lf 882802294390292528) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1515577) (lf 13959692368) (lf 1515577) (lf 1515577)) (lf 15906676901) (lf 105562780467216)) (node (node (lf 7896026205551422750854) (lf 6789149491433807593480) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 106115490054320) (lf 8781587024572645507120) (lf 106115490054320) (lf 106115490054320)) (lf 70926084202605) (lf 7896071241543333707806)) (node (node (lf 7046750245) (lf 118756785979406) (lf 7046750245) (lf 7046750245)) (node (lf 5436448785) (lf 8781695132953935151192) (lf 5436448785) (lf 5436448785)) (lf 16577798329) (lf 117659958689846))) (node (node (node (lf 13355901063) (lf 936833944174329870) (lf 13355901063) (lf 13355901063)) (node (lf 35737416605713) (lf 101166210285606) (lf 35737416605713) (lf 35737416605713)) (lf 15101305037) (lf 3473761)) (node (node (lf 97316511015049) (lf 972891879123910736) (lf 97316511015049) (lf 97316511015049)) (node (lf 1548467) (lf 15972958318) (lf 1548467) (lf 1548467)) (lf 15503777959) (lf 9371720692151699734552)) (node (node (lf 84122774184073) (lf 7969822176946659196936) (lf 84122774184073) (lf 84122774184073)) (node (lf 7047012421) (lf 8781532985775163473976) (lf 7047012421) (lf 7047012421)) (lf 70926084153393) (lf 105564659515436)) (node (node (lf 7046897673) (lf 134150351650836) (lf 7046897673) (lf 7046897673)) (lf 1080987069898653840) (lf 15839494332) (lf 1966192))) (node (node (node (lf 9597722763) (lf 972862741730230294) (lf 9597722763) (lf 9597722763)) (node (lf 132504104607889) (lf 11812208688) (lf 132504104607889) (lf 132504104607889)) (lf 1843297) (lf 3506559)) (node (node (lf 14161191059) (lf 7969660047360073564168) (lf 14161191059) (lf 14161191059)) (node (lf 1548461) (lf 9076770951952484466724) (lf 1548461) (lf 1548461)) (lf 1941613) (lf 9371810764144247308312)) (node (node (lf 19059081228) (lf 7969930263337716285448) (lf 19059081228) (lf 19059081228)) (node (lf 7047094281) (lf 8560262135479863541828) (lf 7047094281) (lf 7047094281)) (lf 1085498367919390896) (lf 112161729380396)) (node (node (lf 130303739125925) (lf 9076680871163843870740) (lf 130303739125925) (lf 130303739125925)) (lf 103367511432038939215151126) (lf 3326211) (lf 8855401025763917086774)))) (node (node (node (node (lf 1138823) (lf 9371954913417183887446) (lf 1138823) (lf 1138823)) (node (lf 91277957880799342247591950) (lf 7305649325995941199894) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (lf 5973401625) (lf 3522847)) (node (node (lf 918828891648401540) (lf 828752501791981604) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 135802102669479) (lf 118760544075846) (lf 135802102669479) (lf 135802102669479)) (lf 1990887) (lf 95667175669776)) (node (node (lf 118207768879239) (lf 130851011411976) (lf 118207768879239) (lf 118207768879239)) (node (lf 17114325167) (lf 7969876242132420296752) (lf 17114325167) (lf 17114325167)) (lf 140203907735783) (lf 105563719991326)) (node (node (lf 3691372583) (lf 130851279847436) (lf 3691372583) (lf 3691372583)) (node (lf 130306155323533) (lf 8781713137456840015942) (lf 130306155323533) (lf 130306155323533)) (lf 17114783959) (lf 105564793733166))) (node (node (node (lf 13221798021) (lf 1071941932593037320) (lf 13221798021) (lf 13221798021)) (node (lf 35737416622125) (lf 91270471270436) (lf 35737416622125) (lf 35737416622125)) (lf 1558312547588390986) (lf 3391829)) (node (node (lf 1187857) (lf 1098975076504469552) (lf 1187857) (lf 1187857)) (node (lf 4362543129) (lf 134154915053656) (lf 4362543129) (lf 4362543129)) (lf 7986864231) (lf 9371864802941729341456)) (node (node (lf 48929945346069) (lf 8707610875103090622472) (lf 48929945346069) (lf 48929945346069)) (node (lf 13691822212) (lf 972874285125926960) (lf 13691822212) (lf 13691822212)) (lf 62129856913489) (lf 7896125284738862252062)) (node (node (lf 3825524745) (lf 972855593428254734) (lf 3825524745) (lf 3825524745)) (node (lf 6510223377) (lf 1071975467160813656) (lf 6510223377) (lf 6510223377)) (lf 16443449529) (lf 1572928))) (node (node (node (lf 1677860873) (lf 698140415546802196) (lf 1677860873) (lf 1677860873)) (node (lf 7583834161) (lf 127554489745446) (lf 7583834161) (lf 7583834161)) (lf 6510338135) (lf 3195235)) (node (node (lf 114908697043081) (lf 5460866824533992112136) (lf 114908697043081) (lf 114908697043081)) (node (lf 1564843) (lf 6789149506826970382372) (lf 1564843) (lf 1564843)) (lf 16175145191) (lf 105563317338136)) (node (node (lf 119309428007063) (lf 7969876220142187741192) (lf 119309428007063) (lf 119309428007063)) (node (lf 5436399625) (lf 8560181064089500958776) (lf 5436399625) (lf 5436399625)) (lf 132507192107217) (lf 123156845821996)) (node (node (lf 15772000427) (lf 8781442893991406600212) (lf 15772000427) (lf 15772000427)) (lf 133055269986450) (lf 115457138711704186634616894) (lf 131956428636256))) (node (node (node (lf 13624500363) (lf 1107970730551590934) (lf 13624500363) (lf 13624500363)) (node (lf 8855301943827497320592) (lf 118759604551736) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 1585337444088922200) (lf 8855121781696298680336)) (node (node (lf 204821) (lf 6124994647185017716744) (lf 204821) (lf 204821)) (node (lf 4362592287) (lf 6789194543922755797030) (lf 4362592287) (lf 4362592287)) (lf 132507057873069) (lf 117657945423896)) (node (node (lf 1288081172555022350) (lf 8707836055084459556872) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 128656552321162) (lf 972885280242204740) (lf 128656552321162) (lf 128656552321162)) (lf 16577896691) (lf 117659287601196)) (node (node (lf 130304812916909) (lf 8560226080294565445652) (lf 130304812916909) (lf 130304812916909)) (lf 122610110881991) (lf 3211535) (lf 8855355995265201438784)))) (node (node (node (node (lf 1409392645) (lf 698139315229851656) (lf 1409392645) (lf 1409392645)) (node (lf 97318524510351) (lf 7305658333195195957270) (lf 97318524510351) (lf 97318524510351)) (lf 794713) (lf 3359023)) (node (node (lf 87420906365067) (lf 792724804284579878) (lf 87420906365067) (lf 87420906365067)) (node (lf 105015642742935) (lf 135253218738246) (lf 105015642742935) (lf 105015642742935)) (lf 7852564517) (lf 100065222246416)) (node (node (lf 100615985488007) (lf 6125057697579801018376) (lf 100615985488007) (lf 100615985488007)) (node (lf 11806208975238779568176) (lf 882802292578353200) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 140203773452463) (lf 131951999451166)) (node (node (lf 100067236438150) (lf 6789194529629104635916) (lf 100067236438150) (lf 100067236438150)) (node (lf 8707854109071898132676) (lf 972891877311971408) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16577650871) (lf 112161863598126))) (node (node (node (lf 9597689991) (lf 698136016963354636) (lf 9597689991) (lf 9597689991)) (node (lf 3288719377) (lf 108862657576996) (lf 3288719377) (lf 3288719377)) (lf 1810587) (lf 3424599)) (node (node (lf 26939175854089) (lf 891820488761327684) (lf 26939175854089) (lf 26939175854089)) (node (lf 12953526425) (lf 130857453863016) (lf 12953526425) (lf 12953526425)) (lf 16577798375) (lf 9372026932528314974224)) (node (node (lf 31337759285257) (lf 7305703361494888349704) (lf 31337759285257) (lf 31337759285257)) (node (lf 1468229559387742214) (lf 1044931879163985968) (lf 1468229559387742214) (lf 1468229559387742214)) (lf 62129856716849) (lf 8855401012569777553438)) (node (node (lf 3288637449) (lf 8559964871516177481748) (lf 3288637449) (lf 3288637449)) (node (lf 123709085556881) (lf 1071986462277091436) (lf 123709085556881) (lf 123709085556881)) (lf 135255501242552) (lf 139650862661696))) (node (node (node (lf 84122371432581) (lf 972862741596012564) (lf 84122371432581) (lf 84122371432581)) (node (lf 97318524526737) (lf 107763951239216) (lf 97318524526737) (lf 97318524526737)) (lf 6376054815) (lf 3211639)) (node (node (lf 936828446616682632) (lf 7969624018563054534664) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1400987) (lf 6789194542823244169252) (lf 1400987) (lf 1400987)) (lf 7449976939) (lf 131951596797976)) (node (node (lf 828746454143238280) (lf 9076680864566774104072) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 5973352517) (lf 7674737355146901635140) (lf 5973352517) (lf 5973352517)) (lf 132507191877809) (lf 100067101294636)) (node (node (lf 1417261) (lf 7305739396888977145876) (lf 1417261) (lf 1417261)) (lf 7852302357) (lf 140204243271870) (lf 7896071254737473241142))) (node (node (node (lf 5167521805) (lf 12349300792) (lf 5167521805) (lf 5167521805)) (node (lf 16308953267) (lf 135252279214136) (lf 16308953267) (lf 16308953267)) (lf 123709890961617) (lf 6715326490739862650896)) (node (node (lf 10000416900) (lf 7969669054559328321544) (lf 10000416900) (lf 10000416900)) (node (lf 8523341879) (lf 8560118003799113007142) (lf 8523341879) (lf 8523341879)) (lf 132507057823917) (lf 9371909843336049639448)) (node (node (lf 855771350710796430) (lf 8707908112678497615880) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 59928820162629) (lf 8781713136357328388164) (lf 59928820162629) (lf 59928820162629)) (lf 16577880243) (lf 9371909854331165917228)) (node (node (lf 8707709976289488486564) (lf 9076770943156391444500) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 135804116164807) (lf 3408153) (lf 139650862661696)))) (node (node (node (node (lf 10000343173) (lf 747682759421771784) (lf 10000343173) (lf 10000343173)) (node (lf 7010555477762724118670) (lf 7969822184643240591382) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 15101272279) (lf 3350935)) (node (node (lf 96217938911371) (lf 972868789379727398) (lf 96217938911371) (lf 96217938911371)) (node (lf 9076653869361651925142) (lf 129756331606096) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 15638241477) (lf 131951059927056)) (node (node (lf 7895918115861830975622) (lf 8560027915313891016712) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 869299194305118384) (lf 8781541988576371720240) (lf 869299194305118384) (lf 869299194305118384)) (lf 1144046262788374702) (lf 100066161770526)) (node (node (lf 1035927981531652230) (lf 936825696897597452) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8707854109071898083468) (lf 8781713142954398154832) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16577896681) (lf 139649654702126))) (node (node (node (lf 10134610055) (lf 698140415144149006) (lf 10134610055) (lf 10134610055)) (node (lf 62125695688721) (lf 130852890460196) (lf 62125695688721) (lf 62125695688721)) (lf 1728715) (lf 3318163)) (node (node (lf 44533509398541) (lf 972886381565771846) (lf 44533509398541) (lf 44533509398541)) (node (lf 516139) (lf 135255768875116) (lf 516139) (lf 516139)) (lf 16040911047) (lf 94568200896536)) (node (node (lf 10330573011789929414664) (lf 8781442887394336833544) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 126458200121478) (lf 7305793459875714990136) (lf 126458200121478) (lf 126458200121478)) (lf 70926084186193) (lf 95669054717996)) (node (node (lf 7046733833) (lf 114359142055956) (lf 7046733833) (lf 7046733833)) (lf 123159329734800) (lf 16443482301) (lf 131955086458956))) (node (node (node (lf 83572078723204) (lf 747682760361295894) (lf 83572078723204) (lf 83572078723204)) (node (lf 132503030849681) (lf 127555160834096) (lf 132503030849681) (lf 132503030849681)) (lf 15101321375) (lf 3359103)) (node (node (lf 936845489248239752) (lf 6789068426640514777096) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 532541) (lf 8781532974780047196196) (lf 532541) (lf 532541)) (lf 16040943819) (lf 8855256894083166552088)) (node (node (lf 972878684850651272) (lf 8560181037701221892104) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 5973254153) (lf 8781541999571487998020) (lf 5973254153) (lf 5973254153)) (lf 132506789224625) (lf 105564659515436)) (node (node (lf 59926403915789) (lf 7305793440084505690132) (lf 59926403915789) (lf 59926403915789)) (lf 65426915254343) (lf 70927023743073) (lf 9371864823832450269238))) (node (node (node (lf 95117487743115) (lf 14496784472) (lf 95117487743115) (lf 95117487743115)) (node (lf 65424633159703) (lf 118760409858116) (lf 65424633159703) (lf 65424633159703)) (lf 123709958095056) (lf 9371657637358869921808)) (node (node (lf 47830836387863) (lf 96766150443016) (lf 47830836387863) (lf 47830836387863)) (node (lf 12953575607) (lf 8560262118987189125158) (lf 12953575607) (lf 12953575607)) (lf 15906676941) (lf 7084324430306089467934)) (node (node (lf 8191210140077751713934) (lf 1044909888931430408) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12249124497688531386380) (lf 8560226107782356140102) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 2007269) (lf 1425454)) (node (node (lf 8707709976289488437388) (lf 108861718052886) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 8191327264458147414166) (lf 3440925) (lf 117661435084876))))) (node (node (node (node (node (lf 1106053) (lf 139652339056726) (lf 1106053) (lf 1106053)) (node (lf 61026049777679) (lf 135249997512726) (lf 61026049777679) (lf 61026049777679)) (lf 1777753) (lf 3440927)) (node (node (lf 774698310208405636) (lf 1269888) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 105015777091751) (lf 135253084520516) (lf 105015777091751) (lf 105015777091751)) (lf 1925349) (lf 94567664025616)) (node (node (lf 87421443301511) (lf 118756383326216) (lf 87421443301511) (lf 87421443301511)) (node (lf 12819292319) (lf 7674674293757002055728) (lf 12819292319) (lf 12819292319)) (lf 69826572574767) (lf 7895990176750040891422)) (node (node (lf 125355869642884) (lf 96766418878476) (lf 125355869642884) (lf 125355869642884)) (node (lf 130305886871693) (lf 8707908146763358076998) (lf 130305886871693) (lf 130305886871693)) (lf 16577880279) (lf 100067235512366))) (node (node (node (lf 13221601413) (lf 936833943771676680) (lf 13221601413) (lf 13221601413)) (node (lf 8781505959233624260750) (lf 7674737329858134196246) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 778323) (lf 3547567)) (node (node (lf 783713206245908618) (lf 891809493645049904) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 4362543159) (lf 127557845188696) (lf 4362543159) (lf 4362543159)) (lf 16443547845) (lf 8855301925681393827856)) (node (node (lf 1253401) (lf 7674593206973476683784) (lf 1253401) (lf 1253401)) (node (lf 1613893) (lf 8560262124484747264048) (lf 1613893) (lf 1613893)) (lf 62129856946257) (lf 8855301933377975222302)) (node (node (lf 3825606695) (lf 130851414065166) (lf 3825606695) (lf 3825606695)) (node (lf 62128917192781) (lf 1044953869396541528) (lf 62128917192781) (lf 62128917192781)) (lf 16577667257) (lf 131953610063926))) (node (node (node (lf 13356032135) (lf 972862741193359374) (lf 13356032135) (lf 13356032135)) (node (lf 62126769446957) (lf 107763280150566) (lf 62126769446957) (lf 62126769446957)) (lf 1843421) (lf 3490145)) (node (node (lf 114908697059465) (lf 1044949473161969744) (lf 114908697059465) (lf 114908697059465)) (node (lf 1548459) (lf 135256305746036) (lf 1548459) (lf 1548459)) (lf 9076870068535266164902) (lf 95667712540696)) (node (node (lf 101715094462613) (lf 8560117987306438590472) (lf 101715094462613) (lf 101715094462613)) (node (lf 4765294601) (lf 9076680890955053170744) (lf 4765294601) (lf 4765294601)) (lf 62129454063665) (lf 112161729380396)) (node (node (lf 3154485291) (lf 135249863294996) (lf 3154485291) (lf 3154485291)) (lf 712787) (lf 134156258083004) (lf 2080894))) (node (node (node (lf 13624254603) (lf 1044920335768289302) (lf 13624254603) (lf 13624254603)) (node (lf 864788446912544912) (lf 107764488110136) (lf 864788446912544912) (lf 864788446912544912)) (lf 70925010280529) (lf 3539327)) (node (node (lf 12013723795) (lf 8559955857719852957704) (lf 12013723795) (lf 12013723795)) (node (lf 1564735) (lf 972867688056160292) (lf 1564735) (lf 1564735)) (lf 62129722466349) (lf 112160387203096)) (node (node (lf 19059408916) (lf 8560226073697495678984) (lf 19059408916) (lf 19059408916)) (node (lf 7047159817) (lf 8707836088069808390212) (lf 7047159817) (lf 7047159817)) (lf 1085498367650955440) (lf 7896125292435443646508)) (node (node (lf 103915728511141) (lf 7674737328758622568468) (lf 103915728511141) (lf 103915728511141)) (lf 119311441748167) (lf 3449251) (lf 9371909859828724056118)))) (node (node (node (node (lf 1204359) (lf 9372026971011221946454) (lf 1204359) (lf 1204359)) (node (lf 91277957943850287122169870) (lf 7969732112650693017622) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 6510288983) (lf 3309861)) (node (node (lf 1171471) (lf 882795697320525860) (lf 1171471) (lf 1171471)) (node (lf 135802102669463) (lf 127556637229126) (lf 135802102669463) (lf 135802102669463)) (lf 1990891) (lf 7084333429808762830864)) (node (node (lf 118209782161559) (lf 134149546344456) (lf 118209782161559) (lf 118209782161559)) (node (lf 17114325151) (lf 8560172052492199690288) (lf 17114325151) (lf 17114325151)) (lf 132507192058031) (lf 112160789856286)) (node (node (lf 10847144912193109417990) (lf 135249326424076) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 130306960629957) (lf 1062958372301406278) (lf 130306960629957) (lf 130306960629957)) (lf 17114783927) (lf 7896071250339426730030))) (node (node (node (lf 7231862348606289805445) (lf 1098963530357309448) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 26941189365777) (lf 96768029491236) (lf 26941189365777) (lf 26941189365777)) (lf 1827037) (lf 3424597)) (node (node (lf 9346855575561) (lf 1107982275759226928) (lf 9346855575561) (lf 9346855575561)) (node (lf 106115288719513) (lf 135254426697816) (lf 106115288719513) (lf 106115288719513)) (lf 7449927751) (lf 117657408552976)) (node (node (lf 31337759301641) (lf 9076545756577952743432) (lf 31337759301641) (lf 31337759301641)) (node (lf 125358017388676) (lf 8707908134668730171440) (lf 125358017388676) (lf 125358017388676)) (lf 62129856913457) (lf 117658348077086)) (node (node (lf 7046897703) (lf 82473304375316) (lf 7046897703) (lf 7046897703)) (node (lf 7583965201) (lf 8781713156148537688168) (lf 7583965201) (lf 7583965201)) (lf 15638143161) (lf 117660629778496))) (node (node (node (lf 139273) (lf 10403086356) (lf 139273) (lf 139273)) (node (lf 7583703057) (lf 130853024677926) (lf 7583703057) (lf 7583703057)) (lf 8523620447) (lf 3195245)) (node (node (lf 114910844559501) (lf 76974940848136) (lf 114910844559501) (lf 114910844559501)) (node (lf 1564827) (lf 7969741127546529169444) (lf 1564827) (lf 1564827)) (lf 16175145189) (lf 112160387203096)) (node (node (lf 101715094446217) (lf 8560172030501967134728) (lf 101715094446217) (lf 101715094446217)) (node (lf 7047159879) (lf 8560226100085774745656) (lf 7047159879) (lf 7047159879)) (lf 132507192107185) (lf 131952938975276)) (node (node (lf 11745452171) (lf 9076590799171296296980) (lf 11745452171) (lf 11745452171)) (lf 7852466245) (lf 115457138711704186097745982) (lf 139654083887216))) (node (node (node (lf 7453250302387237781643) (lf 11007123492) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1080969475564880016) (lf 127555697705016) (lf 1080969475564880016) (lf 1080969475564880016)) (lf 1585337444088922192) (lf 6346391609265000529936)) (node (node (lf 83572884127876) (lf 7231799291609604079624) (lf 83572884127876) (lf 83572884127876)) (node (lf 8523358271) (lf 8560081975002093977638) (lf 8523358271) (lf 8523358271)) (lf 15906726093) (lf 131951596797976)) (node (node (lf 1288081174635470870) (lf 8781623031379431981064) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 1679437) (lf 8707908145663846449220) (lf 1679437) (lf 1679437)) (lf 16443662547) (lf 131952938975276)) (node (node (lf 130304007577741) (lf 936830094944108564) (lf 130304007577741) (lf 130304007577741)) (lf 135804250415303) (lf 3408145) (lf 9371864829330008408128)))) (node (node (node (node (lf 2483200005) (lf 698140414741495816) (lf 2483200005) (lf 2483200005)) (node (lf 97318524477583) (lf 8560036930209727168534) (lf 97318524477583) (lf 97318524477583)) (lf 6510288921) (lf 3457327)) (node (node (lf 87420906365063) (lf 828753601303609382) (lf 87420906365063) (lf 87420906365063)) (node (lf 135801968320663) (lf 13288603718) (lf 135801968320663) (lf 135801968320663)) (lf 6778560549) (lf 105562780467216)) (node (node (lf 118208171532423) (lf 6493992579054663139336) (lf 118208171532423) (lf 118208171532423)) (node (lf 11806492703664705601592) (lf 7969885249331675054128) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 1144046262788374758) (lf 139648580960286)) (node (node (lf 126456052433063) (lf 8707745985290935238668) (lf 126456052433063) (lf 126456052433063)) (node (lf 8117504253868195217548) (lf 8707908152260916215888) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 135805995245751) (lf 7896125293534955274286))) (node (node (node (lf 10134560903) (lf 10403020812) (lf 10134560903) (lf 10134560903)) (node (lf 7583703087) (lf 114360215797796) (lf 7583703087) (lf 7583703087)) (lf 1827027) (lf 3359067)) (node (node (lf 44531361898505) (lf 972885282054144068) (lf 44531361898505) (lf 44531361898505)) (node (lf 105565532897432) (lf 135255500439656) (lf 105565532897432) (lf 105565532897432)) (lf 15638257863) (lf 86871619387416)) (node (node (lf 48929945329673) (lf 7674638242969750470664) (lf 48929945329673) (lf 48929945329673)) (node (lf 15436792007) (lf 8781713125362212110384) (lf 15436792007) (lf 15436792007)) (lf 70926084186217) (lf 9371909846634584522782)) (node (node (lf 7046832165) (lf 101165002326036) (lf 7046832165) (lf 7046832165)) (node (lf 132505178579089) (lf 1099008060041363564) (lf 132505178579089) (lf 132505178579089)) (lf 134155989614776) (lf 1671244))) (node (node (node (lf 684626317392527492) (lf 1044920335634071572) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 132503030849709) (lf 108863462883376) (lf 132503030849709) (lf 132503030849709)) (lf 8523603999) (lf 3449251)) (node (node (lf 7674638247921714299016) (lf 78074452492296) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 855787295240175770) (lf 8560081973902582349860) (lf 855787295240175770) (lf 855787295240175770)) (lf 16040960235) (lf 139648178307096)) (node (node (lf 972861642219094152) (lf 882780302345797640) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 7047094341) (lf 7969885260326791331908) (lf 7047094341) (lf 7047094341)) (lf 132507057856721) (lf 8855256905078282829868)) (node (node (lf 26941055082509) (lf 7674674278363839266836) (lf 26941055082509) (lf 26941055082509)) (lf 1531272257321074708) (lf 140204243140798) (lf 8855301946572114755638))) (node (node (node (lf 42334217707533) (lf 13154607172) (lf 42334217707533) (lf 42334217707533)) (node (lf 16308920467) (lf 12349079608) (lf 16308920467) (lf 16308920467)) (lf 1013431976714764496) (lf 7084261372214724771856)) (node (node (lf 10201768068) (lf 8559964864919107715080) (lf 10201768068) (lf 10201768068)) (node (lf 4228243487) (lf 7969876236634862157862) (lf 4228243487) (lf 4228243487)) (lf 16175177933) (lf 8855446045267516456984)) (node (node (lf 999886538786652302) (lf 8781695088973470040072) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 44535388872717) (lf 1062957272789778500) (lf 44535388872717) (lf 44535388872717)) (lf 1108019665060905138) (lf 9372026947921477763116)) (node (node (lf 8707655931444491223180) (lf 972858891963138068) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 135804116164759) (lf 3424537) (lf 8855401031261475225664)))) (node (node (node (node (lf 11074084997) (lf 792718755695558664) (lf 11074084997) (lf 11074084997)) (node (lf 8781505959783715651750) (lf 9076626829067826954262) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 123709622509721) (lf 3375425)) (node (node (lf 96217938911367) (lf 1044926383417786406) (lf 96217938911367) (lf 96217938911367)) (node (lf 9076626847213796245654) (lf 130855843250256) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 15638241445) (lf 139647641436176)) (node (node (lf 7896026205551489900690) (lf 8707601867903835865096) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 106115624304824) (lf 891809491833110576) (lf 106115624304824) (lf 106115624304824)) (lf 1144046262788341934) (lf 8855256897381701435422)) (node (node (lf 3288653861) (lf 91268994875406) (lf 3288653861) (lf 3288653861)) (node (lf 1712209) (lf 1062963869859545168) (lf 1712209) (lf 1712209)) (lf 16577896665) (lf 105565330604086))) (node (node (node (lf 11208351879) (lf 10403037198) (lf 11208351879) (lf 11208351879)) (node (lf 4362477613) (lf 135250937036836) (lf 4362477613) (lf 4362477613)) (lf 1728667) (lf 3375457)) (node (node (lf 44533509398537) (lf 1044943975603830854) (lf 44533509398537) (lf 44533509398537)) (node (lf 1007679) (lf 15838740588) (lf 1007679) (lf 1007679)) (lf 16040911015) (lf 7084324427007554584600)) (node (node (lf 10330573028832560988180) (lf 7231952413996934955016) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 126458200121478) (lf 7674728341350577111096) (lf 126458200121478) (lf 126458200121478)) (lf 70926084186161) (lf 7895990184446622285868)) (node (node (lf 3825606665) (lf 118757188632596) (lf 3825606665) (lf 3825606665)) (lf 131955422757008) (lf 16376496348) (lf 139651667968076))) (node (node (node (lf 83572548509830) (lf 792718756635082774) (lf 83572548509830) (lf 83572548509830)) (node (lf 106114751766673) (lf 129754184122416) (lf 106114751766673) (lf 106114751766673)) (lf 17114587351) (lf 3383707)) (node (node (lf 1543675923) (lf 7231790284410349322248) (lf 1543675923) (lf 1543675923)) (node (lf 499757) (lf 7969885242734605287460) (lf 499757) (lf 499757)) (lf 16040943787) (lf 105563317338136)) (node (node (lf 1302683) (lf 8707754990291166740488) (lf 1302683) (lf 1302683)) (node (lf 7046995977) (lf 891820486949388356) (lf 7046995977) (lf 7046995977)) (lf 1085498367919587536) (lf 7896071249239915102252)) (node (node (lf 90673421238059478307651596) (lf 7674728321559367811092) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 48934106488855) (lf 70927023743041) (lf 117659958689846))) (node (node (node (lf 112709673787531) (lf 15570526312) (lf 112709673787531) (lf 112709673787531)) (node (lf 93696104730989123407855654) (lf 127556503011396) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 123709958062288) (lf 6420241635954756255760)) (node (node (lf 47832447000599) (lf 101164197019656) (lf 47832447000599) (lf 47832447000599)) (node (lf 12953575599) (lf 972868787567788070) (lf 12953575599) (lf 12953575599)) (lf 15906676909) (lf 94568603549726)) (node (node (lf 1351717) (lf 78074720927756) (lf 1351717) (lf 1351717)) (node (lf 114912724082885) (lf 8560262136579375169606) (lf 114912724082885) (lf 114912724082885)) (lf 2023543) (lf 117659421818926)) (node (node (lf 1433647) (lf 114359276273686) (lf 1433647) (lf 1433647)) (lf 9076798002144061571222) (lf 3473693) (lf 131955086458956))))) (node (node (node (node (node (lf 1138821) (lf 131956428636256) (lf 1138821) (lf 1138821)) (node (lf 91276186993368266130636814) (lf 10067378198) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (lf 6510288983) (lf 3473695)) (node (node (lf 918828891648401546) (lf 747687708499165220) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 105015777091735) (lf 13154385988) (lf 105015777091735) (lf 105015777091735)) (lf 1990885) (lf 8855211853688846254096)) (node (node (lf 100615985504407) (lf 127552476479496) (lf 100615985504407) (lf 100615985504407)) (node (lf 17114325175) (lf 8560118009296671146032) (lf 17114325175) (lf 17114325175)) (lf 140203907735787) (lf 9371729702649489375262)) (node (node (lf 15302172804) (lf 114358605185036) (lf 15302172804) (lf 15302172804)) (node (lf 130306155323589) (lf 8781695123058330501190) (lf 130306155323589) (lf 130306155323589)) (lf 16577880247) (lf 7896026214343152943150))) (node (node (node (lf 11074183301) (lf 972862740790706184) (lf 11074183301) (lf 11074183301)) (node (lf 1450033) (lf 8560181045397803286550) (lf 1450033) (lf 1450033)) (lf 778315) (lf 3342663)) (node (node (lf 783713206245908614) (lf 1044931880975925296) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 35737953558553) (lf 129756868477016) (lf 35737953558553) (lf 35737953558553)) (lf 16443547813) (lf 112159850332176)) (node (node (lf 13745439023113) (lf 7969741112153366380552) (lf 13745439023113) (lf 13745439023113)) (node (lf 630853) (lf 8707836077074692112432) (lf 630853) (lf 630853)) (lf 62129856946225) (lf 9371810767442782191646)) (node (node (lf 3288653833) (lf 135249460641806) (lf 3288653833) (lf 3288653833)) (node (lf 53331750395921) (lf 8781713147352444665944) (lf 53331750395921) (lf 53331750395921)) (lf 16443580633) (lf 139650191573046))) (node (node (node (lf 1122313) (lf 1071941932995690510) (lf 1122313) (lf 1122313)) (node (lf 62125695672337) (lf 114360350015526) (lf 62125695672337) (lf 62125695672337)) (lf 1810637) (lf 3514795)) (node (node (lf 114910844559503) (lf 1071971070926241872) (lf 114910844559503) (lf 114910844559503)) (node (lf 1548443) (lf 16509829238) (lf 1548443) (lf 1548443)) (lf 1908841) (lf 95667712540696)) (node (node (lf 101715094462601) (lf 7305793433487435923464) (lf 101715094462601) (lf 101715094462601)) (node (lf 5973352519) (lf 7674737348549831868472) (lf 5973352519) (lf 5973352519)) (lf 70926083956785) (lf 1409068)) (node (node (lf 11745468587) (lf 9933160468) (lf 11745468587) (lf 11745468587)) (lf 16309215443) (lf 2089087) (lf 131955757547606))) (node (node (node (lf 11476787339) (lf 1071941933532561430) (lf 11476787339) (lf 11476787339)) (node (lf 1080969475564880044) (lf 108863999754296) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 12987084341976450662480) (lf 83572547584016)) (node (node (lf 14161207443) (lf 82472499068936) (lf 14161207443) (lf 14161207443)) (node (lf 4362592311) (lf 8707908128071660404772) (lf 4362592311) (lf 4362592311)) (lf 110016382146554406048989228) (lf 8855355973274968883224)) (node (node (lf 19059408908) (lf 9002947931467330224136) (lf 19059408908) (lf 19059408908)) (node (lf 15772262603) (lf 8781623064364780814404) (lf 15772262603) (lf 15772262603)) (lf 1085497268139327664) (lf 8855355984270085161004)) (node (node (lf 97318390243469) (lf 7969885233938512265236) (lf 97318390243469) (lf 97318390243469)) (lf 135804250415315) (lf 3547567) (lf 9372026953419035902006)))) (node (node (node (node (lf 1204363) (lf 698134917183275016) (lf 1204363) (lf 1204363)) (node (lf 91277957943850287122137102) (lf 8560027923010472411158) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 53332287348761) (lf 3211559)) (node (node (lf 25840603766799) (lf 972867689868099620) (lf 25840603766799) (lf 25840603766799)) (node (lf 100617327796375) (lf 129755660517446) (lf 100617327796375) (lf 100617327796375)) (lf 133056612319460) (lf 95667175669776)) (node (node (lf 100615985488019) (lf 135249057988616) (lf 100615985488019) (lf 100615985488019)) (node (lf 1581121) (lf 8707746005082144538672) (lf 1581121) (lf 1581121)) (lf 140203907735727) (lf 1294366)) (node (node (lf 100617059360903) (lf 9396289548) (lf 100617059360903) (lf 100617059360903)) (node (lf 121509793800333) (lf 1071965571556163654) (lf 121509793800333) (lf 121509793800333)) (lf 16577781975) (lf 8855301942174068244526))) (node (node (node (lf 4764852231) (lf 1107970729612066824) (lf 4764852231) (lf 4764852231)) (node (lf 62125695688749) (lf 101166076067876) (lf 62125695688749) (lf 62125695688749)) (lf 1810643) (lf 3359063)) (node (node (lf 26939175854093) (lf 96767426166832) (lf 26939175854093) (lf 26939175854093)) (node (lf 12953526455) (lf 14496563288) (lf 12953526455) (lf 12953526455)) (lf 6912794663) (lf 131951059927056)) (node (node (lf 48929945346057) (lf 6789194527430081380360) (lf 48929945346057) (lf 48929945346057)) (node (lf 15302434948) (lf 8781695110963702595632) (lf 15302434948) (lf 15302434948)) (lf 70926084202577) (lf 131951999451166)) (node (node (lf 7046750217) (lf 6789077440436839301140) (lf 7046750217) (lf 7046750217)) (node (lf 62128917192721) (lf 1062977063999078504) (lf 62128917192721) (lf 62128917192721)) (lf 135256306679992) (lf 123158187999296))) (node (node (node (lf 204809) (lf 738675560972320788) (lf 204809) (lf 204809)) (node (lf 62126769446929) (lf 135251071254566) (lf 62126769446929) (lf 62126769446929)) (lf 6510338079) (lf 3309933)) (node (node (lf 114910844559497) (lf 7231754255613330292744) (lf 114910844559497) (lf 114910844559497)) (node (lf 1466539) (lf 8560036937906308562980) (lf 1466539) (lf 1466539)) (lf 131957033582820) (lf 1245208)) (node (node (lf 119307280490633) (lf 8781532959386884407304) (lf 119307280490633) (lf 119307280490633)) (node (lf 5973270537) (lf 9076770962947600744504) (lf 5973270537) (lf 5973270537)) (lf 132507192074449) (lf 139649520484396)) (node (node (lf 15772016811) (lf 792714906867990548) (lf 15772016811) (lf 15772016811)) (lf 5973254165) (lf 115457101795695841518534718) (lf 7527136373262611120182))) (node (node (node (lf 1155085) (lf 11141341222) (lf 1155085) (lf 1155085)) (node (lf 1080969475564863632) (lf 129754720993336) (lf 1080969475564863632) (lf 1080969475564863632)) (lf 1585337444088873040) (lf 6420178585559972954128)) (node (node (lf 83572884127876) (lf 7305586267904576503816) (lf 83572884127876) (lf 83572884127876)) (node (lf 4228309039) (lf 7674674288259443916838) (lf 4228309039) (lf 4228309039)) (lf 15906726061) (lf 139648178307096)) (node (node (lf 1288081174635470862) (lf 9076770936559321677832) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 44535388921925) (lf 8781695121958818873412) (lf 44535388921925) (lf 44535388921925)) (lf 16443662515) (lf 139649520484396)) (node (node (lf 130303739076749) (lf 8560262109091584475156) (lf 130303739076749) (lf 130303739076749)) (lf 119311441649815) (lf 3457297) (lf 117660629778496)))) (node (node (node (node (lf 4630683653) (lf 10402988040) (lf 4630683653) (lf 4630683653)) (node (lf 131403519221927) (lf 7305739397988488773654) (lf 131403519221927) (lf 131403519221927)) (lf 729113) (lf 3359031)) (node (node (lf 96216999387271) (lf 882796796832153638) (lf 96216999387271) (lf 96216999387271)) (node (lf 7010591510958326464662) (lf 118761215164496) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 15906709733) (lf 112159850332176)) (node (node (lf 118209782210711) (lf 6789140484234552836104) (lf 118209782210711) (lf 118209782210711)) (node (lf 11806492703664705601584) (lf 8560181059691454447664) (lf 11806492703664705601584) (lf 11806492703664705601584)) (lf 9372026984762366017710) (lf 7084369466302363254814)) (node (node (lf 126455515504774) (lf 8781587004781436207116) (lf 126455515504774) (lf 126455515504774)) (node (lf 8707800064226900869260) (lf 8781695128555888640080) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 135805189939383) (lf 117659421818926))) (node (node (node (lf 11208302727) (lf 936833944040112140) (lf 11208302727) (lf 11208302727)) (node (lf 35737416622097) (lf 118758262374436) (lf 35737416622097) (lf 35737416622097)) (lf 1827019) (lf 3391835)) (node (node (lf 26939175837705) (lf 1044942876092203076) (lf 26939175837705) (lf 26939175837705)) (node (lf 516157) (lf 15570305128) (lf 516157) (lf 516157)) (lf 15638257831) (lf 86871619387416)) (node (node (lf 48932092846101) (lf 7969786148149640167432) (lf 48932092846101) (lf 48932092846101)) (node (lf 14362927238) (lf 1062946277673500720) (lf 14362927238) (lf 14362927238)) (lf 62129722695761) (lf 9372026940224896368670)) (node (node (lf 3825508361) (lf 107762072190996) (lf 3825508361) (lf 3825508361)) (lf 132506252353681) (lf 1040507) (lf 117661435084876))) (node (node (node (lf 684626317392527492) (lf 10403102742) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 106114751783057) (lf 114361021104176) (lf 106114751783057) (lf 106114751783057)) (lf 15101321431) (lf 3219847)) (node (node (lf 936845489248256140) (lf 81372987424776) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 1548349) (lf 7969822192339821985828) (lf 1548349) (lf 1548349)) (lf 15906726091) (lf 100065759117336)) (node (node (lf 972878684850667668) (lf 7674737322161552801800) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 5436383241) (lf 8560181070686570725444) (lf 5436383241) (lf 5436383241)) (lf 132507057856689) (lf 9371765739143089799212)) (node (node (lf 59926672416805) (lf 8560117993903508357140) (lf 59926672416805) (lf 59926672416805)) (lf 1531287650886631444) (lf 140203706269886) (lf 112162400469046))) (node (node (node (lf 5167751181) (lf 13288824902) (lf 5167751181) (lf 5167751181)) (node (lf 133053122240658) (lf 108864805060676) (lf 133053122240658) (lf 133053122240658)) (lf 1013431976714764496) (lf 86871082516496)) (node (node (lf 1237015) (lf 90169080578056) (lf 1237015) (lf 1237015)) (node (lf 8523341871) (lf 8781532975879558823974) (lf 8523341871) (lf 8523341871)) (lf 16175177901) (lf 9372026936926361485336)) (node (node (lf 999903581552459926) (lf 9003056017858387312648) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 59928551661581) (lf 1071964472044535876) (lf 59928551661581) (lf 59928551661581)) (lf 2007157) (lf 105564793733166)) (node (node (lf 8707709976289488486540) (lf 101165136543766) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 135804653068487) (lf 3375389) (lf 9371909865326282195008)))) (node (node (node (node (lf 13221568645) (lf 828747552714588168) (lf 13221568645) (lf 13221568645)) (node (lf 8781442908838841073806) (lf 7305793441184017317910) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 14564384921) (lf 3408193)) (node (node (lf 6420178585566483398790) (lf 1071947981182058534) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 9076653869361651826838) (lf 134154378182736) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 16443613413) (lf 7084369458605781860368)) (node (node (lf 7896026202252887867526) (lf 9076536749378697986056) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 106115624304816) (lf 8560226095687728234544) (lf 106115624304816) (lf 106115624304816)) (lf 1144045712696983726) (lf 9371765731446508404766)) (node (node (lf 3825524773) (lf 96766553096206) (lf 3825524773) (lf 3825524773)) (node (lf 6510223437) (lf 1071971069114302544) (lf 6510223437) (lf 6510223437)) (lf 16577896633) (lf 112162400469046))) (node (node (node (lf 13355835527) (lf 747682759824424974) (lf 13355835527) (lf 13355835527)) (node (lf 3288702993) (lf 11006902308) (lf 3288702993) (lf 3288702993)) (lf 1663131) (lf 3408225)) (node (node (lf 10035389090457605750796) (lf 1071965573368102982) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 417835) (lf 134156391448686) (lf 417835) (lf 417835)) (lf 16577781959) (lf 94568200896536)) (node (node (lf 10330573028832560988168) (lf 7305739390291907379208) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 5436399685) (lf 7969876246530466807864) (lf 5436399685) (lf 5436399685)) (lf 62129722499121) (lf 8855220876281263800364)) (node (node (lf 7046897713) (lf 127553281785876) (lf 7046897713) (lf 7046897713)) (lf 1080987069898653840) (lf 16376496316) (lf 1753174))) (node (node (node (lf 83572548509828) (lf 882790749182656534) (lf 83572548509828) (lf 83572548509828)) (node (lf 132504104607917) (lf 130853695766576) (lf 132504104607917) (lf 132504104607917)) (lf 14967038111) (lf 3441023)) (node (node (lf 10134659219) (lf 7305577260705321746440) (lf 10134659219) (lf 10134659219)) (node (lf 12953559213) (lf 9076689887159191650340) (lf 12953559213) (lf 12953559213)) (lf 15772246187) (lf 7896071238244798824472)) (node (node (lf 1269907) (lf 8781541966586139164680) (lf 1269907) (lf 1269907)) (node (lf 7047159889) (lf 8560226106682844512324) (lf 7047159889) (lf 7047159889)) (lf 1085498367919587504) (lf 8855301941074556616748)) (node (node (lf 97318390292645) (lf 7969876226739257507860) (lf 97318390292645) (lf 97318390292645)) (lf 65426915254295) (lf 70927023611969) (lf 131953610063926))) (node (node (node (lf 95117487743109) (lf 15838961772) (lf 95117487743109) (lf 95117487743109)) (node (lf 93696104730988573316399126) (lf 129755526299716) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 123709823844560) (lf 94567664025616)) (node (node (lf 47832447049751) (lf 107761266884616) (lf 47832447049751) (lf 47832447049751)) (node (lf 12953575583) (lf 8707908129171172032550) (lf 12953575583) (lf 12953575583)) (lf 15906480301) (lf 8855211861385427648542)) (node (node (lf 1315106069726666756) (lf 81373255860236) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 130306155323595) (lf 8707836089169320017990) (lf 130306155323595) (lf 130306155323595)) (lf 69826975031351) (lf 131953073193006)) (node (node (lf 26941189316623) (lf 118757322850326) (lf 26941189316623) (lf 26941189316623)) (lf 9076770979996205891734) (lf 3522845) (lf 139651667968076))))) (node (node (node (node (node (lf 1204357) (lf 139654083887216) (lf 1204357) (lf 1204357)) (node (lf 91277957943850287122169894) (lf 6125057705276382412822) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 729175) (lf 3490079)) (node (node (lf 918828891447050372) (lf 792723704772952100) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 101717107859607) (lf 114362497499206) (lf 101717107859607) (lf 101717107859607)) (lf 1925351) (lf 9371720687753653223440)) (node (node (lf 118208171548823) (lf 129751499767816) (lf 118208171548823) (lf 118208171548823)) (node (lf 12819226783) (lf 7305793455477668479024) (lf 12819226783) (lf 12819226783)) (lf 132507192090799) (lf 100066161770526)) (node (node (lf 125355869642884) (lf 118756651761676) (lf 125355869642884) (lf 125355869642884)) (node (lf 114912724033677) (lf 1044943973791891526) (lf 114912724033677) (lf 114912724033677)) (lf 17114783975) (lf 9371765740242601426990))) (node (node (node (lf 13221666949) (lf 1044920334828765192) (lf 13221666949) (lf 13221666949)) (node (lf 3288719405) (lf 8560226081394077073430) (lf 3288719405) (lf 3288719405)) (lf 680011) (lf 3457357)) (node (node (lf 783713206178758790) (lf 1071953478740197424) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 3825655833) (lf 130856380121176) (lf 3825655833) (lf 3825655833)) (lf 15369543845) (lf 8855355968876922372112)) (node (node (lf 31337759301653) (lf 8560036922513145774088) (lf 31337759301653) (lf 31337759301653)) (node (lf 15302492357) (lf 8781623053369664536624) (lf 15302492357) (lf 15302492357)) (lf 70926084202601) (lf 112160789856286)) (node (node (lf 7046832167) (lf 9530507278) (lf 7046832167) (lf 7046832167)) (node (lf 7584096337) (lf 1062968267906056280) (lf 7584096337) (lf 7584096337)) (lf 16443580601) (lf 112163071557696))) (node (node (node (lf 1677860873) (lf 1107970730014720014) (lf 1677860873) (lf 1677860873)) (node (lf 4362477585) (lf 118758396592166) (lf 4362477585) (lf 4362477585)) (lf 1826911) (lf 3539297)) (node (node (lf 97316510998665) (lf 1044953871208480856) (lf 97316510998665) (lf 97316510998665)) (node (lf 1564851) (lf 6494001601647080685604) (lf 1564851) (lf 1564851)) (lf 925801) (lf 100065759117336)) (node (node (lf 119307280507017) (lf 7674728314962298044424) (lf 119307280507017) (lf 119307280507017)) (node (lf 7047094343) (lf 7969885253729721565240) (lf 7047094343) (lf 7047094343)) (lf 132507192107241) (lf 117659287601196)) (node (node (lf 11611234443) (lf 7674638249566820237332) (lf 11611234443) (lf 11611234443)) (lf 16309182611) (lf 70927023792239) (lf 139652339056726))) (node (node (node (lf 13624270987) (lf 1098963531296833558) (lf 13624270987) (lf 13624270987)) (node (lf 1080961229026328720) (lf 114361557975096) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 1585320401457315920) (lf 83572547584016)) (node (node (lf 7748434236364146507923) (lf 6051207670890045292552) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362592303) (lf 9076843009546522525732) (lf 4362592303) (lf 4362592303)) (lf 16175177963) (lf 9371864807339775852568)) (node (node (lf 1302559) (lf 8560262102494514708488) (lf 1302559) (lf 1302559)) (node (lf 13758980235) (lf 9076770969544670511172) (lf 13758980235) (lf 13758980235)) (lf 7986913395) (lf 9371864818334892130348)) (node (node (lf 130304007577765) (lf 8560181044298291658772) (lf 130304007577765) (lf 130304007577765)) (lf 119311441748119) (lf 3293453) (lf 112163071557696)))) (node (node (node (node (lf 80273610948740) (lf 698136016694919176) (lf 80273610948740) (lf 80273610948740)) (node (lf 97318524510375) (lf 9076536757075279380502) (lf 97318524510375) (lf 97318524510375)) (lf 5973401625) (lf 3457325)) (node (node (lf 9961448974183116652550) (lf 1044925283906158628) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 135801968418967) (lf 130855172161606) (lf 135801968418967) (lf 135801968418967)) (lf 7315693637) (lf 8855220860888101011472)) (node (node (lf 118208171532435) (lf 9127854088) (lf 118208171532435) (lf 118208171532435)) (node (lf 70922862534705) (lf 8781532981377116962864) (lf 70922862534705) (lf 70922862534705)) (lf 140203773485231) (lf 117658348077086)) (node (node (lf 127005875364007) (lf 6494001588452941152268) (lf 127005875364007) (lf 127005875364007)) (node (lf 130305886822541) (lf 8560262142076933308496) (lf 130305886822541) (lf 130305886822541)) (lf 16577781943) (lf 9371810776238875213870))) (node (node (node (lf 2617434119) (lf 85221279006728) (lf 2617434119) (lf 2617434119)) (node (lf 4362477615) (lf 107763145932836) (lf 4362477615) (lf 4362477615)) (lf 1810635) (lf 3408215)) (node (node (lf 44531361898509) (lf 1044936279022436408) (lf 44531361898509) (lf 44531361898509)) (node (lf 12416639129) (lf 129757942218856) (lf 12416639129) (lf 12416639129)) (lf 16040927463) (lf 139647641436176)) (node (node (lf 48932092846103) (lf 7231916385199915925512) (lf 48932092846103) (lf 48932092846103)) (node (lf 1630279) (lf 9076843016143592292400) (lf 1630279) (lf 1630279)) (lf 70926084202545) (lf 139648580960286)) (node (node (lf 3825606693) (lf 7674521155976508391444) (lf 3825606693) (lf 3825606693)) (node (lf 132506252353741) (lf 1071984263253835880) (lf 132506252353741) (lf 132506252353741)) (lf 135256306548920) (lf 131954281152576))) (node (node (node (lf 84122371432583) (lf 747682760227078164) (lf 84122371432583) (lf 84122371432583)) (node (lf 106114751783085) (lf 11141120038) (lf 106114751783085) (lf 106114751783085)) (lf 8523604055) (lf 3482023)) (node (node (lf 792713258540826760) (lf 7305541231908302716936) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 1466523) (lf 8707610890496253411364) (lf 1466523) (lf 1466523)) (lf 1925227) (lf 117657945423896)) (node (node (lf 119309428007049) (lf 9002893888271801679880) (lf 119309428007049) (lf 119309428007049)) (node (lf 7047012361) (lf 972878683172438072) (lf 7047012361) (lf 7047012361)) (lf 132507192074417) (lf 7527091331768779194412)) (node (node (lf 1053937981860438154) (lf 7231952420594004721684) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 7852466197) (lf 140204243271902) (lf 105565330604086))) (node (node (node (lf 3020038157) (lf 11812429872) (lf 3020038157) (lf 3020038157)) (node (lf 12282388627) (lf 130854232637496) (lf 12282388627) (lf 12282388627)) (lf 123710025179345) (lf 86871082516496)) (node (node (lf 10201768082) (lf 7674521149379438624776) (lf 10201768082) (lf 10201768082)) (node (lf 4228309023) (lf 7969822193439333613606) (lf 4228309023) (lf 4228309023)) (lf 16175177957) (lf 8855401009271242670104)) (node (node (lf 105014031999119) (lf 972852294893371400) (lf 105014031999119) (lf 105014031999119)) (node (lf 42336231399437) (lf 1044942874280263748) (lf 42336231399437) (lf 42336231399437)) (lf 16577880275) (lf 8855401020266358947884)) (node (node (lf 6936768500368374268044) (lf 8781623037976501747732) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 135804250415255) (lf 3522833) (lf 131954281152576)))) (node (node (node (node (lf 9463472261) (lf 738675560167014408) (lf 9463472261) (lf 9463472261)) (node (lf 131403384971407) (lf 7674674279463350894614) (lf 131403384971407) (lf 131403384971407)) (lf 6510288921) (lf 3424567)) (node (node (lf 96217938927759) (lf 936839992360697894) (lf 96217938927759) (lf 96217938927759)) (node (lf 9076653869361651925158) (lf 127557308317776) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 16443580645) (lf 1179664)) (node (node (lf 6715326495144419672198) (lf 7969732104954111623176) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 869299194305118384) (lf 8707755012281399296048) (lf 869299194305118384) (lf 869299194305118384)) (lf 1080995317913796782) (lf 7527091324072197799966)) (node (node (lf 126456052375686) (lf 9076734909961325903884) (lf 126456052375686) (lf 126456052375686)) (node (lf 8707854109071898132620) (lf 1044949471350030416) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 9372058511608756486326) (lf 131953073193006))) (node (node (node (lf 13355786375) (lf 1044920335097200652) (lf 13355786375) (lf 13355786375)) (node (lf 62126769446959) (lf 127554355527716) (lf 62126769446959) (lf 62126769446959)) (lf 1826971) (lf 3539291)) (node (node (lf 44531361882121) (lf 936857584546742342) (lf 44531361882121) (lf 44531361882121)) (node (lf 1007677) (lf 130857722298476) (lf 1007677) (lf 1007677)) (lf 16577847527) (lf 9371657641756916432920)) (node (node (lf 48932092846089) (lf 8560081958509419560968) (lf 48932092846089) (lf 48932092846089)) (node (lf 15436669062) (lf 1071953476928258096) (lf 15436669062) (lf 15436669062)) (lf 62129722695729) (lf 7084333445201925619756)) (node (node (lf 7046897701) (lf 108861583835156) (lf 7046897701) (lf 7046897701)) (lf 131956429430988) (lf 16443613373) (lf 123158993305676))) (node (node (node (lf 79174032212100) (lf 738675561106538518) (lf 79174032212100) (lf 79174032212100)) (node (lf 132504104607919) (lf 118759067680816) (lf 132504104607919) (lf 132504104607919)) (lf 17114603743) (lf 3416479)) (node (node (lf 936845489248256136) (lf 6051198663690790535176) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 4362575917) (lf 8560118002699601379364) (lf 4362575917) (lf 4362575917)) (lf 15906726059) (lf 7896026202248525037592)) (node (node (lf 972878684850667656) (lf 7969885227341442498568) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 7047159877) (lf 8707755023276515573828) (lf 7047159877) (lf 7047159877)) (lf 132507057660081) (lf 7527136367765052981292)) (node (node (lf 59926672416781) (lf 828743703887020052) (lf 59926672416781) (lf 59926672416781)) (lf 1761367) (lf 1148553160883421374) (lf 7896125297933001785398))) (node (node (node (lf 81000834017446539126980612) (lf 13959913552) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 31339772698647) (lf 114362363281476) (lf 31339772698647) (lf 31339772698647)) (lf 123709958095064) (lf 8855148803294062952464)) (node (node (lf 30238650343447) (lf 91268592222216) (lf 30238650343447) (lf 30238650343447)) (node (lf 8523341855) (lf 8560226090190170095654) (lf 8523341855) (lf 8523341855)) (lf 132507057627309) (lf 94568603549726)) (node (node (lf 999903581552459918) (lf 9076842994153359736840) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12248998395249496195084) (lf 7969930297422576746566) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 2007283) (lf 112161863598126)) (node (node (lf 8707709974640019669132) (lf 107762206408726) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 9076798002144061571270) (lf 3391773) (lf 9372026958916594040896)))) (node (node (node (node (lf 10000375941) (lf 882790748243132424) (lf 10000375941) (lf 10000375941)) (node (lf 8781505959783715651726) (lf 7674728322658879438870) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 15101272217) (lf 3506497)) (node (node (lf 711647915559436422) (lf 828759098861748272) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 9076653868811560468630) (lf 135253889826896) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 15906676933) (lf 7527091316375616405520)) (node (node (lf 7896026205551489900678) (lf 6494001586253917896712) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 106115624272048) (lf 8707800048277673082928) (lf 106115624272048) (lf 106115624272048)) (lf 62129856946281) (lf 105563719991326)) (node (node (lf 2617548809) (lf 114358739402766) (lf 2617548809) (lf 2617548809)) (node (lf 7583965261) (lf 8707908156658962727000) (lf 7583965261) (lf 7583965261)) (lf 16577798361) (lf 1490998))) (node (node (node (lf 11208417415) (lf 891797947900542990) (lf 11208417415) (lf 11208417415)) (node (lf 7583703085) (lf 96768163708966) (lf 7583703085) (lf 7583703085)) (lf 999920077649821850) (lf 3440993)) (node (node (lf 10035389090457605734408) (lf 1107994370387132486) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 1564861) (lf 135255903092846) (lf 1564861) (lf 1564861)) (lf 16577781927) (lf 8855211858086892765208)) (node (node (lf 10330573028832560971784) (lf 7674674271766769500168) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 5973270597) (lf 8560172056890246201400) (lf 5973270597) (lf 5973270597)) (lf 70926084153425) (lf 100067101294636)) (node (node (lf 7046832137) (lf 130851816718356) (lf 7046832137) (lf 7046832137)) (lf 131956429430928) (lf 16376365244) (lf 1835104))) (node (node (node (lf 1006739467) (lf 891797948437413910) (lf 1006739467) (lf 1006739467)) (node (lf 132503030833297) (lf 135251742343216) (lf 132503030833297) (lf 132503030833297)) (lf 17114587295) (lf 3473791)) (node (node (lf 12013707411) (lf 7674512142180183867400) (lf 12013707411) (lf 12013707411)) (node (lf 1581245) (lf 8560262117887677497380) (lf 1581245) (lf 1581245)) (lf 1071986469458493610) (lf 8855301930079440338968)) (node (node (lf 1269899) (lf 891787501600555016) (lf 1269899) (lf 1269899)) (node (lf 5973352457) (lf 8707800059272789360708) (lf 5973352457) (lf 5973352457)) (lf 8892402629997261095088) (lf 9371810775139363586092)) (node (node (lf 130304007577771) (lf 8560172037099036901396) (lf 130304007577771) (lf 130304007577771)) (lf 65426780905495) (lf 70926084087873) (lf 139650191573046))) (node (node (node (lf 112709673787525) (lf 15973179502) (lf 112709673787525) (lf 112709673787525)) (node (lf 101717107957927) (lf 130855037943876) (lf 101717107957927) (lf 101717107957927)) (lf 1594336947366314084) (lf 7084324422609508073488)) (node (node (lf 87421443301523) (lf 108860778528776) (lf 87421443301523) (lf 87421443301523)) (node (lf 17114341567) (lf 9076843010646034153510) (lf 17114341567) (lf 17114341567)) (lf 8855504637150434525356) (lf 9371720695450234617886)) (node (node (lf 11544076420) (lf 6493920523659648335884) (lf 11544076420) (lf 11544076420)) (node (lf 114912724082829) (lf 8781623065464292442182) (lf 114912724082829) (lf 114912724082829)) (lf 13798732086116386390102) (lf 139649654702126)) (node (node (lf 61026184060967) (lf 127553416003606) (lf 61026184060967) (lf 61026184060967)) (lf 9076798002144061472918) (lf 3359007) (lf 8855446073854818779212))))))
set_option maxRecDepth 524288 in
private def p19725 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x329226dc0230651073e26d81ce994f10fc07083c8994b00a419643e987d20f8c21f4c6f893231ba651c02919193286013851898df008c6374c9f8086182264ec0410c111946259865086cb0d9426f4c9b8966133264cc0cb0ab209b2613c147184d325e00d8c36992b10ac1fd439581020e52649c01b1919324624d8182991f00cc02b4c8d89360612312c55909990cc600d817e800300043128330941f00dc02b4399803a015a1cac395085e0e62505ca0b07b6283a645c5770919322625f819495bb07342464a0995ba2822643c44108e52f765ee8596990b110c2dd4c838bee2ee2640c281023931fe1858c7d88be2efa63dc2bf053d31e600e8c7789320caa570c43508f1283e1ef8ae09417282c1ec8a0e98eb1e5407e878298e700d402b46358c6a2b5c56481a715a111d621a8474842b00d410a4add87b60f7456e4c1f806e0cd260dc0370c452f5e24c832c86cf0d9c035465b86022f5a32bc4b9067515a62d985690b61193e24f832a8c7311645df4637895e2fca31ac63515a6068c5664635835606f45634215842a12ec0ca462389660cea05ec2db0179014e00b80528a9f12bc2a741d78a4a075a30ccc1f183505de18381768b9b16d42e645c98b6a17222e5c5b50b9517f631185fc8bdf188c2f740018c3200022f3c6390bcd189e32786268bdb193c2f645e18cae1782319c65b0c65185632d8614885318dc21446338c6610a22f0c635085100062f0800098e312e41994bd985f62f625f6c04117d9301e25a8c0681cf0574073417382b605ca0bcc15b02f105c60ad8170852700fc1494c03807e300a623c03b188d2fa60218be898df0e1c1954c6d859a0b2414b4c6b81fe003a029c0c700a507e62b4859683e707cc16181f898d300dc633c4b9066d0e3e24f838e829b053400c8bee84ff09fc1694c65803a30da2ebc45b0bad2fbe01a805885270a4c5f742898512318e25f819287d712f41f546298cae18a2630cbc70621317e611843f01cb03941e44c5d80862faa0efc4d703bd316e143857e988712fc62143f582963132108c3f5042131662598c0d806e0cda32ac44b1819153e2a784cc8c9719543254c57893230aa0ebc1d7091e0dd46244c5588ae11e2629c2ff063931462458516989f164414d4c4d80320162625c4830a2d0e3e011838e989313442724c4784262ffa1f8c28105a50e3e1c7832a871b0e341c0843e84230fc421f41df8422077c03281ce984b160424641e983d23092622c4d309fd310e14481969883134c28b4c3f8bee1802601c4b5180530f60a7805a98770c2c22f8174987310d41c843ff891614721fec3fd08660ffa5f8c04317e130de0a383398066016214ec4bd006e0ce214dc29b058e0a7261ac5d30a3930660038003022d2f8e00181188ca300f419b46498b12162c08d457f80862f8a1f5c3eb066511fe23f857f0c9219543284c0188562f1618285d2823f047c4d9813314d1047e09881371375046e08f800b02352f062c58c0096432c845e08a37036a29aa5e0c1b9038228b2590c90511f606dc47a460f8c1e26ec534812713f9183e30789b3025e26aa307c135025227d228ac64f0c1d061e25381868107134c28a406180c2020a58fc0dd0231082e10585b517812c7658f8b210a3e2c7232ec15b178a10fa23ec2fb183111ee23e842b08f5194e32e86178ca6185a619c061013d071e0e3800e98630bec18b4c2f897612321f3c0e507ce0f22616c00b001a027a315c6530c5530ae00e832c985330a46158a49033628da615c1b3034e28a2614ca2b14b2068451f4c2780660152612c1df05a5308e2b5843e8113117c18585d4810b021400280888a370c0c28d46438c8611a2610c2ef01ee05aa322c46b0c870c5430fc6430c8a187a0bac15b02e9307e17f84570ba612dc16f8443183b170426980f29837115c60b4c19838a093c10f44658822119260bc2ff0ba9178e1f085e30c05305622285c081e716fc2e08569093a1232077c0ef000e03ca190c01b063f12940c2405d86420afc18f405b80ba000c02d4c13804e0ca2608c4d906d1303e2c085d3086615ca606c46b0b96302e32c863a97b3093c5ec45f38ca617ca2ebc3090bad302624c8326980f126c2664c0589820652601c287032d300618285d097ff12d40ca4bfd84e20b4a5fdc029001d0e2e24f838b064d2fe60e281ee908b211421f4bf7894e00a41954bed87da0cd2304c4b3066d01ae0af806a8bcb182423585e50c8d17fe5f685fe97eb140410f4bf389a6144a0ccc199097612fc2eb4bf189820cda5f7c4bf032d2fb632d863a97d7130419d4be9898206625f3c2df06392f96220839297c713040cb462d8cb618b2318c5f70c79178e2f1863097c3056c0af809e97bf071410d4bdd8912122c2894bdb8902120c2894bd985ba0c5a5ebc29f17ab0b341114bd3838a07d25e8c2c304452f3e1b3843e979b068451d4bcb8062015c002809e979300e404f4bc78c3a17de32b85f682ef026c0bb4bc581ca05d25e1c3c307c1146e0ad810502e91466251832c814b1464243851a8147028c00480a48c4317943104bc18b96197c309c64f0c25184632d8610977f056c0bb4bbd8062027a5ddc65b0bfd181e32286068cb3196c32c45eb862a196432d861a817b01bc0b280bd0bee195c2f54bb985b2058a5dbc44d05d205aa5dac3650721) (ReplayFast.packedGroup 6 0x210640680b3106920c627a8262901f203c41880b7108120f66b782d1059605ec459821f107a00d401f80430512034c6b9868d045e1a826b9c4370876100442d88a311560f7c355483d85a235bc165821f116635cc069883c9ae70b446b782cb043e22cc0bd8d73009e20f6437883d0d1935ce06a805a9adf151c2a5817b1aea00d46b6c86f10f6069c4364d6385960b3c15985a3053d35766ae8891037e226a6aec1a5035a22926acc5a90b7d2fee21b843108f12316257889491870dbc31948b7892a1332459c17b10de20cc05680b5107600c440a48b1916222dc1a08357117122c645888b5069622ca45bc8c31175211624f801d1ac505ee0bd8d590036211445b886e9183230443948c3867e231a422c84510f522de0d9886a912f1284428c01b030921160bd843110de0b146bc882182ba057c007801b10d606bc43841d382ba057c00e800e82f721bc16882cb02be056c428817b104635bc0e988c51042086c44b80a703fe034c346482190a235cc6bd88c3096a074c16882cb032a35b410f41d390a205ec411884510de35cc6bd88c30a8e06940d88897180e28ca0bdcd7b02ba057c45b817b102e2fec40f833d104105ee43788b7101a35ec4108d7310a2230c16882c5086e10ec0bd81d303de06bc6aa881d1806310c4098401105a0f7c3b448b79ae621446bd88c31aba22da461c82711860d2445d4d7b9ae6182443d48998aee15ca440c8811021225624a82cf0876134c24685a70b4215ca427c895109e0f3444c4d778aee16fa428cd7310f635dc437884505a20b1424a85531af607bc42884cd1052057c0ae8bfb05a20b2c25a8d591032086c01281ff1b0616ac6be4d839022207c440c3cd104921460af815d058a0b446bd81ef17f621bc43981bb10e2169c2d58cad10a22202347c68f1b0219fc11686a29b0308a411b86848d1f19ec6c0868e9af70b142188d7b0b7d3606121868a90a30f441e588509af735ec4378cc10b4e35fe0d881bb111135ee4378cc11af535f640e82c5059620bc18c852f061e1e326bdc2c50862205c0d7881d1af3169c2df4d77908a134c2a48d75095e0b1421b82cb0862144c2df85990ba535d66b9887a9ae3127c6b84d7390de06fc40a4d71870a0c9a6b7c0bb016a20d26b6c0d917c135ae2698c2e98b70a1c0908c5b07ed35a60ae80ec87db05740ad83ed0231359e0dc8185110d359624f8d63870a0caa6b0c4b50999357e2a984cc9abb0b1421885a50b7d356e02f80ad00ed230643a834110f522de46088b706be22e2460c349069a230244ec89d0052007440b489d903e006c4454845858a10c42e0483d907a08040fe889c907b10f421b8431087620f40ff88449ab305740af800e9aaf0ba41894d559aaa066c0d888189aab22140d2881682d303e40b44d5380ea0592089c10f0226003a2f0c44b0b6a17826a8c4ef09ce12326a7c23d008e02fa6a6c30308ba04540ba4d4b8892112c3fa4d49860604140b8410788ba041c0ba4d479a7a351631884689a8734f4318846a8bdf17bc3234d41847a012c05f4d3f8bfe11a269ec2db00de059269dc44b089a1c925aecb5d12c60d0c5bc4d398a923112572c33d06aa24f2567c3c308120f5248dc91b15ca06b4567436d884e0db41e94d37861208862c4845b0ba5087611082c9043934d62868d3386121752698c44318a934be20f8cf09a5b110c2e04d2b88aa11da694c2fb04cd349e00c80569a4b0b7c1554d2385be1702690c42d07f5347e01d81909a3b070c0c482068b970bdc22985ca9a370ec423d4d1985fe0c6a18bc2fb04aa0c5a68bc4a1030534562b783c8996f15c465b46538ca617325fac08b17e9344e01f81909a2312840c04d0f8b16174a686c2fb04ae0c72685c1c3045a076a278c41f08f513a627884e90919342612e8c5299f70b8467d4c878762321a03cc07d00f1341e28185ca80f301e40074d05886a0e5a681c49f065934061708cff888616fa67ec45708ed33ee2218ce0832712ec0c94cf98076087a67bc4b701e533d632c85ca99e7067c5754cf1876a11ea677c2b1062d33b6158831a99a712840c2424f85ba093c669427b831209ea5b3c47b076a2d9a675c44319ad33a622a841b08ed339e23a839699cb0ac402e4ce3877611ea670c4f50b81332e06a80d903de00c46654cdf810207d25eec4b717b9337617c82ad062d336e309820699b30be4156831a99ab0b7c66a4ccf860e333a25ec4bd06652d9e65f87dd19b20b7412d8c53100e3364221825b0762017416e85bf0b8213ec19387fb064a335c158859d0b52200466d857d16cd336e20a86ea99b332fc3ee8619100e0b7c1d88cbf088616fc2e0849d09fe122c30c87fb090e0c9c66b859719b220042be8325080e2d9a66cc2df088616fc2e0849d0b52169402e80cd03022c8266bc455083211da66ac25519a70bec18e4cd18afa1722667c0970c7132c65ed8cb0999b12d40c94ccb80360162664c4bd1819331e1b4843e8be317dc2f84cc5850e05d20bfc02502fd330e156805c9983126c0c04cbf85f20ab416f831a997b010419a42ab85f20aac18d4b1f82822c7a65dc49b1973006c0c14cb781be09d265ac4570ba531462448c509967153426644a5894a0602658c4af099932be24c84cc995b00946464cab88ba2efa654c003030915b62b68274994b007c07844a7894e)) (q (ReplayFast.packedGroup 6 0xb6c6a945c988a6172240ec2f110390fb602083ec90630b7c68c482f896632ba416c033163d20ae2218cfc90530bf431c417782b605da413c2df1a59061e0148186904b0bf40834823874611aa410cc611aa5207e5fb838f03dd172617b85c8903b113c668481b88ae2f1240cc441075e11ca40bc44908d1204e28680888bc7178c0b5481188a203e40b5480d848a02f2404c25b063911f622685b50bb211ac32a863b0a022eec23e808b02d91b5e2348c0b0b91159e2028bc2899f117c18585d2852b0414181829489530b7c17e8cec88ff13f460a443d80e205921fdc3090a1a1742149c58718490a2e185845f0112174c2848c2483a700cc06e81410239029e01c80a6830712546af414381d21992021c87d008620e40a181d3037e06c444784a1030632a40bd41d3828622940dc88870942060c0bd80031acd050e0a1818302f6000c24a8184830700840c1414383a6050c25a828b1036205c0d7881d1806074c0d7881d105e204c21b82cb086210ec2d585a107f6209441685d307ba22dc2a98547104611cc41484630b8e2022145c1d3028612d414588871afe16ac45b888d0aa60d7c519428b836a06c444f829305160b44165828919f2310a145c293115a229c601885b096a1254167843b1156327c2d384a90b8e228c454857307be159c248828a852712d444a428b88fe133c24641439aaa2244443819f1035010e43e8043028607b4421886b033e21b20a1c1ed03a62084412881902860a2c4088293103a20c40ce88a1079a2272149c813102220940948819086e0b2c167843b0b420fec14f882d04f20f740a986d68517074c0a1881310322084412843705960b3c21d8293106216841fd829f105a09e41ee87da8287074c145814310620a4e01288a08287074c410882502861e1440f85a7079620aa145c1d3058a10c414582931af220c2149c02911410a2e0e9881f03a62084440404390fa20cc0e988151042074c260843d118e0a2c021834d11750a2e410828b03a61304149843d118e10dc21d8c4307f60d345f588ba8527057421b843b02b600fc1498c5a887b06e4435428b83a620cc21e828b101910f640e843d104d210e0f38cc0906320c440b8819033a207241fc0a701a11e160138d6889831e14260882690432084419c4a103ce0602410c839104216ac419483983a62052419c1ed106320c40da81a9110920c6449819f1111208643581b910f5203645781b911110a2e0e0828a8f0b1e1444d819f111d1e160d681b91109130640c81a1102d10f60db81c1102d0a2e41381b5111d07b62aa84c0830712840f6818283a7074c21e85550516130625a88b685170a2c43641d3851621b401a81d3104221ba145c1d310e2068c0ce828a887b074c438887b036e06f4145c86b0ffe21ba0e9c28b0296053c21e81d3109910f61458145029e00c401a8037087a35b446087ff10d510f621b843b07f20b4416582cf118a1684111829f087a21b4260883f117e22f445c820304f20f743c244c190fe056c2608843108e0f6c13c87da8983080c63a8700887b10dc16882cb044610ec1fc88611072216442f886510d20f641018794851710f414584c1000600d4019885910b6069c0cd886310ae32b41908d031092219c1e8885c89830a2c0bd801700b10a2e3ff843d02ba056c42a80330232045c145828710d6130446047ff80362282260c4370876213c2d583f6887b222c001801702f61304269848700360074458880d087a10c41c9883310e621dc5fd837310fe0b1421885bf110614b43ff84630b5221e2406c17b058a15544068d0d116913064458003002e05ec00e843d058a10c40af815b098222c41c988b3101a09846868877013a20c2459c43d003a10c400b800302f622c41c988b29163033402d48538aaa125427f484f8aaa125464d44c18982016a426c85310f113064458003002e05ec00e825b04a2097c426884f01ea0b2c16785a70b52167426082b2909f0b1421885be89830a7c26088b0909b222c00c801b003a000c07a8195116e358c426884e9117222c02c48b5832a2f82459c2c5086213fc24e85be911700dc01a88b3111622d45f0c86b118321b40d0887a916b16ac43c8877068a21d2459c88b0942228445981828a2f12dc28b48b383da0b441628ccb00b5222e02d80c9019a05ec01a82c5086235e46b6485390960f34439484d909a214c1e6888d0342231a429c88b034222d2426c85303422132450c1e71a2d210624d8624907b156406683ba9077128c193483788a605b2407c003014d20360af815b101a203c41b82130076029a41bc80f101a155441b80c1107520de406880f0aaa20dc41dc81510f606b4436483780622f82407c80d1ade0b44165817b0076086c018815b101e0364051480f82f600ec01888150aa63572406c80d0aae154c0bd880f019e211401b88c0901f05ec0018837102a203c43d4837908a00dc02d814f1161203e1ad81bf1aca2282406c877101a20f46b7843d05a20b2c218880f04a60964111803503a60e4c418c83b106602bc420480f907a20c44068d6f107a155412f8837107620cc43f886d0406203a41bc035106a074c460480d81a2203241ac0431809203e39c807509e61e42406c80f107a20c412985551166203441a8361106d22ce27988418d0601d4352480f901e210405580af1045) (q (ReplayFast.packedGroup 6 0x7d223ec2f708f9208616d882099eb112c67a846882cb0b6c0b24d6d857e0a6219dc41d067525ee225844d08921cca469c2e9102121f6046887c816b010419d40ad9ada02b446980b512f51b0620b86c095ef06e40cf8af69af724ec1a0893c9af32c2c1a18b1492932d4c4a44d77889619125fdc2d90c8925264a48bfb12cd24de49b892f068224c267accf50c7503b607080ec947f0bac32a406580ca0b4a493c8f914b206b451f467b924e19ea69fc0230659316e0368b6185b205925a9cb5316c20d0c5bd4bfb8682255a5a9c34f06b62d4a36ec413080a1b725c7c2f30f0d219e16d823b10411b5e22586d6817302e4433492797f6249c0d381bd1241249e5fd89270346250a1c8c44507212dde4808a97037228ca37cc8330df101fe03f800e95bf316c51648cb8bee20ca059cb77171e0d3c4b040b1893e0c9a056c0b1015a232a055cadf016626140558900816702bc05988ca98fb00dc00d805695d717fc0b54adf933e25ec05b88d295af113469f816a959b006c30a491992322b5c56681a1037231f256bc919038206ac63e4acd922a06b4564491992322b340ce81b518f92b36578819f1285246656b8acd0352246205dc0bb15be06840dc892495bf245c0d68aca81772b7c4b3819f15f102e605c8985016a240205cc0b90176232a433ca5510ce23e233dc67b15d22bac0e0891e8cf719ec49b81ab125919ee0d681a91609089e33d822683fb08040fe8a4a844f089c39b823d0d1519ee123867a82db1134174846b0bfe05b233dc22f047619ea431c00910c5089e11882270cfd227e32c8bbb038a0944180889e978f20cc5e38314842f01d4271821690130bfc4044d7585e62042404c2dd1011081e11382069ae7056c08b81789a3b08fc2818d1c840f070c1034d6f8aea16fa08bc0e305a5027604e8116801b0034147c30b1182088408e40e3851e038a6b6c98311f202ac4ce4ccb800a332a6b4c8930a2d027e0028003013d0276006800b0139359e0ce8a329acb054c6b1c00b000603c26afc4fb1abb15e42de40e381c615c413a444f8342258a178c2f1089d34a6694831a9aab129468885bc9aa724d449b834b1261353e1d080be87ff12241ff447f85c211fa6a0c2e11aed34b62938a589a330ef44cf4d178ada343e006800b0141342e16e8cd88ca713d468285bc8b9b09c414b43c7878e15ca13ec2f10ca609f20fcc5b103f216ca227c44f0b99341e2bd8d0699df0bf46774c9b89e616ea27cc44509f1322e1de898489f313e460ac5790b75181e2228c150b7e13ac27c8c8a8a2b0c0c64d42958b3a16f210bcd0b0a2a354a09dc13b0bf1073e10b81ce820b35240828607052931b644b81ee841f09bc169420d841e31b2104c20d057208222c8c5910216313c41a8bea9a0f15d42d7489f85ee227a42dc2ef10b530c612b8c309a0b07d40f88021063d316e62d8a6a99f310d41c94cf785f6095c5f34cf3800603b2619c21f043600ec6194ced88a60bdc0b5483785ee20da668c03f044517362be85cc82230444086800e8977065c01f8218832f087c10c84bb032d23d648288f7034223d2665c0030141330622285be839f01940e74c43888a30542758c42995f17dc69e431585ae0c52654c603027717cc09d4305860a343a5fac45108122fd264fcd3d03b714540ed41178072045a64dc45d022a05e2647c1b715d5181e30382989903127424b855a98fb248448881b7124d31d628485d095a72f0c47d8a41035a29aa563cbc70625178e1e184510bc517c62f8813e9227244c5698cf3126d244e48981ad03722b1a635c2d918c303a40b14c5b83422902625c031006a0862621c4cf19ee0222489c9130342247a612c2fd0635302e0048190980b13d42ae4bfb837606fc0d28af097c32f843014bf58786178a5f5c41d07f92fa61a0895497c317cc09e489582ea00e45df4661947e26741018a5c8c0f12fc44a45c98c0e19842e44bc5978a06d40d48a28978b23dc0ce88f497872f0c0d581a912092f0e52481c111ed2c7e0db8a28949f00cc08e48c7806a065a462cb271646147c59248c18b16133a45fc409178522f62298c209177000c0c848b998c62fa40c8803f07f922d617282a5062522ce527885f121d22c60528ac0915f12dc2cb48ad8b1630042df48ab85460c4227bc4f703e50a2e0448505051522a61d08d4083330c2c22f8198914f0b240fb48a589e630520a4c14902e9228e2fb82410c3a0c5244fc5cb17ea20da44ec5110a1e123244dc42b1a09225601d8194912707241694891820631aa30ac03100ad1846185808b18f909ee30a861103120a8c13d488f82b2323c0aa487d85e605b2102c205057a09f204dc09b10f9145628a85fa84f709ec15e8204911b117c28d488b978e0c52444c4d303e106660cc803b18f9221e2408c4a910b00fc0ca4881813e088a43ec099001d21e60ba865d0239175e2c485d690d3086c434821e90ef2a5c51981a1148921b60108c9090d300ec0cb4867816e260a432c175177e00e40504863801a0472430c3bd1541217e01a819090bb072426f485b81fa11440b54859891a213c0c7829690af07cc0fb81c504d5213e2c2858f091921360398d4e8a0f141c285848c8cab16d432a484985ea341a423c2fd1011159e2248566846b08d46c0484385be33b20b4c45102d120e60718c809067) (ReplayFast.packedGroup 6 0x7f60fe8661134607fc4cd4915922a066c0d889209c2f10142f14e15979a2932445c2d9111535de17585dd1aed384e1e48cc68b230abc2c84d219a4211ca708c45902e937ee2268c20958f0b645638c6a9937111464d4ae9882611a243ec44d10f927c648a892d033e2ba24f7c9f313e2171c4f74d9d9bf63672673c175060e0282514c44119cd23d651488f51492067c51b4adb819a13c2505ca8115122aac1ef89fc9413282c5048ada9b9337245224a1789ce285c2ea842b086a170416184de942f0afc16485c1135f10bc26f494587520e9c3564427884e23bc50b8131135d109e21388df0256274a213c127024a24fa10fcda11289077e04d821e82fb0bf422c889502fa20a40ad82df104e2f9c18d81df10710dde0748161064a17ec2fc86270c560ddc21383d29c0311647004e0f85ce08a45e344eb860e18e20e6c1cd09d5382e07c840d15ad05c6183809702e1327e1928a84983b30742e94817881a205a527ca4f000e309a451c06f193d059616c806f11460592567cacf1c162042250c1c51bea094410c8bd3094207ba706c457092132a65dd8bb682d732a40b54bf581f22fd2705c62b0c05382622b80a49c0f0b846a088470b823816276848c983b12dc60e481b8b16206a701c03d06691976185865c9c0311041d8847895d7113457584669bff128c2e144d589aa018c1b44dfd8c12000c63b458988b616242e74615818618526fdcdfb11fe0cfc47e4dfb86b20d3453a43979a060e5c1944c8999120a640c84df9896a231a6b5c1270d8e1acc07e86ce97c7200c3ca850310010586074816093eb09341d6864480ff12c415184cc80f701ec03f492793ea23ec09289b2894312846b548f7800e2f8a0d2c92711ee24140d28a4891ef06fc0d388f69bef025c6a44c83990618f26fac1c504a2087a6f9c45d1b3537c622b85ce9bdf18f4677c5f718d50a0e16c8282984b096c67741fd811607f20a4c149184937b622f8c168cab176432a4deb8896212232ac2f50ca937a65268abf040626920fec1fd0cc1379e17e8a2c8bdf17bc2334de384c2378a6f2c255198532be16d8c60991f0bdc408483990720b4a578ccaf0c7918d631a8c8f035e06cc0cd8af0991f37940ce8c8e9a5334a402e45d185fe1742568c52f15412b261a3836112890e4e040839294db296c1878a6c922b2b2456881a51229379657481a1160918ce1e180e906da18ca51fc5dd147d378e17e8be69bc32d2c59d83411689377e0388d89882636226cdc0971b3537761618316842f0b6c10b4ddb81d227ca6ecc4450725375e04b8c7e9bab0b644c94dd385fe210a353c3a70d4d187e1a789468be3318407485f08627187c18948cb919618f26e8c2d91b9f104c2338dcd8c6231826e5c30b0441371617f8dc49b93067c51945ff8bfe119a6e3c0fb027537161308be69b870b8427a85bc99c30b846704dc180ea25f209fc415009a04fa6dfc9c1137536f627a8d229b7716942d489429af735ec1a7835b167136e61a189049b6f23ec531834314c936d617a8cf49b1303a46c44a1987be28624c1c98d0a76260a6d9c07113190fe622a83f899570bf46554db184c233926d7c30f14a536b6531830f14a136ae58a8357160d36a6183810696130d045844d0985ba34226d3caa31b4b0d0453c4da396120d0c5894b5396a60d341b1835916a9368619f834b1295367e1ab89589b3b29e454483431205366e1838bbe97d30d6c5f44d998bf218ac1e9428385d60c4a13fc28304fd135e26984d7043d365e240848709fd0fd601a83f49b1b116423b4d799af224da6b1c9a1133e118c4d34a81950227e41ee8a9095030f6c1ec8a0293832a044da83cb13812a061e783cd150132ce5518a57037a29a264cc39d074e1fea5afc44316bd2f162e388069767053c02c4b91819a31f25c0c30f0fed2da62578cb296bf0b7c2df4a41803a0ca2272c47107d1134629184d103b21392514c8f5037206b4514413b81d204ec6304a2d85ba097418e46558a0619524c9c2e9089a1912248c2ff0ba505f622c82fd02e9004e009849102f921b6436899312bd07560ea876a93272d6c1ac8b8090db21b44b7834316d121b619f834d12a51ede018805483cb079443647ad978a28b4520819f11f51d266c6896e85470a8c6b18499092a132c24d85a10b32167c42384f90b76110c3d682490e922e443db8075073e0c94271899316be32645864b9184920e9c2ef841117662e445948ae31b1a076464c83c1019a23423a4c743064a1d242ef841116d11eb63a087ad09c61e9a3d6c7ad1b2b0c943d347ad96c610443d6488b91162ee26c9c405102d0a8e6b18499092a132c2d085990b3e0a8a59ec44108ed1f260668056854713e42dd84430f5e2cf415187c90f46362c208858b16d217743e54b3d967a10443e44b3d967a362e19287b89ac712542cc8d8692630674491492f925e0cfc49846a787520e743534bb39b162eca693cd631a4d364637280750d7d1bce20886f2832b00d40ca4d8f819a01726c6cae3036a2d3a679c00b19e5362e5d383cb16e536260b0863108cd361e16f85bc9b0b03dc1778ad69b07090c18a4d8185be22926bfc3090ba135f6259833289d713ac1b2403b80762ffa6bccd791abf0d6c1a78b06980b0974602484785c2357a1e3c2dd108d09ce13983c683eb0b4402184e1058a)))) (q (q (ReplayFast.packedGroup 6 0x177440143fb8a1a285c69a842b07f6161c2c08aab1573354460a4ab3908e0a4a555c2931afd2a7e1dc8aa095230214541c7631319297e52f87f30bb21fd22b7c847011215bc2674a71908e381c6a0889d0b0e35fa2b7c581113903962b780e489f713ec7024a5f8bbe177440544bf897e165a129c1c50612094c1694a4f8b5e01fc2d94a4d856230c2104c44d0e5508160c48209040a14042bd85d0947730fc69e4a0383ba078c169476380e201bc3b149c380b624624cdc2a50fb50fc617d82dd038a0fc45ec484985ba266a39dc07107420dde20a837684df01246a7409b84de026a322c0a517c62b02006c30b08be225461d8d35001a21920b2c2eb02c917ae118823d0e7515c620f8cfc89d3110c0d842ff85fe2f9a0bec2eb046e17ac424414988b20bf416f817d02921892250c23705ce1912129c1c50612143412983fb17be30cc2b884bf09d212824d2c0a3134d232e46588229337097466e498b85c211fc19380b1094616f24a0c2dd1849162e12d8ce48a0b162c1828433125230045e085090a0a354460a848c925309c444c491b8b1a160c246409381262efa48bc505142d044e22e811302f112462bd84908b1314242c4409381260244007491188be0d4241dcd71107616ea486c5770a0d0e461d7844109e613e423c8435113634fc1c847c980461462326c4411b19189622184768c1b0e6c698460b854a2b1a2f3c0e91b3231aa2e5c57d0001019622080648b871e5c046872c8a9f2eec32c85ca89a708dc2ef8dd489a307141298d04895b298c535834114c912ae22185a90b4616fc15f8cb4892700f4311448f8886170a1e5c4f50ac10d4617f82df088a266a19dc4b1000109de06381cb00d5082e1058941033e2b52105c19d0352245a0f6cacb036a2bba0f2c1c5044507661638bd48363107c6c6419b858216dc2b9418b8552219a0b7c1a3035e24420a3c2f50415036e22c80d588860ed423c40af88b202862218478813b246c04e8afd033e25c204ec1b9034224a203bc3e7087d019622c83af08f1014e16f8606805f11142e140118ac6134c2b2400180022a0c0088ab306820d4c1ad8a91153e24340178a5f17e22e4470a402f80222acc0008a8306b624341a08a91006e0d5c55581b30142006c51d4013828e293a008c011121a0004541801315560cfc62c8a908027004448680531476006c0098a91006e12cc19d80588027004c52685ab14e2004448680531476325c5018277005e32ec0e8801b09360004541833d095a2a7c5b48615157e37a40c5860d0c96068c52f81e50ffe262c5628ab906ea123c2908c4880a716ac5388013033a2932008c011002629340008a83033e28ec6568da08023386c0098010802b00e4032809c80270054009890d096a014c0b78a71036a210451d405394be004c486816f033500560008a83002624341aa8a9e8027000454180db1386005425a8c931476014c4c583cb134a017c0098a9f06e602bc06a8a5f042a2afc0f6807703b206c20f6c3730926179c32684d1036307b455c40d5953e0004541822501aa06bc5388c3d06a22aaa009c001150600540c18ab906ea07640d88a5f1ab6004c2f38a910c9a31a40eb8abe836300045418625092e06c2009c1d900022a0c1ba80151ab60cfc2f38aab0c1616940098ac28797000454180db13861944548833f155616940d8c3d11585014e00b805300022a0c01a80db13860f345558bb300b2036c4e1815507963862029c0011506324c51d803501b6270c6018a7100a6051c1e68aaa80a7014c0d843cb80020f4454140db81b605be0008a830b56169c1e58aaa81b705bc4868a71036a036a0d8c1af14bd05be0a68aab00022a0c19f81b081b732b451d40018002009c609802989f20cb2000c001156600a453881b701b500a606d816f149a00a4255890d000206e455944ab803a053c5f7416f80022acc2538bcc8053000455989c3155605bc48681b9147600a418f83cf158505be555801d0956297c0008ab306960d745488a9f006e1f22050c1bd19450196050816f00c912ae0008ab3094e06cc51d41b197e22a42000c499185600020cdc1bb14e10006000890d14be06c462340018002315c4864001800216ac53881b501b7129c51d401183522932000c19b134a12644e18aab1c3a243462c801d0a9e2a4455f802d0956387c63780cd1316015c008805f0066280c54080db0001387e62c8a91068a2a7a70ecaab1c3e15644178e1c9c3f0d7c54f4e1d869a2a42651cbb314e1066e0cd8c47994628ea0cdc19b149a311c52f8c570362243270dce1b14e1066e0cd8a5f1c3a067c4864e1d806203041cc4a0f803a283a70dc5ab155538662d28ac29bd70e1c26d4da1879a270a1e5c3cb158534762c28271053104fe153813e99bf0ebc23d44a184a62f4a107c497092a16ea08ec007000604720fac01b17dd06362068cf480f3094418081c50432063417081f500f2057410741f585c20c040e281f517fa128260ec2d90c85058e16c861b0c3a2eec2fb8bb70252058a13dc2ed04f5197622f865c982f0d346d04be986a62fa227bc25f09ed13562ec8dea87070e0c26a4879912a21e2102c2ed04092166180885884f708bc13d49a385da3472454c0731151266e60e8c1692430bfc1104313862611a2330c2e109fa337a27bc08109ed172e41b82010b95) (ReplayFast.packedGroup 6 0x2eec2fb8c82821f098416f8dc309ea2b146e185771b7a10ac216884705be0c6432982030b5207241fb810f09721232458c5751b0d00ee01d86e300761b144cc88b1002a00ec209844b0d4a351c3b04c0585ba096c66e48b1916200ec4cc86c4916300ec3c8803b180a2e442e288b0980b1b1401d82611bc62c7e66186e30e4e2c7c3ea499992421ff2361c44b0e5d137626e836888db0edc54a403b882200ea087cdbd021e301201dc39d0d8a30e469a803b002a0214236863d0bee11844cc403b8d861f0c16f826119ba378c236863d0bee18ec5dd82f519ea14046418dc3180a169401d4c83889607fc69f88bd0ac21d42361c77f08da32dc27a86c30c7a17dc64185011a8132de2368cb70c7935061308d870aba03bc07485a513e526661dc868300e2266269fc8330df51bce23084130de534d61ce84611a3f0edc550475590661d524d4c8330dfd1af641986fc83ff20cc35e403b965208040ff89a900762bea341c8330d0532ee03880750d0d32de2fb8786991b20cc3b54c8399ea0ad4630478790661ce226ec4dd05a51c163c38d850e0930e649086c4863b0c740628caa972b049c64145d78bae1a82101c2e1040505f62ed817c848b091411ac0a904690a2614488b88a7b14f45ca4c0b856203ba494c0150f7916162c2892883bf0c1c0ef48a385b6228a5fbc08b028d2dde17382eb05d21c12362c6c50f651a0600a8680963f104c6c24aed8bba2b5656a86ae95bf17dc6304ad3873a1f9a362c39d0d892b0e1d187ee8d8b1b143d4870d0d9a104c2268798953f10442334a9d8826119a524c8330ebd28de16c8bb9024e355a516c44d0e3d24ce11486be926320cc3a046c58f521b146e58c9491771b043cc48899ba21b4a3cccdef08cd0c56173822906291b166e587a90d8a1e64410c7c3103f112c6f78ae88f331bb416c822f1aed1b163628799089637bc23547e9854a208239ec2db1b9d19de225856180ea362228ec7e90bb21faa126c6ad0d1a140c35742458eb208ac122878c8483140c3f74235849a08d4120873c802b2a7c1278014878315942b084c9191a0f0428e4015802a2a7c245ca2d0592097416e86528227347c0894015953e248400a847f09150a2641a8289050e0ff2089c5151816044a336c5031b69122e245868d0d5e1954356456d8cee19b432a867889f72fdc40f81f08803372448043c1839222220e3c42b1871039e16680e7038d0ea65228d6714cd044e28a88bb0225082e1d287b2834f1eec03881610da5005654f824f153e211c0d3805d04ba082c6b08461153e005420e820b106a11fc0d3805d04ba1a9c1e0805b1316187a105c01508fe2a7c230841d05ba069c02e825d0d4e0f0402d83a90b4a16f40f3820a8753005420e81a700b62b4a0d3c015083a118454f805b08fe0b741568d590b52080c2d5842d0856370c2de83c10d4e069c1d48835080206421d4c6a708c20f0402d804b1265069e0f38b76802b2a7c00a805d108e005454f82dd0406069c6de84f51b8610b42158d050aee169c1fb81c9091a12e42ae41a7953e0b7410181a70b4e16fc087c42d0856043c5ae41a7953e0b7423f8461077a0ea400a8cdd1172069a101c58309f5005654f846104ba005423f80a3077a0ea4101825d124202942b6847f077a211c60484cd09662a5453b833f150d080e1d48921014a0ab415888b9148a2a546b18a9b0406104c36244fb8b1a167427d420b9466082c49f819f15d9082e0da893083db2b0c10581ec83572b7c51b81ab163d28de51b819d149113ee27d85bc802b2a7c17e82dd002a0c6a2b6c8470b6215a42c6891b09f6381c0e489ae821f32741fb4015953e209417e845d02b6097416e8461055a32ac0ba810f08fe211c0778ccb002a0ef41d4832b0ada29dc4dc83d1153932b609588d4823f047c46a88fb026a240a651c485173312242664aa99b7e2aa41e88a789727369c5444b1d97262c720d3ca97148a069c52a4b93972a2e4c2958b98972b149429b8b94992f1b1404686b48bff11342ff887c9587082c49249339266248c0d38962953f1ea454f8ac3108e370c2bb8c4f192b17743e14c4f8b12245c2464c49882e2baa561ca9f158630fe35085df0d592b0e23f8a9f15860ea423083bd187e311e3f785d90fe130fe6e58d37133d2b0e54f85dd0bbe201c54f85df08c20ef41d48dcb1a6e170c5614bfd97fa2ad261ac46110c130ce20986de933f028c4cf8b9b97361c7a200c03f0801309e0e4848c984b0b941738782982b03a43734c0198c21b4a54fc6970752118423f8a9e97fb0d045494b9b811a1e224e2c0ef028627122f2c3a50bc92e5e5cb851f17352f665ec8bdf97be0d046dc4bdf95160d6c47f4bd994ea29ec1a788fc89430b6425041f7894e340c0fb448b8d5a0e8c3524275891609d461a448b8912122c61a4bd589b2019c1b44bcd8ba6175465b8d6896bb10b464a459589be12322c9c5950b2612325a8c05b0055187e5ae8be90c3e2d42035c1c700d52ece1098c4e84eb09d44494b918a061fea57ec3c50ae52bbe1d687b895ab0e943fe403180aa309c01881728baf0e943f3450d8a1a175a565c0470be12b161648d048bcb11342f2887c9587028c4cf450784fe2ff4283821a932f1dbc2ec87708ddf104c3774995933226542e38996957f01bc3b844d185c213d42688dc2942f)) (q (ReplayFast.packedGroup 6 0x1c9c09ac2d9089a0ba409a846906262e5456b4243802a04bc3f3411585ae1f6200ac12f0dc6108c097803b048637cc00a892108ba11b43548767022a17c43ec446d9be6005422585d90eca1a9c39e445d924204bc3fe803b0486108c0978df30d4e37cc225845d002a350c3b0445d8d020b6c6e6846a8487108c097845d08da090a22ec921025e1eea121c12f0e1600ec097842308ba1fec353824288bb04bc4cc812f08461174236c5d90f71117601d8255025e2c7a121c44b08d611f4236863c825f00ec339824307460e94097845d1a6e182c33a86a288bb04bc1218673007614343058aed0bad04be121812f08ba00ec6cd84230d4d090e339812f09c6090c3188dcb0cd2177c2ec86e08cd31bd42ee86de8c6319cc27182431242189e37585d90dd9090e230867309c6090c305801500760ef469b866b010a261403986688bf720cc2fd85ed1099090e01d812f08ba366c00a84e30ce611841de8921010a189c1218630822b145408a8cc3055a2eca318c6310896377a313c6270cee1aba271c03b0a1a138c37684e3084619cc2ee86da89c7182c01d84e30cf2143441985fb0bda213435746798cee138e01d860b002a14343b6860b002a112c4c7424380e6261209fc4e3048604fa339c60b002a02146d9860b138918c665d86c10225182e097845d1b3600ea16bc2e50c150ae62fb8754827f0b5c5e382b9027d0f1624f84a31b0d04be09786cc83170f1444c412f807634dc318818b025e1ac439d86790bba19ca358c6310316108c343c7130bb21c42318c03b1a6e18c2342c085191519ae335875f0bbe1dca335c5dd0bb21d72318c631089a0e946ef4631831604bc318866a8ceb17742ef86b08cd700540428669028603bc4be466980ea19fc2ee86868c63108c09780150316189c01d82fb05be021418d8c0b02863702313c6870bb21a12212c2eb1b05062e0c5812f0d4e04bc0c58c3487ab0e9433a418b825e0054042818b1b66263403a866a831704bc01d844d031611a42358cf7026a175a0c5c12f002a00ec67b85c482c7058c2ee85df0e69058e39185d90e4904be01d81631a6e0f54097871f0bba1cba097c03b1a6e04bc212862705d217742ef818b0ee5189e69b844d0c4e1d7c3fb83a30ac1189e2ec87ae884b34dc21285ef8bba177c40344259a6e113421285ef07462a722f7cc331586119a212c44d0c762eec61087b10bb220dc3e9808b00f104be01d85ef0c4e1774174844d1a6e18c421285f517762edc1ce8467117604bc43346318c7a17dc21246278bde15d4226839d153d15d631e82838bee24c20b1c3d50076058c2ba82830c4e37bc33446278df218c4313428380760f540b185750a1a1b0c01d83d502c615d428686b715d2143431e86470bee18844d482a905051ade37c8d3b0bee18f45744575889a17145744163807617bc0b185750cd334dc36188230e59189e3918a2d104515d66f7816307aa1c7a0b1c5ef07aa00ec69b844d0aea208c23487ef026b0b6409a81631aae17d40978ca88aeb18ec31e8647177617dc3108575089a18ec5dd8c210f9e18ec44f87b08bdf134401d413597720b640b181351aad171632386210c7a17dc31d8bbb126215d651b8bb6884b20cc635875e884733dc01d44018c7618f45dd85f7184220cc39f43d599aa00ea1bcc5f71a7d0dde31d8bbb18421f7218ec63b0c7a2eec2fb8c210ea9085e419874c840f18ec5dd8c210f49080e1d1872c821f0bb40874147845a051a087c189040d00ee3628921021e1ddc087803b04061dfc2ec87968407043c101877e821f1b14490810e83230e94038811381d236240b08425084617ec2fc86270c560de42e283d4821f044c087801503221d9c37386a90d8a2b5420981c3045634f445185f90bee1384315863d1b0e119c2ba8423182a0f520c8c10f0226085c0c883a5106617ec2f6884d0da5085e089810f0d5d064600a876c821f30e408781130ff9043e3628921021e044c36285ef06ee085c16f872f05fa11741e3831d112a32ac5f381910182355420042179a9a330c39a825b042e1bfa2f7c10f02261b141bb86ed05e6312416f80f719b21f7a1bbc3a3100d043e362826105fe1b146f18113021e17bc35b86ff073a01d41bb45ef8dda0bcc2f780f7082d17be1308cc30fbd171627088b083b703a40b5413f906601d40ed4113822604fc2e285ef0d961a543ce85f18826011c15382db0be117be00a87428b8b32fc362413f822600ec2ec85c5027e1b945c880a501d215b607789be86330c64300413f82261b143718de30e16043c09f88bd0c0211b63a183198bee32ba09fc26119861f52089c6c50076080c09f801508961764133846d05fa021466181130ada19a436c8d91063115b62b683a50d3115b62b0874a88db080c09f801504ce1b1401d85d91986112c35386f308ce18ec3208bbb0bda1f74236866911521afa236c5c5117a15b442686fc882f0e7462443ef81de27ba09fc03b0bb21b1410186f30896171423080a5076e0e74233863b0c7a18fc5dd85f70be604fc17e845d08da05d454d83ef0b8e000209fc6eb191a096c66184170e3603a409f4417917a1f72137c4170bde09ba101c6cd04062b141d28696958b080c00a844b0cee263e6ef867c863308c40c4898e84071b141308de31986043c3668413073a112c233863b0c7a) (q (ReplayFast.packedGroup 6 0xa0c12e87bd081a11242eb84670c762eec38f81690d41097609e8283002a1ef46848cf7052a09741d2826f0d190976206844904ba119a14ac40d089209741ea8466850704f46e287a884eb03ec07c871484df0bcc40886010bee20cc3a2425d8c7a17dc31d8bbb0f0e35d438642078afa2fd20d3c5f50bf218ac319413d84ba00540d3813d040e352c20689310bee18f423385f90c5617d431985b50f61097600a81a7027a1fb4103cde3040e1034224825d0d360e94104425d873a112c206821786de119a103cde3010a00543558763008e03bc074805b119104f60d38015027a1fc43f68709191e0a0c300413d85be00544bd825d040e32ec0428cf719b2046c4c0813d04dd081e00a897b04ba108c3e38713042e081c300425d85be005412e8cf719b209d4137c6ab074a1d8c2f5826e84bb0054211825d04eb091420685b51a7e0de42fc85fd08ce18ac1e180e906da10a212ec70f0e8e108c41985f504a72eec6fd87da842f216c3ef420988ce18f4103c5f7042d069e1038015034e352c36e87ab073a119c31e82430f61069e00a83c7041224a41cd8449081a119c1b781a7074a1a6a0d3c44908ce18f42fb81a70d35081e00a87bd040e1c243d8824581f20bdc20b4207881a13444bd884904120e6c233863b177618b412282070e25091664787070afa03ec45f4209909209746e1857709a23384218842b05c213d41e58565115e194c1e084af0592001c13a420798422e3c40841fb877a1a9c55040bf848a1a3a03cc1fb040e01e400a8209118202fc16c8769106617dc30e88b50fb5082609a80bf0e5507ee00a8079040e0fc415b81fb05ba15bc3bd41fb85c207ec104815b0616117c4608089099e266c5e684b701d2310414a89d684130f4c10484a104a50b7609a872a856f245c6708dc30856211c55985770b9e14242464253826a1cc2103c079040e0b741d280a908c22184054800c840f0b741d280a9040e112420684670c7a17dc21082530df20b740548207081a0e9422484670c7a17dc70582b50879094e23082dd0152108410383a500f2094c054886082d32e6c0b4425385c202a44418253056d108621080a9010a36ca210c0a900f20e942308d0910c10fbe07d80f90ce10b7616e801507de1aac224840d08d218f42fb868287df0b7400a83ef08fa01e400a840188be0c2c44a8c3b18fe056c16f8ded1062073c41c43ef85ba01e400a83ef0802117439087f3089a171441144018f560fec15b43ef85ba01e400a8dc507de0fc6206844908d2058631e86290bee058431d43ef84121da4465880087a70e8c40042dd8f52093c00a807907de103416e83f107a6133c077814313e6166c55984ed0b790fc6404807887df202435542b78e1204543ba4161878631840b080e9056d0f4e33781150d110c4e18384ba80f301e43e140bf889210346f7846880f301e400a87bd05b2112c20682eb05520c4a03cc07907de1fc203cc07907de02fa09ec0fb01f21c7205fc0150d3602fc65d83a5027a11246c4413d874a17ec3b840bf8d360e944948449081a119c09e86410bda0e940238071017e092c3e5413d8d3624a420683a50892119c31f85f304ba212402e82a1008e04f407d87a4856f0f4c15b88c287df01e4103844b081a11a41b7c63d048718a42fb840d078603a40b085e106de0f4a103c0150d5624a454840798f860fbc103824307e2103422484690c76196440e87cf08921034234863b0cb21fbc26a8789012e232c03c875887e30bf42068449002a11a431d863f0cb217cc40e83f10fba108412a809702e2100407a811d10c6021c0678045027a12ec1508ddc88431124234863b0cb2135440e878287e30fc42068de5089211a431d865909aa0e8c6028cb687e3112420684690c7a17dc4198c050ed50fbe00a8803002a1eac1038243002a112c1f888010746208c32a863d0bee1e541f7840184aa0bf40e284ba87e3112c40083a30caa056c465877b02e20fc43a342078486005420087c712f6108408d82070e3a03ec5024207881a081c234442192f61c4c20684690c762eec08a816901161f2c465877f00f21d32200c0150486100428684210e19143600a8cd50c89138e0b981d3019d12ee04b84bb02e111b640e87ce880311b43f64243802a090c20087a888fb1fb422ec575102d100612c82fb0802025c21181711a1a0b0c25d440189a225ec2118ae906f318f4200837888430bdc7054243802a1184121840d01de10846ed42438486378c3d543ef90661da2121c97b07de11742118243081a1c1408a87128487104c121445d8e4a1e3c08a87f487df11741f788170c762eec32c8c8f103a1c1a1f7c45d08c211f438182f5082603a467a86d70a0215ec21083ee88fb2ba431d8bbb117a1e8222ec42308ba11b640b863b1776323c384445d88461c843c58ae90c7618f42a785f714c220cc12f875a8847098466142d78b620a6414b84c91109090e3f18d850e6504be2248802822b0bcc7054015825e0054371403b85d60b943ec4015825e005412182d9007604542ee8d370d52104c1548aca822b04bc12181350e4e108c6e587fc802b04bc01d81151a6e00542ee87ba802b00540978115007634dc28e84130fd6112c2688757195e17dc31e8ad308cd045601d82d7012e1454121812f084634dc08a4423903e090a16bc243025e) (ReplayFast.packedGroup 6 0x8720d2cc29197206921f0cbb50a250f56124823f0cfd0f1e5788466843f252410f8b53182e367a097c44b025d0efe1a48b7a876725b447883df12ad0e8e23083bf128a2a821cac127195901e603c819686cb23141b285250a562e7a1b2cba50a6e2e8218ac4850902165a182cc970ccd0af66a2883284df360400a422d86ca12320e1c0510569063639785030e5905f618a86fa828f36040c840e387be0002030c77901c609bc1e98061122205f2030c7c302fa051c0308941060a051c3e087450bb2140c26a822d0386197c15e861313461e7a0a3c7c302fa018418280a5028e096c3e08503046629720a3c2830f86051c0458cab05ea1b343e087bd0a0606320a3c44b0f821d1428181c3028d0c160308de302f9018603080e304df12a43d44239875a184440641c9874a2bba030c06101c609bc11c81c90d9108e623f819082fb038c3d440618d2e1b34137845f032205f41a8823901c609bc22f8305061608843a082690f5e0e540378c7f1876260c08e8060861b351c3a2426f82fa09bc141c7c10bb21f0a13dc3ad0f8109be0be80ef0d9a11844a283bf01d227aa11cc23904561d2a11bcccb0f6d08a631a83310cf505f607187a91bce038c3d48d81002a064436586cf0cca1ae41d2811388920e8c69e41079b9a2ba2082c4051a8d038e3bc80e3020a31fc045888d05b2133c2bd827b0f3d041664a81050f66383c3a2898b193d041664a810505b21f0c2258112820b038c16c88a505820afc08381050f861ef4137879e82271f0c0be87c081c70f4c114830b01c6177c62182d505261b4411088c10f8a1e8c206811281c708a46e5829305ce0c34071823705061b3c1e383b2846f23040718236845308a41e9c1910d9908a616c82e707a61774369847f18021d342fb82290c3a0aa418843d390421b3211bc2e701d22b1c44582a5045208dc3a943c788921ba21e0c269017e2982137c81d0cc6188413743b3880a30721d1c5f70c7a0e8a0b2c5dd02c90e8e2028466872b070c4514379803e0064067411782b60c2c04484cf18fe045c61d437792ba25cc1a0894c86df24fc4a183531275073e1608c7a8243001c0018120822f073c08b436d937626ac09688d4863b258c059834b12a90c660028003107d0c4e002880e85e313f427b83b3094e0e5216ec2d905b909f64698cef0c0106260c4827c841303f42be8208820b0abc0824293888a13cc2dd8577114a0afc27c8917052631d424642ef89ce13bc6a8891b0315042e157810a85bb0c44677861c839b0c2427c82dd0c0e0b04177889d039a1232177c577181d0b762438511155504ee204813a857b146c6a4844717ed0aee12881c5057509f622982f501fa15f4178827d0cbe0af466d410b821610740ab42bb9bee0c4a15ac04f001d0a56184829481c70b840ad80e2852b29c42158d330ba6143c5594283850624cc36f4283846e08b435d41498886052213dc27b0c3609be173822f1155085e10b833284bb09445e9425384a614bc696425394ba1504558414999ae052210bce03042d091602d8b2084870da462f421f92922d4c10f421789722fc410e4209880e178a101c41908f5072615b8162834f03ec07c8716832300343d9416b8632323a0b0c69f00de1d3a03cc1cb001d0036006816100f205a62ef87c082c3058400680150a0a0fec0b48449081a0adc0b5828b099613bc3cc839b0aca309411287450fd21e7a0b5c745106617d45dd88d30e1905a60778505061a03a44cd82b3136505861ce801500f2003450b84490bba2222089c2a51b8d00360898015001a0e8c0b040e38ade0c2c04484cf1876145c071889282c31b740d387ec801b044c00687ae827b18b42b34113802a044c09e800d080205840b1c089099e12dc22f82df05fa056c4608ab30ade31040e488931b0e345c6b94161878e1002089c01500f200340b087c10bb20e8c209811308920822089c413132e01d40894161801a104c09e83c7125211240b183a302c1058e1e3841303221a6209ec00d027a058c00a81690e46085c3904169801a00543f783a3089a1eac206828282c70054101844d02d6103407c8163074609ba0b1c16b002a05a40b1840d089a119c122837682d700540b48243074605ac122c2df060a22b45e0842b0af231146914243889a1dbc37788330bee18f41e9846682d305a4101c2030e1d085e1d182168407080c10bc40d034f11240b0416990620a840b4840d01f2069c1d18aeb056a04ea0d3c16902c603e42068aeb05e6093c3be416b8826113423382530c7505a6404892882c70e8c3e0413d802a01e4006841312f604f40b18169074605ac39a8773106617d42fc8bbb0c56204415d863282d70e8c2da8245034e1af20b4c21708ce18f42fb8a4913520b7c66c831c82c725ec4cb83d30ac104f600a8079001a104c4bd825d074604f40b481630e6a342c14a83c3048603ec2be862f07c105a600a8079001a104c12e83a3027a05a412287f682d3005403c83a3027a03e4209897b048a342c3f280e905de05aa09ec41312f6297c0b4880b1a160bdc09e80e901ee05ae153816a84bb25ec12e816182c2119a14ac71b0bb21c72141c0f904df119c575863d056a2b7a12ec97b14be342c233863b177604f46fd81698e621764399413d8fc217643f1400d82d204f43d48de3001905a609e83fb002a))))) (q (q (q (ReplayFast.packedGroup 6 0x1b4c36586cf05ee0e9420285ff15d61de407e825719861b1a0cdc48b03160b7c52687790e8a28ec43e400d80a619940068694817b066405e819b1a121bda0cdc0bd05be062c15b83fb1242141462987790e8e08940cd40bd9b02062c105819907f61de4386822b011a02f20cdc87d011a181430186130c2e1d4407e82048333204c030418b80a61a5a0bfc44908961bc20b5c0bb07ba239c50681ad140d04f620285fe80e30abc42785b080df01c403787648213014c61f41018bbe014c23080a30b86040423f86a71a3104062ef85c300a6028c1348235133902fe02984610fde0eb40518b9b05760ef423f8269017e2672060c0530d41024616f826718a501ee57c8af306b62492029c13d05be024403d8015088a16fc23f84f919aa014c02e85a70b520a240d24053827a32fc66a82df012201ec00a84450b7e11fc27c818100a6030418d82fd02021694590885f035504062c688b90b621eb425983fd18320ce2060c13d19aa0b7c048807b002a11142df847f09f206042d385a9051223d4066819910ee118c51a81a1154501ee09e82df012233941588843083a0aac66a825b059205fc45c816b00a616342d884b317d60404084807b0f5a014406680c1047505ae09e809119ca335416f82ab083a22e4158825b02fe05ac0c54199948a118c523418b8f5a033464c83a882d704f40488db104dd0246048816b03161f142ec87c6831704f40488d81032236c4374416b827a024449087bc827b1ea42ef87c10f5217743e180910f7a04be2c48221058e0afc0c582ef1aba313a048c09119aa04ba087c43303350246087813d025e024416f877900c20664685816b0bb21b4c389819101d20bcc0ff416b8da21f2c388816b0e95066616f81990bb21b4c3d2871303220bb407481ff888a35bc56741998da21f2c38887a305ea081a087c10f197e04ba087c79f00c21de4097813d0d9a064423f80530b0e174428087450e1a37ec3028613021d04f60978d25027a06642ec812f00c2210c17187a50e26101407e83a715d506660978d25027a04bc048806110860b8c3e5871104121e8a09ecdd3025f1ea42ef80910f81045e1608d6c81bb048406e4091812233dc04882611b62108c17f8d8103221de404586c70da60bb407e857d1c2d024604880ff992a1ea207ac0e90d91024604880f5056e0a4c28281910daa216c30085f703fe1b2a07ac09107f60a4c0c8808a814f0b0c43440918526141404880a7080a0ba41b38aeb01fa1e7a053c3d706622b4c12e409185260adc22480ff0122029c202831708cd029e31e85f7025d024628282b707f6112414584cf022e066463f8c3b09de132c2bd82d5012203d40538051080a309409e861b0c76119c1cd8565044a2f0c18840ff85260adc2248ad3080a03fa12ec449082e119a07fc0ff08cd00f601e80ce82db01b436641658526041603683d281a701b435a408b80c21aca036c03b0b161ea401d806d08fe00ec15b827680db00ec0b28251038a19840b2810500760714128844d08c20b8426883b7193205b4235808b0c7a17dc5b0806d04ba07bc069805119a5059608282b5007605941cd8c9905c2097c27a83cb1b86211c2b283ff1a0a13246134165889a11ac31e85f716c201b46ea822502da022c16c830b0ef205942698806861700ec27a884706150e760e282510cc10d9e1ce87b2848309043f8427788c209da198c40b0fd9041601d81050e190c5e1ce8726861b09043c440a79122029a185c0cf03e601440c241618152058215ec5d90cd9051e09181468317160c0c5400d86d600320c8c12303210aee054899e85730c0428342b588fe00ea082c2bb00c1040e1588156807700ec08182b9057a04146c082df0cfa1d0c52682b485cb36041e283268077104401d42b58bca1de201dc2bd0572041415882df186200ec20e8d550b220b9201dc1051b02021401d82b5150611246a342b58cde0ad434a417f82fe0cc40ac42e5881a1d2215ec3a30573041415882df19b20c5c6aa8a73147a06740da88b2856b113415e423b86ce0ad4068418d831a1c020b8c15701bb0374078416582da264c1008a3e825f1bdc419870a820b1ea4081874508220ba4226823b183903fe31e85f701fd040e01d870c81ff24c43f3407999761aa201dc03b1b9601e201dc0790616117c01d80ff0f7a11246c9863b0c5a041408140ff81fe01e43de8449080a0b646a38061111a204c39f874b05ca27d207fc0790616117c01d86ab1b2618ec31680ff0d2604160ba80f5085103fe030803b0d56364c323862100f219f407f888d0d2103fe1728d8310261a6203cc03b01fe01e408288250f51041634b87bd0896101418641038f7a1a4c082874080f301e441287f080f301e42fb863d1b261ef207fc03b0f861a5c04bc1650e8901e634d8d3d0e9900ee01d8dd700c100ee03084a902e203fc0818da9025e37dc04b807908421ea401d87bd1b2610ac31e82eb05ca0ae201dc03b0f6a10ae16c84051b26190c31e82250bee316c0674421825e01ec06880cf073608942108bfb05d60b943d244298922159a210c12f0f62108431d84648843196423687ec882f18ec5dd885b0f9d09de64c8d1e80f305c408180ff1b3610d46fb8097060e0144448827700f110365a78ae3036e06745d18df915f510062ab85bc82c301c40b043f1918e) (ReplayFast.packedGroup 6 0x29fc103800d03ea2a6c117823586a62ac462c81fc845f094412f80a5001a081c4c580a103ea29fc54d8355121107d615080a5019a24241178bed03e908be55381330ad907f619e8a8e8143094412f80a5040e003405080cd121203bc0fe422b954e24240968a00826f2a9c5378137121108865f68c37037d082e5408b4d14322d1a104cc2b06320cb2103c00d0d99081615f88a6837f06fc30f8be9159104561f6811483ff27fc09289bc83fb280409289be83f7289c512833d144107d65ec85ab1b6d07360d380f70e51072615482a70f9902061b68081024a04cc4fe4081920604a4472400d8102097c12d87ef0102023412f800c8103020400a419188aa0fdc2168cd68317182464e8d6482db128c2474081811a0202068c35706b225ca046c44319d20232040c2510316070c0b6808104b6131c3f3825104b61e24128818b038605b4040825f04b60c944158241014a29fc6048ab081030ec40408a29032203441898d028387107c00a41bf8c3e06fc1aa833d12b106fe4a5834916a906ce5d88baf0a6a2e720d2c30d04821e3a0cdc47b002900be68183290a3200ba0ccc42f15c106462208cf9190d062e56d801480d7013c02880c9018601ac0e1417f88aa106c312417d86ee05f41a7834316d905f65c2835b16b105b6274801482d305a4497893482d3368c1ac834d160d059e6a9816716260d8c58a4167869a0d3c591416385fa20a422c8be7018a0282045c08b19d6333c3ca408b82ce058c700808a82c7058c27486cd02cb10241e183250bcd058e6678788829b107c2d94147899e160404484b715720a2a09fca271696049c4f4413d924e239409889aa826b2fcc1f0412f81f203ec38d41159096205409288548227126424f8564821314f458e85310a862eaa083c19f149604240838aa6822314e456041078b4a2af408381131211041e08384b50b5629bc0da8a3910822a6c1aa84a714fd041e52e810702222ac408a8909037616ac537411582222ac408385a5157a044e0a68c57137e0f4453f4111820e29740df81b3037a242451c8a6f029e07d2083ca5d154e041c55881bf036606f44848a3914de0c840884107954e29740838909192628e40d78a6f0b4e04461fa8abd079e26fa084c137025a29bc6018a00820f2a9c1a68bf1151d04160de81af037629ec5178c9311f9040655183db1515026604c811081ff276c07ec9e90682278a069c57d054e286a060c2a9054e1a7205fc233045e1a8a05ec4431c0d02de1848cb4801b00344024091802a023620f882b083e00ec274809b0f86107c23d83b1011a1c342ed8091027e1fe2046cd2f0f81022e3c88ccf0e4d00ee01d88031a5e20042ed8769083e026c4c580b68077107c01d808d01161db420f844308f6026c1708e071316170405e81c504a2025c6ce40bd9a5e029420f8d9d019a030c12984b503fa1dfa05bcaad15260cfc542408d883e023204dccbd066a307c6b24097819231b2048caad15260f6c1ec85c919d902362ed808b880e2ab201dc41f1a36107c69787b90e96262c01d407388820e4a037c4f31936071c3e4889a80a724b458180b7132100ee192840714f100563df800d802a112c037800d00a6041401d839d0e8a0b6c006810680df00340b6805380e6014c0374073802a01cc34b80970f5101ce03784d1007501b61838111031e196c04d829e80c3356414d405399ee00ee03087790116014c225806d001a00ec082841315d20af43888d8105e201ca045c03b00da0034069405380a601b63bc803b002a01b40458147001a04d43d4408b801a05b2036c00d00da1b3404587c0802b00543e1408b88260af2039c6470c4200340be871e80a71c4c00ac05303320052029c00d00a6059400a405380760fec00a403b8ef2003405189a700a61c3200ac015001a022c039401580c21c340468015001a04d200ac00d02da005400683c108fe00ea046c0150f51022e0e6810480e70054006803b08fe07341e0406f801a0e8a01dc46100dd005600a803b04aa0bfa00ac015001a11840fd81cd007700340308779007601b4082835108b61b343de870d001a045201dc0150076064423f8090807700542308061007601be00681fa8077003423f803b001a0c144d24015802a36041e94053811a1a5a00ac00d1a1200ea006c073050600342ef8073002a014c23080fd0e2201840e6829504f601ba006c00d011602f414a8758817b02f4039800d00c202fa045c0bd00e6005400687af04721c22039c073011502f600680c080e700540cc870c802b005403985ef002a01cc0068c4680e700540298073017a073435340bd802a01cc08480bd02ce003408040bd875a00343d7406f810a01bc6454073802a05a400a800d021203fc0b380bf0f4e0a543a080730179042600a80fc81ff00540b3800d039a03f408080be81fb003408440bd80a6118400a81d10d09005600a808b801a03fa00ac18b07f60a4c0978779041604f43de400d801a022c00a847f017a1a1c0c884a90c4d02f6006801500a6022c0b1870c81170034029818b002a11fc4948405039217fc1278778802b0034141818b001a248413d874502261ef2006c0fd017a36040c8800d03360054365808b02fe1b3c1d284d1080a0f1c35c419b81fa12a4386400d81fa3604029800d095219ba07ec0bd1b0206440cd800d002a)) (q (ReplayFast.packedGroup 6 0x20d427980b11a5e0702038c0bd01fd01860e78060808f010467880148083060427784e7002a01e403884f309ea0214015884f0a0a00440208047055a098c03680a300b602b2023c5b1083232fc0234041830213bc273801500f20104038c41f00e101061808079002a110c0c084ef09ce213c27a84f30132155c12b820308f611e40238d5908660b042c28d510366063c02083348133060403c8015088600442b18cd71ae2016c10b8bd880f3005422181810aa613246a88585086611e2015c0150886060427784e7109e13d4279801108b213a406d830301de021401585530992214c60484731aa202cc2d285ab04e6173468e85bf110a0b0c0ef402b8302005427480db029213d40088d110056089c13185631ae2016c6bc8835122501b6077814300f100ae0db801501b6060427984f5010a13a4077830308b2110c27784e7109e004401585631ae202cc03685bf198a0262036c02b02b6060427784e7109e00442bb85b71aa20ae40e5806c8057060427a8d11002a036c279808509d203bc1818459088613bc273884f0022155c2398d59187a02c40158099050e084c0bc409985860c0c0e78099044501e6042822704c627344e489cb12fe171c03c41b7802a036c0c084f309ea13a40a484ef09ce213c2d88419008f02c42d685b10d9a03bc688805b008e050c0f5804d11ae06dc47141eb91b227541ad89ce808f016c36681e70d9a011c4e18dbb18ba35ea0f3c2a90e761e9a0c0c01103ce060442381fb19c210bc42e848d0992156c23f8cfb0771079e0f5801104b2005409f83b5190a17042ad85a703cd0606008818103ea156c0fec3af002906060c085c1088600440fe83b90ab506060c081fb03fe15e424681eb05820afc16f85b9002a098c0d9818f0082335c19a41ff802207f42ad8c850771060600881fd0ab607ac0c084010b760b0c4d74181802207f42ad818108860ee20c0c01103fa156c1dc80110b8207f424182c309be10d40c08477083e16a412241fd83f607ac00884cb0ab213242468cbf04c6005456e8443190a137c2d2847483f715dc2c2842d0b7507ae0f5801483eb13242658011193622942bb82c3045907ae008855d0992132c2218c850b8215dc2d282c3091a137c0f4c43508ed079e2d2859905820afc16b4011802200520bec8f7067100460be847b0022151c2d28c84802305f41018c71083e004464d8c85016205f407781c18d9a06b60d680e9017906b607480fe817b02f44f3833d13bd02f61a380bc835306b45138a1f0682288a05ec35313b100460be82030af2070400884430a9617044138c7119f6098c06d80bd018e11e40df806f064d02f6131841f01de31c42d4859b041206fc0e68215039e1b340d480bc802305f42bb85790b5233ec0088c2f0451073647b822082fb15340e68579002a0ebc1da832702fa106420f8c7103c7016c5ec417d8a9200541d783b519f6110c0e68579064e209c0e0854d0aa205f4113810682fb335c638410782fa36ac08341dd80b602220e6c549037107062bc890c8373321400a41b38992163c285818f098504b62bc8c84821304b458e81090a7e14e4595417d865e041c19f834b161500e661d803918fd029603482d2811716942ad408982fa1b32039c073011602240528956817b02f46f041a9835206b60fd8353068e28720d4c7bd034f03e407d8718832707340d387d6831b14b42a285390a7e297452d863714b105f6077811e827f110c00a413795fa09cc08c40fd81fa27644f3835713c903f607e89ed067e277a07ec34b01f904ce19380b11bfd04b60d98b970a4614a45d64111825a0d8c09989b0820f2c8c5848b1281fb0d044ee40d196762d141a1893e817b04fc05e89db024e287a05ec34106a603f40938a22816734445a840a581160d1c4b340a194662bdc2278922811701cc044835d068a2562044c36106be0efa020c041053e164c25e4073863a02cc1b1834d16f1003600a800d0a0201cc0448073001a081c12f825104b608940d282a905ba0b9c045407384a2097c103800d00e6063412d81a516ee0aa4050898b08f6033422182e1017a17046ce84b303ce20d447a40a1880610645f1804d01f22f844084073801a14046f8858701790036039860d1316097c128800d14fe29dc44380cd16d223f453d8873037207040d68a2f14c6041c521400d80e634c4050825104be221c62880cd16d2003410380d10149041e0ee81e304fe064a068c35b17be0d5c40a8c710972240c27284d9091902965b4890506b22f7c5518c6717da33cc0ff40a180e6115c12f8a9b019a24241ad8ab100fe173a039c98b040e097c12880a5014205f40d48073153611bc11580d1026d01ce4c580a1086a01cc12f81e90ff606a412880a5040e24240838a3903ce044455b4107820e06e455841e982fa094412f80a503d22a6c1b88373156e07ac4c441e9840e028422a8459035205f421b825104be029400680cb08de2624115813706ea046c1408ab7050a07a2039c3b100e506a605080cd02fa1154128825f014a307c0fe8a9a82fb094412f80a5131629fa068c0d10b4e3402068c0d102fa2fb44b5835b17410286128825f014a262c53f887f014207d4537822f153603340d4422f94de21fc1288235035324240d48a4b1a2600fc146829117fe280c59041f58142262c128825f014a) (q (ReplayFast.packedGroup 6 0x53c60d85a114161ef2084c0fb029e307c07e410184da30a207ec10115162a8c19f8a7a81f7053c0a2801501f6335a072c015028a053c66f80fd183e1ef450585a101ca2904080c10106960d5c53a41019b4a2a2207ecce901f710b45ae8cc907f103c621781e881cf00540a78d1a817f00ec05f868a81cb04044ff40d381f6034a06fc5db084902fe11880be81ab035400a40d187e60392060c163002902ce2438481004a13fa058c1691812059a04bc265001a09aa044c47108de329a035c4dd087d019e2af81090d5900ee123824b04621e32012c015004a00ec6758c1e8077005401d841f004a019c6798c4c80cf0b8409f803b0b7e169400a80b107621b34170802500ce01ac07489b5068226da035c0e9137900ee05880250186032400a800d011202cc01d84590c720c0c271403b81120094059882d002a02c441582e10762019c0688cfb027e00340e880f1086a1704060804f029601ac06f809700760b240e281a5191238243f3832516822c3c0d18af4818303bc04440b3802a04fc6954089802a33ac00a80b1004a20ac17083b100ce034467d813f001a07442e085bf08ee10cc04480b3028a03040e281e11c1200ec0d287e7064a2d0458781af15b1030601280b1027e0b842e0800d012d02ce027805101ce0302044c0b3002a02c41d886cd004a04fc17085bf00ce183c2d3808881670054012813f08ee11640be408981d203f2033c01d0159009603380b3002a0b840878459022200940b880888223056408f86cc821f04fc00a847700cf036c059801501620ec409f800d05c211bc2e085bf09c213b40218067087e308c1f383c901c2054407fc06d0d99036e67580148167005406d8d00804b003401280b306f1036e09f801501620b841d8813301b603fc22a85a7043e0cd465e809b008f33cc02340ff827e005406d847681e3189400a40eb82a6011a06dc13f05c23562033c38306d2019c06740d1802a02c41d8813f001a0b845af805d17ce0b2427d80c101a201f46728be705f205243668d5908ee115408d808101d6002c19a8d9c81a30b84058801516be00345f382c9018233540a481ef019e0c4c18f40c1801a032419081ee817b2a6c5688a5480b3001c00580588167003403e8bf9062502c600a82e1027e02c46ac847a81630054278847f0d9a080c68088470162169423d40b1801a0c9c0588c5d183e19ea058c12301de06b2056c64f02da0caa053cbfd1509028e25381f281330344572893b06922ce2045c11306590216667801480f701ec29d853314b101ee5308537156901e620f801119ca0ac44138b5f1a4a338c0068d970af213340fc402b81f60a9409d401388aa3482008c0150886004c20f8011005613242d085a7190a16fc2a98d51021e11ca029c3330912121c029406f864e02c4096402b8026004403880150886107c66b87bd013600ac64285790b3a0c9c10f814515022e4a015c01508f635c42038b92802300ac00a84430026107c67d857119ae11ec03785690b6212fc00885570451004600a801300de34bc67d8011104e1574131802b002a110c2e082c3057e004c20f806f0ad2335c2b885b1097e34bc27480110446027c61680f1111d01be00a8013083e110c23b843508f6004426584c90aa6110c037407187220052037cc850b8215dc1618594808324ac1ee88e8802700ac00a8443002601c45af85a9008233ec6c0859d0b4e05241728cd700b6046c037857f043d01c6009802b056501be36680ef00de01c408888e306ae236a038c9ed11c20d6c4ee406f810a1b340a1804900de01ec4b688d111e209e40b0406f82520f344754053866a00240058e12808f02043664013808e00541d78443002601bc029883b01de1b34020805b00da2fb45ec406f8056005422180110aa613242ac85c1057e029a029c04103b9004e02980ef0056005422c815b008e0ebc36680410886335c23b801300da218c43282bf0b8216fc273824280db249c1ca813c8027004c11b817280a700ac00a86cd0082110c66b87bd023603bc02d81a70279011e03886cd008200ac00a805b008e0524037805300da079c060406d81de1b340f5814300920dba029c041002a011c67d8071010a066c03780ef00f202cc22181470292016c3668011099216942cf85551aa216fc13982c303be089c03681e700a501e600a801101163212038c01109e607d42ad406f802a00440384047802a110c008804708f201bc038c327016232046424047808e00ac00a82030236010402d844308f203bc03786cd00c3109c49381c907420302023c0150336080c0208cfb104e2d7c68885a500b606fc62e89c2808300541da847b0056005422180411ab20b7c1594041805600541da820301b633ec22180110082170445285bf02661b342d2856304b23444077811b00e220d460f8918808300ac00a83b50406036c67d80110082156c2b184f3016216dc12c86cd0b5a318c688891901de046c14e80708083005416084c90b4a167c6428d510ae610cc06a403f854e1e6a015c18109de139c4278015088600ac0208d2f008e018426485a50b5635442df8271057e0a5c14c803f026d01860c0801509e6011c0588041076a34bc101802b039a010400a8d2f01de0182038c1a900e2049c25640618082060400a83b50022158c12c84ef09ce213c221804700c2) (ReplayFast.packedGroup 6 0x1be037801483f3193400a4089811200520fbccff002903c607880148323064400a401380260052057c0af00290236046801482ff05fc00a4199833200520facce9002907be7088014816f02dc00a41eb98aa00520f4cdf1002906c60d8801480cb019400a41e79b1a00520f0c81b0029077e706801483bb13ac00a41db96be00520ebc4f10029074640c8014839f335c00a41cd88aa00520e5c46f0029072620d80148383106400a41bd88ae00520ddc459002905f61d88014827711e400a413788ee0052082c473002902a62388014811f110400a405f826e1fba016c015190e0394028813b005a29940dd8a68805b005409d8c8701ca0144006817d151200b454a8129067a29e2016c015001a0ed430a80c9005a31e4659402d802a261c4d0805f151200b40068a57015203f40828179154e080404785e90c96075c55281af816622da0bec0150276321c028800d02fa294c0de80fd004a32440d78a30837b294c63c81bd151505f6006817d067e2904082413b98b200345f8813b185106ee1a5833f14c631dc53541b7898a357c49b4135802a34c400a8441095e04d20d2c2a90d4100fe01f86cc82db05b40d286a4836b12e401ec337001a00dc01e416f82de28ac0da89f082df24540dd816e836b06740da891e8367003453041a997ae0366006801d01b1069e19e88ec834b0e7c0b686ac81b3008c06c41a3801a030c1f8418f91f616ac481418996360d045884187876a0052052c00d00b901ae052806a81f32dbc07c897882c314ec0b0403f855200fa0c0cb01125a0d3c58240bf817e0924356417d869a0d2c19f88f914b231e45284171802a05c42a68179895e133465882a3013505c66348a7d155e0d04546413b981a1204428411f82e2047c09d834b16ad05c65b18b9f06822df20b6c3ab07421fea06ac0d514ed058e2928ba9171a0cfc5ba41618a4a2b020abcb1116360cfc5944153974a2e2419f8b7082a32c3458b833f1649037e58c8b0f067e2c9a06ac90106862a1a04dcdf1016e221a03ac8fd069229d2015c72101ee1f42006c07505b2004406a82e901b600ac04d800d002a089463082dd0bee0a9430e87c10e8e1e8406f881b0f8d035606d802b01aa1c3a03ac02b00ea036c3f6413d954a241c1b18359069a2abc53e8dfd151904e647e83531209048e471834711b904464dc89bd06c22352085c11102160d541a9894282232cec49f835b1695042e49d8361167d03e61a18b86819b289c1aa8a20818b0c9453b402b8022031401580cd0806026c07480f9191e180c2f9804d0271033604d80e90056031417b80cd05422fd46838ace819b00ac06282f7013603e4228840903b503161eb80150886026c01580f90246035406680c51036046c07780e9135a12ac67e40c5818a01d43f840cd818a01d43f8809b024601d400a881b007d0316015827d013502b61a18a22805702b406a809b001a005416c8c6b005617dc30e87c10dee1c1c06f881b0e25026e00a809b083e1b3204dc0151a36026a056c0d500ea1c7a04dc0150d9a026c0a48151033603341da80c50216044403a8097002a20ac0568c5d00de087a056c30102a6087c195813d0159054e25e8c71197a196a088c003066a087c01382af0221054600a847b002a01d41da80c500fe025c180881b055e32c41068223031e133424b8a4e829f2834479819f1425052e1a9835b12c905260e186cc828f2d945ac834d1299026e00a86cd083e0054675809a81bb051c06e834b069e25a206ec95b06c62df204dc01500de005436680dd033603341da809b0886087c2d3820f099a02cc2dd414792e22e7c1a68b82828b243c542834315250296052843e81bb036c06e86cc827b0b0c5ed822281bb005420f80d509e203340ab80dd022104ee08f8b6a81ab005422c80d5010a01d404b4137873e1f9a099c903069623fa07dc90501f6240a096ca8515420cf4549412989b6290406c4113822604a453d833d151504a61a9834714e9047e1ab833f170502e602d80b882272a1c53b8341152d030600880c082131ef42078902807f00fc36640fb86ae23f2069c8cd119e0cfc46840c1848e0302041c0e5002e223a031c0630105032e54b835b14ed031e123823d0eb1030612587ee81070dfc1b4408180060cb203ccc1f1c06035a03ac01500ea089430c814919d632fc03c879f0e1a1f0c3de8503031101e600a8b5f197e33ac30c826116ce166c3ee88070b96200203ac2610f82005430c82550efe04240608255002a01d403c808107621dda040cb5f0af232fc67582df088613c423d8199023608246ac859b17ca1e4c3c080d30d9901e600a8255001a031c065847b08860b7c5af8827197e35642d284a5071e03ec48c4075802a0984006836b073e01d403c80c70196080c26d88271b2e22dc19981be80f3030400a826104aa00340878d9708860b7c5af857719d632fc03c80830b2e03bc366811b132a03340408d5900d9043e41380148213095400687388203103c1d940fb906a333442f81be81cb0ac407240e793822aa2072c10918ae053c00a847b01f6042460f801d01ca00540a2814f108a185407383bb18e61ef408783871416115c0808113023e025c051411f803a071411182bf03ed044e1578bdc8203061c08040e78212039c520410f81ca00540a78b3d0775042608480fb028a)))) (q (q (ReplayFast.packedGroup 6 0x1ac528406f8012044c00680150179013e004800d004a070403c8113026a013c05e40698fde00240068025038201e40e186cd00d21fec0358021025a044c2d58dac8043002404781eb01b2340c010832c80d70094004800d06460cf409681131b5e16ac532406982ca2002027c009001a00940e08079011e07ac0c6812c804301a40068bdb00421f02021c34f068e237a01ec00903ad0096004819a804301ac037804e8013061c01280150012061c0be81af0049007e010886c801300940be8009064e03c4006801f007a010c0428b35161a16ac02e8a6d1b29021602180f1001a02142908a5c810b06cc021c0f102c203c455b852f157500f606f803d008614bc0a9404397162dcc19f8ba6807b14ec0b1401f804a007c0068c590ca2033a012c0f1001a00f4012804301ba01ae042806f1655010e012803d02fa002419380f1001a010c042806b010e25c45b58343170502160378bad0a5e2eaa035c17d00120c9c01280f1001a01ec0b84043807a003452c4025801a002401280f104a62ad401ec17d00120c9c0788187001a010c27080b3004a029c01e81890a560212012c17d004a34e2021c0f1001a01ac04a817101ba06dc2a08042812b03c400685330a6e03740c4406b81e2003403780f1001a013e0278bb10a562cd2027c5410a4e2cca004c00d01e2061c0048bdb00d601bc027848102fa0254053809b1561029e2a08527166635c4587835b068224e46068b18813714bc5978b2b0b8e35c458583250ff902560358ab5001a03c40c3800917b601ac0378481012a14ac59a8d71007a062204ac00d01e2061c0048bdb00d601bc2408bb11ae200f4042cb7506822e32037c06f010a147c29b8b36810b01bc5d78525166101be290853b0a662cb2035c49500d3125c0dc405981de01b2027c18700122f6c241848501e2007c0be800d00d201646b88329009e001c04280c880b30a8c034818700122f6c02c4069890200f2004c4830902061c0de80090136175415f813f01e50166078800d04a6029a027cc09148201bc0584009801202a406e804e801300340c3888700b202540be80091822026c0058309037a121400f8069009e033c62582cd05860b44035808587ca0f22034cbf118e20864168821080b3319c00f800d02f6061c4438309010a120c242817d009e026c0f085a30386192405b80c300b20da4034819680b3121400f800d02f6319c02781870136168c44380850386192405b81c1015206f421f8059079102de0e186cd0382007c0be800d019e01b45ea8088809f013c0c38887016e0a8c07e404f830e221c04281bd003e05f40068c091482304c1948005000630440bd8c6701b610fc04d80a9009e192407540db82fa0ca4003848501b60f22078c1870f81037600f81b4809f007c0be800d009e07241938329090a120c00383c9019100f600f803c8193072c054800500060da40bd843e808f0d0c0c7401f8192064400f81cd0396011c6be8d9c804314bc0104047803e072c0c880c900c5007e0c880c9003e02a46ce804700c703ec06e835b06c629e2023c609193a062c023401f803e018c24380f101f2070419940f9803e018c2438483019206440c384cd17b1010e0218b8716b60d6c4af402182a2051c19f8178803f073c07c8021032203240c38d7d1b3a007c65183e6803f03e40c880c91afa36740e18191019203e46be8d9d00421b342d5806d003e03b207cc02108760644064813717b20fa403e40878a7614dc07c407d86660cd4244800b0791010e0ab8341069e254a010c43f0086138409b800d087e010c0c3808700fa0084441886f10d614ec0ea40878346003421f82c505a2057c0be8087030a07c20d1c00d087e0b14168815f02fa021c0f8815d093632940e1843f032203240498bd8832305f426d415792f20d0c5b7414d93f627e419e89f6822b277c1b088da821b2abc54c83471519024e08a86cc803320b40e9801906060434049414b91de23ac1a988f2826725d40a5894e81bb03ec551835914f5035e0998363069e2a2202bc00d1836124c06b4033829a00340cd83bb011e015c25a84af0962121c2408489012e09b40c881b10f7a282c01981571b3900ce06e80e5177a00cc0ec885882f30d0c4b5415183462dfa02bc179029a075c15884b5095e003441e81f9179611fc0a840338066048402b417982f236720d1c14706b225720bcc14d056205e45278195994205620bcc00d003a03944478ca1149d055e0e28c6f096a12bc6b88bd7094e001400182051101054600682671a520bec5e8414d8ab2066a08fc1cd011e04da083c08f03e90376002800900ad0246047815f179d0236006826c80df03741b285370a4a2e141a68972809f00b4037821e805b066c02780e5005a363c0c381cd01221fba027c0e5020e013c028c497054616ba027c00d009e00b40e6833502fa01440838c77030e00540d780df01ca363c30a84cd096a003410e8025011a08fc119873681bf037c0a8852102ad041e072802d00a218540c3817d037a041c0598bf3023e05340ca8897001a18d20a6c18702fa02cc00681a30602135c6fa84fe823f039424e814c820f0394016805102fa013c0e68335001a047c083832b0946053208fc02d02fa013c0e683351482047c29d8537170e2e8c19f8b6e802b05e400a409b813600520a6c14d0029) (q (ReplayFast.packedGroup 6 0x2b40958127084e237419e88da8033001400c81bf17da03240118148803300140e08c1f0225003600281c103861b3400c803100520034054802f183e008e085812b02722402006c0190382307c00681cb006200a400c81c30d9a0704029887102562052006c019038212f4006802b006200a40e0801918ba070c3668005004600dc0ad81bb00a500de085812b0536064c01b839f064a251a01bc12f0fc203dc398400d816600ac0188029038200640e186cd000a12f462e829b032600e401b800d0cf500e63de83ef07420312018cbed003100be0e0801918ba167c14d86231836070c3668043015233cc02b8060805307040148d7d003100ae03d80188053006400281c1004603240e580a910aa014a011c0190382307a00cc023003200140a6802903861b340e0802b0f7a167c0028027007100ae01580230032070c36681c1008e00c40f78303133600bc5324031838200a42cf85a50032070c3668031064a064a023c0470052070c2cf804300020f7c01f8a64808f00a42cf85a5003200c201cc03907be2ce409389d880732d0c09389e08057008c05780290b3e169400c81c30d9a010c015803104e900ae014859f0b4a00640e186cd008607040158031822e07da014c023000a044a011c00900220eea00cc0270046070c00286cd003200845ec85a501ba04c448583d111f9008e002801900422f642018a63008e2992010c009010d00660e1802300b6008c0e08021105a06ec00c402183861b34002802101d200a2017c33d14cd00a64e989cf067a2742010c00d005229540028043038626e4010812c8053001402181c3014e04b418780f5136e0cf44da4027838603ba011c00500ea001406a4021861e03d2002c02f0382070c0108d71010200140118029012a009a014c6cd148201b2013c0210152072c01781c106f610fc0148007079234542b585ac804702a40e588f7065a0ca4242837b00ed001601080a9039600bc0e08005060605d4011808506f60342011c0a90396302424c81fd06f610fc5cc83e6800b00840e580090382070c002806717ad00160e180210012072c0118deb1ae2016425380430382009c0188005000604746734031804202a40e081c3065a146419485ad06f60c5432e8c3b00720a3a013cbbf03ba08141138263007e0602011c01d0061008601181bb00d200840678c3a8043070c0e08023004e06ec010806500cf04740b98175060e332a032c1c3038200bc0118027037601a40108059094e010c1968d03065201940378bdb011622540bb820504d202e4033408b80aa00fc05e406f811e12140dd8381071a21e41f383c9060e343c0b94027804606ec013806981363022013c1bb060601a40ba40238386008402c806f00460074013809f0156050c4db88d5069226e2037c32d09f20ca2010c043001a03640458020805f00bc0e187850382056c08d8855109635ac438405d8f7a21540718874805f0b140ad81c10386017447b802e80bb0b1416582cf0532166c0fb4059838201ba021c1c1008601bc07080a5010e017402c80c30191038603d80428187010c052808700ba01640e181c10d9a076c2d2810b024e04ac061842701bf236c1a988e2818733cc19a40ad8186287c05688ee8187030c1a483551439010e02185a503b5010e052808700ba01640e186cd01de010a043c1c300b501760e1808700ba003402d4087838601640e0801100ba00340778087011e04ec0dd8cbf0235016616f805881bb26d44db834311a9016602c81c103860c6c66c82fd023501660e186cd0012016c02c40cd93d627a42a089c6816f23c4475835711e5010e05b8042817b02f40668b4506c22d22066c34f06922d2a05bc0b7084e04940988349142902de02180bd084e049c479834711d901a60e080b6808701a402189e7069227a205bc1c3019a02dc06e85a9037103760668c65094e2c82043c6cd02da021c48040b79a060e2c05b40d1887e317c06885ac808701a4021836113c5036e13681e5012d033e0f081c101b6066406740db819a023c19481c30239033e06780cd038604741cb40cf819a008c26d832d090a0f9c0e080db071a06ec06740db82b6033e0e1811a819b2fb408940c9829603341ad8361143d030e0d388ea817b24fc49e8347128502de47b80b3837604ea053c009001a2954529833d14a101d603a833d06aa23fa01bc037014d02c6531833d14c9029e004800d1836195c2b1409d838e026e047813a810f26e40988a6680f301e448380870135020605481cb1826009c1bd832d087e121404080e103920f2204dca8d069e2aba043c087012b16940dc4087954a241c1a680791519021605481cb06520c9c002848509060f9c6634081804e03b203cc0790102241c1ad8aae810335f40e6807b026e023c09e407b838235f203ccbf114fa01e453e84990102182203cc4a7013901be19a833309020202035c0a903960dec21f83e300f901a609188de80bf003461e404f86ba0d7c4bb40218042013c004800d004a070403c812d022616ac034806f00be01ac6d6406f8012362c53b4069804a002400681c100f20084089859f000216ac096804f011e04d40f580691536295453385c717010086004800d004204a2027c009001a00940e08079009e03640d48d0300f60432027c025038200240068079025a013c037854500be) (ReplayFast.packedGroup 5 0x5c00180230105001e005801300460394001800701f9004e0078011000601cc10f83850026023400b82e110ad004e001821f002e003c008816703e60074006c3d50d59002e00b800d0026002c63e8020801b004c0058bf10006006460f84bd197a1ef400680bb004e0f741ab836312a1004e00c8d7c8017002c6be81cd0055002e0168bf10016129c260806b0176004c25e8cbd0f7a009c1b18041034205ac48e401397e200b4260806b023d002e253802d17e2023c018800b197a2fb40094031897a0fac009c1cd0209002e05080030176004c00587bc805f00ec05f402b805620ba016c017141d00ae00181d08053005c00880290f7a041c01583bb14a900ae0088107002e05b2014c003080e295a011c1410045009e05d814f07ba25dc57f819f15cd008e001803d01ca349c0aa400f8006075c672800f005a03940088d25021e0b7c3ff831b05f634a442f847f107a06aa007c2b1004605fc0074023804600441588ce500a200cc2664023896605fc05a81028043000c031401d8146031a00cc08f039d005e0018024801f16c42d984bd032a087a006c0bb016e0d8c0a7400b86be013c1ae83dd11e5001e0128159003a223a002c19b0007004400180050b5216ac0a481b9004e001c074849f18560442003c005004e052400185ab0382001c0058c1f0359002e00580e901bd002e022835501d20452003c005000616ac0658149000a16a401380030b56001c02f87c101d20332003c133128e0f4446f4003800a16a40dc81c30382072c0548007000a307c006833500060ccc240832d00fa16ac1be800b087d003619a800300a6057c0ae809319e6003a003c0090386016c00285a90b562f646b881b8800b070c00280170012001c0f181c10386307c5f6833519e603fa005c87b10e60d041ad8875183e2052003c021003207046be8005000e2a3c53f83431211001e00b859f0042008c003801903d20034021800903fa070c366824d0016012429788f908fe09a2010c021002d008e0e080171afa002400281c300b60512003c00d002e07f4651859f0032070400680171afa16940e1800700460df40dc400b978a0002003c1c1002e00240e1843908760f9c1e48089000e002c02a80fe8047072c004808f087e02440ad82cb02ba0b4402e8bc919a2046200cc00d002e07f400a40178292003404781c1002e070c00c80b3023500660088019004612d4002800d116e0272011c0190b3e16940068023052e0b0466040238032169400682bf1981005e0068005002e06646ec40178032008c0e08d7d0b3e001402181c3002e2fbc14d803f0162299a011c1c1003235f400280270132))) (q (ReplayFast.packedGroup 4 0x1340018025001a0024005807f002a077c00081f9001e22dc25a8013003625ac4b7852f0a5a171c49a8961070a0e24069801d0202046c47b82ad114207b200ec6ab08fe2afa00dc4150d99004e20a896b178a25ba007c0790f7a103c4b5896f0a422f12006c0030012001c00580190d9a1ef4026840f01ae259a004c007000a002402d4007800e005c005800d159a129c00b8003001e004410f849b002a13340098169003e03043564013800600cc10f400d800e129c00380030022002c006801b0026087c24d8c07099a00cc10e4013802e000c009401b8016001c00b80030022005410f801380360394011888e801b005c0078011012e00bc0144007802e000c00880070026008c0068035096a0e64266849701cd00360098007002e003c008801d005200bc00681c5002e004400a821d04360c1c5e5401d8026001c001800b000a00740198182803b005c001808f003a079c5e5401d80220054007808d002e008c00180db01060812009c0130009003600b800f0022031c0064013800e002c0018d9d002201fc0018499099a12d400983fd0f7a282400e81ed04160cec1ee83d9033a284200ec3850b4e06e2009c003011e004c15781f503ce04845eb40138022126426684b5000600cc0b740078006002c003801300e60e1c10f4013800e) (q (ReplayFast.packedGroup 1 0x1c40008003000e0094006807f002a07a400486ad0cce1a840d286af04920bac16e4009800e1b340258003001200640844001811e073c00880070d9a) (ReplayFast.packedGroup 0 0x5c00880050776))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19725 : (runProg 6 (evenMask 217) (s19725,get4 s19725 0) p19725).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1.H1 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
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
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4437 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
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
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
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
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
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
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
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
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h20 h26 h39 h42 h62 h80 h84 h90 h100 h103 h106 h124 h126 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u45 (R u42 (R u14 Z2336 14) 42) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u17 := (R (R (R (R Z4437 u26 26) u39 39) u90 90) u103 103)
  have u81 := (R (R (R (R Z4438 u26 26) u39 39) u90 90) u103 103)
  have u33 := (R (R (R (R Z4439 u26 26) u39 39) u90 90) u103 103)
  have u97 := (R (R (R (R Z4440 u26 26) u39 39) u90 90) u103 103)
  have u36 := (R (R (R (R (R Z5609 u26 26) u39 39) u90 90) u100 100) u103 103)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s19725 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z5824 u39 39) u103 103),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1158,(R (R Z7303 u16 16) u80 80),Z1158,Z1158⟩,Z2241,Z3462⟩,⟨⟨Z289,(R (R Z6338 u16 16) u80 80),Z289,Z289⟩,⟨Z1389,(R (R Z7450 u16 16) u80 80),Z1389,Z1389⟩,(R u113 Z2506 113),Z4804⟩,⟨⟨Z542,(R (R Z6785 u16 16) u80 80),Z542,Z542⟩,⟨(R u93 Z1590 93),Z7634,(R u93 Z1590 93),(R u93 Z1590 93)⟩,Z2787,(R (R Z5227 u39 39) u103 103)⟩,⟨⟨(R (R (R Z931 u81 81) u84 84) u90 90),(R (R Z6917 u16 16) u80 80),(R (R (R Z931 u81 81) u84 84) u90 90),(R (R (R Z931 u81 81) u84 84) u90 90)⟩,⟨Z1957,(R Z7781 u128 128),Z1957,Z1957⟩,(R u124 Z3026 124),Z5523⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5994,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1199,Z7356,Z1199,Z1199⟩,(R (R Z2290 u100 100) u106 106),Z3619⟩,⟨⟨(R Z349 u103 103),Z6454,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1413,(R (R (R Z7467 u16 16) u80 80) u128 128),Z1413,Z1413⟩,(R u113 Z2555 113),(R (R Z4851 u39 39) u103 103)⟩,⟨⟨Z564,Z6807,Z564,Z564⟩,⟨(R (R Z1658 u80 80) u128 128),Z7663,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,Z2842,Z5262⟩,⟨⟨(R u20 Z993 20),(R (R Z7075 u16 16) u80 80),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R u36 Z2043 36),Z7819,(R u36 Z2043 36),(R u36 Z2043 36)⟩,(R u124 Z3087 124),(R (R Z5592 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z6138,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1215,(R (R Z7412 u16 16) u80 80),Z1215,Z1215⟩,(R u109 Z2357 109),Z3761⟩,⟨⟨Z385,Z6602,Z385,Z385⟩,⟨(R u93 Z1485 93),(R (R (R Z7485 u16 16) u80 80) u128 128),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u113 Z2617 113),Z4965⟩,⟨⟨Z593,Z6832,Z593,Z593⟩,⟨(R u36 Z1821 36),Z7693,(R u36 Z1821 36),(R u36 Z1821 36)⟩,Z2858,(R (R Z5432 u26 26) u90 90)⟩,⟨⟨(R u20 Z1009 20),(R (R Z7199 u16 16) u80 80),(R u20 Z1009 20),(R u20 Z1009 20)⟩,(R Z2082 u100 100),(R (R u126 (R Z3208 u125 125) 126) u128 128),(R (R (R (R Z5628 u26 26) u39 39) u90 90) u103 103)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z6266,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1247,(R (R (R Z7433 u16 16) u80 80) u128 128),Z1247,Z1247⟩,Z2435,Z3885⟩,⟨⟨(R u65 Z441 65),Z6757,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z7550,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,Z2734,Z5011⟩,⟨⟨(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),Z6856,(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46)⟩,⟨(R u36 Z1837 36),Z7748,(R u36 Z1837 36),(R u36 Z1837 36)⟩,(R Z2890 u128 128),(R (R Z5473 u39 39) u103 103)⟩,⟨⟨Z1128,Z7255,Z1128,Z1128⟩,Z2212,Z3327,Z5694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5856,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1171,Z7311,Z1171,Z1171⟩,(R u42 Z2246 42),Z3467⟩,⟨⟨(R Z299 u78 78),Z6358,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1395,(R (R Z7454 u16 16) u80 80),Z1395,Z1395⟩,(R u113 Z2512 113),(R (R Z4813 u26 26) u90 90)⟩,⟨⟨Z547,(R (R Z6789 u16 16) u80 80),Z547,Z547⟩,⟨(R u93 Z1594 93),Z7645,(R u93 Z1594 93),(R u93 Z1594 93)⟩,Z2818,(R (R Z5236 u26 26) u90 90)⟩,⟨⟨(R u20 Z941 20),(R (R Z6942 u16 16) u80 80),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1966,Z7787,Z1966,Z1966⟩,(R u124 Z3031 124),(R (R Z5534 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6014,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1203,(R (R Z7398 u16 16) u80 80),Z1203,Z1203⟩,(R (R u45 (R Z2312 u13 13) 45) u46 46),Z3708⟩,⟨⟨Z353,Z6482,Z353,Z353⟩,⟨(R u20 Z1430 20),(R (R Z7471 u16 16) u80 80),(R u20 Z1430 20),(R u20 Z1430 20)⟩,(R u49 Z2586 49),Z4875⟩,⟨⟨Z569,Z6813,Z569,Z569⟩,⟨(R (R (R Z1760 u97 97) u100 100) u106 106),(R Z7672 u128 128),(R (R (R Z1760 u97 97) u100 100) u106 106),(R (R (R Z1760 u97 97) u100 100) u106 106)⟩,Z2846,Z5279⟩,⟨⟨(R u20 Z997 20),(R Z7157 u128 128),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R u36 Z2048 36),(R Z7829 u128 128),(R u36 Z2048 36),(R u36 Z2048 36)⟩,(R u124 Z3094 124),(R (R (R (R Z5600 u26 26) u39 39) u90 90) u103 103)⟩⟩,⟨⟨⟨(R u36 Z159 36),Z6170,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R u20 Z1219 20),(R (R Z7417 u16 16) u80 80),(R u20 Z1219 20),(R u20 Z1219 20)⟩,(R u45 Z2383 45),Z3767⟩,⟨⟨Z392,Z6714,Z392,Z392⟩,⟨(R u93 Z1490 93),Z7490,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u124 Z2659 124),(R (R Z4980 u26 26) u90 90)⟩,⟨⟨Z601,Z6841,Z601,Z601⟩,⟨(R u36 Z1825 36),Z7699,(R u36 Z1825 36),(R u36 Z1825 36)⟩,Z2869,(R (R Z5438 u26 26) u90 90)⟩,⟨⟨(R u93 Z1077 93),Z7234,(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R (R Z2133 u97 97) u106 106),Z3234,(R (R Z5643 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z6286,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1251,(R (R Z7437 u16 16) u80 80),Z1251,Z1251⟩,(R (R Z2458 u16 16) u46 46),Z4747⟩,⟨⟨(R u42 (R u14 Z472 14) 42),Z6766,(R u42 (R u14 Z472 14) 42),(R u42 (R u14 Z472 14) 42)⟩,⟨(R u29 Z1556 29),Z7567,(R u29 Z1556 29),(R u29 Z1556 29)⟩,Z2764,(R (R Z5030 u39 39) u103 103)⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z6864,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R (R Z1920 u97 97) u103 103),(R Z7753 u128 128),(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,(R u113 Z2921 113),(R (R Z5482 u39 39) u103 103)⟩,⟨⟨Z1136,Z7266,Z1136,Z1136⟩,Z2220,Z3384,Z5721⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z5962,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1177,Z7323,Z1177,Z1177⟩,(R u42 (R u36 Z2253 36) 42),Z3536⟩,⟨⟨Z328,Z6402,Z328,Z328⟩,⟨Z1403,(R (R Z7459 u16 16) u80 80),Z1403,Z1403⟩,(R u49 Z2531 49),(R (R Z4826 u26 26) u90 90)⟩,⟨⟨Z555,Z6793,Z555,Z555⟩,⟨(R Z1627 u16 16),(R Z7651 u128 128),(R Z1627 u16 16),(R Z1627 u16 16)⟩,Z2831,(R (R Z5243 u26 26) u90 90)⟩,⟨⟨(R (R Z983 u81 81) u84 84),Z6971,(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨Z1971,(R Z7802 u128 128),Z1971,Z1971⟩,(R u124 Z3035 124),(R (R Z5551 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z6030,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u20 Z1207 20),(R (R Z7402 u16 16) u80 80),(R u20 Z1207 20),(R u20 Z1207 20)⟩,(R u109 Z2317 109),Z3719⟩,⟨⟨Z359,Z6534,Z359,Z359⟩,⟨(R u124 Z1458 124),(R (R Z7475 u16 16) u80 80),(R u124 Z1458 124),(R u124 Z1458 124)⟩,(R u113 Z2603 113),Z4900⟩,⟨⟨Z579,Z6820,Z579,Z579⟩,⟨(R (R Z1791 u33 33) u39 39),(R Z7677 u128 128),(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,Z2850,Z5299⟩,⟨⟨(R u20 Z1001 20),Z7182,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z2071,(R Z7845 u128 128),Z2071,Z2071⟩,(R (R u124 Z3103 124) u128 128),(R (R Z5607 u26 26) u90 90)⟩⟩,⟨⟨⟨Z178,Z6206,Z178,Z178⟩,⟨Z1230,(R (R Z7424 u16 16) u80 80),Z1230,Z1230⟩,(R u45 Z2395 45),Z3852⟩,⟨⟨(R Z401 u80 80),Z6724,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u93 Z1496 93),Z7501,(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u49 Z2682 49),(R (R Z4987 u26 26) u90 90)⟩,⟨⟨(R Z612 u80 80),Z6846,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u36 Z1829 36),Z7733,(R u36 Z1829 36),(R u36 Z1829 36)⟩,Z2876,(R (R Z5446 u39 39) u103 103)⟩,⟨⟨Z1095,Z7239,Z1095,Z1095⟩,(R u42 Z2156 42),(R (R Z3259 u125 125) u128 128),Z5657⟩⟩,⟨⟨⟨(R u14 Z262 14),(R (R Z6306 u16 16) u80 80),(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R u93 Z1293 93),(R (R Z7442 u16 16) u80 80),(R u93 Z1293 93),(R u93 Z1293 93)⟩,Z2472,Z4772⟩,⟨⟨(R (R (R Z510 u78 78) u90 90) u106 106),Z6772,(R (R (R Z510 u78 78) u90 90) u106 106),(R (R (R Z510 u78 78) u90 90) u106 106)⟩,⟨(R u29 Z1566 29),Z7582,(R u29 Z1566 29),(R u29 Z1566 29)⟩,Z2773,Z5046⟩,⟨⟨(R Z771 u80 80),Z6869,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1936,Z7759,Z1936,Z1936⟩,(R u113 Z2934 113),Z5498⟩,⟨⟨Z1143,Z7276,Z1143,Z1143⟩,Z2229,Z3433,(R (R Z5731 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z5978,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1195,Z7346,Z1195,Z1195⟩,(R u124 Z2274 124),Z3613⟩,⟨⟨Z340,Z6422,Z340,Z340⟩,⟨Z1409,(R (R Z7463 u16 16) u80 80),Z1409,Z1409⟩,(R u113 Z2551 113),(R (R Z4834 u26 26) u90 90)⟩,⟨⟨Z560,Z6800,Z560,Z560⟩,⟨(R Z1654 u128 128),Z7656,(R Z1654 u128 128),(R Z1654 u128 128)⟩,(R Z2837 u103 103),(R (R Z5250 u39 39) u103 103)⟩,⟨⟨(R Z988 u81 81),(R Z7015 u128 128),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1976,Z7808,Z1976,Z1976⟩,(R u124 Z3080 124),(R (R Z5565 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z6106,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1211,(R (R Z7407 u16 16) u80 80),Z1211,Z1211⟩,(R u109 Z2322 109),Z3756⟩,⟨⟨Z369,Z6574,Z369,Z369⟩,⟨(R u29 Z1474 29),(R (R Z7481 u16 16) u80 80),(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u113 Z2613 113),(R (R Z4953 u26 26) u90 90)⟩,⟨⟨(R Z587 u16 16),Z6825,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R (R Z1815 u97 97) u100 100),Z7688,(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,Z2854,(R (R Z5423 u39 39) u103 103)⟩,⟨⟨(R u20 Z1005 20),(R (R Z7194 u16 16) u80 80),(R u20 Z1005 20),(R u20 Z1005 20)⟩,(R (R Z2078 u100 100) u103 103),(R u126 Z3203 126),(R (R Z5621 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),Z6242,(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨Z1237,(R (R Z7428 u16 16) u80 80),Z1237,Z1237⟩,(R u109 Z2412 109),Z3880⟩,⟨⟨(R Z405 u80 80),Z6753,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z7527,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,(R u113 Z2719 113),Z4998⟩,⟨⟨(R Z617 u80 80),Z6850,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u36 Z1833 36),Z7737,(R u36 Z1833 36),(R u36 Z1833 36)⟩,Z2885,(R (R Z5456 u39 39) u103 103)⟩,⟨⟨Z1114,Z7248,Z1114,Z1114⟩,Z2197,Z3272,Z5679⟩⟩,⟨⟨⟨Z276,(R (R Z6322 u16 16) u80 80),Z276,Z276⟩,⟨Z1380,(R (R Z7446 u16 16) u80 80),Z1380,Z1380⟩,(R (R Z2485 u80 80) u128 128),Z4783⟩,⟨⟨Z519,(R (R Z6781 u16 16) u80 80),Z519,Z519⟩,⟨(R u93 Z1580 93),Z7612,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u126 Z2777 126),Z5211⟩,⟨⟨Z776,(R Z6873 u128 128),Z776,Z776⟩,⟨(R Z1948 u46 46),Z7770,(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u126 (R u124 Z2983 124) 126),(R (R (R (R Z5513 u26 26) u39 39) u90 90) u103 103)⟩,⟨⟨Z1147,(R (R Z7298 u16 16) u80 80),Z1147,Z1147⟩,Z2237,Z3454,(R (R Z5790 u39 39) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5827 u39 39) u103 103),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1167,(R (R Z7305 u16 16) u80 80),Z1167,Z1167⟩,Z2242,Z3463⟩,⟨⟨(R Z294 u78 78),(R (R (R Z6346 u16 16) u80 80) u128 128),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1391,(R (R Z7451 u16 16) u80 80),Z1391,Z1391⟩,(R u113 Z2507 113),(R (R Z4805 u39 39) u103 103)⟩,⟨⟨Z543,(R (R Z6786 u16 16) u80 80),Z543,Z543⟩,⟨(R u93 Z1591 93),Z7635,(R u93 Z1591 93),(R u93 Z1591 93)⟩,Z2796,Z5229⟩,⟨⟨(R (R Z932 u81 81) u84 84),(R (R Z6934 u16 16) u80 80),(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨Z1960,Z7782,Z1960,Z1960⟩,(R u124 Z3028 124),(R (R Z5524 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5998,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1200,Z7362,Z1200,Z1200⟩,(R u45 Z2302 45),Z3620⟩,⟨⟨(R Z350 u103 103),Z6458,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u20 Z1418 20),(R (R Z7468 u16 16) u80 80),(R u20 Z1418 20),(R u20 Z1418 20)⟩,(R u113 Z2556 113),Z4855⟩,⟨⟨Z565,Z6810,Z565,Z565⟩,⟨Z1712,Z7667,Z1712,Z1712⟩,Z2843,Z5264⟩,⟨⟨(R u20 Z994 20),(R (R Z7078 u16 16) u80 80),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z2044,(R Z7822 u128 128),Z2044,Z2044⟩,(R u124 Z3088 124),(R (R Z5594 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z6142,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1216,(R (R Z7413 u16 16) u80 80),Z1216,Z1216⟩,(R u126 (R u109 Z2358 109) 126),Z3762⟩,⟨⟨Z386,Z6606,Z386,Z386⟩,⟨(R u93 Z1486 93),(R (R Z7486 u16 16) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,Z2626,(R (R Z4966 u26 26) u90 90)⟩,⟨⟨Z594,Z6833,Z594,Z594⟩,⟨(R u36 Z1822 36),Z7695,(R u36 Z1822 36),(R u36 Z1822 36)⟩,Z2859,(R (R Z5434 u26 26) u90 90)⟩,⟨⟨(R u29 Z1044 29),(R (R Z7200 u16 16) u80 80),(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R u45 (R u42 Z2084 42) 45),(R u126 (R Z3209 u125 125) 126),(R (R (R (R Z5631 u26 26) u39 39) u90 90) u103 103)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z6270,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1248 u84 84),(R (R Z7434 u16 16) u80 80),(R Z1248 u84 84),(R Z1248 u84 84)⟩,Z2452,Z3886⟩,⟨⟨(R u65 Z446 65),Z6758,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1553,(R Z7551 u128 128),Z1553,Z1553⟩,Z2750,(R (R Z5021 u39 39) u103 103)⟩,⟨⟨(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46),Z6857,(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46)⟩,⟨(R u36 Z1838 36),Z7749,(R u36 Z1838 36),(R u36 Z1838 36)⟩,(R Z2891 u128 128),Z5475⟩,⟨⟨Z1132,Z7257,Z1132,Z1132⟩,Z2217,Z3333,Z5697⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5859,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1172,Z7313,Z1172,Z1172⟩,(R u36 Z2247 36),Z3495⟩,⟨⟨Z300,Z6362,Z300,Z300⟩,⟨Z1396,(R (R Z7455 u16 16) u80 80),Z1396,Z1396⟩,(R u113 Z2515 113),Z4815⟩,⟨⟨Z548,(R (R Z6790 u16 16) u80 80),Z548,Z548⟩,⟨(R u93 Z1595 93),Z7646,(R u93 Z1595 93),(R u93 Z1595 93)⟩,Z2820,(R (R Z5238 u26 26) u90 90)⟩,⟨⟨(R Z962 u17 17),(R (R Z6944 u16 16) u80 80),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨Z1967,(R Z7790 u128 128),Z1967,Z1967⟩,(R u124 Z3032 124),Z5536⟩⟩,⟨⟨⟨Z87,Z6018,Z87,Z87⟩,⟨Z1204,(R (R Z7399 u16 16) u80 80),Z1204,Z1204⟩,(R u109 Z2313 109),Z3710⟩,⟨⟨Z354,Z6486,Z354,Z354⟩,⟨Z1445,(R (R Z7472 u16 16) u80 80),Z1445,Z1445⟩,(R u49 Z2587 49),(R (R Z4877 u39 39) u103 103)⟩,⟨⟨Z573,Z6816,Z573,Z573⟩,⟨(R (R Z1761 u97 97) u100 100),Z7673,(R (R Z1761 u97 97) u100 100),(R (R Z1761 u97 97) u100 100)⟩,Z2847,(R (R Z5286 u39 39) u103 103)⟩,⟨⟨(R u20 Z998 20),(R (R Z7173 u16 16) u80 80),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R u36 Z2049 36),Z7833,(R u36 Z2049 36),(R u36 Z2049 36)⟩,(R u124 Z3098 124),(R (R Z5602 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u36 (R u20 Z160 20) 36),(R (R Z6174 u16 16) u80 80),(R u36 (R u20 Z160 20) 36),(R u36 (R u20 Z160 20) 36)⟩,⟨(R u20 Z1220 20),(R (R Z7419 u16 16) u80 80),(R u20 Z1220 20),(R u20 Z1220 20)⟩,(R u45 Z2385 45),Z3811⟩,⟨⟨Z395,(R (R Z6716 u16 16) u80 80),Z395,Z395⟩,⟨(R u93 Z1491 93),Z7494,(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u124 Z2665 124),(R (R Z4982 u26 26) u90 90)⟩,⟨⟨Z605,Z6842,Z605,Z605⟩,⟨(R u36 Z1826 36),Z7706,(R u36 Z1826 36),(R u36 Z1826 36)⟩,Z2870,(R (R Z5439 u26 26) u90 90)⟩,⟨⟨(R u93 Z1082 93),Z7236,(R u93 Z1082 93),(R u93 Z1082 93)⟩,(R u42 Z2150 42),Z3235,(R (R Z5649 u26 26) u90 90)⟩⟩,⟨⟨⟨Z244,(R (R Z6294 u16 16) u80 80),Z244,Z244⟩,⟨(R Z1252 u84 84),(R (R Z7438 u16 16) u80 80),(R Z1252 u84 84),(R Z1252 u84 84)⟩,(R (R Z2459 u16 16) u46 46),Z4769⟩,⟨⟨(R (R Z506 u78 78) u90 90),Z6769,(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨(R u29 Z1557 29),Z7572,(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u126 Z2768 126),(R (R Z5032 u39 39) u103 103)⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z6865,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨Z1924,Z7754,Z1924,Z1924⟩,(R u113 Z2927 113),(R (R Z5484 u39 39) u103 103)⟩,⟨⟨Z1137,(R Z7271 u128 128),Z1137,Z1137⟩,Z2223,Z3393,Z5724⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z5966,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1180,Z7326,Z1180,Z1180⟩,(R u42 Z2255 42),Z3540⟩,⟨⟨Z331,Z6406,Z331,Z331⟩,⟨Z1406,(R (R (R Z7460 u16 16) u80 80) u128 128),Z1406,Z1406⟩,(R u49 Z2532 49),(R (R Z4827 u26 26) u90 90)⟩,⟨⟨Z556,Z6794,Z556,Z556⟩,⟨(R Z1629 u16 16),Z7653,(R Z1629 u16 16),(R Z1629 u16 16)⟩,(R Z2834 u103 103),(R (R Z5246 u26 26) u90 90)⟩,⟨⟨(R (R Z984 u81 81) u84 84),Z6996,(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨Z1972,Z7803,Z1972,Z1972⟩,Z3041,Z5553⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z6042 u16 16) u80 80),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u20 Z1208 20),(R (R Z7403 u16 16) u80 80),(R u20 Z1208 20),(R u20 Z1208 20)⟩,(R u109 Z2318 109),Z3733⟩,⟨⟨Z360,Z6542,Z360,Z360⟩,⟨(R (R Z1460 u84 84) u90 90),(R (R Z7477 u16 16) u80 80),(R (R Z1460 u84 84) u90 90),(R (R Z1460 u84 84) u90 90)⟩,(R u113 Z2604 113),(R (R Z4924 u26 26) u90 90)⟩,⟨⟨Z580,Z6821,Z580,Z580⟩,⟨(R (R (R Z1812 u97 97) u100 100) u103 103),Z7678,(R (R (R Z1812 u97 97) u100 100) u103 103),(R (R (R Z1812 u97 97) u100 100) u103 103)⟩,Z2851,Z5302⟩,⟨⟨(R u20 Z1002 20),(R (R Z7191 u16 16) u80 80),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z2072,(R Z7847 u128 128),Z2072,Z2072⟩,(R (R u124 Z3104 124) u128 128),(R (R (R (R Z5617 u26 26) u39 39) u90 90) u103 103)⟩⟩,⟨⟨⟨(R Z188 u84 84),Z6210,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1231,(R (R Z7425 u16 16) u80 80),Z1231,Z1231⟩,(R u45 Z2398 45),Z3861⟩,⟨⟨Z402,(R (R Z6733 u16 16) u80 80),Z402,Z402⟩,⟨(R (R u93 Z1499 93) u125 125),Z7506,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,(R u113 Z2708 113),(R (R Z4990 u26 26) u90 90)⟩,⟨⟨(R Z613 u80 80),(R Z6847 u128 128),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u36 Z1830 36),Z7734,(R u36 Z1830 36),(R u36 Z1830 36)⟩,Z2878,Z5450⟩,⟨⟨Z1107,Z7240,Z1107,Z1107⟩,(R (R u42 Z2158 42) u46 46),(R (R Z3260 u125 125) u128 128),Z5659⟩⟩,⟨⟨⟨Z263,(R (R Z6310 u16 16) u80 80),Z263,Z263⟩,⟨(R u93 Z1299 93),(R (R (R Z7443 u16 16) u80 80) u128 128),(R u93 Z1299 93),(R u93 Z1299 93)⟩,(R Z2482 u128 128),Z4773⟩,⟨⟨(R (R (R Z511 u78 78) u90 90) u106 106),Z6773,(R (R (R Z511 u78 78) u90 90) u106 106),(R (R (R Z511 u78 78) u90 90) u106 106)⟩,⟨(R u29 Z1567 29),Z7590,(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u126 Z2774 126),Z5047⟩,⟨⟨(R Z772 u80 80),Z6870,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1937,(R Z7762 u128 128),Z1937,Z1937⟩,(R Z2942 u125 125),Z5505⟩,⟨⟨Z1144,(R Z7277 u128 128),Z1144,Z1144⟩,Z2231,Z3434,Z5739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z5982,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1196,Z7351,Z1196,Z1196⟩,Z2275,Z3614⟩,⟨⟨Z343,Z6426,Z343,Z343⟩,⟨Z1410,(R (R Z7464 u16 16) u80 80),Z1410,Z1410⟩,(R u113 Z2552 113),(R (R Z4837 u26 26) u90 90)⟩,⟨⟨Z561,Z6801,Z561,Z561⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z7659 u128 128),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,(R Z2838 u103 103),Z5254⟩,⟨⟨(R u20 Z990 20),(R (R Z7069 u16 16) u80 80),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z2030,(R Z7811 u128 128),Z2030,Z2030⟩,(R u124 Z3081 124),(R (R Z5587 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z6110 u16 16) u80 80),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u20 Z1212 20),(R (R Z7409 u16 16) u80 80),(R u20 Z1212 20),(R u20 Z1212 20)⟩,(R u109 Z2324 109),Z3758⟩,⟨⟨Z372,Z6578,Z372,Z372⟩,⟨(R u29 Z1476 29),(R (R (R Z7482 u16 16) u80 80) u128 128),(R u29 Z1476 29),(R u29 Z1476 29)⟩,(R u113 Z2614 113),Z4955⟩,⟨⟨(R Z588 u16 16),Z6829,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R (R Z1817 u97 97) u103 103),Z7689,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,Z2855,Z5425⟩,⟨⟨(R u20 Z1006 20),(R (R Z7195 u16 16) u80 80),(R u20 Z1006 20),(R u20 Z1006 20)⟩,(R (R Z2079 u100 100) u103 103),(R (R u126 (R Z3205 u125 125) 126) u128 128),(R (R Z5624 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),Z6246,(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨Z1241,(R (R Z7429 u16 16) u80 80),Z1241,Z1241⟩,(R u109 Z2420 109),Z3881⟩,⟨⟨(R u1 Z408 1),Z6754,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z7532,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,(R u113 Z2720 113),(R (R Z5004 u39 39) u103 103)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z6851,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u36 Z1834 36),(R Z7740 u128 128),(R u36 Z1834 36),(R u36 Z1834 36)⟩,(R Z2887 u128 128),Z5458⟩,⟨⟨Z1119,Z7249,Z1119,Z1119⟩,Z2198,Z3273,(R (R Z5681 u39 39) u103 103)⟩⟩,⟨⟨⟨Z277,(R (R Z6326 u16 16) u80 80),Z277,Z277⟩,⟨Z1382,(R (R Z7447 u16 16) u80 80),Z1382,Z1382⟩,(R (R Z2486 u80 80) u128 128),Z4799⟩,⟨⟨Z522,(R (R Z6782 u16 16) u80 80),Z522,Z522⟩,⟨(R u93 Z1581 93),(R Z7617 u128 128),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u126 Z2778 126),(R (R Z5214 u39 39) u103 103)⟩,⟨⟨Z883,(R (R Z6886 u16 16) u80 80),Z883,Z883⟩,⟨Z1951,Z7776,Z1951,Z1951⟩,Z2999,(R (R Z5515 u26 26) u90 90)⟩,⟨⟨Z1148,(R (R Z7299 u16 16) u80 80),Z1148,Z1148⟩,Z2238,Z3455,(R (R Z5792 u39 39) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5828 u39 39) u103 103),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1169,(R (R (R Z7306 u16 16) u80 80) u128 128),Z1169,Z1169⟩,(R u42 Z2243 42),Z3464⟩,⟨⟨(R Z297 u78 78),Z6350,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1392,(R (R (R Z7452 u16 16) u80 80) u128 128),Z1392,Z1392⟩,(R u113 Z2508 113),Z4809⟩,⟨⟨Z544,(R (R Z6787 u16 16) u80 80),Z544,Z544⟩,⟨(R u93 Z1592 93),Z7637,(R u93 Z1592 93),(R u93 Z1592 93)⟩,Z2815,Z5234⟩,⟨⟨(R (R (R Z933 u81 81) u84 84) u90 90),(R (R Z6938 u16 16) u80 80),(R (R (R Z933 u81 81) u84 84) u90 90),(R (R (R Z933 u81 81) u84 84) u90 90)⟩,⟨Z1962,Z7783,Z1962,Z1962⟩,(R u124 Z3029 124),Z5526⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6002,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1201,Z7364,Z1201,Z1201⟩,(R u45 Z2303 45),Z3651⟩,⟨⟨(R Z351 u103 103),Z6470,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1419,(R (R Z7469 u16 16) u80 80),Z1419,Z1419⟩,(R u113 Z2557 113),(R (R Z4868 u39 39) u103 103)⟩,⟨⟨Z567,Z6811,Z567,Z567⟩,⟨(R u42 (R u36 Z1723 36) 42),Z7668,(R u42 (R u36 Z1723 36) 42),(R u42 (R u36 Z1723 36) 42)⟩,Z2844,Z5267⟩,⟨⟨(R u20 Z995 20),(R (R Z7080 u16 16) u80 80),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z2045,Z7823,Z2045,Z2045⟩,(R u124 Z3092 124),(R (R Z5597 u26 26) u90 90)⟩⟩,⟨⟨⟨Z141,Z6154,Z141,Z141⟩,⟨Z1217,(R (R Z7415 u16 16) u80 80),Z1217,Z1217⟩,(R u126 (R u109 Z2363 109) 126),Z3763⟩,⟨⟨Z389,Z6614,Z389,Z389⟩,⟨(R u93 Z1487 93),(R (R (R Z7488 u16 16) u80 80) u128 128),(R u93 Z1487 93),(R u93 Z1487 93)⟩,Z2628,(R (R Z4971 u39 39) u103 103)⟩,⟨⟨Z599,Z6839,Z599,Z599⟩,⟨(R u36 Z1823 36),Z7697,(R u36 Z1823 36),(R u36 Z1823 36)⟩,Z2860,(R (R (R (R Z5435 u26 26) u39 39) u90 90) u103 103)⟩,⟨⟨(R u93 Z1070 93),(R (R (R Z7201 u16 16) u80 80) u128 128),(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R u109 Z2121 109),Z3211,(R (R Z5639 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z6278,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1249 u84 84),(R (R Z7435 u16 16) u80 80),(R Z1249 u84 84),(R Z1249 u84 84)⟩,(R Z2456 u46 46),(R (R Z4738 u26 26) u90 90)⟩,⟨⟨(R u65 Z447 65),(R (R Z6764 u16 16) u80 80),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1554 29),Z7552,(R u29 Z1554 29),(R u29 Z1554 29)⟩,Z2757,Z5025⟩,⟨⟨(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),Z6860,(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46)⟩,⟨(R u109 Z1905 109),Z7750,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R Z2892 u128 128),Z5477⟩,⟨⟨Z1133,Z7258,Z1133,Z1133⟩,Z2218,Z3339,Z5704⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5954,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1173,Z7314,Z1173,Z1173⟩,Z2249,Z3500⟩,⟨⟨Z308,Z6374,Z308,Z308⟩,⟨Z1400,(R (R Z7456 u16 16) u80 80),Z1400,Z1400⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R (R Z4818 u39 39) u103 103)⟩,⟨⟨Z550,(R (R Z6791 u16 16) u80 80),Z550,Z550⟩,⟨Z1606,Z7647,Z1606,Z1606⟩,Z2822,(R (R (R (R Z5239 u26 26) u39 39) u90 90) u103 103)⟩,⟨⟨Z979,(R (R (R Z6945 u16 16) u80 80) u128 128),Z979,Z979⟩,⟨Z1968,(R Z7793 u128 128),Z1968,Z1968⟩,(R u124 Z3033 124),Z5538⟩⟩,⟨⟨⟨(R u1 Z101 1),Z6022,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1205,(R (R Z7400 u16 16) u80 80),Z1205,Z1205⟩,(R u109 Z2314 109),Z3716⟩,⟨⟨Z356,(R Z6490 u128 128),Z356,Z356⟩,⟨(R u124 Z1446 124),(R (R (R Z7473 u16 16) u80 80) u128 128),(R u124 Z1446 124),(R u124 Z1446 124)⟩,(R u49 Z2591 49),(R (R Z4879 u39 39) u103 103)⟩,⟨⟨Z574,Z6818,Z574,Z574⟩,⟨(R (R (R Z1762 u97 97) u100 100) u106 106),Z7674,(R (R (R Z1762 u97 97) u100 100) u106 106),(R (R (R Z1762 u97 97) u100 100) u106 106)⟩,Z2848,(R (R Z5288 u39 39) u103 103)⟩,⟨⟨(R u20 Z999 20),Z7177,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z2050,(R Z7836 u128 128),Z2050,Z2050⟩,(R (R u124 Z3100 124) u128 128),(R (R Z5603 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u36 (R u20 Z161 20) 36),Z6178,(R u36 (R u20 Z161 20) 36),(R u36 (R u20 Z161 20) 36)⟩,⟨Z1221,(R (R Z7421 u16 16) u80 80),Z1221,Z1221⟩,(R u45 Z2386 45),Z3816⟩,⟨⟨Z398,Z6721,Z398,Z398⟩,⟨(R u93 Z1493 93),Z7495,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R (R Z2677 u84 84) u100 100),(R (R (R (R Z4983 u26 26) u39 39) u90 90) u103 103)⟩,⟨⟨Z606,Z6844,Z606,Z606⟩,⟨(R u36 Z1827 36),Z7716,(R u36 Z1827 36),(R u36 Z1827 36)⟩,Z2872,(R (R Z5442 u26 26) u90 90)⟩,⟨⟨(R u93 Z1083 93),(R Z7237 u128 128),(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R u42 Z2151 42),Z3237,Z5654⟩⟩,⟨⟨⟨Z247,(R (R Z6298 u16 16) u80 80),Z247,Z247⟩,⟨(R Z1253 u84 84),(R (R Z7439 u16 16) u80 80),(R Z1253 u84 84),(R Z1253 u84 84)⟩,(R (R Z2461 u16 16) u46 46),Z4770⟩,⟨⟨(R (R Z507 u78 78) u106 106),Z6770,(R (R Z507 u78 78) u106 106),(R (R Z507 u78 78) u106 106)⟩,⟨(R u29 Z1564 29),Z7580,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u126 Z2769 126),(R (R Z5035 u39 39) u103 103)⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z6867,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨Z1925,Z7755,Z1925,Z1925⟩,(R u113 Z2928 113),(R (R Z5487 u39 39) u103 103)⟩,⟨⟨Z1140,Z7272,Z1140,Z1140⟩,Z2224,Z3395,(R (R Z5726 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R Z5970 u16 16) u80 80),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1181,Z7344,Z1181,Z1181⟩,(R u42 (R u36 Z2257 36) 42),Z3572⟩,⟨⟨Z332,Z6410,Z332,Z332⟩,⟨Z1407,(R (R Z7461 u16 16) u80 80),Z1407,Z1407⟩,(R u113 Z2549 113),(R (R Z4829 u26 26) u90 90)⟩,⟨⟨Z557,Z6795,Z557,Z557⟩,⟨(R Z1630 u16 16),Z7654,(R Z1630 u16 16),(R Z1630 u16 16)⟩,Z2835,Z5247⟩,⟨⟨(R (R Z985 u81 81) u84 84),Z7012,(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨Z1973,Z7804,Z1973,Z1973⟩,Z3045,(R (R Z5560 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z6070,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1209,(R (R Z7404 u16 16) u80 80),Z1209,Z1209⟩,(R u109 Z2319 109),Z3735⟩,⟨⟨Z365,Z6546,Z365,Z365⟩,⟨(R u29 Z1468 29),(R (R (R Z7478 u16 16) u80 80) u128 128),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u113 Z2605 113),(R (R Z4929 u39 39) u103 103)⟩,⟨⟨Z581,Z6822,Z581,Z581⟩,⟨(R (R (R Z1813 u97 97) u100 100) u103 103),(R Z7681 u128 128),(R (R (R Z1813 u97 97) u100 100) u103 103),(R (R (R Z1813 u97 97) u100 100) u103 103)⟩,Z2852,Z5309⟩,⟨⟨(R u20 Z1003 20),(R (R Z7192 u16 16) u80 80),(R u20 Z1003 20),(R u20 Z1003 20)⟩,Z2076,(R u45 (R u29 Z3121 29) 45),(R (R Z5619 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z189 u100 100),(R (R Z6234 u16 16) u80 80),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1235,(R (R Z7426 u16 16) u80 80),Z1235,Z1235⟩,(R u109 Z2409 109),Z3868⟩,⟨⟨(R Z403 u80 80),(R (R Z6749 u16 16) u80 80),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1500,Z7515,Z1500,Z1500⟩,(R u113 Z2713 113),(R (R Z4994 u39 39) u103 103)⟩,⟨⟨(R Z614 u80 80),Z6848,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u36 Z1831 36),Z7735,(R u36 Z1831 36),(R u36 Z1831 36)⟩,Z2879,Z5453⟩,⟨⟨Z1108,Z7242,Z1108,Z1108⟩,(R (R u42 Z2159 42) u46 46),(R (R Z3261 u125 125) u128 128),(R (R Z5672 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u14 Z267 14),(R (R Z6314 u16 16) u80 80),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R (R Z1304 u81 81) u90 90),(R (R Z7444 u16 16) u80 80),(R (R Z1304 u81 81) u90 90),(R (R Z1304 u81 81) u90 90)⟩,(R Z2483 u80 80),(R (R Z4776 u39 39) u103 103)⟩,⟨⟨Z512,(R (R Z6779 u16 16) u80 80),Z512,Z512⟩,⟨(R u29 Z1568 29),Z7593,(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u126 Z2775 126),Z5053⟩,⟨⟨(R Z773 u80 80),Z6871,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1943,(R Z7765 u128 128),Z1943,Z1943⟩,Z2946,(R (R Z5510 u26 26) u90 90)⟩,⟨⟨Z1145,(R (R Z7296 u16 16) u80 80),Z1145,Z1145⟩,Z2232,Z3451,Z5742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z5986,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1197,Z7353,Z1197,Z1197⟩,(R u124 Z2278 124),Z3615⟩,⟨⟨Z347,Z6434,Z347,Z347⟩,⟨Z1411,(R (R Z7465 u16 16) u80 80),Z1411,Z1411⟩,(R u113 Z2553 113),Z4838⟩,⟨⟨Z562,Z6804,Z562,Z562⟩,⟨(R (R Z1656 u80 80) u128 128),Z7661,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,(R Z2839 u103 103),Z5257⟩,⟨⟨(R u20 Z991 20),(R (R Z7070 u16 16) u80 80),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R u36 Z2041 36),(R Z7814 u128 128),(R u36 Z2041 36),(R u36 Z2041 36)⟩,(R u124 Z3082 124),(R (R Z5589 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z6118,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u20 Z1213 20),(R (R (R Z7410 u16 16) u80 80) u128 128),(R u20 Z1213 20),(R u20 Z1213 20)⟩,(R u109 Z2326 109),Z3759⟩,⟨⟨(R Z377 u16 16),Z6586,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u29 Z1477 29),(R (R Z7483 u16 16) u80 80),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u113 Z2615 113),(R (R Z4958 u39 39) u103 103)⟩,⟨⟨(R Z590 u16 16),Z6830,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u36 Z1819 36),Z7690,(R u36 Z1819 36),(R u36 Z1819 36)⟩,Z2856,Z5427⟩,⟨⟨(R u20 Z1007 20),(R (R Z7196 u16 16) u80 80),(R u20 Z1007 20),(R u20 Z1007 20)⟩,(R Z2080 u103 103),(R (R u126 (R Z3206 u125 125) 126) u128 128),(R (R (R (R Z5626 u26 26) u39 39) u90 90) u103 103)⟩⟩,⟨⟨⟨(R (R Z193 u84 84) u100 100),Z6254,(R (R Z193 u84 84) u100 100),(R (R Z193 u84 84) u100 100)⟩,⟨Z1242,(R (R Z7430 u16 16) u80 80),Z1242,Z1242⟩,(R u109 Z2421 109),Z3883⟩,⟨⟨(R u65 Z434 65),Z6755,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1528 93),Z7537,(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u113 Z2726 113),Z5006⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z6852,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u36 Z1835 36),Z7742,(R u36 Z1835 36),(R u36 Z1835 36)⟩,(R Z2888 u128 128),Z5460⟩,⟨⟨Z1122,Z7250,Z1122,Z1122⟩,Z2199,Z3274,(R (R Z5683 u39 39) u103 103)⟩⟩,⟨⟨⟨Z285,(R (R Z6330 u16 16) u80 80),Z285,Z285⟩,⟨Z1386,(R (R Z7448 u16 16) u80 80),Z1386,Z1386⟩,(R (R Z2487 u80 80) u128 128),(R (R Z4800 u26 26) u90 90)⟩,⟨⟨Z531,(R (R Z6783 u16 16) u80 80),Z531,Z531⟩,⟨(R u93 Z1582 93),Z7618,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u126 Z2780 126),Z5218⟩,⟨⟨(R (R Z908 u17 17) u26 26),(R (R Z6902 u16 16) u80 80),(R (R Z908 u17 17) u26 26),(R (R Z908 u17 17) u26 26)⟩,⟨Z1953,Z7777,Z1953,Z1953⟩,Z3018,(R (R Z5517 u26 26) u90 90)⟩,⟨⟨Z1154,(R (R Z7300 u16 16) u80 80),Z1154,Z1154⟩,Z2239,Z3458,(R (R Z5795 u39 39) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5834 u39 39) u103 103),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1170,Z7307,Z1170,Z1170⟩,(R u42 (R u36 Z2244 36) 42),Z3465⟩,⟨⟨(R Z298 u78 78),Z6354,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1394,(R (R Z7453 u16 16) u80 80),Z1394,Z1394⟩,(R u113 Z2511 113),Z4812⟩,⟨⟨Z545,(R (R Z6788 u16 16) u80 80),Z545,Z545⟩,⟨(R u93 Z1593 93),Z7643,(R u93 Z1593 93),(R u93 Z1593 93)⟩,Z2817,(R (R Z5235 u26 26) u90 90)⟩,⟨⟨(R (R Z934 u81 81) u90 90),(R (R Z6939 u16 16) u80 80),(R (R Z934 u81 81) u90 90),(R (R Z934 u81 81) u90 90)⟩,⟨Z1963,(R Z7786 u128 128),Z1963,Z1963⟩,(R u124 Z3030 124),Z5531⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6006,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u20 Z1202 20),Z7371,(R u20 Z1202 20),(R u20 Z1202 20)⟩,(R u45 Z2306 45),Z3675⟩,⟨⟨(R Z352 u103 103),Z6478,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u20 Z1421 20),(R (R Z7470 u16 16) u80 80),(R u20 Z1421 20),(R u20 Z1421 20)⟩,(R u113 Z2558 113),Z4872⟩,⟨⟨Z568,Z6812,Z568,Z568⟩,⟨(R (R (R Z1759 u97 97) u100 100) u106 106),Z7669,(R (R (R Z1759 u97 97) u100 100) u106 106),(R (R (R Z1759 u97 97) u100 100) u106 106)⟩,Z2845,(R (R Z5277 u39 39) u103 103)⟩,⟨⟨(R u20 Z996 20),(R (R (R Z7081 u16 16) u80 80) u128 128),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R u36 Z2047 36),(R Z7826 u128 128),(R u36 Z2047 36),(R u36 Z2047 36)⟩,(R u124 Z3093 124),(R (R Z5599 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u20 Z158 20),Z6162,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u20 Z1218 20),(R (R Z7416 u16 16) u80 80),(R u20 Z1218 20),(R u20 Z1218 20)⟩,Z2382,Z3764⟩,⟨⟨Z391,Z6630,Z391,Z391⟩,⟨(R u93 Z1489 93),Z7489,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u36 (R u20 Z2647 20) 36),(R (R Z4979 u26 26) u90 90)⟩,⟨⟨Z600,Z6840,Z600,Z600⟩,⟨(R u36 Z1824 36),Z7698,(R u36 Z1824 36),(R u36 Z1824 36)⟩,Z2867,(R (R Z5437 u26 26) u90 90)⟩,⟨⟨(R u93 Z1076 93),Z7230,(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R u109 Z2128 109),Z3216,(R (R Z5642 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z6282,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1250 u84 84),(R (R Z7436 u16 16) u80 80),(R Z1250 u84 84),(R Z1250 u84 84)⟩,(R (R Z2457 u16 16) u46 46),(R (R Z4743 u39 39) u103 103)⟩,⟨⟨Z455,Z6765,Z455,Z455⟩,⟨(R u29 Z1555 29),Z7555,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u126 Z2762 126),Z5028⟩,⟨⟨Z724,Z6863,Z724,Z724⟩,⟨(R u109 Z1906 109),Z7752,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u49 Z2895 49),Z5480⟩,⟨⟨Z1134,Z7259,Z1134,Z1134⟩,Z2219,Z3378,(R (R Z5717 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z5958,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1175,Z7318,Z1175,Z1175⟩,(R u36 Z2251 36),Z3531⟩,⟨⟨(R Z323 u39 39),Z6378,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1402,(R (R Z7457 u16 16) u80 80),Z1402,Z1402⟩,(R u49 Z2528 49),Z4822⟩,⟨⟨Z551,(R (R (R Z6792 u16 16) u80 80) u128 128),Z551,Z551⟩,⟨Z1624,Z7648,Z1624,Z1624⟩,Z2828,(R (R Z5241 u26 26) u90 90)⟩,⟨⟨Z980,Z6959,Z980,Z980⟩,⟨Z1969,Z7797,Z1969,Z1969⟩,(R u124 Z3034 124),Z5541⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z6026 u128 128),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u20 Z1206 20),(R (R Z7401 u16 16) u80 80),(R u20 Z1206 20),(R u20 Z1206 20)⟩,(R u109 Z2315 109),Z3718⟩,⟨⟨Z357,Z6510,Z357,Z357⟩,⟨(R u124 Z1449 124),(R (R Z7474 u16 16) u80 80),(R u124 Z1449 124),(R u124 Z1449 124)⟩,(R u113 Z2602 113),(R (R Z4882 u39 39) u103 103)⟩,⟨⟨Z575,Z6819,Z575,Z575⟩,⟨Z1765,Z7676,Z1765,Z1765⟩,Z2849,(R (R Z5291 u39 39) u103 103)⟩,⟨⟨(R u20 Z1000 20),Z7180,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z2070,(R Z7839 u128 128),Z2070,Z2070⟩,(R (R u124 Z3101 124) u128 128),(R (R Z5604 u26 26) u90 90)⟩⟩,⟨⟨⟨Z172,Z6182,Z172,Z172⟩,⟨Z1229,(R (R (R Z7422 u16 16) u80 80) u128 128),Z1229,Z1229⟩,(R u45 Z2394 45),Z3830⟩,⟨⟨(R Z400 u80 80),Z6722,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u93 Z1494 93),Z7496,(R u93 Z1494 93),(R u93 Z1494 93)⟩,Z2681,(R (R Z4985 u26 26) u90 90)⟩,⟨⟨Z611,Z6845,Z611,Z611⟩,⟨(R u36 Z1828 36),(R Z7717 u128 128),(R u36 Z1828 36),(R u36 Z1828 36)⟩,Z2873,Z5445⟩,⟨⟨(R Z1091 u81 81),Z7238,(R Z1091 u81 81),(R Z1091 u81 81)⟩,(R u42 Z2152 42),(R (R Z3258 u125 125) u128 128),(R (R Z5655 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u14 Z261 14),(R (R Z6302 u16 16) u80 80),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R u93 Z1292 93),(R (R Z7440 u16 16) u80 80),(R u93 Z1292 93),(R u93 Z1292 93)⟩,Z2466,(R (R Z4771 u26 26) u90 90)⟩,⟨⟨(R (R (R Z508 u78 78) u90 90) u106 106),Z6771,(R (R (R Z508 u78 78) u90 90) u106 106),(R (R (R Z508 u78 78) u90 90) u106 106)⟩,⟨(R u29 Z1565 29),Z7581,(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u126 Z2771 126),Z5043⟩,⟨⟨Z767,(R Z6868 u128 128),Z767,Z767⟩,⟨Z1931,(R Z7758 u128 128),Z1931,Z1931⟩,(R u113 Z2933 113),Z5495⟩,⟨⟨Z1142,Z7274,Z1142,Z1142⟩,Z2225,Z3399,(R (R Z5728 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z5974,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1190,Z7345,Z1190,Z1190⟩,(R u36 Z2260 36),Z3575⟩,⟨⟨Z334,Z6418,Z334,Z334⟩,⟨Z1408,(R (R Z7462 u16 16) u80 80),Z1408,Z1408⟩,(R u113 Z2550 113),(R (R (R (R Z4830 u26 26) u39 39) u90 90) u103 103)⟩,⟨⟨Z559,Z6799,Z559,Z559⟩,⟨(R Z1653 u80 80),Z7655,(R Z1653 u80 80),(R Z1653 u80 80)⟩,(R Z2836 u103 103),Z5249⟩,⟨⟨(R (R Z986 u81 81) u84 84),Z7014,(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨Z1974,(R Z7807 u128 128),Z1974,Z1974⟩,Z3051,(R (R Z5562 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z6078,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1210,(R (R Z7405 u16 16) u80 80),Z1210,Z1210⟩,(R u109 Z2321 109),Z3741⟩,⟨⟨Z366,Z6570,Z366,Z366⟩,⟨(R u29 Z1472 29),(R (R Z7479 u16 16) u80 80),(R u29 Z1472 29),(R u29 Z1472 29)⟩,(R u113 Z2612 113),Z4936⟩,⟨⟨Z585,Z6823,Z585,Z585⟩,⟨(R (R (R Z1814 u97 97) u100 100) u103 103),(R Z7684 u128 128),(R (R (R Z1814 u97 97) u100 100) u103 103),(R (R (R Z1814 u97 97) u100 100) u103 103)⟩,Z2853,Z5420⟩,⟨⟨(R u20 Z1004 20),(R (R Z7193 u16 16) u80 80),(R u20 Z1004 20),(R u20 Z1004 20)⟩,(R (R Z2077 u100 100) u103 103),(R u126 Z3202 126),(R (R Z5620 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z6238,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1236,(R (R Z7427 u16 16) u80 80),Z1236,Z1236⟩,(R u109 Z2411 109),Z3875⟩,⟨⟨(R Z404 u80 80),Z6750,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u29 Z1502 29),Z7516,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u113 Z2714 113),Z4996⟩,⟨⟨(R Z616 u80 80),Z6849,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u36 Z1832 36),Z7736,(R u36 Z1832 36),(R u36 Z1832 36)⟩,Z2882,Z5455⟩,⟨⟨Z1111,(R Z7247 u128 128),Z1111,Z1111⟩,Z2189,(R Z3263 u125 125),Z5674⟩⟩,⟨⟨⟨Z270,(R (R Z6318 u16 16) u80 80),Z270,Z270⟩,⟨Z1368,(R (R Z7445 u16 16) u80 80),Z1368,Z1368⟩,(R (R Z2484 u80 80) u128 128),Z4780⟩,⟨⟨Z518,(R (R Z6780 u16 16) u80 80),Z518,Z518⟩,⟨(R u29 Z1569 29),Z7606,(R u29 Z1569 29),(R u29 Z1569 29)⟩,Z2776,(R (R Z5209 u26 26) u90 90)⟩,⟨⟨(R Z774 u80 80),Z6872,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1946 u46 46),Z7769,(R Z1946 u46 46),(R Z1946 u46 46)⟩,(R u126 (R u124 Z2973 124) 126),(R (R Z5512 u26 26) u90 90)⟩,⟨⟨Z1146,(R (R Z7297 u16 16) u80 80),Z1146,Z1146⟩,Z2236,Z3452,Z5749⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z5990,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1198,Z7354,Z1198,Z1198⟩,(R u124 Z2287 124),Z3618⟩,⟨⟨(R Z348 u103 103),Z6450,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1412,(R (R Z7466 u16 16) u80 80),Z1412,Z1412⟩,(R u113 Z2554 113),Z4840⟩,⟨⟨Z563,Z6806,Z563,Z563⟩,⟨(R (R Z1657 u80 80) u128 128),Z7662,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,Z2841,(R (R Z5260 u39 39) u103 103)⟩,⟨⟨(R u20 Z992 20),(R (R Z7074 u16 16) u80 80),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u36 Z2042 36),Z7818,(R u36 Z2042 36),(R u36 Z2042 36)⟩,(R u124 Z3086 124),(R (R (R (R Z5590 u26 26) u39 39) u90 90) u103 103)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z6134,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u20 Z1214 20),(R (R Z7411 u16 16) u80 80),(R u20 Z1214 20),(R u20 Z1214 20)⟩,(R (R u109 Z2328 109) u125 125),Z3760⟩,⟨⟨(R Z379 u16 16),Z6594,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u93 Z1484 93),(R (R Z7484 u16 16) u80 80),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u113 Z2616 113),Z4962⟩,⟨⟨(R Z591 u16 16),Z6831,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u36 Z1820 36),Z7691,(R u36 Z1820 36),(R u36 Z1820 36)⟩,Z2857,(R (R Z5431 u26 26) u90 90)⟩,⟨⟨(R u20 Z1008 20),(R (R Z7198 u16 16) u80 80),(R u20 Z1008 20),(R u20 Z1008 20)⟩,(R (R Z2081 u100 100) u103 103),(R (R u126 (R Z3207 u125 125) 126) u128 128),(R (R (R (R Z5627 u26 26) u39 39) u90 90) u103 103)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z6258,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1243,(R (R Z7432 u16 16) u80 80),Z1243,Z1243⟩,(R u109 Z2424 109),Z3884⟩,⟨⟨(R u65 Z440 65),Z6756,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z7546,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,(R Z2731 u125 125),Z5008⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z6855 u128 128),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u36 Z1836 36),Z7743,(R u36 Z1836 36),(R u36 Z1836 36)⟩,Z2889,Z5463⟩,⟨⟨Z1125,Z7251,Z1125,Z1125⟩,Z2209,Z3284,(R (R Z5686 u39 39) u103 103)⟩⟩,⟨⟨⟨Z286,(R (R Z6334 u16 16) u80 80),Z286,Z286⟩,⟨Z1388,(R (R Z7449 u16 16) u80 80),Z1388,Z1388⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z4802⟩,⟨⟨Z539,(R (R Z6784 u16 16) u80 80),Z539,Z539⟩,⟨(R u93 Z1583 93),Z7621,(R u93 Z1583 93),(R u93 Z1583 93)⟩,Z2783,Z5221⟩,⟨⟨(R (R (R Z930 u81 81) u84 84) u90 90),Z6905,(R (R (R Z930 u81 81) u84 84) u90 90),(R (R (R Z930 u81 81) u84 84) u90 90)⟩,⟨Z1954,Z7778,Z1954,Z1954⟩,(R Z3020 u60 60),(R (R Z5520 u26 26) u90 90)⟩,⟨⟨Z1155,(R (R Z7301 u16 16) u80 80),Z1155,Z1155⟩,Z2240,Z3460,Z5807⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19725 ok19725)
