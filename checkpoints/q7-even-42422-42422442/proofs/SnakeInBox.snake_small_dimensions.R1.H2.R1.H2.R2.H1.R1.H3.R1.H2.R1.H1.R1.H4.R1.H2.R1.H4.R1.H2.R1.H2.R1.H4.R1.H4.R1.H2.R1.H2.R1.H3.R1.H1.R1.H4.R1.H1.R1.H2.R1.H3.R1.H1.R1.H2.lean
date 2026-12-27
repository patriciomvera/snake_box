import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s25777 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 100066497560630) (lf 90119) (lf 90119)) (node (lf 61026049810447) (lf 9371765743541136310324) (lf 61026049810447) (lf 61026049810447)) (node (lf 1761367) (lf 16844718118) (lf 1761367) (lf 1761367)) (node (lf 9150697582724241866934) (lf 118760543928358) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5167489029) (lf 9371729702649489375262) (lf 5167489029) (lf 5167489029)) (node (lf 9076653869361651925142) (lf 1116998268757901376) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510338079) (lf 118761215713360) (lf 6510338079) (lf 6510338079)) (lf 3162371)) (node (node (lf 5838725143) (lf 819747496795750440) (lf 5838725143) (lf 5838725143)) (node (lf 8523358271) (lf 1130480481410842632) (lf 8523358271) (lf 8523358271)) (node (lf 7449927751) (lf 738667307253137420) (lf 7449927751) (lf 7449927751)) (lf 3408193)) (node (node (lf 30239724199943) (lf 9371864818334892130348) (lf 30239724199943) (lf 30239724199943)) (node (lf 128107668906183) (lf 137998239137806) (lf 128107668906183) (lf 128107668906183)) (node (lf 140203773485231) (lf 7674584207470803320854) (lf 140203773485231) (lf 140203773485231)) (lf 3383707))) (node (node (node (lf 2483134469) (lf 13691543628) (lf 2483134469) (lf 2483134469)) (node (lf 1369121227842879528) (lf 123157382692916) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 135804116066455) (lf 135250333057062) (lf 135804116066455) (lf 135804116066455)) (node (lf 16712114409) (lf 118761215098928) (lf 16712114409) (lf 16712114409))) (node (node (lf 9961448981879698046982) (lf 7527136360068471586846) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1116998273120780456) (lf 1117004865827618892) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1585320401457348688) (lf 138004682965102) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3326217)) (node (node (lf 1543675913) (lf 9371846801737359360040) (lf 1543675913) (lf 1543675913)) (node (lf 17114325151) (lf 1130512367248523272) (lf 17114325151) (lf 17114325151)) (node (lf 108807751456828358694338600) (lf 828743704826249230) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3244369)) (node (node (lf 57727112224777) (lf 9372080991117006307372) (lf 57727112224777) (lf 57727112224777)) (node (lf 1679437) (lf 85222083657748) (lf 1679437) (lf 1679437)) (node (lf 68727597867123) (lf 9076861016248450646038) (lf 68727597867123) (lf 68727597867123)) (lf 1134996726899245086))) (node (node (node (lf 2617368583) (lf 1135024762163740739) (lf 2617368583) (lf 2617368583)) (node (lf 11363464594523139899412) (lf 112162400469046) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 1007711) (lf 134150821412912) (lf 1007711) (lf 1007711)) (node (lf 2056435) (lf 1044953874094161990) (lf 2056435) (lf 2056435))) (node (node (lf 1155209) (lf 10603888670) (lf 1155209) (lf 1155209)) (node (lf 1564843) (lf 117653516222542) (lf 1564843) (lf 1564843)) (node (lf 1925349) (lf 1130538762373087342) (lf 1925349) (lf 1925349)) (lf 3440927)) (node (node (lf 1288081174635470862) (lf 6715398563727063498796) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 15369609417) (lf 698139315498287116) (lf 15369609417) (lf 15369609417)) (node (lf 7449976939) (lf 936826793187655694) (lf 7449976939) (lf 7449976939)) (lf 3539297)) (node (node (lf 11611234443) (lf 864786791604420654) (lf 11611234443) (lf 11611234443)) (node (lf 44535523106831) (lf 85222217875478) (lf 44535523106831) (lf 44535523106831)) (node (lf 9298276040563618513076) (lf 891813892295540772) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 864785697394393132))) (node (node (node (lf 9740205152082650513412) (lf 92369580261406) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 9002857884217955877012) (lf 9372080996614564446262) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510321749) (lf 135252279517302) (lf 6510321749) (lf 6510321749)) (lf 17114833145)) (node (node (lf 172037) (lf 7379472340983537303592) (lf 172037) (lf 172037)) (node (lf 499765) (lf 16643981396) (lf 499765) (lf 499765)) (node (lf 7852564517) (lf 118756382998536) (lf 7852564517) (lf 7852564517)) (lf 3178801)) (node (node (lf 29140078370853) (lf 9371765739143089799212) (lf 29140078370853) (lf 29140078370853)) (node (lf 127007083520135) (lf 138003205947404) (lf 127007083520135) (lf 127007083520135)) (node (lf 130307900154029) (lf 738671705299648532) (lf 130307900154029) (lf 130307900154029)) (lf 3162487)) (node (node (lf 95119232770189) (lf 1135002771931168814) (lf 95119232770189) (lf 95119232770189)) (node (lf 123709085556937) (lf 90170355744804) (lf 123709085556937) (lf 123709085556937)) (node (lf 140204444672231) (lf 1062968270321975332) (lf 140204444672231) (lf 140204444672231)) (lf 1135002774548742190)))) (node (node (node (node (lf 1204357) (lf 1135007169977540662) (lf 1204357) (lf 1204357)) (node (lf 91277957880799342247591950) (lf 105565196386356) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 12618104422856248672278) (lf 138001997414438) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 66528440393833) (lf 1071971067906097190) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 13758472331) (lf 7896017198347805163550) (lf 13758472331) (lf 13758472331)) (node (lf 106115288719541) (lf 136352327729216) (lf 106115288719541) (lf 106115288719541)) (node (lf 8523604047) (lf 1062963871671484496) (lf 8523604047) (lf 8523604047)) (lf 3293443)) (node (node (lf 118208171532435) (lf 7379562412976084877352) (lf 118208171532435) (lf 118208171532435)) (node (lf 4228243487) (lf 1130484879457419272) (lf 4228243487) (lf 4228243487)) (node (lf 6912794663) (lf 7674584201973245181964) (lf 6912794663) (lf 6912794663)) (lf 3547567)) (node (node (lf 88859811084653856798556166) (lf 11543412780) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15638077641) (lf 936833944174329870) (lf 15638077641) (lf 15638077641)) (node (lf 139654017663150) (lf 891795194289373206) (lf 139654017663150) (lf 139654017663150)) (lf 3539327))) (node (node (node (lf 1122437) (lf 138549404860494) (lf 1122437) (lf 1122437)) (node (lf 3691421747) (lf 138550545711156) (lf 3691421747) (lf 3691421747)) (node (lf 9076770979996205891734) (lf 108862053597232) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 136905641107641) (lf 127557845188656) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 10671480971) (lf 109961766567966) (lf 10671480971) (lf 10671480971)) (node (lf 1007677) (lf 1008918473160163404) (lf 1007677) (lf 1007677)) (node (lf 1843421) (lf 1130533264412213352) (lf 1843421) (lf 1843421)) (lf 3244303)) (node (node (lf 18790645768) (lf 11274977320) (lf 18790645768) (lf 18790645768)) (node (lf 1441187619047702576) (lf 138003205914632) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 136904835915945) (lf 738668406764765198) (lf 136904835915945) (lf 136904835915945)) (lf 3539285)) (node (node (lf 128105521160357) (lf 8264952088618760306734) (lf 128105521160357) (lf 128105521160357)) (node (lf 14027432139) (lf 936833944576983060) (lf 14027432139) (lf 14027432139)) (node (lf 68727597867061) (lf 936838887815561252) (lf 68727597867061) (lf 68727597867061)) (lf 774711505823563816))) (node (node (node (lf 4765048839) (lf 1144037461594194016) (lf 4765048839) (lf 4765048839)) (node (lf 101716973740197) (lf 1135007169977630774) (lf 101716973740197) (lf 101716973740197)) (node (lf 2056413) (lf 108864000450630) (lf 2056413) (lf 2056413)) (node (lf 14020088513050138345532) (lf 1044953874765250640) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1543675923) (lf 117658348077086) (lf 1543675923) (lf 1543675923)) (node (lf 1466523) (lf 14362001486) (lf 1466523) (lf 1466523)) (node (lf 1990887) (lf 972858892499451912) (lf 1990887) (lf 1990887)) (lf 3227941)) (node (node (lf 1581215) (lf 9150368781461153497132) (lf 1581215) (lf 1581215)) (node (lf 13691846788) (lf 1130493675819008012) (lf 13691846788) (lf 13691846788)) (node (lf 16040943819) (lf 936826793187737614) (lf 16040943819) (lf 16040943819)) (lf 3211625)) (node (node (lf 8633859947400709554314) (lf 8265060175009817395246) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 52232104501263) (lf 1130512368188047382) (lf 52232104501263) (lf 52232104501263)) (node (lf 66528440377399) (lf 1062950678135930916) (lf 66528440377399) (lf 66528440377399)) (lf 963864889196724268))) (node (node (node (lf 11342520453) (lf 774706002963824670) (lf 11342520453) (lf 11342520453)) (node (lf 65424633258023) (lf 112163071557696) (lf 65424633258023) (lf 65424633258023)) (node (lf 8389369941) (lf 118760544624710) (lf 8389369941) (lf 8389369941)) (lf 17114800321)) (node (node (lf 5704687637) (lf 94569274638376) (lf 5704687637) (lf 5704687637)) (node (lf 1024061) (lf 123159664394326) (lf 1024061) (lf 1024061)) (node (lf 15638241445) (lf 118759604944904) (lf 15638241445) (lf 15638241445)) (lf 3277107)) (node (node (lf 99517413531813) (lf 7896071249239915102252) (lf 99517413531813) (lf 99517413531813)) (node (lf 1035945575462789254) (lf 1130533258238197772) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 139104127393965) (lf 81367081992212) (lf 139104127393965) (lf 139104127393965)) (lf 3424633)) (node (node (lf 846771849111306380) (lf 9298122879135705120814) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1728595) (lf 891802896575283236) (lf 1728595) (lf 1728595)) (node (lf 136905775440055) (lf 9076861023945032040484) (lf 136905775440055) (lf 136905775440055)) (lf 864790095440904244)))) (node (node (node (node (lf 1204363) (lf 1008911880586788928) (lf 1204363) (lf 1204363)) (node (lf 104465350082702) (lf 98961684283444) (lf 104465350082702) (lf 104465350082702)) (node (lf 135804653084887) (lf 16846094374) (lf 135804653084887) (lf 135804653084887)) (node (lf 16712130805) (lf 108863999754288) (lf 16712130805) (lf 16712130805))) (node (node (lf 13758734477) (lf 7084369466302363254814) (lf 13758734477) (lf 13758734477)) (node (lf 136902151184567) (lf 9372081002112122585152) (lf 136902151184567) (lf 136902151184567)) (node (lf 17114603743) (lf 1098992668690514000) (lf 17114603743) (lf 17114603743)) (lf 3482023)) (node (node (lf 118209782210711) (lf 9371810772940340330536) (lf 118209782210711) (lf 118209782210711)) (node (lf 12953575599) (lf 1130493675550572552) (lf 12953575599) (lf 12953575599)) (node (lf 16577847527) (lf 118756651433996) (lf 16577847527) (lf 16577847527)) (lf 3260743)) (node (node (lf 26940786663461) (lf 9150548925446248644652) (lf 26940786663461) (lf 26940786663461)) (node (lf 15638012041) (lf 1044920335231418382) (lf 15638012041) (lf 15638012041)) (node (lf 7986913395) (lf 118757322522646) (lf 7986913395) (lf 7986913395)) (lf 756694358199435294))) (node (node (node (lf 1220741) (lf 1335380) (lf 1220741) (lf 1220741)) (node (lf 12282405043) (lf 7896071254737473241142) (lf 12282405043) (lf 12282405043)) (node (lf 123159866687688) (lf 14496784432) (lf 123159866687688) (lf 123159866687688)) (node (lf 136904835801273) (lf 1108015258624950320) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 11745353871) (lf 112160789856286) (lf 11745353871) (lf 11745353871)) (node (lf 417835) (lf 9150548943038434689100) (lf 417835) (lf 417835)) (node (lf 1843409) (lf 1130538761970434152) (lf 1843409) (lf 1843409)) (lf 3375389)) (node (node (lf 156134677839884) (lf 9150548923247225389096) (lf 156134677839884) (lf 156134677839884)) (node (lf 175926223011888) (lf 1130533257969762312) (lf 175926223011888) (lf 175926223011888)) (node (lf 136904835670185) (lf 7674584203072756809742) (lf 136904835670185) (lf 136904835670185)) (lf 3391835)) (node (node (lf 127555698237604) (lf 819750794927980590) (lf 127555698237604) (lf 127555698237604)) (node (lf 15906513101) (lf 1130533258775068692) (lf 15906513101) (lf 15906513101)) (node (lf 112434528969722038816768052) (lf 101166076002340) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 819747502097350696))) (node (node (node (lf 10134610055) (lf 1135043456478969976) (lf 10134610055) (lf 10134610055)) (node (lf 101716973625493) (lf 1135007169977679926) (lf 101716973625493) (lf 101716973625493)) (node (lf 2056415) (lf 16846094520) (lf 2056415) (lf 2056415)) (node (lf 2089087) (lf 1108004269548552272) (lf 2089087) (lf 2089087))) (node (node (lf 10134659219) (lf 9298167906335885885470) (lf 10134659219) (lf 10134659219)) (node (lf 2056347) (lf 16912449614) (lf 2056347) (lf 2056347)) (node (lf 1990819) (lf 7674584199774221926408) (lf 1990819) (lf 1990819)) (lf 3227943)) (node (node (lf 1335331) (lf 810742496564248620) (lf 1335331) (lf 1335331)) (node (lf 1630279) (lf 137998104920076) (lf 1630279) (lf 1630279)) (node (lf 68726792478797) (lf 1107963581577953294) (lf 68726792478797) (lf 68726792478797)) (lf 3457387)) (node (node (lf 26941055082509) (lf 963865983540903982) (lf 26941055082509) (lf 26941055082509)) (node (lf 1712209) (lf 1130531059885998102) (lf 1712209) (lf 1712209)) (node (lf 66528440148023) (lf 9002902910864219226148) (lf 66528440148023) (lf 66528440148023)) (lf 810743601377476654))) (node (node (node (lf 1006739467) (lf 9371720695450234617886) (lf 1006739467) (lf 1006739467)) (node (lf 11437512784544503578662) (lf 105558754050112) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1024093) (lf 1062958374113345606) (lf 1024093) (lf 1024093)) (lf 16980385985)) (node (node (lf 98966046916740) (lf 7379481348182792060968) (lf 98966046916740) (lf 98966046916740)) (node (lf 12685058221) (lf 138553498501216) (lf 12685058221) (lf 12685058221)) (node (lf 2007269) (lf 972886380290555912) (lf 2007269) (lf 2007269)) (lf 3424567)) (node (node (lf 99517413499013) (lf 9371810775139363586092) (lf 99517413499013) (lf 99517413499013)) (node (lf 44535120453641) (lf 1130537656284774412) (lf 44535120453641) (lf 44535120453641)) (node (lf 1135037413930401964) (lf 936849887495585812) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3219847)) (node (node (lf 8707709974640019669132) (lf 138550143057966) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14430134419) (lf 1044925283906158628) (lf 14430134419) (lf 14430134419)) (node (lf 135805995245751) (lf 14495907878) (lf 135805995245751) (lf 135805995245751)) (lf 12080930868)))) (node (node (node (node (lf 872488965) (lf 1135012670153392192) (lf 872488965) (lf 872488965)) (node (lf 130854635823246) (lf 1008905279020630068) (lf 130854635823246) (lf 130854635823246)) (node (lf 135804116164807) (lf 138004547862566) (lf 135804116164807) (lf 135804116164807)) (node (lf 16712130777) (lf 130854232637488) (lf 16712130777) (lf 16712130777))) (node (node (lf 43433863536651) (lf 8264961087021922041886) (lf 43433863536651) (lf 43433863536651)) (node (lf 136901614280873) (lf 9150548940839411433544) (lf 136901614280873) (lf 136901614280873)) (node (lf 1843297) (lf 138004280311912) (lf 1843297) (lf 1843297)) (lf 3211529)) (node (node (lf 963870386419851410) (lf 8265042157312772997160) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12819292319) (lf 137997836484616) (lf 12819292319) (lf 12819292319)) (node (lf 1908841) (lf 1044953870201847820) (lf 1908841) (lf 1908841)) (lf 3457357)) (node (node (lf 57727649128487) (lf 136350985551916) (lf 57727649128487) (lf 57727649128487)) (node (lf 1663051) (lf 1130538755930636302) (lf 1663051) (lf 1663051)) (node (lf 16577880275) (lf 1044936278686892054) (lf 16577880275) (lf 16577880275)) (lf 864780749256523806))) (node (node (node (lf 1543577607) (lf 139648916504660) (lf 1543577607) (lf 1543577607)) (node (lf 16308953267) (lf 918834384776822838) (lf 16308953267) (lf 16308953267)) (node (lf 136354476007624) (lf 129752774836272) (lf 136354476007624) (lf 136354476007624)) (node (lf 1040507) (lf 130856380727406) (lf 1040507) (lf 1040507))) (node (node (lf 14026924173) (lf 963857187447881758) (lf 14026924173) (lf 14026924173)) (node (lf 1548459) (lf 9371954907919625748556) (lf 1548459) (lf 1548459)) (node (lf 843843) (lf 1108015261108060268) (lf 843843) (lf 843843)) (lf 3490077)) (node (node (lf 1302559) (lf 9298167911833444024360) (lf 1302559) (lf 1302559)) (node (lf 1581241) (lf 1130537656016338952) (lf 1581241) (lf 1581241)) (node (lf 9150634525732254580904) (lf 8781388847497343172622) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3408225)) (node (node (lf 1044936279962452104) (lf 100067235512366) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 15906480269) (lf 1130538756333289492) (lf 15906480269) (lf 15906480269)) (node (lf 139104933028021) (lf 1044925280483147812) (lf 139104933028021) (lf 139104933028021)) (lf 11275624488))) (node (node (node (lf 1122313) (lf 7084306415907579953182) (lf 1122313) (lf 1122313)) (node (lf 6936804533563976614036) (lf 123157516910646) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1728667) (lf 138004548485228) (lf 1728667) (lf 1728667)) (node (lf 17114783983) (lf 1108015265201700972) (lf 17114783983) (lf 17114783983))) (node (node (lf 7748434236364146507923) (lf 9372062969021915398174) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362575917) (lf 1135024762163740756) (lf 4362575917) (lf 4362575917)) (node (lf 7852597349) (lf 936823494652772360) (lf 7852597349) (lf 7852597349)) (lf 3375405)) (node (node (lf 1351843) (lf 819749695416352812) (lf 1351843) (lf 1351843)) (node (lf 98531217821732469624815622) (lf 1130512367516958732) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 68726792233005) (lf 1044953870336065550) (lf 68726792233005) (lf 68726792233005)) (lf 3482023)) (node (node (lf 33538124849165) (lf 1144009971320078382) (lf 33538124849165) (lf 33538124849165)) (node (lf 1513254010252525640) (lf 1107970730551590934) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 113038991888536552793096246) (lf 8781587017975575740452) (lf 113038991888536552793096246) (lf 113038991888536552793096246)) (lf 963865988708352046))) (node (node (node (lf 1155085) (lf 7895990176750040891422) (lf 1155085) (lf 1155085)) (node (lf 105015777091735) (lf 1144019866924728384) (lf 105015777091735) (lf 105015777091735)) (node (lf 1826911) (lf 1098987171132375110) (lf 1826911) (lf 1826911)) (lf 1144052860462039232)) (node (node (lf 3691175955) (lf 95668786282536) (lf 3691175955) (lf 3691175955)) (node (lf 1564735) (lf 138555109113976) (lf 1564735) (lf 1564735)) (node (lf 7449944167) (lf 1071975467697684488) (lf 7449944167) (lf 7449944167)) (lf 3473723)) (node (node (lf 8412490009117514285188) (lf 918828887621337132) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14564270279) (lf 738675560569667598) (lf 14564270279) (lf 14564270279)) (node (lf 61030076637231) (lf 9076861015148939018260) (lf 61030076637231) (lf 61030076637231)) (lf 3441021)) (node (node (lf 26941189316623) (lf 819754093462863924) (lf 26941189316623) (lf 26941189316623)) (node (lf 1531274456545771540) (lf 1071946881670430756) (lf 1531274456545771540) (lf 1531274456545771540)) (node (lf 135805189939383) (lf 14497021990) (lf 135805189939383) (lf 135805189939383)) (lf 1144013272338382900))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1008906383028650038) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 34637770711055) (lf 7527136372163099492404) (lf 34637770711055) (lf 34637770711055)) (node (lf 65426781003847) (lf 12349300774) (lf 65426781003847) (lf 65426781003847)) (node (lf 9372063017957162926262) (lf 1044943972181000230) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 5167751181) (lf 7084360459103108497438) (lf 5167751181) (lf 5167751181)) (node (lf 1107986675685277846) (lf 1144019866924777536) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 6376054863) (lf 138003206504528) (lf 6376054863) (lf 6376054863)) (lf 3195139)) (node (node (lf 5838921751) (lf 7896026211044618059816) (lf 5838921751) (lf 5838921751)) (node (lf 4228309039) (lf 698136016694919176) (lf 4228309039) (lf 4228309039)) (node (lf 7449927719) (lf 738667307924226060) (lf 7449927719) (lf 7449927719)) (lf 3440961)) (node (node (lf 56628540203047) (lf 94563637772332) (lf 56628540203047) (lf 56628540203047)) (node (lf 119310502125705) (lf 138001058480142) (lf 119310502125705) (lf 119310502125705)) (node (lf 140203773452463) (lf 972867689532129302) (lf 140203773452463) (lf 140203773452463)) (lf 3408255))) (node (node (node (lf 9463472261) (lf 1135019267223158860) (lf 9463472261) (lf 9463472261)) (node (lf 1369129474381430824) (lf 9150593965840568942644) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 9076798002144061571270) (lf 138005219033126) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16712114393) (lf 1044949469739221040) (lf 16712114393) (lf 16712114393))) (node (node (lf 9961593097067773902854) (lf 7896071241543333707806) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1116998273120764072) (lf 1135019264605536332) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 193520556818512) (lf 138005085618292) (lf 193520556818512) (lf 193520556818512)) (lf 3178765)) (node (node (lf 153933104447496) (lf 8265060171711282511912) (lf 153933104447496) (lf 153933104447496)) (node (lf 9371810785588483047582) (lf 936833943771676680) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 13282196222757367775272) (lf 6051207674188580175886) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3375445)) (node (node (lf 57727649128457) (lf 810743595673223214) (lf 57727649128457) (lf 57727649128457)) (node (lf 59928551710733) (lf 138001058529300) (lf 59928551710733) (lf 59928551710733)) (node (lf 66528306159701) (lf 90163175014436) (lf 66528306159701) (lf 66528306159701)) (lf 1134993975838007326))) (node (node (node (lf 4764852231) (lf 15033172035) (lf 4764852231) (lf 4764852231)) (node (lf 11363716799950764785700) (lf 9298077847537477845046) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 12765696389844770111562) (lf 138005084799024) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 2056427) (lf 1062968272603676742) (lf 2056427) (lf 2056427))) (node (node (lf 1712265) (lf 1116979577060229150) (lf 1712265) (lf 1712265)) (node (lf 1564827) (lf 688206) (lf 1564827) (lf 1564827)) (node (lf 1990885) (lf 1108019659154571380) (lf 1990885) (lf 1990885)) (lf 3490079)) (node (node (lf 10551960982613777367054) (lf 7527055302971760164908) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 13758963845) (lf 1130484879725854732) (lf 13758963845) (lf 13758963845)) (node (lf 109412288176133265261412394) (lf 118756785569806) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3195235)) (node (node (lf 15772000427) (lf 8265006131814288850990) (lf 15772000427) (lf 15772000427)) (node (lf 52232238784527) (lf 137998776008726) (lf 52232238784527) (lf 52232238784527)) (node (lf 1117027414004498612) (lf 936849888569327652) (lf 1117027414004498612) (lf 1117027414004498612)) (lf 918828892922937388))) (node (node (node (lf 11342520455) (lf 9297915704756752678942) (lf 11342520455) (lf 11342520455)) (node (lf 9002857885867424645268) (lf 109964048269376) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6510321741) (lf 138005219573878) (lf 6510321741) (lf 6510321741)) (lf 17114833121)) (node (node (lf 434197) (lf 7527046293573482151976) (lf 434197) (lf 434197)) (node (lf 8389107765) (lf 16912449620) (lf 8389107765) (lf 8389107765)) (node (lf 15906709733) (lf 1044909887320358920) (lf 15906709733) (lf 15906709733)) (lf 3211569)) (node (node (lf 88253503491431971867082756) (lf 7527136367765052981292) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 126458200129735) (lf 1044920335097200652) (lf 126458200129735) (lf 126458200129735)) (node (lf 139104127590605) (lf 738671705970737172) (lf 139104127590605) (lf 139104127590605)) (lf 3252619)) (node (node (lf 130303739125925) (lf 1144009971320127534) (lf 130303739125925) (lf 130303739125925)) (node (lf 14027432137) (lf 90168208261156) (lf 14027432137) (lf 14027432137)) (node (lf 140204444672215) (lf 1108004266595762212) (lf 140204444672215) (lf 140204444672215)) (lf 1144009971319816227)))) (node (node (node (node (lf 1335429) (lf 1144014371850010678) (lf 1335429) (lf 1335429)) (node (lf 91277957943850287122169870) (lf 918833285265195060) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12618104422856248573974) (lf 114359611818022) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 206716307161204) (lf 127557845188646) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 112711552835723) (lf 8264952079822667284510) (lf 112711552835723) (lf 112711552835723)) (node (lf 101717107974313) (lf 138551351017536) (lf 101717107974313) (lf 101717107974313)) (node (lf 6375989279) (lf 1130533262801600592) (lf 6375989279) (lf 6375989279)) (lf 3326211)) (node (node (lf 118209782145171) (lf 8265006128515753967656) (lf 118209782145171) (lf 118209782145171)) (node (lf 8523341871) (lf 698140414741495816) (lf 8523341871) (lf 8523341871)) (node (lf 16040927463) (lf 972867688861040652) (lf 16040927463) (lf 16040927463)) (lf 3162439)) (node (node (lf 88859811120682653817520134) (lf 1135001672419541036) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14027399305) (lf 1130517865209397262) (lf 14027399305) (lf 14027399305)) (node (lf 139654017630382) (lf 101165136478230) (lf 139654017630382) (lf 139654017630382)) (lf 95668450910254))) (node (node (node (lf 11074117765) (lf 117658683621460) (lf 11074117765) (lf 11074117765)) (node (lf 3691405331) (lf 139650057355316) (lf 3691405331) (lf 3691405331)) (node (lf 9076798002144061472918) (lf 138001997414448) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16712016089) (lf 129756868476976) (lf 16712016089) (lf 16712016089))) (node (node (lf 11745222795) (lf 918821191039942686) (lf 11745222795) (lf 11745222795)) (node (lf 516147) (lf 13690896460) (lf 516147) (lf 516147)) (node (lf 15101272273) (lf 1071984265065775208) (lf 15101272273) (lf 15101272273)) (lf 3408153)) (node (node (lf 1302683) (lf 1116985074618368040) (lf 1302683) (lf 1302683)) (node (lf 175926223028284) (lf 1044920334828765192) (lf 175926223028284) (lf 175926223028284)) (node (lf 128108608430249) (lf 738668407435853838) (lf 128108608430249) (lf 128108608430249)) (lf 3359063)) (node (node (lf 128104447385737) (lf 98967723868206) (lf 128104447385737) (lf 128104447385737)) (node (lf 15906480331) (lf 1044920335634071572) (lf 15906480331) (lf 15906480331)) (node (lf 66528305913909) (lf 118758261964836) (lf 66528305913909) (lf 66528305913909)) (lf 774711499381112872))) (node (node (node (lf 9597689991) (lf 16644333688) (lf 9597689991) (lf 9597689991)) (node (lf 134702322573477) (lf 1144014369366589494) (lf 134702322573477) (lf 134702322573477)) (node (lf 1810587) (lf 138001998348358) (lf 1810587) (lf 1810587)) (node (lf 16980549869) (lf 1062968273274765392) (lf 16980549869) (lf 16980549869))) (node (node (lf 3422724115) (lf 9371909846634584522782) (lf 3422724115) (lf 3422724115)) (node (lf 2056371) (lf 1144031961552699470) (lf 2056371) (lf 2056371)) (node (lf 1892515) (lf 972859992011096072) (lf 1892515) (lf 1892515)) (lf 3309861)) (node (node (lf 1843359) (lf 9297942734051098345516) (lf 1843359) (lf 1843359)) (node (lf 125358017413252) (lf 85221546704908) (lf 125358017413252) (lf 125358017413252)) (node (lf 16040943787) (lf 118756785651726) (lf 16040943787) (lf 16040943787)) (lf 3228009)) (node (node (lf 1417261) (lf 112161863598126) (lf 1417261) (lf 1417261)) (node (lf 61028197523471) (lf 936833944711200790) (lf 61028197523471) (lf 61028197523471)) (node (lf 69827109511255) (lf 7674737337554715590692) (lf 69827109511255) (lf 69827109511255)) (lf 1008900885470511148))) (node (node (node (lf 13490004101) (lf 7895981169550786134046) (lf 13490004101) (lf 13490004101)) (node (lf 65424633258007) (lf 9150503900445091135552) (lf 65424633258007) (lf 65424633258007)) (node (lf 761941) (lf 138003206422598) (lf 761941) (lf 761941)) (lf 17114603713)) (node (node (lf 98966046916740) (lf 9150359772062875484200) (lf 98966046916740) (lf 98966046916740)) (node (lf 12953559221) (lf 138552827412566) (lf 12953559221) (lf 12953559221)) (node (lf 16443613413) (lf 1044936277747367944) (lf 16443613413) (lf 16443613413)) (lf 3424565)) (node (node (lf 95119098552453) (lf 105564659515436) (lf 95119098552453) (lf 95119098552453)) (node (lf 126458200121478) (lf 1071941932861472780) (lf 126458200121478) (lf 126458200121478)) (node (lf 1135037413930598604) (lf 118757188304916) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3449251)) (node (node (lf 1062952877763674276) (lf 9371909855430677545006) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 5839167571) (lf 1130512369127571492) (lf 5839167571) (lf 5839167571)) (node (lf 136905775308983) (lf 12348424230) (lf 136905775308983) (lf 136905775308983)) (lf 98966985932852)))) (node (node (node (node (lf 1335443) (lf 12886237248) (lf 1335443) (lf 1335443)) (node (lf 130854635823274) (lf 963869282075787316) (lf 130854635823274) (lf 130854635823274)) (node (lf 135804250415303) (lf 127553751547942) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905775554793) (lf 114361557975088) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 918828891447050372) (lf 7527091324072197799966) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 136901614297257) (lf 963880277192065096) (lf 136901614297257) (lf 136901614297257)) (node (lf 17114587351) (lf 1130537660848177232) (lf 17114587351) (lf 17114587351)) (lf 3514795)) (node (node (lf 118209782145159) (lf 900812289685913640) (lf 118209782145159) (lf 118209782145159)) (node (lf 12953575583) (lf 85221278269448) (lf 12953575583) (lf 12953575583)) (node (lf 16040911047) (lf 972886380558991372) (lf 16040911047) (lf 16040911047)) (lf 3293511)) (node (node (lf 22542605918217) (lf 9298122878036193493036) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107668971721) (lf 1130531059349127182) (lf 128107668971721) (lf 128107668971721)) (node (lf 7852679219) (lf 1044917583901753366) (lf 7852679219) (lf 7852679219)) (lf 774708756708950046))) (node (node (node (lf 1351813) (lf 688195) (lf 1351813) (lf 1351813)) (node (lf 12148170899) (lf 8265006136212335362102) (lf 12148170899) (lf 12148170899)) (node (lf 136354476007638) (lf 16846094384) (lf 136354476007638) (lf 136354476007638)) (node (lf 9187586568371679461560) (lf 118760544862278) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 783713206178758790) (lf 9150503881753393463326) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 11585104751533025017898) (lf 9298122895628379537484) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 843877) (lf 1130534364192292972) (lf 843877) (lf 843877)) (lf 3391773)) (node (node (lf 156136825323532) (lf 9371909852132142661672) (lf 156136825323532) (lf 156136825323532)) (node (lf 12953575609) (lf 1071941932593037320) (lf 12953575609) (lf 12953575609)) (node (lf 1117020816129425608) (lf 972867688995258382) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3473755)) (node (node (lf 127554691563656) (lf 819750795330633774) (lf 127554691563656) (lf 127554691563656)) (node (lf 14027432077) (lf 1071941933398343700) (lf 14027432077) (lf 14027432077)) (node (lf 112434676543674628493180980) (lf 891802890870849572) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (lf 900812295390167080))) (node (node (node (lf 13355835527) (lf 1144052854756982908) (lf 13355835527) (lf 13355835527)) (node (lf 134702591025317) (lf 1144014369366638646) (lf 134702591025317) (lf 134702591025317)) (node (lf 1826971) (lf 127555698122856) (lf 1826971) (lf 1826971)) (node (lf 14093884496544902529118) (lf 9076861048134287851600) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 14161191059) (lf 136350046027806) (lf 14161191059) (lf 14161191059)) (node (lf 9224227824150015983770) (lf 17046683726) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1089999768121016482) (lf 972867688592605192) (lf 1089999768121016482) (lf 1089999768121016482)) (lf 3309863)) (node (node (lf 303139) (lf 98967589650476) (lf 303139) (lf 303139)) (node (lf 47834058006599) (lf 101165472776204) (lf 47834058006599) (lf 47834058006599)) (node (lf 68726792478765) (lf 972886380693209102) (lf 68726792478765) (lf 68726792478765)) (lf 3244397)) (node (node (lf 59926672416805) (lf 11677581358) (lf 59926672416805) (lf 59926672416805)) (node (lf 44535523156041) (lf 1062934734277804054) (lf 44535523156041) (lf 44535523156041)) (node (lf 65428660084791) (lf 9076689887159191650340) (lf 65428660084791) (lf 65428660084791)) (lf 819750800632234030))) (node (node (node (lf 9597722763) (lf 6715398556030482104350) (lf 9597722763) (lf 9597722763)) (node (lf 11437512784544503578646) (lf 963875879145553984) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15101305037) (lf 1130533262130511942) (lf 15101305037) (lf 15101305037)) (lf 16711950529)) (node (node (lf 12080816260) (lf 7527055300772736909352) (lf 12080816260) (lf 12080816260)) (node (lf 16980091061) (lf 139653010145376) (lf 16980091061) (lf 16980091061)) (node (lf 16443547813) (lf 972891877848776712) (lf 16443547813) (lf 16443547813)) (lf 3506487)) (node (node (lf 125906229502117) (lf 7527172396562072010796) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729259986953) (lf 1107970729880502284) (lf 57729259986953) (lf 57729259986953)) (node (lf 9298226494919463764140) (lf 118759605043220) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3375485)) (node (node (lf 1062952877763625100) (lf 139649654702126) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 16309182611) (lf 1130531060825522212) (lf 16309182611) (lf 16309182611)) (node (lf 140204310323415) (lf 127550328537126) (lf 140204310323415) (lf 140204310323415)) (lf 1116991674574110772)))) (node (node (node (node (lf 1409359877) (lf 1135012667535679552) (lf 1409359877) (lf 1409359877)) (node (lf 35737416622125) (lf 12080283700) (lf 35737416622125) (lf 35737416622125)) (node (lf 118211661586583) (lf 130852286480422) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712130745) (lf 135252279214128) (lf 16712130745) (lf 16712130745))) (node (node (lf 25840603750407) (lf 100066161770526) (lf 25840603750407) (lf 25840603750407)) (node (lf 864792845495992488) (lf 112155823816780) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1585320401457348688) (lf 129756868862060) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3227913)) (node (node (lf 963870385950048390) (lf 109962437656616) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 17114325175) (lf 101165472743432) (lf 17114325175) (lf 17114325175)) (node (lf 66527500754985) (lf 1062968268711362572) (lf 66527500754985) (lf 66527500754985)) (lf 3359055)) (node (node (lf 57727112241161) (lf 138550008840236) (lf 57727112241161) (lf 57727112241161)) (node (lf 5302231115) (lf 1130493676355878932) (lf 5302231115) (lf 5302231115)) (node (lf 16577880243) (lf 972886381230080022) (lf 16577880243) (lf 16577880243)) (lf 86866653634590))) (node (node (node (lf 2617319431) (lf 139646433132611) (lf 2617319431) (lf 2617319431)) (node (lf 16308920467) (lf 918834385179476022) (lf 16308920467) (lf 16308920467)) (node (lf 778333) (lf 138004547862576) (lf 778333) (lf 778333)) (node (lf 1007723) (lf 135254427238518) (lf 1007723) (lf 1007723))) (node (node (lf 1171593) (lf 10603839518) (lf 1171593) (lf 1171593)) (node (lf 1548443) (lf 136353133035596) (lf 1548443) (lf 1548443)) (node (lf 843811) (lf 1108015258960576620) (lf 843811) (lf 843811)) (lf 3522845)) (node (node (lf 1288063580368977934) (lf 136350717116456) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 581699) (lf 1107970729612066824) (lf 581699) (lf 581699)) (node (lf 1117020816129196200) (lf 9002749776382260445198) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3440993)) (node (node (lf 1400875) (lf 9297978763947629002798) (lf 1400875) (lf 1400875)) (node (lf 8707854109071898132620) (lf 1130493676490096662) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 136905641205941) (lf 1071946878650023972) (lf 136905641205941) (lf 136905641205941)) (lf 1134999476013858856))) (node (node (node (lf 2751537159) (lf 7379454321087469649950) (lf 2751537159) (lf 2751537159)) (node (lf 9002857885867424759972) (lf 9371954895824997842998) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 2056395) (lf 130854233006190) (lf 2056395) (lf 2056395)) (node (lf 17114718431) (lf 9076861061328427384936) (lf 17114718431) (lf 17114718431))) (node (node (lf 1220629) (lf 9372080983420424912926) (lf 1220629) (lf 1220629)) (node (lf 532541) (lf 1144031961552699476) (lf 532541) (lf 532541)) (node (lf 7047258149) (lf 118756382916616) (lf 7047258149) (lf 7047258149)) (lf 3391789)) (node (node (lf 1400995) (lf 819749695819005996) (lf 1400995) (lf 1400995)) (node (lf 98531217821735768159698950) (lf 936833944040112140) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13429720636300764741676) (lf 1071975468100337678) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3178869)) (node (node (lf 59926403915789) (lf 963865983540953134) (lf 59926403915789) (lf 59926403915789)) (node (lf 1513262256791076940) (lf 1130538756467507222) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 140204444672243) (lf 9002947946860493013028) (lf 140204444672243) (lf 140204444672243)) (lf 1008901984982138926))) (node (node (node (lf 3020005387) (lf 8264925058224903012382) (lf 3020005387) (lf 3020005387)) (node (lf 135802102669463) (lf 963875879145603136) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510338135) (lf 1130537660177088582) (lf 6510338135) (lf 6510338135)) (lf 139654889996480)) (node (node (lf 5838659603) (lf 9371729708147047514152) (lf 5838659603) (lf 5838659603)) (node (lf 4362592311) (lf 139654889193596) (lf 4362592311) (lf 4362592311)) (node (lf 7986815079) (lf 9076861008551869251592) (lf 7986815079) (lf 7986815079)) (lf 3506491)) (node (node (lf 8412526037914533249156) (lf 112161729380396) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15638012103) (lf 1130493675953225742) (lf 15638012103) (lf 15638012103)) (node (lf 69826438291503) (lf 738672804811276310) (lf 69826438291503) (lf 69826438291503)) (lf 3506557)) (node (node (lf 61026184060967) (lf 7896026217641687826484) (lf 61026184060967) (lf 61026184060967)) (node (lf 12544308438262509879316) (lf 1130537657895387172) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 9372063017957968363734) (lf 127555697704998) (lf 9372063017957968363734) (lf 9372063017957968363734)) (lf 864791194952532022))))) (node (node (node (node (node (lf 1106053) (lf 1116992774085738550) (lf 1106053) (lf 1106053)) (node (lf 61026049777679) (lf 864790090139303988) (lf 61026049777679) (lf 61026049777679)) (node (lf 65427317907527) (lf 16845832230) (lf 65427317907527) (lf 65427317907527)) (node (lf 9372058511608756486326) (lf 118761215098918) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 9887797121270128132100) (lf 7527082316872943042590) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1107989974287310998) (lf 117660629778496) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 8523604055) (lf 1044949473161969744) (lf 8523604055) (lf 8523604055)) (lf 3219847)) (node (node (lf 47832447049751) (lf 100066832859176) (lf 47832447049751) (lf 47832447049751)) (node (lf 4228309023) (lf 1130481580922486792) (lf 4228309023) (lf 4228309023)) (node (lf 7986798663) (lf 828752500785184780) (lf 7986798663) (lf 7986798663)) (lf 3506497)) (node (node (lf 88858040197222780681601030) (lf 11543363628) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 128106595147913) (lf 891797947900542990) (lf 128106595147913) (lf 128106595147913)) (node (lf 139654017663206) (lf 8560027923010472411158) (lf 139654017663206) (lf 139654017663206)) (lf 3473791))) (node (node (node (lf 10000343173) (lf 1144026466477916236) (lf 10000343173) (lf 10000343173)) (node (lf 1369129474381414440) (lf 9371954894725486215220) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 8191327264458147414166) (lf 12349300784) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16712114361) (lf 1062963868517138480) (lf 16712114361) (lf 16712114361))) (node (node (lf 9961593105863866925062) (lf 105563719991326) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 516157) (lf 1144026463994495052) (lf 516157) (lf 516157)) (node (lf 193520556802128) (lf 138005219836022) (lf 193520556802128) (lf 193520556802128)) (lf 3244301)) (node (node (lf 18790662164) (lf 11274928168) (lf 18790662164) (lf 18790662164)) (node (lf 1581121) (lf 1130517864806744072) (lf 1581121) (lf 1581121)) (node (lf 13282196222757233557544) (lf 675618012652552206) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 3391829)) (node (node (lf 10920940888539839889416) (lf 810743596075876398) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 59928820162573) (lf 891797948303196180) (lf 59928820162573) (lf 59928820162573)) (node (lf 68727597867109) (lf 101166075920420) (lf 68727597867109) (lf 68727597867109)) (lf 1144003926154002462))) (node (node (node (lf 2617434119) (lf 1117015863829921888) (lf 2617434119) (lf 2617434119)) (node (lf 11363716799950764785684) (lf 12214452278) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1827037) (lf 135250333057072) (lf 1827037) (lf 1827037)) (node (lf 2072701) (lf 1071975471858434118) (lf 2072701) (lf 2072701))) (node (node (lf 114358739894408) (lf 1134993975838146590) (lf 114358739894408) (lf 114358739894408)) (node (lf 2056383) (lf 138546787287118) (lf 2056383) (lf 2056383)) (node (lf 1876131) (lf 1130538762775740532) (lf 1876131) (lf 1876131)) (lf 3178789)) (node (node (lf 10671546511) (lf 783720898799976492) (lf 10671546511) (lf 10671546511)) (node (lf 15369609349) (lf 698140415009931276) (lf 15369609349) (lf 15369609349)) (node (lf 16040960235) (lf 1044913185855160334) (lf 16040960235) (lf 16040960235)) (lf 3309923)) (node (node (lf 11745452171) (lf 105564793733166) (lf 11745452171) (lf 11745452171)) (node (lf 61028331806735) (lf 138001058545686) (lf 61028331806735) (lf 61028331806735)) (node (lf 1135041812513980596) (lf 118759605174308) (lf 1135041812513980596) (lf 1135041812513980596)) (lf 94568939372588))) (node (node (node (lf 13490004103) (lf 9371702681051725103134) (lf 13490004103) (lf 13490004103)) (node (lf 1499191) (lf 918839882737614912) (lf 1499191) (lf 1499191)) (node (lf 8389402717) (lf 936857584546742342) (lf 8389402717) (lf 8389402717)) (lf 17114833089)) (node (node (lf 696341) (lf 774711500119310376) (lf 696341) (lf 696341)) (node (lf 499757) (lf 17046683732) (lf 499757) (lf 499757)) (node (lf 16443580645) (lf 891813890416492552) (lf 16443580645) (lf 16443580645)) (lf 3244337)) (node (node (lf 88255274378863047984037892) (lf 864785691690139692) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 117661167575174) (lf 1130531059214909452) (lf 117661167575174) (lf 117661167575174)) (node (lf 139104127590573) (lf 7305649324896429572116) (lf 139104127590573) (lf 139104127590573)) (lf 3277175)) (node (node (lf 130304812884133) (lf 117659421818926) (lf 130304812884133) (lf 130304812884133)) (node (lf 15101206733) (lf 137999715532836) (lf 15101206733) (lf 15101206733)) (node (lf 140204444672183) (lf 9003056033251550101540) (lf 140204444672183) (lf 140204444672183)) (lf 1144009973803499566)))) (node (node (node (node (lf 1204359) (lf 105564055650368) (lf 1204359) (lf 1204359)) (node (lf 91277957943850287122137102) (lf 7896125296833490157620) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 119311441748167) (lf 138002668584998) (lf 119311441748167) (lf 119311441748167)) (node (lf 1693419988264583272) (lf 130856380121126) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 11610988677) (lf 98966650126366) (lf 11610988677) (lf 11610988677)) (node (lf 136901614297269) (lf 139650862661696) (lf 136901614297269) (lf 136901614297269)) (node (lf 8523603999) (lf 1071971070926241872) (lf 8523603999) (lf 8523603999)) (lf 3416479)) (node (node (lf 100615985488007) (lf 105564391079976) (lf 100615985488007) (lf 100615985488007)) (node (lf 8523341855) (lf 1130485978969063432) (lf 8523341855) (lf 8523341855)) (node (lf 16577798375) (lf 8560027917512914272268) (lf 16577798375) (lf 16577798375)) (lf 3211591)) (node (node (lf 88859811120685952352403462) (lf 1144008871808499756) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15638143177) (lf 118757658837006) (lf 15638143177) (lf 15638143177)) (node (lf 1144045712696983726) (lf 891795194289455126) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 105564055560256))) (node (node (node (lf 1155205) (lf 123156241842260) (lf 1155205) (lf 1155205)) (node (lf 7717969971) (lf 7527136373262611120182) (lf 7717969971) (lf 7717969971)) (node (lf 9076798001593970114710) (lf 114359611818032) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712016057) (lf 130856380121136) (lf 16712016057) (lf 16712016057))) (node (node (lf 10671480967) (lf 7896125284738862252062) (lf 10671480967) (lf 10671480967)) (node (lf 516139) (lf 1144026463994544204) (lf 516139) (lf 516139)) (node (lf 15101272273) (lf 1130534363923857512) (lf 15101272273) (lf 15101272273)) (lf 3424537)) (node (node (lf 1269907) (lf 1144006672785244200) (lf 1269907) (lf 1269907)) (node (lf 1441187619047702576) (lf 1130531058946473992) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 136904835899561) (lf 828752500919402510) (lf 136904835899561) (lf 136904835899561)) (lf 3490135)) (node (node (lf 128105521160329) (lf 9371756733043346669614) (lf 128105521160329) (lf 128105521160329)) (node (lf 13758980237) (lf 1130531059751780372) (lf 13758980237) (lf 13758980237)) (node (lf 68727329169461) (lf 1044925280483065892) (lf 68727329169461) (lf 68727329169461)) (lf 783718705078321192))) (node (node (node (lf 10134560903) (lf 16912769148) (lf 10134560903) (lf 10134560903)) (node (lf 103916265447589) (lf 1008906378532257846) (lf 103916265447589) (lf 103916265447589)) (node (lf 1827027) (lf 138002669437008) (lf 1827027) (lf 1827027)) (node (lf 16980549821) (lf 1071975472529522768) (lf 16980549821) (lf 16980549821))) (node (node (lf 5570207763) (lf 123155906297886) (lf 5570207763) (lf 5570207763)) (node (lf 1400987) (lf 15033172046) (lf 1400987) (lf 1400987)) (node (lf 1990891) (lf 738665108900970504) (lf 1990891) (lf 1990891)) (lf 3162407)) (node (node (lf 1843393) (lf 9371729710346070769708) (lf 1843393) (lf 1843393)) (node (lf 15302459524) (lf 137998104838156) (lf 15302459524) (lf 15302459524)) (node (lf 9224444023324234301610) (lf 1044913185855242254) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3309929)) (node (node (lf 24741897609229) (lf 9371864819434403758126) (lf 24741897609229) (lf 24741897609229)) (node (lf 100949364644900102929465358) (lf 138003206029334) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 69827109511223) (lf 972886382169604132) (lf 69827109511223) (lf 69827109511223)) (lf 11544059948))) (node (node (node (lf 13490266249) (lf 94568603549726) (lf 13490266249) (lf 13490266249)) (node (lf 65424633159703) (lf 9298077853035035983936) (lf 65424633159703) (lf 65424633159703)) (node (lf 8389369933) (lf 1044943975603830854) (lf 8389369933) (lf 8389369933)) (lf 16980582625)) (node (node (lf 10000416900) (lf 9371720700947792756776) (lf 10000416900) (lf 10000416900)) (node (lf 12953559213) (lf 139652339056726) (lf 12953559213) (lf 12953559213)) (node (lf 1941733) (lf 1062950676256882696) (lf 1941733) (lf 1941733)) (lf 3359031)) (node (node (lf 99517145063557) (lf 9150449846254446313516) (lf 99517145063557) (lf 99517145063557)) (node (lf 1646665) (lf 1130534357749841932) (lf 1646665) (lf 1646665)) (node (lf 1135037413930598572) (lf 1044916484390125588) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3539321)) (node (node (lf 1062944631225090188) (lf 123156980039726) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 7718232147) (lf 118758262923300) (lf 7718232147) (lf 7718232147)) (node (lf 140204310421719) (lf 108856349163558) (lf 140204310421719) (lf 140204310421719)) (lf 963869287243235380)))) (node (node (node (node (lf 729663413244969092) (lf 12885450816) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 130853629149326) (lf 12080234548) (lf 130853629149326) (lf 130853629149326)) (node (lf 119311441649815) (lf 138004279394342) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905775554745) (lf 14497022000) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1171471) (lf 819741999237611550) (lf 1171471) (lf 1171471)) (node (lf 106115288703145) (lf 13422461000) (lf 106115288703145) (lf 106115288703145)) (node (lf 14967038111) (lf 1130538760359821392) (lf 14967038111) (lf 14967038111)) (lf 3547567)) (node (node (lf 819742003734659206) (lf 900812290088566824) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 17114341567) (lf 137997836402696) (lf 17114341567) (lf 17114341567)) (node (lf 16577781959) (lf 972891878117212172) (lf 16577781959) (lf 16577781959)) (lf 3342663)) (node (node (lf 57727112241189) (lf 9371909854331165917228) (lf 57727112241189) (lf 57727112241189)) (node (lf 128107668906121) (lf 1071941932995690510) (lf 128107668906121) (lf 128107668906121)) (node (lf 16577896691) (lf 936849887629803542) (lf 16577896691) (lf 16577896691)) (lf 810737553727979550))) (node (node (node (lf 1105927) (lf 136350381572180) (lf 1105927) (lf 1105927)) (node (lf 16308936883) (lf 105565330604086) (lf 16308936883) (lf 16308936883)) (node (lf 136354006221000) (lf 127553751547952) (lf 136354006221000) (lf 136354006221000)) (node (lf 2056315) (lf 118761215950928) (lf 2056315) (lf 2056315))) (node (node (lf 9597722761) (lf 9298077834343338311710) (lf 9597722761) (lf 9597722761)) (node (lf 1564861) (lf 123158993305676) (lf 1564861) (lf 1564861)) (node (lf 876645) (lf 1099008061853302892) (lf 876645) (lf 876645)) (lf 3440925)) (node (node (lf 156136825651220) (lf 123156577386536) (lf 156136825651220) (lf 156136825651220)) (node (lf 1581247) (lf 1130534357481406472) (lf 1581247) (lf 1581247)) (node (lf 1117020816129425576) (lf 8560027918612425900046) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3318163)) (node (node (lf 1044936279962452104) (lf 7896026214343152943150) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 15906611405) (lf 1130534358286712852) (lf 15906611405) (lf 15906611405)) (node (lf 136905641320629) (lf 936838887815643172) (lf 136905641320629) (lf 136905641320629)) (lf 92369916166184))) (node (node (node (lf 13355901063) (lf 1144052852273938499) (lf 13355901063) (lf 13355901063)) (node (lf 134702591025301) (lf 117659958689846) (lf 134702591025301) (lf 134702591025301)) (node (lf 1728715) (lf 138004280049768) (lf 1728715) (lf 1728715)) (node (lf 14093884496544902398014) (lf 1071984269159415912) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 12013723795) (lf 138549069316126) (lf 12013723795) (lf 12013723795)) (node (lf 1548349) (lf 1144052852273938510) (lf 1548349) (lf 1548349)) (node (lf 1876069) (lf 74770012225544) (lf 1876069) (lf 1876069)) (lf 3326247)) (node (node (lf 319523) (lf 9297969755648862617644) (lf 319523) (lf 319523)) (node (lf 98530627489893313900199942) (lf 138001058463756) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 68726792429645) (lf 972891878251429902) (lf 68726792429645) (lf 68726792429645)) (lf 3162479)) (node (node (lf 33538393350157) (lf 1116988373153202222) (lf 33538393350157) (lf 33538393350157)) (node (lf 53331750412365) (lf 1071941933532561430) (lf 53331750412365) (lf 53331750412365)) (node (lf 69826975031351) (lf 972891879727824932) (lf 69826975031351) (lf 69826975031351)) (lf 864786796906020910))) (node (node (node (lf 11476787339) (lf 783713201815928862) (lf 11476787339) (lf 11476787339)) (node (lf 11437512780695877238806) (lf 12885540928) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 16980386013) (lf 1071965573368102982) (lf 16980386013) (lf 16980386013)) (lf 139654890193120)) (node (node (lf 1237015) (lf 783718699374067752) (lf 1237015) (lf 1237015)) (node (lf 16980091053) (lf 9372063005305799114848) (lf 16980091053) (lf 16980091053)) (node (lf 1876133) (lf 1044953869933412360) (lf 1876133) (lf 1876133)) (lf 3359035)) (node (node (lf 6641602578041397330052) (lf 900814489111822380) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 57729796874249) (lf 1130538755796418572) (lf 57729796874249) (lf 57729796874249)) (node (lf 1135037413527748780) (lf 1044936278552674324) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 3391869)) (node (node (lf 1433647) (lf 9372062977818008420398) (lf 1433647) (lf 1433647)) (node (lf 133055269986450) (lf 1062939682415673380) (lf 133055269986450) (lf 133055269986450)) (node (lf 140204310323383) (lf 108863999754278) (lf 140204310323383) (lf 140204310323383)) (lf 1135006073083625524)))) (node (node (node (node (lf 2483101701) (lf 1144019869408149568) (lf 2483101701) (lf 2483101701)) (node (lf 35737416622121) (lf 117659824472116) (lf 35737416622121) (lf 35737416622121)) (node (lf 135804653068487) (lf 138004682096678) (lf 135804653068487) (lf 135804653068487)) (node (lf 136905775456441) (lf 118760543928368) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 43432789794823) (lf 9150404802561591132190) (lf 43432789794823) (lf 43432789794823)) (node (lf 1116998273120780468) (lf 963882476215320652) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1585320401457348688) (lf 138004548747372) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3260681)) (node (node (lf 963870386419851398) (lf 9150485872852442087464) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 12819226783) (lf 138001058430984) (lf 12819226783) (lf 12819226783)) (node (lf 13282196222757368004648) (lf 9076861010750892507148) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3457359)) (node (node (lf 26940786647049) (lf 139649520484396) (lf 26940786647049) (lf 26940786647049)) (node (lf 15772262603) (lf 85222083575828) (lf 15772262603) (lf 15772262603)) (node (lf 9224480056519836713138) (lf 972891878788300822) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 89620801552414))) (node (node (node (lf 4764803079) (lf 14362632278) (lf 4764803079) (lf 4764803079)) (node (lf 1482805) (lf 7896125297933001785398) (lf 1482805) (lf 1482805)) (node (lf 761939) (lf 130852286480432) (lf 761939) (lf 761939)) (node (lf 2072827) (lf 1108015263054217324) (lf 2072827) (lf 2072827))) (node (node (lf 14026924169) (lf 1116979577060179998) (lf 14026924169) (lf 14026924169)) (node (lf 2056381) (lf 138552156323916) (lf 2056381) (lf 2056381)) (node (lf 106994141370981130044981282) (lf 1130538762238869612) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3359007)) (node (node (lf 1288081172555022350) (lf 138549740404776) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 614467) (lf 1130538755527983112) (lf 614467) (lf 614467)) (node (lf 1117020815994978472) (lf 9076536752677232869390) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3490145)) (node (node (lf 3154485291) (lf 9371765740242601426990) (lf 3154485291) (lf 3154485291)) (node (lf 44535523139655) (lf 85222217793558) (lf 44535523139655) (lf 44535523139655)) (node (lf 139104664461493) (lf 1098968476816900132) (lf 139104664461493) (lf 139104664461493)) (lf 810742501865848876))) (node (node (node (lf 4899020807) (lf 756691604454309918) (lf 4899020807) (lf 4899020807)) (node (lf 9002857885867424759956) (lf 138550679928886) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1663131) (lf 138004682702958) (lf 1663131) (lf 1663131)) (node (lf 17114718399) (lf 9076870070726705397868) (lf 17114718399) (lf 17114718399))) (node (node (lf 172051) (lf 6420241649148895789096) (lf 172051) (lf 172051)) (node (lf 8389140541) (lf 15033172052) (lf 8389140541) (lf 8389140541)) (node (lf 7852630117) (lf 101164196954120) (lf 7852630117) (lf 7852630117)) (lf 3359023)) (node (node (lf 1466531) (lf 100067101294636) (lf 1466531) (lf 1466531)) (node (lf 127008023060679) (lf 1130517865075179532) (lf 127008023060679) (lf 127008023060679)) (node (lf 139104127639757) (lf 1108004265119367182) (lf 139104127639757) (lf 139104127639757)) (lf 3195253)) (node (node (lf 90673421238059478307651620) (lf 1008901980485746734) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1513262256791076936) (lf 90170355662884) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 136905775538391) (lf 9076734923155465437220) (lf 136905775538391) (lf 136905775538391)) (lf 11678277678))) (node (node (node (lf 5167489035) (lf 95668115193886) (lf 5167489035) (lf 5167489035)) (node (lf 855785096552530070) (lf 1008911876090396736) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 6510338127) (lf 1107994370387132486) (lf 6510338127) (lf 6510338127)) (lf 139654621561024)) (node (node (lf 2080563207) (lf 7379508369780556333096) (lf 2080563207) (lf 2080563207)) (node (lf 4362592303) (lf 10402881584) (lf 4362592303) (lf 4362592303)) (node (lf 7047274567) (lf 6051171644292049518604) (lf 7047274567) (lf 7047274567)) (lf 3350935)) (node (node (lf 8412526040113556504708) (lf 9150503889449974857772) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13490512009) (lf 85221680922638) (lf 13490512009) (lf 13490512009)) (node (lf 69826438094895) (lf 738672805482364950) (lf 69826438094895) (lf 69826438094895)) (lf 3539325)) (node (node (lf 61026184060943) (lf 8264961099116549947444) (lf 61026184060943) (lf 61026184060943)) (node (lf 1531287650685304852) (lf 1107975678689460260) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 9372063017957968363702) (lf 129754720993318) (lf 9372063017957968363702) (lf 9372063017957968363702)) (lf 900819991971561526))))) (node (node (node (node (node (lf 1138821) (lf 1135007172595253302) (lf 1138821) (lf 1138821)) (node (lf 91277957943850287122169894) (lf 7896071253637961613364) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 65426780905495) (lf 108862053597222) (lf 65426780905495) (lf 65426780905495)) (node (lf 2039929) (lf 1044949469739221030) (lf 2039929) (lf 2039929))) (node (node (lf 11610988683) (lf 810734799580200990) (lf 11610988683) (lf 11610988683)) (node (lf 1107989974220161174) (lf 123158187999296) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 6376054815) (lf 1130531063778312272) (lf 6376054815) (lf 6376054815)) (lf 3260675)) (node (node (lf 100615985488019) (lf 9371765736944066543656) (lf 100615985488019) (lf 100615985488019)) (node (lf 8523341879) (lf 698139315229851656) (lf 8523341879) (lf 8523341879)) (node (lf 7986798631) (lf 7305649320498383061004) (lf 7986798631) (lf 7986798631)) (lf 3522881)) (node (node (lf 88859811120685952419553314) (lf 963864884029325356) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 14564335817) (lf 1130512367651176462) (lf 14564335817) (lf 14564335817)) (node (lf 131407344877742) (lf 82466593619990) (lf 131407344877742) (lf 131407344877742)) (lf 3506559))) (node (node (node (lf 11074084997) (lf 10939433038) (lf 11074084997) (lf 11074084997)) (node (lf 1466419) (lf 136351522422836) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061571222) (lf 16845832240) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 136905641238713) (lf 1071971067906097200) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 9961593105864873598982) (lf 9150449838557864919070) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 499763) (lf 963882476215369804) (lf 499763) (lf 499763)) (node (lf 1843423) (lf 1062977065811017832) (lf 1843423) (lf 1843423)) (lf 3211535)) (node (node (lf 18790662152) (lf 1008898681950863400) (lf 18790662152) (lf 18790662152)) (node (lf 1441187619047702576) (lf 118757658787848) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 136904835915977) (lf 972859992413749262) (lf 136904835915977) (lf 136904835915977)) (lf 3424597)) (node (node (lf 101716168319113) (lf 7896017207143898185774) (lf 101716168319113) (lf 101716168319113)) (node (lf 100344827939109294114947084) (lf 1130512368053829652) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68727597867093) (lf 891802890870767652) (lf 68727597867093) (lf 68727597867093)) (lf 1144001175226966046))) (node (node (node (lf 4764917767) (lf 1135030262339436640) (lf 4764917767) (lf 4764917767)) (node (lf 11363716799950764670996) (lf 1116992771199713334) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 1810643) (lf 138005219033136) (lf 1810643) (lf 1810643)) (node (lf 14020088513050675216444) (lf 9076861042636729712710) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1204243) (lf 1144001175227105310) (lf 1204243) (lf 1204243)) (node (lf 1466539) (lf 139646433132622) (lf 1466539) (lf 1466539)) (node (lf 1925351) (lf 972854494452875272) (lf 1925351) (lf 1925351)) (lf 3195173)) (node (node (lf 8191210140077751713934) (lf 95669054717996) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 15302492360) (lf 738675560435449868) (lf 15302492360) (lf 15302492360)) (node (lf 15906726059) (lf 101164599607310) (lf 15906726059) (lf 15906726059)) (lf 3178857)) (node (node (lf 15772016811) (lf 918829986730311726) (lf 15772016811) (lf 15772016811)) (node (lf 43435743043599) (lf 891797948437413910) (lf 43435743043599) (lf 43435743043599)) (node (lf 2023543) (lf 1044936279626416164) (lf 2023543) (lf 2023543)) (lf 94568939421740))) (node (node (node (lf 110512261111943) (lf 7527046288075924013086) (lf 110512261111943) (lf 110512261111943)) (node (lf 30239992635415) (lf 7896125303430559924288) (lf 30239992635415) (lf 30239992635415)) (node (lf 794717) (lf 1130517868967493702) (lf 794717) (lf 794717)) (lf 17114800353)) (node (node (lf 5704687637) (lf 8264916056523206393896) (lf 5704687637) (lf 5704687637)) (node (lf 8389107757) (lf 1144052852273938516) (lf 8389107757) (lf 8389107757)) (node (lf 1908965) (lf 936849886690279432) (lf 1908965) (lf 1908965)) (lf 3309873)) (node (node (lf 88255274414891845003001860) (lf 864785692092792876) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 126457260597382) (lf 1062934733606715404) (lf 126457260597382) (lf 126457260597382)) (node (lf 130307497500845) (lf 7674584206371291693076) (lf 130307497500845) (lf 130307497500845)) (lf 3342711)) (node (node (lf 130303739076749) (lf 9150548926545760272430) (lf 130303739076749) (lf 130303739076749)) (node (lf 15101206729) (lf 138001058660388) (lf 15101206729) (lf 15101206729)) (node (lf 136905775440087) (lf 9076843009546522525732) (lf 136905775440087) (lf 136905775440087)) (lf 819754099167117364)))) (node (node (node (node (lf 1335431) (lf 105564055699520) (lf 1335431) (lf 1335431)) (node (lf 131403384971407) (lf 112162266251316) (lf 131403384971407) (lf 131403384971407)) (node (lf 122610110881991) (lf 14496784422) (lf 122610110881991) (lf 122610110881991)) (node (lf 206716307161192) (lf 1108015258624950310) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 13758472325) (lf 9371756724247253647390) (lf 13758472325) (lf 13758472325)) (node (lf 106115288719529) (lf 9372062987713613070400) (lf 106115288719529) (lf 106115288719529)) (node (lf 15101321431) (lf 1130534362313244752) (lf 15101321431) (lf 15101321431)) (lf 3449251)) (node (node (lf 118208171532423) (lf 9150449844055423057960) (lf 118208171532423) (lf 118208171532423)) (node (lf 12953575607) (lf 738675560167014408) (lf 12953575607) (lf 12953575607)) (node (lf 15638257863) (lf 936825693676109836) (lf 15638257863) (lf 15638257863)) (lf 3227975)) (node (node (lf 1384489) (lf 117659287601196) (lf 1384489) (lf 1384489)) (node (lf 14564270217) (lf 138003205963790) (lf 14564270217) (lf 14564270217)) (node (lf 1990771) (lf 936831191234248726) (lf 1990771) (lf 1990771)) (lf 136350381572163))) (node (node (node (lf 11074183301) (lf 688163) (lf 11074183301) (lf 11074183301)) (node (lf 92487031301390908245950482) (lf 864791189248278582) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 123709622509769) (lf 138002668585008) (lf 123709622509769) (lf 123709622509769)) (node (lf 16711884985) (lf 135254426697776) (lf 16711884985) (lf 16711884985))) (node (node (lf 11745222791) (lf 8265060166213724373022) (lf 11745222791) (lf 11745222791)) (node (lf 1007679) (lf 117661435084876) (lf 1007679) (lf 1007679)) (node (lf 1843417) (lf 1108013062084804712) (lf 1843417) (lf 1843417)) (lf 3490073)) (node (node (lf 1269899) (lf 117659019165736) (lf 1269899) (lf 1269899)) (node (lf 175926223028272) (lf 1062934733338279944) (lf 175926223028272) (lf 175926223028272)) (node (lf 128108474212521) (lf 7305649321597894688782) (lf 128108474212521) (lf 128108474212521)) (lf 3359067)) (node (node (lf 101166412497032) (lf 7527091332868290822190) (lf 101166412497032) (lf 101166412497032)) (node (lf 14832771277) (lf 1062934734143586324) (lf 14832771277) (lf 14832771277)) (node (lf 112434676557187077582389300) (lf 1107975676205776932) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (lf 810740302842593320))) (node (node (node (lf 13355786375) (lf 17046986878) (lf 13355786375) (lf 13355786375)) (node (lf 134702859493557) (lf 12214501430) (lf 134702859493557) (lf 134702859493557)) (node (lf 1827019) (lf 14497022107) (lf 1827019) (lf 1827019)) (node (lf 9335178535360133824700) (lf 1098997070293794896) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 3422740499) (lf 9150593953745941037086) (lf 3422740499) (lf 3422740499)) (node (lf 2056363) (lf 16643981390) (lf 2056363) (lf 2056363)) (node (lf 1925283) (lf 828752500516749320) (lf 1925283) (lf 1925283)) (lf 3211559)) (node (node (lf 15033958558) (lf 7527082324569524437036) (lf 15033958558) (lf 15033958558)) (node (lf 15302492292) (lf 85221546786828) (lf 15302492292) (lf 15302492292)) (node (lf 1941613) (lf 1062927584633159694) (lf 1941613) (lf 1941613)) (lf 3342697)) (node (node (lf 59926403964941) (lf 95663149400110) (lf 59926403964941) (lf 59926403964941)) (node (lf 100949364644899552838074382) (lf 1044920335768289302) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 66528440279127) (lf 8560181053094384680996) (lf 66528440279127) (lf 66528440279127)) (lf 1116987276527599660))) (node (node (node (lf 900812293645844612) (lf 9297933719155262193694) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 11437260579116744491030) (lf 9371864829330008408128) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 761933) (lf 1130531063107223622) (lf 761933) (lf 761933)) (lf 16980582593)) (node (node (lf 12080816274) (lf 7084333443002902364200) (lf 12080816274) (lf 12080816274)) (node (lf 16980123837) (lf 136354475212896) (lf 16980123837) (lf 16980123837)) (node (lf 15906676901) (lf 1071957875511640072) (lf 15906676901) (lf 15906676901)) (lf 3408183)) (node (node (lf 125906229469349) (lf 9298023798844391161900) (lf 125906229469349) (lf 125906229469349)) (node (lf 57729796874311) (lf 1098963530625744908) (lf 57729796874311) (lf 57729796874311)) (node (lf 1067481769849749676) (lf 891813891221798932) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3187075)) (node (node (lf 1062952877763674252) (lf 136351119769646) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 16309215443) (lf 138003206144036) (lf 16309215443) (lf 16309215443)) (node (lf 140204310421687) (lf 114354578391078) (lf 140204310421687) (lf 140204310421687)) (lf 1008905283517022260)))) (node (node (node (node (lf 1089541) (lf 1116998271643877440) (lf 1089541) (lf 1089541)) (node (lf 1071961176664260750) (lf 1144013269854961716) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 135804250415255) (lf 129752774836262) (lf 135804250415255) (lf 135804250415255)) (node (lf 16712130793) (lf 127555697705008) (lf 16712130793) (lf 16712130793))) (node (node (lf 25840603750411) (lf 7896026205547059920926) (lf 25840603750411) (lf 25840603750411)) (node (lf 136902151184565) (lf 117661166649416) (lf 136902151184565) (lf 136902151184565)) (node (lf 17114587295) (lf 127557845606504) (lf 17114587295) (lf 17114587295)) (lf 3178761)) (node (node (lf 963857191810515078) (lf 7896107275837910876200) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12819292335) (lf 85221278351368) (lf 12819292335) (lf 12819292335)) (node (lf 1108016365787996358) (lf 8707800028486463782924) (lf 1108016365787996358) (lf 1108016365787996358)) (lf 3391821)) (node (node (lf 26940786663433) (lf 123156845821996) (lf 26940786663433) (lf 26940786663433)) (node (lf 8560262142083443769480) (lf 1130534357884059662) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16443662547) (lf 118759605059606) (lf 16443662547) (lf 16443662547)) (lf 819744752982736926))) (node (node (node (lf 1006706695) (lf 138549404860500) (lf 1006706695) (lf 1006706695)) (node (lf 12282388627) (lf 9371810780636921724982) (lf 12282388627) (lf 12282388627)) (node (lf 1117015867454570696) (lf 138004279394352) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 1024123) (lf 127557845844072) (lf 1024123) (lf 1024123))) (node (node (lf 1171597) (lf 86867056377886) (lf 1171597) (lf 1171597)) (node (lf 1548467) (lf 9150593979034708475980) (lf 1548467) (lf 1548467)) (node (lf 827459) (lf 1130537662727225452) (lf 827459) (lf 827459)) (lf 3473693)) (node (node (lf 156136825651212) (lf 9150593959243499175976) (lf 156136825651212) (lf 156136825651212)) (node (lf 1581245) (lf 1098963530357309448) (lf 1581245) (lf 1581245)) (node (lf 1049465172316979368) (lf 8707601871202370748430) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3375457)) (node (node (lf 127555698237576) (lf 8264961095818015064110) (lf 127555698237576) (lf 127555698237576)) (node (lf 14832738445) (lf 1130537656821645332) (lf 14832738445) (lf 14832738445)) (node (lf 139104664576181) (lf 118758262046756) (lf 139104664576181) (lf 139104664576181)) (lf 1008898686447255592))) (node (node (node (lf 891795199122014343) (lf 6346436652957855711262) (lf 891795199122014343) (lf 891795199122014343)) (node (lf 134702322458773) (lf 9371909859828724056118) (lf 134702322458773) (lf 134702322458773)) (node (lf 2056403) (lf 129754721378412) (lf 2056403) (lf 2056403)) (node (lf 14093884496544365527102) (lf 1108013066178445416) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 14161207443) (lf 139648580960286) (lf 14161207443) (lf 14161207443)) (node (lf 4362575925) (lf 14362001492) (lf 4362575925) (lf 4362575925)) (node (lf 7315726437) (lf 101164196872200) (lf 7315726437) (lf 7315726437)) (lf 3506473)) (node (node (lf 417827) (lf 7527091331768779194412) (lf 417827) (lf 417827)) (node (lf 98531217785703672605851654) (lf 891797947766325260) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 68726792429613) (lf 8781587005880947834894) (lf 68726792429613) (lf 68726792429613)) (lf 3285391)) (node (node (lf 59926672416781) (lf 1135002771931119662) (lf 59926672416781) (lf 59926672416781)) (node (lf 12396644407632502292552) (lf 1130534358420930582) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 113039213253971786519593014) (lf 8560226089090658467876) (lf 113039213253971786519593014) (lf 113039213253971786519593014)) (lf 900815593925050414))) (node (node (node (lf 7453250302387237781643) (lf 783713202218582046) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11437512784544503480342) (lf 1135012667535769664) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 16980353229) (lf 1130534361642156102) (lf 16980353229) (lf 16980353229)) (lf 139654890193088)) (node (node (lf 2080563219) (lf 8264925063722461151272) (lf 2080563219) (lf 2080563219)) (node (lf 1135012671898681516) (lf 9372081019704308629600) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1892455) (lf 1062968268442927112) (lf 1892455) (lf 1892455)) (lf 3391803)) (node (node (lf 8412526040113757855906) (lf 109962706092076) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 14027399367) (lf 698140415144149006) (lf 14027399367) (lf 14027399367)) (node (lf 1957999) (lf 972891878654083092) (lf 1957999) (lf 1957999)) (lf 3416479)) (node (node (lf 26941189349415) (lf 9372080992216517935150) (lf 26941189349415) (lf 26941189349415)) (node (lf 64327135158293) (lf 1130533259848810532) (lf 64327135158293) (lf 64327135158293)) (node (lf 140204310192311) (lf 114361557975078) (lf 140204310192311) (lf 140204310192311)) (lf 1135006070465912884)))) (node (node (node (node (lf 1409392645) (lf 112161125466188) (lf 1409392645) (lf 1409392645)) (node (lf 35737416605737) (lf 9371909858729212428340) (lf 35737416605737) (lf 35737416605737)) (node (lf 122609976533143) (lf 138005084799014) (lf 122609976533143) (lf 122609976533143)) (node (lf 136905775325369) (lf 1044943972181000240) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 43433863667727) (lf 9371765731446508404766) (lf 43433863667727) (lf 43433863667727)) (node (lf 1116994424628740264) (lf 13690847308) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 193520556818524) (lf 130856380489838) (lf 193520556818524) (lf 193520556818524)) (lf 3293449)) (node (node (lf 7896026205551422750854) (lf 9298059825442386935848) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 17114325167) (lf 891797947497889800) (lf 17114325167) (lf 17114325167)) (node (lf 13282128667113555558440) (lf 6051198666989325418510) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3178833)) (node (node (lf 57727649128485) (lf 9372062976718496792620) (lf 57727649128485) (lf 57727649128485)) (node (lf 13758980235) (lf 137998641709076) (lf 13758980235) (lf 13758980235)) (node (lf 2007157) (lf 1044953870872936470) (lf 2007157) (lf 2007157)) (lf 10940039198))) (node (node (node (lf 1543626759) (lf 1135024764781297750) (lf 1543626759) (lf 1543626759)) (node (lf 64324987297813) (lf 8265060179407863906358) (lf 64324987297813) (lf 64324987297813)) (node (lf 778323) (lf 138004682096688) (lf 778323) (lf 778323)) (node (lf 2089211) (lf 972891882009526342) (lf 2089211) (lf 2089211))) (node (node (lf 1712271) (lf 1144001175227056158) (lf 1712271) (lf 1712271)) (node (lf 1564851) (lf 139651667968076) (lf 1564851) (lf 1564851)) (node (lf 1892581) (lf 1130537662861443182) (lf 1892581) (lf 1892581)) (lf 3408159)) (node (node (lf 1288081174635470870) (lf 139649252048936) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 680003) (lf 698136016963354636) (lf 680003) (lf 680003)) (node (lf 1925227) (lf 78068547108878) (lf 1925227) (lf 1925227)) (lf 3514795)) (node (node (lf 11745468587) (lf 864786791201767470) (lf 11745468587) (lf 11745468587)) (node (lf 61028331806791) (lf 137998775926806) (lf 61028331806791) (lf 61028331806791)) (node (lf 1135043461982863588) (lf 1107975676205858852) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 819749701120606252))) (node (node (node (lf 4899282953) (lf 7895963155152276619294) (lf 4899282953) (lf 4899282953)) (node (lf 9002839869819446395028) (lf 139650191573046) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9224371956932425629850) (lf 138005085356148) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9408965512754617893054) (lf 9076897092324469669996) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 3556941843) (lf 6715389554328785485864) (lf 3556941843) (lf 3556941843)) (node (lf 4094074925) (lf 1144037459110920276) (lf 4094074925) (lf 4094074925)) (node (lf 7315693605) (lf 936823494652854280) (lf 7315693605) (lf 7315693605)) (lf 3457327)) (node (node (lf 1351717) (lf 9297978762848117375020) (lf 1351717) (lf 1351717)) (node (lf 118210990497927) (lf 118757658820620) (lf 118210990497927) (lf 118210990497927)) (node (lf 139104127639725) (lf 9076861011850404134926) (lf 139104127639725) (lf 139104127639725)) (lf 3277173)) (node (node (lf 90673421238059478307651596) (lf 11677630510) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1513262256791060552) (lf 137999715450916) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 136905775538359) (lf 1044953871812460580) (lf 136905775538359) (lf 136905775538359)) (lf 1116988376039227438))) (node (node (node (lf 3020005381) (lf 9297942726354516951070) (lf 3020005381) (lf 3020005381)) (node (lf 1107989974287311026) (lf 12885590080) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 8523620447) (lf 1130538759688732742) (lf 8523620447) (lf 8523620447)) (lf 138555109933248)) (node (node (lf 3691241495) (lf 7379517376979811090472) (lf 3691241495) (lf 3691241495)) (node (lf 4362592287) (lf 698134917183275016) (lf 4362592287) (lf 4362592287)) (node (lf 7047274535) (lf 6051207673089068548108) (lf 7047274535) (lf 7047274535)) (lf 3375425)) (node (node (lf 30239724216359) (lf 9298077842039919706156) (lf 30239724216359) (lf 30239724216359)) (node (lf 119311039013063) (lf 85221681004558) (lf 119311039013063) (lf 119311039013063)) (node (lf 13503516619794991923246) (lf 7305649325995941199894) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3359103)) (node (node (lf 25841409253391) (lf 100067638165556) (lf 25841409253391) (lf 25841409253391)) (node (lf 1531287651155091476) (lf 10402267174) (lf 1531287651155091476) (lf 1531287651155091476)) (node (lf 9372063017957968232630) (lf 130854232637478) (lf 9372063017957968232630) (lf 9372063017957968232630)) (lf 100066497511478))))))
set_option maxRecDepth 524288 in
private def p25777 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1bc00b80250046359c68480c9017636d469880a11b51163e2c78f44814314240248155067601c40fc8f4d0d161a2434186fd0e6a1dc438a86d30d4e0d640c6810501413ee628480490ecd3ede0528fb58d521c3a7d9c50d0a693ec622a844f08453ebe1638210844706241118f139e261b327d6c2b904213e6e1c88f9a9f3300b47cc4fab882e09ec08c4fa984f60a827d3c5410ab53d1e28783811e8d3e9626580149f470cec1368f531f063d967b287129f43138c016837b1f330ee41a54ed7876e0eb422f44198832117a3b3c33b0ece1b5229fc50d07023b5a25bcdd70a7e3e647c984b69f3f176c2694f9d8c9619da25bcecb1b9612dc2598dd5007a3dec1c680610d421d9e37e871506b2100421a453f9f3214fa3b0c6fd0ecd1d0e3b8874309791d6e3ad876f0ec13e6e27385389f3336a47cbc1971b693e1e12a85c29f0b139c7c2453f9bae3e1c29f4f958a8a15ba29fcdd71b523e4c29f4f7f8a8a161a29fcdcb0a7e174e7bd8dd48b1f0524150453f8a12055401e833b00c23c3c34c86a10d3e1dc437e87350e861c5436983591f0606240fa858f1bba174c25e853f0af23dfa2c7c50902aa06240fa833b0b1d3e4e6e18f758c6237522c7c50d1eea13342c784bd0af2161c6ec4f918b2a192c2df4f879f0e37527c7c4e706993e3635986be9f17071c1694f8982aa141c136818a9f0f143c1c083669f0b00c47bc4f8382aa14240c54f818cb237627bfcdd90a16161a7bec0611ef7005c2738f79871a0d327bbc1f903113dd619d81550a12062c1ac8265080218027b9c1f501653dc6063811a9edf16442ec4f559eaa1b52006c005001a03b27b6c4af08653dae30384171ed312bc21b4f6782060d627b2c7350da53d8e266858c9ec33be43a34f5f83f606227aec56d099a16fa782c145023110ae1be8f04885310a4226842a9eb7165427884d29eb313c47834f5784da098a7aac6fd0e9e14727a9c505080e0d627a8c7350d3d3d3e026806e850b1454027836885070a0c15f82849e9b00fc038800284c705541314f4b82aa07e40c480a11e931b44354c7630d513d1e20a83689e8b002400281149e87001408b426389fe01140c5425f84c60adc12f4f419cd204fa79fc41306c515d61c4811d89ce14ca08cc11d001a04622b8c575098215c279ec4fd0a413cee27a817c9e730c5c13e4f3781a2045a79ac6fd0e9d3a9e2768ea682cb054c01081db02c93cce06880f09e63034403980149e5f18fc31e86788c0716542e145ff8bfe13243014eb386223aca796c473069d1bc63b586f09e57144432c85fc9e531dc43ae4f2782b6070400a4f0f807a3c3a792c00f09a53c8e284835786760d5a790c33b00920d623afc7570ebd3c7e11882d29e3b0aec16681e89e3700c40764f198b161a5a786c3711e191b1e03086c70ee21a6278bc74b0dcb1d8c3724f158a3e06242c587469e271dbc3704f0d9e063c340304f119df21c7a787c33b06ae01843858f0d8ede1a5a785c37506de2c82784c1bf04211c9e3b587269e0f0e3c782c0290699166626986410b32117a781c33b02aa1b34385818b0ba20d62780c38d0a653bfe28585349dfb0acc37f87810de91dd617e83288d1b1dd43468efb8e72127a3b4c2db06551a3e34787689df31dbc3854ef782a6059277ac2110b0d165e32085969de71a9436445978b2e117a778c0d101d93ba6774849e9ddf0c1407f813e9ddb0c2404f81409da30bf47684eeb85ce15643244ee9865a03ce39e873f0e0903be077800901e53b9e0ac802709e6094c0d3817a9dcb00c41a44ee380061a163428682884301542104ee18efe1cda356c76b0d591086210851506d53b7e18f865e9dbb139c1a34edb89b6059276cc64d05a53b5e20983689dab08e41694ed3846209fa768c2dd06593b3e068811a8cbf18fc32f4ecd82b200cc00a4ecb86f63af2764c1bf03d11d563b787549d8f2e5c5ca845e9d8b13d4019834a9d871dc43634ec1847a0a7275fc41506fe0d9275ec50f06cd3ad620a837f06d101de09780768d7b3ad435e4ebb8aee085a75cc5450b09035606a81149d6f034408a4eb58f021cda759c1bf042d1a963b186a49d632ad43318abc8e371e0438d47538ec61d4a395c7810e551c7635987388d231a4438e46db8eee1b6a757ce710e711cb639f872c8de71cb439f86f29d5b0bb474a4eab8dd61dac35a4ea98b520b8c3234ea78a8a15b2752c6eb0ed61de2751c5110b0914f60df82128a7714ec25f853c9d43132426685849d3f12fc26085849d3b0cc43bd4e9b80f2153c74a4e998a2217f2747c2e11d1d3a5e0ad815d05a53a560df81ee9d270e7c22f4e918c7a0bd42b4864e9cf318dc73c4e8f8c6e11c42d486469d1b39ec1954e8b8e021ace3bb86b29d1339ec1944e8782d20bc40f44e8587d61022741c2491cfd3a061188e7f837e0bc41694e7d88e204d273dce710e0139e623886469cef13c41a647078d8a162e3b786cc8b131624263858a8d2b1a5438346df8eb21b7a73ac31f062219da36ec7810db939ce06880149ce31ddc3ba4e6f8dfe39b63c086bc9cd70504734c7870d871cfc361477f8f021dfa733c07903dd399617881ea917b0cb435cc77f0f021bfa349c47d090222f2198c6930d710cbe19882a5065d398e23382db0269398624082ff027d129655d83d5159d128e252843b0945) (q (ReplayFast.packedGroup 6 0x34e62858eb88f030f041df8d388eef02947a481888edf37341b78dde8ed71c547ef81888bb317640c647658c561cc23b1c26502310da628783688ebb141c786475988ce127a3abc0411e951d4627f875c8d3f00dc34f474580763dda39fc0491f451cf619d8f528e6b054c76d47338c6e3baa398c4e71e01058e0a9816282cf054c0b3418d82aa06320c2c15503090d6619d8358831305540c4418782aa061a32ac6390ca9194e31c86528e5f18dc75446478c6e191a1aac33b06a90d6e19d835a8c9318dc32446578c72195a384c6111ebd1aee38486ba8dfb1cfc39e46af8e7e1aba345c6fd0d151a8637e86a08d131cd434447138e6a1c4a2a1c7590a851c663ac87188dd71dac37546f78eee1bda343c7770d0d1c5e3bb87168df31e0437c46ed8f021bb2117c757045d1c863ab87648df71d8c39046818ede1a022a1c7510a8512f63a284bc88871ccc22146f98e5e110a37bc73108850ace37d82b28dd31be415946878dee0aca117c6e9045d000e34380028d031a0400146898d12000a345c68b0005376e32584eb1eb93766284804907820d5a6eac51306c512de02184b69b9701247c14dc382b23cea0b2c4df02c936d60248f229b53122c7764d8180aa3afa6b3c0551d69036609680d88b3b19042ce41c982b607220bec15902f905ee0ac817a82ef05640bb417982b205e22a6c6430a9905d60ac8174828f04ac0a3464f8c7a193a698c2e91cf11d3e23b8e9083e7010c0248d2881e30ecc1a540df858e0b0413f40a18142372c06f804303e5028607880a107063752050c0f1014201341b284151ba907ce7ea8d3083db07b415c81f28dab0df41b340a19b0236a46ea80f10142011406f86851bba13fc1368db50332098c36a86fd0e9e359c3048f591bb5359e7b1851d01413426014837d00dd1dc602783668ebb066478a46cd8a260d9a342c38308260a1206fc0f10142037c34286cd06da37547ac8ddb0c123daa366cdd51b6a037c7b180a11b9613f43668ddd1b520664781876f0e8e147a385c5450ad51b367b18dc30d0a037c30380a11b9613f420b827b1b5217fc0cc8f151f011a166da80df0c0e1a141b686f51ba91a166c08da90d0a3d8c6ea46859b9602840cc84fd06763f4c37e86d51f06040c1ac87130e6a1d347ed40df9baa370c3178db50d9a037c6b3468389da3e6206fc0f10142372c3428da903323d646ed8dc31ec6055427e833b018202ec6848d31003e01c40fc8f4b031204e43678fab0ee2377434185910006037c3ae46859b5202840cc81551b9613f419d80f11b02032405d80c11a6234240fc801f03123d3434286ce8d9b36a40508db5033203c46e58f6309fa3f646c0851d0e8e1dbc3668f571bb237720c5c15509fa0cec79e87470ede1b343858f6703153a0618b8e808ebb1d7407285b09bb3028413182651bb13f6e05084fd1fb53f7e37e86d49fbb19642ff4fdb8332147a7ecc0251de13f5e1cf83ba9ec703c426a8f069bb305540c481f503f6376428886591ec63caa7eac0bb01e13db62888f6c9fa7028427e874f0a3d3c560aa81fb1e293f46014838f1e9d3f3e2498ede9ec33d8428f4fcd8c5e3da27c3c7390e4b1ddc39246158c2a3e1a7e4ce8b064d165e2cb845f01ae0fd2078c0f11b693e4631484349efb05540c54f6d8cb217ea7afc4eb1f2103c66ea80f10c5e370a668c1551ebd03c60788dd519a23df41b68f6d082a36040908d6700620d3425f800d06cd3df60788dd519a23f246b38f6d082a3df27e4c0f11baa3f2466880a10346370c7b684131bba3f341bc891c9f9b02843048ddb04aa3f1619c82a29edb3754078837908691a7e27f8f7681e3375466880a10346372c1b98f6d1b86187c3148ddd1bb63f343a687350d3e3f1401e833b0c3e37740508373034618a46ed8fcd0e8e1dbc3858f531b0213f41ac84010d9a034401880f1051a046c6d480511eee34c27b6ccd11b9600f4050837309fa0cec7e481a31b52370c7b6840106b21c4c39a86d31f2e3e0a7e6c4d90c123cf27c3c59509e23e1a7e5c5450cb216127e2cfc51acd3f26050851903653f1e0188ef09f8b00f4050837303463f0e00d80609ed73dac6ee4fc18e6a1a7c0304f9389f6147a79ac6a11e6a147a7a3cf350d41106620e84188dcf1a7c11087350dcd375e02a8f468143375c7c98dd501420db437a4fbf9e2608827dec0b303ea08827ddc1551f06062413281f5022a3ee600880b29efb04846c0422382aa088a7bac02500dd3cfe0a281168deb12bc21c45d38f021bd415940a19bae02842e980531a62013c6688da9006a37546da83810a1e065c7be869f0e6a1b4c7bb85071e7e37722e9c0a11bae372c6e185d31eea37546d4804b1a6236d40fc80350a1205540d683951f7206347cbc2651ef70ce415045d39bae02846e58da90a1233447bd8db500a234c401a81971eee1b343b786970ba601827bbc155032e3dda7bdccd11b0237547bd8dcb1b5200d47cb80610a120cec350869f0dfa1cd438a86d306b2040c7c147678b2a17ea3b0c4e31f2912de28083cb06ad0e162668586814312dc6688dd70142143c1c283668bb33d24052458f8bb21d8436a40a19bae3e4c6e584b719a2375c6e18fbb014236046ea8da9035a01bc0d68509009205542c780bb04ca36d469881f90ece0632050c0a11f770e546ea40a1835a) (ReplayFast.packedGroup 6 0x13a40bc4a979d861d2428f4a9381820eea48bc3c11e05244e0618e5290b701242848cd08edf0ecc729476b9ca6139c07847678a1614ca3abc4f502f51c8616081ee8e2313d40bc4175804e05d2386c4ff0336062236bc6591bb91abe284804903f60efc3b546a989fa0dbc1ab870f1df21bec3a38d3c8d4f08f407746058272053a2bfc49f0dee1ce2292c043096e07f47db4369838e134a111c1fd0afd029e263856a8147029c051838f1a65029e05180a7071e36aa053c0a30722028c1b682230142376438a8fdf0e1e1aa4284804307820d4429281f9014e06341b480ff0ecd1496051838f1b6d12ee1d0834e86d30da405342238446028a21bc499029d10d674f8efe86d304e43b1818c850b142c271853484470e3c1be8dcc83e70c6c16941a59d421812082c6b31cc503ee289836a8083010473c40f78c363f72063c5950c223db2052c5450c9615b2051c0f7014634ec6968d330c6214ea051c0f70a320a1406380590142088c1b4833b0782010c0528d7b122603046808071034a1b5c357810501461a9c354870f06ae0d5425d80fb1dc6007c094410580860f0408083550e1e1bec7a68d0c814b0da405083c1018e0a1407b82231bb21c547ef80a5018207cc21a8a930a12010c2038105031a07e46df84e71e0110d605080c7050a0da41e080a5018207cc6ec87151fbe142402180ff031a07e46d840a59bb21c3c3548043078235f40fc80a500e2030467f436981ee0da475f8dcc8447063c0d68223078236940218d371b61088e0d683691b8103de14280c701ee348c6948d35008a13fc69581990446245c3b7810302963df469984370b16181c292422381ee088c0d841d582060d6207bc285018e02846e9885b0ece030407b83c11b9e369c6d98d0703aa13fc038891702021d5a07bc767007e244c0ea8e9101ee36b468084fd00e20d5c38786a90146040454b40f7867600fc0aa8de51bb207cc38687110e2a03fc07b81010e423f7c0c681f9012e3b8c00b8e771b7a2a6430384351b6d2a6654c861b1ede36fa42dcdd3050a031c050818f10b60f046e78da71b6613fc7a4858b0e8e147c26c8dd11eb2373242dc767007e06c40c780690182216c67e83550e1e3be437d87471a5e36b427e8d3d87b2147c1d08d849a5f3bac07f81f299fb00fc2038d6519fa36b46d784fd0c3e0d5c21b870f09323cf267eceeb020a07ca42dcdcf1b4e36cc68384ff00e21dda3c0c0710ead1d9e6bf83c10ecd1dbe48b810110b50f6e0fc8188850b33f469480c719fa348c3b780a1008a0a141b48d2f0a12139c68683a11b06378c3188f01086e3e6c69e84990a16101c3c0835b1e220f6a6f1ccfd1a59360e0638cfd1a4602843b782851a7706b469642859e4634d4027828509fe00a47ac8d3d00de34ec1368609031e13647aa82628bb314240fc85d89a1b00a4273834a99fb33f475f876e99fb374c3b780c7014233f401f8de31bca3cec6c180c11a1a3c340ea807103f206641e080a50d521c3c1ad84071bce187c21a4d839bca02843b78f591b06031c67e803f01823434786807103f21ddc0c483c10b16373c3a384d90a3a181c7b44de589fe14246e74de39b4e0dbc6d64d839bca0dbc6e84d0d9a1a0dbc683477783f21dda3b7cd330142031c6e28dd30ede360c27381ad007e03046db8d0b00e23c046e683c11b56378c28481f9080e02947da835a9e03143430e85389b0b13541a547679af601046bf8d851afa066469b46138a1a184c3b34e919b8e36940cc8db08a4b1d1c291c5250966148a6e9c04f06c90da602783689a3f125c0a34d05873e01da681cbe917d6117a67ecd8506de35fa345c2c7050d0f0e34486d2818f00a406341f38086376438786a90146029c03881f91a0507566e78da7033236ca063c04d01420d94063806f031e06b46d88da51a5a3704284804103f20f040f940c7809a01bc026836501421a2c060818f01ea06c406381d50782088e7e68d3283ab373c6978da71b66341c27f83c3008207e47a4807104461b443ab82ff0dca04fc1108e6d03aa1bfc195468b831e01341b280a10ede3c8c79d8f0d01823a441e08dcf1b4e341c7a484ff00e2162c3ab8f910e8e04e46e88fab09b23c546e941f383121b4435480a500e2030468240c7831e031c3458f0103e6126430384371ac91a2e6d1868b1dd6347c1328ece83e707cc67e8d3483e707cc69b8cfd1b591a2e0f9833b1a56368c68181551b6a3bac038801f0e2a09947b8868a9e9b0e841ec4e919e463c34063836f03e636b47488d0c9e033d346978d291e0236d27a6c3dd0e3e162c77c8f4d1b9e36d46d64f4d9e92369c0f98f4b89fa0d5a7a4c04103f213fc0c44f3d8df60f7279dcdc706de3702791cd3506de34ba78ac6090a393c366d9836f1b713c0e27e83571e033c441ee4eed829a10da775cdb51db73d946e54ebf895e3ad631584369d530f04748c1f900e214243bb40c79a5e341c0388da71b6607e402080c7014a0344354811b0da209940c24d6583e634cc6db8dab1a6f14240fc876b8ed636d267ec4fd0a461d1c3a58ef90df60d5c1ec8043074233f41d28d371ac313b41a544b9862e09fa063cdb31a5e369c6b28d0702aa07e4020801f00e2029435386a90da206140c482650972046c0638ee29a3f07cc6b18d1f1ac239e66ec850903f21daa6eecea11ed9))) (q (q (ReplayFast.packedGroup 6 0x8a4181820b0dbe1ba20c5c539017a33ec05c80991c1e00ec0d6818b1bd2007403086991d861b6435386f31a3a37541bd8e5a8db3396472386d91c1e02f467d818b1bd200ec0d68cb9071a396a379c0b701311b6629c81ad123514e604c80b9017a33ec1b686a71c8e0dcc29c8e5a8d4f014c36645398172142c3aa418b817202f467d818b0a720db43668e4706e6396c28584e90a6d14e629c8d7901df38f412880ee8a73062c29c8e470172144c1b580bd19f6396420a8d068d3f051408f45399c7a02647078509031602f467d803b035a077c3b582511b4235e469b8fbb017a33ec00d8e0f007606b4101cfc10da5077e27a803302f5062e05e8cfb0132383c01d81ad000a014c0288e471b42077c72d83731c7a1dac0bd84d50316181c7e241ff89ea0e1c07841df813201446d0800509d21dac0bd40998132383c05e8cfb1abe00dc65d80310a7234743538e591f0a396c3798de9003a077c030836d06ea1dbc77241df89b6007427f80370d321a5c761858b0e6a059c34f870d1efa08a416f81ff0406174c36c81de8de7383c04c80310d4e396429c8d1d1abe13d46c08de5069a0ecc723836d1ca6010471846a78132383c05e8cfb0326066c6f48e3d1b06396a29cc5391cb602640188d291cee397c26c8e0f09fe02f467d819b1abe0d3427a8de90d4e1b3c37946a7817a33ec00c8ec30d4d34a61b68d28870b13241c24d299c1e02f467d8d5f0a72396c27f819b081e1a5c2c586f38e8a38c229ccda7013112ee018834c8133026471e43db805605e204ccd79013239621e4cec102cd026605e8cfb02420262066c4f5097502666af83db1cb602f467d801b006e383c0cd853900c21a5c2c5870d02aa13fc7be82030132391c05c85131b42015420a836a8133006c01b80610d2e3be434c833b1e1e0d641e480991dc6032406680cb04e61bcc2044539817a33ec05c837506e6394c72385131ace341a1edc0bd19f6006c7078d5f006e02e428585391bd2064c6948e471cb214243188e3107b61b4c7a8806106e215d47294ea9864a0a7229cce31035213a405c850b017a33ec00d8e0f1abe00dc0cb8d291c8e396428486310e8a14e473cc6d306da3f0272ec02f1b051a9e353816684af00bc279825702f5379e01683489bcb0de41a64de389e20d3a6eac4db1a19360627a8033069d32f63728220997313f41b9801d09b612d254bc54b03911d561b684e70a6d176626d84f9152e3432207c019006e018205cc0b90d2e162c72e81ad017a33ec707803b0d4638c205cc0bd19f6334420780bd19f602e468e8019035a018225dc033069912d679a8060881f12d42078da0896b176472d80bd19f60dd472983731c8e360472c440f86da176472d80bd19f60dd472983731c8e396465e8cb9024235e42568ee508620ea41d7840d881e103422f40b98bb2396c05e8cfb01720db41ba8e53005a0ecc1a44223835a02f40308cfa817312ec0d680bd19f602dc6af803700c202dc6af80b91c8e39742ec8e5b09f206b434b8f510eaa1d34718851f096a13541118dc1078a394a69bc0bd19f6048469b4dd1840a1c3225dce5d0172391c05e8cfb003a37a427a8dc11ca612ec1e280b71abd37061bb80f08977176472d8017017a33ec00e8de9003635e425d8e5f09b202e47238e5d09f206b428f874b0df60f641d08ec51b5f0de472c4dad81a235ee12880ea897713d412b834f012205f205cce5d0bb2396c27c81ad017a33ec01e80b906ae3c3c3878017003a1bec6f48d7b09ea394c25d83d881730f2c1df8d5f0172394a6bdc0bd19f600746f484f507660d3a691c4f9077e348a3bbc4ad086117662ec80bd19f61ddc7238dad06e235ea6d6ce5d0eee391c28080bd19f600f471881ad09ce383c0fd86af0312394c36983891ea203c403080191a3936160188e7681e300b40784d7b817e394a668c03b1c1d1dde2ec80531d951a8e2818cd08bb338c472e80bd19f6357c2ec858b1af6383a2ecce3d1b0a02f467d8e31006e06b472e86970d4601842ec8d1d00e236b46bc8d291c8e14041e587771c1d36b62ec8d1d06da361427380311b060d2c6f483a103a202122ecc5d91c8e34a46bc8da79f0a39626c2c0bd19f6005c00e801b1bd235e46c1c1a909d235fe128817a9af7140c3a24d6589ca18842994d2d8a0234b269ec3890a6d34b600c8d2c8a9b0e742a64d3b84620a022ecc02d0bb134de0a28da09a6b0184699cf19031134be2808d2d877e3c3a694c0bd19f604846d08dd71cb1341e0908da08ed702f467d81211c7a09446bc45d9817a33ec1b683710ed506b605e8cfb1c1e065c71840bd8182176403685d9031e38f47078e311a52368402281ad1cb613fc0d38de91a3a00840e887350d8a162c1ed8d5f009606240fd8e5d1d861d2468386cd1c8e244c05e8e5292270dbc28f45d99226347472c85d91a5a00a41c7806e9a5b38c401a804f0096391c7078ea91abd17667188d1d1cb238f4014838f00de00d4027804b1c8e383c6af83c1033201c472d85d90c623e5a694cd1d1cb23f4471e8e591c62063c0d381ad1bd2396c70784db03a213fc68686c50d923b0c2c586e50e923d246af80bd1ca6147c110836d06de07ec7238e5d082a3752691cf6106ad343601081d11ded341e72c84d91eb2397a680c4f302f533fe1108f170a4533f61788e949533) (ReplayFast.packedGroup 6 0x3cd4019803117e22eac0a9819d02ca1a0634086c49e6b135c0d1837309fa3cd42074f139e26075c63681a31f8a1b3c371822103ea3e5c5c28fcd9e92301a7e2c45d025a114c2258459025e3b0c0b28ecd1a053c4e289837706cd32462ba81d700b21e4c64883a5190a00cc0d180a11baa343636486e5044207d47cb80c49923117422583bb05760b340f781d712f52ece1b683750d4e31b25cac0e5174915d60eb80970f26005c15d82cd03de117422582c9172a057c0a984df033a34343628bb30aea0eec789833b007a062c1b88c91006209845d4823f129e01f4340c0dd0d013c4e2858059002e3f141b680c50d4e3c4a7e2c19d09be34343658f510d921a940eb818b081e000404283a5171231941bd86a68aeb15d404b4fc1807a3d9601d8c068aeb142c7b285750c5a313a7b2c50b0ec93c4e3b28c689767067426f8d0d0d921a9428581d7002e2ecc042800103160db46b24cbd98d20dc46404bb3833a137c00b83a517660db41c4837b031600f46324bb387423b725cac097025a04bc5ca8ecd03ae016415d82cd03de06bc65e83a1176614c476e4cbd8a1632f43168574997b117422583bb12f52ece28583a50aea02825cac1d700b20aec16681ef1f6a3e8c4744097859a0b0c10980968f5700cc0148b0e8a8332f436440978f260aec16681ef1f6a3e4404b87ab0a822c3c7d1850317b9250e2408f648a831eac7da8fa30a81156e05f8b028a83250c15d82cd03de1e4c7da80970a823e4426f81650d921d4c2ad83a50dca026c11081fb16fa02fc60549438f560aec16681ef0f263ed404b8f91002e2d1c57f84df033a3bdc362858b169600ec35147ab80521e4a04dc1fd0441025e7c88bf9012e00a459940979286054c5b58017025606740b287ab11ba215c36486cb0d4a025c0188bb2812f2dac04b80bf172a01c404d80dd0d11025e5b5845d0896025a4a1cb6b002e1174225818f02ca1b24352802900622ccc5d98943012f0eec64683a5012d250e096812b0242316c64f8bd5095a0454147814e812f1174229844b08b204bc095894310ce021404b80b31d8d140e0fd8503007608847898188973b03a45ce4f919f823e445b34fc183a2075c5fa4f999f3207f40fc8c1a9f331174229844b08b22df40fd8ec69f2f04bc09580b29a7b02cc5bf479385760b340f7845d025a112c097812b1f3230e45a78fb517c2076c7e083bb002a132c3c98bff1a7a063c7cb816518521b1428480490b1606240fa80b30f8a027c5bf4d3d97fe132c26287a9032a34f461a4fc197c2076c096812f0f860e946168015098a2ffc1a5838b07122c5c0d981930f513ed6096812f1d993e667cc812d025e3ed40e981d71f773b345a34ef5859a0b0c77a4d35825e04ac05981f51a693ee617f832a8f8704b409787c300293ed615d82cd03de04b409787cd00293eae7cd83911f473e8c0c8819d16253e8e5ee8197161d3e6e7cd819f03322f727cdcbf10322304a7ccc12d025e2d9c00a815917ea074415d82cd03de1f327cbc36706fa0dec0d94f9183a62d1a7c1c1010279020e041813699a30f542318083026e33441d34f8188ca3a3432445498c86152422f4f7782b608427b8c4671b413dbe084810f00293db60e28216874f118c1d34cfb8b6e16f426945c988fe33ec770849e8b4717242d1860a9ed7132425f85c299f70c1c67d4f698e3a127a7b3c71d0941113e22a844f084d3d960a08f638d7a127a189c313064219f27b0c3eb07f5086615c82b51cbd085610c82c104293d7e06f82129ebb11943974f5387e2036278bcf170ef13d36186848d0cad091e16f8161048d3cfe27781789c1f036c7074f3d812a3aea79dc2b9056a0adc1098f238cb209fa121c229048533ee23f8cfa8e6711b43994d838b5a360a1d3c39b074d3c5e39383fa9e1b1a2425e4e59890a3962781c3010ca934de3be8d3685c70b8c2d686468e5b1cb42044087811a021a775c16904b1021e04380149dc705a40d74ec1889e0eea75fc4ed069918362e385190c193a2674486469a0f12346834329865239ec3244ea588aa0eea6c1c2e31b06191a739c77f0cad37ce0c98df29cbf02bc1084e5b8d761ca23b6c6950ed939662e586549ca7122c04f81429c8f0ba4238854f0c9138f60b48e310c9607aa718c16904b5383e2cf825c879b0e6c1e6449b8dfa126a6f4c09103dd069628881a49b5f0c3473586549b4f15f432b4da181c604d26c1cea5048935e613082c703d5357e23485a70c8d34de2d38d309a53175432a4d1d820609ca683c30719f7173432a41238d56048a668c7190d6d1cb639687868d571acc3554cbb83d2070c2b5476f81ea171c140476b810621b20bbc4e902ed1d564c28083153d02e602a8364813302e404c8e3d0a16396431887308de70144739422381a23b320d6c5090311062e3638d0c81df07d413280bd8802047a04cc0bd19f633440778e47017202646d786a681df02f467d81ad003635e40c580ef1bd106b605e8cfb1cb60dcc27e82230d2e162c77c81ad06b11ba63038522823f05140288fb9023d1b660288f3e835b100437486f31b4206b404c8e0f1b96099408c8ecf0db11bce0d681031b96383a374c1ad013201447078da10dbf040c6e546d99a6e35e229cc01d0d8e37520c5c0bd02be06cc0c5420b89fe00ec386820b1ef9062e0c58e308417)) (q (ReplayFast.packedGroup 6 0x2e725f8c09716ee1174229844b08b23ed46818fa3007a006403086971df22fc2624c1a9189131061df83d88d37006404b8b77025a04bc0e8869b0d2e3be4766845d08a6112c22c8d0317e300f47d18bdd1bb2142469a8b788d372ddc7e080190d3601825f6cbc702422e9234dc097032e0744096812f1d9a2f72313cb6316563214636803d06e20064096812f02563b345f8819d03a201840c5869b09661b9478783c11f7a2e42142c4e3059211642a2828509a6189c30e859c975f018478c86a296ef3b2c1a88afd006e025c096812f16c62cac6428c130032065c01d8b7719563b345f880c51766062c2598d3496ef00ec0cb812d025e07ec35186d10dca08840e88ecd17e12bf601b8afd000213b41d88c97070e0d1a292cb4b1836301c2928b7c95fb2bf40004b4797f22fa42808f0e95fb138c1d88389068d021677980848f2718b429a46cd803a00645a346038cca053a2ecc1a916350dfe285835a806f0004166812d057604bc1bf80371d9a07a401c403786fe00dc1b685d916460dbc6538b1e8bb300dc1bf836d06ea0dcc6538c6486ff04b40978ecd06fe00dc04b812b0bb22bfc58781d1033e37543648b270dca089419284af029d17660d1837516b6323405081d11baa1b24372822103f6302a1bfc03706da000408bc4ed0c0500de096812f1d9a00da01cc4ed15f900de01b80970bb2068c28c80010d9a00643c9811706fe00e45f6437f86fe32d23c9c4fd007a305c0308bed1ea21d3428f84d5070e180a366c09703462d7c5a384db003a30e404b81a30d9a2dac27c851f1e8e31c201bc0970bb2068c01b8b5f188232245a384db003a31c47a8874d0a3e13dc27d8baf0f2500de097812d1d9a025c2ec8b77022e32e401b80389973025c2ec8b77022e068c28c8bed06f232d60d9891a994f1a9c0624b778032068c27e803d1e1e14e405083c116f234d45ee411783461174229844b08b2340c7b285388073068c29c803b181d00de0d181d11baa14e4364803700721b9411081f5022e3e5c5bb4c7180c200e46384c8983463104096812f02b200540178b41024231c608b8b44988304b40978ecd18732d1c5ab8c17807a32e25fac0bf16451d4602487508a4b01c41e5852497a714447e54baf88260daa5b3c19f1ba9176657f809700020b3409682bb025e3b340f48b0f03a2067c2ec8b330a8a13b4096812f0ade25dc3e6834300292bf61d88f948f27068c5b98bfd0a7200ec610434b825a00bc07641cd985a059e27681d8812f059c04b8c35039a0d2c58b41cd82ce073404b8c35004e1d920b3c097186a07343c9800102ce0db40148b1706ea30b4301c3b1068d045e096812b082a045a0b3c1cd0052025c61a81cd0c061e4c00b8c31162e2bf403081671849180e26d803317c1059e34c8ec316ce311430f8017006600c45f08ba102ce08f411f860318812d9e7a8874d1f252c1e0b881e895fb00ec5ff479389da00023b2cbe1032a2ffa0e6c1cd18610d2e0cd8bfe839b00040e6820b89da0e1c0ecc3b10695073604b8c3515fa2d3c000812d025e30b400a8159098a2f845ff802109b613fc0ca87650a3e1d243a3874d1d86162c7a88ef702ce07640e68ebf1e0e0de458b8c291a5a103c1054765898a0db41a646cb895e0ce40a740979862025c00084e31ef11a961c8834c8aeb04b40978fa482cb084c05940978002138c019802900622f8458b816518620e3404b835b8c5614ca04bcba1162e0b34161812f025613dc285850f187a2ffc1098c29007604845e0809708023d141328dcb0da61c4c1ad83cb1a79025e096812b022d00063c98097006600a45f08b17000205960c98bfe80030aec16681ef0f26025c61c8b4f186200cc5f081db00622e840148b17002e059436486cb0d4a3d443b28c350aea30b41d28375010a00040304575986a2f840b286cb1ea22c5c1c38b070aea30a401e837300c115d66b38574960f30d45f081651d861d24362858b03b6137c58b8453058613dc583837318521b3428a8bff0366311432f803b1efa23b42e6851c960f2f840ed87ab836623823b2c03317c230e45a781650d8a162c0188ba100522c5c095876518522ffc6e5812104ca3d145e047659bae15d60908bc0812f1e4c04b85748d9b0dfc3664575802e00cc01480311f222fd45978baf033a15d464d812117a61d9465387350d8a162c096812b1e8a045c132841518e2372c60b4765802e04845e9812b1bae31c401e806106e232247a28265095a305c0a78dcb064a1b4437282248aeb2d9c0ce86991d863bdc0b18dd509c208f46538c57196a189c64d8f6b0e61025e3c98029012e15d4593409785760b340f787930aea1d940eb845d089600a404b868187762c8c0a9c3a512f5025e3c980970aea00a43b280170f56054c0188b07070e1b3458f833b1a1a02fc58180710d013436021855a960f057c7d181648d031a045834c9181ca25e23b2c02915fd15d604b85750eca2d5c2898fb519220d9c1bf8b5e992315d402c8793002e3e445a384df033a343464847658aea025c3c980171e6a2d8c285876516bd3c4e0cb8b4a99233e4477b8b46975700f45a581970d9f142469a4575812e1e4c00b857519223c4c01e8bab1e6a2e447cb81f51826065c28481890d9e3b0c0b2803317e13cd601e84d703460dcc27e84b4975700f419d801700e2) (ReplayFast.packedGroup 6 0xdcc1058c9687cf008c59586cd166613e422e845300b2031478e8001006a112c22c80610d2e3be43eb83e70a7212dc68143e791ba23c41f383e305ca23dc66888f28a731b3427c8f1d000200d409585d90a7207441e98b90896f2de425b8bf88faf1b344728b4703a2176227cc7d718522dfc61a8c3d09f20f2c7874b3380b2031478e803916152cae000805900a60314000800516160ddc0b34b1f86ee150258bc05301892c3e1b6854187623b12011cb0b163e150458f8023031e03dc58b8b2b0c62067c5874b1f831e2c7c318802301ee2ccc59b850d031e2c4a292c52517fd2cde59b82c308a6142c32f8b3b163e063c2718631000200140bd802301ee2ccc1298a99067219dc3a78d8096772c7c0c78631004603dc3168b32966f063c589818f163e18c401180f71667300c0cb8c248c6300ac3184b1f80461eb2589c4e30f251eb67d18bff17c2064c58b47658bee0a1a318c4ef03ce05e2011c63109c63c1c0118c4e8c6318c40118c528c63008c612819918050a1605a80008047008c5978005009a2ef45e0819916262f3a011c285000a008c000439581da0982142cb1f018603d40c7845305860b2422c8b2f0096013c3b284e3050a1eb41ca86311e020a1c2168eed05411eb607a845308b21094607819101450a1614284e3009e012c3d680651e012cbe06080008f5b114c07a8459085a0b0c1668211185a2dfc6148bff187a31143d68205080e27423b2cf9b0eca30d258fc18f09de05e40f3800100ca3afa58dc5110b0d2c4e1c88ebe8e0f1c1c77b4b0b98ae326c365c12b0d951b1e3638ef6960702bc0004aff891a050257ec3711765273e26b819b0a3d25e66168c8d0d46302a4bac47105d2192248bcc2d077e30a247acda910af39bc19547d7986a0dcc61447c38eaa1eb61e283c118e91d8623886488eab1174229844b08b22e2476383bf17091b9e1e088f48dc703944e746d186de245a2a0c6d10a822ffa368c197033630d2367c1350d371aec3be86488d0312346838e691ddd176661c8b628a83068c609437f80323cd20ecc3711a5903de58b837f16060aec16680f703de02fc57f8b2f03ae1174225868081ef03dc000837f1606014c0288aff162e001434d854103a207642ec8b0e8d37138c5898b17059a0b0c0c78b1b050a2ccc10981fb0d36143430e8534850b003c28582848a8303dc000837f16062c4c58b80350ab62ccc28585408ab707ec7df86a28a831514057858681ef00041bf8b0300a62c7c589850900a22c2c57f8b17006a003c59581990a8207ec599855b16460dbc39f8b3b0a221b3c2a28f5b166e136448987470b163be46e583591636099420080f68d9f00041bf8b0300a62c7c595855b16460dbc58b8b1303322bfc22e82cd0576112c09581ef165e0eec0eb83a511c625cc0db86cb072d156e1bf855a8a832c0c5898b17165606640298b1f0a12014401a800f000a0624368858b0dca1d1c2a08b2f015e1a6c3678bf50332142448986af09b22ccc59b85450a223d6a367cb1f06de2c8c1058b268d372c2c5898b1f08a60b0c164845916760a1c216840704da26d2313c5330a1e114c22c83630c2e18ac213454183ae0882256c3b103dd0f4e42b809f11c907660e581d887170254062437f964e0254062812b095a053c19c8b1a83b3074479f8b0e831704b400d86cd1af62d020b1c4ed00520e2c0ec40978a822d9a01bc45d08a6112c22c8b5703a2340a000c1631f6a00dc04b800105860b34108818b025a04bc0148575002a133c1bf85871f310dfe3eb806d1f561eb20c5c02906da3afa0b1c0bb006f0b34161812f02562bf401b837e81372ea40908bca806f2bf404d8b23012e00dc0cb8c0a806f058c0008545012e00dc57e8b770c4e142c2c3809b1646319401e86e3059a0b0c10886cf1815058e57e8b7701362c8c04b80370c4e00041b68163197905960cb85091e1d026e04d818b0dc61a6c1e9809715fa0e8401b8b770c4e0004166812d05760b0c097812b1d9a07a43b087550dce31d41e2816517091b9e22e845308961164097812b007a0efc1e08bf91d8e06740e880b300c207d437347558f862d5a371c12d025e3b34366469b83162ddc34d8b5706e2025c57e8bab01891a6e04d83a1059a04b415d812f1d9a07a43aa418b81360e8404b803715fa2ddc3138001059a04b415d812f15fe2c7c76681e9161e1d840e88b33077e261204dc12d025e026c0c58ecd161d062e04d82cd15fa0b0c097812b03160dfe0b280c48317057c04b8001006e2bf45bb862709c6142c0c5838d164d062e29985370c5a06ba0b1c4e306fd026e0008097006e2bf45bb862709c61174096845308961164097818b06da0dc465e8b571f0a3b345d28d03033a07440b1809b06fe31d204dc12f0256026c1108f731709058e00c86e31d86038c0b1418b812e2ddc0c58b571e261a6a3e1c3bf16d51a6e096812f1f7600f400e80610d2e3be45a58dd90a1234d459f418b95fa1a6c04b8bf105760b340af81e916ee062c3e180c5006225e46488b9d1749062e15d82cd02be07a404b8afd000200dc5bb862709c604b40978975002a133c06287c70ada062c0768b9c8317067400c8c070076192c0c584e118f125d615d82cd02be07a404b8afd16ee00c41a18975018a2e545cec19d003200f40c5806109661a6476181631a6a)))) (q (q (ReplayFast.packedGroup 6 0x23ce18c82d291cb05bc0dc45e98bbe09fa0f8c2c703e1177e2ef85e909a52376113825c8ffb05a40dc47d789fe273a3e1c2dd1f011d8e1b78d228eab13f4489409b89b2026a1d3c3d5074d121e2438f828ea312346d7473d85c23682388c2f11c611c360d08c168c7700ec6e845438c76150a117c157045d020e17280828bb312342ec4525860e14921adc2e906b506b602481ac85c711a417146e78062379236fc1991e911b36023873c82fb13bc0be46cb80661c4232ac0331b85189e1868e6d0efe12342ec813f0b8e03d4213408388de020a30ac46f06563a2c04145e188ce176e170849f0e3a3dc22ecc30d0ca914fe17484710d6639c409a8e0f1a6114e623480e505d204d2292c4851a51148623f849e896f11ec3ac445396c22d7c22f43d3890e040409f43b5812a05021d5c49f1dc219521c4c31704210ade16382b702d207aa1c0c2dd1abd0d6e2388136850b17847cf41e78642347a0bec02b03ce05f213bc3ab076a117a13ac277055609d20eac03b0e190736018834e82cf01347674165825a04bc2294117882617fa07bc4ab0ce9026e27d86090a4100de0028366804701440594017802e008c025828480470b0c1668b0b006e2cbc1088063009e008c6348c31171a303c0b181f90dce3202049c0910ad500de00b8b0b09da3c1a00bc01707a603da00bcb0b0a72005c04980370136059c65e409b9616005c049836d006e01641c486831f0a0004062805101360dc45f64093806e005c049800100aa2c2c271850f06da189a049c01706da1a0c5854017961600dc29c81670126059408b8b0b006e005c6248630802f05940498c070076005c08b8b0b006e008c5f4801d00c21a5c2c586a318ea1514285838082cb045c01b8fa11615045e000805902ca2c5c00080350126005c01b802316162d5c0e6801900c21a5c2c5811682cb000401a8093002e00dc0118b0b06f62d5c00c80610d2e162c08b850b03aa01446038bc71f963e2463e4117806a31d43518c06812700dc0b280190036024c3668b411cba2d4a049cb0b006e14e40b28167003a005c0118093014202dc08b804117b9024e5858539025e024a0b2c539006e2c2c0b3852502ca005c01180b706b60d4478787550f8612dc6054525806e142c585854502ca0e0616682c30b0e0b2605b821082cb0004585803702ca0754028850b0a8a00f401180610d2e3be42c585870b0a07d40d68bbd0e7a196461041d58a16151477a416583aa00f401180610d2e162c00b8037059200f403086970b1605941c083bf0d46302c1c98c0e870300f403086971df200041ad835900a2162c60d86df17a90d6e28085091835075601e802300c21a5c2c58001006e016458581cd06b6031402889791a5e3be42c5803d18362f5428481d486b72c2c01b8001039a00f401180610d2e162c00b80bf05930d442928f99035905960b28f0f0a02306a0e6c00f09c6151428584d30a66161416484590bb635942ce4017961600dc2718017187a142c2ec835a802f2c2c00b83890a720e0461481cd0046140429f40178032005c5a745d9806e0e34618453f922e3c3a1c4cb0b006e14e40b3c38902cd07361b6837103990e061c08055178214e4096812101da2e821c0c539006e143c585812d025e00542ec8c3117fe0b0c164853f1bae0e046228287178209b43fe45d989c60db41adc35b186114e6002802d000113e605b8000896f00ec03086970b163be435189791bb231d2229c159005600520c5c4ed005a062a01bc03707a700b458584ed03170ee41a74017825e005a08bc12f01262de200bc017003a2f84049c3b903ce024a01bc023161600040028b2b0316045c01b8b4b180e306c6968452806f008c000803703162c2c595811707a6014427c801900362d3c5ab84b716d62d043a884d916a618545b744f989fe000401a800500462c2c03086970b161c3427c81fb18523c3c48b820b186113e664f86cb18b50f4e0008035186a2d8c6098cab00322eba0c5c037017e2c2c2a28001006e0144595802309f22c0c0c58c6d18262f3c39f8b1b195d062e595803709f2000401a800500460f4c3698f51031601821e9c023165600dc5818b0b0a8a00040288f7f16360f4c6038bc71eae31f21e9c001006e014401a800507a513e657e8c8506e631921e9c023161612dc00c84f907a6304c5e7873f195d13e627b8373182e018434b8f511df21d34291851f0c0e136427c8bbd17961d745ec44f98e7a2ff46618c6104a63daa25bcb63168a2d2c5b983730e7d062e00c818b16a50f9e2c58ef903ab07546e540379656008c585803707ce31b46148b8516ae12dc20786970b163f3225bc375161e31921f3cb2b07ce0dcc000800500462c2c25b8019169e2cfc5a5804116b6082c5af44b780b2000402b84fd06e600d4011812b00c21a5c2c58ef906b2100425b84f916f912de1b984fd000200d401180610d2e3be41ac84010b16016402b8005025612dc5ff84f98ec6372a25bc4fd00460dcc78783c116163d24229cc0b0416303a1f3c001006a00140118b0b186a2d8c5c8801907a6018434b858b182614243a24037859a0b0c108803700b206ca08bc001000a045c1b983d388a60dc4642411786da31b41ba811718c900de3668f1d16560004002805900462c2c09580c5166613e41f38453006e2e141e988dc88a7) (q (ReplayFast.packedGroup 6 0x336c0c88cd29ee706740cb8daa9ecb0c245b94f6382b206ba7b0c08f00292cce1788b329e9338fc724837319e53d0618d865e9af30bc46bc4f3f857e0ad41304f3d84660982760c31b0bde3b0235ec6bd027d2dce2408f63027d2c2e17f8b72849b093458541f38c7e08c40f94f39858e0ae41304f239bd633740cd8e169e3b11942318a6c96973a5c5a582d29c1b07f40fc8e0c9c5b08147164f19899212fc2df4c2182b205746104e8985ba3a22610c4d1098a3082789c38105ba3a32688cd1103b636da787c4a10d7a0502786c25d0b2a2dfe6428b7e9ad7364467081211ad53c0637e84a2974b1dfc73681bf062e2e92765c51508491d8617486b31ce20d6c3b080791d9532460808c9107a509162d582449deb13cc2e04ef38526037c1c44bb385322eca378c27b053904ee07f813a855b0c5c1564161926a05844cb46c185ba192222fc3f101b20b2c22f45998a2a1662139cbd90b9a1b04378822904e5060e18681831cb1338e5788ce3132d3bb659f873c9dc30bd4169424585c209146c14ecf8ba2182a765c54f03d934d617080e31a6a1cf2106c31105da0832763c3011c61340e1868d029d8308e413f4e9b862e14f232bc3010cad0fce1f9859c99730c7426584cf0b0a32e2741c4cb099e161273ece6d0efe2e92737c2d71bc9184e30981b69cd7360c74e82e29c63314c39e4e0f82b206c2601cc0315e5091607482449807300c4f64df38d661cf26f2c3010655376617d830114b5375e08081249bab16542fe4bc186362f02287c50f09a5318618c8c609ba30e2410a8dc3858e3c8a1e1c049078606b26d7c531036d323618b828f191a1b0c3c385d91e9a171c2bb8f5e991b0a3c186848d15fe04fc04a80f5191a0e2209dc3051cda04ec6d3c095042132361638f38841f323435a4075841e01d20bdcda71b41009e277802702f50ab6736877f0ede0b1c5d2420d837e34f43c186bf1749048e07181228413083415682089b4f1aec3be8e8e9b4311c439e4d8385c211ac07481349af711c40748d829acf1c045ea4d3d85d211c43598e711a792e961868ba49a9f1ac439e4d3d86b63a6c3244d378d6604d269ac6b504831bac1204d2f89ca1702122ceab048934b63bd83310e7900ae0f781eb0056340257ec19f033a33aa0eec2d903b916062c08afc9a530bcc63e864e9a473bc461a4d1f85e633ec68ec25d005e096a012c025035d3436246830d027d2bfe1868afe9a0f30d401382589a070cac7378bd899c7156455a4cd586ba0e5a668c4e909ca097a661c577197b025410a44cd899a131c30046578f12195a65cc15b042532be79c8051042932ae249865e994f3d34186848d1cd506860d08cdc986b09646428178952f190c7c541bb8efe30d431c83051cda1dfc57f8a97012a174c0dd8216821b04340838014952f0c1c24685d904d604fa03ac075152d327e2e88d1c99370fc422f432d85b20cb2648c6c1191b1ab40924bdd86322f721edcc8507b60962644c1c907751dbe246830d1cda1dfc3b74c8584b213cc12e48f3846223ca63ec25b09de2d5a63cc1c905a531d66a781db1a55060e3c386c307a506060c181811e1931c624a814698db17941404c699cf634c2632c46b01ca0ffa607c0e5181d318624a8111028d316e181830b14b5315e19887869827142c6094c539d160caa355c6ab025131262358c48988b31146dc8df319c53116622819b0342368a627c46b05b63126072813484970b1c12581ea961f18f41788b0f03d6112c129864e988b33340ca8cd4987b03947b04c398346065c6fd4c358aee3d325a2cb450d8130c61748e7c985b0fbc2ee85b516b530a6186848d1e823d325fac30d17e93096118827c97430ba42388ba0984316fc12d4c1b809a045260bceff0a6a304e286865e981f0ba473e86bb1a6d302e1fa845e980f0c2c72c4c038afa2b32091c2e9024639f25ffc77b066214e25fec23117f3179413f4bcf979e013408d4bf5837e084429e80950aee2fb457f4bf181b609825f6ce691e992d1e18f8b4697d30c7473f4bdd8bd60444140427381fe09ca5ecc48d1ddd11b623683a50c9117a61188b950bd12f5617d832a979f08cc068825897970b1c1304bc785ba191a5e0c5f70cbd17a61188e81062e190c2f441f185e207c412c4bbd82d207b25a3c5830b022d1a5d9c5bb02de097a5d7c4891b4d1e2648987888edf17643b7813e975705745a54ba59e9a3cf457f4ba18c923a741ad4445888a3b025cec64303860b4a5cac2f102e616ec12d4b918a3206da5c6c2270ba52e2609682331cfd2e1623882e9026a3a746984b7f8b7e09725bec48b1ddd2de6737813a96ef0bfc42b83d296e739bc0a04b6f8a8a07aa5b5c10302492d8e16382b9059a0da25b0c2c70572096a5afc3b1072d2d6e11a859c96af096c12e802f02f12d4e1c383ba969f178c7e74b4b846600525a3c2f11cfe3a5c11a84d2968b1ab409349cf8bea273a5a0c00500520dac1cb41c9873a0e7c0e443699d2e0da41694a9980562a624dbc2fd136d2cfe745832e967705a40d949b785f626da59bc4c3097e1802599c2d31d2e070c2694b0f85e22c3a595c1bf05e2005c74181e8963701d40e44b1782e207b2587c1eb161709241694b03892e0c8432f4afd8b06134a4e7c5ef09a525e60e1854c922f0bec74649138d2a0caa47bc5810a99) (ReplayFast.packedGroup 6 0x94c3148ef48b8b30cc351900681df01045c8818f01de047e08f84ff081e0944621440f89b2147a128c4f50c8218f40ffc2530b89047e7fa84ff00763df413287470e9a3be47a8811f187e144c2888c2b188e3d2c7ab8bc3186640345c083c1081e30bc0ff8b50823f18ec5c0874d1ea200ec0308019016e2d42077c03b008213fc5c881a9031e1a8c077811f04a6094465f8bb509b2006c111c51f1e8e3f9208fc03b0d461b7c5cb84f509fe3df4132864308b60b4422884490c7e05641118cc10b3231dc2b98fc916da05f465987d70e8e3be4790810317ae014408f45738d2e3d4477c874d1e42148c20086070bfd088e01d86a30dbe2e5c7fa86410c7a171c7ab851717ae014c08f8b6d1f923d443a6809b0a4632fc3038ef4823f00ec0be807319663b343eb80d10e9a2ed47a88fc281df010436f8ff5031e13fc01d8f7d1722190431e851101de06247e48223023e1f5c04d82250d3e05f42b98b708d3f190431e8cb70ae71ba477a422589ea190c31e825302d232dc5b883b90ae5047e020818f172213fc01d8f7d0dbe3fd428880ef03aa07d40c482231eae099431f87470e963be43728f21080217442ea811f053205a414a899f04362a3a08fc0411722063c32a81cb0d3e047c1128b8e8d3f2f34112c2250c5e3aa2111c03b1f9209945cc8b7500c2006c5dc825102fa02643eb87471df23c8420081030d3e2f6a0c4c4ff0c8218f434b8f511df21d3479085230a3e181c2e884d9030a3312077cff50a22144c36f86410c7a2e1c63f8f57179203bc7a8874d0136148c63d8607030b094c77a40ef80a200ec7e4806116b2006c0398223174d01065c881a902c6063c0ac8c37165a30548078ffd00822eb40198ff509ee144c2888c6f19621cfc5e880ef0da61d145c98f31030903be01d80ee830b00ec321863f030a32c428381891efa07d42c6851318de401438a86a11fc9401680a8f20830b190c320863f0a223a642c6826503ea06125d6c0411ffa2e440d48163165a063c60a803b186e32b435186d301df3d447e48b6503fe3262020cffd172206a40b18b2d182a00ec61b818f008232b435186d30ab63d440e5806100362eb4128865480832e440d48c871ffa30540c78041200a03ba80bc3391e5d03be7fa81a918de142461b8163165a00ec0c781590a2232c439f8bd100663cc47f280ef0d2d4056200901384ca3c12798c0510032006c5b28f311759010660a8c370c860b3c162863f04222e4c2c680410a2631ba808c643059e0b1431f85130d4e08442c6420b83fe082c0f7500f972206a4805500d9df23c842008f04a01718bc64c50099fea144c65681cb0076156c61b469f80a2034434f450f8c8619042875003817e2c925a1c01900362d0a077c58b1df2372c0c480ef06b12e467fa8b9118aa14a48018c509723058c5c8500798d63284802c5131fe92f161368bc4a00718f431f84af0ce91b9e27a86e68173105405c50018c7a18fc33b4fff933227bc10d8a8882c7058c7fec36d01991b8611086e10dca162c3a581ad0a3a136460f4ffb8c8618fc7fb4163834e06ac62a80bb034e058c613858b180a1b7c5c14ff78a2616320b1c1a7184e1d1c0d381ab031e058c62a4ff58c8619040ac84f509a5058e321845b05a21144224815902c613d42cc8ff482c73fdc0b14ff989fa13fc6044ff78c8619040ac84f509a614447facc5118c63d6404d8c5e82c7312c62e84fd0a3e135c60286af18b2058c6264b8f982230cc36f8b8e9a17074c6854ff38a1614da7f8c52101e62f52107c0e5041e31227eac30108ca3f525a3c63f168d3fbe0728c311fdb1c7425b4feb85e239fc5ce85869fd30e741dd46a580521a927f3c2650b16372a7e4c0191f913f9601d8fc9832e0182790c5091e4137f67e48e628f131e24781416182c228826e4c9890ab22aaa676cced1b92064c6fe4fe3812207b27b3cf6702653f8607f830516e53e366188f8d027d3f7623f82dd06023f6e7e984a09fab0b742908fd392261d027e8c5b91f413c061958f010e0915362ae854c9f9f0b5c1954fcd88f6127a78bc2e30b5a3c5a7cdc2e102693dc618583aa97fb0a345fe46d180861b425d7c2db1f3523de0e388f687e70c2c5d742cd85c23dc211dc23b07e50aee16680170a9e0aec0f74fcb803a028271ec2f11c791d76024875c9f7b37c40cd8e289ee70b6c7de4e07833e06447034ceb9ee633aa483ceef120d39ce23f8e73093d3f1618082fd05f626f2716ce2d1a86356c0fd8d4a9c5b38347168df09f830b9409b4fbf88fe12044324f9b85ca3e6a7decc53026d337e66f81931bdd3eee23f848108f6232a7dac6b30a713eae74e87329f4b0bfc1e94e678a7e0d6c1638e668ed30bfc3b44fa38e72128235ec6bd09413e467c88e149f0b3e1467a819919b53e86179864e8937126c3c34e739ce61cda069c0d301d933660c8819d19b13e560ac8f949f3f31141268c371632066c6004f999f32309a7cdc2e912dd23ce09588f28c2b0b9430a4f99963a068c62a4f238a7e1ce261ccc391e453e5e16d81369f2b056c0f54f938a9e005a68bc1d303a2345a7c8cce9034638da7c5c4e509d2096a7c2c1970346382a7c1c0f508493e0614a867884970bc41254f7985e633ec32743ab88fe0eaa675cdb71be2064c6704c39987233ac0cc8cd699d730e46754f739ee6))) (q (q (ReplayFast.packedGroup 6 0x23e42be8ca08133026427a80411e0e066460840f189ea0104783842b01323fd401c81df08a218fc22b8511084630cc6088ca5033224bc49f85cb0baa314449d828d120903be0cc8c04813301040668391071e3262020c4f5007202640b1802f008203bc08b8ff509ee3ff46378ba70a16006c6158c7706fe3022077c041007213d40b1802f03be094c04c8ffd01de31ec5d384d9003630ac1118c0881df146402081630072077c16880f11fea00e40ef80410a320b440b182530132103c1e884f71ffa00ec11280611ea21d342e283790199010601c81df02c6094c04c86cb03963fd47fe8b21167203bc2898b19165a2c5459a80410332098c67f4163963a0264207803918b218c46258ff509ee3ff428981f7184e31741bf8c04823f12bc0d6409b893219d204ccff51ffa026404d8c371802142c61f83bf1b6a1c3c37d83d918660e840b1409b9ffa3fd404c809b081e13dc01c863f023e142c6548c150c6207dc12881f50b11047e01e8ff509ee3ff408f8c15183a0efc1ab870f0df631041d08c1102c70e34762411f881e3fd427a80391ffa190c3208159032e1abc6598cad0c62143408f8cc100321d740c2891a81370b3c1628b19162a2cb4285821302c62cd204ccffd0132026c58c8b15166a0664357409b8a320d447fa8517081e00e40ef8ffd0c7e00f4168809b0312018400c811f0c6207fc61d41898d2e3f9c2b9411f96a21abc5b6409b881e00e460c8c1d0c6207645a640998a3200e40ef809b05a2047c6008c110132301208fc03903be1464168803d081e3ff41128189184e080c08f41899ffa06247f2422589ea00e400d81f70c622ec40178c5883133fd42888ffd0d2e3d442c58ef90e9a372c79085230ba2062463141f789ea00e400c82251685026e7fa85110aee0cec20784f70072077c11e86cb039613d47fe863516322c5459e815503322c74129802f16722c242c886090136136437087490e8e07dc79487431df216bc2d88f211b6a11a41fb8405077a150c221450f98ae0fca209c03b032e156a168c059059e0b441628f9903463e7a207c54f00721b2c16782bd03de00e436580911b01088e0cd84ff04450dfe0fd82508083182459e8b2900822c721bbc0f718d507560fd81d484c707ec58a4251832e00ec6998fe4844b00bc5aa420b80860f047a54185830a24ea0ffc6af196506b6317901681ef18bc07b402f805e35fa07bc63d0c7e03da0c3c63d0ce9061629384d282fb3c2c592837318cd058e0fd83bf13a5045e0778c1500721b2c61b8197201103be0ac84e90a1d02f62328fdc8083190431f861f01dd00e60b18039162a2e446008041031e190c167845b05a20af422882c50892056427a8ff5017a30242cc85131846084c0788c0d163e37040f7865504a60a6414a8c1f0c123ffa078c45102b213d4224864308b60b442cc8c2306ea304431483790dce307c5cf809b00361d347a8812100c22efc01a817c817b058c01c8b1517223004020818f1822026627a8099181a0e1c0788541169a0dfc60c40998c52307c26c8373007a3fd401987630eaa30743a3874d0a223be47a88c230d9a01845df801b1b5a2e7a01cc0411722058c01c81170532061c04c8f0b164a082c59440998072058c020818f01321d1c2c58b19030e2c8402486a3166a06b40fa81ff0a222cf47ab8b0d09fe1b7c582818504ca3be405e8f2083ff190c31f858c830f00e40b18b290072058c5c88b19008202643a3858b0dbe2c1408b818f09fe0614132861f167a3d5c58684151e0905f620a8364822f058c01c8b290082058c01c8b91031e13fc58c80990e8e162c36f8b05030a05f477c8117167a3d5c586818716420124809840106b23c2c801418780a2105407d8b19059e0b1431f8213166a07ec4fa85d513cd06160c38dcb03ea07ec5908ffb166905f604c87470b16058c5c88039163201040c7860702fa2ce43048b3d1652045e08b826504f6098c58641178c8218fc08b8e991642216c59a409982c62e4401c804109fe063c321845b05a21144224863d0c7e056427a80990c0e05f459c84d90c12147c59e8b290b323c2c59284ab1f02082a0bec6410c7a061204cc03902c62e4402084ff031e147426c8099167103be28a84130bf502663148b28807301040ff837301de162c3a384ff1722063c1288039081e310a01ccb91008203bc3698f510b161d1c0ff837304a21c4c790840100763f243eb8041031e116c228844908ae0ddc01c863b193a05f422940398c0e3fd41a88041172206a40c7863f051605a411285ff09b2182428b8755013200e464a463b841618ec3aa84d916e205f465b463b991605f45ae43778082063c29141ff81de162c3a3804109fe2e440c786410c7a18ec1bb84f503fe171627a81590b8a1364651437786ee2c7c6354377819a0db41bb87d718e518ee077858b0e8e1b4c7a8804109fe2e440c781590c5213d431d85c50e7e082a31dc03b09ae136431d8c4318f632dc1ba8fc906f21a0c5b845c58b8a0dd428f45c58c86116c16884510892319c64985991e2a3252077c03b00822e440c780ef06da0dd41b985c50dd21cfe14c829520011a7e61786df0d461a7a374c6e9041630ba374c6df0d461a7c105c20b0ca91a7e6478c670d4e2e2a105c033059e0af4105463b89ae136465b8c93163e31ea314c6410c7a) (ReplayFast.packedGroup 6 0x1c1c7be41e583c6079416943658a1a166c26942c58a1a14dc299861d035d07ae0298364836b118424f418b89021af207bc5950c22180205ec02d03160d3c278864e816b02d46ad83c11c8902d61df83c51aa5026602786d480e72f14602404b8132012c03980bd016a02ec58e8375189902d605f809980e602f416782c5042200e428c81b1013230145c18c2703f223e2025c0bd0a3201cc01c81b100e602f404c80f703d618fc03980bd0132248431e891f01ee00e415e82c50596119423f849f0e7239c402585c704fe23fc2e4891d0c46096c228404b8c7e01cc05e8099124211fc31e891f08ca127c39b877f00960b3c1628f710ca63aec478404b8c7e01cc05e80990a3200e402581b5124218f448f80f7059e0af405b81e911c2054c173854f016a07ae2578918816b119423f868c809701cc05e809901ee146401c82cf0c820af431e82cb009606c47ba825911fa075431185c109d607ac47080b502a5115e2348f1688a700a41a4445191fa0b8c48a444985ba245c69843e78ef60cc4166423f963a00e40ce8be68443188469741d580722f9c62f823f174505f6271856c82a700e45ae8be516a2076c61d40bd817a03dc31586f4823f064460240f780e6314205ecc5500e72dd403980bd201605f205ec07302fa047c07b837700e6181c312861b0c5e054c05e8221194a304480884fb19423d540ea40bd823e00e45ba80f700b206cc1bb80730c7a18fc48f80bd124103de08f807316ea03dc80880c3059e0b14109837700722c540d98b3503f623e207bc11f00e60f9c30386250c5e054c07b8ff906ee00e422d84510892115c5f7851d0e921d1c761858b16ce2e3c05a845287cf05f403943778072067c0cc8bde81ef03dc59440bd87a20ce42588919017a2422110c37306ed05f619c84b11e5d058e01c8be482a700e426d84d917f501ce039811f823e30ca039c07300523afc039802908b6112406083bb069103c60cf8191182901ce3418b75007203c40398b8d02c602845f981531621058e01c817d190e32a45968c6f09be06741b8816282fb05f40cf87aa80e71a0c321863d171600e411086c500e62fdc654870d18e501ce3628b5d005a00e40e98bf317d60dd40d184d70eaa13f401e8f350e8e1aa400d83c117362dec03981b317be1ecc1f386f3177503c65ba8039171a03c4362869f17e6074c65446c580722c440e98b308d3f2dd45c680f104420dd40d18039196908863b18c8a81e30d4401c80f104420284592819f003a1a7c39a422181e200e434182211622067c0d988e8844300e40a9c37503461eaa078c0f1171a00e4321863f17e632a459684df033a007477b86c90ea61b9411081f51bce0e847d38ff7195903c65c6868308b611241dd8b5d01e2321c654815316c903c65c68b5d0892116c1dd868300721b144b9819f01e22cc458083a50366238a078c37501e125ce01c8bf716222d241d2837512e52d7601c8b5d170e2fda5aec1d303a22da2362c351007202845928b5d033e2d9c34fc6c50b16303401d869e971b1a0c321863d171713b42b6470f83a2140a341c039059e0af40f486830e1d2e1e0eb8b4897032b244f2857d15d92dd631e863f0c5a0ce433b4b7181ca04ca5b6c31519552d6616382b904b11d5e01986cb19fa1d5a04bc19f03a2025a5aac0891ec12d360048f4296873b042c04b3d87e639a46d44b398c461d3a2e5c5cb1e052c862338b1f8a4203cc5844105820a1ce2369c4650da52c667e9849e8d8f0b6c3634b0d861615f47394b0985b637924f3c30f13cd2c161448ed2951f0c4429e49e7851234ea4cfc30d07a525de19c8e168e8b3a443a2819f032237ea49fcb8d05a52496233894292370b947b4813690b70b9462447d783b60744712468d8d1a19223b1c0390142074c617470f859e1c3a3aec0a119b2337a3a6c03903d11d2e6d28db1032e333a3a2cdeb032a385a3a1c3011ee51cfe0588c608e2711fc2f0426384c60b32387c03903d51c0e17281d7026d1bee16d8bd48dd30b5c5ea46af88ce1aba373c6b305991b8630c8b028d57312407286aa8dbf04045b946d3893e0b747e946cd87aa1282363c71d18911abe24e86a38e3a0b3231dcd831cb60fea31ac1290d5a1c0c19546318b8e34ea314ce7b1f71187e18f853c8b1b0bac2c645fb8b721716179825c8b5f08c418d8c6c8b333a2c09a458d84620a2412e457385ba2f522b7c231051209f6187827c84bf0a640b4825e8ab70c041d5454586362ff22a1c0e51ecd15061708ec68a47123c211451f833e064470541d983b23872256c48f0849110e1888f0888570c6c6e8440f83a2346a202cf8707f10fde178816917963a1a0ffc1ff18610f6611882f11dd50ef67d5808287670b44251438797fe25d21bfc2eb067708c4144853e85a33ed439c42638d661ce425142518d6a1c9c1fc422585d2088e3598e7108da0d6a10bc471093d080e23e849e83ff3a744ba41f78b3e036c5c241d99c5e101c6c841ad9a2a02840e88e20831315142a38216830b12fc263856e82c700f400e86c681e307b44bb404183ae156a01cc0f1008200e464141178bce108a01cc0390d9636041d982cf057a12b2078c0f1070e0332078c11f00823132077c2e91d1a25d204cc0ef184d010627a80411e0e00e416782c501e2084c08b80991865045e31f893f124a)) (q (ReplayFast.packedGroup 6 0x1d8c3e587db04360cbc38086b3189e20b200fc01f01960bcc0ae815902a60982065c2df03aa01cc14e822d0e1a0c9c098815d02b20c643b1815103b6119c065811118c20a1c05d85c70366146424c827d05fa08fa0edc70d02a2051423380cb9f9a032a0a8c7390e821acc34a832b05fa0b343e8414586320574088876481971fb43e487d904363bb200fc499026204ac16f8073003e0bdc2988678803f04c43b1822d05be07540c7828b0dca1d8c16d832b0e0a1bf4233801f093e11f43e2401f86561c1437e84671ee61c043598e630dfe007c077849f08fa20a200fc07b003e119c7e6815102b2153c38181cf03b62f8c6d185d3019608141338269028a35f46df878b0fb20f0c21084171c39081610187fe828b05646d184d104ce09a46be8dbf028a3cac63a82051b750c9e098822d05be07540a8815d02b21f3c3c782d902961d8c42287df08ce086c0de82fd064e1bfc38086b31ce2398c09b82cd01b6038406e807b0fe60a2c130880505e6214431b87c3178e174c2ab855303b6164c362438b85fe0bec3cb413182621e7a10bcc4f0f3905062408216826308b40ea81310516002c009815d02b203b413082d502810cc607f820e82833ee437f87011cda1acc62788011dde122c413413180e6053c11682ef05fe04c43de83310f8d04c6116870d05fe18d402c8fb90e021acc37f8e6d05fe18540988079026a10ec235881f07ca0e2c0a0433188d61a7a116c2df03aa01cc40b87c1045a0cc414587e9101e1aa42d586b50e4e3192198c2e50f320ace3fd80ff041e203a0fec20503fa37ba116c81702ba05640a5876310221f54115828b06321fa416680e30d6a1ab43478129024a016407a81b3050e14642e3860e8457119c40b812b0ff60a742e4881d0a620bcc40c822b0dfa0cc2115c63708ce0c0c0de82e50f1a05440ac877b056625d4116822b0aae154c19887390d6604d47e08703003e01ec0ed86c58302368a198c49f08fa203216fc1d500e60a6414986bd0d8a1f043f487fb10220b7c114876d0f320b3419887630faa06f418182b30c7218dc40e866110311d8e0ad831d0ec51db63fd881109023bbc7368737090206d440746c58d8a075414c86bd00e6053a386c2d705b21ef2362c1d505321af414986c50f7e1ef43e582fb08ce1a7a362c6c503aa198414c86bd05260b643868cb90fde200c4248dd90fb63f3c1148639037a3bf2386c2d919723f1419587010d660b343f846c583aa0a6409586bd00e60bdc298867a8ca7119474445318c7e0c8474b42ef81ca1b120eac1d51ec6383c26584c500da14ca15ecb451a1909fe4058b21100509f63ed8b210fc908fe195876d0c1d07567b1807302b608fc0ea80bb0422085418f8e82847f383c110c62b1c2907563ee87cd0436204a0a9c00b002603b208fcd3f1aa209b46924073866a053403982bd05de18f431f8153023e214c38987f4823f0bbc15e8073029a047a0a9c013001603ac26284d10c7a17043f7870d01c62eda08fc013001603ac0a484c509a218f42e0863f067207543f987ef0ff21e54232830d0d022dcc3f380f504f901ce19c82bd05de01cc3ba8e0f0f7101ce26784c50c7a15b4025800b09a2057411086170a6209fc08f8153184e08fc3d787b103aa318c7998072847f030411f411f82b21ea4613811f17cd0af617782bd0ca60af431e833918411dd60ac8775186e2f940ca8c008eeb05641bb80f117e5194e005801302ba056414b865285df056c0ae877505de0b4c22580170a9e19c4327866f0f661f4c3d2800f000201e409581590f5a06cc3c887b50f6e1ea4240846b12351f4e26584c50a6a359414a806d1ec51ece3ba815b02ba0bbc169844b002e153c337864f0f57131426885c28eeb1dd419b87a582b6003c0ae8b2f05a51dd60ad815d066e0b4c19c800f000201e40ac87ad02563d8c0a687910f760d6c3db848108e23da22d6c5ad10a21fd42d588368b5b16b43f585a70fe51d8e05882108eab36ac0cc8dde8ea71d2c66e81931bd516b62d485ad10691d2623887479a5a25d239ac15b02ba0bb47ca8f9305a51c3642287ef0b52211a383c56905ea3e5237ac7611acd1b9617d82fd0fa509f60ae827c8dab0bfc18087a48d93057418c81110bd60a1a346c68d05c51af635e80e50d7a1b1607187ea8d7b05340a586bd0cda1fac407814b0d8a1e8427186670f491b1641b82ff09bd1af6336866708d61af43f484fb0ff11af61708d831cd61acc40c87a10e023ee235ccb7710551aa66c1880e8d3f0b84718468d8efa1a547e746838cce053a329c0ed04b103ce079832e859704b4097801509f23dda164c311037e0b2c16482ba8b7703fc182846716e50b2e16580b708850b2e16583111cfe06fc17581e902e216ec5d580ab042116ee18880af1e1106862dd8977034236c22ddcafd1b8e068c66742cb85d605342dd82cb0072096c320863d0b7e188c62845bb859600e412d863d0c7e16ec33a463b90ae04fa30ec6b3189d15360e3854c8c03086c3ba459b8be617b426945998b32052c52c84670d661ce452c8203148916660a48a35189e293a29bc1d7065d03ce079849e8a430c0472c86b916111476233852086530b7419444fb85b6166458444e38602137e16b84db88e238c226bce6d1b51114616d8c53189100ee23580e90c75007600e81930076) (ReplayFast.packedGroup 6 0x2c00a401f83ca05e2009c0451f11003e01985ac801701cc00f818f053a007c3ba807304fa002c0098085001e056462280c100023a5c17c824f1025004e039801f031e09f400982a305e608ac4094013828a01cc14686bc8017003c00f800b02b202146228775028a01cc13e8013018200040a783191d2e057414680eb05de17f20aec07304fa007c0c785e90cfd051600f818f00160564039827d0542189414d801302ba051415a8394828b021400f8073031e09f41508221047e0512110c01f031e01cc13e82a10c5a08843ba861b053604ac5818e9705e6052c33d4221899e1d8c1108e82847f08fc0a7422180e6007c0c7827d0d060a820a2c07304fa1fec00f818f054218b4007801302b204543cc80ff1afa361c0ca8d92810b01cc13e808480e701cc1108085828a204a039c4c500e619bc17680848443007c0ac87450442131600f81590e8a063c26584c50a6909f600f818f099601cc176827d1f2a2c4c3ba427d866609f22fec01f02b2358c6b481951ad9051600f821f0289007e3dc85fd003d178e2f18b028bfb072c0a245e985e60a8a010c0710041133e26784cb0b0d172e17881f28b8311dc32745af846e3d4a017c4f5005d16b61298d0089570024002811a872712ac1c98eb48b2704b404382ba8aaf11fc32b45539fda0b32298c6ff1611136e18b8f0889a335cc0908ce888931f5c68742578ad21d3c12b81ec88770c6c6e141e58072079220bc46b16e10f9e23f85ca87cb04ac5f442bf857e3eba1b2c15d06c90e9e1878b04866b0a342d7420b86de082a12cc2c104b10c9e2b08978830300e45f9415582aa0602139c30504e50b7e0058d1e859f0a342f4424d8072093212cc2cf16c508e62498edf0a9a166a116c2390b39076e15686fe82b70bd42b48de8828b1f340ad815d04b205141768f950a9e005c0ed83350785076e0ad815905da07a403c8f950a9e08b40ed8ba10fc1076e1768f950a9e056c0ac81e900f22e840ad815905da07a403c8091104611bc193813702660a9415380db03b60a5414487bb074e1bbc38b82de874f201c0bf826f01fe05243d0422d845a1fd4170815b02b20bb40f480790122208c2378137064f1adc38c82df82b6056417681e90122208c03c8f950a9e0b7c0a6884685bf0e9c414422d82b6056417681e900f23e542a78ba0828b1f340ad815905be3e5473282f5028a05647ca82f51032056c732822d1cd6203a16fc2590f9a056c0ac854f10260f9415a82f903d201e4193870705bd0f962a7801702b6057419383c38c7a3b82193c08505aa0bc4116832705fa136c426432784561f843ed83e712e9096612c87cd02b6056440982ed064e110a12cc7cd02b20b6c1e182ff040a3ee438087050ec21bf41f2825908ce120424f43e582b605740ac863d05ea1c1c7ca81e90a9e01e400b82b305a60c7c41243c38ec61e7a1c5c31f05a50c9e05b81e886470b6c37a42f7860203ba102c2051f71024e16d8b76810b133c262815b02b207a40498f94804300840428ef685bf2084159c46f1ee50a7626584c50f2509fe3a58191033a335a13ec73500e509a616d8dfc84cf0b6c237813484b308ac423422d828a1fa20edc15d02b20bc412c414584560b6c13485ad03b61fbc3fa87eb08ce032c3bd877d1faa1bf434a87f91f9a06d45ea87ed09021f9c0a2879483b709a411581db04ce211a0edc5ad05b6119c11681db048a0aac71841db88ce0b6c41b8e8f03b604c43bd879d06020bec37e883910023f340a2882a84d30b6c134846704fe20dc3fa8d830d661ce425b883f04fa38c213fc27f0fd60bbc7318fef0d661fb438087390ae606d43f384810d921e5213fce6b08ce0bbc731869f0d660bfc17d87390f3a200425b86c9105509a611588470fde099e735882c845708ac11fc66704cd08ae11f822b04d209f617f830105f61e844298145100d09a6228883684cf213c180824f88a220c211fc84b181e20c2116c8510fe639ac41a422b82960b6c41e8b770f3d085e1458ed2840b1bfc0a9ce6d0efe054a0edc46505ba18a439741d58d1a0aac6bd40cb88ca2f1a00fc01f03aa01cc06582df102e1eac1458805106a054617d8450826331a419540cb803e167c0ea8073098a134430380cb0b820a2c127813102a2206469887fb0ee639b4777848b1019054616d82ff06561bfc3808e6d1ce2167c69888071dde122c414413182a21e6440c87fb029604c423888110b9220720a8c2db03b6052c098815083b71e84224879682a309fc5ea87011ce234c44238b2110a504c609585308197181c00f81d5098a1344065828b0b85032e0a8813101960e2c16d84510d721e720a8c0730196075400f8607029e123c098863d0996003c00984d10c9a198c25786d502a20a2c08a85fd084e116474b832305b60cac37f87011cda1dfc35981db02a6085a0edcc4f1071054e57f8cc31e99054600f86070f5504c6065801f03aa01cc3e082e50f32181c26284d10b860a2c15940cb8c0e007c2cf81d500e605740ac814b0ec6032c3e088110faa08ac14583190fd20b3407186b50d5a1a3c092812901ea0164143860d0365032e095801f0196193429840cb80e6075400f814b019604ac31e815b02ba09fc18c8ed8819704ac3038265053a093c29886fb0e021c1435986fd189e20b428e8838803f04c400f822d0296))))) (q (q (q (ReplayFast.packedGroup 6 0x10da3b6c169054108ce119808d01d9125617886ee815b125405687730eda271c23e846709421d0434a87748edb0bf423387cd08ce11f425087370e721dfc35983f30eda398a3b9c463092a02b43e287730f991b1e36381b48f9b1f3423f8451158d1f3616d8fda8f8b118c24a80ad08fa1b3439c87410d661a543e287cc8f9f1cf44d247cd9612313c4f14495892a02b44e982fd0f97128c3e4c74105b6244a24ac49508fa02b43e3c9cb08ce1efa24ac0ad0f8e118c23e86cd0e6e1c6c24a87410d2a1ce435986fb189e26ca3e3c0ad0f8b11f423187bf85fa168e16d8b18815b02b42d1860b94ee0ecc538454388fa1b3439c86b30a85168e0568f1d08fa12742bcc7390d661e422a1cbaf010631244b34495892a2f0463085770f7d044624c867e815b29a44e28a75015a198423e84630d9a1cdc3bf8110815b271405682a7893219f2088ca7507e62a32056ca75064211f42f08a09015a03e608885f70acd02b6231847d0d9a1ce43598a890e761a3c35687370dda28d418187c50aee15e458185c70c16183c26c8a7f01ca150c62485a3024a020403e82a701f202b23e2c47d08c61b3439d86ad0e6e1c6c1e6809503ce03d409287c381ca29fa3e0c083024a03944b3460185b2180224dc49b07e51efe04a83cc8f7b334429a47198c3618bc7d846ef9ce21bba1ffc2ed04620ffc5ce8f2702261c6469d47bb8f6202823dcc029069d1bbe72386ee8f4303d433c45078bd61e8200ec50700391ede3d38534879b11f41e647b59e4e07a23d8ce070f6113ae27582608f6734ac6a681951a7d1ec66f781951c451ebe0e18b6e81ab014406a47ad849a07a23d5c5f7074d1ea649685c912011e9e1ae850d0851036616380d91e4d1af611a86bc8b0f3dfc2c347a589262f023d1c39709ce3bfa3d0c5f70ce91d6e0e080768b0f1d6c2c345f1858e070c14085f1008908b61f7822c80af0d7c02b45af821616ba116c5f10459132e2658db71be206547144193832637e23cfc0291bc5029e25f80a68ad70c440df82ed1d5a1e5c0c4856a8f3b32ec0f6479b82d22d8474347999aee33cc0908d9c8f2f07bc27781e88f2b1b242b0479394122a2453f822914691e4653f853915150b4616881b48f1b16e43c685fa8f1f00a41cb478d9a3a3bc22afc4930abe15945a3827d1dbd022e089810b01151e2e7a28ef08a2b14542868396864f1964193477b86020bec44f443f887e06d23bacb0913991dce18082fd13b11db60728aac8ecb11dc1104327864e09f23b1c1e504711c360968c9a81171c3404580148eb7070c0f7438b8c7e06fc1c5475599ce37dc0cb8e128e9712047874735968e084a397c11302160052267c28d099d159e11882868ac3159c2b080448e1b1c3400a47198bf217c479247178b721d3a311c47d15a90fee2d383fa8c23188c317825c85c7184430d825c81cf039c171470d9e4e34122cec3ef0b391c1e11b83c284df05fc13746f782d23a1c0f6864b16c11bd659f8c4e8dcb11444c346bd8aca157c02245cd920624c42e6893284e30bf435e40ad815a09c2344c4810dc912f634484bc8de711f453946ef8d66399a372c47d11711b5618082fb14ad1b263208ed48d6f0c0417f88ca82ab0bfc35b40ad815a0552001c0ad000512f605684bc8d1302b434446c5860a03fc0728f8c8d7b0bec4da46b9859a287235bc2fb112d1aa6118853e8d1b1cf44fd468385120ab439b41dd85e6153c32581dc8c9b0a8c141460d86020b641f9821b1179164e6af8eaf0369160614b82c888db11c435887730e0625d20eec26102be077222bc2b50edd108635f87830bb2343419fc5c701ea279a19ec515084102b64198581015a2052154c6b10e6e1dcc1ad846d094102b63068467067e0cf422b82a90c6e15fc23e80ad02921e6a22bc665015a19340a487a6855302b40a487a2815b183423384810552115c056849f0c6e0abc39b873916e639b435980f50b26206c080873d1dde21043fb88090cf317dc4f340998132109222bc2a90c1a1204326846710aa18dc22b87390eb1164e19281390b26053a154c60d08ce19e415480ac8cf318342338481093e1ce435981390c9a164c0a78665189220ea326c60d08fe119c19f833d0c7215fa2f3c5eb13cd10861b5842100a6079a2eec5e70bba011231ac289059118a618d85ef0cbd18761f78b5a845308a4122460d8b26210a2fec49501d6051a2f4c5691d2902b619f833d090215fa054c0ad015200522efc59f0e9d131614684c48b27164c0a688148b8b3d341e28afe8b6300b473b45ad88de1a7a2cdc75b0b61164e2c0883289a7134c3b4403b8b5600ea2c0c33f04a311ac0728251189d147e1538c9e89a7187438044cf84622f721ffc2eb1e3d0ff61fe843d07fd026628a8098803b09b400e44cb8a3e1d520f0c1e10499131611885c488af0cf419f86f68893157402242e385c6115c3bd843f0dfa06d21cac4750c9d0bbe68b8448859f0c5c1478f5e832733a40c98dc4853b339470881971be90a6e0588214850b1674223845507763602005c00b0b2508e6005823884fb002c2cd424f80162d5211fc00b168508ae00586f28443002c7bc410d801604320f2c00b0b0105e600582ce82bb002c4e7415980160a120a2c00b0bbd03ae0058f6e810f002c67d40858016021a039c00b1eb5011600584d2802b) (q (ReplayFast.packedGroup 6 0x12740dd8149151a00fc0dd87fb08c611fc25087390d66020c0a4896a900702c4784480188a2260a0a8c96102a226323ffcc4f12b51fee058831d1e111fd603680c48fe71ce43e647f190da156446a47ed871208540e380df0bf21612156c33905591fae18b8f1e8fcf0f5445d4735815602bc00a468b8d160e222afc06d1b5d06ee0dd843688970bd418f81bf0abe112c00b854f1cca193c10981730b6e07922afc31f037e157c73281730e691f460418971189e26323a5c8950b92230a0ddc74b037600fc3e8866f11a91f4633487d10cde2bea3e8c66f09020c443e88e6d1cfa3bbc163873314b91f4623186b10e7a020c514858113351eae39b87391cda1acc77787f28e9706ec01f874b0f56235433288d68f57118c3d588d30b92226a3d5c47f08c61eac3f5849e8f5718d42f0888c85bf044c08582de8e9712040dd803f08c61d2c3e887ab0fce3f8424f87390d6619943f947ab8902118c3d58665093e1ce4359808313390b7e16f80148f57120423187e5093e1ce4359808313421eac4aa47d1890200fc1888463037e1f443f6863d093e199434982c917122c3c2a78b2b1cbe02123f6c03f0fa21f9e2318fe114b91f9624085e08fa306fc176831108c618d43e8866509b602bc00583c3044e08dc04281e902be34d451547d18902118c24f87390d661cf4514474b89020c44231874b0e6e1ce4736877f1cfa1acc7778d0d0bb206fc39e808301ea171c4a989e712b91d2e24083b28e3b1cdc24f43b388c6127a0ddc3b3007e0ef40dd886d037619a410082ed1a7a1ce40dd86cd117506ee17483bd0cd20c44240871d133a0aa473e81bb058e2574399c2910edd0aa6174846305511c76240866905da34f410687390d9a2b4a349c7370e7239b43598eef0e7a28021d9c03f0d260ecc277c3bd10da05060bd83bd08c605047f0873912a60dfc4ae43b385da0ecc27746938af6118c1768693094a0ecc250457b877a2662277c463093e050423e88ba876734f439c428381c603d47c6426b8d66216a067c1b5015b1c7442d403f807e272c135803f015a033c2328abd0cca2afa067c26b007e02b406782238cd22afa067c0ad007e09ac1418309019e1f4411140cf86121f445508aa502823f845b98739147203d473885f7019d09ae01f89cb007e02b41358283829222c2135c03f167a2a7a111caa50cca2a8a067c9e71eba282a01fc0cf007e13bc056826b07aa27644eb86690292088c4ea40cf807e0f5405680cf0cd22b4c135c03f07aa13bc1358ad0819f00fc27780ad05060f5423184a515a22b4c06781491175033e7b281411fc203d439c8a451ce217dc7ae80ce8507194401f87e70159088e1ea8223181e22da111c4630902088a135c47f08c6088e111849e840311f423f88be831715f445d403f807e13bc056814911aa0ecc460409b84c6223201fc09b007e118c24084a10e721cdc736818b1dde26e20c5c0ad0cd21acc187829103160b344d5418b8462055e3b789f2813700fc04d813988c61f6a04dc4ef007e026c05687ab0fe900fe09c80ad0cd213bc3f2803e8273118c24084a10e6e39b46d484ef015a04e40c582eb08c6120425087391ce2080439987ff02ad062e05684ef0272118c0c542019fc229220abcfe112b104e604d848108c6128439b8e6d061204fc07a85f706720a0a067c9e7142902061668886807f00fc14b82eb09461ce423187fb05d604e4251873908c63f843f686ef14b900fe231803f1fc21fc201fc46306121d2c7b2803f09461ce473886b31ee239cc100857b02ae09ac067808114b91f96056830f0522052433487e48403128c39b86391ce608042e982e904c628a23ffc3390ddd1fee3fd8fe114c11fee23186b30dde3f843f947f99ce227dc4fa87331eba253437789ac8fbf1f7c0fec1fd1a9207ec6a0418b89461cdc7368da906123f840c589f902f629223fbc06901891fd613189aa8fdb128c39c86b308c61fb47f0808312b91fce04189608fe3098c50047ef810621c23f6c46308fe12843f5c7390d661dee041886c89df02b433780ad0ef613bc3f3c1490fcd1fa60438b5a8fcf0f5423180ad159e2b4c4e988bb0d0211fc1858b73148a3dc424f80f50b8e1ce44f386b30e7a28523f2c4a30e6e1dfc73687e48fbb03944f147cd88fa1b32277c77b015a13bc3e6830f0672128c39b877f1cda1f743f2c7e507e622ec131876f046228523f2c8d71b522b4a3eec7390d661cdc43e89f313be360c3b7823113551f3623184a30e6e39b43bf87cd0fba36a41f988d68fc326f47f088808fbf389c70481f91aad1f7643e87db9fc226e23bdc665015913be0a480ac88bf04b422f401f89de007a366c4630d99068619c81a0879b0f541e6463b85fe1dea10bc317042d04c616d813085970bfc31d42c385860b2a3ecc2fd05f626ba3ebc2fd06020bfc44047d581b630d22ccc2fb0b311f4e39b81b515551f4604f89428f9b22ec3e3cfe11489195e23e85a289af0b6c32b40ad815a135c3e389c705fa114454d47c789ae11f43e347c588ce168a3bac451158902b605684d707aa274c2aac2fd08a22b0a2a8c0e31f19088e17482230e71135e05684bd94d212761ea8a74831712040c5849d01fe1cdc26b8a46810334c42c8807d86b625d4040807d0aa2155425e476d85e21d843b686ee8ee71cf444140ad815a) (ReplayFast.packedGroup 6 0x26e040803f013604e40a482ad88c611ec24f87390d660ab209cc4630a8604e204dc14908c61a2404d86cc85531204154409b8e6e1ce473686b3093601f46d4871c810300d431f8499010208c404d863507ca053a04dc09b007e2a14231847b093e1ce439282af14fd0366118831b051603620e5c63f05e223cc0e0831b046204ac5ce817302e20574086c10d0acd036638880870bea3b4a04dc08101360a2401a866502920364231847b093e1ce439282f10dde0abc46240d988c611ec24f87390a860a2417886ef13e1026e0408289006a00fc332814901b200fc39c82f10dde2baa040c081007e026c065846308f6127c39c86b30e6e39b40e580950162121c3b941cb83961cca131c6b30fe629ca04dc081007e098c0a4803508c611ec24f87371cda06fc18d809b1b4e121a04dc7e70135098e13181490d11098e1d987390d661ae206ec0b703cd020601f808104c603721d1c2cd1411098e040846308f6127c39c81490e4a098c50282af87d603941fc426388c611ec2ed40dd8292032e503868304c50206065846308f6127c39c86b301ba020404d42ad8e7a223206ec46308f6127c39d86ad1bae150c06e84630a8611ec24f86df055e1ce4359839b0afe0fac3e740dd81c6268a065c0cb01b31a241d940cb8e6e1ce473686b301960b3444440cb88c6032c1ea807c8197120423186af1b5201f639e8a12806b1dec156803f006a01f4231847b093e1ce435983250fa101f64ca85d901061acc39c81b515b500d6231803500fa11ec24f87390d660b6c62485a305f6294a03ec6d50fa500d623187ab0fc211ec24f87370e7239b43598fa50f7e00d431e823105b604dc624807900fa0f944f1407d91020aec740403588c611ec24f87371cda3e943df87390d6608c417882db026e01e401a880900fa08c44fb87ef11f500d616d846308f6127c39c86b3026e01e439b8e6d1f4a1efc11882f1101601f44fb8035051a14fa03ec2f1037e1d341f2403585e2118c23d849f0e721cdc7368fa50f7e1d0434a880b05b61acc09b807905760cac15782f91cc6037406d873b0d1e39c44fb87e30ff227d406586490ec216841d18171049a15fc0e083e9021a036401a807d0b9e146c307480b91b634f444048098462236c43287ef851614fa3f0c4a511961f843ff89ea8fc30bf43e9c45115b51a4e118831902560f0c0e082f1173a1a4a3d5c4630f561f4c23d849f0e6e1ce473686b31f4a1f843f787ff8162136a3f7c73d111d1f8616689ac8fa7118c50f873d0d661ce43e68aca8f57118c17e87ab0f8311ec2d147ab8d3e287a3bdc77b05591b3636681b515811dee2318b1e898b16e4262472d8baa1cb224dc9b51dde21e2156c2ad09362a32349c28d0b722e5468e8145021a34ea24dc03f08c605247dd849f0e721acc24d877b0d261e4c3d587ee8f270ce416446938e721acc39e8693111d1dee0a4846315da1f842a188d68937118c7dd849f0e721acc39e8083093628ac31a899c8937118c57688d70a8627ca156c463007e126423f82ad029e2a1424f87370efe149451a846308fe127c39c86b30106126c058873389b625aa24dc47f138a126c53a42ad88fe118c0a482ad0c2a127c39b877f0a4a226c231847f093e1ce435987370efe185439e86b30ef622341768635051221f43778c0711aa19bc46942ad82921ccc0a48793029211fc23182ad11911e4e23188c913ca11fc24f8f651ee21ce407a85c70d66279c35c42a994aa3bbc73682a915d51cce2318a551fc22322357c6af134d1c7639e88888937118c1ea849a8df314944398c0711391a0e1ea8a728807100c37c408187aa020230ac30d0dbd182e23d85d988fa2b2a2a1c3090dbd0cb614486ee84471bfc236832c83770bec17f889282a33c747f08a2c807f00fc11181bb02a202c4630859908a22aaa252c2db08ce120417f8b18837705440dd8a68893b1cf450140cf94de258c532847f019d112e23e8b18844b16641954223886e06ee0a481510376088c0a888b1037611fc01f81510fa60c447368e7d1dde0b1c3998a40837706ec0a888b108ce3f8452081511162120401f8467093e1ce42f08a0f0c6a1acc23382250cca260442d8aac844b18d414482eb0d66126433a82250f4a19e47e0843b022601e400081f2837700fc0a881bb11621294340849d089628e224ec4670939112e23f84670bc2127c3418a0a837700fc0a885430946119c39c844b03761acc433885b1155150e55d84a30e6e39b43bf8d0d0bb203d42a186810b8e279c520454384c6283a24ec30d1ce60f144a1444b9166172444942ad893e0ab439b41bb88fe06ec38e42259ce225fc4be8f5d0d52253a0ddc47f0c6a2e942f0888482a3150c0a881bb007e02c4630814907aa118c522849d05b60bec5ea869f0c2a1c0450a8985044a112c56845438a8606ec01f80b118c2182c3c982d90b323c023c9c0b118c2128c39c87410d661a5437d87fe8c1706ec3fd803e8a871e4c0dd803f0292054423186610c161fec2a1460b8cc2182a3c9c151037600fc05881e701ea052440484a30e721cec35986ad0f8200fc058814918c2112c3c9480982920442403c3e90df120160b681b8894311f423f8a7882a306ec01f831d0162318463880f509421fec2cc880502a22b9416c820e900b118c30a895d05b63fc2250c1bb0292))) (q (q (ReplayFast.packedGroup 6 0x2c6c05b80bf0aba0eea21ecfd10cf9102e18f85bd08150e161c28628847308e42ae85630ec609f42db861c847311dc7d088f70eca16f42c1823888173b4c32c854d02b90fee2ae856302b90fb62b1876487d321ec3f5888a87cb02c40f380f5041e2b721eac3170d15076e0ed832a8767192c63e43ab919a0e4e4f68b3d15990d963598266867f06fc18f82f509b602dc05784f90f2e1b240f2861e845f0fac1fd4003845e000a183c48d0c72201c31342af9a3a034a0fbc1691d0e1e6c0fb8b5884eb070c043426382ba197a0ddc46f1f2d00ae125802a83370bd42b284e50c9d05460df83170e0d049e0b48ee30362030428680df1d0d038600280b2819f1e7416384ea806b01f4067866102a20ecc092807d0c8a0c1c11e8035020611ec25b87370e761d04376872b0d5a1a3c34a86fb14d617447678e8516d6102c307840904ea049c070803d033613641b983ed00c216cc3af869c82a30ecc0928263006a28b416d84b70e721acc6248a3a824b0d9403ec12508ce01f401a8fcd0e821a540a881bb0df629b20ddcfcd0e821a5401a857314d1054601a826300fa04942338fcd0e6e39b43a0869502a21ce473886b308f6290c51686c104c6033c01a87c507260cba0a8c15107aa0cfc73085731125049603e8263006a00fc51e8a6705f61144553407d80fa19a4067407d84c600d401f82af075606ec08184671f9a1d0434a873b0d1e1ab439b872b0dda11ec092812700360f94767807d0ba229b4205860f04ea16941f443e587ca29aa0ddc03504c6119c157803f019e0eac0dd8fcd0e7239c4359847b148628b436087c501e60e4e3ec87030726255a0ddcfcd0e6e39b423d833f02a20b740dd8b18875728f453382fb07561f12157c14908ce00fc01a8263055e3f3439d868f0d5a1ce473886b30e6e1cac376847b07aa29047f088b511660ba461886470ba203842d282750816183c09383e98a1201241b9819b09690abe51e8fe1055d0f9617d87c487ab040c080889282a3054445043cd88ca1b02131c0cf006a00fc1318aaf096e1ce435983cd189e2aaa1e6c66514d10eae23e8a9c86cb1994067426388ce00fc01a80cf04c62abc7e68365060e2af439c813914d21ce473889750d660d6c3a086950a6e25ea183c467007e00d41838aae86cb098c21b433f916a3e945364263807e00d4131833f051208c417584671f9a1ce429f8abc867f119c01f803504c60c1e7e687390d66119c39e8a0e84c72acc13182af829222b2131c481055d033e0678035157d033e0678035007e2abc520810588fe0c1c2ea833f087a0eaa067c3b3079a098c1b28035020a0c641ea82f304620a3434980cf08ce1e34318855a87ab00d42338fcd0e721d043598695093a39bc507410587aa131406d84670c2a3f3408288a087ab119c30a88a10a8222121e6c263006a29a42908aba876700d401f8aae84c705241b2803504c622c41d1c4670c29098e01a847f007e119c45682630cde2ac21b2c03506ca2c8453443658292119c01a83650c2a22c21b2c47f006a00fc1578ab2867f1494081872c855f0b4455342ad838a0052154c28d0d51098e18685c90bc20eac5b98a3d067e28320d1c10302022242040c28b184900d60408035007e068c25b87390d66313c04189888347263c04186b30e720aa207bcc4f1435036617a80d881970c84108407d85f6147c5ea4035807e00d4040807d04c6118c23d849f0e721c940d182af0726277a03ec0cb0c7e118c03e8365055a03da1c9c321100503661188b9d01b10ab609589e5055a3a042cc436585fa0ab632b8ac880fb1f2c17e82fb05fe0ab425187390d6601f4346847d0ffe1aba156c6890bc22222137c2fd1f9d098e17e84630f81068e192843682830c94088413983961d8207bc4a51191032e1ea8ac88103020401f80cb01ee118c23d849f0e721acc041846308f6127c39c8725055e259a07bc96904c6020a065c149006a02040658665006a19a407b88d509de15ea07bc46308f6127c39c86b30106266c0a089988197020401a8665006a00fc34486cd0e721acc06586690106264c0a089908197020c435409b860609ba040c0810136032c01a8463007e10dc07b8a8508f6127c39b871b146a040c09c82f1055a05a414c81a2855b118c542847b093e1cec3568393121a049c02c82ad187218ac70a81971bf10ab602c862f0c5a3e147de413983ce025405f84bd14ea36741e685770dc103de01a84370642200c01f8035086e125c19082f108c60444542847b093e1cec356813902d20e4c093812500b2036c59d8c1301ee1ebc04382ad1af103de190849718262c0c07b84cd166e0d941304393820628d209cc46308f6127c39d868f0d5a1cdc37682a1146a040c09c88ef121e0c0c5b58ecf193e036c2cf88dc8273049c092805901b604e2156c6bd04c1068e5e781ae827330e460987bc819705243c980cb08c611ec24f81391136040c01f81190e761ab43f38339034621840938d971b2a01641c987fc8347049c6c58d971b2a068c1c98d988197052406542a98f9a2b22065c035007e199415488c8813700fc04d8463019611ec24f87390d660e8a04dc08101360ecc01a86650292118c23d849f0e721acc39b8e6d055a1b7c24382a5012a15ac03c8136876700fc0a4868908c61b3439b87391cda1acc3468eef0e39) (ReplayFast.packedGroup 6 0x3ae0a48a7480fb01f44d582fd08ce0b6c22582fd00fa114450840a988a2286a03ec07d015200d423382db020e049c07981510e721d043598695026e01e40758569028204e60e581ec81d711dc17984970c7e04ac075822481e7049c083846702a21ce43a086b31ce21a5473186fb0dc611f40bf83cd070203cc38189b3027225120bfc0e513c1049e0838127164227aa083c107064a181c15340a980fa02a40a887390d66398c07289de828305fc25b81410e7105fe138845113b50546233849f096e11f44e841418e821acc34a81411cc502a603e80a9020f03e423381070d66398c371847d093e1d0434a814181ca1bec4d9410788ce1c0439c8203020d02a605484cf13dd041e37d89b0815302a47e287c88153119c28e849f08fa276203ec0a900f903ae0f9838508c60724070c107181502a601a80e101d60bcc054847705b6119c190863f05fa0c94095809b0f8a110423e8f73065601e437f87010e0a1acc36d86fd1cc6128c06d83d11002086c0de85d3044e0b4c0ee8c8881d7181c0a040e185b6119c17e844b05b6119c17e8b1905fa11ec2288ac081530b6c23382fd1642114458c847d158d01f603e80ea81371d3c0488569177a02a42de8661092e0c8407c83270542026c58140a98122095a04dc0910ad20bcc0f8817102b6161c0e08513015101f603e8661096a2b8203ec07d04e60c9424c867f02a21514048817f013607dc10e892f01c224120fbc2fd04d23b4407287050dfa12dc56b417f853207da04dc5e30aee151417e809b043a1144527892902d20c8a04dc54505fa09a43298ed101b603942cf86ff149e097c36e86ed125205fc1048207012a0ac40f380f5013509ce0a8827308fa1552139c2db08ce0bf41688ee9043626220a8c2fd02a211f43ba41518d8e2b8a07cc32101f103ae0758150827711dc2b4843c81d703ac19284990cfa1c5c01a40eb82760bf44ce821b01d504ee16d82730c1a04ea139c2fd130a086c134824781ca2b0a0a8cb2105fa05445698ae5045311f416840eb84d2039457240a98bfa03ac21683f10151054616d84670c462c6209dc5570afa2612093c4b70e6e1ce43bf86b307ce1f7473140e188f60bec36940dd8612394a06cc00701c101ae03580650029002e12382f5001602442b48e9501b219940a480dc821b391472a8d5b0da2393206ec3ab15e50366123800b0e9e02442b480d905ea3a5406e8b390c4a16246018e3881bb19f406cc247029e002c17a80910ad23a543a781ed01b22ef40e582530276054206cc24705ea002c048874f0ad23a540a7866103da13cc7b585c30b0e1654581400b848e049c3fd81270292091c00580d9021a049c349813b0cc209cc62d80dd045205fc6f5862f1be1037606e890a8467023458b410d81b204ec08682a102a337ac139822902fe242c37a8926821b049c33e83130256002c12382f50c7a08c447981cb173a07040a882610c9616f40f6815d011a04320a8c0db01b204ec543832f02a21c041b289c882a30bf419784510e020d9455440dd88a2249a06cc247001605a406c85b905322d8411940d9848e049c00580d9045209cc33e8497062605a409582f502a22ef415b808d173a037413080871826030459d40dd9de203720a8c64b02a109ce4e189dd136e11420a8c247001605a417a830304e629f455486fb05661c0403c86b302a109ce2288a86845328cc4db822881b304ac18c80d90cf9049e0a781270cde199452c88cd07262bca122c2950dee030477142339d0e0a6412f82330e2108a62288a4c82a33a1c13382c717e1049e0a78665119a002c12382890cde049c17a83fb15e6108435981510c96360412381ed00f2030420b81a1124d054614482310b1a3474778856e824f08c40938e3d04ea1c4209dca8713da087449a400b848a05243378245001604ec4fe8a2311161a043328a24827712f40058245098a0c4412381bf045205441398ab7119e11bc09d8d4e84e709cc4664151947e22642378e7d1a9d002e12284c50622091c0df81f505ea18f426d833f015e002c0a883e917ea28920a8c247048a131419f8311037e136c057800b0786089c17a8151010a07a40af84d917ea133445744d9957213362378d34845308a457a44c5848a05241d58af3097b1994122c247048a1fec0a74245950e09141808ab50b5a2882122c2450cc22bca122ca8715de2ad425e89a90b5a0aac12244bd897a0bf42d644bd943226a425ac2fd08a1091612289dc893b0c04228440b81563db2114ca5b04522b7a16cc70d049d091e2058af3132e0b64543849d048e102c57982d9150e265c56e828904620c3c0a488cd10b61dbc358449d94b205244668bd9093a1afa1c9c68115dd091e16c8a87048e19bc5774247872624d45108997048e2b721c9c2d9150e28842058af307262964139814911990e4e16c8a8708162bcc0a488cd191a0e4a205c2d90cca2a1a1fdc28904623e2c29a850d074d0f96172820e848f16ac0748d831d56091a1dac477042e0a2c1fd840b1f410b6616c8af306020ed216cc2d914b20bec1dac45115b90b6625a899705b20ed41f288cc876b265c25a8acd09160b645bb82ff15d217dc7dc82cb0dfe03d473683b507a912d64f689970c021c0424ec6b310b62b7224dc3e30fe9121e05883891de60a6c0e3c1c71d45118e0e4847703ce)) (q (ReplayFast.packedGroup 6 0x12642198e14828f11840da83eb0809023e7368e7d120d019e033808f036d04a669b8738823711fc305403f807e00d2087c37506e23902084c4471d4903b612c8212819706dc0d8806d019901a60348804811f0854108850b04b100fe01f823d013612640a4808f0a8a0a3411887fb0cf60bcc23b843d090e0eca047c0cb047a026c058808f007e19843fd831d03122e2a065c23d0136023c47b80b103ce00fc24c80cb053203b430b86210a5214b412b8045046a30b45ad84ab0236034c10c825c81db0a6405881e701da056458181e50b6a30b411d8633023608640b340ed85322ecc7ec88e4819708f404d831d0162023c0f38211057200fc3fd80ed0956032c77882030c4a1b2c13040ed83ce0c746168b4f021e04240f283450495023e24c81490cf611dc21e823d013600fc2dc82f301620c747d781a7011e18bc14c862d01da04a40a0c0291d7d04a61d883b9018903b611e809b0ff602c418e812b07c62d7c3c7814100b21b2c0a3826108f2036c09486ad0e761d62047c23d013612640a4867b08ee023c18e843d0ac602c47d7855d007e16e417987fb076617ec68e80ed0356095e30b8529047601120d5c0b103561264218863317a60a6a0d5c3b90935023e11e809b063a12640a4867b0c7a04ac1798477087a02c47d782d3038a17f40478029076203120b3c2990196079c218861102ce36ba09cc1ab0271094e7e0835b1315092e1568210848b36742038e3e8453085c6ee821482db14ac297804481970b1c065402582da00945ac4225858e08d40f28212830f18fc0c3421b8f023452104c52b036d081e7c58c16840712ac7d78d2283ef1b2c26541f1867230e201fc149007d072e0e580e50f5224aa0e5c13505ca23ac46f85c911d9069e058831d053608447508e9f0a260962088c1bf05e22c1a01fc03f022104e65b08210807f00d424c867d007e08f404d8499086604e40d384771f4216f42db81e50535069e179864b0ac615740d380b1069a023c01480c4834f069c2c1829a834f02c40f380e1092e0c740958045034e08d40a040e180aa03820d3c08f0fee305c5a041419de2098412e801f0352069c1cb4139847a026c05881e7092e11dc31e812b07623e841d48596807f08f404d8499007e08e433e4127838a3412083c5470ad9026e09c809b015a01f4083866f024e150c23284610cd20502093c09b00fa02b409c8107039608c4337829705d6049c7e68f2311a9072e04d807d015a04e40828669020f072c08341059136041446b410785d607c40838231051207dc2328f231f9907de0f8803508ce3f3446a88d30e6e1ce43bf86b30e4a301c463885b187a177c4384107820e231c0828894820f11ec25b83eb0e6e1dfc39586f911b2041c44f41f185d607c42328fcd0e720cec2008499086604647f7889502060ce46cb41f18cca23520eec8c510b621ba0e5c4670a8504ee1688ad6827301f405681391192119c1848943013e2b2209cc09b027604e20e4c13f1dde03d42f38a5c827704ec05641bd89023f841688a4e82ff1204233849f0e721acc7f08a5110b6257a09dc17f0276119418484811286127c04f873906fe1f1a09dc13b0316027c568803f01220aec184863d0e9e15a40ad824504ae16f412584671fc608cc1608b7304a603d47a983ff0f8d04ee0c5809f0902119c24f87390d66261442d813a83170c24492417f82fe062c04f846506122dcc07a86790f8d062e0bf830908ca250a0bfc6650612119c4a1809f16e63f8407a86791491054645d857d11ad04e604d807d02a219bc09c88d482a3026c056807d02a2055e46988d5181e23020a8c66511ae0c2c233818b1ce505065628b3d15cd04ee5618b3d15c904e645d847d026f0b44460412788ca118446241258ad23f8a07dc2a9084102b64d5807d015a026c337812513e21194240849f01f61ce417582a8824b19a4440847f0cde21fc168887681f711943ed40f385521ce2056c07d013627bc24c887d01f619d42408125015a15a43a7815b1fc6092c160825301e6119c24f81570e6d03ce23387da815b1204056830f04620a24233849f0e6e1ce43b786b3129a216c4f140ad8902119c7f0849f01e602b44d940fb90fa199424082eb01f63f8424f8739024e04dc1968c0f136504de24080fb093e1ce43598fe113c226ec62482a50dbe2dcc3d089e8824f120407d849f0e721acc7f082eb137208c4144853f13c2216c4a540fb88ca11844f040f98bf20e9a04dc43700fb01f404d8149138903ce4a689490b92250204dc149013601f450440eb8e8a05d461c40e1867a03ec581409b81e601f407580e10932052401a809b0cfe02442b48139093219fc01a874f0b3e04ec39d868f15122a147678a348137026c33f40eb8cc203ac23e814908ce15e424f40e1806a050424b8385029203e411883210c7e04ac09b82f308ee07cc09380e108c5050601a814908ce04dc179814112d611f424f87390d66216c53f41418292119c190863f025628bc53889650606216c0de82e50d621acc107873901ea127c2318441127d04de09b8a8a8277119c25b86f3093d04de53a822914fd041e08185d1081103ce03e80f3020e00d423e84670932052424f87370e721dfc35983f31506216c09d8970820f03cc03e8106824f116c63c410788ce2c340a4847d15220b4454140f380fa) (ReplayFast.packedGroup 6 0x3e207dc0fb1a22075c68540fb9bc2103c71540f9890204a424f40f38ab22a2a076c21f11f1035618f8bf881971ac43598fa3017f39b43bf85c4815f0c6c143403b9b061acc39c843f007502ae1e384028113115c15440878a9e005c13b40678902080201fc63f063e2e241788091007e0aec1c5403f812201a408880670029009601a8499047a026c01f8025029e0bc40df83110592024415d87ac81031acc23e8efa804b00fc24c8025029d01d62f28216804b00fc012866905d601d40408fbb010e022423280ab15da12dc7f087390552297a055c4650c2a04ea044caeb07462bea043c8d5119212dc0798104810300fc012866900ea0204240808715f60b445724087807e009403a866901020c34043803f0cd2020404482eb01f5022624082d108ca3f8452740878902266c0e486bf0d66216c571408191aa235c23f813680eb0094337803f086d0096012803480d30714055839f011201da033c0af1f5d0096012803f047a026c033831f00d208c403a83b5042e020414586d7169a3cec65782c302cd01d60348231047a026c033831f0932061c03a867f05d60ce41d385ef0bea059436584f104b501d60338499007e180a034c23d0136019c18f803f093201a4301867f067201d40b781b1035e139405d813880eb00fc012823d0136019c24c80690c0619fc23380870e721acc19c82eb063e061c11280cb012a02bc05f80bb016e13e40db82d3152e05f403a84451dbe3c3406d815901aa250c152813481ab1acc01f80d5034e075c0ee886b1fde21a2065c23d0136019c034803f004a1264301867f08ce021c39c8339042a160c0658533093601e4359841704a5021e25b8689093d01a601f806709320094301867f06720bac219806901da02ec273808681db00940338499047a026c01f86030cfe0bac19c8069063e10cc10a82110cb60b1c1038c85068200340768f751f2101a601f823d01360c7c24c8433044a2d5c2cf8f190a6a01a4043cf9101d901a601f8d0703ee054a033c4990cfa0ce411e809b0622009401f806700d2085c0408229169a3bc405d86130b1901a611882eb0ade2d346914067893219d40d5823d0136042c0348067017601b407c4067821600942ff84990cea19f419c823d01360c44175818700ce03340d74067835611dc03382090a9a011404382350fd20abc12e40698216126433a81ab0cfa0ce403481b700da0d32085c4990cfa0ce411e809b06220bac012803f1f7610cc08585190a7610d41098215058e025405d81f106861b2c61a819301b606240a385cc8217009424c803f1f7610cc0fb818908c206d439c86b3039503e63b3821481ab1acc1ad88d4804b12640c3823d0136009411c867f05d60ce406a87a50cf210ec0858113011e1faa06ac23d0136009424c82390cfe03e419c803f01aa05fc21c811d01f20bac249823900d206dc05d806301821dc40938bab002a0fc421184250f163c320bfc0d5047a026c0128499047219fc19c831f00da06dc297822502fd069e23388d505d21b3a0bfc0d5047a026c24c8187004a08e433f833900da06dc29780f905d6124c18f81650bda0fbc0bf837b084505fe06a823d0136126401282390cfe0ce4036838d036d05962df836916fe0d2c12d40d5847a026c0128499047200fc06a84390a7607dc076c46710c206f40bf40d5868208f404d803f0932009411c867f05d60c7c19c80d501f2124c0768b6d03ca0fbc2138165087103b618f86590bda03b20b2c23d013600fc175831f067203542498b6d03ca0fbc21383790859054e06d8b8502fe218a07cc5830be62db2012c4990cea06ac33e8339047a026c0c3802502ca054c3f680f9017614cc0db4153846206ac23b8339062234a40a985b7017e0e9c2fc82590421059611881ab08ee0ce418882eb07c6054c03380f90102102c2a682de82a708c40d5847706220bac1d98d290b6e0e9c2fc8369025a11741dd8f1b07b5023e1278000804b059424c8675035619f419c823d01360c440478153034e1d9c10980250699069e24c867d0672059404781530cea06ac034834c82a700fc11e809b0a7607dc7df8189036a1cdc39c86b310c2054c42d88ec811f059424c8675035611dc33e8339047a026c18882eb030e00fc1f1808f00da0824033854d0442021c022854f0c3a0fbc00b85c7034e146465e81f0834f0e5c20e827680cf01b410483e31d423ae42c28259073a0eec1a180b70112019c1618b4a811f059424c8675035619f419c823d01360c44175803f01aa023c0d384291f661b2c3a241a786ba14d40fb4165893210e433a81ab08ee19f419c823d01360c441758187034e01b410481650a9a088404380450a9e08d41f7859d002e104413b41f183e207cc3a885bb14a507ce233874b118d07c623081f109021d444a181b5060a1ce4135896083e308040da873b0d1e183c469416580da08247508eb90b0a09641ce8b530e620d0c05b80890372019c0b28b4a834f126421c8675035619f419c81a704620bac1a18d230add06ae25f84c107d9069e24c867d0872023c783838d03e1023e11e809b007e126433e82eb06220ce433a84771f7e06240da87370e721c94430808f058e34a42cf83430faa0ff20c4c901125624b4340885c81ab3d1469182c701aa08420b3c31f046210ac0f98217010207141158f0c82b3)))) (q (q (ReplayFast.packedGroup 6 0x8340c94007807e04f40638007007e037c14886170bd6186406881751f2103ae00385e501bf07cc06381f081a30684061816102a500fe14780d1051e002c00380c7007e19d430b86550361034600383111d8217d421586590176084c0db81af09d2096201fc00706220bb40df84430a7a02dc2888ead0f2e059c385400988ea002a003c339018e02a40a6800b0292001c0638009059e0c5c0e58161032611c46d08d350d62089c1558e6d05020f4c07a81bd1a1a2db40654009829a002c75982ed016e3a542a780e303fe072a003c0df00120cdc0034009862e397a003c0df01a20024003803f029a002c063831701be084405d80eb0caa06ba075c57101d630e40bb81ef19d903ae0b2816f077a051a01fc317042203440048007029a031c05d8655035e0d0c1a28ff301d604f2003c14d001605242bb8317018e06fc0428e950f2e3c242a7823f0e16025401f8ca7030e001a068c4b9058e08dc39a8388818f0e9c117814d00160a2411882eb062e309406882330cb208d406386d904b608442a5867509ea051211ac659001617ac33a423384620a240a4822f029a002c65785071e6d08be1758231074e0b8c144814d001608c4786422b81c602a2114c5630891033e17880cf03d905c6178823302e2033e06781e8844b0a2c1ec41878e92061a110c6630fad08661b78cf4842f19fc2a2867a841f277c6d48ac284130e0c6e9415d863605742b3864c840f098411882a084070c6c13142019b02098427681cc82872b5c0fb8ae0813f229453a8a8d0612122c04f81430afa2fb20e9cebf069239dc2e040f981f2074c0a68a6883a72aac0e9849d157d074e55580f903a6199c55d41d3840222c417f8f1303a508060a580f883ef024c09ac1f7029623042908c4f01ca235c35a87270cc604d446a41f7801603dc16d81cb0253357c2d387790e4e04a20f9c00b039506d6180878883571bfc236832e834f069c0c581cb0cde039a0d3c1a7151219b454541a78ce619c457c417d8b22166c2eb415f801619ea044c28d04621bfc0448700820b37244c540dd8fe222c2056c1010206226a01fc00b015a03742a78471007e16043a381aa807f06fc176809103d2057c00580dd05d202b42a781a712ea1de43758675007e05f40d58105036907c6054817b01cd06260668fe2827f122c09f410d81fa36a408d40a9831202a40a5888c8153043450482ff015104360a68188804b0094086400b804a002a0b0c02502c107be0128ce283bb009436841d3804a3ac20e5c02515e1072601283de838b00941ee41bd804a2ba20dac025113106ae012888a834f00944674193804a23320c5c025150d06260128a20830f0094512417f804a265a0b7c02511cd0596012893882b300944934147804a248a09ec025126904ee0128936826f00941eb411b804a2b3207ec02513d903e60128ab481ef009456e40e9804a2962073c02515dd037601288d0819700945794007804a2bda002c007000a0444059409d8bee027203bc07700d5026e64882a5041d01f63c386c30f0a1a44245809f0afa037409b83ce80cf1904321804480770ad43904035890a3c0a012c025006a052401d847f00ce039c504403580ce223401d847f00ce05bc01d847f08ce00d4033807d145205444a982e5142a032c6248a1a8077019c01d8a2a80cf1c4c04d803b08ce0b3435987010e72127c23e8a4b0dd203a40a4806681d300ec250409b8e26026a056c0911d59026e170846700fa00ec16680e30d6603e439c849f08fa026c39f88be813700ec08d407d81fa026c03e80e9015a39bc3738700815b03a423f80ad013601f416686b30e7206d44e040e9815a026c03e803b13b20b3423e86b30e7203da056c09b029203a404d807d08fe1a8c0da830b08ce1a7c0568a7081fb052404d40e98136052401d809b00fa0b3435987010e7209bc54184a1036902b628782cc813703a4056809b111a11fc16686b30e7206d446040e9815a00ec03388c7015a026c01d888f08c206d46f98738815b03a43f280ac81ef06d44f140e981d2026c59e87e5142903a604d80e9013e062a074c03b158e03a450b409d8e5e109a01dc025013a00ec50a847d01cf119c24f87390d6603da04ec03b02762822040c0fd013a04f201dc03508ce0b3435d877d01021a7c77682ab1a6a057c01d80e712ea153c0e98fe3131100ee04084670d3e0bf416686b30e021ba425285530076051c3308aeb11aa1cfc52e41478cc227c2040c13b010208f40a34081807604ec3308a8a807700ec2338acf01020b3201dc03b0bc211f4561413b827600d40a48165012200fc0be815908ce22347f089fe82b3059409d8035012206fc17681ef0a9e199423382e1059a1a6c0ac417d862a059c2c18a8e82cb19940b2416f85a2286a0b2c669004a05940a4888d12a628a41738481144e164c50d4167837e0bb475682bb0f2904ee332809b02ce01f40568467111a0c2409d894282cf19a40b2c15902f639ac57041598292038c170846701f223520a9c0bb01450546048856905ea3a520a7c15110f9051e53f8e6b141104ee04f8a1482732b0c4ef83f315c904de1a88f8281d7063c075402b858e00aa09ac469045d035614980d4825311ac61e4111811a044204dc23d0135049e6c081e882270b042f8410b85de0282082c5a9048503a6170846101d2) (q (ReplayFast.packedGroup 6 0x349c2038d528197032c42f410d9aaa354c05e8d58814f001405340c39db6044a009c0130221002e0058db68173010c1e080df021d004e788811a801712bc6d8862f00260e3c66683791b6600f40a18db909fa10cc20081130e2a3f7c35081b3199a00f400981431b4631140ac813b1b96099414f800b02ca169c6de82551ac6006c0304013828636e40098ccd021a36cc05c8013028636e466680ab014204346d9816317c2030c1d483af081a1dda061c013199a3b9409040138186050c6dc80a1017a36cc7ac80290d0a013c6de806f1b4636fc3048591031e08240a18db909fe100420a8d7d002609b42c740b9817235f206fcf1101bd050e257862b001619fc19c8db0824304846b1413d9b2e38cc2038e3a827308b41144137800a19da093c4e70ecd049670f8e030322373a030c36d00c1048e1b681c882370db40e2411386da0d62088c36d06ad043e1b6835481bf0db409b405d80ba037a086c37301bd03a61b880de817b0dbc06f40ab86ea037a042c0851c810276249809c8103122c040409f89ce1a9204cc30d03b502360338b32811730c457540859b3e101c72b407d8836107c13b4005801612c4002405180a23c9a004c0850f69001600584af0016052c04680050182027c2b481090016129c05584230cc6031c3a780bb02b600a401d84f11fc63b9c0458dd50a1a052c04c804d1d6e00241dd839902a203a407289df15ca2b0c460807d027102ae002809f06fa02aa04cc099084d022e163808b05023b2c089409f8016001417a809f0f3e0e5204fc0050aca1ee2046c00b018e053400280c10cc60bd4088808d037e17a4093408d8016046c04f407389a2365a015c14f02022e02011c663001500160a1812b000a00ac06240058016048c04a80090296031c17a8005005602340a480bd0ad205440ad874f07763f5c01181c31ed601cc08740bd80120d3c6c0819b037100ae00482f50279001600580090296048c17a800503a60434015834f1b0202f42b281ec8057002c004814b000a0254063856902a21d3c04883bb1fae008c0158515021f113c0878d96821b00240b487fd033604941a7408d85ea002c0a581df011a048c04a80c703da07a42b485651ac206fc0e080b30046014c0688d970f6e043a046c08d0219048e063800900160bd4091874f0ce2193c2b2814b028a03140a382a3069e05260b5810d9d92036204fc9c5021a027a0a3c00905ea193c2b2874f039a1d3c00482f50c9e002c33883f7054208c410041458246002417a874f0179048e0918143895e002a091c00905ea048c09ec091017904ae0a6800a82470bd409181e902b63602091c00b018a052c0df81c10166014c068864b03da06a4007411b84421142015c2bb05ea18f432581ed007600ac2798d010b6e2cca074c0e91ae1044653f8ad715ca1484570410f8016043408881010cc6043c5768e6d0a61044600588c911a6148433188d6821f040457f8aec821b22940808a8481fb050c53f40f7925e24340fb893a802b11541f8875b002903ae1a980de81c7038c072895081d335bc69081dd1ae9017e02f80de81a30e5c06880df81c2037c53140e1829a001a06fc0e105fe037a073c6b30e021da2070c0d51151037e2288a9481ab052c00340cb820203fc48140c78cda002a058c667000d02ae2b4818880eb044431f831f17121cd478440359b0206ca003c00701d201d40c980ff060a00d408d81f30916154203ac14900e900d60548075021a0bac00380e901620ce4055803481630ba40f940358d7e00d2055c1f308e239c432486b306b6001c07483050c6e14fc1138687039e12540bf4075800e03a40c582fb028d00d60b08eee800f00d4054800703160b5c03a819302ce03da003c075032602c4065848d000e03f4184803503e602a414180f680eb01d405580b18cd2037a055c0ab01fa00d4054818b05fa137c0f940ab80ea00d405480c70316002c0f980b101ee043c15f80f501ce137c23880d502460aac7768d35033a04f203ac0cb006a05240c5815303e500d601a8177032500d60f9847101d6062c31b8231028a04ac0ba80e717ba06f401a80fd016205e40bf815f0602032c19a85e500ea04f408d80e1043e120c70881ab1a8e02ac70d415f81d6062c0f9812b02ea039c118814517ba06f401a80fd02f205fc238823d04ca057c32883350bca01d409e80e1043e3844744832908a2386c28284dd02f900d6075818b0462051417e816f02f6171c2f28035019505ee18c81451da505be0f987830efe05ba0bbc0eb0c0905d6005810e82df14fc11182f102fd03ae00580ea821b05240c940f783e602a40b7819301ee031c6d086b11cda043207bc1f3015203dc0c5416f815205240c581f31b42138c35980cb0e02079c13780b101f9054e27180a8828b054c0af81450316054e14880df81ce002c06f414583e60b740a2819302a6059e07a82cb02c3122c08d415382a602a40f980f783aa03da0a9c00b064a0cd433f4145828a079c05880fd05fa051e22880f6828b07cc16e800b064a03d410b867f01520a4c09e84711b42137c77680e302461ad4155819d0481043e0e58c0f01ed037e07580df015103ae0a48193018e0a2411882eb039614fc35f810c81bf05ec0e540d19e92043c10c8cf0818f0534003403f8422071c10a400781d6001c0a481f30196) (ReplayFast.packedGroup 6 0x12c15c8547008a009c0c787450a2e02940a640278e123ce40134029831e06140b48fa90e8900560bf8005009e0054263811702d209f433b400b8176001c005821480432a140298ad68017002c0c7806900de01aa005c06900d6063c070809f00160a843a286cb008e001473a400b82d600440148069071e0d04035815300ca01540f2807301aa04640d2800b01c2027c03b8455018e030405d83bb1d4e3c2417c8037023602140878021033207746c4407782d600440148069071e0d04035815300ca01540f2807301aa04640d2800b013e05bc078806500aa0d041c780290742063c0208ed701761d5c3dd80a3033e0644042812501723512039c17f07e2058c2a481690bba3a62005c18f00d201ac06a800b023201be18b8047071e027c26540478072077c5c486ca801702ec06a80e1071e004403781d9068207940c7809f03ea054c1d08073062e002c0ef86cb0122001467e804f0a9e13dc0478077008e044c05c87151fbe01f2047c0311b1d01f608f818d1a7d01de0188d8c80e70e3c00881d9031e054c04f83a1042206fc365800b80161eec3d980b9024a06546f6406f868207940a9816b0a22011475c839d1525009e0c782a3004d018e0c18a8280bf0ba416d8a8a80bb02c410182a08023001c1bd801102a2132a008c18f0d9602440c786cb000e0d040bb804f06ba0d84008404f82d601142b08fe88023063c003837b00ba0d0c1bc804f06d615d40c786cb005e077c01c805f00220fd40b7818a80bf05dc06a80c501663a0408c8f851ad500de02f803714e6122c451405f85b6013410288c880bb001c1be8c38809f013c6844055825a023a023c049008e361a029c6b708a1013657284511519012e06080bb00ed00d6068807d0069010613b834e807f059446040379516228c53d86c5146100c6018814f02aa11440778ad88063068c080863b08a22302010c0ad14aa03fc464401d95f62b8c0af88d4801b232409a88d2800f0544000c153006e007406a8001017603840038dd302a6085400680b5004238b44df400d82a600040038dd3001a056c0868031042a38b44e84031878a0f2c71f4021800202ec10a80071ba6054c05a8e2d012621d200ec00100520074037803102a60004060818f001a001c6e98029017604341d080cd014603ec1a684d5004202f468a40318282000200ec0010aee02ec06a8007003a02c42c48031034a0c5c01f4031800201340068153000e374c05d810d07aa00c400080071ba600340a98085023602b40ee8d9a8063001c4648007006203fc52a4031800e30a4576402d85b60b2a00ec001009a018c05d80e101aa001c6e9800d0dae00742c4867707aa001415086cb027a365c3a280ca803b001c36b8001009a018c0708dd3001a054c32e801d0546159c150401d82c238d2006c09f0001001e000809f000200a40a984530182001c066834d1d7e06c425f81091e9e0032003c0cd0002007422980c1005202ec07080d502d6054c1a68e771d7e062426184bf0212001c1dd8771021a03ec38c8169030a1bc4026872f022a3cf4795813b02b6251c4c283c503f90076000802901a60d347e384bf001b1dc40c2400182a60004062819b005a038401b83ad019a16c41a68f8f097e03440a5836703260d8c006805500961064039801d01620a8c0a482a0803b054c00080c5005a3e3c068834d097e0d9c0068055006e03340c98d6b0122038474f82151c5a03b2000c0b702a60004679801d01a233c42738edd069a01040188cf919920efc12340418a1605ac0a9811d036602c41dd839d0b09007602986a7000202dc6708cf91d7a336c06681fb012d000600080ab00be02dc00e80530d4e033475e8e291caa3464705870f1bbd000602f805d016e007435381531c4234547268e050082392c276800109761e62000c1531c96320c05b8053000207ac03e80ea803b054c0a280e91c0a02dc0a9814501d203340d680a101a2139c06a82c51ca200747e38d771c6a3e3c7a2862d024e14ec14580d91d36038a00ec1470f3200746c284e11c9d05160a98e3f0342051405b8d131c3a034402f80cd1b9a07440d781ab036702c469c41af824e06ae72285031c01068605b8d131c3a054c71f80d10a9e0e940eb80f902d60eec1ce8e0108263914093850b016216120cdc16b1bcd064e3b881b2812f331c669809719e903b64e280ed128d03ae0a98151006d02f668980bd1a3102d605a80ea806f3b741a38453069212fc01b80d081d703ac71f418b82d604bc74941878f4e33520adce551c9a02f4722400782b6001a0c2c4ad000d0606796800682ff123c003417d885e001a0bdc491000d05e6335800682ef0f8400341758952001a0b7c4a7000d05ae2398006814f029c0c24163800e1cbc0b140df877e140406f41698a46001a0b3c62d04fe1d4a013c745004e30e2078c37701e2060206fc0df022105961f5825082c70fc425641399bb604e20b0ce37017a38ca0a5c14b164d057e23580e507d6267c35f872507f1056e2398fd682b30edc16c41538962001a0a8c4af000d053e45180ff1461053610382a2829732040558c9682933cfc2b34145828a33da0a3cd9b1b3a03a4665414581d2390a094c96712d204a44b640f392d603cc07c414396161da209dc2b51f59004e28083bf0025048606b8c1a82370914728410f9aba))) (q (q (ReplayFast.packedGroup 6 0x2c0638003000a0004070800f0d0229d451a896b14fe04e442d835d0d6202fc004400f81c2000c0a9800b018e001c0be80231f3a1574002863d0002153c00b8a8312e20b941988a37027208b4007835d0bf22444214806d02da00d200cc6450002069a005c00101c22a14011800101c2002c00c8063003b0404072809a80330004009c0e101aa2292005c00101c2035400580c7114d002e00080e10016031c540400b8202008c002800101c2057c1f289708003000401180d500320b6c07082ff08a2013424684d71586050c2bb88f5012a08544ef40018006153c00080b1002a0bfc077801a80030004001854f05b6038406a802116ee007417b88d68003000c2a780e101aa19dc005801300020a4c115863b03fe006e2288ae28017007c00580030a9e006a00fc17f000619041f78086803724a41c3893c80070544001401385320002001c007068605ac07080d502a6000c00d80e508d6004c22283bb1fae04241cc88a514ea122c0138025150a007c07080d5114a39b41838eef151a027451a402781c20354452846b01ca1c8c3948e6d0d7636a442d8f9b138a25ac67e80a8804b0fac1fc401f81c21ac43918c490a720b5454585c10b3e3192009c0030036039400f846b00f204cc3588e6d016e0304003834101c203540a988a5151a267c6868a8501ea061c0338012803f11ac03c81330d761df407080b100462a2c02f8d5f1511006e00180e114fd004e0bf800701820eb402b81588007035400d80e1000602c4009802080370b6c5bb803e800700340098023002a000c17f80a908a2137c571401381aa004c00cc8c1093a235a009c17f05b6001c1a180e102a60bfc7dc804d08a21bfc2468d03036a189c1658a4f0b8e042406980f5002610a2001c23d05b6038433b801505fe3ee400184510dfe01d4736820e802b03540ab400385b60bfc7dc84510dfe1c044178ae313122b8473686b30c6e04c42d080ef158602041ad8c31039e04fc5be807f00f603240018686801b038406a80fd09a60032009c00706be16bc127400f8992002c05340098056003c0a88009000e054c6798e21017603046aa8d15008601c47028509004d002601b81530032004c05087b102a6054400c80d10176038406a80090036001c0368015003e03d410a8577004a122461484d710b1009643280251221007e08d8429125d00560a985890fbe23e2009c0090036001c0a9815100320344036878f001e004c01c81df005e3b9c27a86cb0492060400280d5018200542a7801f03c60ccc33b828d0052113422a81210096117c0188d9c8053003c009816f008100560ef82490d9613d40a9875700760a142c485170119002600d800702a6054400c80d100ca01b43c7800f002602c40bc82a3054208c418d8009005e3b9c27a86cb049a3c9c05785af01ae011c07b400982a6054400c80d1001e004c003878f00da02c40bc82a3054208c400d8015063603040bd863f00ca00b417881ed1fd6002401480d7015d00b60a9815100320344003806d016205e415080d50036005406081750046017c753810b005a1ee40a9815107763ec401e803310d900f6094896e80670bfc5bb86e4805b001c1a0802d01e603742698104805b054c725401b82a6054400c80d1005638847248e0509fa0664070802b02a2054c70280491c42001c30d806d0542099413d801b1b3a02ec06081010436355200cc0070722006200dc509018500660a9800f02a233ca009c00702a604bc096806b1645003e0a8801302a6367401b815300b20344316802b007a001c007801901423f2c3ae80610d321a5c7618ef9000e035408c84010226038425983c8803306a47bd400f82a601641328279001e00b47e58019003606a472e8d15175201140ef400f84f609e40a984e7031e1d740ef8033001e1b2c023845901ae011412680510189011e5ad800b069d00b60a98e05007a00b4003404583c22a6201bc153006d004e0a98013006f054471a40138026054c0a88e20805b39e46e5401382a2054c009819d014203d402c802c802703d402c815300263f2c0a8802d81a239743cc4013800e00ac01e80610d2e054c00981511c09004e77c858b0a12004a015c15102a638fa014c087014d009e08881f91f6d004e0098f7c804b122c01640138206044a000c1510abe0002008cfb905fe2de2005c00b02a200440038177031e034427380130a4e00943658166804b02440274013801603840a8818f002604dc3658cea8027002c0a88011000e05dc06884e701c2063c0bd80b10f4614d400984c700b900560bd8f408027002c0088177004a004c70c8cdd1c220054709401380260a72012c00b002205dc0c781510f45004e01287550026016c0248cd6804b33bc0cb8dfe802b00f41d080de801703540088151000e054c04f800b1c420e84091871f1df238a470e80bb0416352a005c0bb001600540a8801102a6027c0128ad7159223244f280e51b52087435f8a850d6604ac045402580b2009c01480b10b123834012887d13e600ac15e4029831e132c365800501c203f40b286ab05d22a2a013cd430332356200ac09f02a2000407080c10022063c0a983410f1e02ec03280150d96009c063802902d2186c3a2402988aa0fc408481070095009e008818f02a61e3c1a080c10176019400a86cb005211541f880d30212) (ReplayFast.packedGroup 3 0x3e944c481bb00f2099c06d8005019e05cc15d817105b6001c00680e1009a08c417880e10636172c5ce81c10e5e0572003c003000e054c0368225051603144c7809502fa1344008400f81ce000a004c00305fe0b6c6298007001205f4001817f000203e42378c4f00161bfc183839b1585002e3b480028013003400182db018e0bfc00080f90b5a02a40048d031f7211440448a4e8013000c68182ff14ba2b4414688f5013227c2001c00301aa2304009846b01ca13ec05888d68007005400980d5118211ac000800501f21dac3a1802311ad000600080e100122a2c001854f0f8607fa004c00101c203544528019000e)) (q (ReplayFast.packedGroup 2 0x8c5448a8b181e29fa000c15102de001c001800101c203e453a8a85151a11bc1cd83070d62020c4b580050f21001e004800700060bfc07080b10099001e000800305fe03e42d680a9001e313c041800b0e02262400280e1000e1db400d40078012000400182ff01f216b4054800f189e020c00586ff1cda) (ReplayFast.packedGroup 0 0xe038453f8003003a001c07080010162))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25777 : (runProg 6 (evenMask 217) (s25777,get4 s25777 0) p25777).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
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
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3919 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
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
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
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
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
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
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h14 h28 h44 h56 h64 h72 h76 h80 h83 h88 h98 h103 h106 h120 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u34 := (R u98 Z1712 98)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s25777 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4486 u106 106),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1164,Z5597,Z1164,Z1164⟩,⟨Z2189,(R (R Z6404 u83 83) u88 88),Z2189,Z2189⟩,⟨Z3049,(R (R Z7598 u44 44) u83 83),Z3049,Z3049⟩⟩,⟨⟨(R u14 Z265 14),Z5234,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨Z1409,(R Z5735 u106 106),Z1409,Z1409⟩,⟨(R u45 Z2386 45),(R Z6602 u44 44),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3317⟩,⟨⟨(R u12 Z519 12),(R Z5356 u106 106),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u29 Z1557 29),Z5956,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2587 49),(R Z6946 u83 83),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3615⟩,⟨⟨Z953,Z5480,Z953,Z953⟩,⟨Z1852,(R Z6124 u88 88),Z1852,Z1852⟩,⟨Z2828,Z7312,Z2828,Z2828⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4606 u56 56) u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1224 u8 8) u56 56),(R (R Z5643 u56 56) u120 120),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨Z2235,(R Z6442 u83 83),Z2235,Z2235⟩,⟨(R u128 Z3089 128),(R (R Z7660 u44 44) u88 88),(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩,⟨⟨(R Z321 u8 8),Z5259,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R Z1464 u76 76),(R Z5793 u103 103),(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6640 u44 44),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3359⟩,⟨⟨(R u12 Z567 12),Z5381,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1595 93),Z5996,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2652,(R Z7042 u28 28),Z2652,Z2652⟩,Z3691⟩,⟨⟨Z1005,Z5508,Z1005,Z1005⟩,⟨Z1924,(R Z6186 u88 88),Z1924,Z1924⟩,⟨Z2947,Z7390,Z2947,Z2947⟩,Z4246⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4687,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1328 u28 28),(R (R Z5676 u56 56) u120 120),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u45 Z2304 45),(R Z6482 u88 88),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7776 u44 44),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R (R (R Z5294 u56 56) u106 106) u120 120),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u93 Z1490 93),(R (R Z5817 u103 103) u106 106),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2507 113),Z6696,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3463⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z5419,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u98 Z1750 98),Z6034,(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R u49 Z2682 49),(R Z7099 u83 83),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3764⟩,⟨⟨(R u93 Z1076 93),(R Z5535 u106 106),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1984,(R Z6246 u88 88),Z1984,Z1984⟩,⟨Z2994,(R Z7513 u28 28),Z2994,Z2994⟩,Z4326⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z5204 u56 56) u120 120),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1358,Z5707,Z1358,Z1358⟩,⟨(R u45 Z2330 45),(R Z6526 u28 28),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u128 Z3291 128)⟩,⟨⟨(R u14 (R u12 Z470 12) 14),Z5317,(R u14 (R u12 Z470 12) 14),(R u14 (R u12 Z470 12) 14)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R (R (R Z5847 u56 56) u106 106) u120 120),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u49 Z2531 49),(R (R Z6822 u44 44) u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3545⟩,⟨⟨Z894,Z5453,Z894,Z894⟩,⟨Z1801,(R Z6076 u44 44),Z1801,Z1801⟩,⟨Z2770,(R Z7202 u83 83),Z2770,Z2770⟩,Z3850⟩,⟨⟨Z1127,(R Z5570 u106 106),Z1127,Z1127⟩,⟨Z2067,(R Z6354 u88 88),Z2067,Z2067⟩,⟨Z3030,(R Z7547 u44 44),Z3030,Z3030⟩,Z4414⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4507,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1171,(R (R Z5604 u56 56) u120 120),Z1171,Z1171⟩,⟨(R Z2212 u44 44),(R Z6416 u83 83),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3054,(R Z7608 u83 83),Z3054,Z3054⟩⟩,⟨⟨(R u72 Z277 72),Z5241,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1440,(R (R Z5747 u56 56) u120 120),Z1440,Z1440⟩,⟨(R u45 Z2396 45),Z6610,(R u45 Z2396 45),(R u45 Z2396 45)⟩,Z3325⟩,⟨⟨Z551,Z5363,Z551,Z551⟩,⟨(R u29 Z1567 29),Z5964,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2591 49),Z6951,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3620⟩,⟨⟨Z959,(R (R (R Z5490 u56 56) u106 106) u120 120),Z959,Z959⟩,⟨(R u98 Z1856 98),Z6138,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R (R Z2837 u103 103) u120 120),(R Z7323 u83 83),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩,Z3886⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R Z4642 u103 103),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u29 Z1255 29),(R (R Z5648 u56 56) u120 120),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2239,(R Z6458 u88 88),Z2239,Z2239⟩,⟨Z3094,(R (R Z7667 u44 44) u88 88),Z3094,Z3094⟩⟩,⟨⟨(R u72 Z328 72),(R (R Z5273 u56 56) u120 120),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u29 Z1472 29),(R Z5797 u106 106),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u128 (R u80 Z2477 80) 128),Z6656,(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,Z3385⟩,⟨⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R (R (R Z5399 u56 56) u106 106) u120 120),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44)⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z6004 u44 44),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2663,(R Z7082 u83 83),Z2663,Z2663⟩,Z3715⟩,⟨⟨Z1030,Z5516,Z1030,Z1030⟩,⟨(R u98 Z1951 98),Z6202,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨Z2959,(R Z7493 u83 83),Z2959,Z2959⟩,Z4254⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4706,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1335,(R Z5685 u103 103),Z1335,Z1335⟩,⟨(R u109 Z2316 109),(R Z6498 u28 28),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3182 u64 64),(R Z7797 u44 44),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z5299 u56 56) u120 120),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1494 93),(R (R (R Z5824 u56 56) u103 103) u120 120),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2512 113),(R Z6757 u44 44),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3491⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z5428,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u106 106),Z6048,(R (R u98 (R Z1760 u97 97) 98) u106 106),(R (R u98 (R Z1760 u97 97) 98) u106 106)⟩,⟨(R u113 Z2719 113),(R Z7110 u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3794⟩,⟨⟨Z1091,Z5554,Z1091,Z1091⟩,⟨Z1995,Z6260,Z1995,Z1995⟩,⟨Z3003,(R Z7517 u28 28),Z3003,Z3003⟩,Z4346⟩⟩,⟨⟨⟨(R u72 Z179 72),(R Z5215 u106 106),(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1375,(R (R Z5721 u56 56) u120 120),Z1375,Z1375⟩,⟨(R u45 Z2335 45),(R Z6574 u44 44),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u128 Z3297 128)⟩,⟨⟨(R u14 Z478 14),(R (R Z5323 u56 56) u120 120),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R (R Z5853 u56 56) u120 120),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u113 Z2552 113),(R (R Z6832 u28 28) u44 44),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3559⟩,⟨⟨Z920,Z5458,Z920,Z920⟩,⟨(R Z1815 u97 97),Z6084,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2780,(R (R Z7215 u83 83) u88 88),Z2780,Z2780⟩,Z3860⟩,⟨⟨(R Z1142 u88 88),Z5575,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2083,Z6366,Z2083,Z2083⟩,⟨Z3034,Z7559,Z3034,Z3034⟩,Z4426⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4534,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1195 u83 83) u88 88),(R (R Z5625 u103 103) u106 106),(R (R Z1195 u83 83) u88 88),(R (R Z1195 u83 83) u88 88)⟩,⟨Z2221,(R (R Z6424 u44 44) u83 83),Z2221,Z2221⟩,⟨(R u128 Z3079 128),(R (R Z7634 u28 28) u88 88),(R u128 Z3079 128),(R u128 Z3079 128)⟩⟩,⟨⟨(R u72 Z289 72),Z5247,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1446,Z5752,Z1446,Z1446⟩,⟨(R u109 Z2411 109),Z6618,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3335⟩,⟨⟨Z557,Z5372,Z557,Z557⟩,⟨(R u93 Z1581 93),Z5976,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2612 113),(R (R Z6975 u44 44) u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3647⟩,⟨⟨Z990,Z5496,Z990,Z990⟩,⟨(R u98 Z1860 98),Z6146,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R u49 Z2895 49),(R (R Z7336 u44 44) u88 88),(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z4190⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R (R (R Z4658 u56 56) u106 106) u120 120),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R u93 Z1281 93),Z5657,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R Z2290 u76 76) u106 106),(R (R Z6466 u44 44) u88 88),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨Z3098,(R Z7680 u88 88),Z3098,Z3098⟩⟩,⟨⟨(R u72 Z334 72),(R (R Z5281 u56 56) u120 120),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u29 Z1477 29),Z5804,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u128 (R u80 Z2481 80) 128),Z6668,(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩,Z3451⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z5405,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),Z6012,(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨Z2674,Z7087,Z2674,Z2674⟩,Z3735⟩,⟨⟨(R (R Z1037 u83 83) u88 88),(R Z5524 u103 103),(R (R Z1037 u83 83) u88 88),(R (R Z1037 u83 83) u88 88)⟩,⟨(R u98 Z1962 98),Z6216,(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨Z2970,(R (R Z7501 u28 28) u88 88),Z2970,Z2970⟩,Z4266⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4722,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1347,(R Z5691 u106 106),Z1347,Z1347⟩,⟨(R u109 Z2320 109),(R (R Z6508 u28 28) u44 44),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3211,(R Z7801 u44 44),Z3211,Z3211⟩⟩,⟨⟨(R u65 Z434 65),Z5305,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1498 93),(R (R (R Z5833 u56 56) u103 103) u120 120),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2519 113),Z6798,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3501⟩,⟨⟨Z830,(R Z5436 u106 106),Z830,Z830⟩,⟨Z1765,(R Z6056 u88 88),Z1765,Z1765⟩,⟨Z2742,(R Z7116 u88 88),Z2742,Z2742⟩,Z3806⟩,⟨⟨Z1107,(R Z5560 u103 103),Z1107,Z1107⟩,⟨Z2030,Z6272,Z2030,Z2030⟩,⟨Z3009,Z7536,Z3009,Z3009⟩,Z4370⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5221,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1382 u28 28),(R (R Z5725 u103 103) u106 106),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6582,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,(R u128 Z3306 128)⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z5330,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u93 Z1531 93),(R (R Z5864 u56 56) u120 120),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 (R u98 Z2556 98) 113),(R Z6849 u44 44),(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩,Z3575⟩,⟨⟨Z926,Z5463,Z926,Z926⟩,⟨Z1825,Z6092,Z1825,Z1825⟩,⟨(R Z2784 u120 120),(R Z7240 u28 28),(R Z2784 u120 120),(R Z2784 u120 120)⟩,Z3868⟩,⟨⟨Z1146,(R (R Z5582 u56 56) u120 120),Z1146,Z1146⟩,⟨(R u109 Z2122 109),Z6378,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3041,(R (R (R Z7571 u44 44) u83 83) u88 88),Z3041,Z3041⟩,(R (R Z4454 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4546,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1199 u83 83) u88 88),(R Z5633 u106 106),(R (R Z1199 u83 83) u88 88),(R (R Z1199 u83 83) u88 88)⟩,⟨Z2229,(R Z6432 u83 83),Z2229,Z2229⟩,⟨(R u128 Z3084 128),(R (R Z7639 u28 28) u88 88),(R u128 Z3084 128),(R u128 Z3084 128)⟩⟩,⟨⟨Z316,Z5253,Z316,Z316⟩,⟨Z1454,Z5776,Z1454,Z1454⟩,⟨Z2435,(R Z6632 u44 44),Z2435,Z2435⟩,Z3352⟩,⟨⟨(R Z561 u76 76),Z5377,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1591 93),(R Z5984 u88 88),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2628,(R Z7016 u44 44),Z2628,Z2628⟩,Z3675⟩,⟨⟨Z996,(R (R Z5503 u56 56) u120 120),Z996,Z996⟩,⟨Z1871,Z6164,Z1871,Z1871⟩,⟨(R u113 Z2933 113),(R Z7347 u28 28),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z4210⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4670 u106 106),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1293 93),(R Z5672 u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R Z2294 u76 76) u106 106),(R Z6474 u88 88),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7714 u28 28) u44 44),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u72 Z383 72),(R Z5286 u103 103),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u93 Z1486 93),Z5810,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2497 49),Z6682,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3456⟩,⟨⟨Z724,Z5410,Z724,Z724⟩,⟨(R u128 (R u80 Z1651 80) 128),Z6020,(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨Z2678,Z7091,Z2678,Z2678⟩,Z3759⟩,⟨⟨(R Z1041 u88 88),(R (R Z5528 u56 56) u120 120),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u98 Z1969 98),Z6228,(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨Z2985,(R Z7506 u88 88),Z2985,Z2985⟩,(R (R Z4298 u56 56) u120 120)⟩⟩,⟨⟨⟨Z141,Z5197,Z141,Z141⟩,⟨Z1354,(R (R Z5698 u56 56) u120 120),Z1354,Z1354⟩,⟨(R u109 Z2324 109),(R Z6516 u28 28),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u128 Z3242 128),(R Z7825 u44 44),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨Z455,Z5311,Z455,Z455⟩,⟨(R u29 Z1502 29),(R Z5841 u106 106),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2524 49),(R Z6810 u83 83),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3527⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5446 u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1789,Z6068,Z1789,Z1789⟩,⟨Z2754,(R Z7152 u44 44),Z2754,Z2754⟩,Z3830⟩,⟨⟨Z1112,(R Z5565 u103 103),Z1112,Z1112⟩,⟨(R (R Z2053 u8 8) u56 56),Z6286,(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨Z3023,Z7542,Z3023,Z3023⟩,Z4398⟩⟩,⟨⟨⟨Z247,Z5229,Z247,Z247⟩,⟨Z1392,(R Z5731 u103 103),Z1392,Z1392⟩,⟨Z2382,Z6590,Z2382,Z2382⟩,(R u128 Z3313 128)⟩,⟨⟨(R u12 Z515 12),(R (R Z5336 u56 56) u120 120),(R u12 Z515 12),(R u12 Z515 12)⟩,⟨Z1553,(R (R Z5869 u56 56) u120 120),Z1553,Z1553⟩,⟨(R u49 Z2576 49),(R Z6865 u44 44),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3594⟩,⟨⟨Z932,(R Z5474 u106 106),Z932,Z932⟩,⟨(R u98 Z1846 98),Z6114,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨Z2803,Z7285,Z2803,Z2803⟩,Z3876⟩,⟨⟨Z1154,(R Z5590 u103 103),Z1154,Z1154⟩,⟨(R (R Z2158 u34 34) u44 44),Z6386,(R (R Z2158 u34 34) u44 44),(R (R Z2158 u34 34) u44 44)⟩,⟨Z3045,(R (R (R Z7581 u28 28) u44 44) u83 83),Z3045,Z3045⟩,Z4466⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4494,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1165,Z5599,Z1165,Z1165⟩,⟨Z2203,(R (R Z6406 u28 28) u83 83),Z2203,Z2203⟩,⟨Z3050,(R Z7599 u83 83),Z3050,Z3050⟩⟩,⟨⟨(R u14 Z267 14),Z5236,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R Z1410 u83 83),(R Z5737 u106 106),(R Z1410 u83 83),(R Z1410 u83 83)⟩,⟨(R u45 Z2393 45),(R Z6604 u44 44),(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3319⟩,⟨⟨(R u12 Z522 12),Z5357,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1564 29),Z5958,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2588 49),(R Z6947 u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3616⟩,⟨⟨Z954,(R (R Z5481 u103 103) u106 106),Z954,Z954⟩,⟨Z1853,(R Z6128 u28 28),Z1853,Z1853⟩,⟨Z2831,(R Z7313 u44 44),Z2831,Z2831⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4614,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1226 u8 8) u56 56),Z5644,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨Z2236,(R Z6444 u83 83),Z2236,Z2236⟩,⟨(R u128 Z3090 128),(R Z7661 u88 88),(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩,⟨⟨(R Z322 u8 8),Z5262,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R Z1465 u76 76),(R Z5794 u103 103),(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R Z6644 u44 44),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,Z3372⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z5385,(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨Z1604,Z5998,Z1604,Z1604⟩,⟨(R Z2653 u56 56),Z7054,(R Z2653 u56 56),(R Z2653 u56 56)⟩,Z3707⟩,⟨⟨Z1008,(R Z5513 u103 103),Z1008,Z1008⟩,⟨Z1934,(R Z6192 u28 28),Z1934,Z1934⟩,⟨Z2949,(R (R Z7489 u83 83) u88 88),Z2949,Z2949⟩,Z4247⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4695 u56 56) u120 120),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1329 u28 28),Z5678,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R u45 (R Z2312 u13 13) 45),(R Z6484 u88 88),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7777 u44 44),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),(R Z5295 u106 106),(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨(R u93 Z1491 93),(R (R (R (R Z5819 u56 56) u103 103) u106 106) u120 120),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2508 113),Z6702,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3465⟩,⟨⟨(R Z750 u13 13),Z5422,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u98 Z1751 98),Z6036,(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨Z2705,(R (R Z7100 u44 44) u83 83),Z2705,Z2705⟩,Z3767⟩,⟨⟨(R u93 Z1077 93),Z5537,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1986,(R Z6248 u88 88),Z1986,Z1986⟩,⟨(R Z2996 u106 106),(R Z7514 u28 28),(R Z2996 u106 106),(R Z2996 u106 106)⟩,Z4334⟩⟩,⟨⟨⟨(R u72 Z173 72),Z5206,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1359,(R (R Z5713 u56 56) u120 120),Z1359,Z1359⟩,⟨(R u45 Z2331 45),(R Z6528 u28 28),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u128 Z3293 128)⟩,⟨⟨(R u14 (R u12 Z471 12) 14),Z5318,(R u14 (R u12 Z471 12) 14),(R u14 (R u12 Z471 12) 14)⟩,⟨(R u29 Z1507 29),(R (R (R Z5848 u56 56) u106 106) u120 120),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2549 113),(R Z6823 u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3546⟩,⟨⟨Z904,Z5455,Z904,Z904⟩,⟨(R (R Z1812 u97 97) u103 103),Z6078,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨Z2777,(R Z7203 u88 88),Z2777,Z2777⟩,Z3854⟩,⟨⟨Z1128,(R Z5571 u106 106),Z1128,Z1128⟩,⟨(R u72 Z2069 72),(R Z6355 u88 88),(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨Z3031,(R Z7550 u44 44),Z3031,Z3031⟩,Z4417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4510,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1172,(R Z5617 u103 103),Z1172,Z1172⟩,⟨(R Z2214 u44 44),(R Z6418 u83 83),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R (R (R Z3075 u28 28) u44 44) u64 64),(R (R Z7612 u44 44) u83 83),(R (R (R Z3075 u28 28) u44 44) u64 64),(R (R (R Z3075 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z283,Z5242,Z283,Z283⟩,⟨Z1441,(R (R Z5748 u56 56) u120 120),Z1441,Z1441⟩,⟨(R u45 Z2397 45),Z6612,(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3327⟩,⟨⟨Z554,Z5368,Z554,Z554⟩,⟨(R u29 Z1568 29),Z5966,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2602 113),(R Z6952 u44 44),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3642⟩,⟨⟨Z960,(R Z5492 u106 106),Z960,Z960⟩,⟨(R u98 Z1857 98),Z6140,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R (R Z2838 u103 103) u120 120),(R (R Z7332 u28 28) u88 88),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩,Z3919⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4650 u106 106),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u29 Z1266 29),(R (R Z5649 u56 56) u120 120),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2240,(R Z6460 u88 88),Z2240,Z2240⟩,⟨(R u128 Z3095 128),(R (R Z7668 u44 44) u88 88),(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩,⟨⟨(R u72 Z329 72),(R Z5278 u106 106),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u29 Z1473 29),(R (R (R Z5798 u56 56) u106 106) u120 120),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u128 Z2478 128),Z6658,(R u128 Z2478 128),(R u128 Z2478 128)⟩,Z3433⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5400 u106 106),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z6006,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨Z2664,(R Z7083 u88 88),Z2664,Z2664⟩,Z3716⟩,⟨⟨Z1031,(R (R Z5517 u56 56) u120 120),Z1031,Z1031⟩,⟨(R u98 Z1956 98),Z6210,(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨Z2962,(R (R Z7494 u44 44) u83 83),Z2962,Z2962⟩,Z4255⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4710 u56 56) u120 120),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1342,(R Z5686 u103 103),Z1342,Z1342⟩,⟨(R u109 Z2317 109),(R Z6500 u28 28),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u128 Z3195 128),(R Z7798 u44 44),(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩,⟨⟨(R u1 Z414 1),Z5302,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u93 Z1495 93),(R Z5827 u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2514 113),(R Z6772 u44 44),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3495⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z5429,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u98 (R Z1761 u97 97) 98),(R Z6050 u83 83),(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨(R u113 Z2720 113),(R (R Z7111 u44 44) u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3795⟩,⟨⟨Z1095,(R (R Z5555 u56 56) u120 120),Z1095,Z1095⟩,⟨Z1996,Z6262,Z1996,Z1996⟩,⟨Z3005,Z7531,Z3005,Z3005⟩,Z4350⟩⟩,⟨⟨⟨(R u72 Z180 72),Z5216,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1376,Z5722,Z1376,Z1376⟩,⟨(R u45 (R u14 Z2336 14) 45),(R Z6576 u44 44),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,(R u128 Z3300 128)⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z5324,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u93 Z1527 93),(R (R Z5858 u56 56) u120 120),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2553 113),(R Z6833 u28 28),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3566⟩,⟨⟨Z921,(R (R Z5460 u56 56) u120 120),Z921,Z921⟩,⟨(R (R Z1817 u97 97) u103 103),Z6086,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R Z2781 u120 120),(R (R Z7231 u44 44) u88 88),(R Z2781 u120 120),(R Z2781 u120 120)⟩,Z3861⟩,⟨⟨(R Z1143 u88 88),Z5576,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u45 Z2084 45),Z6368,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z3035,(R (R (R Z7567 u28 28) u83 83) u88 88),Z3035,Z3035⟩,(R Z4442 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4538 u56 56) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1196 u83 83) u88 88),(R Z5626 u103 103),(R (R Z1196 u83 83) u88 88),(R (R Z1196 u83 83) u88 88)⟩,⟨Z2223,(R Z6426 u83 83),Z2223,Z2223⟩,⟨Z3080,(R (R Z7635 u28 28) u88 88),Z3080,Z3080⟩⟩,⟨⟨(R Z298 u78 78),Z5249,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1448,(R Z5762 u103 103),Z1448,Z1448⟩,⟨(R u109 Z2420 109),Z6620,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3337⟩,⟨⟨Z558,(R Z5374 u103 103),Z558,Z558⟩,⟨(R u93 Z1582 93),(R Z5978 u83 83),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2613 113),(R Z7002 u44 44),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3649⟩,⟨⟨Z992,Z5497,Z992,Z992⟩,⟨Z1861,Z6148,Z1861,Z1861⟩,⟨(R u49 Z2902 49),(R Z7337 u88 88),(R u49 Z2902 49),(R u49 Z2902 49)⟩,Z4194⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R (R (R Z4659 u56 56) u106 106) u120 120),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u93 Z1286 93),Z5658,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R Z2291 u76 76) u106 106),(R (R Z6468 u44 44) u88 88),(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨Z3102,(R (R Z7698 u28 28) u44 44),Z3102,Z3102⟩⟩,⟨⟨(R Z352 u103 103),Z5282,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5805,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u49 Z2490 49),Z6676,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3452⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z5407,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u128 Z1639 128),Z6014,(R u128 Z1639 128),(R u128 Z1639 128)⟩,⟨(R Z2675 u120 120),(R Z7088 u44 44),(R Z2675 u120 120),(R Z2675 u120 120)⟩,Z3738⟩,⟨⟨(R (R Z1038 u83 83) u88 88),(R Z5525 u106 106),(R (R Z1038 u83 83) u88 88),(R (R Z1038 u83 83) u88 88)⟩,⟨(R u98 Z1963 98),Z6218,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨Z2971,(R Z7503 u88 88),Z2971,Z2971⟩,Z4274⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4730,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1348,(R Z5692 u106 106),Z1348,Z1348⟩,⟨(R u109 Z2321 109),(R Z6510 u28 28),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3232 u64 64),Z7810,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z5307 u56 56) u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1499 93),(R (R (R Z5834 u56 56) u103 103) u120 120),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 (R Z2521 u97 97) 113),(R Z6799 u44 44),(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,Z3505⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5439 u56 56) u120 120),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1770,(R Z6058 u28 28),Z1770,Z1770⟩,⟨Z2743,(R Z7138 u44 44),Z2743,Z2743⟩,Z3813⟩,⟨⟨Z1108,(R (R (R Z5562 u56 56) u103 103) u120 120),Z1108,Z1108⟩,⟨Z2031,Z6274,Z2031,Z2031⟩,⟨Z3015,Z7537,Z3015,Z3015⟩,Z4374⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5223,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1383 u28 28),(R Z5726 u103 103),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u109 Z2357 109),Z6584,(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R u128 Z3309 128)⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),Z5331,(R (R (R Z511 u76 76) u78 78) u106 106),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,⟨(R u93 Z1533 93),(R (R Z5865 u56 56) u120 120),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2557 113),(R Z6856 u44 44),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3578⟩,⟨⟨Z927,Z5464,Z927,Z927⟩,⟨Z1828,Z6094,Z1828,Z1828⟩,⟨Z2785,(R (R Z7241 u28 28) u44 44),Z2785,Z2785⟩,Z3873⟩,⟨⟨(R Z1147 u88 88),(R (R Z5583 u56 56) u120 120),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 Z2128 109),Z6380,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z3042,(R (R Z7572 u83 83) u88 88),Z3042,Z3042⟩,Z4458⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4547,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1203,(R (R (R Z5634 u56 56) u106 106) u120 120),Z1203,Z1203⟩,⟨Z2230,(R Z6434 u83 83),Z2230,Z2230⟩,⟨(R u128 Z3085 128),(R (R Z7641 u28 28) u88 88),(R u128 Z3085 128),(R u128 Z3085 128)⟩⟩,⟨⟨Z317,(R (R Z5254 u56 56) u120 120),Z317,Z317⟩,⟨(R Z1460 u76 76),(R (R Z5789 u103 103) u106 106),(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R (R Z2456 u44 44) u64 64),(R Z6634 u44 44),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,Z3353⟩,⟨⟨(R Z562 u76 76),(R (R Z5378 u56 56) u120 120),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1592 93),(R Z5986 u28 28),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2637,(R Z7017 u44 44),Z2637,Z2637⟩,Z3680⟩,⟨⟨Z999,(R (R Z5504 u56 56) u120 120),Z999,Z999⟩,⟨(R u45 Z1873 45),Z6180,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2934 113),(R Z7363 u44 44),(R u113 Z2934 113),(R u113 Z2934 113)⟩,(R Z4223 u103 103)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4671 u106 106),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1299 93),(R Z5673 u106 106),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u45 Z2297 45),(R Z6476 u88 88),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R (R Z7716 u28 28) u44 44),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R (R (R Z5288 u56 56) u103 103) u120 120),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u93 Z1487 93),(R (R Z5811 u56 56) u120 120),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2498 49),Z6683,(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3458⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R (R Z5412 u56 56) u120 120),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6022,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2679 u120 120),Z7092,(R Z2679 u120 120),(R Z2679 u120 120)⟩,Z3760⟩,⟨⟨Z1042,Z5530,Z1042,Z1042⟩,⟨Z1974,Z6240,Z1974,Z1974⟩,⟨Z2987,(R Z7508 u88 88),Z2987,Z2987⟩,Z4306⟩⟩,⟨⟨⟨(R u12 Z149 12),Z5198,(R u12 Z149 12),(R u12 Z149 12)⟩,⟨Z1355,Z5701,Z1355,Z1355⟩,⟨(R u109 Z2325 109),(R Z6518 u28 28),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u128 Z3245 128),Z7835,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨Z459,Z5312,Z459,Z459⟩,⟨(R u29 (R u14 Z1503 14) 29),(R Z5842 u106 106),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u49 Z2526 49),(R (R Z6811 u44 44) u83 83),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3528⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5447 u106 106),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1791,Z6070,Z1791,Z1791⟩,⟨(R Z2757 u56 56),(R Z7154 u44 44),(R Z2757 u56 56),(R Z2757 u56 56)⟩,Z3842⟩,⟨⟨Z1114,(R Z5566 u106 106),Z1114,Z1114⟩,⟨(R (R Z2054 u8 8) u56 56),Z6288,(R (R Z2054 u8 8) u56 56),(R (R Z2054 u8 8) u56 56)⟩,⟨Z3026,Z7543,Z3026,Z3026⟩,Z4402⟩⟩,⟨⟨⟨(R u14 Z255 14),Z5230,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1396,(R Z5732 u106 106),Z1396,Z1396⟩,⟨(R u45 Z2383 45),Z6592,(R u45 Z2383 45),(R u45 Z2383 45)⟩,(R u128 (R Z3314 u120 120) 128)⟩,⟨⟨(R u12 Z516 12),Z5339,(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u29 Z1554 29),(R (R Z5871 u56 56) u120 120),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2577 49),Z6876,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3595⟩,⟨⟨Z933,(R (R Z5477 u56 56) u120 120),Z933,Z933⟩,⟨(R u98 Z1847 98),Z6116,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨Z2805,(R Z7307 u83 83),Z2805,Z2805⟩,Z3878⟩,⟨⟨Z1155,Z5592,Z1155,Z1155⟩,⟨(R Z2159 u44 44),Z6392,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3046,(R (R Z7582 u28 28) u83 83),Z3046,Z3046⟩,Z4470⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4502,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1167,(R Z5601 u106 106),Z1167,Z1167⟩,⟨Z2206,(R (R Z6408 u28 28) u83 83),Z2206,Z2206⟩,⟨Z3051,(R (R Z7605 u44 44) u83 83),Z3051,Z3051⟩⟩,⟨⟨(R Z270 u8 8),Z5238,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R Z1411 u83 83),(R (R Z5739 u56 56) u120 120),(R Z1411 u83 83),(R Z1411 u83 83)⟩,⟨(R u45 Z2394 45),Z6606,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3320⟩,⟨⟨Z531,(R (R Z5359 u56 56) u120 120),Z531,Z531⟩,⟨(R u29 Z1565 29),Z5960,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2589 49),(R Z6948 u28 28),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3618⟩,⟨⟨Z957,(R (R (R Z5484 u56 56) u103 103) u120 120),Z957,Z957⟩,⟨Z1854,Z6134,Z1854,Z1854⟩,⟨(R (R Z2834 u103 103) u120 120),Z7314,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4618,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1227 u8 8) u56 56),Z5646,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨Z2237,(R (R Z6450 u28 28) u88 88),Z2237,Z2237⟩,⟨(R u128 Z3091 128),(R Z7662 u88 88),(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩,⟨⟨(R Z323 u8 8),(R (R Z5264 u56 56) u120 120),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u29 Z1468 29),(R Z5795 u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),(R Z6648 u44 44),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,Z3375⟩,⟨⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R (R (R Z5393 u56 56) u103 103) u120 120),(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44)⟩,⟨Z1606,Z6000,Z1606,Z1606⟩,⟨(R Z2654 u56 56),(R Z7056 u88 88),(R Z2654 u56 56),(R Z2654 u56 56)⟩,Z3708⟩,⟨⟨(R Z1013 u28 28),(R Z5514 u106 106),(R Z1013 u28 28),(R Z1013 u28 28)⟩,⟨Z1940,Z6198,Z1940,Z1940⟩,⟨Z2957,(R (R Z7490 u28 28) u83 83),Z2957,Z2957⟩,Z4250⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4698,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1330 u28 28),(R (R (R Z5683 u56 56) u103 103) u120 120),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u109 Z2313 109),(R Z6486 u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3158,(R Z7778 u44 44),Z3158,Z3158⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),(R Z5296 u106 106),(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R u93 Z1492 93),(R (R Z5821 u103 103) u106 106),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2510 113),Z6704,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3488⟩,⟨⟨(R u80 Z755 80),(R Z5424 u106 106),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u98 Z1757 98),Z6038,(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨(R u113 Z2708 113),(R Z7101 u83 83),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3773⟩,⟨⟨(R u93 Z1082 93),(R (R Z5538 u56 56) u120 120),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1987,(R Z6252 u28 28),Z1987,Z1987⟩,⟨(R Z2997 u106 106),(R (R Z7515 u28 28) u44 44),(R Z2997 u106 106),(R Z2997 u106 106)⟩,(R Z4338 u103 103)⟩⟩,⟨⟨⟨(R u72 Z174 72),Z5207,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1360,(R Z5718 u106 106),Z1360,Z1360⟩,⟨(R u45 Z2332 45),Z6570,(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u128 Z3294 128)⟩,⟨⟨(R u14 (R u12 Z472 12) 14),(R Z5319 u103 103),(R u14 (R u12 Z472 12) 14),(R u14 (R u12 Z472 12) 14)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R (R (R Z5849 u56 56) u106 106) u120 120),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u113 Z2550 113),(R Z6830 u28 28),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3547⟩,⟨⟨Z906,(R Z5456 u103 103),Z906,Z906⟩,⟨(R (R Z1813 u97 97) u103 103),Z6080,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨Z2778,Z7206,Z2778,Z2778⟩,Z3855⟩,⟨⟨Z1139,(R (R Z5573 u56 56) u120 120),Z1139,Z1139⟩,⟨(R u72 Z2071 72),(R Z6356 u88 88),(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨Z3032,Z7554,Z3032,Z3032⟩,Z4418⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4522 u103 103),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1173,Z5619,Z1173,Z1173⟩,⟨Z2217,(R Z6420 u83 83),Z2217,Z2217⟩,⟨(R (R Z3076 u28 28) u44 44),(R (R Z7614 u44 44) u83 83),(R (R Z3076 u28 28) u44 44),(R (R Z3076 u28 28) u44 44)⟩⟩,⟨⟨(R u72 Z285 72),(R (R Z5243 u56 56) u120 120),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1443,(R (R Z5749 u56 56) u120 120),Z1443,Z1443⟩,⟨(R u45 Z2398 45),Z6614,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3331⟩,⟨⟨Z555,(R (R Z5369 u56 56) u120 120),Z555,Z555⟩,⟨(R u29 Z1569 29),Z5968,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2603 113),Z6953,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3644⟩,⟨⟨Z962,(R Z5493 u106 106),Z962,Z962⟩,⟨(R u98 Z1858 98),(R Z6142 u44 44),(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨(R Z2839 u103 103),(R Z7334 u88 88),(R Z2839 u103 103),(R Z2839 u103 103)⟩,Z3931⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R Z4654 u106 106),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u29 Z1267 29),Z5654,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2241,(R Z6462 u88 88),Z2241,Z2241⟩,⟨(R u128 Z3096 128),(R (R Z7669 u44 44) u88 88),(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩,⟨⟨(R u72 Z331 72),Z5279,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u29 Z1474 29),(R Z5801 u106 106),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u80 Z2479 80),Z6660,(R u80 Z2479 80),(R u80 Z2479 80)⟩,Z3434⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5402 u106 106),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R Z1630 u16 16) u64 64),Z6008,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨Z2669,(R Z7084 u28 28),Z2669,Z2669⟩,Z3722⟩,⟨⟨Z1035,Z5520,Z1035,Z1035⟩,⟨(R u98 Z1957 98),Z6212,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z2965,(R Z7495 u83 83),Z2965,Z2965⟩,Z4258⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4714 u56 56) u120 120),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1344,(R Z5688 u106 106),Z1344,Z1344⟩,⟨(R u109 Z2318 109),(R Z6504 u28 28),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u128 Z3197 128),(R Z7799 u44 44),(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z5303 u56 56) u120 120),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u93 Z1496 93),(R (R (R Z5828 u56 56) u103 103) u120 120),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2515 113),(R Z6794 u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3498⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z5430,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R (R u98 (R Z1762 u97 97) 98) u106 106),(R Z6052 u83 83),(R (R u98 (R Z1762 u97 97) 98) u106 106),(R (R u98 (R Z1762 u97 97) 98) u106 106)⟩,⟨Z2731,(R Z7112 u88 88),Z2731,Z2731⟩,Z3799⟩,⟨⟨Z1101,Z5558,Z1101,Z1101⟩,⟨Z2001,(R Z6268 u44 44),Z2001,Z2001⟩,⟨Z3006,(R Z7532 u44 44),Z3006,Z3006⟩,(R (R Z4354 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u72 Z186 72),(R (R Z5218 u56 56) u120 120),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1380,Z5723,Z1380,Z1380⟩,⟨(R u45 Z2337 45),Z6578,(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u128 Z3302 128)⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),Z5326,(R (R (R Z507 u76 76) u78 78) u106 106),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨(R u93 Z1528 93),(R (R Z5859 u56 56) u120 120),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 (R u98 Z2554 98) 113),(R Z6834 u28 28),(R u113 (R u98 Z2554 98) 113),(R u113 (R u98 Z2554 98) 113)⟩,Z3572⟩,⟨⟨Z923,Z5461,Z923,Z923⟩,⟨Z1818,Z6088,Z1818,Z1818⟩,⟨(R Z2782 u120 120),(R Z7232 u88 88),(R Z2782 u120 120),(R Z2782 u120 120)⟩,Z3864⟩,⟨⟨(R Z1144 u88 88),(R (R Z5577 u56 56) u120 120),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u45 Z2095 45),(R Z6374 u44 44),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z3037,(R (R Z7569 u83 83) u88 88),Z3037,Z3037⟩,Z4446⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u97 97),(R (R Z4539 u56 56) u120 120),(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R (R Z1197 u83 83) u88 88),(R (R (R Z5628 u56 56) u103 103) u120 120),(R (R Z1197 u83 83) u88 88),(R (R Z1197 u83 83) u88 88)⟩,⟨Z2224,(R Z6428 u83 83),Z2224,Z2224⟩,⟨Z3082,(R (R (R Z7636 u28 28) u44 44) u88 88),Z3082,Z3082⟩⟩,⟨⟨Z300,(R Z5251 u106 106),Z300,Z300⟩,⟨Z1450,(R (R (R Z5770 u56 56) u106 106) u120 120),Z1450,Z1450⟩,⟨(R u109 Z2421 109),Z6624,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3339⟩,⟨⟨(R Z559 u76 76),(R Z5375 u106 106),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1583 93),(R Z5980 u83 83),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2615 113),(R Z7009 u44 44),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3651⟩,⟨⟨Z993,Z5498,Z993,Z993⟩,⟨Z1864,Z6154,Z1864,Z1864⟩,⟨(R u113 Z2921 113),(R Z7345 u28 28),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z4202⟩⟩,⟨⟨⟨Z88,(R Z4662 u106 106),Z88,Z88⟩,⟨(R u93 Z1287 93),(R (R Z5659 u56 56) u120 120),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R Z2292 u76 76) u106 106),(R Z6470 u88 88),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z3105,(R (R Z7705 u28 28) u44 44),Z3105,Z3105⟩⟩,⟨⟨(R u72 Z380 72),Z5283,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u93 Z1484 93),(R (R Z5807 u56 56) u120 120),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2491 49),Z6678,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3454⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R Z5408 u56 56) u120 120),(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u128 (R u80 Z1642 80) 128),Z6016,(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R Z2676 u120 120),Z7089,(R Z2676 u120 120),(R Z2676 u120 120)⟩,Z3756⟩,⟨⟨(R Z1039 u83 83),Z5526,(R Z1039 u83 83),(R Z1039 u83 83)⟩,⟨(R u98 Z1967 98),Z6220,(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨Z2976,(R Z7504 u88 88),Z2976,Z2976⟩,(R Z4286 u106 106)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4731,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1349,(R (R Z5694 u56 56) u120 120),Z1349,Z1349⟩,⟨(R u109 Z2322 109),(R Z6512 u28 28),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3234 u64 64),(R Z7819 u44 44),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z5308 u56 56) u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1500,(R Z5837 u103 103),Z1500,Z1500⟩,⟨Z2522,(R (R Z6806 u83 83) u88 88),Z2522,Z2522⟩,Z3506⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5441,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1787,(R Z6060 u28 28),Z1787,Z1787⟩,⟨Z2751,(R Z7145 u44 44),Z2751,Z2751⟩,Z3818⟩,⟨⟨Z1109,(R Z5563 u103 103),Z1109,Z1109⟩,⟨Z2032,Z6278,Z2032,Z2032⟩,⟨Z3018,(R Z7539 u44 44),Z3018,Z3018⟩,Z4378⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z5227 u103 103),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1384 u28 28),(R (R (R Z5728 u56 56) u103 103) u120 120),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u109 Z2358 109),Z6586,(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R u128 (R Z3311 u120 120) 128)⟩,⟨⟨Z512,(R Z5332 u103 103),Z512,Z512⟩,⟨(R u93 Z1535 93),Z5867,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 (R u98 Z2558 98) 113),(R Z6863 u44 44),(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩,Z3589⟩,⟨⟨Z930,(R Z5466 u106 106),Z930,Z930⟩,⟨Z1837,Z6096,Z1837,Z1837⟩,⟨(R Z2786 u120 120),(R Z7242 u28 28),(R Z2786 u120 120),(R Z2786 u120 120)⟩,Z3874⟩,⟨⟨Z1148,Z5585,Z1148,Z1148⟩,⟨(R (R Z2133 u97 97) u106 106),Z6382,(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,⟨Z3043,(R (R Z7579 u28 28) u83 83),Z3043,Z3043⟩,Z4462⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4550,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1206,(R (R Z5639 u56 56) u120 120),Z1206,Z1206⟩,⟨Z2232,(R Z6436 u83 83),Z2232,Z2232⟩,⟨Z3087,(R (R Z7653 u44 44) u88 88),Z3087,Z3087⟩⟩,⟨⟨Z318,Z5255,Z318,Z318⟩,⟨(R Z1462 u76 76),(R Z5790 u103 103),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R (R Z2457 u16 16) u44 44),(R Z6636 u44 44),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,Z3355⟩,⟨⟨(R Z563 u76 76),Z5379,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1593 93),(R Z5988 u28 28),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R Z2650 u56 56),Z7029,(R Z2650 u56 56),(R Z2650 u56 56)⟩,Z3684⟩,⟨⟨Z1001,(R (R Z5505 u56 56) u120 120),Z1001,Z1001⟩,⟨(R u109 Z1905 109),(R Z6182 u83 83),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2942,(R Z7370 u44 44),Z2942,Z2942⟩,(R Z4226 u106 106)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4678 u56 56) u120 120),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1307,Z5674,Z1307,Z1307⟩,⟨(R u45 Z2298 45),(R Z6478 u88 88),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7725 u28 28),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u72 Z386 72),(R Z5289 u103 103),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u93 Z1488 93),(R (R Z5812 u56 56) u120 120),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2505 49),Z6684,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3460⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R (R Z5413 u56 56) u120 120),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6024,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2680 u120 120),Z7093,(R Z2680 u120 120),(R Z2680 u120 120)⟩,Z3762⟩,⟨⟨(R u29 Z1044 29),Z5531,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1978,(R Z6242 u83 83),Z1978,Z1978⟩,⟨Z2990,(R Z7509 u88 88),Z2990,Z2990⟩,Z4318⟩⟩,⟨⟨⟨(R u12 Z150 12),(R Z5201 u106 106),(R u12 Z150 12),(R u12 Z150 12)⟩,⟨Z1356,(R (R Z5703 u56 56) u120 120),Z1356,Z1356⟩,⟨(R u109 Z2326 109),(R Z6520 u28 28),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u128 Z3246 128),Z7844,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),Z5313,(R u14 (R u12 Z460 12) 14),(R u14 (R u12 Z460 12) 14)⟩,⟨(R u29 Z1504 29),(R (R (R Z5843 u56 56) u106 106) u120 120),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2527 49),(R (R Z6818 u28 28) u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3536⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5450 u56 56) u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1799,Z6072,Z1799,Z1799⟩,⟨Z2768,(R Z7156 u44 44),Z2768,Z2768⟩,Z3843⟩,⟨⟨Z1117,(R Z5567 u106 106),Z1117,Z1117⟩,⟨(R (R Z2055 u8 8) u56 56),(R Z6350 u83 83),(R (R Z2055 u8 8) u56 56),(R (R Z2055 u8 8) u56 56)⟩,⟨Z3028,Z7544,Z3028,Z3028⟩,(R (R Z4406 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u14 Z256 14),(R (R Z5231 u56 56) u120 120),(R u14 Z256 14),(R u14 Z256 14)⟩,⟨(R Z1407 u83 83),(R Z5733 u106 106),(R Z1407 u83 83),(R Z1407 u83 83)⟩,⟨(R u45 Z2384 45),Z6594,(R u45 Z2384 45),(R u45 Z2384 45)⟩,(R u128 (R Z3315 u120 120) 128)⟩,⟨⟨(R u12 Z517 12),Z5342,(R u12 Z517 12),(R u12 Z517 12)⟩,⟨(R u29 Z1555 29),(R Z5907 u88 88),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2578 49),Z6887,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3613⟩,⟨⟨Z934,Z5478,Z934,Z934⟩,⟨(R u98 Z1848 98),(R Z6118 u83 83),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2807,(R Z7308 u88 88),Z2807,Z2807⟩,Z3879⟩,⟨⟨Z1158,Z5593,Z1158,Z1158⟩,⟨(R (R Z2160 u34 34) u44 44),Z6394,(R (R Z2160 u34 34) u44 44),(R (R Z2160 u34 34) u44 44)⟩,⟨Z3047,(R (R Z7583 u28 28) u83 83),Z3047,Z3047⟩,Z4474⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4506,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1170,Z5602,Z1170,Z1170⟩,⟨Z2209,(R Z6414 u83 83),Z2209,Z2209⟩,⟨Z3052,(R Z7606 u83 83),Z3052,Z3052⟩⟩,⟨⟨(R u72 Z276 72),(R Z5239 u103 103),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R Z1412 u83 83),(R (R Z5743 u56 56) u120 120),(R Z1412 u83 83),(R Z1412 u83 83)⟩,⟨(R u45 Z2395 45),Z6608,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3323⟩,⟨⟨Z550,Z5362,Z550,Z550⟩,⟨(R u29 Z1566 29),Z5962,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2590 49),Z6950,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3619⟩,⟨⟨Z958,(R Z5488 u106 106),Z958,Z958⟩,⟨(R u98 Z1855 98),Z6136,(R u98 Z1855 98),(R u98 Z1855 98)⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R Z7320 u83 83) u88 88),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4622 u103 103) u106 106),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1254,(R (R Z5647 u56 56) u120 120),Z1254,Z1254⟩,⟨Z2238,(R (R Z6452 u28 28) u88 88),Z2238,Z2238⟩,⟨Z3093,(R Z7663 u88 88),Z3093,Z3093⟩⟩,⟨⟨(R Z325 u8 8),Z5265,(R Z325 u8 8),(R Z325 u8 8)⟩,⟨(R u29 Z1469 29),(R Z5796 u106 106),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u128 (R u80 Z2471 80) 128),Z6654,(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,Z3384⟩,⟨⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R Z5398 u106 106),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44)⟩,⟨(R (R Z1627 u16 16) u28 28),(R Z6002 u44 44),(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨Z2662,(R Z7061 u44 44),Z2662,Z2662⟩,Z3710⟩,⟨⟨Z1029,Z5515,Z1029,Z1029⟩,⟨Z1948,Z6200,Z1948,Z1948⟩,⟨Z2958,(R Z7492 u83 83),Z2958,Z2958⟩,Z4251⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4702,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1333 u28 28),(R Z5684 u103 103),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u109 Z2314 109),(R Z6488 u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3181 u64 64),Z7789,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z406,(R Z5297 u106 106),Z406,Z406⟩,⟨(R u93 Z1493 93),(R (R Z5822 u103 103) u106 106),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2511 113),(R Z6724 u44 44),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3489⟩,⟨⟨Z776,(R (R Z5427 u56 56) u120 120),Z776,Z776⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u106 106),Z6046,(R (R u98 (R Z1759 u97 97) 98) u106 106),(R (R u98 (R Z1759 u97 97) 98) u106 106)⟩,⟨(R u113 Z2714 113),(R (R Z7107 u28 28) u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3793⟩,⟨⟨(R u93 Z1083 93),(R Z5551 u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1990,Z6258,Z1990,Z1990⟩,⟨Z2999,(R Z7516 u28 28),Z2999,Z2999⟩,(R Z4342 u106 106)⟩⟩,⟨⟨⟨Z177,Z5213,Z177,Z177⟩,⟨Z1374,Z5719,Z1374,Z1374⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6572,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,(R u128 Z3296 128)⟩,⟨⟨(R u12 Z475 12),Z5322,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u29 Z1509 29),(R Z5852 u106 106),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 (R u98 Z2551 98) 113),(R Z6831 u28 28),(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩,Z3550⟩,⟨⟨Z907,(R Z5457 u106 106),Z907,Z907⟩,⟨(R (R Z1814 u97 97) u103 103),Z6082,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨Z2779,Z7207,Z2779,Z2779⟩,Z3857⟩,⟨⟨Z1140,Z5574,Z1140,Z1140⟩,⟨(R u72 Z2074 72),(R Z6360 u28 28),(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨Z3033,Z7555,Z3033,Z3033⟩,Z4422⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4526 u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1190,(R (R Z5621 u56 56) u120 120),Z1190,Z1190⟩,⟨Z2220,(R (R Z6422 u44 44) u83 83),Z2220,Z2220⟩,⟨(R (R (R Z3077 u28 28) u44 44) u64 64),(R Z7625 u83 83),(R (R (R Z3077 u28 28) u44 44) u64 64),(R (R (R Z3077 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u72 Z286 72),Z5246,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1444,Z5751,Z1444,Z1444⟩,⟨(R u109 Z2409 109),Z6616,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3333⟩,⟨⟨Z556,Z5370,Z556,Z556⟩,⟨(R u93 Z1580 93),Z5974,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2604 113),(R Z6974 u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3645⟩,⟨⟨Z989,(R (R Z5495 u56 56) u120 120),Z989,Z989⟩,⟨(R u98 Z1859 98),(R Z6144 u44 44),(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨Z2893,(R Z7335 u88 88),Z2893,Z2893⟩,Z3963⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4657 u56 56) u106 106) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1278,(R Z5655 u103 103),Z1278,Z1278⟩,⟨Z2273,(R Z6464 u88 88),Z2273,Z2273⟩,⟨(R u128 Z3097 128),(R (R Z7671 u44 44) u88 88),(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩,⟨⟨(R u72 Z332 72),Z5280,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u29 Z1476 29),(R (R Z5803 u56 56) u120 120),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u128 (R u80 Z2480 80) 128),Z6666,(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩,Z3437⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5404 u56 56) u120 120),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z6010,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨Z2670,Z7086,Z2670,Z2670⟩,Z3733⟩,⟨⟨(R (R Z1036 u83 83) u88 88),Z5523,(R (R Z1036 u83 83) u88 88),(R (R Z1036 u83 83) u88 88)⟩,⟨(R u98 Z1961 98),Z6214,(R u98 Z1961 98),(R u98 Z1961 98)⟩,⟨Z2968,(R Z7499 u83 83),Z2968,Z2968⟩,Z4262⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4718 u56 56) u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1346,(R (R (R Z5689 u56 56) u106 106) u120 120),Z1346,Z1346⟩,⟨(R u109 Z2319 109),(R (R Z6506 u28 28) u44 44),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3209,(R Z7800 u44 44),Z3209,Z3209⟩⟩,⟨⟨(R u1 Z420 1),Z5304,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u93 Z1497 93),(R (R (R Z5832 u56 56) u103 103) u120 120),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2517 113),(R Z6795 u28 28),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3500⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),Z5434,(R u80 (R (R Z826 u76 76) u78 78) 80),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u106 106),(R Z6054 u88 88),(R (R u98 (R Z1763 u97 97) 98) u106 106),(R (R u98 (R Z1763 u97 97) 98) u106 106)⟩,⟨Z2734,(R Z7113 u88 88),Z2734,Z2734⟩,Z3800⟩,⟨⟨Z1105,(R (R Z5559 u103 103) u106 106),Z1105,Z1105⟩,⟨Z2003,Z6270,Z2003,Z2003⟩,⟨Z3007,Z7533,Z3007,Z3007⟩,Z4358⟩⟩,⟨⟨⟨(R Z191 u76 76),Z5220,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R Z1381 u28 28),Z5724,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6580,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,(R u128 Z3303 128)⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),Z5329,(R (R (R Z508 u76 76) u78 78) u106 106),(R (R (R Z508 u76 76) u78 78) u106 106)⟩,⟨(R u93 Z1530 93),(R (R Z5863 u56 56) u120 120),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2555 113),(R Z6835 u28 28),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3574⟩,⟨⟨Z924,Z5462,Z924,Z924⟩,⟨Z1824,Z6090,Z1824,Z1824⟩,⟨(R Z2783 u120 120),(R Z7239 u28 28),(R Z2783 u120 120),(R Z2783 u120 120)⟩,Z3866⟩,⟨⟨(R Z1145 u88 88),(R (R Z5581 u56 56) u120 120),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 Z2121 109),(R Z6376 u44 44),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3038,(R (R Z7570 u83 83) u88 88),Z3038,Z3038⟩,Z4450⟩⟩⟩,⟨⟨⟨⟨Z35,Z4542,Z35,Z35⟩,⟨(R Z1198 u88 88),(R Z5631 u103 103),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2225,(R Z6430 u83 83),Z2225,Z2225⟩,⟨(R u128 Z3083 128),(R (R Z7637 u28 28) u88 88),(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩,⟨⟨Z314,Z5252,Z314,Z314⟩,⟨Z1452,(R (R Z5775 u56 56) u120 120),Z1452,Z1452⟩,⟨(R u109 Z2424 109),(R Z6630 u44 44),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3351⟩,⟨⟨(R Z560 u76 76),Z5376,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1590 93),(R Z5982 u88 88),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2626 u83 83),Z7011,(R Z2626 u83 83),(R Z2626 u83 83)⟩,Z3672⟩,⟨⟨Z995,(R (R Z5499 u56 56) u120 120),Z995,Z995⟩,⟨Z1869,Z6156,Z1869,Z1869⟩,⟨(R u113 Z2927 113),(R (R Z7346 u28 28) u44 44),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z4206⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4666 u106 106),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1292 93),Z5662,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2293 u76 76),(R Z6472 u88 88),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7712 u28 28) u44 44),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R (R Z5285 u103 103) u106 106),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u93 Z1485 93),Z5808,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2493 49),Z6680,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3455⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z5409,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u128 (R u80 Z1648 80) 128),Z6018,(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨(R Z2677 u120 120),Z7090,(R Z2677 u120 120),(R Z2677 u120 120)⟩,Z3758⟩,⟨⟨(R (R Z1040 u83 83) u88 88),Z5527,(R (R Z1040 u83 83) u88 88),(R (R Z1040 u83 83) u88 88)⟩,⟨(R u98 Z1968 98),Z6224,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨Z2979,(R (R Z7505 u44 44) u88 88),Z2979,Z2979⟩,Z4294⟩⟩,⟨⟨⟨(R Z139 u83 83),Z5193,(R Z139 u83 83),(R Z139 u83 83)⟩,⟨Z1353,Z5697,Z1353,Z1353⟩,⟨(R u109 Z2323 109),(R Z6514 u28 28),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3235 u64 64),(R Z7821 u44 44),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z5309 u56 56) u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1501 29),(R (R (R Z5839 u56 56) u106 106) u120 120),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2523 49),(R (R Z6807 u28 28) u83 83),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3514⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5445,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1788,Z6066,Z1788,Z1788⟩,⟨Z2752,Z7148,Z2752,Z2752⟩,Z3823⟩,⟨⟨Z1111,(R Z5564 u103 103),Z1111,Z1111⟩,⟨(R Z2051 u56 56),Z6280,(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨Z3021,Z7540,Z3021,Z3021⟩,Z4382⟩⟩,⟨⟨⟨Z244,(R Z5228 u106 106),Z244,Z244⟩,⟨(R Z1385 u28 28),(R Z5730 u103 103),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u109 Z2363 109),Z6588,(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R u128 (R Z3312 u120 120) 128)⟩,⟨⟨(R u12 Z513 12),Z5335,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R Z1552 u78 78),Z5868,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨Z2575,(R Z6864 u44 44),Z2575,Z2575⟩,Z3591⟩,⟨⟨Z931,(R (R Z5469 u56 56) u120 120),Z931,Z931⟩,⟨(R u98 Z1845 98),Z6106,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z2787,(R Z7265 u44 44),Z2787,Z2787⟩,Z3875⟩,⟨⟨Z1149,Z5586,Z1149,Z1149⟩,⟨Z2146,Z6384,Z2146,Z2146⟩,⟨Z3044,(R (R Z7580 u28 28) u83 83),Z3044,Z3044⟩,Z4463⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z4594 u106 106),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1212,Z5642,Z1212,Z1212⟩,⟨Z2233,(R Z6440 u83 83),Z2233,Z2233⟩,⟨Z3088,(R Z7654 u88 88),Z3088,Z3088⟩⟩,⟨⟨Z320,Z5257,Z320,Z320⟩,⟨(R Z1463 u76 76),(R (R (R Z5792 u56 56) u103 103) u120 120),(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R Z6638 u44 44),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,Z3357⟩,⟨⟨Z564,Z5380,Z564,Z564⟩,⟨(R u93 Z1594 93),Z5994,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R Z2651 u56 56),Z7039,(R Z2651 u56 56),(R Z2651 u56 56)⟩,Z3689⟩,⟨⟨Z1002,Z5507,Z1002,Z1002⟩,⟨(R u109 Z1906 109),(R Z6184 u83 83),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2946,(R Z7377 u44 44),Z2946,Z2946⟩,(R (R Z4238 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4686,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1327,Z5675,Z1327,Z1327⟩,⟨(R u45 Z2302 45),(R Z6480 u88 88),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7769 u44 44),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),(R Z5291 u103 103),(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨(R u93 Z1489 93),(R (R Z5813 u56 56) u120 120),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2506 113),Z6692,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3462⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R (R Z5414 u56 56) u120 120),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6030,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2681,(R (R Z7095 u83 83) u88 88),Z2681,Z2681⟩,Z3763⟩,⟨⟨(R u93 Z1070 93),(R Z5534 u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1983,(R Z6244 u83 83),Z1983,Z1983⟩,⟨(R Z2993 u106 106),(R Z7510 u88 88),(R Z2993 u106 106),(R Z2993 u106 106)⟩,Z4322⟩⟩,⟨⟨⟨(R u12 Z161 12),Z5202,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1357,(R (R Z5704 u56 56) u120 120),Z1357,Z1357⟩,⟨(R u109 Z2328 109),(R Z6524 u28 28),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3263,Z7846,Z3263,Z3263⟩⟩,⟨⟨(R u12 Z462 12),Z5315,(R u12 Z462 12),(R u12 Z462 12)⟩,⟨(R u29 Z1505 29),(R Z5846 u106 106),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2529 49),(R Z6821 u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3540⟩,⟨⟨Z883,Z5452,Z883,Z883⟩,⟨Z1800,(R Z6074 u44 44),Z1800,Z1800⟩,⟨Z2769,Z7165,Z2769,Z2769⟩,Z3847⟩,⟨⟨Z1119,(R (R (R Z5568 u56 56) u106 106) u120 120),Z1119,Z1119⟩,⟨(R (R Z2056 u8 8) u56 56),(R Z6352 u83 83),(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨Z3029,(R Z7546 u44 44),Z3029,Z3029⟩,Z4410⟩⟩,⟨⟨⟨(R u14 Z264 14),Z5233,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨(R Z1408 u83 83),(R (R (R Z5734 u56 56) u106 106) u120 120),(R Z1408 u83 83),(R Z1408 u83 83)⟩,⟨(R u45 Z2385 45),Z6596,(R u45 Z2385 45),(R u45 Z2385 45)⟩,(R u128 (R Z3316 u120 120) 128)⟩,⟨⟨(R u12 Z518 12),Z5353,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u29 Z1556 29),Z5954,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2579 49),Z6918,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3614⟩,⟨⟨Z941,Z5479,Z941,Z941⟩,⟨Z1849,(R Z6122 u88 88),Z1849,Z1849⟩,⟨(R Z2810 u56 56),Z7311,(R Z2810 u56 56),(R Z2810 u56 56)⟩,Z3880⟩,⟨⟨Z1160,(R (R Z5594 u56 56) u120 120),Z1160,Z1160⟩,⟨(R (R Z2162 u34 34) u44 44),(R (R Z6402 u83 83) u88 88),(R (R Z2162 u34 34) u44 44),(R (R Z2162 u34 34) u44 44)⟩,⟨Z3048,(R (R Z7584 u28 28) u83 83),Z3048,Z3048⟩,(R Z4482 u103 103)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25777 ok25777)
