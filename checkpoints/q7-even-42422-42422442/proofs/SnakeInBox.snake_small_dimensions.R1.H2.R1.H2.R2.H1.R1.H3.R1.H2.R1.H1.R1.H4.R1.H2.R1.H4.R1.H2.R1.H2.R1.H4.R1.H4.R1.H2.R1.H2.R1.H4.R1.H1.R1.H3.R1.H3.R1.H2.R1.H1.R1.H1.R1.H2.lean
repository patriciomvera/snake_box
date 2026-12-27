import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s22476 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 1135024764781297750) (lf 90119) (lf 90119)) (node (lf 12282405043) (lf 117653516222528) (lf 12282405043) (lf 12282405043)) (node (lf 794717) (lf 747687701318516772) (lf 794717) (lf 794717)) (lf 1121531563521933496)) (node (node (lf 11476770955) (lf 8855220876281263800364) (lf 11476770955) (lf 11476770955)) (node (lf 417835) (lf 1144052852273938516) (lf 417835) (lf 417835)) (node (lf 15638257863) (lf 127557845188688) (lf 15638257863) (lf 15638257863)) (lf 3178789)) (node (node (lf 1351843) (lf 7896026214343152943150) (lf 1351843) (lf 1351843)) (node (lf 8412634141899923931268) (lf 138001058660388) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 130307900154029) (lf 3260771)) (node (node (lf 1044936279962452104) (lf 9371864822732938641460) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 16040681671) (lf 1130533264412213352) (lf 16040681671) (lf 16040681671)) (lf 68727597867061) (lf 95668451147822))) (node (node (node (lf 1409359877) (lf 810740296198815784) (lf 1409359877) (lf 1409359877)) (node (lf 103916265447589) (lf 1135039055815114816) (lf 103916265447589) (lf 103916265447589)) (node (lf 193520556818512) (lf 11140464678) (lf 193520556818512) (lf 193520556818512)) (lf 139104664527069)) (node (node (lf 1215997189164187654) (lf 900814488306450476) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 532541) (lf 1130480481410842632) (lf 532541) (lf 532541)) (lf 108807751488355205487820840) (lf 3375413)) (node (node (lf 6641602578041397330052) (lf 8855337970971087274030) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 44535120453641) (lf 138001997414448) (lf 44535120453641) (lf 44535120453641)) (lf 69826572574767) (lf 3252619)) (node (node (lf 59926672416781) (lf 9372026952319524274228) (lf 59926672416781) (lf 59926672416781)) (node (lf 14430134419) (lf 1044909887320358920) (lf 14430134419) (lf 14430134419)) (lf 2023543) (lf 1135006073083625524))) (node (node (node (lf 11074183301) (lf 1144006672785080360) (lf 11074183301) (lf 11074183301)) (node (lf 65424633258007) (lf 9372081006510169096264) (lf 65424633258007) (lf 65424633258007)) (node (lf 7315726437) (lf 135252279214128) (lf 7315726437) (lf 7315726437)) (lf 3162371)) (node (node (lf 5704687637) (lf 9150503889449974857772) (lf 5704687637) (lf 5704687637)) (node (lf 4228309039) (lf 137998104920076) (lf 4228309039) (lf 4228309039)) (lf 136905372803241) (lf 3547567)) (node (node (lf 127005875314855) (lf 9150548926545760272430) (lf 127005875314855) (lf 127005875314855)) (node (lf 1044953874296258756) (lf 138005085356148) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 17114718383) (lf 3506559)) (node (node (lf 1062952877763625100) (lf 7896125297933001785398) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 135804250415255) (lf 747674507178983436) (lf 135804250415255) (lf 135804250415255)) (lf 140204444672215) (lf 117653516083264))) (node (node (node (lf 13355901063) (lf 1116985074618368040) (lf 13355901063) (lf 13355901063)) (node (lf 9076653869361651826838) (lf 9150666036628746534988) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16443547845) (lf 15972810800) (lf 16443547845) (lf 16443547845)) (lf 3326217)) (node (node (lf 963870385950048390) (lf 9298239971626505338924) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 581699) (lf 138004279394318) (lf 581699) (lf 581699)) (lf 9224444023324234301610) (lf 3490133)) (node (node (lf 57727649128485) (lf 918833285130879028) (lf 57727649128485) (lf 57727649128485)) (node (lf 59928820162629) (lf 1130534361642156102) (lf 59928820162629) (lf 59928820162629)) (lf 132507124990184) (lf 819749701120606252)) (node (node (lf 26941189365801) (lf 1144014369366736950) (lf 26941189365801) (lf 26941189365801)) (node (lf 1007709) (lf 14496169998) (lf 1007709) (lf 1007709)) (lf 2039929) (lf 112155823800387)))) (node (node (node (node (lf 1138821) (lf 1135039058432458864) (lf 1138821) (lf 1138821)) (node (lf 16308953267) (lf 138546787287104) (lf 16308953267) (lf 16308953267)) (node (lf 8389369933) (lf 1044925280483147812) (lf 8389369933) (lf 8389369933)) (lf 1121530463204868280)) (node (node (lf 5167489035) (lf 7527082324569524437036) (lf 5167489035) (lf 5167489035)) (node (lf 1548459) (lf 1144031961552781398) (lf 1548459) (lf 1548459)) (node (lf 16040911015) (lf 1071984262045827152) (lf 16040911015) (lf 16040911015)) (lf 3162407)) (node (node (lf 1351717) (lf 9371765740242601426990) (lf 1351717) (lf 1351717)) (node (lf 12027736542807803314182) (lf 1130511269750145062) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 139104396091597) (lf 3211625)) (node (node (lf 11745468587) (lf 1116991671688134708) (lf 11745468587) (lf 11745468587)) (node (lf 1949894) (lf 1130537662727225452) (lf 1949894) (lf 1949894)) (lf 112434676543674628493180980) (lf 1144009971319816227))) (node (node (node (lf 2483134469) (lf 9297969753449839362088) (lf 2483134469) (lf 2483134469)) (node (lf 134702591025301) (lf 1144052852273938496) (lf 134702591025301) (lf 134702591025301)) (node (lf 1892581) (lf 12349390886) (lf 1892581) (lf 1892581)) (lf 1139548160517701820)) (node (node (lf 1147016) (lf 94564442964012) (lf 1147016) (lf 1147016)) (node (lf 8389107765) (lf 1130511267736879112) (lf 8389107765) (lf 8389107765)) (lf 108807751488355205353373736) (lf 3359031)) (node (node (lf 8412526040113556504708) (lf 918829987938271278) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729259970569) (lf 138004547862576) (lf 57729259970569) (lf 57729259970569)) (lf 132507192090799) (lf 3187075)) (node (node (lf 90673421184014633310388236) (lf 100061195796534) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 12544200348022960848916) (lf 12349145096) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 69827109511223) (lf 100061195821110))) (node (node (node (lf 1006706695) (lf 8855337967672552390696) (lf 1006706695) (lf 1006706695)) (node (lf 11437512784544503578646) (lf 1117004865827668044) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 7852630117) (lf 127550328799280) (lf 7852630117) (lf 7852630117)) (lf 3293443)) (node (node (lf 12080816274) (lf 94564443127852) (lf 12080816274) (lf 12080816274)) (node (lf 1564855) (lf 138003205947404) (lf 1564855) (lf 1564855)) (lf 9150666052579048063144) (lf 3293509)) (node (node (lf 8486322024707362447522) (lf 1116988373153349678) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1044953874296242312) (lf 1130512371275055172) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 62129856946257) (lf 810740302842593320)) (node (node (lf 61026184060967) (lf 9371864823832450269238) (lf 61026184060967) (lf 61026184060967)) (node (lf 972895731106496662) (lf 12349177868) (lf 972895731106496662) (lf 972895731106496662)) (lf 136905775308983) (lf 131952334995520))) (node (node (node (lf 2751537159) (lf 9371909852132142661672) (lf 2751537159) (lf 2751537159)) (node (lf 136901614297257) (lf 9372081008709192351820) (lf 136901614297257) (lf 136901614297257)) (node (lf 1892455) (lf 1507408) (lf 1892455) (lf 1892455)) (lf 3244303)) (node (node (lf 18790645768) (lf 6715425586424339398702) (lf 18790645768) (lf 18790645768)) (node (lf 1630403) (lf 1130494775867523092) (lf 1630403) (lf 1630403)) (lf 68726792478765) (lf 3359067)) (node (node (lf 92919941079177) (lf 1080962874132135988) (lf 92919941079177) (lf 92919941079177)) (node (lf 100344827939109294114947084) (lf 138004279394384) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 16175169768) (lf 94568939421740)) (node (node (lf 62125695688745) (lf 109957605818432) (lf 62125695688745) (lf 62125695688745)) (node (lf 12765696389844770111562) (lf 91269397528596) (lf 12765696389844770111562) (lf 12765696389844770111562)) (lf 206716307161192) (lf 1135019267223158860)))) (node (node (node (node (lf 1138823) (lf 7527046293573482151976) (lf 1138823) (lf 1138823)) (node (lf 64324987412517) (lf 1117010363385823296) (lf 64324987412517) (lf 64324987412517)) (node (lf 16913244364) (lf 14496858148) (lf 16913244364) (lf 16913244364)) (lf 2072827)) (node (node (lf 11610988683) (lf 9297969755648862617644) (lf 11610988683) (lf 11610988683)) (node (lf 2056383) (lf 9372081014206750490710) (lf 2056383) (lf 2056383)) (node (lf 9076870068535266164902) (lf 15571026024) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3326247)) (node (node (lf 99517413531813) (lf 963865983540789294) (lf 99517413531813) (lf 99517413531813)) (node (lf 15503909063) (lf 1130531060959739942) (lf 15503909063) (lf 15503909063)) (lf 139104127590573) (lf 3391851)) (node (node (lf 15772016811) (lf 8855401024664405458996) (lf 15772016811) (lf 15772016811)) (node (lf 62128917192777) (lf 16846323828) (lf 62128917192777) (lf 62128917192777)) (lf 139104933028069) (lf 98960543318068))) (node (node (node (lf 4630814725) (lf 8855256902879259574312) (lf 4630814725) (lf 4630814725)) (node (lf 6936804533563976614036) (lf 1080973869248577608) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1925351) (lf 14496874534) (lf 1925351) (lf 1925351)) (lf 14093884496544902398014)) (node (node (lf 12013723795) (lf 1144008871808335916) (lf 12013723795) (lf 12013723795)) (node (lf 12685058221) (lf 1130531058946473992) (lf 12685058221) (lf 12685058221)) (lf 136904835915977) (lf 3506491)) (node (node (lf 56628540203047) (lf 963865983540953134) (lf 56628540203047) (lf 56628540203047)) (node (lf 128106595147973) (lf 2056240) (lf 128106595147973) (lf 128106595147973)) (lf 17114734831) (lf 3416479)) (node (node (lf 130303739125925) (lf 1116992771199598646) (lf 130303739125925) (lf 130303739125925)) (node (lf 1761367) (lf 118756383260680) (lf 1761367) (lf 1761367)) (lf 65428660084791) (lf 1144014371850010678))) (node (node (node (lf 2617368583) (lf 7896125290236420390952) (lf 2617368583) (lf 2617368583)) (node (lf 135802102669479) (lf 8855401037858544992332) (lf 135802102669479) (lf 135802102669479)) (node (lf 6778560549) (lf 129756868476976) (lf 6778560549) (lf 6778560549)) (lf 3514795)) (node (node (lf 3691175955) (lf 8855401020266358947884) (lf 3691175955) (lf 3691175955)) (node (lf 2089151) (lf 16845471756) (lf 2089151) (lf 2089151)) (lf 9150666052578913616040) (lf 3293511)) (node (node (lf 1384489) (lf 9372062977818008420398) (lf 1384489) (lf 1384489)) (node (lf 13758980235) (lf 1130533261996294212) (lf 13758980235) (lf 13758980235)) (lf 62129856716849) (lf 92369916264488)) (node (node (lf 91277957943850287122169894) (lf 1116992771199762486) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14564376776) (lf 9932275726) (lf 14564376776) (lf 14564376776)) (lf 140204310323383) (lf 138549404860480))) (node (node (node (lf 9740205152082650513412) (lf 1144006672785342504) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 136351858475176) (lf 1144031961552699476) (lf 136351858475176) (lf 136351858475176)) (node (lf 7047274535) (lf 118760409792580) (lf 7047274535) (lf 7047274535)) (lf 3424537)) (node (node (lf 156136825651212) (lf 7896017207143898185774) (lf 156136825651212) (lf 156136825651212)) (node (lf 46734412161093) (lf 1130511268542185492) (lf 46734412161093) (lf 46734412161093)) (lf 68726792429645) (lf 3408225)) (node (node (lf 101716168319113) (lf 900818887158333492) (lf 101716168319113) (lf 101716168319113)) (node (lf 130306960629957) (lf 138005219033168) (lf 130306960629957) (lf 130306960629957)) (lf 16577880275) (lf 1116987276527599660)) (node (node (lf 62126769446957) (lf 1144024264971190336) (lf 62126769446957) (lf 62126769446957)) (node (lf 1728715) (lf 118759605043220) (lf 1728715) (lf 1728715)) (lf 136905775456473) (lf 6443139139)))) (node (node (node (node (lf 1335435) (lf 783718699776720936) (lf 1335435) (lf 1335435)) (node (lf 11363716799950764670996) (lf 136347495694400) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 1585320401457348688) (lf 91264834207782) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 2072701)) (node (node (lf 13758734477) (lf 7896026213243641315372) (lf 13758734477) (lf 13758734477)) (node (lf 1126004373065187498) (lf 1135043453861691488) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 66528037642281) (lf 135255768875116) (lf 66528037642281) (lf 66528037642281)) (lf 3178801)) (node (node (lf 125906229469349) (lf 1135002771931004974) (lf 125906229469349) (lf 125906229469349)) (node (lf 44535120453701) (lf 1130538757541249062) (lf 44535120453701) (lf 44535120453701)) (lf 9298240007368016167084) (lf 3482023)) (node (node (lf 24741897609229) (lf 1116991671688233012) (lf 24741897609229) (lf 24741897609229)) (node (lf 1728595) (lf 747672308155727880) (lf 1728595) (lf 1728595)) (lf 1135043461982863588) (lf 963869287243235380))) (node (node (node (lf 13221568645) (lf 92365419708456) (lf 13221568645) (lf 13221568645)) (node (lf 9002857884217955877012) (lf 1117002666804510792) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1925283) (lf 14497022000) (lf 1925283) (lf 1925283)) (lf 1148555360443678910)) (node (node (lf 172051) (lf 918828887621337132) (lf 172051) (lf 172051)) (node (lf 1564735) (lf 1130538755527983112) (lf 1564735) (lf 1564735)) (lf 132506789388457) (lf 3408193)) (node (node (lf 100617059377319) (lf 1135002771931168814) (lf 100617059377319) (lf 100617059377319)) (node (lf 128107668906181) (lf 16846094520) (lf 128107668906181) (lf 128107668906181)) (lf 140203773485231) (lf 3359103)) (node (node (lf 1062952877763674276) (lf 8855337975369133785142) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 12618104422856248672278) (lf 127552476479496) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 140204444672243) (lf 112161125400640))) (node (node (node (lf 10134560903) (lf 9371864816135868874792) (lf 10134560903) (lf 10134560903)) (node (lf 7010591510958326464662) (lf 1080976068271931468) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15638241445) (lf 1071984262045827120) (lf 15638241445) (lf 15638241445)) (lf 3211529)) (node (node (lf 14429642899) (lf 1080958476085887020) (lf 14429642899) (lf 14429642899)) (node (lf 1441187619047702576) (lf 138001863180302) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 15906726091) (lf 3178833)) (node (node (lf 26940786663433) (lf 7527091336166825705524) (lf 26940786663433) (lf 26940786663433)) (node (lf 1679437) (lf 13154345028) (lf 1679437) (lf 1679437)) (lf 62129454063665) (lf 1134999476013858856)) (node (node (lf 1071961176664260774) (lf 9371909859828724056118) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16644776136) (lf 393230) (lf 16644776136) (lf 16644776136)) (lf 9372063017957968232630) (lf 139646432993344))) (node (node (node (lf 13490004101) (lf 7527055302971760164908) (lf 13490004101) (lf 13490004101)) (node (lf 499755) (lf 139646433230932) (lf 499755) (lf 499755)) (node (lf 7986798631) (lf 127556503011396) (lf 7986798631) (lf 7986798631)) (lf 3440925)) (node (node (lf 303139) (lf 819750793988456494) (lf 303139) (lf 303139)) (node (lf 112713432342661) (lf 16845537300) (lf 112713432342661) (lf 112713432342661)) (lf 132507057873101) (lf 3514795)) (node (node (lf 828755251310133384) (lf 7896125296833490157620) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 990904631520952460) (lf 138005085618292) (lf 990904631520952460) (lf 990904631520952460)) (lf 68727597867123) (lf 95668450885678)) (node (node (lf 11216124835161333678120) (lf 1080976068271767616) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 1810525) (lf 101165136478230) (lf 1810525) (lf 1810525)) (lf 136905641238713) (lf 138549404860500))))) (node (node (node (node (node (lf 548875) (lf 138549404860512) (lf 548875) (lf 548875)) (node (lf 12148170899) (lf 6443139136) (lf 12148170899) (lf 12148170899)) (node (lf 6241820749) (lf 91270471270436) (lf 6241820749) (lf 6241820749)) (lf 1121531563521802424)) (node (node (lf 111062084059275) (lf 9297942734051098345516) (lf 111062084059275) (lf 111062084059275)) (node (lf 11585104751533025017898) (lf 1080981565830070358) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 15638257831) (lf 130856380121168) (lf 15638257831) (lf 15638257831)) (lf 3195173)) (node (node (lf 1368227) (lf 819750796135940142) (lf 1368227) (lf 1368227)) (node (lf 1026930679425286276) (lf 16845668388) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 139104396091621) (lf 3309923)) (node (node (lf 1400875) (lf 963869282075836468) (lf 1400875) (lf 1400875)) (node (lf 15973564614) (lf 1130534363923857512) (lf 15973564614) (lf 15973564614)) (lf 66528305913909) (lf 1080959579020197934))) (node (node (node (lf 2483101701) (lf 7527082322370501181480) (lf 2483101701) (lf 2483101701)) (node (lf 134702859493557) (lf 1144046255204073536) (lf 134702859493557) (lf 134702859493557)) (node (lf 193520556802128) (lf 101166210482214) (lf 193520556802128) (lf 193520556802128)) (lf 1139548161054703836)) (node (node (lf 148437156880394) (lf 918828887084367916) (lf 148437156880394) (lf 148437156880394)) (node (lf 8389140541) (lf 1130494775062216712) (lf 8389140541) (lf 8389140541)) (lf 108807456308923179341512744) (lf 3391797)) (node (node (lf 8412526040113757855906) (lf 9371846805035894243374) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 57729259986953) (lf 16844980272) (lf 57729259986953) (lf 57729259986953)) (lf 69826438324271) (lf 3424633)) (node (node (lf 59926403915789) (lf 9372080995515052818484) (lf 59926403915789) (lf 59926403915789)) (node (lf 1089988771729391762) (lf 9127198728) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 66528440377431) (lf 1144013272338382900))) (node (node (node (lf 13221666949) (lf 7527172394363048755240) (lf 13221666949) (lf 13221666949)) (node (lf 65424633159703) (lf 963882476215369804) (lf 65424633159703) (lf 65424633159703)) (node (lf 7852597349) (lf 1507376) (lf 7852597349) (lf 7852597349)) (lf 3187075)) (node (node (lf 5704687637) (lf 9298077842039919706156) (lf 5704687637) (lf 5704687637)) (node (lf 8523341879) (lf 138001058463756) (lf 8523341879) (lf 8523341879)) (lf 132506789159081) (lf 3178821)) (node (node (lf 100617059360903) (lf 9298122879135705120814) (lf 100617059360903) (lf 100617059360903)) (node (lf 972888033719779464) (lf 138005219573878) (lf 972888033719779464) (lf 972888033719779464)) (lf 9372026984762366017710) (lf 3539327)) (node (node (lf 1433647) (lf 918834385984782390) (lf 1433647) (lf 1433647)) (node (lf 118211661586583) (lf 101164465389580) (lf 118211661586583) (lf 118211661586583)) (lf 140204444672183) (lf 6442975267))) (node (node (node (lf 13356032135) (lf 1134999473396285480) (lf 13356032135) (lf 13356032135)) (node (lf 9076653868811560468630) (lf 9298239989218691383372) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16443547813) (lf 16375513136) (lf 16443547813) (lf 16443547813)) (lf 3244301)) (node (node (lf 1543675913) (lf 9372026947921477763116) (lf 1543675913) (lf 1543675913)) (node (lf 614467) (lf 138004547862542) (lf 614467) (lf 614467)) (lf 1941613) (lf 3539285)) (node (node (lf 57727112224777) (lf 98961684168756) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535388872717) (lf 1130537660177088582) (lf 44535388872717) (lf 44535388872717)) (lf 132507124990184) (lf 94562295316515)) (node (node (lf 35737416622125) (lf 9372026953419035902006) (lf 35737416622125) (lf 35737416622125)) (node (lf 778323) (lf 655374) (lf 778323) (lf 778323)) (lf 66528440393833) (lf 112161125564492)))) (node (node (node (node (lf 1204357) (lf 1135039055815114819) (lf 1204357) (lf 1204357)) (node (lf 8929043885775664726162) (lf 139646433132608) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 761933) (lf 11006246948) (lf 761933) (lf 761933)) (lf 1024123)) (node (node (lf 5167489029) (lf 810742496564248620) (lf 5167489029) (lf 5167489029)) (node (lf 2056381) (lf 9150666042126304673878) (lf 2056381) (lf 2056381)) (node (lf 16577781959) (lf 15570108496) (lf 16577781959) (lf 16577781959)) (lf 3211559)) (node (node (lf 29140078370853) (lf 900815587818078254) (lf 29140078370853) (lf 29140078370853)) (node (lf 98531217821732469624815622) (lf 1130512369261789222) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 139104396091565) (lf 3228009)) (node (node (lf 11611234443) (lf 1135006070466052148) (lf 11611234443) (lf 11611234443)) (node (lf 15973564614) (lf 16846258284) (lf 15973564614) (lf 15973564614)) (lf 139104933028083) (lf 1144009973803499566))) (node (node (node (lf 4630618117) (lf 9371756729744811786280) (lf 4630618117) (lf 4630618117)) (node (lf 103915996881045) (lf 918844280784126024) (lf 103915996881045) (lf 103915996881045)) (node (lf 1925349) (lf 1044926379995037734) (lf 1925349) (lf 1925349)) (lf 9335178535360133824700)) (node (node (lf 3422724115) (lf 1080958476085624876) (lf 3422724115) (lf 3422724115)) (node (lf 499757) (lf 1130512367248523272) (lf 499757) (lf 499757)) (lf 136905372803303) (lf 3424567)) (node (node (lf 1368103) (lf 8855355985369596788782) (lf 1368103) (lf 1368103)) (node (lf 57729796874249) (lf 138004682096688) (lf 57729796874249) (lf 57729796874249)) (lf 140203907735783) (lf 3219847)) (node (node (lf 90673421238059478307651596) (lf 963870381587300406) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12544308438262509879316) (lf 972885280778911752) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 66528440279127) (lf 100066497658934))) (node (node (node (lf 1543577607) (lf 9150485872852442087464) (lf 1543577607) (lf 1543577607)) (node (lf 11437512780695877238806) (lf 1135019264605585484) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 7315693637) (lf 129749620490288) (lf 7315693637) (lf 7315693637)) (lf 3416479)) (node (node (lf 98966046916740) (lf 1080958476085788716) (lf 98966046916740) (lf 98966046916740)) (node (lf 17114325175) (lf 1130531059214909452) (lf 17114325175) (lf 17114325175)) (lf 8855486620552901755048) (lf 3162439)) (node (node (lf 8486285992611741450374) (lf 1135002771931267118) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7181279307) (lf 138001863278660) (lf 7181279307) (lf 7181279307)) (lf 62129856946225) (lf 92369916002344)) (node (node (lf 34637904994319) (lf 963870381587464246) (lf 34637904994319) (lf 34637904994319)) (node (lf 1108004270019068054) (lf 118756651696140) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 140204310421719) (lf 131948912074816))) (node (node (node (lf 4899020807) (lf 1080956277062631464) (lf 4899020807) (lf 4899020807)) (node (lf 136901614280873) (lf 117654187327572) (lf 136901614280873) (lf 136901614280873)) (node (lf 7449944167) (lf 135254427238518) (lf 7449944167) (lf 7449944167)) (lf 3293455)) (node (node (lf 156134677839884) (lf 810743594733699118) (lf 156134677839884) (lf 156134677839884)) (node (lf 1663171) (lf 81372115238932) (lf 1663171) (lf 1663171)) (lf 68727060930637) (lf 3391835)) (node (node (lf 128104447402149) (lf 1116991671687970868) (lf 128104447402149) (lf 128104447402149)) (node (lf 100344827939107644646129676) (lf 138004547862608) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 7852679219) (lf 963864889196724268)) (node (node (lf 62126769446959) (lf 1080973869248479296) (lf 62126769446959) (lf 62126769446959)) (node (lf 1810643) (lf 101165002260500) (lf 1810643) (lf 1810643)) (lf 206716307144808) (lf 117658683621460)))) (node (node (node (node (lf 1204359) (lf 774711501327269928) (lf 1204359) (lf 1204359)) (node (lf 64324987297813) (lf 1135024762163740736) (lf 64324987297813) (lf 64324987297813)) (node (lf 6510338135) (lf 127554355527716) (lf 6510338135) (lf 6510338135)) (lf 2089211)) (node (node (lf 13758472331) (lf 9371756731943835041836) (lf 13758472331) (lf 13758472331)) (node (lf 1466539) (lf 1117024657037197408) (lf 1466539) (lf 1466539)) (node (lf 1908841) (lf 15839461484) (lf 1908841) (lf 1908841)) (lf 3391789)) (node (node (lf 95119098552453) (lf 95663954591790) (lf 95119098552453) (lf 95119098552453)) (node (lf 14430036103) (lf 1130533259983028262) (lf 14430036103) (lf 14430036103)) (lf 130307497500845) (lf 3178861)) (node (node (lf 8633859947400709554314) (lf 9298122882434240004148) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1513271052884082760) (lf 16846340214) (lf 1513271052884082760) (lf 1513271052884082760)) (lf 139104933028021) (lf 918833290969448500))) (node (node (node (lf 9463472261) (lf 918826688061112360) (lf 9463472261) (lf 9463472261)) (node (lf 9002857885867424759972) (lf 1144024264971288648) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1990887) (lf 127554489745446) (lf 1990887) (lf 1990887)) (lf 14093884496544365527102)) (node (node (lf 14161207443) (lf 900814489917128748) (lf 14161207443) (lf 14161207443)) (node (lf 16980091061) (lf 1130533257969762312) (lf 16980091061) (lf 16980091061)) (lf 136904835915945) (lf 3522875)) (node (node (lf 88859811084653856798556166) (lf 95663954755630) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 110514274869385) (lf 138001864130628) (lf 110514274869385) (lf 110514274869385)) (lf 140203907735727) (lf 3441021)) (node (node (lf 130303739076749) (lf 1135007169977516086) (lf 130303739076749) (lf 130303739076749)) (node (lf 65426780905495) (lf 9127460872) (lf 65426780905495) (lf 65426780905495)) (lf 69826975162455) (lf 109962102112320))) (node (node (node (lf 2617434119) (lf 918826689403387944) (lf 2617434119) (lf 2617434119)) (node (lf 135802102669463) (lf 9150548943038434689100) (lf 135802102669463) (lf 135802102669463)) (node (lf 15906709733) (lf 130856380121136) (lf 15906709733) (lf 15906709733)) (lf 3547567)) (node (node (lf 3691175943) (lf 9150548925446248644652) (lf 3691175943) (lf 3691175943)) (node (lf 1441187619047702576) (lf 137999849668622) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 7449976939) (lf 3342663)) (node (node (lf 26940786663461) (lf 9372080992216517935150) (lf 26940786663461) (lf 26940786663461)) (node (lf 1925323) (lf 1130534361507938372) (lf 1925323) (lf 1925323)) (lf 62129722695761) (lf 1080956280485314600)) (node (node (lf 91277957943850287122169870) (lf 1144014369366638646) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16644776150) (lf 11140382734) (lf 16644776150) (lf 16644776150)) (lf 140204310192311) (lf 138546787147840))) (node (node (node (lf 11342520455) (lf 9150666016837537234984) (lf 11342520455) (lf 11342520455)) (node (lf 136351858458792) (lf 131948912312404) (lf 136351858458792) (lf 136351858458792)) (node (lf 7449927751) (lf 13153992772) (lf 7449927751) (lf 7449927751)) (lf 3522841)) (node (node (lf 1279072875734794252) (lf 810743596881182766) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 97926681079912863791333380) (lf 1130512368053829652) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 68726792233005) (lf 3440993)) (node (node (lf 128105521160357) (lf 900818887963639860) (lf 128105521160357) (lf 128105521160357)) (node (lf 121509793800333) (lf 2056272) (lf 121509793800333) (lf 121509793800333)) (lf 16577880243) (lf 1144008874291871788)) (node (node (lf 62126769446953) (lf 112155823800384) (lf 62126769446953) (lf 62126769446953)) (node (lf 2056403) (lf 12349243412) (lf 2056403) (lf 2056403)) (lf 136905775456441) (lf 131948912214083)))) (node (node (node (node (lf 1335443) (lf 7895990182247599030312) (lf 1335443) (lf 1335443)) (node (lf 101716973740197) (lf 138546787385408) (lf 101716973740197) (lf 101716973740197)) (node (lf 1585320401457348688) (lf 118758396264486) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 14020088513050675216444)) (node (node (lf 112711552835717) (lf 819749696624312364) (lf 112711552835717) (lf 112711552835717)) (node (lf 1548349) (lf 1144050653250650208) (lf 1548349) (lf 1548349)) (lf 62129453998121) (lf 3244337)) (node (node (lf 99517413499013) (lf 1144009971319963694) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729259987013) (lf 16845684774) (lf 57729259987013) (lf 57729259987013)) (lf 8855504637150434525356) (lf 3178869)) (node (node (lf 59926403964941) (lf 1135006070466150452) (lf 59926403964941) (lf 59926403964941)) (node (lf 5839167571) (lf 828753600028393480) (lf 5839167571) (lf 5839167571)) (lf 9298276040563618513076) (lf 98966986031156))) (node (node (node (lf 10000375941) (lf 1080956277062369320) (lf 10000375941) (lf 10000375941)) (node (lf 9002857885867424645268) (lf 1135017065582428232) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1990819) (lf 127555697705008) (lf 1990819) (lf 1990819)) (lf 140204511772862)) (node (node (lf 172037) (lf 7896125292435443646508) (lf 172037) (lf 172037)) (node (lf 4362592311) (lf 16845438984) (lf 4362592311) (lf 4362592311)) (lf 136904835899561) (lf 3440961)) (node (node (lf 96218610196615) (lf 1144009971320127534) (lf 96218610196615) (lf 96218610196615)) (node (lf 119310502109321) (lf 138004280049768) (lf 119310502109321) (lf 119310502109321)) (lf 16040943791) (lf 3383707)) (node (node (lf 1062944631225090188) (lf 9298059833138968330294) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12618104422856248573974) (lf 129751499767816) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 136905775538391) (lf 112155286855744))) (node (node (node (lf 11208302727) (lf 963862685006069800) (lf 11208302727) (lf 11208302727)) (node (lf 9076653869361651925158) (lf 1117004865827766348) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16443613413) (lf 15570108464) (lf 16443613413) (lf 16443613413)) (lf 3227913)) (node (node (lf 12282159239) (lf 1116987273641721900) (lf 12282159239) (lf 12282159239)) (node (lf 175926223028272) (lf 138001997414414) (lf 175926223028272) (lf 175926223028272)) (lf 15906726059) (lf 3244369)) (node (node (lf 57727649128487) (lf 819754093865517108) (lf 57727649128487) (lf 57727649128487)) (node (lf 44535388921925) (lf 16845930564) (lf 44535388921925) (lf 44535388921925)) (lf 13577312605488242360368) (lf 1144006675268616232)) (node (node (lf 130853629149350) (lf 1080963973644025910) (lf 130853629149350) (lf 130853629149350)) (node (lf 778333) (lf 12348686350) (lf 778333) (lf 778333)) (lf 9150697582724241866934) (lf 109956800512067))) (node (node (node (lf 13490266249) (lf 783720898799976492) (lf 13490266249) (lf 13490266249)) (node (lf 1007677) (lf 1117024657037197396) (lf 1007677) (lf 1007677)) (node (lf 6912794663) (lf 118760544010310) (lf 6912794663) (lf 6912794663)) (lf 3473693)) (node (node (lf 319523) (lf 7379517380278345973806) (lf 319523) (lf 319523)) (node (lf 125907840311429) (lf 1130494776001740822) (lf 125907840311429) (lf 125907840311429)) (lf 132507057873069) (lf 3539297)) (node (node (lf 1044936279962468516) (lf 918833286473154612) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1062962225558880396) (lf 138005219836022) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 66528306159701) (lf 900815593925050414)) (node (node (lf 1466419) (lf 1117004865827602496) (lf 1466419) (lf 1466419)) (node (lf 6510321749) (lf 10066722838) (lf 6510321749) (lf 6510321749)) (lf 136905641107641) (lf 138546787287107))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 139648916504672) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 16308936883) (lf 131948912214080) (lf 16308936883) (lf 16308936883)) (node (lf 8389369941) (lf 101166076002340) (lf 8389369941) (lf 8389369941)) (lf 9187586568371679461560)) (node (node (lf 1155085) (lf 9371729710346070769708) (lf 1155085) (lf 1155085)) (node (lf 1564861) (lf 1117010363385905238) (lf 1564861) (lf 1564861)) (node (lf 16577847527) (lf 1769552) (lf 16577847527) (lf 16577847527)) (lf 3227941)) (node (node (lf 1400995) (lf 8855256906177794457646) (lf 1400995) (lf 1400995)) (node (lf 1026932878448541828) (lf 137999849750566) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 132507057823949) (lf 3342691)) (node (node (lf 3154485291) (lf 98962489638964) (lf 3154485291) (lf 3154485291)) (node (lf 1654982) (lf 16846225512) (lf 1654982) (lf 1654982)) (lf 68727329169461) (lf 1116988376039227438))) (node (node (node (lf 4630585349) (lf 810740297540993064) (lf 4630585349) (lf 4630585349)) (node (lf 101716973625493) (lf 1135043453861691456) (lf 101716973625493) (lf 101716973625493)) (node (lf 843877) (lf 118759605190694) (lf 843877) (lf 843877)) (lf 1139548161054703804)) (node (node (lf 148437156880390) (lf 94563637657644) (lf 148437156880390) (lf 148437156880390)) (node (lf 4094074925) (lf 137997836484616) (lf 4094074925) (lf 4094074925)) (lf 108807751456828358694338600) (lf 3424565)) (node (node (lf 8412490009117514285188) (lf 918829987132964910) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 57729796874309) (lf 16846094384) (lf 57729796874309) (lf 57729796874309)) (lf 140203907735787) (lf 3449251)) (node (node (lf 90671650296583557193433100) (lf 900819985864589366) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 64327135043605) (lf 101164197216264) (lf 64327135043605) (lf 64327135043605)) (lf 66528440377399) (lf 100066497396790))) (node (node (node (lf 13221798021) (lf 7896107275837910876200) (lf 13221798021) (lf 13221798021)) (node (lf 11437260579116744491030) (lf 112156629172300) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 7047258181) (lf 13153894448) (lf 7047258181) (lf 7047258181)) (lf 3195139)) (node (node (lf 98966046916740) (lf 9371864818334892130348) (lf 98966046916740) (lf 98966046916740)) (node (lf 8523341871) (lf 1130511268005314572) (lf 8523341871) (lf 8523341871)) (lf 136904835670185) (lf 3195205)) (node (node (lf 127005875364007) (lf 9371909855430677545006) (lf 127005875364007) (lf 127005875364007)) (node (lf 1044945627757707400) (lf 1507451) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 1974385) (lf 774711505823563816)) (node (node (lf 26941189349415) (lf 8855355989767643299894) (lf 26941189349415) (lf 26941189349415)) (node (lf 135804116066455) (lf 118756651433996) (lf 135804116066455) (lf 135804116066455)) (lf 136905775440087) (lf 10939531328))) (node (node (node (lf 891803995751907463) (lf 963862685677174824) (lf 891803995751907463) (lf 891803995751907463)) (node (lf 101717107974313) (lf 9372026965513663807564) (lf 101717107974313) (lf 101717107974313)) (node (lf 15369543845) (lf 16509747248) (lf 15369543845) (lf 15369543845)) (lf 3162383)) (node (node (lf 18790662164) (lf 9372062976718496792620) (lf 18790662164) (lf 18790662164)) (node (lf 680003) (lf 138004682096654) (lf 680003) (lf 680003)) (lf 68727060930667) (lf 3359063)) (node (node (lf 57727649128457) (lf 963869282075672628) (lf 57727649128457) (lf 57727649128457)) (node (lf 59928820162573) (lf 13288562758) (lf 59928820162573) (lf 59928820162573)) (lf 16175186156) (lf 94568939257900)) (node (node (lf 62125695688749) (lf 918844280247222336) (lf 62125695688749) (lf 62125695688749)) (node (lf 778315) (lf 1769486) (lf 778315) (lf 778315)) (lf 206716307161204) (lf 112163273048140)))) (node (node (node (node (lf 1335429) (lf 1135043456478969976) (lf 1335429) (lf 1335429)) (node (lf 1482805) (lf 117654187327552) (lf 1482805) (lf 1482805)) (node (lf 1024093) (lf 12349374500) (lf 1024093) (lf 1024093)) (lf 1040507)) (node (node (lf 5167751181) (lf 810742497369554988) (lf 5167751181) (lf 5167751181)) (node (lf 1564851) (lf 9298239994716249522262) (lf 1564851) (lf 1564851)) (node (lf 16577781927) (lf 1071986461069115472) (lf 16577781927) (lf 16577781927)) (lf 3227943)) (node (node (lf 88255274378863047984037892) (lf 918829986595995694) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14430052551) (lf 137999850012710) (lf 14430052551) (lf 14430052551)) (lf 132507057627309) (lf 3309929)) (node (node (lf 15772000427) (lf 1144013269855010868) (lf 15772000427) (lf 15772000427)) (node (lf 53331750395977) (lf 1130538762373087342) (lf 53331750395977) (lf 53331750395977)) (lf 136905641320629) (lf 819754099167117364))) (node (node (node (lf 2483200005) (lf 819747495453573160) (lf 2483200005) (lf 2483200005)) (node (lf 134702859460773) (lf 8855355999663247949896) (lf 134702859460773) (lf 134702859460773)) (node (lf 1990885) (lf 11140726822) (lf 1990885) (lf 1990885)) (lf 14093884496544902529118)) (node (node (lf 10134659219) (lf 1116987273641459756) (lf 10134659219) (lf 10134659219)) (node (lf 8389107757) (lf 137997836746760) (lf 8389107757) (lf 8389107757)) (lf 132506789404873) (lf 3359035)) (node (node (lf 30239724216359) (lf 9298077843139431333934) (lf 30239724216359) (lf 30239724216359)) (node (lf 12101532530700077023300) (lf 138005084799024) (lf 12101532530700077023300) (lf 12101532530700077023300)) (lf 16175194343) (lf 3375485)) (node (node (lf 90673421238057828838834188) (lf 100062001102902) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 12544308434414017740820) (lf 107761266884616) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 66528440148023) (lf 1116992774085738550))) (node (node (node (lf 2617319431) (lf 9298059825442386935848) (lf 2617319431) (lf 2617319431)) (node (lf 11437512784544503480342) (lf 1144026463994544204) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 7852564549) (lf 130849266335792) (lf 7852564549) (lf 7852564549)) (lf 3449251)) (node (node (lf 12080816260) (lf 1144008871808499756) (lf 12080816260) (lf 12080816260)) (node (lf 1564847) (lf 1130534357749841932) (lf 1564847) (lf 1564847)) (lf 9150634525732254580904) (lf 3211591)) (node (node (lf 8486322021408760414342) (lf 1144009971320225838) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1679563) (lf 138003206406212) (lf 1679563) (lf 1679563)) (lf 62129856913489) (lf 900812295390167080)) (node (node (lf 61026184060943) (lf 100062001266742) (lf 61026184060943) (lf 61026184060943)) (node (lf 1108003719927611542) (lf 14496661516) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 140204310421687) (lf 136350381572160))) (node (node (node (lf 4899020805) (lf 1116985074618466344) (lf 4899020805) (lf 4899020805)) (node (lf 101717040857256) (lf 1080981565829988436) (lf 101717040857256) (lf 101717040857256)) (node (lf 7986815079) (lf 1769656) (lf 7986815079) (lf 7986815079)) (lf 3375385)) (node (node (lf 156136825323532) (lf 7527082325669036064814) (lf 156136825323532) (lf 156136825323532)) (node (lf 1728707) (lf 101165002874900) (lf 1728707) (lf 1728707)) (lf 68727060930605) (lf 3318163)) (node (node (lf 101716168335497) (lf 1135006070465888308) (lf 101716168335497) (lf 101716168335497)) (node (lf 130305886871749) (lf 138004682096720) (lf 130305886871749) (lf 130305886871749)) (lf 16577896691) (lf 94568939520044)) (node (node (lf 35737416605737) (lf 1117002666804314176) (lf 35737416605737) (lf 35737416605737)) (node (lf 1810635) (lf 9932505108) (lf 1810635) (lf 1810635)) (lf 136905775554793) (lf 117653516222531)))) (node (node (node (node (lf 1335431) (lf 783718698434543656) (lf 1335431) (lf 1335431)) (node (lf 11363464594523139899412) (lf 1144031961552699456) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 8523620447) (lf 101166210220070) (lf 8523620447) (lf 8523620447)) (lf 2056435)) (node (node (lf 11610988677) (lf 819749694476828716) (lf 11610988677) (lf 11610988677)) (node (lf 2056371) (lf 1135039055815114848) (lf 2056371) (lf 2056371)) (node (lf 66527500754985) (lf 16510550134) (lf 66527500754985) (lf 66527500754985)) (lf 3457325)) (node (node (lf 125905692598437) (lf 1080959575597252654) (lf 125905692598437) (lf 125905692598437)) (node (lf 8486466154191170060422) (lf 1130534359494672422) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 139104127393965) (lf 3285391)) (node (node (lf 1417261) (lf 9371909858729212428340) (lf 1417261) (lf 1417261)) (node (lf 1513271053890756680) (lf 81372987424776) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 136905641205941) (lf 98966985932852))) (node (node (node (lf 10000343173) (lf 92364614402088) (lf 10000343173) (lf 10000343173)) (node (lf 9002857885867424759956) (lf 963880277863219272) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1892515) (lf 130853024677926) (lf 1892515) (lf 1892515)) (lf 115457101795695841518534718)) (node (node (lf 945853788350218387) (lf 9298059827641410191404) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 16980091053) (lf 1130534357481406472) (lf 16980091053) (lf 16980091053)) (lf 128108608430249) (lf 3350935)) (node (node (lf 88859811120682653817520134) (lf 1080959575597416494) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 128107668906183) (lf 138001998348358) (lf 128107668906183) (lf 128107668906183)) (lf 16175194287) (lf 3506557)) (node (node (lf 130304812884109) (lf 1144014369366474806) (lf 130304812884109) (lf 130304812884109)) (node (lf 12618104422856248672326) (lf 1044953869933412360) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 69826975031351) (lf 109955995164736))) (node (node (node (lf 4764917767) (lf 8855355982071061905448) (lf 4764917767) (lf 4764917767)) (node (lf 100617327796375) (lf 9298122895628379537484) (lf 100617327796375) (lf 100617327796375)) (node (lf 16443580645) (lf 1769520) (lf 16443580645) (lf 16443580645)) (lf 3383707)) (node (node (lf 5838921751) (lf 9298122878036193493036) (lf 5838921751) (lf 5838921751)) (node (lf 1441187619047702576) (lf 16844718094) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 109412288176133265261412394) (lf 3424585)) (node (node (lf 22542605918217) (lf 819754092523339828) (lf 22542605918217) (lf 22542605918217)) (node (lf 1663115) (lf 1130537660042870852) (lf 1663115) (lf 1663115)) (lf 62129722695729) (lf 1080971124227833896)) (node (node (lf 131403384971431) (lf 963870382258569270) (lf 131403384971431) (lf 131403384971431)) (node (lf 136354006221000) (lf 12348424206) (lf 136354006221000) (lf 136354006221000)) (lf 9372063017957968363734) (lf 139646432968739))) (node (node (node (lf 13490004103) (lf 6715398563727063498796) (lf 13490004103) (lf 13490004103)) (node (lf 516157) (lf 136347495694420) (lf 516157) (lf 516157)) (node (lf 7449927719) (lf 1044953873959944260) (lf 7449927719) (lf 7449927719)) (lf 3375389)) (node (node (lf 1564823) (lf 8855247898978539700270) (lf 1564823) (lf 1564823)) (node (lf 97926681115941660810297348) (lf 1062930884175167508) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 110016382146554406048989228) (lf 3473761)) (node (node (lf 128104447385737) (lf 9298059832039456702516) (lf 128104447385737) (lf 128104447385737)) (node (lf 130305886822541) (lf 138004280311912) (lf 130305886822541) (lf 130305886822541)) (lf 9224480056519836713138) (lf 810743601377476654)) (node (node (lf 11215908654132681343016) (lf 963882476215304256) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 2056395) (lf 9932767252) (lf 2056395) (lf 2056395)) (lf 136905775325369) (lf 136350381572180)))) (node (node (node (node (lf 7158066364012550996100) (lf 783718700582027304) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 99517816152213) (lf 139646433230912) (lf 99517816152213) (lf 99517816152213)) (node (lf 193520556818524) (lf 1044926379994775590) (lf 193520556818524) (lf 193520556818524)) (lf 14020088513050138345532)) (node (node (lf 918828891447050372) (lf 8855256905078282829868) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 4362575925) (lf 1144052852273938528) (lf 4362575925) (lf 4362575925)) (lf 66527500509225) (lf 3277107)) (node (node (lf 125906229502117) (lf 7527172397661583638574) (lf 125906229502117) (lf 125906229502117)) (node (lf 40136939708425) (lf 16845832240) (lf 40136939708425) (lf 40136939708425)) (lf 9298226494919463764140) (lf 3228021)) (node (node (lf 26941055082509) (lf 1144013269855109172) (lf 26941055082509) (lf 26941055082509)) (node (lf 7718232147) (lf 91268592222216) (lf 7718232147) (lf 7718232147)) (lf 1117027414004498612) (lf 1080962877555081268))) (node (node (node (lf 11074117765) (lf 1116985074618204200) (lf 11074117765) (lf 11074117765)) (node (lf 1499191) (lf 1144024264971386952) (lf 1499191) (lf 1499191)) (node (lf 8929278100447367282850) (lf 129754720993328) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 140204511707326)) (node (node (lf 434197) (lf 918828888426643500) (lf 434197) (lf 434197)) (node (lf 4362592303) (lf 1130484879725854732) (lf 4362592303) (lf 4362592303)) (lf 128108474212521) (lf 3506497)) (node (node (lf 127005338443943) (lf 963865984212058158) (lf 127005338443943) (lf 127005338443943)) (node (lf 128106595131529) (lf 138004548485228) (lf 128106595131529) (lf 128106595131529)) (lf 17114718439) (lf 3408255)) (node (node (lf 1062952877763674252) (lf 9371846809433940754486) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 135804250415303) (lf 135249057988616) (lf 135804250415303) (lf 135804250415303)) (lf 136905775538359) (lf 10939433024))) (node (node (node (lf 13355786375) (lf 92365419872296) (lf 13355786375) (lf 13355786375)) (node (lf 9076653869361651925142) (lf 1135019264605683788) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15906676933) (lf 1071986461069115440) (lf 15906676933) (lf 15906676933)) (lf 3260681)) (node (node (lf 14429642887) (lf 1135001672419639340) (lf 14429642887) (lf 14429642887)) (node (lf 175926223011888) (lf 16844980238) (lf 175926223011888) (lf 175926223011888)) (lf 16040943819) (lf 3391829)) (node (node (lf 57727112241161) (lf 819754094670823476) (lf 57727112241161) (lf 57727112241161)) (node (lf 42336231399437) (lf 138001997496390) (lf 42336231399437) (lf 42336231399437)) (lf 132507192107241) (lf 783720904101576748)) (node (node (lf 130854635823274) (lf 1116992771199860790) (lf 130854635823274) (lf 130854635823274)) (node (lf 761939) (lf 14497021966) (lf 761939) (lf 761939)) (lf 9372063017957162926262) (lf 1117002669690388552))) (node (node (node (lf 900812293645844612) (lf 7895990184446622285868) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 516147) (lf 1144046255204073556) (lf 516147) (lf 516147)) (node (lf 16040927463) (lf 1044953874094161990) (lf 16040927463) (lf 16040927463)) (lf 3490077)) (node (node (lf 352291) (lf 7527091332868290822190) (lf 352291) (lf 352291)) (node (lf 1026932878649893058) (lf 1130511268676403222) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 139104127639757) (lf 3162467)) (node (node (lf 1044928033423917192) (lf 8855355988668131672116) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1062970472097464460) (lf 1769595) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 68727597867109) (lf 918829992434565166)) (node (node (lf 3691421747) (lf 1135019264605519936) (lf 3691421747) (lf 3691421747)) (node (lf 6510321741) (lf 101165136740374) (lf 6510321741) (lf 6510321741)) (lf 136904835801273) (lf 139648916504660))))) (node (node (node (node (node (lf 1106053) (lf 1117024657037197379) (lf 1106053) (lf 1106053)) (node (lf 12282388627) (lf 136347495596096) (lf 12282388627) (lf 12282388627)) (node (lf 761941) (lf 118758262046756) (lf 761941) (lf 761941)) (lf 1121531562716496056)) (node (node (lf 3020005387) (lf 810742495222071340) (lf 3020005387) (lf 3020005387)) (node (lf 1548467) (lf 1135024762163822678) (lf 1548467) (lf 1548467)) (node (lf 16040911047) (lf 1062977062656868432) (lf 16040911047) (lf 16040911047)) (lf 3309861)) (node (node (lf 1466531) (lf 9297978763947629002798) (lf 1466531) (lf 1466531)) (node (lf 1630279) (lf 138001058676774) (lf 1630279) (lf 1630279)) (lf 132507057823917) (lf 3178857)) (node (node (lf 3154468875) (lf 1080962874132299828) (lf 3154468875) (lf 3154468875)) (node (lf 1949898) (lf 1130534364192292972) (lf 1949898) (lf 1949898)) (lf 112434528969722038816768052) (lf 1135002774548742190))) (node (node (node (lf 1409392645) (lf 810740298346299432) (lf 1409392645) (lf 1409392645)) (node (lf 134702591025317) (lf 1144050653250650176) (lf 134702591025317) (lf 134702591025317)) (node (lf 106994141370981130044981282) (lf 1044936279760633894) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 1139548161054572732)) (node (node (lf 1155209) (lf 963864884029161516) (lf 1155209) (lf 1155209)) (node (lf 499765) (lf 138001058430984) (lf 499765) (lf 499765)) (lf 108807751488355205487591464) (lf 3506485)) (node (node (lf 8412526037914533249156) (lf 7896125293534955274286) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 44535120437257) (lf 138004279394352) (lf 44535120437257) (lf 44535120437257)) (lf 16175194347) (lf 3539321)) (node (node (lf 90673421238059478307651620) (lf 918834384642506806) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12544308438262509879364) (lf 1044936277747367944) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 69827109511255) (lf 100066497560630))) (node (node (node (lf 1105927) (lf 900812290893873192) (lf 1105927) (lf 1105927)) (node (lf 11437512784544503578662) (lf 1080976068271833164) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 7047258149) (lf 14496170032) (lf 7047258149) (lf 7047258149)) (lf 3219847)) (node (node (lf 10000416900) (lf 963864884029325356) (lf 10000416900) (lf 10000416900)) (node (lf 12819292335) (lf 137998105182220) (lf 12819292335) (lf 12819292335)) (lf 9150666052579048063176) (lf 3227973)) (node (node (lf 6715398561535624495238) (lf 1080959575597514798) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1044953874296258696) (lf 2056376) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 62129856946281) (lf 783718705078321192)) (node (node (lf 26941189316623) (lf 9298077847537477845046) (lf 26941189316623) (lf 26941189316623)) (node (lf 1108004270019068102) (lf 9395634188) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 136905775440055) (lf 6442999872))) (node (node (node (lf 1122313) (lf 8855401018067335692328) (lf 1122313) (lf 1122313)) (node (lf 136901614297269) (lf 9372062994310682837068) (lf 136901614297269) (lf 136901614297269)) (node (lf 9003074085041038983332) (lf 13289062470) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3211535)) (node (node (lf 18790662152) (lf 9372080991117006307372) (lf 18790662152) (lf 18790662152)) (node (lf 1614019) (lf 138005219033102) (lf 1614019) (lf 1614019)) (lf 68726792478797) (lf 3490135)) (node (node (lf 101716168335525) (lf 98962489475124) (lf 101716168335525) (lf 101716168335525)) (node (lf 59928551661581) (lf 16845946950) (lf 59928551661581) (lf 59928551661581)) (lf 16175186152) (lf 900814494413422636)) (node (node (lf 35737416622121) (lf 109956800512064) (lf 35737416622121) (lf 35737416622121)) (node (lf 680011) (lf 15972810766) (lf 680011) (lf 680011)) (lf 1693419988264583272) (lf 1080976071694614604)))) (node (node (node (node (lf 1597573) (lf 1144052854756982908) (lf 1597573) (lf 1597573)) (node (lf 29140480991253) (lf 1080981565829988416) (lf 29140480991253) (lf 29140480991253)) (node (lf 16980353229) (lf 11006509092) (lf 16980353229) (lf 16980353229)) (lf 1007723)) (node (node (lf 9887797121270128132100) (lf 8855247897879028072492) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1564843) (lf 9372026971011221946454) (lf 1564843) (lf 1564843)) (node (lf 15503777959) (lf 15838576720) (lf 15503777959) (lf 15503777959)) (lf 3309863)) (node (node (lf 88255274414891845003001860) (lf 95663149285422) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 118210990497927) (lf 138003206160422) (lf 118210990497927) (lf 118210990497927)) (lf 139104127590605) (lf 3342697)) (node (node (lf 11745452171) (lf 963869282746941492) (lf 11745452171) (lf 11745452171)) (node (lf 62128917192781) (lf 16846274670) (lf 62128917192781) (lf 62128917192781)) (lf 139104664576181) (lf 98966985769012))) (node (node (node (lf 4630683653) (lf 819747497601056808) (lf 4630683653) (lf 4630683653)) (node (lf 134702322458773) (lf 109957605916744) (lf 134702322458773) (lf 134702322458773)) (node (lf 1876131) (lf 1071975469710950438) (lf 1876131) (lf 1876131)) (lf 14093884496544902529086)) (node (node (lf 14161191059) (lf 1135001672419377196) (lf 14161191059) (lf 14161191059)) (node (lf 1024061) (lf 138003205914632) (lf 1024061) (lf 1024061)) (lf 132506789404841) (lf 3391803)) (node (node (lf 30239724199943) (lf 9371864819434403758126) (lf 30239724199943) (lf 30239724199943)) (node (lf 119310502125765) (lf 138005219033136) (lf 119310502125765) (lf 119310502125765)) (lf 132507192058031) (lf 3391869)) (node (node (lf 90673421238059478307602444) (lf 1080963973643763766) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 12544308438262509764628) (lf 972886380290555912) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 69826975260759) (lf 1135007172595253302))) (node (node (node (lf 4764803079) (lf 9371846801737359360040) (lf 4764803079) (lf 4764803079)) (node (lf 101717107859607) (lf 963882476886474828) (lf 101717107859607) (lf 101717107859607)) (node (lf 7852564517) (lf 655408) (lf 7852564517) (lf 7852564517)) (lf 3482023)) (node (node (lf 1237015) (lf 963864884700430380) (lf 1237015) (lf 1237015)) (node (lf 17114325167) (lf 1130537656284774412) (lf 17114325167) (lf 17114325167)) (lf 9150666052579047833768) (lf 3227975)) (node (node (lf 8486322024707295297670) (lf 9372026949020989390894) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15772262603) (lf 1130531062973005892) (lf 15772262603) (lf 15772262603)) (lf 62129856913457) (lf 918826693899681832)) (node (node (lf 61026049777679) (lf 1080963973643927606) (lf 61026049777679) (lf 61026049777679)) (node (lf 136903762043081) (lf 101165002031118) (lf 136903762043081) (lf 136903762043081)) (lf 140204310323415) (lf 136347495456832))) (node (node (node (lf 4899282953) (lf 1134999473396383784) (lf 4899282953) (lf 4899282953)) (node (lf 136351858475188) (lf 1135024762163740756) (lf 136351858475188) (lf 136351858475188)) (node (lf 7047274567) (lf 972886384317087812) (lf 7047274567) (lf 7047274567)) (lf 3408153)) (node (node (lf 156136825651220) (lf 810743596075876398) (lf 156136825651220) (lf 156136825651220)) (node (lf 1613893) (lf 138001058529300) (lf 1613893) (lf 1613893)) (lf 62129722466349) (lf 3375457)) (node (node (lf 128105521160359) (lf 1144013269854847028) (lf 128105521160359) (lf 128105521160359)) (node (lf 112713566560397) (lf 138005084799056) (lf 112713566560397) (lf 112713566560397)) (lf 16443662547) (lf 1080958479508570156)) (node (node (lf 62125695672361) (lf 1135017065582231616) (lf 62125695672361) (lf 62125695672361)) (node (lf 2056413) (lf 101165002522644) (lf 2056413) (lf 2056413)) (lf 136905775554745) (lf 10939531348)))) (node (node (node (node (lf 1204363) (lf 7527055300772736909352) (lf 1204363) (lf 1204363)) (node (lf 11363716799950764785684) (lf 131948912312384) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 8523604055) (lf 882796790993518630) (lf 8523604055) (lf 8523604055)) (lf 2056427)) (node (node (lf 13758472325) (lf 7527091331768779194412) (lf 13758472325) (lf 13758472325)) (node (lf 2056363) (lf 1144046255204073568) (lf 2056363) (lf 2056363)) (node (lf 66528037642313) (lf 8781713156148537688168) (lf 66528037642313) (lf 66528037642313)) (lf 3359023)) (node (node (lf 99517145063557) (lf 1116988373153087534) (lf 99517145063557) (lf 99517145063557)) (node (lf 1646665) (lf 1130537658029604902) (lf 1646665) (lf 1646665)) (lf 9298240007368016167116) (lf 3457393)) (node (node (lf 26941055131685) (lf 1080962874132398132) (lf 26941055131685) (lf 26941055131685)) (node (lf 12396716473473078755400) (lf 738665108900970504) (lf 12396716473473078755400) (lf 12396716473473078755400)) (lf 139104664461493) (lf 98961684193332))) (node (node (node (lf 11074084997) (lf 963862685005905960) (lf 11074084997) (lf 11074084997)) (node (lf 9002839869819446395028) (lf 1080973869248675912) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1990891) (lf 12348686384) (lf 1990891) (lf 1990891)) (lf 140204511772910)) (node (node (lf 1220629) (lf 9371846803936382615596) (lf 1220629) (lf 1220629)) (node (lf 138551150149804) (lf 1130537656016338952) (lf 138551150149804) (lf 138551150149804)) (lf 136905372803301) (lf 3375425)) (node (node (lf 88859811120685952352403462) (lf 1116988373153251374) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 119310502125705) (lf 16845832272) (lf 119310502125705) (lf 119310502125705)) (lf 17114718443) (lf 3539325)) (node (node (lf 846771849111306380) (lf 900819987475267638) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 12617996332616565440534) (lf 14496628744) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 65427854778423) (lf 112155286831139))) (node (node (node (lf 4765048839) (lf 9298077839840896450600) (lf 4765048839) (lf 4765048839)) (node (lf 135801968320663) (lf 9371909871923351961676) (lf 135801968320663) (lf 135801968320663)) (node (lf 15638241477) (lf 1062977062656868400) (lf 15638241477) (lf 15638241477)) (lf 3178761)) (node (node (lf 12282159251) (lf 9371909854331165917228) (lf 12282159251) (lf 12282159251)) (node (lf 175926223028284) (lf 16845832206) (lf 175926223028284) (lf 175926223028284)) (lf 16040960235) (lf 3457357)) (node (node (lf 57727112241189) (lf 7379517383576880857140) (lf 57727112241189) (lf 57727112241189)) (node (lf 15772246155) (lf 1130538759554515012) (lf 15772246155) (lf 15772246155)) (lf 62129722499121) (lf 1116999921246863400)) (node (node (lf 104465350082726) (lf 8855401025763917086774) (lf 104465350082726) (lf 104465350082726)) (node (lf 136354006221000) (lf 14495907854) (lf 136354006221000) (lf 136354006221000)) (lf 9372063017957968363702) (lf 139648916504640))) (node (node (node (lf 11342520453) (lf 783720897457799212) (lf 11342520453) (lf 11342520453)) (node (lf 499763) (lf 138546787385428) (lf 499763) (lf 499763)) (node (lf 7986798663) (lf 14497120324) (lf 7986798663) (lf 7986798663)) (lf 3391773)) (node (node (lf 1556630) (lf 9371756733043346669614) (lf 1556630) (lf 1556630)) (node (lf 125907840344261) (lf 1130533258775068692) (lf 125907840344261) (lf 125907840344261)) (lf 139104396091627) (lf 3490145)) (node (node (lf 128105521160329) (lf 918833285667848244) (lf 128105521160329) (lf 128105521160329)) (node (lf 1062970472097464516) (lf 138004548747372) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 2007157) (lf 819750800632234030)) (node (node (lf 11216124826914795126824) (lf 112156629106752) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 137453719142602) (lf 14496727060) (lf 137453719142602) (lf 137453719142602)) (lf 136905641238745) (lf 136347495596099)))) (node (node (node (node (lf 872488965) (lf 9371729708147047514152) (lf 872488965) (lf 872488965)) (node (lf 134702322573477) (lf 1117024657037197376) (lf 134702322573477) (lf 134702322573477)) (node (lf 1585320401457348688) (lf 1062940778772693030) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 114852565098911132447113276)) (node (node (lf 148435076464646) (lf 9371765739143089799212) (lf 148435076464646) (lf 148435076464646)) (node (lf 4362575917) (lf 9298276037806919712880) (lf 4362575917) (lf 4362575917)) (lf 108807751488355205487820872) (lf 3326259)) (node (node (lf 125906229436549) (lf 900815589428756526) (lf 125906229436549) (lf 125906229436549)) (node (lf 57729796874311) (lf 138001863180336) (lf 57729796874311) (lf 57729796874311)) (lf 1957999) (lf 3277173)) (node (node (lf 59926672416805) (lf 9298239976024551850036) (lf 59926672416805) (lf 59926672416805)) (node (lf 16309215443) (lf 101164196954120) (lf 16309215443) (lf 16309215443)) (lf 1135041812513980596) (lf 1116991674574110772))) (node (node (node (lf 13221601413) (lf 1134999473396121640) (lf 13221601413) (lf 13221601413)) (node (lf 65424633258023) (lf 9298239987019668127816) (lf 65424633258023) (lf 65424633258023)) (node (lf 1876069) (lf 130854232637488) (lf 1876069) (lf 1876069)) (lf 1148555360443678910)) (node (node (lf 696341) (lf 8855355984270085161004) (lf 696341) (lf 696341)) (node (lf 8523358271) (lf 1130494775330652172) (lf 8523358271) (lf 8523358271)) (lf 136905372803273) (lf 3522881)) (node (node (lf 100616656707719) (lf 8855401021365870575662) (lf 100616656707719) (lf 100616656707719)) (node (lf 128107668906121) (lf 138004682702958) (lf 128107668906121) (lf 128107668906121)) (lf 16040911023) (lf 3441023)) (node (node (lf 8707709974640019669132) (lf 918834385179476022) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 119311441649815) (lf 972867688861040652) (lf 119311441649815) (lf 119311441649815)) (lf 140204444672231) (lf 5637693504))) (node (node (node (lf 11208417415) (lf 1080956277062533160) (lf 11208417415) (lf 11208417415)) (node (lf 9076626847213796245654) (lf 1144026463994642508) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15906676901) (lf 15838576688) (lf 15906676901) (lf 15906676901)) (lf 3293449)) (node (node (lf 14429905047) (lf 1144008871808598060) (lf 14429905047) (lf 14429905047)) (node (lf 565315) (lf 16846094350) (lf 565315) (lf 565315)) (lf 16040943787) (lf 3424597)) (node (node (lf 26940786647049) (lf 900818886352961588) (lf 26940786647049) (lf 26940786647049)) (node (lf 59928551710733) (lf 1130531063107223622) (lf 59928551710733) (lf 59928551710733)) (lf 132507124990184) (lf 810742501865848876)) (node (node (lf 130854635823270) (lf 1135007169977778230) (lf 130854635823270) (lf 130854635823270)) (node (lf 761931) (lf 1507342) (lf 761931) (lf 761931)) (lf 9372058511608756486326) (lf 1144024267454660680))) (node (node (node (lf 1006739467) (lf 783720899605282860) (lf 1006739467) (lf 1006739467)) (node (lf 1007679) (lf 1135043453861691476) (lf 1007679) (lf 1007679)) (node (lf 16577798375) (lf 14497136710) (lf 16577798375) (lf 16577798375)) (lf 3522845)) (node (node (lf 417827) (lf 819750795330633774) (lf 417827) (lf 417827)) (node (lf 918844288368394372) (lf 16845553686) (lf 918844288368394372) (lf 918844288368394372)) (lf 139104127639725) (lf 3195235)) (node (node (lf 1044936279962468488) (lf 9298077846437966217268) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1062970472097415308) (lf 2056408) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 68727597867093) (lf 963865988708352046)) (node (node (lf 92487031301390908245950482) (lf 1144026463994478656) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8389402717) (lf 12349259798) (lf 8389402717) (lf 8389402717)) (lf 1121531563521933528) (lf 139646433132611))))))
set_option maxRecDepth 524288 in
private def p22476 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18921d1c6110c450c5617483148417041c10542ed85da0e8a090c101024118ae308862a8dfb0abc37e430185ce0c0217ec2e705f933b602f8cec9b0b122c6cf4d0780be341a68fc2cb1a3d34863098d2099c3018c6704cf385ce33ca65fc40f197d34fe149828f04b507060b68cd6837706ec14481c09a7b0fb41c34cf98a6a158a655c15b1a7d098619b82e9077a0982365c4d70a2d04d6237813519f2356a1b9c45d06e51a461638caa8cfb19f414186f90d611a2635a8690826b03ec17086890d9604d46c2830a9a0b056c07d8d05039234f26d8c34d06f934fe07d81c90a9e34fa69dcd3b09450cee01c833b1ad535c62378d7099db040c12b8cec9aef35dc2514daf87e20f326d6c2510bea09c26c4c1031b111b7639886dc9b5732e4169456f8ade0fdc05983a285eb0b7c17a4da98bf60f526d3c0fb026935ce2378d72829f017c0818257029d3696237830899af040c66b4d7581f635d266bc24f19ad35e62378d789b1312346c4470f8cc21c3c2514da38e1e19826d0c5411a1108ee030823a9b3f0ba403083c50629343620a8d0c8ccb1ca43324d359a6a07da6cec03500f91ab639d86ad0505366e15882389b3315b42ea4d9788a6135c2ae851a9b2b040c66b430385ce0c0a6c5c47f099134d669a8688867b0cf46c54d9387e20f1a1b9c2e7007e0dca6c8c25304e113d61a6838689a7134c27a4d8f88ae132211dc48105d20cd411d4d8d85c2090c23b8d811afb35f4368437386ea0c021b7c37306de0fda6b8cd710d211cae2dc843c8dff1cac37f8426829b040c0a64d8b88ae13326bfc4571afd3626128814c9b0f0b7c01282f49b0b0ec411e80e09aff0b9c6bf4d8388f634da6a1c19105311b166a186c49aff010c6bf4d8181f611ec09a4d078906341a6bfc3390605004e0038013018d35f6376868e9af710dc2a14d79861235de69387069aeb07240994d738cc235c635a86d3061135be2eb8539087934be17483331a5d35b61ec830d07a534c62308d3080a7090c029447788ee0ecc185465f8dda197a6b5c05900f90986245805d0629097e12f828d04c117de22a85f7099935a622a85f90999014e07d80529acf00dc02e807c8d1b1a34334c7210cd108ee1df831480a711c40298134846f08ec14382369acb0c341e34cd780c6335a6b1c5310c6d338e1678ce29ac30fbc165863a9abf170c6804d5d869a0e1234ac7190d29356e23784a49ab306140e94d5788ca04a2626c4610b35312e1638258885710a421585428e1f1ad438745dd815a032a2ecc5d9086617722a3cc4b189a151c624414f891a053a359c2830d821aca6aac2490e7e1aae39286aa9aa7169c4f04d5185ce11941824d4f820a062c00e4d37809e34da6a6c47b06130b841844d4b85c2015c185471f8e2a1c7a6a4c2010531351e08184890879351635f86569a570c84695468380e21a0c6a1c72b0cb13506385869b8e421a6a69fc4a31a7b04cc69dc6bf0e0d34d639486989a5734ac69a80709a73349c36c4d3785c20c2403886cb1a6b1ca432b4d33874e1ccc36fc7250dbd34c6173833b1a5f00e41814d2d887a18542b883f69a570b8407d86890d9604d42d6830a8e5f0a0c35b873b0d591c8e15e82d48c971cbc32586f108391936326872285e70b7c1794d298d02349e39486ca821b03e4086456f8c2a15ba692c2df088a0c9417946858cc61a122b7c56f07ed348e05680c69a430b4431e4d159a2a107268fc6130ba618ea68ec4bf0ad133ee15e8cfa9a3718342d3862c9a330ab4279861c9a2f107c68ac2d91a271bdc37c86bc8c53103c3144d1186a6185c29b863d051e1382066c6110c4e18a42b6845b08790326064800b0199191e02182fe8c8b001432386449a1f184c2dc863a9a1b107c3198d0b8e721bba338c7250ce1342616786389a0f040c127816f029934162a7846b094d340e223810c9a030b2c31c4cff84120a6267ec20104b533ee15182d899f31ca43834cf7815a038267accf10e1133ce2328045060133c6395868299df0d341bc463f8c26053c244848d0c7d33b6246814c99d7040c0a74ce9822606da673c4370b3533960c481dc8dcf1b9c20f4ce38c26150431e4ce18206123c0a74cdf8d8e198e390866299bb0acc66dc6110c51336639586c499af123c0a64cd58dde1b9639d86e499a719dc37846938e621a4a373cca10de11b2637c86e68d0f1b24376868699a31a9439286788c73184c31c4ccf8d8a1cac3844ccd8b020aa430d4ccb89ae1462268c1890a2604540dc44cf899e10a42684cc985ba1cd2663c08509c6330238bc4850bad193e3278716995b0aac6564cc58e721cb265ec2a71979330e0828107053133060c481bc997f184415a85150c55156e24c855a8dfb182c37e4cbd8c1610342c0861a9977328c16b4cb98d7219de3988676996f328c16a4cb582220ac40db48b585460a7c45a46a38e621a8a659c2eb05da0fda658c39b077132be04d811b037d32b620684ed0c3932ae1008ca983120ac414c4ca7881a03ba652c0b701c9328e65086b88cab195437283b891f70af415d88fa8dfb103430d46bf8e521a22329c6530d7d190e32186fd084d1a5e39d869699431cc439747398e761ce264fc0850379327615881b899370b64328c7390e761ada16ec6510cf90b6e16e827505b5108e20082a101dd108621183db0841) (ReplayFast.packedGroup 6 0x1a0e22880310d060432050c1cf08ea0282253c4a705e53a5e220815d09453a5620682af0c3937560318dd488e70c842394d35839234d46ba4dcf86ba0fa2343c03108a2373c34382f29b0705646c14e938aa20e4a748c58b0ae93a3e2c5862499cf339c28c46858d0a023a746c4370a390c2e027830a9d17135c6a34e89823606da743c4310a393a1602580709d070ce42fe84cc86cf0bcc362807080570d9c0154e8180ce02a20fbc1cd03ed39fe241814a9cfb120c2b14d459a8a01c2282c08d01e113e627c8505087939ee1ff8cbb0c3935461868d509cf30aec12282d71cef1aac35d44dd8c2e13741fb4e75820a040c0eb4e738802381a738c0d901ba007234fc4150c1a100434f4e6f831e0772736c50309ee10f2735c58f0b2e10f26fdc415035e342c20e4daf8826105450a4279886610a42ce41af858637ea0d4c1af04f206a21c5cdaf071539a609c81da9ccf0c4c1c44e6587360eaa72cc29f03c63962731c289050a04ec0eb43e788c604a21adc3e706b60ea2730c54103b5077e2e0863a83b7077c14781da9cbf14d40ee4e5d8b82353272dc5c11b4139660c281aa9caf14cc72ac2cf0c4d394e32886309ca312340a446c187fe1b02727c3a1016939361898d5c9c9736541c44e499b0a1c9412d4e379c6e1cca723c2a502160862722c45f0249383e05b8e0e9af710cc6bd4e43881218720cbc1970429390602f81469c7f14843174dfb882a37ea71ec18503ca06aa376c4090dd938ee29a83869c73164c3124e378dbe0eaa71ac355010538ce0a18c4a9c63192435844fb8a0e13ec21e4e17882e385a717c2bf0c6137fe39b8dfe9c5b0aa42c2861a8d931b241dc4e25812a3892715c1890a820b3c0ee4e29822208c2713c5210c653896048801c9c47080411a45e78b42124c2f34cb7996e186a09fc13f04b137de20285e51bee186a710c2d51c3f328c30e4e1d8912052270dc7390c6530760aa8c1c8dc719fc3714e198ca61c9a70bc5a70c613856157840d09c61872709c11104653846188843c9c1f15dc11a4e0d825a091a705c50b19b538262d485b51515381e05e80ee9c0b08e414981b89c0710142bf861a9c030f941b44dff8afe1bf26fec5b50c61092606a82489bf716a43184df9854a100c04680c301e537de32687328d931b243a0466f8cee19ba6faccd10431048602081209be704e40eb412388b2048a6e7c4511b9d37c601b81249bdf1784212444d874a11326f6c20d021d37ae01e80a8845f017c127814c824f0104231822f024d37a619783029bcf1ae416b4de5809201c266bc16719ad378e232804506053786386865f00e11c3e38780709bbf073c1bf4dd7815a375a6bbc46b1aed35d623a8d749bbb0894093447388e6007c69b4ddb840209726eccd4502650cd624085fd066a13326ebc22501893756247814a9ba7156418f84a29ba31b6c1c94d3980a234e26e7c029033a04326e6c0310636043c67a8d5a9a8307dc6a084249b970ac46604dc981320dea6e3c05b00f9371622c81249b8711940934dc1851e06f26dfc46502490dfe238815d02650dee1bd83ed06fd1cc623d805703921cc22f6c46f063e0c243678d270db61c1c2f64d199a3232aa6dec2c904b936ee2c5843c9b73107434f86f099bf0dd418240a5832210f2051c6650003029400080a28103137c04081928057112c03f802b0342023c66f82f29b6f0d846924db5894e0e4a6d9c34d06ed367e16582989b3319dc2114d8d8882154c24f4d77861215346bb4d818e0e35f66938646995700ac655444d889a0bd22f6c39309460d642f64d6f859203da6a8c535071134e603f81c7014117b621f8300895311fc2f68d98894f1b6c3634425895210942534d2b88ba36c268dc3510105132e229855d099534666678d02872b0e543234d0580a2071c23881329a0711142514ccd890e0c521cacd3907291a3602881c702661a340524cad9afa358a655c3631a491cc639886468e770fc41c240a181421a3409947318da61a2409947298912052a392c48f06291c861f683848e3311e46954715880210722b7ccb30add1c462428d6e8e0b11c4655470388e23412380c0451aa118fe081863e8df3015c6c6447785c211da37bc0f91a051bb63058d188dd7105c68d461f8c16187a087c0f9021d04de07d813686170b84185413381f604ca317c60d0c5d18d630686348c631834318462d8c1a18b2374c60b19591b063058ccc8c37182c30d461d8c161872319c60d0c6519fe360867e8ce71b0433946e18df21bda35ac6f90dc107fe35a81fe8cc31ad433046498dda1922368c6ed0da119ae376866a8daf1c6436b46d58e4a1b52352c7250d49135639884d48d3f1cc434f469d8e621a721f4c73b07d11aa639d86a88c831c5432046db8e421b6a002c7290009135638884d4884f1c1421346b18e06109a357c701084d0fa637483e88d3f1bac1f442838d620a0a34ec6af050507fe34f81fe8c831a740ff40058c820012324c6490009358e02b8d809aaf04046ab4d4d8c26358a323c0571a9918a630886288c7b0b9c32345758c2a15d20c9c105032518de30986368c77184c31d46278c2618f20a5c1030295052608181488253040409441278202049a091c101024504960808124828f040c0a342ff85ce0bfa182c2e70609138630b84e08c4b184431346238c22)) (q (ReplayFast.packedGroup 6 0x30140d18bc29f2708c47c981249f6704f40ed46358b6a18d26a1c6171a853ec629d853f08793ebe22984c9086214627d6c0db01ae00727d5cecb1f533e847d3c05f03ad3e9611980411a453e8e0ed8e6f0286007277fc6151dfd3e860ee81d71f3f12240a64e39856638e27cec371078a0e227cdc40f0c5213f40664f99869a14c41c342498b5a09221d0c3a107ed3e5e14f82d89eb719c40724e11870e0e241a98e108fcb0b247ad47e38fc61f9400e4f959406283420b85b51bfa0e6c06a86c89f2708c423182349f230184070413f859204fa772c2011dc93c46119845f1e2102be05780c683573c740d54f29858a1a5c7944f7f81be3dfa718c2bf05b104be098812f1c6109762e1825c9f1f0b6465c8b969f1b328c37e4dff817e37fa7c2c2c1058a27827bdc739173138fe78e81a48c3f19fc30f4c1d819e0392604c47d1ef5300665c82d6974314dc7c2466f8cde03a25cbc4071c7d058e0b18c09183a2e820b1cb9702ba058c6004ef781b6035c77b4f8b880e0a8471fc0bf01dd087e149821f037103363088ebd1a4212140664b99858238fa0aacba3184205546054b97972e055c5cc4e65817e39927c4c0cf1d9500ce158811b00653e1e313863b0a6e0d427c2c53d1cd53e0e15885970a22188a613c16502b2309a653c2af194d3e061cf85bb0b1a3c4a786c4fb1e1a10f25cecb9d1746056c5dc4dcb855e372a7bfc20104b13bae1578eea9efb2fb40718bfa9d670abc2068eb28c3f1cdc30f4f7b88fe18e27bcc30d07053dde23f85d69bff0abc653867f1bfd32ce28f8cb29d5f16fc75786269eeb0b1470b421d843a0a627b9c73505ba3b3a7b8c2010b86096a7a7cf4f1edf01640704f6d8d56092a019c033036d3dae02d814c9ed3348c765413f81b604fa7b3c5c31d793d965d18ef318413d8e20b8e269ec306247af4ca9859a32a274bc5071d2d3d7e1668e5e9ebb033c07b4f5b8b92037c12e4f5985963ce27a9ce1d1ea53d5e20483650c390e2e02f838a9eab1cec1e44f5399c20e227a2c2011e561a4430a8f449ea30aec16b4eeb994e1bf405b8eea8c7f0b4431f4f4f840602b41184f4d8546186a7a5c5310c713d262858eb49c7f16a471f4f478a160a1a7a2c2010d220b1c30b8ede9e8712142ef4f41822206ea79fc4bf068d35862e18d610c493cf62ca8119046d3cee28681ba9d5b34842928eac9967168431c4343861a0d0a066ccb301993ce629886269e6f14243144f359dce1d0a799c30d07113cc629a84f49e5f041c7854dcb994219dc2068e2d0c3a02142718dca9e5b185c0c682989e570ac408e859504653ca611f81d09e4f1304088817a9e4b103430e4f23840632a2790c40d055e3c840774df78afe37da790ccc90df93c7e72c8f1d8d2a19ea17bc2f706f5052e02f814a9e37135c0dc463f8c7e017c07b4f1981aa039278bc0851c590296149828901493c56149828904653c4e10285749e2308cc11a804102493c3e27688bc9e1b0d4c2704f0b84060072784c5950c013bae2bb823886a31744775434f869e0d440c940a59986029414c4f07807a3712780c2bd1e013c1665c82da8e4f19cc3934f03822205f2780c2bb12053bfe10282989dfb10b421485da837f06fc11c4efb80be18fa77cc11d03753bde6598d4e802f005c0704ef5825a3082779c05b028d3bc614081d09ddf046c0dd4eed84360a62775c5cd08793ba615d8cba9dcf194c16b4ee585920a62771c2b102220a1c11c4e4389d6390a770c2f708cd3b7e21e85c7028a096a0dfc293037d171e2de85c708793b760fd82349db7149c296843c9b7b08046de4ed982120602753c11103013a5e158811d031206e2294c5290a5e10f2686c60d1a1934ee18f8d3a8143014405043df88e23a5a1adc3df06b539ee1518e7a9aef0c7c6bb4dcd88a237326e9c46f1ba534661928d189c4f0b147134d2b869a34aa752c4431d4d3a0e2278ea49c27115c7414e07854e381a6efc2b11c25183e0268dde89ab183c26a41ff81fe07fa320c0ff0c813aee15585049bfb0b0c6fe4eb585663aea716c2af1d6937a62028e2c889b00bc2264d05808637a223bc15b1a09015602a84768253117c0944dbf808a36fa392c0630e49355e0228d569daf0ff41c7841e8a0b102c2824ed5881636ac2824ed388160b5c65c85049da30a9c20e8cd31ce5383e157840d0cee32840778e0f0df93b3e20280bf055e03ba625c139189537f620b8dfc9d9b16f42e384f89d970b3407b4ec9882a1072695cd2b06f11c56209871495932b241fb4ec781be35ba11fc7390c5e08fc3564ec5851e0a140dc4ec383d61c8a760c34d081e14541be4ebf883a342c3184df3858e37ca75ec2d10c753aee2c986229d7314c4690428785260a1c08881b89d6f0a8c7014eb5881a03c22dfc53d0b7e18da759c0f10cfe1cdc30e4eb18a2a18a2757c53708791cae2df872a9d5b0b44690863b0a561caa1b8c2d101ed04a601e81b302510db61b6837107ed093622d8e8a8497093413e824a86ff01341bf4eab80b233da754c3bd0bb13a9e23685e309493a96109810e9a77015c6bb4825874a084c41241339a7604ca751c0990a2d3a86018845102190cd60b7833499bf117401f8cde9d3f01343824d83803e360a74ec44505e51b9e373861c9d3300f474c4e9b8ba6098a74cc45f036604926c5c5f31b15) (q (ReplayFast.packedGroup 6 0xafc1ff9086a1431484686509f8a1a159284ec0bf194e426e6698714a13308f435f8d62a12f310c0e38bdea127007c8495095809a424e0ac80709a9711ec6a54e53857e105c7298e309e6b3cd47175091813206ea2f9c5f30be231b2847c0ed19a6106a846c1fd1fc1422e0f88f96a1130afc773841ea10f0a8c842cec91dcf3b9c37d4e1f854607c42768e1f1f2d420e16b83b50d79420629e8382a0ff0a7416b507d8826107271bcde90b0a38da83dc2a701dd41e61628ba690c70fec1ff88629ee3099c7b84f2784d63c9a83bc2cd19c941661509058a0370ad480d4e83805a3a0a739c2a71ce504d602b8134847f0b0c11f471980ae1c62373c3ff0dcd39260308e489f9f3f3c35c5071858623e2833c2a120e130ae0b08153185540fe20e903f0de1386e20a8e1b083941861df83149b33418420e4c53857e0af415d8908985f419c6cc86b897572eac1928bb4983730bc6298c1aa0eb0aac078505985564162839cebb112941c660080f0a0df33243764c9f9c1e38b41498c9ea0db1c941c4506b87ea0e1a18ac0610629414e247843c85ff1654829403f807e0bfa829c11d08cd3c3621e818d1e190c7618e8bab20a62ed2834c4290629386e70d86eea0cf0a8416c5065882a0afc68b50638842418668982daa0ab040482a505f82c606fc5938aa502ba2c1282ec2bf1a192e7e5cf8b1ca0b70fd41c1504b8206412a82cc2af115d31c61948c709da70aac769409b813600fc1bd4b9f954e059459d4b9b97362e7a82bc415083d31be15080f0863b31bc63a831d18f9415608281b8a0a70c6c5d74c6f86460ca4637505187fa0fec4f949ed93da26946fd89f09c630a8c718504f88be1472826cde306f5412e174848f0e4a3e0421e4ccf9a06333c74e50498b5216d4508403f808a00fa10fc2b1043d3b5615581ed1da9299e5338dff14993afe1598e6b0c552e9e20a8ebe9737309c5d3815b17352e9e6138ba6a08f103c1bb4e8d885a3a32822c14f078d40f6080903c807b00f404e5043812e00726f8c45f1be13a1e2148e86a0830ac411a503f8cee03c2456c9fb1d7622b281ec10302f140ee33b8eba98f731ec6408323176138161588e049ddb117417e4d9f806a08e20dfc2211dd9010e30982011b3d00fe158803f008606fa81cc46b094540de1498c3b851208e25cfcc15173e057461d5035803600340634f4d87fe3d32819c3ff07fa27f2785ccc31e160a62818cca305b530be0e681c7185d314e0e78c52a05f04b46114cb7854632da816ceb7054632ea815cbc50346301a706c2c11c193ee61ff83fd07f6292a1dac6e10841005e20983b48023004400b4cb99d7632e47cb4f9b85a23e6a314c5bf0c5213f46884c9b9936389a78ec2cd1f7118a63148f1d050a18ea107c08d09de083a7f3c0c31fce3f52801c1e1030a07427edc67705563f6a6facdf51fa905160a2853f03b53f360618fcd1fa93c961578677194238b4792808520053fbe2c18fee998b389c6628e42a05302fc072502781922fca665c45319954096231859aa04709a409c8d3f1be54086231859e9e7b09ac79e501f87a6315280ec2d11ece077c070501b8a2240662c886229f37184c6618f9aa02f05746104fd19fa2237280ac1fd1fdd404e0e78c209fc70b347f1501181be3b2a23ac47508f218ba807c29d05b13f0e151861c9a5b122c6964211830a0a9434e41a78d261a7410881a69e1f3c3c52e88dd09de2a52787cfc309d63c3a7e1cfc311b13ac615a8eb0a01b3c147034e779ea239dc1254e8f856a3a3a805c2b50531402622f85169fdf0a9c7f78fd4a00b0b443098cc3200a336a803c0bd01c9401627f80cca007138c0dd46a1854e1a8435386ad05ba0f84703500183fa19f27ffc2a7017a3f347034ffd887a0d4429e86389f733d447f186b69aab0afc7dc4635858618d42da80d51aa939e60fe8e789ff70b3473a462d8a3e18b27fcc1891be53fde14e8fec8c6b105c31a42a98552390a7facfd5199237a27f9cc011c0d3fc6080810302f53f9614081fb1fc93fbe0618a9a9fc303547f04fed857e0b5a7f5c6b70e72385a4f0c2bb057e278278ec72b1b77103c6dd43e782f60f9c0bf4dbb8a1e16441d14629881e18a431284fd0a1e36ea71ec4810879141620785091b61083e71e8f1d0a09069610781a4989737cc1498c4a9fd314d47344f5b9eb619e27f3c6750cf21ab4352819687cf00dc1f34fe584b604ac0e84fd99fb23f5a7f1c6a90d5a060c76580cf03ae04ac1224fe1858616d46aa8dfc99cf116c67342478926019c123812b02f93f7e05e82169fbb0a247af425584aa075a103c20705313f6e5cb89849fb319fc39b8cbc9faf10347034fd5854e101c06180ee9fa719dc35c8f50998f0abc20686771942331a7e8cde91191331e7168cc70c393eae1668faa9f9f19dc0774dc3808a370a7e6c6790d4a08527e5c1830d592a6e668821695131cd416e8e068c3f1034157861f1c5900f601e803b04612a165428a9b0b5a2a22542c5a90b6a2a127c9cd231f25003e159800f1cd63f2611a804104653f1e01a81789f8b00e41bd4fc389e629627e0c34d0a820e1a7dfc45908aa08da7aac30d1ea93ef629a81da9c97392c0ed4437886e10c42ed4e3381b638ca7ddc45b0a313e564d68f9514393ee679a86329f6f063c71a4fb5820a040c0ec4c3d987a) (ReplayFast.packedGroup 6 0x1d52572c4410a92147c14b829103ba2b646ea813316112b860ba8b7306ee152428f84e3163e158c1b08a2d066e2c9256ecb730a92138c5a783610a3e0ddc0ba8563145a2b5e19b8b7495ab08940904ad3838607246ea8aa2959f1b1484a4aad82b201346ec909490e7185c308904e8eaf185c308855d0a2d1d565708ad502b62b4a38ec6170c22402238dc307065112c623e905a895b12b43aa84b110e512b625f84ad0eae10f238bcb771d322b22383cd4720b5198e3988b868bdb118c2f6448d8c2a184c24682510bad01060208ddc8c1f2e142f18b908bdb18543088598896312c421e4377808a0fd41f783791d320dda0bac17506530fd41c24175862e0ca40ba84d5808a359a194c32909160c5c26a8de3169d023e245810108ca05c458880451b7e2c9c0ac8b4280071c6c38e86430cc6000c04744d586520c5c19584d4877b17842f18b33077a2d522bdcde316a513566f18b4a82eb0ca418b8174865313541928329062e01146b38aac89ab01142458b4915620c5c6b3448b8202116456b42618c2a184c2458260894f154c251870919b2071457880e315f907160128db682e3185c30a82e920a504a62ac854d165501160228167168d032e30a8613091a1752022c17102a22d1c5b48129160a2a8c0228b09089a2c2c0e2870919b2032a0e2c4451ba62c32065c12916d205c4551804516120ca45a38151161e071458b80cb0e1911361948b0f038a2c5c1a58b191d4a1c243868cd90197197c065434b8c2a184c2fa834a819700942268ae90082089406580ad1d0a2bea022c17102522a8c5a38b0516d205440228b0b161a11de8568487162a153c173810108ca0fbc30b83f51a5a2c641958b0f038a0cbc58b8cf31d4a0d640b9cdd10e150116022817102522a8c5a38b0516d205cc0a88307009e01541a38b0d0ab217b202acb0d038a2c5c2218323009e42b40228d771ba62c54383870d090a349c32f8b1900aa01c457d80211bae2ba21dec6150c2234e21b9c559155904a60b8812915750d2e24583bd0ba904a65b4812906960c8c0268d70869704a435f87070d1e197c5b48471168e054430a861106960dcc232860f06ff42b423282e7020212942218b7886e72b941bf434b82521afc383868f0cbe2da42388b4702a204040e2847705ce119485684a5009a1104221834b165a2d8c5c4832b21260cbc1b98ace894b129419584a30ab242c2252c61707ea0fbc5918b5d16de34b42438b7116da178c2a784a088ef2d1c0e281290d7e1c1c347865f16d205441bfc4a706fe0cac1948b4a86ff11c4251837f163e15645a5437f809a0094038412996d204a41958b2308ee2b721a5c44316dd071630a8611044e17ec8124129968e2b940a88b4716d204a457381c50e1a197c1a58151168e2da40948ae708ee2b621a5c025212907162538151009a35d42388da7047a32b425184a50ab217845b78ea509aa009416f837f03d607140a8804d1aea11c46d380fb212a196432f8cd91d3a0d2c6c344d58c2a184c5ab871716a50d2e30886130afe15ec358834b09aa1cf45cc8a2895cf11c40268da7047a18543098b1f088a2b945968b6b094a3a942f08b2f164a175c7548ae716412dae0128de095cb18543088227204104a60948b30884b1094856804d16422b9c5728b2c95cf110c7528b2f090a2cac6bb8b2295cb119430a86110c1f089c2cf4425a15a01343838d27084a2cac2438da5164110963078ad482532da40a8812908492b1e2518da3212910960268d7508ee2b921bac6570cbe349c3868d4b084a0ec42f085d882532da423b90ad02a201345a386150c22121471e8d7321262b9c6bc8cad1d4a0dd45b58129158e37bc5674b6b8c2a18445b58b891bdf15646f7902486eb119430b8611044e04445c48acf06ea14726bccb69009a35e471ed0ad090e11dc56d4d39844e4092656c55507bd2da65a3817317092d261938b68968742b42438b83032a01345938d350aa22da259dc6150c2617542eb83b1047a2cda59cc5a717252cde6568d4a95af185c30a82e91c792b16191804f1af12af630b83f507de2d5c5a482e91a590f2e00f8021157909861de85de82eb378c554417182e22b5c0ba83cb16720c5c1308de3166a0c6c59943cb82ea2b5c18b83cb1bc62d0a1e5cb3b15ae0c5c1f9805d158a0f2c8354ac5967605d456b817102d2054402e82e9006e0a5c1fa829507e604040538083003a02d48598b3716ae2c2458f8ac515b211b469c4b37864a2cda859c4651a092cee56b831700b22cec85983bf20d7333483550b382e22ce259dc17515ae2cec5a1cb43063e0c945a44b4396ba0c6c5a54b3b862e378a0bac17502e22cea56bc17102ea2cec0b4817116862c7435f8b0708ee2b5a5a1c17116862c72858c54d1642121c5954b438e0e05c40b4817502a22d0c59d50ad8c2e185408082e708ca10f25a1c61707ea0fbc08090ad05d242bc2328d2d168542be5838b3308e242bc68150ada15a42c459a8b33088a374c59b50b18c2e185408082e708ca10f42428b42a15f156459b4b4396722d0c6988ea5168142b659a8b3f0e622c1a253c44508862d521cbc3610896129c1cb413380a2056c0e38132977f067c5df50ab871e13ac37350a988fa12240be50a788e21292099c471026509561498254a14b3b246898f50a14702fc7ad8b96a10f)))) (q (q (ReplayFast.packedGroup 6 0x36fc0ca82e702ea185c30a810102522d8c579844300422c840b2855904c21294585870b1a8e1a6c5b081f715b504a6080802b08ca05c424981d900aa01146e181c5025211dc5824129805642b42438129008a370c0ec810108ca05c424981c500aa089c00f817308d236fc0ca82ef02ea01341bb80710cbe1c341bf84a3065e110c2bd8d3516590766022802b1b860154113801f1b7e0654856846502ea04045558ab7091605c42438aa515622a8c0948ab51256056c5698d4080ab2a9c00f802b215a01542478b3480ab007c0b98045167a3a6459a802b215a11a40ba848704a22c7459f8337160d007e183861700560b9c30a84650e0e00ac856801f00aa2a941b98551156211f455a4055803e05cc0ba8045166215642a88055170e2c540ec8e991b060d8202ac02b215a05d4022847d17022c4474c8d831595007e015817500aa007c5938b050c8e1b3c36d8393164a0d6419c401f82ea00ac856805503f205cc2348045003e11f45c08b111d3205641288d36803f013c01590ad08d205d400f8b11162a0c2436786db1d260d645878339867233ca00fc173005642b423280451b7e05d430b8615020205643988b8717063a6423f8361171a007c38c84ad19e6143442441f9860e12c4558405582ea01540fc8aa515462ad40ad873083f3124c183802b215a12440b980451b8605d4309804f038a07e41ba8071003e0d8474c866316510dd632b909906e90d865608731159907e60b9804516262c5474c8473157d0156249802b008a370c0fc81c506c22c145878055160d0d86022802b1b86124c0e2804f060e05cc0ba837706c22c746a2842486c3013c0ba836121290dde0158465008a00841288e9915ee010459e436182ea35ca128c02b08ca011400f83cb00822b0a0fcc02b215a12140228dc302ea2a945518ab902b62a9c1138ab71b023a920eccb2b02b22c520e2c067052e0a445cf816520bd05ce022802b1b7e1c041fa83ef09c602641be402b82020ca40ec8171087e05cc245802b16e605d40e28b4f164e00941b082f30aae36d20e2c101065207640b88463087e01146ea81c31b2a05cc245802b00ce2dcc1bb81750c22184c2a983bd06c2071466c870903f22cb41cb8b9f04a22cbc23685e3093d0e5e4218ea506922cbc1a58b1c83f30714363869b06c200942a9816503f2216442b9087072d0ef65998b7300562c7c0b281730aa6040419481d902e210fc0228dd5038636540ba8cd704a22d5c1de846d1a82129c0ca8ad483b305cc194848b00562dcc0ba81d90aa611041ef8b1f161204cc56c43df96e605cc0ba802b0652122c0ec8553038a336438483df160a059422690ae83b32d3c5938b11004a112c1b08acf05e505ce194848b00562dcc0ba81d916a22e04012844502e62c4c594826182ba11c42ac8ac682e7076408086150c2e0ca41748261170e121c21e8463171200ac5a8802509162e040ba804502e62b8c02480710cbe1c347528b77193236b459e426183b20ca402282970522147c1308b1303ba3752130c1d916a20ca42458b81088a00ac0ba804d0e0a2ca20ecc1d90652122c174802b16e60ddc0ba80450c2a040474c845f0e3a21cc27d8171090e09841b18acb159a2b0455f84451d3d0986080832908be05c4245802b0e3605d45a78717157a2c7c58483bd009a1c0a0ecc32906ee011414b8291020209845a8871708be147c0b88b1f02e6076458481c9102d0986194848b05d200ac1bb81750c2a040401282611702117c38e887309f605c45938469090e2c445c1833783922ab2130c02b004a019c194848b16e60cdc1a4837702ea011430984451a4a1b0c66c86bf0e1205cc42c82610e3a21542a2903884c311140b98329005605d42358b1308e201348538da7047a16a41308c9888d705cc1948175020205c42318b891d4a32641a58b3c866f0ddc0ba8045108605ce0b98329091600ac0808b271652057422f8171160905ce194848b05d200ac1bb8615020205940ac8b8116221c74439848f09f500ae38d802b09162d9a015c32916e60ddc0228101005605cc19b8ab315523a6422f871d10aa2a840b88aa50a8a11ac3aa8aa2866f17b438b833716ee21561748b7306ee011430b861502023a6422f871d02e210f42a28469090e2b345958b150eab056c68c471785d2185c30a810116a22d4c22f8487087917b65b983770e3605d4080854d0bda2d4422f887302e22af458f819516120ef40ad81c91a8117b62358b730a9a05d422283370bda127c3848cd9195601141fa83ef07e61c5a2f6c5e10bda0ba430b83f507de04045bb8b7908be178c6968b7a866f017401b8045066d05ce01582e916e60ddc0ba80450c2e0a5c30a829102022e045a78ab11d32117c5658171087a2c9c1b18b11090e2e0c0ec81c915ae2472015c17300ba00dc022802b066e2d32015c037008a1d540ba83f507de0fcc5928adf0056029c564475580ba0cde19b807c82e71d5427182e916e60ddc0ba80450c2e18540808ab1156a2aa42a9848706c210f42318ab7125621540b98d8c90ab2ac4238846d15462ae40318d89173e15a442a492b8bc62ae4557834b154d1d564958aa516e624ac55483610a92147c2718377008a158c3aa492b96e6152428f84e306ee05d40228add15c2158c57283610eab215428f8297052207746ea892b039a) (q (ReplayFast.packedGroup 6 0x212a020c1f9168e012c5b3802d170a008c02c86170c2a184c0208b8f08fa2cc4029843d00aa1f7a02cc5fd16fd01561d886150c26175459c87dc80a7007c581845708a62d6c19c8b8a8083012c28f905a8047012c011905a80630fcc020402383f2014c0168b8500962d9c5a3801f1606185c30a861107e611f4011874d109a35a421e8b91087e115c5ad80310d9a352c58d80419a0e0f342f9848c806300c466c8cf1008216140874023803e008c5814053805a2e140258b67168e007c5818845004705bc0bb8b1b15762cc46a580230da6198484a402d96fe012c5b3815f168e00b42fa848d1636014c00f8b03088e012c5b38b3b090a2e3c69d8b72805b012c5b3802d15760c8c00f8b0300462e4c029846f088e124c17080f90c22184c02a8b1b158a356c2f0860f00fa08f402c8d63166e2e2c34586890b4e168c6788427148213a437b407d80962d9c191801f1606008c23784470c2601f409485ad015a0c2c694810c82532cdc2d389bc815b0654249860f0bc20c8c00f8b03004611bc22382e101f218442d685a506161b343688cf10dfe1c3408784e9025208345c5854519cd01f63088613148216a44dd40598c2a184422d859880ab012c5b38b3103f20c8c237801f1606111c249861500aa356c094860f0a9e15545c7824d17150156191801f1606013c0118de0805b2e4c0298b47052e0a4403e8059005a05b41278fa11de500b60258b6716362d1c0298b3102e200b45ad805516e500b602c801f1606111c2498d311722183c75281350e1202b4678802d15f105c6025815f16cd01f65c9804b16ce0fcc57f83cd076601f458d86f902bf0c7c5b9407d80962d9c5a3816d00b6211403e831b00722d6a029c01f02be2c0a025c01f1606012c0298b8502bf058459840538096057c57c815106962e4c5a3801f16060fd414582910c260a542408d69172208e4109805316b60e944c68b7f047617f426789890b52256c13180631c7639fa029ce1316fd012e5a38b7f0096014c5c28481047635fc7098aff15f205dc0718aba80a7012c5bf834b17262d1c00f8b030926111c236805302e22be40168cf10e122dcc1958abb1a62183c2508559166105c60258b7f07ea0fbc682845d0c7a0df40298b730656029c55d4053803e2c0c223804b16fe0d2c5c98b4707ea0fbc0b98aff00a600b457c8d0508ba18f41be80a7157603240118dec80a71a0467886bf0e12014c7528b1b1722040c2308170805b007c581802d0c2a18440878e83041a2e442fd8c4c82e72dfc025834b17262d1c00f8b0320c20efc2148da91a0a2e4457c8ea519ea3a0a025c173157617dc00f8b0316b611440188b7f166209845c2823b15fe012c03886830cb2067c66c8b8b05e60d645bf8b470bfa120430b861108a6131c19a87570a3a151458d8b8f032a34d2130c17315762dcc59885f7003e2c0c5ad845100622dfc1a58b9308da09842ac8d0316361c34392865f077e01c40258afe82e717dc5ad8b731662015600f8b0300aa05ca2fbcb5b0bee2e141928b728bef2d6c2fb8abb064e2dca2fbc48116b62dfc5a3801f16060a2c14a805d02ee36742fb8af9047220945c8434b968e0d2c5bf47078c2a184c7bb4173814e2b420afcb3102a2007c581815f02a62aec0b98b1a8e0b02fc076470385260a2411841a9821606a2380c1f90126410a371c1f908be3a2a36dc1ed05b51b3e1508f508d8f169c717448f857e10541ff848e8d8b1004361cec90d37344c331468785460b5a337c2cd03b9198e1508fec8caf1054713464b858a4282323cbd9202631822f8c4c10acd0d861b081ae8bdb142c2b245e385562e5a2bdc4bf0acd156e325861c89470a5c25144db880a0e6c0608e3689ab007c0db415b9816304c0ad8c0289630b0c68644ad85ce39ca19ccd7d0d020ce2253c1e90ab5129668587148947007c0dc449f85560684078420f8556083a24ec0bf17ed126e1c78d0c891f0a8c68a448b853a3d4435c84838cee39ca20dc401083511de15390a288e717c475e4471972e02fc337446ba0761bc2234ccd3172d077e16881de8837106c232ccd31ce5118e15a850b0c45113615a8e0a8897042c0f68c0487573f5437183aa888301bc07444258b42376a0b1c1e902c50f2e15f83ca8833049411b43df8b260acc11a425d84020b2c12e43cb853a3fac7f6413788f204da1dec2a31ea10ed61358111046d0e5e76482bf1dcd0dfe1628e1a86ef0afc5d3431996b60c645b9437585963dc21b9c0bf211d0d8668584188673067c750433789c60ca67b98e9483ef07dc653430984020ac471442f5a0de3aea175c6f10cee3b3a174c1eb19f50b9e33b86f108410ab61da873484a319e436f83a8844f0abc33b8ca11eae38b20fcc2e905d60e120fbccc91d2907662bb80b71e4106760538bcb181e067462340498656111401282f30d8a01220e2c4d709b607720bac0bd104d05ce02d8d9c8093012419580708253111c251408f855a13b41ff861c80ab0d8c3434045808a21b4549849b14710116022886b092e211a022c499093a28da020c03105e9007e00f8b7280570abc65d8e94803f007c194802b0666135200fc02b08ca011400f805500820764094808f005642b4234817516be2bcc23e848300422c845b08337161504a60ec80450056119402a80411b86089c00f90ad08d2) (ReplayFast.packedGroup 6 0x1bec33b865305ae0af473987748e330b24081810701be3a6a386c7990ed61dfc0f1900c856f0a0c050870d04de0adc164871919851c367fd859f0142099438682a10e5613ec3b4472b85ae100483386b90cee1cac01584fb0ff11cae2008101093e068c605472797da318c1098c0a8b3f0a0c2cf80a08e13073c0e68c188b3f1f34081810702021f141eb826505921e3c73980bd0cf219c432680e901ca019c067817d04c6124c2d085e887af10043e687a504de37ec3eb819d05661f446ff87bc85070284135826907ae1d943c787a50f8a0a940fe8e7305ba3fec3bc818505820a0c306859f0fad122e14e829f0ebd0f5e050826b04d20f5c3b0875f09161db2371c4010df10f5e1eb84c78142167c1358269098e13042b485090dc61c6c384471d882a18ca38dc103020a0ae40eb8c528e130a7c16b8ed30d7219dc12f46e3801a005400d801913c23b4c3f144c7853e131c7fd879b0f5620144f0878120fe07f430681850e5d167e00a801b203a0dc2263c29f1ff6314c38e82d70d6e1ae433b8e730f1a1e8c3ce825b0ee90f5e00d80a1001a09ac0628439085e04041eb85191ff61c746318bed1816317c10986e287af028413582b7033a131c0818105020e0404260817d014e01ec011829905720f5a263c79b1006166440243d7853e0b5c35c867707ae39cc3d043d7853e0b5c35c8ca10cee10bc0068e7b0dda138c12f830306f5097e739879284b718340c285211e510966217843b0b3d067630982d1198504c605f8708814340f409880a100f61eca050c72b0262067481e8ff102a210d42178103020a01ec05384c70142078c398877a8143040c0808c15178630f45ea807f0aba028461f419da07a01ec3b341318e563fc42498103020a04c43b28771033a1684150874d05720af40eb875c833b1db43628ebd0ee504c681e80a700ce3fc40818105020e09640678131053e03d40eb819d04b6039c33886bb05b6078c7a88776833b033c21a842f062e131c2498103020216840ce81e304be301c5e28bd70346306c2ae8c5084bf0f041eb419d8f0a17a439380e68263096481e81510f9a0c5c0818105020203d43e281d708021de412f8d850262037c1eb819d071a35743dc4131886a040c21d85db0f4a0f0461c8c2517ba04c4346425f8206041c12d87a51bf63af43eb42598206096412f871b0f9a1e941b887c50fae1d562008dfa8e37040c12f810506e21d5c38d81e30e621d523abc7b10d8a1eaa3aac7810d8a1e2a12cc103020e1d5416482588e9b1d3416b4755886a10ec1b885d68e9b38642f4472b9fe213043954731859a075a395cffb18861c7638e875d0ef207c43c1471d8e3a1d940f5876e8e3b078c0f287c88e3731045fc82431829072628f8647039a07245e9448389061cf233ec67d1bf11c66217843b0c22166c2c08b908b3b10bc21d859c8b0b18cc2a4841e8b03160440687a10b061fe22c0c5810f2a15fc3cf415b820604040ad45818b0216143fa4717881a2a2474a47118a2a0ad482a470d85760af43bb470b89c617522e4c103020e0b2406f85c904c51c2605e87948e0f0e641d446f9854e3fca37bc7370ca641fa371c7a109da1e72270c4f70c4e0a141478cdb07da1382369c3351a01173e2e786368da3044c0bc46398a6618e2366c13919f91afe03087208d172ff45f780e317491a2610086910c2a007c251824d04651a0e1868d5c8cc30af40f18cb88c530afc31489e28cbf01dc054440385e2100c1d7465183c61c8a31ec5cf0b96043a314c371135e033c15090a3139d183e2a08f9d1b4117ee15f8e170ca2198a2fbc4011d9117561518e208b4b06242d245c7831233942d2c1d719821b8c0db45a385423f3c3314599857e156e14e8529881a3fca27dc2a118022e5a1d5c40701860eaa27cc53d0a6e043a218c24f1de50d9e31d8cc30635013639d8d64804b0094193804d06cd0bce2188267040210cc21482f2899736fc6f8837a89430ad4747901b19b613fc087449188fa132a246c4d7090e043a1fdc3fb083912061cd8413076d11fe1a98537070d07e60fc8f0c88df07e475f445783f23cba228c1f91e1510f60fc862887eb07e47d643f383f23ff21f7c1f91f450f560fc8fb0876707e45d043a583f238421bec1f91db50d460fc8eae869707e47c340a583f2029219dc1f91d590ce60fc8f44866b07e41a8431b83f21caa18cc1f91d9909360fc824c861707e427d42f383f23b7a148c1f90a5109860fc85c6847707e4738417783f239b20b9c1f909f105c60fc8e6a82bf07e4712413583f21c42099c1f91a9d04a60fc8d46821f07e421e401d83f20072001c0030b0d03e61338cfc81970ffc20a855a815b101471b407d9dd21bf202cc73505ba39ca02ac05500b22224275888e80b313cc276897c80ab25fc44884ef133d014e00f8b011682084c577404b8a5a1242020c2110d7100c62069066805b1554099402396fe00b45c28b470bfa008c025801f16062cc40a98b1b00620f52011c02d170a2d1c02c8023005a2e140258b67168e0fcc029847f0e0e010412983c900fa384c18c40538046012c5b383f300a60f1c1e6807d06320cec02a407d80962d9c011802d170a2d1c0bb805595760c845b9405387aa2dfa020c6150c2611fc2ea4023805a2e145a3861300460ec402c8041163605bc065884f1672))) (q (ReplayFast.packedGroup 6 0x1de200ac00d02b6310c00a85fd18a900560068103020205540ad8151086a10bc266833f18a90036098874507ae01f421c8435020a10ec0838ffb001a097c15a8529033a0b2407a85430bae090a006c1310e8a0f5c03e800d003600542f782b1018a00645f640158e8a04c459883d700fa04040e4903517da005400cc101181610bc21d859b0426160200ac3d700fa003408280150202006464e82b1196a114411184e3010a0ae42bb861f0d0a1f42098c74518860f5c082807d026232d408081b7056a1604006801b018a06ec3a2842f02061c9c0be807b0e8e14341808bc7189e111c1b18c448e8f04041eb800d0036041403e8131196a03140db82b50b021c9c0dd8439085e145c1ac84478e8a0f5c03e81950202316c5e38c0b17b2111c3b047278e8a04042fc87268427084c63141318e8a0f5c081800d00360404053817904d603140988bec8e8b0f5c03e819500b1123e2e0863687af1d2c3a487590ea2218c247875b1ff61d1c15e87690e8a3ae41eb448f8e921d2c3a88759057e1da43b3848e8e931d2c7fd82a10e8e1d4415e84010df21d24159819d210a1d6a3b5c0bd17d51da61518101032a016416c8f250d711d9e3a2874b03c63fec3a34765811a3c7c75d476180fe00a2204c4090ba91d7e15880428ebb0ffc2ea4757881e18aa3a9c56709ae15a222bc11b08ad1d3e260817f006e05ea398c6030be61822397c45508a60e8a395c00b000e038238dc0371b8d1c6620a8d548e2320ac43888690e1b426c73946899b860dea2e3c4eb1d6500ee2518617058e33940c481d70c2a04a4229828b0b8e00ec0538b9e80770b1c73a828b0c2a171c672818903ae128c12684e30d12081c6f9803a80a70fd4765403b810a1c34029803b01ed1c367598828840f0b1c0c481d70286184415a870d040e057a386c2b50c220b1c0c48cff0b8d1a2615886888e0b0a8468a43ef858e0fba066c19d01991b3620387048d8f10543634255851a095231cc55d199517761678638807700ec2ee425d84ce0972052c28f0149128e14584a28bef0aec78e45e785563f9a0d3c2a5034d04be07d812e8b9309f47f243ef9f6a0fba11fc60d047d00fe776803e83f30df40fc448b853a39e21f9c2cb07e5003e006800e8673099c19c41bf803e06fa1f8c2b520090d2e165834a814b0a5c05243c79dce107212fc2b5078d072604c8f3a836b07245f381c7186901662fb81050202016482a8c9d056a160424586cd0fa101667fd85f7020a040427181b50b920a1415c81b7010a097c02c87110bce0fc43be425f820a04040db808509c6142c28683f104bd17262718105020e14a42e480588a53184480540598bde0a6c158858100b20af40f58529101101663c3878100b23a522e4c4e3020a0404285850d04be17243c387811d663a540428735036e0b74158870c8b93142c08282a1057a079c2e488030eb20fc416b80850d7232d433b870d9ce616022e4c2bd0937138c015425f820a003400a801b00321fa43be87e31d663a540f380850e6a1d3c16e8cb504bd06d62718ffb0bee1c3404281b51d661f420dac1b5020a041c30887110a160a643dc87c90572102c0ce87c50b92126c3eb470d89c617dc0828101036e0ad415887d10e2e1e3a366cff50f791a367928de68d0b003400a801b0032419c1f884010fc517de3b2807d0e8a079c7fd875c8bdf10e42178105020206dc7519054805300a4342810c8bcf07ac1f887e688f311e434643f18816419a0adc10302b6054e0a98c2102ae316a0a9c15302c230ca1e3c50b20a9090e0818c2117f6319432382430eed0e061f88381078d0136186804c8b931f243bc85210fad1676159826e8b03122c3c744c78dc21c52245c2a10b3a1604245879b0f4210047a687350e6e421c37086530f4641f47a887990e321e32245c59d0916179c401448b8b020a8420084c709163fbc13e8ff28917100415087f9197a122c39a82bf05761b843fe87a720fa1c643f5459d854217bc20085c90ff21e847ea86770de21c54400859d1fe517262fb87950262108c84e86770f321ae41de85c90f1917de7fa84010262108c37c867705761bc43d387150b921faa2f7c8030f36179e7fa87ee8b3f0b247bf459d857e0aec40787190f5d131e406879f1fea1fd21ebc7470ea60af470f428383e240c43744223820e04046cd40a184ca1b3203ec2830142088c03e87cd0b3a09943d687f504b30aec27d407d850615dc050826b04d201f43c787a5202a1ef203ec283014209a42f78ebd0e3613ec03e84c70ed101f614180a100fa10bc21d826504d2166a03ec0a1050615dc11183d705420964135880d00fa1eb2245cf8d05ad096612c828287af1f343b287d104d609a4155840d0f1e1e9470380bd03fa2a6a15bc5ad0bc9088e2f082830aee028408181070202088c3e283d704ca0b243c78e73017a19e4338864d01ca03a4067806704c6179c0be42238bc20a0c05082b7033a0b44111863b04de094c07b42b781420a0c15b8ffb001a006c3ab8265018a122c3b687810f36078c05e8bec8917122c38642b78bc208f41378223033a1b3c35c86bd0cee1b847c587ef0bee1ff2141c2830b3e3fec3b6878103c60b6c35c86771f161fba141c2b705060acc0838101206a08e2141c283014209bc2cf848b1ff61c3639584011d8e41f4386472b8de2) (q (ReplayFast.packedGroup 6 0x3b3c510477594163b3c51442eb85d60fea1efc5931f4a0f7a3b9c34100720d1a230c5670aca12ac08342fd856232ba01fc2fd08c200fa3b8c11d03f11dbe15d88fe8edb02fc526436586ca39ea3b4cb9713191586285901b08c6162c0fc817709561582315c4ad12dd164615a85910c551d9e0c681bc8ec31cec1e64433816e30741b8420b822232720a6c20b0866053221cc2670871098e10082628a03144c280801a8ebb414447c8dfb122d087600f821c8eb70afc3acc2c520e1030606e81010266020a056c0c101591d461cf85748e9b142c66042ff820e07e425b82fe8e9728947dc8dfb1365091609682448c5b168431681da8e930f4c63640e381c62fca3a3cf051f151a4e27d88c68b73102c25040b18162075a270c5311e7235342df84e1050a16e409880f52031084680d8130834b1a4c14e82bd030a0694108472d81663e42383c51109fe006a380ca15209226aa37bca8f1c12275a31ec6f711ad17ce7b6873e82e705cc31d85f30a26165431e446f857a11ba322cf53185917be2f786448dff19dc64f46f791a616a444c46b191aa178c53746af89821802340c2bf057627622c3c5870e3e187a268c2cd03120ac477f84d10035192630a8cfe800b0014340412f826a3af200bc017025d001600b80048c8b005c3584643802e1bfa213c017084d187e00b86ae8bfb005c32145ef802e19222e9c0170c8916060c5824289f337fc52144f3817a02fc4c144978b1a16540bb448d869a36cc1fb82ef0e0d11be15d890088d73a9c78182650c7d0386791869101c1111e15e86f8887b3b3c53643f58402383a1dbc6e91946422a1d7c4f30ec90e9680d81738c7616e40b94383857e07ac64d432d8d720ef2058c0b106590cfe0f582bd1a2d0cb602f80e086030abc1d290650a964172172c5bf06010b8e20686750e5a127c74a42e1867e38c216fc46b1dad005e16f8017088e1f3a16fc6f705c6104c16f87c1076e0b8430f837085bf1bdc171841305ca0fd43f686f7076e0b4431d82e507ea174c1c183b705be005c168863b0ba61bdc2d082e507ea0a843d482bb1e7239ec3a685530b010b9616f846e85c70b7c37b840105ca0b8c6dc860b04fe09ec1e387d285bf0edc75c832d09f20b7a197c08520cd0cb6196832f05be1bdc20087ed082617ba1d3c2bb0df10cb6197832d0dee0e9c1c787db0d061f821d3c6f705be0cbc763838388421bec32986cf0f510cbe21e82df85be0edc30986f7065e104c3e08eb90f960cb43da830d0f7e1c043c882b3074e1eec207834d07061d5c1fb90810a6e143c1cf801a874f1bdc1c784210de21b741d7432f876e0cbc75c87ca865f1bdc20082e505c636e4170832d0f6a17f45be832f16c90b7e37b8401091a17bc2bb86f708020b9416f848d083a1bc436e83a70f7d12362bb83b70dee100416f82e5082612343e08eb90f960cb43da87bf0e020e9c3c886dd04261bc41c18421071e1eea246c43d0dee104c24b848d0fd9125e1508577076e3d4435d864d0bca168475e448d9d8e1ea21dbc747076d005e3a38017076f12343ec401783be1d2416886f708020b9417084970dde1bc437286770dba381c1d787970f7e1fb43678413002e1ea41db85a104ce033c6ed47498d7a1b840ef84968c7b0474770446f88de1f4a24bc6f70e2a1fb421e87c0865b1bdc16f82e1092e0e4431e832c8e8f1bdc20a840105ca0b8c3068db88413082474847458c2238e475a82b30b260fac28184f706ce04c414685750c6e14ac07a45bb8b8a16ec00d4727857e13ea38dc18f04851bde37b87c68e030b941d546f7887a1fc2373c1fd1fdd1b5629284e08c5714443154383861a0d341c1442f8e7210ba369c10101ed1a1637b8fc2885f0c3431986310a3e168421745cf8a56173a31ec4210daa1bca30fcebd07820f1463f45ef85ca0b8c20e85ef0dde09ec1f445fd85be0b941718b591b7117be17282e3078e09fc6dc405d80ba41a469745ed819e0dc22ebc12d0495166e2b2858b0209161620586f88b03201c3f983f5101513e621e87f289b307c47828eba89430a846d58e06891b10f43ff446f887a1fea223c43d0fed0eae2c183aa887b0b7c1728251880e02fc1288f8a887709dc124443984021f9221ac35506820d1c01c8100885f364c7bc44098b823592202c4eb1d290fd616f82e50afe10146998eb6875f101c16f82e5017e0ea21d6c3ad07ba0eba1f9c2b30b2635821ebc1f305b50f565338a68876729e454e8ff513390e9615786e6815b37a4056873507c61b841fd42e785ce3b3a1bec5310bd90d463958d6a86970804820433f8d7a1b8435b8739057e10541ff85850eb90cee2758408867302f405f897082d305a438d420788b6136400d400d801a081a029c00d00a50cd600686d2863700342464319801a13e2185c00d0c790c0600684a085e700341794291801a1c020fcc00d03f10986006846e84bf003421e4243801a0fd211dc00d07e5088e00683d4842700341d9419d801a0e920bbc00d06f905ce006835082e300341a5415f801a0cea0adc00d067104d600683348263003418d410f801a0c62083c00d061504160068290820700341304101801a08ea07ac00d02ed0316006817280fb00340b84059801a057a00ec00d0269006e006810e8033003400e4015897e0c0a006c015001a01640f681e11ff6) (ReplayFast.packedGroup 6 0x1d2c51440d3871e288450f8dff140903361c080cd01a624344ff82c50c1a13742b088a3030a158445189f31d8e1e6c4d389610bc60aac80044dd819a034c4ff89fb1d8e1d544d340d387020334004838d09ba1584763879b086a242c4f389f1134a2284069895e886b0c341e784bf070a10d47aa44dd801203341c683fd1d8e27b476380cd07020ff418687211e661cec26e851f0a5a16742f7c2b300fa18922cec59d0eb2386a2cec77f144d14de2c98f811d6a17fc2e280f487030334004836186c224344ff89f9082a195c3a086e107f627ca1b0c38d071e0ff44f58a23061a3b1c3238f33070a26bc2428381079e37ec50f40cd9d7200241688ebd019a27e41c689eb061a03dc3bc8721070a0f0439783550ee61b4a066cd1f1a423af416881df07220e3c4f280f70a6e1c841e08c6d0b3a0332156c4eb1f85022e7168e950116022427384f10bdd072e75d88b0835f0ac4792868b0dfd00260e58ec7035e00243c082ad06c20b9c47f82e7077a1af4370841f082a24ea345c11104e10d861b98952855b1a2c2988ec705460d8415d88fd120a0ab4721468b9d8e241c15d84fb127114c616885308c8b07ac83143618546420a0d7c1af039500fe7c0836107123ccc188803e86c33e042968177020e12dc2b441cb8012072c1b089188a6314c47ce8f4a86c30b9c48741cb801219140e583608cfb22c417a89fe86c340cc076868b082a107c378867705ce1eac4f940ed93fa28a450488af082a03b217fcbe3185a071c62741cb8cfa191476381cb001240cc17f83610d170b9c50542ffa06626cc51482c11a1a147c25683891e6625b41888f81007f00fc17f467d8c8a00243ba46458396002433e8371019e191233ec9fd05ce27ca322ce5d0c8a1084378867d0cee1dda33ec6f119421012322c4210de619c43d641cb801240cc763879f03960d861628d0d0407147c5f1838919c21c220e5ca2913fe26d451384210ce6072c3788677194238b465386fd1d2a022c04480b7017215dc2be857909c6139c77180170c8906761018095018d00261b080091d8e314c0ce4373882a1a6c20f436186c200241b880cf1d8e0a8484190a30edd0d8600481af857a0676150908281db0ff41b940d38c1a0b140c2867c80130024076890d12360ff420a841f0de219dc3e4890d07fa246c20a841f0de619c437886770dde1ce47638e0711f21d6447581af122e243c05f80e501a603440ce40ed81da03245fa80bf017a258a076c0ed00121a2c3cd84010f4a0d8475d820f0cee288c37890568d173b1c07680090ce7100421086ef0de21ce433b88ad041627fc2c8cdfb134d082e75d9073035e22c2076c0091d8e03b40e58561080212b43d1896e839709bc2008bdb186e072c0e68d0d0c5503b60048ec701da3d2482887cd0582108437886770416034c068819d06c327fc32589f8833b41447c0819d0f9d082e21086fb0ce63d243e3864b205228120cecd0d0a3e34f42c8819c81db002476380ed13f627fc4d3840106c103b676382b507fa1e8428584210de21bcc33b867101da033c3e5879c81db03dc147820b037a09c404280a70d1602dc07647cb9d8e033c3e5902913511e861fe84210de21bcc33b86710f9a1e843e58dfb01a603443e7c7d514161b34044808b0ba6199c04f8be28f9b26bc32589b48f9737ec3e3d02914150026004890d08421bc433b87c70f933aec43b47c7895a144447547c19d76381c44340098012108437887c10cee1f1645185e313e5146e22e851a8f83002437886f30cee19c41b887a9819e1ea407247bf86e2033c3dece8101cd1ea675d80bf1149002616881df0f520dc476380c11df61444137800908421bc433b8e7312aa40bc41045118f520b44060811b0a21002603b80088a2306ec28887788f770ac437f47b98de219dc15087699c0e1da23dacf8b11991ece7c58e0711dd1ec615083c68f5f1b3c7c588fe8f5b40a450447aba0b23aec5cb88a48f530b4404a80910da51e9e7a0827086e702341b947a59156192c45847a38c9625a23d0ca1f0c96289a2cbc2b30b2e188a3cfcebd06e20f04642479da052281a328c29f0ca11e6e75a8f811c72140c0bb8d3c8cfb0aac0fe867c86c310541b047999f02165400d44c99f7e13223cbc5371b2e09823cacce119d614b41c4478388560c6a1e4cce10f060f2237fcca10dfd00ce01b80350e0600ca3c9cc43185205645d4415782ae303a01cc03906091bfe70a86fe8f0733848224647861a3ccc390873b0f0505960b28159186505260a48e1d1cf906d60da86468abb159c2b2838908a60c3418884cc89af135c23e855d0a85055e6158c1902ae31223c8c18d1e3509e613c8622829b002c089814c8f1f184c1fb40c181ee0364369835501811b4614980b502650d0e1028706861f0c341a383431812363a004c0090da21b4a032c30f00c91b4631f86d08e430c34390461582fa42a4675454f9842316c0ab8c0a8947185428084a281c7038c5ff45478a8e1e34643854f19191e362a5855519111e2e0888f1519690e2e6708e1d028e39441c5478798aa2edc0ac8c308f0b0a3c65a478389ba150a3b3cd7b0a8614043b3478187fe0ff4496477f941625bc37389b48efb07f47ef477b941637fc51347799a423af42e583188eeb100421086f10cee1dd43bb864b121e3b3c48c4777940a))))) (q (q (q (ReplayFast.packedGroup 6 0x7616680f701ba03640678ec7032a0624672805903ae3e840958151196a09bc5e48bdf00fe10bc75e85cb003a10fc08a8029181910be4ff89c90916260220fc4011d8e028c36283d58b2227ea1cbc00901460e5c16685311d8e03dc4ff89c9019e100415d86cf20ce1aec04286710f790e5e05183971d8e0f162008415083a1bec32983c51bf6198c4d343c58df6194c37886770cc622b21cbcf61001102860508810871b0b3407b80dd01b23b1c0c4805901820ad46748faa86e70f141df85fe84db14bc07a40a38146183c00441f584da31b20c8c1170301028e00482cd1d8e03dc0678191014607d41b9838f0c520e3425c8a7d053e428a1c6c3fd1da61cbc44e43738012028c0fa8ec706e5053607b80d901ba0164763814c8147028c0c880091d8e0e5c1ea838d071e26bc51188ab13d60b0c20a8ebb079e10ba1eac00903220e5c1fe841f144622c40e584ef05be02341ea867a883f00240c88397083d15862c98fc8883f0ff420a841f0de219dc3798671059a1ea407b4397859a03dc06e80d91d8e062467280591f42147c65a8397071a0e3c054807b13d50e5e76383fd072e18aa051c19100120b3407b80dd01b23b1c051856106e60e3c31486c51da6238a2b0c00903eb0b3476380f701ba06240fa8fa0829b0ad429481b7029a03020fac0f701b2037402c80a900ee0302051c3fd014619cc1c789af143e37ec51140a3838606540c480591f42054465a826f18862f7c0fa80a30d3112e644f8259119906460048ec70be20642232c07b01510e5e20a84b1083e11944aa419180120b3407b80dd01b23b1c1fe8191097215841b9838d072e1bfc3a582bb1aa21a2a3a5cd5113791bfe15f8ed2872f0a841cb437387fa0dcc14f8755053e0ff420a908886e70dcc44f82a10e99158600482cd01ee036406e819109723b1c1fe874b0ce512e602c8560832300247638f611ebe14d472581910ace159425c851c872f0e5c37f4755a106108415d86f10cee01323a6c2bb21051d2e1c685351e6627b2297c52f1f650b1e1638d488be314d42f88e4a8e430e3c21047099d761ed4458455d8a6a392a0b7c5350aba076c0b785668dff354445b455d8a6a1572376c2c1025a400a22ac4550ad106ae75d808d03551b0e03b817c8d830fec323ccd30bc510be21786748813381c47643d58dae38021bfce7311e9044e62781cd17c5018e6ea806300b238d40db811300310d962838ef8865b12e42b4430f9942254c4a886ed0d82221437f88f6829712240a540cd8b16006a026cebb113d00e66418c47039a2f82004c009019a00e41b240098a621004066803900123b1c288830f06fe002401c80cd009a3b1c288830f080212f479983cf0a3e386c1ea430f85420dc4067830f065a0e448518a46861f0c3439d8409061d0536003814c80730d6401c45c19af61e0a2cec5570f1908ae153877c843b08ac10e4409879e10222b0c2b50e990176199805c841316f4104443182da10c2050c2c701410bce16382f28a370a5c77b437f86fe10542b0851b123915861c8872f1389146e51682a107050dfe532837f125e07ac3b68c2e809b033401c804d1d720d961bf86c5039d01360048039009a033476383650a230af415d88fc86cb0cb41c884fb148d0cb627d8a2a809b00e4066804d1d720dfc200859d039d013601c80cd1e66147c026837f0802386c0e7c4fb149901362008371019e00e406682a12146291c49281eb057a12842888976807f0ff4361403980720d9400480cd009a3ae40e7832d057e3ae4196838d082a0ff401f88b507fa0f1a01fcec7082a00fc28d86bd0dc20fec2e0451ba0fe25d41de8956865b0e345208ec7065a26f20e7ceb907fa0e342b0879b0a360afc20a8ec7067203242e083fb1c361bc40e786770f65170637c8970839f2f4428f81cf1cce1e545f4451b871a248c33088b6809b00e4004838f071a1c24066403986ca0f3c01c84bd0b82013225ecf330c8e1214026436580120e3406684bd0a3614c41b28ec711f60e3415083fd078e0b5c20a86b9044e29021b2cec718a60ff42ce83fd09f6419c1b28a808a3712f4004838d019a146c75c8ec711f61c82397c2a121491c86362868b89f628ca28dc4bd019a3ccc29685270e423b1c1fe859d1d72314c1fe84fb0df23b4c4c688cd0a16098225ec3fd00120e3c1c680cd0a363b1c25e89b9065a28fa25ecec70c523ccc28f868b061f1de475e82d1061a0e141b88355078204043b98079097a0c3a28dc009071e0e34066851b0e13248415e84fb1461146e1fe8009071e033428d8ec71e66314c28f868b9c3613ec53e451b87fa00241c780cd1d8e146c314c2bb0c51146e28884fb0df2261a288c371061a0e141aa810100f23ccc29e847f0e4214443cb82610a360d122cec2bf1e66137628f8e1a87030ffc1c0432d844e0cb2185c6d5056617bc03e83eb0c46140c07a830b1e250e0615183c686ff0af415f892e86c310043d840d3844e1ae2066c00901a603341b089e5072227e429889ff206627f420a841d0de219dc76789f286c3002406980cd071a27bc1c6838f13d614c44f88415044e1bc41fd89e681a7034c004803903be0d8201cc3cf061a12fc79f8341007211742b440d3819a034c4fe89fb1bfe27ca069c0cd0012034c29880cd20663b1c799851f07021dec1bf875c8703) (q (ReplayFast.packedGroup 6 0x9fe1548a0e81e328442568fd9071e284c1be8a0e809b381c4b240478de6193437a864f0932129c65985e8807f104c1e3403b853e0a744494039807e00e4004803b008e0a8407887150de21bec33b86531ea20132078c6811da6235a023c03f0072002401d804707fa104c20e86f10cee1c22023c8d705c6198475d89450cee0b24378804704020acc6a18421071e2a3c29a81451a7a17ba023cebb0cee1ae4330894507fa265480686db03e221a47f48a8e80770ff401d804708261074378867705422e5c3d882bb13a5011e340834a80770ff4179803b082610743788677072e011c308820105422e5c654893a808f0ff4209841d072e1bc433b820105620a840788085008e022c100895306ba207a023c2a107fa104c20e86f10cee03c4042839704020ac40458953008e099c707408b8562062426a8ca8808f0ac41fe8413083a1bc41cb86fb0ca60a8433b80f105ae09fc15c8423017202dc379864d1942254c3c4830f12a23d3430e8f250af20d7c08d81bf1b72062c1cc82430da2011c04585ab092a17a21cbc2bd0f610d761328e0e80770804164835d128a0624654866f1be6075c01d80f7091208ba1aec2bd069713ec53840e184020b24294818b05623cb407042f385e60d2c17983fd08261074378867706ba1bec3298ff90e220f5c7b08e7313410d7673988f686970ff44ca89451c0e19fc006873715220aa47b08a8e85e70ff415e82f308261ee420e42f38df2265213dc881055a220a13ac293051208d2105c6410c3d082643e82f51285080e367890083df16046de403f807e00e20e5c26902721d3c6f9871b189506a61d4827b1b9d04162da86c881db04e43169022819707bc0d440698ba6199a01cc039001201a46d78a1514461c541c782df0de21bcc20d88b1194219c44b784051452032c4da80d50f8d032e30882b1059208047728f2d0316032c070c2670b263cac7e481030486376a065c00907a63212034c03907fa002420a8069083a1bbc37887390cee32846fe80cb20e626bc703838f0c9610144aa88f913660b340c480f70c22018a065c2c907fa105420e86f1194219dc37786e50e723aec70380cb01c20e3c20281cb01da1f0430882b3040203dc77280cf031e014c08288ad0b4e32c445241cb99ca003428f896d0dd6056c51240e192d222ac158800d198e2882065c3fd082a107437886771c0e3aec1648ca10dde1b94065838f0c961014475891910ee0ac4100852901ee062c067824301c20416133856081c3245c2d38cb1121d032e1fe8415083a1bc433b8ebb05921bbc39c891512d222ac7ba82b10402287c07b826701ae036c7078a210a52164c7e4813280d310541fe8a0f071e3b5c32582df0de224444538ca1059a10146728a130a3e003425889aa80c73e9c0704039801200e403183fd1b5e3d8406587150dde1bc439c86770f82072c6fe907304ce080417980691c723ad41f5820901e901a633b8ebb115e3f74707406380720ff400482cd1b5e107437886771c0e018c0e5896f031201a4672406387fa36bc20e86f10cee3aec70386f30c9a1bbc39c82cd00c6041445687c10416169c70b86eb040209d428f80ef01e219bc73480b7010a0a242f485e5092615dc11c85631be202a2082c18919ca147c375896b00d33a5c1588eff0209018e5088965114e37ec74b82b1031233944d58649020900e601c83fd0012018c0348a150e2a1bc433b8e070406072a034c3fd00d21c5437786f10e7219dc6fe8e071d76080c44a88770f8241e413382b3040216841ef8dbc84073d242858d1d12c603241e8849c80d336bc03480cb81960fec50040699e92142c4b28d1d01920f4405e8bf680c7002401c83fd00c6080c50a84130e2a1bbc37886f30d5219dc65086711c0e246c3ea89b51452072c4b780d50c160abc7168ca70c3a3c9408880b906be21041f4812d073a039c12580690b6e022a101c0090072018c1fe834b0e2a1bbc37887391bfa1d6c47c89b31c36089c101434b882a00241ae40cb8de219dc75d88a680c70ff40318a1514521c54157867d0de219dc6508e07194e186c4b780b70aee099c1a540638bc20ff41cb87150dde1bc439c86771942381c75d8063115e41643b18877213a032c30d907909ce13c41e2c5af022716cc2c3406380c624641ad88ea80c7105416483fd058a41e431985a10a3e044c13382b1040236f467e80d701b634f41c4805900c6392405480790a35044e4b6822702250e5e20a835d94260bac500435b84ce1eea01cc3fd001236bc20e86ef0de21bcc39c86770dba19c401c835b142a282c1cd80bf172e1b341d4827b06ba36e21adc3fd1bf60e5c4d582c906b50e5e7ba8e1704ea2e5c487435b94023d74814403987fa00246d7841d0de21b745088917144e0b1470d83d3140e147c01c839b017e0d6c34f42e395220bd446b41158ef628a2051c6b705c63e5a014c2bf0576272200ec391084100260048ec70052007405183971cb604521cbc6c50053007400480a31cb627fc1668ec701ee036406e8029039d0e367038960839f27fc45189f3082a1b0208ac9c90576073a014c9a7058610540c48ce500b23e8428f8cb50c66120c4b0401d8012028c16680f7019e0074014860f014627fc15090a3149900a6763838d0789007600483970146107c00e8ce313fe299453482831189) (ReplayFast.packedGroup 6 0x27f47c58a4a849b328433b824d0cae023c105838d121a228c10086910562007c1a5424d8d8a27e2119ca5114aa10544fa82bf06020b842ab802a84170afc1708fc30a96386a082cdfd01aa0412023c401001200e4023820b20fa1bc433b84230d361db2105ca57082a290c34d83fa835f068416d40478802011a0cdc1af0ce9011e12e824d007241f43788677008e0e347a481ce808f093483e86f1194219dc37787390df6097401c8269041a1edc4ff89fd1bfa0abc6538e2d1d2a1bf44d380b9089215dc1648233008e0a24451819b09d2082c72f890c8417183416290790d6616bc2d9820a84d3093483e86f10cee00e41c6425d8072093412e82690c2241f4377873913fe27ec1ea8f750402243465481ce84d341f437786f10e7232844ff89fb13fa1bac74a851f09c6159212ed07d0de219dc1c6424d807200244fa423384ce0fd210ec5351f7a15ec83641ef9a4608e20d7c6e51961052e6af8375029609720c9c0bd1eb5056669085251cae3af416886130ada15cc231829902b2064a0d4c0d50b6a32c20bcc53507dd034e26082690ace15a43a98503020618042c5824d07cd018e15985931d6a099c100850309ee3c4408186ae808f0ac416482670402388c7e482331e5a3cac10e810303dd00e606981a9008e00e41fe80090542018c2708ce31ece05e420987150de21bec33b86531d763d4444e8875071e0cfa0bcc46f1da61a4a031c047035200e4004806308261c5437786f10dca19dc75d8f8b068621ec7658da10a82033c0d7406385420ff475c837104f60ab475d808d0cf619e433b86d70ce2193435c86f11ea20ae40bc838f00c60b7a0bccda10b42033c54589d70bd205e412b825301ce0b6c2498c2710cd0ae6390893e855b21f44688da1071e420c15d8e6104ae226213dc3670cc22342104c1eb1195034e0d480470072002416880d308261c54378867719423aec1a18ce307fa3ce413d40d38542034c671820881a70af433082d72106034c46a42038bba14cc0ed825706e106a6023803900120ab41fe820308260ae41c782e31c560ff4209841d0df6194c1eb86f10dba19dc37781a906be0bcc3d7435f9c561eca15cc20307fa104c20e86ef0de21b7433b837d1c560d7c15c837e86bf104c1cb42039c560d7c1c782d106ce12b42109063040623c21b3c38f0c890d7e715837d127e0af427d8a6c84ff0ad413f42f385a20ad41008f2d05e620621aec2bb08763d4215cc1a901e224d2101c6fb03e6194c10140f185a2184c0784203856a080c40d827f84023cb4179427988c6142c36a82b504fe3af413c856d08aa006a156c0470072002475c82ad05720ff4209841d0de21b7433b86ef19c60d0c0d4893886870ff41cb42e385420cfa15cca8d1c56250c15e81eb185e02fc53742ad8072011c75c83fd055a104c20e86f10df6194c17182b1077a0a8c8558ce30572241408d820106950b8e1fe8413083a1bc437d86530dde1b7433b82a3215638ac1bf82bd20fe06a44c342ad801200e40238eb91c560ab449f838f05ce24c2156c3fd05721ae433b8ca1055a10f215cc2bd0d0d0aa63af826702363c52124c2b11dc9091615e907e82b300441b84047808e00e4004815907fa104c20e86f10cee3aec1fe8413083a1bc436e86770dde06a4452415985a20ff44538ebb011a19ec33b86d70de23ce40ac41af8712168418383ba82f304e47304159941e0e3c76b806389de3802026c2c10489011e154804d00720024171804706e20b4430981590312018a0acc2d1035e0ac431f8159022209ac0bc41af8562184c75a901b09fe0d9a0acc63f07fa0ae4209841d0de21bcc65086710bda09240738067035e2e6c2398c3902b23092124c83f080a20ea0d7c0671d7a17d43c3404780720b443098009008e03c60c4806306e1011e00482e300720b4415883fd0c7e06bc1ae8413083a1bcc3388047022217b407380e500ce02dc2358c091a421e4403e83431c09011e1fe8413083a1bcc32686710dde1aa4138804701aa03c440a883d05823c6415b8249016e15dc76e40f181ce039403380b701e1011e4d788f91362011c416435d941e0e3c21086f30ce20dc406780e5017e28021a1c343047106be01c863f00120b8c1fe8ebd1a4210dc77e84850036145c2b6857306e2033c15c8413083a1bc43798671035e04446528e04835f0ac413881af046a3aac3c942b9941e0ae450942e39d7200e20bccf4f02f106be0d7883e84ff118c36a8ebd1a42121403e40f197363024264404d855200e400483fd009a104c20e86ef0de21b9433b80f101aa3af42d08cb11ce6258a078ce7312a901361fe8965009a03c433f873705a20e9475c827f14250aa601c86130552080465482a90072002417183fd0826107437886dd0cee1bbc10082b100720b2c7ac835d07e63cb417981a9140a243c5038835008f0e3c02342f384020b2c13282f286bb0ff4209841d0de21bbc10082b102361b7433b81a914120d2e65086771dd5046e30982b11dca062c08d830f84860dc2171c20105620b2c4888f59141e0e3c15c8a1307e628442108f2d05c6011c41b82f39bbe01f42e8814119f90b8e1658265008e20da15cc38f05ce2802154c03900120aa41fe8413083a1bbc37886dd0cee0ae44b181a987362e5c36680bf03510ae61fe84131da10aa64b28f6701e1))) (q (ReplayFast.packedGroup 6 0x88a0ccc9e103e2422c35c86771f1627340cc89848647278427d8a4484b703ac04081f105723f0415089c305760d0a075c08105420ae419f825b081e03ac172c35d19b9096e0f889c31252297c12d86b7064503ae78081f105ca1ae433b834b081e03ac042836081d703ac83a80bd07b626741c188f286c336c41aec4f50b82357219fc33f081e020430882e305a20b8219fc2b912520cfc328408185720d74207808106bf3b1c765834d070e036c06b8d5d052233347db8cef05f2014a040c2b906ba103c040834f859203dc1a6838701b6035c6ae82910b8236c2040c2b906ba0d7c159804300bb1844207834f07ee3b1c1c3873b010233bc02e80a886bf07c416d86b90cee3e2c35d8671059203dc067900713090d760f887471489066605e81fd03310d2e4bd89c3066b02f480781fd06690d0e169833f8d7219dc7c58a44866b066435c432385aa1c8c185c2bf1299069e1a681a686030fdc1e18d5c85e70b34207861105c10b964f0908a85c30d3407b83f70e5a1cea0d3c3a1034b13d46ae85c106260b820d1c67720ea03ac1f081a483331a8c33b80ef01d6085410b83e1034606640d342e3881e18441a684f51aba0e8418982911a560c641cf878e85c30a446d842df879e12f215cc2df05c2276c15d82b885c30b7c26c82cf91360aec16742df85be0b8426c86ff152d0b8616f88df057e0b3a16fc2df11b20a7c1b880cf214629ca16fc4d905420b2c07b80cf21462322167c4fb11910ae676988d8856f07ac0f188d88327079c0c942ad8b9e0c2a154cfd51405064e150819284230b3c72a863b0a72084213fc1f303d6207213dc18b1c69033680d82b50b7e0e94172828d04f63444066862284f70fac27f87070c4208442ba4269811a22a207fc39b075503f607e80ff0d5909765358fd5131d093615784171989092e25b85070ad1082e0bb846083b3163409441cf822232d43c581d90e05064e6d58fd482bb023471f8eba80830af40fe80410ca105667f1867481e3102c2d140e7882e0e0a038cebd02b2176a02ac1931c0d013e11d8003020a00e40e7841300aa03540278e391d7a0fe42d0907d0dde1bec372865319621b3c4f9404f80aa073c00186190476083401c804e80af0f7432a404f81aa104c38a86ef0de61bec35486e50ce2193432986cf13f616b415b8cb11e320eec2f483b90496039c05d804f02ba110c191839d00e2162438f865c80ab073c02a8039134e0a8438a86f10cee2e5c4df4003839e100402b803920fa1bec329820b00061b3c4fe400381aa41f437d86530de2328433b86ef0d52178411d820d020a00e400483bd0f6e42747168ca71d2a1bf404280bb09c6112475c89f9049a13b427280f11e82243441980030bad082e01c8055039e100483e86fb0ca61bc465086770826271c4d38fc304760154082803900120d8413482da839f015401c8009138227d415d820a80af015408280390012097413d80d5080241f437d86530de6193433886f119421bbc37286a9082603940738021039e0adc1ae85ad13fa1edc1dd85e904963a542bc857d00ad073e0e789fa84f700e402a84010012041411d825d20fa1bc465086770826271c4d38fc306c23664134c511093e03c444b425d94aa270452989f5055e0ef415d86bb05a200ac841864d1d7218ec52885a10aa617a202bc47b00ae0c8c0ae80710e1e196427286428477015401c800904ba104c386823a84bb27042008979074e27d211dc95912c2073e15d8360814310a405041af8b42172202ac1050072002402a81af046610040e784130e2a1bc437d86770ca608ec1508f8b1b320f1c15e8a4707ae07c445c82010c2632a4179423b8de219dc3e2823313f23d9c4fd86f30c9a19c410082b30596046c13f8833093217ac2bb8433047108ce36a8d211d7a14ac2e6813501ea165a0e7c9f51d7229440e787471485073e16581f303e2214413f88ba835f04147b3803900120f4c0648bf7017a02fc4bb40a18a560cd202ac401001200e408281cf20fa1bec32984130c26015411d80a114c627f41508d991d8607c4496869111850286379864d0de2328433b8e95046609340508d99093e3af445f85a10aaa17a2050c6f119423a5433b8e2d0df6194c0d788bf11820ba41eb85c3014221e2126c9f9011e228a11dceb9020908ce100811b05620d2a02ac401001200e408281cf20fa1bc433b8e070df6194c650896112fe3f0c119897d00aa0ba41eb84091ff2208a119c401001200e408281cf20fa1bc433b8e0712c20a8420983c7057a080c20441cf880229544fa81cf12f23ae4528823314a6170c31b818d1176387c15e8541124d0636133820105521d7c0c68f2b0b1a08ea119c4f914a9073e4fa86f9057a338c4934105807204140048a5713fe100438a82a10de219dc3b680ee800716c42db8002820b073c01c80090466041436289a6820b105416185b5020a0f745d3423393ea0afc105c4fb1485073e119824d041600e4164825d0566080413380e1039e10041ef842506ed097601c840120fa1bc437d86770ca6198c1c6424d808e00e4126840120fa1bbc37887390cee195c12e86c70dd6073c486851f20ed09764fd8f8b149109364fc85fb14c108ce01c80090d8a27d2105cfb9001200e4023823320fa1bbc39c8dfd0de2328433b825d049a269c10589c484bb) (q (ReplayFast.packedGroup 6 0x23ca02bc057143a259c4fb82cb057203da075c24301ed015e02b8a9314b626644a48081857a07ac2dc40579d8e034c040805681a72614479808d857a13ea040c40b0df209f415e8fef126501c652f8585133900ee15f85fb09f629aa014c081005200ec031c2b31e6d00a6014803b010222a403885931d6a018c3a284f70a06226c15088df11923e2c33a86e501fe233c7c085bb01ea12ac29b8601079e09ac23888b300de204a038c029119200a4040803b115201c439388de805303ac04080d300761d140318eb5011a27dc4e18a4500520a7c7c586750cee1b9435c80ff0ca20b4c527892903da3e041368852811b03ac04080d300763ad427182b301da0b0c0468a030eca3b54499810b10b9023604682ab01da0b0c01d8e3907f202fc07986750dca03fc155808d010200ec71c83f9017e03cc33c867107d63ad428184f70b2604847c085bb01ea12ac30085ff04d60f3c85180cf079a412c18d813513d2110441c41359972076c0504121810200ec75a84e3056628343b28ed5127a2194085c2cd04d614bc07b83df040a03d207fc417035103b6040803b1c720fb475a84e300c626b43b28e3b120503ae04080d3007638e41fc8eb509c61d1452f8a79011a0aac05f80f30cf61a5450e8e5901d5034e0698081007601c450e89f7143203b44d682c30b523e5475d803b081609a433a867b0cf21ce436b864d0c6218bc1f2851f1e660e1c69e838913d20d4c18882610bd2138c1b4832506d503b676380d3010200ec30882b31dca060c4fb826900e228745068a190b4e0aac75d86750cf619e439c86950c9a1bac7ba851f122639a441c85e90926158c27181ab02c206b2038c23300e1034e069803b053e0204076807113c229e409a81e301d7253416680ea80e30acc69082ad0a5601c2076c03b053e0204164823314f203ae7ae90a281a70a7c15f80d305ad0056284840f0746162c6dd85051b6605dc04b80150abd032e1d0829080af291407f8a4e8077015c454803b059d015e01d80570195039666f80a88197259c4ae82591309015e04080cb00ae02f401d89ad03fa0a940648a031f9a03942708a1d0586179c5f640e58c1a2bac50e819f02be140c57a40cb80ae00ec4d68a1901871b9c5014057810200ec02b82a5019202f406182bb03fa096c0f180cb02ea3f4c07540cb854a24cc7e685e7033e183457a894d0a06057a061c0bd139a3f5433c86770ce21ae43288903059a307407b405784de032405e8aed01860aec0fe80410196395c5f580570d72179c7fb8a78819725243738932818702f406482a513ba27342c18fd51fde030c2388bf10cf203b403383d90d4a130c76c821880af0a9435181970d3900ee06588a912ce015c41c810b054a020401d80bd01ca05d44fb8ebb04d2102c33d86791ffe1a543388281035a138c68e844113d1039607280cb810200ec72b812111be05740654175881e14246dd859b0745032e80880ca8243020401d812102bb3b1c10e4121810200ec72b8121133a26642fd81239d8e263a090c05704e6020401d8e571d8e048c0f6844b02421daa091c86d10e217ec432403b8076259c05e88a900ae20e4085891303c20614152808102ba27dc20785090746280c2bb8df481cb22a44b3805710720c8c50c403b80ae039401d8057014202047b381750326034c0914193881e14241d18569019202f42fc8bea82eb23cc3288fdb0d71048e80786510615034e15b86b8814307b40f1881c8077068c02b82730076020436a80a101ca3af42e680f51a3e034a072c88d10fe204c46482bd0325034e1e980d3104e07b461c40d387a615a40648123089605d45f8405780ae3fa404040cb911a236c1e588ce80af020406982c90196068c50c8ec712ce283420b85a71eba02f4072805700a9068e15f81a31292266446d81e30942101c53a41a385420afc16b86b70e72385c35c86771d8e097209accb914bd032e04080cb143a253446f86510d7219dc7c58a788077253446f8a1d03c60af401d899d0102194435c8cb90346297c0428509187a355c1bd40cb8daa028475e85cd026a03d419640818196020450b4131869a411a076c82703fa20ba065c0811152020406582ab1d96033c07640cb8102032c0988913041e27dc154c40f05c904c61b880cf01020aac076d0a31405032e040861105e604c406589f7081e03b40ccc2cd1d960d3418082e081db02041798131019606644fb40cb92ce0a9406589ad03fa338c50e860d0586056475d40cb89de259c7b38ec7143a09a45068ebb082e19d433d87390d2a032c076883882630bcc0408967054a244c0c2820f13ee0cd44d681fd05821a8411585770262287430686ad0cea0aa2098c40f1d7a36ec1d184fd02610cd604082f31226083c4fb840f1ece0d3a191c0c314050bce191808112ce09bc50c8ec705e50c8e0408967017a409a02bc0570cd90ae606782b885e7283407f8a028187160c0618fd519a2391a0d7c60d0e721a5c35681af0c5d0ae62058054856f19dc075c5e31d762912040c08101d62a5c15f84fb14e503ae075808105723f0452c425b85760a7c19a40eb810223644a386510d7219dc2f18a728103020416780eb0572020445e8199881e0d7a075c08110fe0adc3a388c881030a8415c8611010203ac12d8323081e066466e850f05e60d3427a83f7073e) (ReplayFast.packedGroup 6 0x1c475c82d1009a3af404680d301c703dc0a783d301c32f9461881c7203d034e75e85a11a42121404c82b11d8e172c2808f4104e20af406981eb05d230bc35b86b9017e1aa470789d110c207ec70640d389f629ea046c2bd153e07ac61780bf14fd0136069818d0132038404682d1057a038c0f582e9185e1adc35e80bf0d2e1aa4370871510b6272c096834d01ee0e1c067851f1de20132071c0e303ce219c036883081c70af46178cfb017e1af4370871514d9038613581ce8137026404d80c081a702341508401057a034c0f58c2f05b21af405f86e10e2a29ba069c03f151902367c0848f01320b4406083190a260bec6e440719d72000c06980e308020af40388413011a03a45364071857a0bac070807081d3387c46340e3857a038c15082d90d7219dc03884130d61038e0f181eb11c103860f1820881a70af416880f701ba036414882a105ae1aec33887be815f033405740d1881e145466e40cd819a0aa402740cd85663cdc02740af809e02bc064c099056213d46ae84870ece030e04c850d06f60d9405ccd2f015101fe15080c280d30af41a683870a3e009c04f81eb0e32238a013c401057a078c0c28651185e1adc35c8697017219dc6ac8c6f00fe009c03440af8542020405788e50006030e38c80b58a3e13d2057c04f010213d428f82a10e32239c05788d7213a2332057c4390971027e16c8c2f0d6e1ce438e80bf1199020620082bd03c606143288c2f0d6e1ae434b867718de009c04380b900d2147c27a804e80d307440e980fb00d101d60f5807188021c12037c40f1c7101b620982bb070101ae04c850d0d120722032c40d0941015e299856680772eac5d8402980f201d400c400580523ac401482b50c22001401d81890cde0b3477f85a503ae3c8c02c805f1d9500ee0328029000a00ec7a480e100d60334036800d00e23e1402b812d1eca30847208f7c80cb01ac0148005007603840098147016e3d24066806d001a01c477a883910a603c4438405780de20e201dc06b0052001415a86111f0600ec285827908c6113410f83eb00fa015c13881490102027c057828f037a024408080b500b2029c2b2856900ca11f426640af8a5203dc0c58100813f17641e9809f13aa31ac6a989dc8103049c69181b9051e03da02bc07d00ae3b9203ec0951ddd015e0c582c901d500ee035800d007609c402b806d0102027c6148ce11ca2051c779805f079a001c5d480af01c5015e00280291f061de41e98c38807700140148f83056a08041648f2d025e015c76383d3007631b405f822917ed00ee5018a79007629d202bc029000a3e0c10082b505923cb409786111dca062c035800d0c4618940d883f9188608e405b805700fa093c07b407d8592153c0aa8d8b006a01f202bc83910e20afc02b409f8bb22a141e98c6a810301c4036812d10721d1c42e407d8486098a037c4fb10b901ae0148005022201ac2c9826b1e2a01ba035c029000a044415a8f8300d6142c2318f471e823b142c78f2d013e006a035c00500520444035807d00da01c47c28081019227dc501840b017e030a064c6cf09f61adc53c8f7b14e5030e02b8a1d142e280c2d48b990e7a1cfc33b86710d5619345cb80e90bd209dc123407d82220ad4308820105923b941328f2d1bbe01f40a0859f1a7e12a40bd406b9f06044415a806b05a20fc469080f702e21de431083190e5608140f7409f895e029c85485668103286427d8a7480e3244c4998f0109f501b64d68f0100d901be65a826b076a06746ef406d89f62732035cf8302220ad431182871d8a163c79686270c76121400d400d801a09fc4a381e710d5015e27d85a314f100364898a1703d220e2002c00500d6259c0148189001a26b402b8a1d211a0b34506814d03ad01ae002802900d6084400689e100da13ec4c2406d805200140358211001a01b40c482cd03ae04ac7c4848a80db2784036406b805200140c4800d04de01ac4f0806d059a01bc0eb8999133a05342fd898e80df07f414e8b450bed01b64ae8585138501ae02b8004801b003401440579c5600a2002c02900ae01c4489896713ee26b40fe80050a160a9c05e840b00d6280c2318d1d0aee27a410b82f10d4e1ad41d6406b92ce26b4014850b03fa0b0415a806b143a183405e82a71ffe03bc08486751f9606e2035c279005100160388057135a27dc0408913013e28744b381fd142e148431a8a0d0c1a102c05e82a7058200a47ff80ef0cea19e435686a5030e08ac22782df0f8606544f48a03054e11c423b806d00de01ac06880050219027e06680288103015c03889ad1432030c4b3407180e2034a034c05100d2027a038c05700520ad403880810a16336c3118d1d017a0fe42bb8e070cf21a9436f822b1386273420189b6810301c402b8029019a020414e8f0101e603b407f838280e303d402b826f1e0202f40648beb01da0a740388bcf039a355407fc3db0df103d602b8f0101e603b413780c903d61daa02bc0570052142c15a82c901ee036c06b8059037606f40548037026501c6014837d00e1015e02b80f5142e244c4b389f7017a102c83d86750e723b1c7b18a0c81eb015c15f80f301ea03b6076892881eb07ac16d86b70e72389c7b183db201a048a079ca590b0a265a02bc05701e63d9c50e40f39ece020652f899d129a020454b40ed8b0a)))) (q (q (ReplayFast.packedGroup 6 0x348c5fb80350512398c0ee804f07a62f940a881c31aba3334000831700f619a45db865b0042379201ac00907620f4c5bf820d00060b340308299009e00241d883d30bb232545f2901f041a000c007815109ea075423c8c30801f08340018ecb009e003c1068003059a02bc028828903ae077402f84891f4208bc06b8291007e02a41218fc5099600d404d823680a3003c00483b1041a000c05782cd07a601a45bf820101b6035c1638291031e02a41218fc5099600d404d8238801f00241d8820d00060b340e1861105660f4c5f28ecb000219ac347800f00c232a4034400f9d962f941598611059a070c11e820101b60b1c06b81451a86063c00c800f1b22093c64a8c3100a204da034c27100d1011e3088046811b045c7e38702810304f425a817e80d31cac7c98061852602c2004c04f041a000c798804f00d20204004820d000602bc04f8061012e024c02985d9203e023464a406186b2070c5f28bcd16fe32146ae8ecb00c213d40218001199a0fac3338665062e336436c83930172324c1bd85530662324205ccb7f06da18e463b8cab192102be1668189056241dc04c8eff0b49027e034800907a5026e0e28fba811b1bdc38081f10c7900261068003059a002407b8ec701ba0364148803f0da6023432f827118d90236106800300120a44047803f077e197c046408f83120ac4744408d85220f6417c802906f63ebc1a24081841a01d6671800280d3013c308820d0006011e207804386be066201fc18f1a3500e621684290bbd00be0178cce804f184420782e3034d005601480a88007000c00a802711d600e4021806f123200fc48a804300de24640238877121e42740348910808f023c39a82dd0bc6243a021c917008624646ff890e80871004021891b01a2105443b890f0c8e1072021c047008500e601c890c804f3ae400a800311d6041403a89110802246c20a907d0de21b740138919056614243ab85771cca243a03ac075007e246203ac401123601bc48b8dfb1d8e23e201fc91b082a009e175890e802b00540138003007e25a4040807501323b044b6807512c64274173896507221a0c4af4081910e01d4023896512c60aac2348714807f00fc00a40758072258201fcf99009d0056013800312de105403a8027000604144b7801512d2195c3a086e10e2a00fc4b24015804e000c082896f002a25ac0408965094a3dd2040c027000625bc20a8105007e01d200ac415002a01d64b182eb12d9013663b8c911822373463f4027804e000c026406985a200242478f8100d2165418c404d85a2013c07b834d070a01d46b68047009a18ea03ac04f09ea14f416880f7069a0e1423f8075010205cc18a40819f021e640344075809e097c1a68385060e0b4407b80cf1d72077c03a80810e2a1bbc37886e519421204452808f1411020650988a714023dcc37440759442283c84e8a0480e320d441b909d107d01b623483fa80c7066c5cb4027819a04140018027058a100426e84f4804f100408a8027145213d46ae851f0a5a125c0618a0b1162427417580bf1d9e28541f186750cf210e47c086970dbe26d40bb80c507521bb425b82ef10820464233402794520d7427a8d5d0856121c2a184df004e372417e8a0b0606427416f8a14804f288c51488b1011e1cd416e8ecf1415000e2008003004e018c478871519a61eca031cec711d209644774027800608ec001802700da018c20782d10c260d346ae80f705c20fdc03080d705da0a4421680b906f101b601382e3004e000c031cf9900c601b415e807103d60ba461786bd098e13ca038c991213a261a036c2bd1326267c209807480c71a0c15e806300da07ac1748c2f0d7a0ce4370801c80db13ec4c3406389f6262a013c105004e0a84200800309ea147c031899520fa334c3b4406385421c62013c027007f103c308834d1aba0e8418981a505221412013c0031aba1a0c27a851f004e00fc04c805d06ba10ac05c837a80bb0264286904d039100fe4458891112610541754003800600fc027805d05a2018c75e85e107a603dc038825318d9018e023805d80c60aa4362805d12a5018e362805d00c6254a02ecdff127500fe027800300ba00fc036808105a2357402180f7060e033c038818d011a1c5437786f10dca328424089351272023c43d408d927e250c498887d1f1633240474071811a1c5437886fb0cee194c0388422811b11bc27d893080db3ae401fc06d007e0b241ae8d5d069e03dc27a84870d7e035c18a85430522137c1bd8e3505f2090a01fc03f09e901b6036808192821c5437886771f1624da036c06f09ea020428f806c810313d429384971aba0b24100826701ee392406b80db097e0a44300810f05ee040a036c40118a6386c4a9890900da251202ec003008e0172038c0bf0d9e23fa034cd5d0622140404d405d89ea3b1c01fc51f18a6100470d84fb1275000e001803f009d010e20782b305a2184c27a82e10426010c65f805c807f00fc16885e11d7a011c071404d829e0382023cebd05a2357407b86831b0900fe082803f019204141508068807f178401f80470132143484f837b1e8215a423e833d015100fe02382a100e20af4200804d03c61b1401f88d680e30a8415e8401009a078c27a8ec70a3e386c25c404d857a13d4040851f013d000e057800305663e6c02740038006) (q (ReplayFast.packedGroup 6 0x9940008045099e316a0cdc00501e9007e14a801f046106660fe80bd0429065e09382f501e1065607a80f1077a03fa0c9c6cf0d72089c63441918b3a151c2a88559192d063e06284eb0191003604c837b1bc64242000c0010019028600080a0800b0004002418d80020eca022c0010089061e0008f0e830300044f0417f80023c020bdc001072905de000887e82eb00044a5417380022a520b8c001153105ae0008a5c82cb000452d4161800229aa0afc00112050576000895c82ab00044e14151800226da0a7c0011359053600089de829700045174149800229120a3c001139905060008a02827b0004499413b800229da09cc00114f104de00088ce826b000451a41338002293a098c001141904be0008a82825300045434127800227da092c00113d1048e0008a168243000450c411f8002223208cc00112f5045e0008984822b00044b3410d8002265a085c00113310416000899a820300044ce40ff8002226a07ac00111b903ce00088bc81e3000445440ef80022362076c001119103a600088da81c7000440e40e18002204a069c00110710346000886e819b000442940cb8002211a064c0011251031600089468187000448940b180022522057c00114b102b60008a72814b00044ed409f80022a4a04dc0011475025e0008a1c8127000454b408f8002297a046c00115390206000894c80ff000446f4079800228da03ac001147901c60008a3880df00044b9406d8002247a030c0011165015602a81ba80630afc01840558d96114c0be404f8002286a026c4530d9501261508f8e808f04b460f403b850a370201cc0850b8d00d60008fd1111900be01d802f19020c9c63a402f865631c2013c51f1a41007620b8e2e80070624158808b08ae06da000c0010006105401382af00da013c00e84f50a3e1c644b14003803a009c0018049009e0d347658385005e26540619011077e025c32f81f4805f012484e898c804f00bc027801d004e01fc4b6402f8006013c00e8049008e268a00ec401003a000a013c04f008e000a00ecf8900a9000e01a8049020a00740308003080200bc0138ec70eb600e437c804c805f00d40248105003a018401780391289009e48882bf0dc500760308049020a007420a8003006a13d41ae851f004e0a9c6aa804c804f0124082834d0c22103c1fb8399004e04c4498891105de094200ec061000601244a78035020a39cc4a286770de20074341892280c301240828061058a000c27a851f09061c72030c00300c202b41ff8049088e282a030c049020a000c01a84011ce602f433c86770dbe1ae41228a2914162854308840f00720d7424640278072009a017c049005d01360018919015a243a01fc5c3007d012603a82d108023d7402a403f8596357c0a583751a1e14942608f09025100e620786110a0a0d3472680ca806b1c34001402f800624ec7fa8952801316d4004402d880e3992012c29d1d85006e04a808e802b000c4794013812209ea007d02b03422efa004c5f31bf90006027820d00063cc4000400786560c8463e4001841a000c671820d00060b3400080070402099c71984391d96357406b8e49052200fc00a40078036000400380b1041a000c057826b00de0b3404080091d963eac030872b1a4630ea004c2cd043608846df84591e0e350c0074007816208340018001003602bc13580090bfe009401c80071e863b2c7d58205051200d2003c66f03b60a4c1448d89000e004c01740258bfe09ac2f082cd041a3e0407b80c306e617147d48ced05260a240528051023e0bec016804c801302c410680030002006c135806f0bea02341e880091b2a3572007c51906f5002618b80af059a075c14982890012029c2658079001d002616681d705120a4c05783590152025c004800f9ed208e2004c02d044a36fc7228125087e0124004802517722ef4236800e804b01c463c8025186501c62ac807110be18a427d400980122f8a024cc5b17b22e8c6278049188902361068003000209ac040c2cd01ee037406c80c31f520a4414982890152014601b8d9e805b2e740b2901718b5006e1068003015e083400180510002006c26284b3005a0f4404686030bbe0204049816b1ed208da049c205059a075c1448ecb1a4608d2046c0010976083404f80028103025c32f402d800212ec10680031f02023200dc051041a000c0008401059a01a4061801b0c1218041e885a100f61194040818102fe177c00f812b027615c407b8085041a000c16680cf005a0dbc14d8345060e024c20983bb19aa41f2049d03f082a36bc73b89d8803701a403785950b1a026c062813d014a177c00d860707a201ec09d861708ca0604049822d08a103160bf817b014e01ec82640c3859a03dc06e80d90da60a4401f406980ee0642028c20d000602bc000820d000602c4765805101861cac6918068818735741df873081730a4c1448fc880a3182430083c100721cac02840b1841a000c0008595013f1634046c22309e901a66e2823680a3348c20c40358e56348c017c125047100b60308cf70469008601b8dea8003013c000820d1e62000a007cbb9172a2eec5d68bb30aa600ba004cc8f18e6322c61684450059000610680031d960834001800f0012338c0004009827237cc06d826501ae063c0468018800300241d883d3041a000c00782cd0e56) (ReplayFast.packedGroup 6 0x13ec09e404789f602b201ecec7001606040018005007a06a40d1403d802e3b1c0058181007a15740bb80c9014232e201ec0171d8e002c0c08005007a02a403b804702ea05dc064801b0056068465c4047859a3edc369403d802e002c002808500360b3472f85351cde0a4c144803d04d605ba00dc081006205d200bc005001600e47638181041a01240268055003600141508003008e1adc35c87390d5a19dc650847501f6329c7168e950dfa02ac05d84490ad6005c07f81ff09d2109a00bc0fb047e148c2fe80170e26021c04484d280ab002c7638181030a050a026c0050336078c0d54049830201fc0f180490271006e0058ec7000a0a840c080470d72328400d840d0c3a061c00280470d721adc34b873903860604026851f1cce1e540da404d8cee38b404281c30c5e07440f381e3015203fc07080f300e616a4113879501d209ac611401b800a002c76380470d7219dc35b869709ea147c0e881e30035011e328819480731834305808c806f09c46144027822a05047fa804e801b092c105400b9d8e053c002804f004a025c01380c30072002c07881850a3e0abc0a082c30c1a2e5c33a87390d5a18bc12090a28017000c09180390a4e0034005831301ba1d8412585ba8017004c0018123007214b4763800d004e030c21a814f19d6002c02c8019015201dc01b80d3037604b424881531805002e0098003024600e4296851f000a013c1578025012e3b1c0a782c300160364369828d050a0a3c72780b703ee329c79084e30cea19e42bb81b90e721a94084862f0332168408a87510ee100e6763802701860e2467081b4804f000c0918005009e14d483b8f31032d00360908005009e0abc01280971d8e053c2d4800c804b000c2988122801b37dc0a040038006018400681bf01e1000e030828300c200340018177004a33ec35c867700373b3c076400d80360034030800300aa049c08a84eb0e2d006e0028545001a0694006800300c2006c0308003001a011c15e802700c2103467d85d50d72138c33b807d18de021401d80c0804f009c006800300c200e4151804700360af419d808f01ce04ca00dc5450035011e2a281eb0037063c00d40398186049c04b824d0261009e03080390006011c0308003001a00e402a840d009a05fc19782b10006013401c817f00c20a8c00685451e8206f400081831c420b540c784eb0d6e05540668697025a009c0e8404d80720b44309800d00060184026805500fa09240c580ea80ab1514206801b031e13ac0f581b0809b00e40018061008f138c00d4039801a000c03080050a8a049c2758039008e013469086cb08b607dc05b80bd00ca0452026c005009a117c3658d20809b3484026863f000a015403382af08e20502026c63f029e049c061800501a600040968bc11a421b2c026845d182e0d8c0ab40478072000c0488095061e18fc69081b3001a00142a2800301860134053817d02c6034a01cc04700c2003401c404783760184006812709d6000c2a28046801b0184045800c808f030c0fb80bd022a3d0408d80d30002053c31f8046801b003419b81408117000c030801b09c6003200dc40d054618740fb801b0e6e02dc32982e90d9e0f5c0af80e300870994184401b881a0a8c30e81f70e6e02f432982e90029000e0ac808b19c60184001840d0086023c00d84eb0e2e0402021c08b057e01846718159081a166427d801b022d000e76582cd0312075c02f90770a7e004c1518005013200342518003031a138c02182bf07f218743428735022e0b747c5415981160714671807f057e050e27d80ec8117338c04b808b029e0b0c0e280f120ee0b340c481d709120184157840d0c163b2c009853b1f56017c0a1811509a2000c01cc039024d050e0fe81591c0d022e0e280f1059a06240eb80612022050c0988ecb01ae095402c808b022a136c0a041c580c213b467181c5081a07dc70f82bf017e04e20e2c061037f1ba439a82dd1d9e05020d8d00d02310186002804f00c206c41b882a11b4206fc73041b180c20b34002804f011a3b2c06782a1036207c40f980f501a241dc0c48ff90a3e075c0a6812b0916355408283db003506c6002804f0542023415f81b080c3001402782a102ea0af403081b185b21ae433b81b0837f033c2d0812b04ae39dc0a641b789f604ea0d8cf8b027506b60588dff0279014e27d811680373b2c166818903ae017c009801b0006014c042818120cd003604c8d5d01523724199800c8357012409d41a9830e00aa0d3c31f17690696091804f024e0504275832880f3008c03c402d9c0615fc39986df0059068e0028172833f169c065c2bf1e690196309811b206e0922012c02501e207ac0bb4061809e07ac0ba402583ca07c40614023800a026c011802500da0b3403280610312075c0958125081a067c03a8371019e068c0a886911ff201bc06581f32019068e367848b0d72372c037419f8312008c002809b033e054436785990d723c9403781bf0f75067e002809b0d2206762cc806e80cb0494002828301350096002802502a20494160804589f6052a012c09b004a0114092840d057a0ba470f86b906b60182022c06f024a07ac15e8064804b026c038804500de32f439b8653004a0492022c045057a0492022c201013615140228125055e3b0c1db86b91c1e0ac403040458386))) (q (ReplayFast.packedGroup 6 0x31c79e8019003e029c14883050021007e79e804304ca1304034820108ca3924181804d003e346c1bd8703021e05a467e401f8822007c1ab81030a3a181467e81d90041007e00f856f04ea020a002c005009e04ec75c8727011900862b180310001003e009800f00720a84164800b000e006c07a808d025205d4022802303c619440c2816b02e21adc27a82670a3e00f200dc00700360b2407b80d701b61034010802b00820b2407b80db01ae10340108007001608342718029007600b417a81e3019100b61328009059203dc06d800b054204dc20b802301d2130403485630486147c1aa8633070a1cf466686771e2e1192014c40d05420b6465b803f0d6e1ae422480fd0cee2e5c01480f3026e139c01183c51ca500a615082d90d7219dc5cb86b701fa103465b844905ea13a40c281330d5a008c729856b02250086003800b09ea35741488ccd01521194199803b0e160dea009c2c9001e002c01082010562004c00380f70036036c06b824300b201f405484e3005e00a401980511b5200ac0168c548043003c010808d020a0afc029803680430b240078013000e03dc00d80db01ae090c02c8021093606ea029c00901320174232806a807f032465c8176805b05d40f380d0801f001c0078005009e015c0ba400f9ece003c01681151fb20482016cf67005a3f5c7ec867701621ae4122402d9ece003c00a810b057a40b408b400f801200fc02a802d00b6003c0bb80e9057a40b4076400f80b600fc0d682bd075e003c0298164801f194435c86771c5a02140f182bd1d8e0f4c61c8265005602a4265800e80b7001407a817503c60af40d5402d80aa00fc002804f20b23b1c016812080ab00fc0028055009e04841578ec7005b04c4016814080ab00fc0028055035a05d202ac055000a015e15e81b680ab0af4150811b0d1900fe133803e80a740b40a4401d80060072022c005009e05d433080f4808301fc17a808e803f0a2c00f403d858a06ba01dc0a102ee079c07040318322151c02085470a9a154c62e402f80ee01cc00c4011805e0d24022400780163b2c00383d10022001c1e8800300020f4c25f800501ae072c798853520ee33e47af8179070e3ef40a2803d1d1a081c010824f0172009c018844b00750046008872b00060004798853520ee157404e8464800f000c0008c6d000e3ef2026c31d008b0494022804d00ea01e4101806d057a3d9c038800500a6026a022c15105760112026c00b009a001404d82bf054604d420b80cb1aaa16d428f81510592001404d80f70712156c724820100dd014e816814a809b01340a886cf0d6e1ce46fe800b02690136002809b009a01c4133819c809b17ec7638134802f02f400b4023882e067a003c00b000d00260018000800f001c0e08d070e4a0d241278ce1000600040728cf8800f0024683804d068e001c0114009809a00240008d07049e017c02981670ace015c30a405380be3e7c6768d091c810026683804d068e001c127812b019e04d40a8800900e90136683824f00be05b47b78f6b08623e7c1a880b320ee0d040018005000219bc2b1829706da3a1a003cd07049e0c5c003816d06a1012e0cb804e803b0014000801d011a14c40a6804f02520a8406a90a3027500760a6804f001604a420b85b51fc209dc06540018002002c09740018346048c1518001014a035485180ac800300047b380528003024c000812300b6068a000c1a302460804026804b013e1f940978001018a056c07782f5015e007415f8fc10125007609181a30096027c100804d0fca04bc00080c502b603bc17a80af00aa3f04100804d0fca04bc0498417016a18ca000c1230402013415e8055000216842e1801d0125000609182bd03860b240d1840d009a36f467e80db00c2000473f8cb70aee1802030c04d059233f40958dbd01b6035c09182bd0346018407782f50146078c0c280af0d2e02d40e8406180b2073a02ac1a30e7a1ce470780a3056203ba026c123009a024c0d18055013e099c02dc599021901560268123012617ec763812e80a7027c025c005009501361b882531d79012e0b98dff015901260058eb90262105c04b4047801604c2003cc7b000e069c5d7404198ae152462c403d81a2038417a80cc807703d47fa80ec8063041408f82f50231009600d80c3058a025a00dc2bf057a020200bc0bf022d002e00b800500063b1c00580250036068c0a681050a6200e401880378b0a05aa018cf31007a05d402080f4803700940058ec7002e156c00d402580163b1c00186290a62060200dc15d0576014a00bc01b002e3b1c0128ce302fe000c023401b8a62005e001800b1d8e060400b80130036024c0d1803100560214271803b00b5006e00b80131d8e002c7b0803d009200dc088804b003601340da805509ae3b1402dc07d0da501560888f030d86029c3c286d2809b3d847638ce10e760f641e4404b898209ac7938ea700b61e5201bc017007a3d84763800b071600dc7c0804d09560c442e2804a809b004c15881f9020e04740dc807d051e1b4a01bc01b006e09c484b4049802e00f47b080031d8e002c18b830d086a006c024838b006e09c417f817b18cd0126186807b09860d140548cdf0ad1006e002818102be05d4064801b0056064c04284e30f4d00f6341805c802f005c763800b0302000c01e80471e62) (q (ReplayFast.packedGroup 3 0x140008007004a000c004800b09f6051a005cdfd001613ec0b04009800a053c04b8dfd008d000e002801d055e000400380250e7a1d0c33b8653194e0b5c05f81408003000c75c8000800b002400680050c32009c75c8007004a003400b8005081a186437c8ca7002a19dc33f86b90e6e004c3288034801b001430c800d04ce003c0a08dff0241003600380111ade036c00c8eb9000a3b1c3a482c901f216f42d08d6f019e0abc305800d003605040248063026100666ea87290711004616480f704ca080409f80050c32182c75c82c901be035c3a484c100d2031c021801107a21194148801b0095004613284c100d2) (ReplayFast.packedGroup 0 0x2001c01280030012001427d8138800b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22476 : (runProg 6 (evenMask 217) (s22476,get4 s22476 0) p22476).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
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
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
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
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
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
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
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
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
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
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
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
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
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
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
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
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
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
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6215 := (m.poolC false [9, 53] [60] 0 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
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
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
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
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h14 h15 h28 h44 h64 h72 h76 h79 h80 h88 h103 h104 h106 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u103 (R u79 (R u72 Z335 72) 79) 103)
  have u8 := (R u72 Z353 72)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u96 := (R u80 (R u79 (R u72 Z811 72) 79) 80)
  have u112 := (R u80 (R u79 (R u72 Z812 72) 79) 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u109 (R u103 (R u79 Z2423 79) 103) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s22476 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4686,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u93 Z1281 93),(R (R Z5732 u96 96) u106 106),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z7489 u88 88),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,(R Z3100 u128 128)⟩,⟨⟨(R u65 Z226 65),Z5427,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u29 Z1477 29),(R Z5852 u106 106),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2604 113),(R (R Z7797 u44 44) u104 104),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3488⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5526,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1761,(R Z6360 u28 28),Z1761,Z1761⟩,Z2770,Z3771⟩,⟨⟨(R Z1041 u88 88),Z5624,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u103 Z2015 103),Z6656,(R u103 Z2015 103),(R u103 Z2015 103)⟩,Z2959,(R Z4402 u112 112)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5341 u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1344,(R Z5748 u96 96),Z1344,Z1344⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z7577 u64 64) u88 88) u128 128),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,Z3201⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R Z5454 u96 96),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5956,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,Z2650,Z3563⟩,⟨⟨Z930,Z5547,Z930,Z930⟩,⟨Z1825,(R Z6460 u88 88),Z1825,Z1825⟩,Z2796,Z3854⟩,⟨⟨Z1111,Z5649,Z1111,Z1111⟩,⟨(R u109 Z2122 109),(R Z6823 u88 88),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2999,Z4462⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5372 u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1376,Z5788,Z1376,Z1376⟩,⟨(R u49 Z2523 49),(R (R Z7641 u28 28) u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3317⟩,⟨⟨(R u12 Z475 12),Z5478,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u29 Z1564 29),(R Z6056 u88 88),(R u29 Z1564 29),(R u29 Z1564 29)⟩,Z2672,Z3620⟩,⟨⟨Z971,Z5574,Z971,Z971⟩,⟨(R Z1865 u104 104),(R Z6524 u28 28),(R Z1865 u104 104),(R Z1865 u104 104)⟩,(R u103 Z2833 103),Z3885⟩,⟨⟨(R Z1147 u88 88),Z5674,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2225,(R Z6959 u88 88),Z2225,Z2225⟩,Z3031,(R Z4531 u96 96)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5400 u106 106),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1411,Z5811,Z1411,Z1411⟩,⟨(R u113 Z2556 113),(R (R (R Z7684 u64 64) u88 88) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3359⟩,⟨⟨(R Z562 u76 76),Z5504,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6148 u71 71),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2731,Z3713⟩,⟨⟨Z1002,(R Z5599 u96 96),Z1002,Z1002⟩,⟨Z1936,Z6588,Z1936,Z1936⟩,(R (R Z2888 u88 88) u128 128),Z4322⟩,⟨⟨Z1202,(R Z5701 u112 112),Z1202,Z1202⟩,⟨(R u45 Z2300 45),(R (R (R Z7145 u44 44) u71 71) u104 104),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3052,(R Z4595 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4714,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u93 Z1293 93),(R (R Z5736 u96 96) u106 106),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 Z2337 45),(R Z7506 u88 88),(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R Z3104 u128 128)⟩,⟨⟨(R u14 Z256 14),Z5434,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨(R u93 Z1486 93),(R Z5856 u112 112),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2614 113),(R Z7804 u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3498⟩,⟨⟨Z883,Z5531,Z883,Z883⟩,⟨(R Z1788 u39 39),Z6412,(R Z1788 u39 39),(R Z1788 u39 39)⟩,Z2774,Z3794⟩,⟨⟨(R u93 Z1070 93),(R Z5635 u106 106),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R (R u103 (R Z2028 u71 71) 103) u104 104) u111 111),Z6680,(R (R (R u103 (R Z2028 u71 71) 103) u104 104) u111 111),(R (R (R u103 (R Z2028 u71 71) 103) u104 104) u111 111)⟩,Z2971,Z4417⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5350,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1349,(R Z5752 u96 96),Z1349,Z1349⟩,⟨(R u113 Z2506 113),(R (R (R Z7587 u28 28) u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R Z3208 u128 128)⟩,⟨⟨(R (R (R u72 (R Z402 u71 71) 72) u88 88) u104 104),(R (R Z5459 u96 96) u112 112),(R (R (R u72 (R Z402 u71 71) 72) u88 88) u104 104),(R (R (R u72 (R Z402 u71 71) 72) u88 88) u104 104)⟩,⟨(R u29 Z1507 29),Z5992,(R u29 Z1507 29),(R u29 Z1507 29)⟩,Z2654,Z3572⟩,⟨⟨Z934,(R Z5554 u112 112),Z934,Z934⟩,⟨Z1834,(R Z6476 u88 88),Z1834,Z1834⟩,Z2817,Z3866⟩,⟨⟨Z1118,(R (R Z5656 u96 96) u106 106),Z1118,Z1118⟩,⟨(R Z2158 u44 44),(R (R (R Z6838 u28 28) u64 64) u128 128),(R Z2158 u44 44),(R Z2158 u44 44)⟩,Z3006,(R Z4487 u106 106)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5378,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1383 u28 28),(R Z5799 u106 106),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u49 Z2527 49),(R (R Z7661 u88 88) u104 104),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3325⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),(R (R Z5489 u106 106) u112 112),(R (R (R Z508 u76 76) u78 78) u106 106),(R (R (R Z508 u76 76) u78 78) u106 106)⟩,⟨(R u93 (R u79 Z1591 79) 93),(R Z6076 u44 44),(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,Z2676,Z3639⟩,⟨⟨Z984,(R Z5578 u112 112),Z984,Z984⟩,⟨(R Z1870 u104 104),Z6536,(R Z1870 u104 104),(R Z1870 u104 104)⟩,Z2843,Z4262⟩,⟨⟨Z1155,Z5679,Z1155,Z1155⟩,⟨(R Z2237 u111 111),(R (R (R Z6991 u28 28) u64 64) u128 128),(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3035,(R Z4538 u96 96)⟩⟩,⟨⟨⟨(R u12 Z149 12),Z5407,(R u12 Z149 12),(R u12 Z149 12)⟩,⟨Z1448,Z5816,Z1448,Z1448⟩,⟨Z2575,(R (R (R (R Z7711 u28 28) u64 64) u104 104) u128 128),Z2575,Z2575⟩,Z3385⟩,⟨⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),Z5509,(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6184,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2743,Z3733⟩,⟨⟨Z1018,(R Z5604 u96 96),Z1018,Z1018⟩,⟨Z1948,(R Z6608 u104 104),Z1948,Z1948⟩,(R (R (R Z2892 u88 88) u104 104) u128 128),(R Z4342 u106 106)⟩,⟨⟨Z1208,(R (R Z5712 u96 96) u112 112),Z1208,Z1208⟩,⟨(R u45 (R Z2312 u13 13) 45),(R (R Z7226 u64 64) u128 128),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,(R (R (R Z3077 u28 28) u44 44) u64 64),Z4614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5318,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1316,(R Z5740 u96 96),Z1316,Z1316⟩,⟨(R (R (R Z2381 u78 78) u106 106) u112 112),(R (R (R Z7551 u44 44) u64 64) u128 128),(R (R (R Z2381 u78 78) u106 106) u112 112),(R (R (R Z2381 u78 78) u106 106) u112 112)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u72 Z276 72),Z5441,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u93 Z1492 93),Z5862,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2626,(R (R (R Z7822 u44 44) u64 64) u128 128),Z2626,Z2626⟩,Z3506⟩,⟨⟨Z920,(R Z5536 u96 96),Z920,Z920⟩,⟨(R u103 Z1808 103),Z6428,(R u103 Z1808 103),(R u103 Z1808 103)⟩,Z2778,Z3803⟩,⟨⟨(R u93 Z1083 93),Z5639,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2047,(R (R Z6708 u64 64) u128 128),Z2047,Z2047⟩,Z2983,(R Z4427 u96 96)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5359,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1354,(R Z5770 u106 106),Z1354,Z1354⟩,⟨(R u113 Z2511 113),(R (R (R Z7617 u44 44) u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u65 Z446 65),(R Z5463 u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1531 93),Z6008,(R u93 Z1531 93),(R u93 Z1531 93)⟩,Z2662,Z3595⟩,⟨⟨Z954,(R Z5566 u106 106),Z954,Z954⟩,⟨Z1847,(R (R (R Z6492 u64 64) u88 88) u128 128),Z1847,Z1847⟩,(R u103 Z2821 103),Z3875⟩,⟨⟨Z1128,(R Z5660 u96 96),Z1128,Z1128⟩,⟨Z2189,(R (R Z6856 u44 44) u104 104),Z2189,Z2189⟩,Z3015,Z4510⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5384,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1395,Z5803,Z1395,Z1395⟩,⟨(R u49 Z2532 49),(R (R Z7668 u44 44) u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3337⟩,⟨⟨(R u12 Z515 12),Z5495,(R u12 Z515 12),(R u12 Z515 12)⟩,⟨(R u93 (R u79 Z1595 79) 93),(R (R Z6100 u64 64) u128 128),(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,Z2680,Z3649⟩,⟨⟨Z989,Z5585,Z989,Z989⟩,⟨(R u109 Z1906 109),Z6552,(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2850,(R Z4294 u112 112)⟩,⟨⟨Z1170,(R Z5690 u106 106),Z1170,Z1170⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z7052 u64 64) u71 71) u128 128),(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,Z3043,(R Z4546 u96 96)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z5411 u112 112),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R (R Z1464 u76 76) u96 96),(R Z5842 u106 106),(R (R Z1464 u76 76) u96 96),(R (R Z1464 u76 76) u96 96)⟩,⟨(R u49 Z2579 49),(R (R Z7741 u44 44) u104 104),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3434⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z5515,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨Z1723,Z6196,Z1723,Z1723⟩,Z2751,Z3759⟩,⟨⟨Z1029,(R Z5610 u106 106),Z1029,Z1029⟩,⟨Z1967,(R Z6624 u104 104),Z1967,Z1967⟩,(R u113 Z2933 113),Z4358⟩,⟨⟨Z1216,(R Z5716 u96 96),Z1216,Z1216⟩,⟨(R u109 Z2322 109),(R (R Z7241 u28 28) u44 44),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3086,(R (R Z4655 u106 106) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5333 u106 106),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1333 u28 28),(R (R Z5744 u96 96) u112 112),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R (R Z2456 u44 44) u64 64),(R (R Z7570 u88 88) u104 104),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,Z3158⟩,⟨⟨(R u72 Z289 72),Z5448,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R Z5866 u112 112),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨Z2646,(R (R Z7848 u64 64) u128 128),Z2646,Z2646⟩,Z3545⟩,⟨⟨Z924,(R Z5540 u96 96),Z924,Z924⟩,⟨Z1819,Z6444,Z1819,Z1819⟩,Z2782,Z3830⟩,⟨⟨Z1101,(R Z5644 u112 112),Z1101,Z1101⟩,⟨Z2083,(R Z6806 u88 88),Z2083,Z2083⟩,(R Z2993 u106 106),Z4446⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5368 u96 96) u112 112),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1358,(R Z5780 u112 112),Z1358,Z1358⟩,⟨(R u113 Z2517 113),(R (R (R Z7636 u28 28) u44 44) u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,(R Z3259 u128 128)⟩,⟨⟨(R u14 (R u12 Z460 12) 14),(R Z5474 u106 106),(R u14 (R u12 Z460 12) 14),(R u14 (R u12 Z460 12) 14)⟩,⟨Z1553,Z6024,Z1553,Z1553⟩,Z2667,Z3615⟩,⟨⟨Z967,(R Z5570 u106 106),Z967,Z967⟩,⟨Z1858,(R (R Z6508 u28 28) u44 44),Z1858,Z1858⟩,Z2828,Z3880⟩,⟨⟨(R Z1143 u88 88),Z5668,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z2212 u44 44),(R (R Z6873 u64 64) u128 128),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3026,(R Z4518 u96 96)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5389,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1407,(R Z5807 u112 112),Z1407,Z1407⟩,⟨(R u113 Z2552 113),(R Z7674 u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3352⟩,⟨⟨(R u79 Z551 79),(R Z5499 u112 112),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z6132 u71 71),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,(R u113 Z2713 113),Z3689⟩,⟨⟨Z995,Z5589,Z995,Z995⟩,⟨Z1924,(R (R Z6567 u64 64) u128 128),Z1924,Z1924⟩,Z2859,Z4306⟩,⟨⟨(R Z1196 u88 88),Z5697,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R (R Z7117 u64 64) u71 71) u88 88) u128 128),(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,Z3048,(R Z4551 u96 96)⟩⟩,⟨⟨⟨(R u72 Z180 72),Z5422,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R u29 Z1470 29),(R (R Z5846 u106 106) u112 112),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u49 Z2590 49),(R (R Z7758 u64 64) u128 128),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3454⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5521 u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1751,(R (R Z6232 u64 64) u128 128),Z1751,Z1751⟩,Z2763,Z3763⟩,⟨⟨(R Z1036 u88 88),Z5619,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R Z1972 u104 104),(R Z6644 u44 44),(R Z1972 u104 104),(R Z1972 u104 104)⟩,Z2947,(R Z4378 u96 96)⟩,⟨⟨(R Z1226 u8 8),(R Z5721 u96 96),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z2329,(R (R Z7332 u28 28) u88 88),Z2329,Z2329⟩,Z3093,(R Z4666 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z4702 u112 112),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u93 Z1286 93),(R (R (R Z5733 u96 96) u106 106) u112 112),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2334 45),(R (R Z7500 u64 64) u128 128),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R Z3101 u128 128)⟩,⟨⟨(R (R Z244 u71 71) u77 77),Z5429,(R (R Z244 u71 71) u77 77),(R (R Z244 u71 71) u77 77)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R Z5853 u112 112),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u113 Z2605 113),(R (R Z7799 u44 44) u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3489⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5527 u112 112),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1762 u106 106),(R (R Z6400 u64 64) u128 128),(R Z1762 u106 106),(R Z1762 u106 106)⟩,Z2771,Z3773⟩,⟨⟨Z1042,(R Z5632 u106 106),Z1042,Z1042⟩,⟨(R (R (R u103 Z2024 103) u104 104) u111 111),Z6660,(R (R (R u103 Z2024 103) u104 104) u111 111),(R (R (R u103 Z2024 103) u104 104) u111 111)⟩,Z2962,Z4406⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5343,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1346,(R Z5749 u96 96),Z1346,Z1346⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R Z7580 u28 28) u104 104),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,(R Z3205 u128 128)⟩,⟨⟨(R (R (R Z324 u8 8) u15 15) u39 39),(R Z5455 u96 96),(R (R (R Z324 u8 8) u15 15) u39 39),(R (R (R Z324 u8 8) u15 15) u39 39)⟩,⟨(R u29 Z1504 29),Z5980,(R u29 Z1504 29),(R u29 Z1504 29)⟩,Z2651,Z3564⟩,⟨⟨Z931,Z5550,Z931,Z931⟩,⟨Z1828,(R (R Z6464 u88 88) u104 104),Z1828,Z1828⟩,Z2802,Z3860⟩,⟨⟨Z1114,Z5652,Z1114,Z1114⟩,⟨(R Z2133 u106 106),(R (R (R Z6828 u64 64) u88 88) u128 128),(R Z2133 u106 106),(R Z2133 u106 106)⟩,Z3002,Z4466⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5373,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1380,(R Z5796 u106 106),Z1380,Z1380⟩,⟨(R u49 Z2524 49),(R (R (R (R Z7642 u28 28) u64 64) u88 88) u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3318⟩,⟨⟨(R u14 Z478 14),Z5479,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u29 Z1566 29),(R Z6060 u28 28),(R u29 Z1566 29),(R u29 Z1566 29)⟩,Z2673,Z3632⟩,⟨⟨Z979,Z5575,Z979,Z979⟩,⟨(R Z1866 u104 104),(R Z6528 u28 28),(R Z1866 u104 104),(R Z1866 u104 104)⟩,Z2835,Z3886⟩,⟨⟨Z1148,(R Z5675 u112 112),Z1148,Z1148⟩,⟨Z2230,(R (R Z6971 u28 28) u88 88),Z2230,Z2230⟩,Z3032,(R (R Z4533 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5401 u106 106),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1412,Z5812,Z1412,Z1412⟩,⟨(R u113 Z2557 113),(R (R (R Z7686 u64 64) u88 88) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3375⟩,⟨⟨(R u12 Z567 12),Z5505,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6152 u71 71),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2734,Z3715⟩,⟨⟨Z1005,(R (R Z5601 u96 96) u106 106),Z1005,Z1005⟩,⟨Z1937,Z6592,Z1937,Z1937⟩,(R (R Z2889 u88 88) u104 104),(R Z4325 u96 96)⟩,⟨⟨Z1203,Z5704,Z1203,Z1203⟩,⟨(R u45 Z2302 45),(R (R (R (R Z7151 u64 64) u71 71) u104 104) u128 128),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3054,(R Z4602 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4715,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1304,(R (R Z5737 u96 96) u106 106),Z1304,Z1304⟩,⟨(R u45 (R u14 Z2338 14) 45),(R (R (R Z7511 u64 64) u88 88) u128 128),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u14 Z265 14),(R Z5436 u106 106),(R u14 Z265 14),(R u14 Z265 14)⟩,⟨(R u93 Z1488 93),Z5857,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2615 113),(R (R (R Z7807 u64 64) u104 104) u128 128),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3500⟩,⟨⟨Z894,(R Z5532 u96 96),Z894,Z894⟩,⟨Z1789,Z6416,Z1789,Z1789⟩,Z2775,Z3795⟩,⟨⟨(R u93 Z1076 93),(R Z5636 u106 106),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R u103 (R Z2029 u71 71) 103) u111 111),(R (R Z6688 u64 64) u128 128),(R (R u103 (R Z2029 u71 71) 103) u111 111),(R (R u103 (R Z2029 u71 71) 103) u111 111)⟩,Z2973,Z4418⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5351,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1350,(R Z5754 u106 106),Z1350,Z1350⟩,⟨(R u113 Z2507 113),(R Z7606 u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3209⟩,⟨⟨(R u1 Z414 1),(R Z5460 u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5996,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,Z2659,Z3575⟩,⟨⟨Z936,Z5555,Z936,Z936⟩,⟨Z1837,(R Z6480 u88 88),Z1837,Z1837⟩,Z2818,Z3868⟩,⟨⟨Z1119,(R Z5657 u96 96),Z1119,Z1119⟩,⟨(R Z2159 u44 44),(R Z6841 u44 44),(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z3007,(R Z4494 u112 112)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5379,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1384 u28 28),(R Z5800 u106 106),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u49 Z2528 49),(R (R Z7662 u88 88) u104 104),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3331⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z5490 u106 106),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u93 Z1592 93),Z6080,(R u93 Z1592 93),(R u93 Z1592 93)⟩,Z2677,Z3642⟩,⟨⟨Z985,(R Z5579 u112 112),Z985,Z985⟩,⟨(R u45 Z1879 45),(R Z6540 u104 104),(R u45 Z1879 45),(R u45 Z1879 45)⟩,Z2844,(R Z4270 u96 96)⟩,⟨⟨Z1156,(R Z5687 u106 106),Z1156,Z1156⟩,⟨(R Z2238 u111 111),(R (R Z7009 u44 44) u104 104),(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3037,(R Z4539 u96 96)⟩⟩,⟨⟨⟨(R u12 Z150 12),(R Z5408 u112 112),(R u12 Z150 12),(R u12 Z150 12)⟩,⟨Z1454,(R (R Z5838 u106 106) u112 112),Z1454,Z1454⟩,⟨(R u49 Z2576 49),(R (R Z7716 u28 28) u44 44),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3388⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),(R Z5510 u96 96),(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6187 u88 88),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2748,Z3735⟩,⟨⟨Z1019,(R Z5605 u96 96),Z1019,Z1019⟩,⟨Z1949,(R Z6612 u104 104),Z1949,Z1949⟩,(R u49 Z2902 49),Z4346⟩,⟨⟨Z1210,(R Z5713 u96 96),Z1210,Z1210⟩,⟨(R u109 Z2314 109),(R (R Z7227 u28 28) u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R (R (R Z3078 u28 28) u44 44) u64 64),(R Z4650 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5322 u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1327,(R Z5741 u96 96),Z1327,Z1327⟩,⟨(R u45 Z2383 45),(R (R Z7556 u64 64) u128 128),(R u45 Z2383 45),(R u45 Z2383 45)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u72 Z277 72),Z5442,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u93 Z1493 93),(R Z5863 u112 112),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2628,(R (R (R Z7826 u44 44) u64 64) u128 128),Z2628,Z2628⟩,Z3528⟩,⟨⟨Z921,(R (R Z5537 u96 96) u112 112),Z921,Z921⟩,⟨(R u103 Z1809 103),Z6432,(R u103 Z1809 103),(R u103 Z1809 103)⟩,Z2779,Z3810⟩,⟨⟨Z1091,Z5641,Z1091,Z1091⟩,⟨(R (R Z2053 u8 8) u39 39),(R (R Z6712 u64 64) u128 128),(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,Z2985,Z4434⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5364 u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1355,(R Z5773 u106 106),Z1355,Z1355⟩,⟨(R u113 Z2512 113),(R (R Z7622 u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u65 Z447 65),(R Z5468 u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1533 93),Z6012,(R u93 Z1533 93),(R u93 Z1533 93)⟩,Z2663,Z3596⟩,⟨⟨Z959,(R (R Z5567 u106 106) u112 112),Z959,Z959⟩,⟨Z1848,(R Z6496 u28 28),Z1848,Z1848⟩,Z2822,Z3876⟩,⟨⟨Z1140,(R Z5661 u96 96),Z1140,Z1140⟩,⟨Z2209,(R (R (R Z6862 u64 64) u104 104) u128 128),Z2209,Z2209⟩,Z3016,(R Z4514 u96 96)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z5385 u112 112),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1396,Z5804,Z1396,Z1396⟩,⟨(R u113 Z2549 113),(R (R Z7669 u44 44) u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3339⟩,⟨⟨(R u12 Z520 12),Z5496,(R u12 Z520 12),(R u12 Z520 12)⟩,⟨(R (R Z1627 u16 16) u28 28),(R Z6120 u71 71),(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,(R u49 Z2682 49),Z3651⟩,⟨⟨Z990,Z5586,Z990,Z990⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6556,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,Z2852,Z4298⟩,⟨⟨Z1172,(R Z5692 u106 106),Z1172,Z1172⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z7106 u64 64) u71 71) u128 128),(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,Z3044,(R Z4547 u96 96)⟩⟩,⟨⟨⟨(R u72 Z173 72),Z5412,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R (R Z1465 u76 76) u96 96),(R (R Z5843 u106 106) u112 112),(R (R Z1465 u76 76) u96 96),(R (R Z1465 u76 76) u96 96)⟩,⟨(R u49 Z2587 49),(R (R (R Z7747 u64 64) u104 104) u128 128),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3439⟩,⟨⟨(R u14 (R Z696 u13 13) 14),(R Z5516 u112 112),(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨Z1735,Z6200,Z1735,Z1735⟩,Z2754,Z3760⟩,⟨⟨Z1030,(R Z5612 u112 112),Z1030,Z1030⟩,⟨Z1968,(R (R (R Z6628 u64 64) u104 104) u128 128),Z1968,Z1968⟩,(R u113 Z2934 113),Z4366⟩,⟨⟨Z1219,(R (R Z5718 u96 96) u106 106),Z1219,Z1219⟩,⟨(R u109 Z2323 109),(R (R (R Z7247 u28 28) u64 64) u128 128),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3087,(R Z4659 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5334,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1335,(R (R Z5745 u96 96) u112 112),Z1335,Z1335⟩,⟨(R (R Z2457 u16 16) u44 44),(R (R Z7571 u44 44) u88 88),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,(R Z3181 u64 64)⟩,⟨⟨Z292,(R Z5449 u112 112),Z292,Z292⟩,⟨Z1500,(R Z5867 u112 112),Z1500,Z1500⟩,Z2647,Z3547⟩,⟨⟨Z926,(R Z5541 u96 96),Z926,Z926⟩,⟨Z1821,(R (R Z6448 u64 64) u128 128),Z1821,Z1821⟩,Z2783,Z3842⟩,⟨⟨Z1105,(R Z5645 u112 112),Z1105,Z1105⟩,⟨(R u45 Z2084 45),(R Z6807 u28 28),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z2994,(R Z4450 u112 112)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5369 u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1359,(R Z5781 u112 112),Z1359,Z1359⟩,⟨(R u113 Z2519 113),(R (R Z7637 u28 28) u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,(R (R Z3260 u111 111) u128 128)⟩,⟨⟨(R u14 (R u12 Z470 12) 14),Z5475,(R u14 (R u12 Z470 12) 14),(R u14 (R u12 Z470 12) 14)⟩,⟨(R u29 Z1554 29),(R (R Z6028 u64 64) u128 128),(R u29 Z1554 29),(R u29 Z1554 29)⟩,Z2669,Z3616⟩,⟨⟨Z968,(R Z5571 u106 106),Z968,Z968⟩,⟨Z1859,(R Z6512 u28 28),Z1859,Z1859⟩,(R u103 Z2829 103),Z3881⟩,⟨⟨(R Z1144 u88 88),Z5670,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z2214 u44 44),(R (R Z6877 u64 64) u128 128),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3028,(R Z4519 u96 96)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5397 u106 106),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1408,(R Z5808 u112 112),Z1408,Z1408⟩,⟨(R u113 Z2553 113),(R (R (R Z7677 u64 64) u88 88) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3353⟩,⟨⟨(R u79 Z555 79),(R Z5500 u112 112),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z6136 u71 71),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,(R u113 Z2714 113),Z3691⟩,⟨⟨Z996,(R Z5591 u106 106),Z996,Z996⟩,⟨Z1925,(R (R Z6568 u64 64) u128 128),Z1925,Z1925⟩,(R Z2865 u64 64),Z4310⟩,⟨⟨(R (R Z1197 u71 71) u88 88),(R Z5698 u112 112),(R (R Z1197 u71 71) u88 88),(R (R Z1197 u71 71) u88 88)⟩,⟨(R u45 Z2297 45),(R (R (R Z7120 u28 28) u71 71) u104 104),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3049,(R Z4563 u106 106)⟩⟩,⟨⟨⟨(R u72 Z186 72),(R Z5424 u106 106),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u29 Z1472 29),(R Z5847 u106 106),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u49 Z2591 49),(R (R Z7769 u44 44) u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3455⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5522,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1757,Z6244,Z1757,Z1757⟩,Z2764,Z3764⟩,⟨⟨(R Z1037 u88 88),(R Z5620 u112 112),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R Z1973 u104 104),(R Z6648 u44 44),(R Z1973 u104 104),(R Z1973 u104 104)⟩,Z2949,Z4382⟩,⟨⟨Z1254,(R Z5722 u96 96),Z1254,Z1254⟩,⟨(R u45 Z2330 45),(R (R (R Z7342 u64 64) u88 88) u128 128),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3094,(R Z4667 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4706 u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u93 Z1287 93),(R (R Z5734 u96 96) u106 106),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 Z2335 45),(R (R Z7501 u28 28) u88 88),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3102⟩,⟨⟨Z247,Z5430,Z247,Z247⟩,⟨(R u93 Z1484 93),(R Z5854 u112 112),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2612 113),(R (R (R (R Z7802 u44 44) u64 64) u104 104) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3491⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5528,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1763 u106 106),(R Z6404 u88 88),(R Z1763 u106 106),(R Z1763 u106 106)⟩,Z2772,Z3774⟩,⟨⟨(R u29 Z1044 29),(R (R Z5633 u106 106) u112 112),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R (R u103 (R Z2025 u71 71) 103) u104 104) u111 111),(R (R Z6672 u64 64) u128 128),(R (R (R u103 (R Z2025 u71 71) 103) u104 104) u111 111),(R (R (R u103 (R Z2025 u71 71) 103) u104 104) u111 111)⟩,Z2965,Z4410⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5345 u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1347,(R Z5750 u96 96),Z1347,Z1347⟩,⟨(R u49 Z2490 49),(R (R Z7581 u28 28) u44 44),(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R Z3206 u128 128)⟩,⟨⟨(R (R (R Z325 u8 8) u15 15) u39 39),(R (R Z5457 u96 96) u106 106),(R (R (R Z325 u8 8) u15 15) u39 39),(R (R (R Z325 u8 8) u15 15) u39 39)⟩,⟨(R u29 Z1505 29),(R Z5984 u88 88),(R u29 Z1505 29),(R u29 Z1505 29)⟩,Z2652,Z3566⟩,⟨⟨Z932,(R Z5552 u106 106),Z932,Z932⟩,⟨Z1830,(R (R Z6468 u44 44) u88 88),Z1830,Z1830⟩,Z2815,Z3861⟩,⟨⟨Z1116,(R Z5653 u96 96),Z1116,Z1116⟩,⟨Z2156,(R (R Z6831 u28 28) u104 104),Z2156,Z2156⟩,Z3003,(R Z4470 u96 96)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5376,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1381 u28 28),(R (R Z5797 u106 106) u112 112),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u49 Z2525 49),(R (R (R Z7651 u64 64) u88 88) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3319⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z5480,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u29 Z1568 29),Z6064,(R u29 Z1568 29),(R u29 Z1568 29)⟩,Z2674,Z3633⟩,⟨⟨Z980,Z5576,Z980,Z980⟩,⟨(R Z1867 u104 104),(R (R (R Z6531 u28 28) u64 64) u128 128),(R Z1867 u104 104),(R Z1867 u104 104)⟩,Z2840,Z4254⟩,⟨⟨Z1149,Z5676,Z1149,Z1149⟩,⟨Z2235,(R (R Z6975 u44 44) u88 88),Z2235,Z2235⟩,Z3033,(R (R Z4534 u96 96) u112 112)⟩⟩,⟨⟨⟨(R Z139 u71 71),(R Z5403 u112 112),(R Z139 u71 71),(R Z139 u71 71)⟩,⟨Z1441,Z5813,Z1441,Z1441⟩,⟨(R u113 Z2558 113),(R (R (R Z7687 u64 64) u88 88) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3382⟩,⟨⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),Z5507,(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6156 u71 71),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2736,Z3716⟩,⟨⟨Z1008,(R Z5602 u96 96),Z1008,Z1008⟩,⟨Z1940,(R (R Z6599 u64 64) u128 128),Z1940,Z1940⟩,(R (R (R Z2890 u88 88) u104 104) u128 128),(R Z4326 u96 96)⟩,⟨⟨Z1205,(R Z5708 u96 96),Z1205,Z1205⟩,⟨(R u45 Z2303 45),(R (R (R (R Z7157 u44 44) u64 64) u71 71) u128 128),(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R (R (R Z3075 u28 28) u44 44) u64 64),(R Z4604 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4722,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1307,(R (R Z5738 u96 96) u112 112),Z1307,Z1307⟩,⟨(R u45 (R u14 Z2339 14) 45),(R (R (R Z7521 u28 28) u64 64) u128 128),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R u14 Z267 14),(R Z5438 u112 112),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u93 Z1489 93),Z5858,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2616 113),(R Z7808 u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3501⟩,⟨⟨Z906,(R Z5533 u96 96),Z906,Z906⟩,⟨(R u103 Z1796 103),(R Z6420 u104 104),(R u103 Z1796 103),(R u103 Z1796 103)⟩,Z2776,Z3799⟩,⟨⟨(R u93 Z1077 93),(R Z5637 u106 106),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2041,Z6696,Z2041,Z2041⟩,Z2976,Z4422⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5352 u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1351,Z5757,Z1351,Z1351⟩,⟨(R u113 Z2508 113),(R (R (R Z7611 u64 64) u104 104) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u65 Z434 65),(R Z5461 u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1509 29),(R Z6000 u104 104),(R u29 Z1509 29),(R u29 Z1509 29)⟩,Z2660,Z3589⟩,⟨⟨Z941,Z5557,Z941,Z941⟩,⟨(R Z1839 u44 44),(R Z6484 u88 88),(R Z1839 u44 44),(R Z1839 u44 44)⟩,(R u103 Z2819 103),Z3873⟩,⟨⟨Z1120,(R (R Z5658 u96 96) u112 112),Z1120,Z1120⟩,⟨(R Z2160 u44 44),(R (R Z6847 u64 64) u128 128),(R Z2160 u44 44),(R Z2160 u44 44)⟩,Z3009,Z4502⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5380,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1385 u28 28),(R Z5801 u106 106),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u49 Z2530 49),(R (R Z7663 u88 88) u104 104),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3333⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),(R Z5493 u106 106),(R (R (R Z511 u76 76) u78 78) u106 106),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,⟨(R u93 (R u79 Z1593 79) 93),Z6088,(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,Z2678,Z3644⟩,⟨⟨Z986,(R Z5580 u112 112),Z986,Z986⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z6544 u44 44),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,Z2846,Z4274⟩,⟨⟨Z1158,(R (R Z5688 u106 106) u112 112),Z1158,Z1158⟩,⟨(R Z2241 u111 111),(R (R (R Z7021 u44 44) u64 64) u128 128),(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3038,(R Z4542 u96 96)⟩⟩,⟨⟨⟨(R u12 Z156 12),(R Z5409 u112 112),(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R (R Z1460 u76 76) u96 96),(R Z5839 u106 106),(R (R Z1460 u76 76) u96 96),(R (R Z1460 u76 76) u96 96)⟩,⟨(R u49 Z2577 49),(R (R (R (R Z7717 u28 28) u44 44) u64 64) u128 128),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3432⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z5512,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6191 u28 28),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2749,Z3756⟩,⟨⟨Z1023,(R Z5606 u96 96),Z1023,Z1023⟩,⟨Z1956,(R Z6616 u104 104),Z1956,Z1956⟩,(R u113 Z2921 113),(R Z4350 u112 112)⟩,⟨⟨Z1212,(R Z5714 u96 96),Z1212,Z1212⟩,⟨(R u109 Z2315 109),(R (R (R Z7237 u64 64) u88 88) u128 128),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3080,(R Z4651 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5329 u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1328 u28 28),(R Z5742 u96 96),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u45 Z2385 45),(R (R Z7567 u28 28) u88 88),(R u45 Z2385 45),(R u45 Z2385 45)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u72 Z285 72),(R Z5443 u96 96),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u93 Z1495 93),(R Z5864 u112 112),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2637,(R (R (R Z7832 u44 44) u64 64) u128 128),Z2637,Z2637⟩,Z3531⟩,⟨⟨Z922,(R Z5538 u96 96),Z922,Z922⟩,⟨Z1815,Z6436,Z1815,Z1815⟩,Z2780,Z3823⟩,⟨⟨Z1095,Z5642,Z1095,Z1095⟩,⟨(R (R Z2055 u8 8) u39 39),(R (R Z6763 u64 64) u128 128),(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,Z2987,(R Z4442 u106 106)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5366 u96 96) u106 106),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1356,(R Z5774 u112 112),Z1356,Z1356⟩,⟨(R u113 Z2514 113),(R (R Z7629 u64 64) u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3237⟩,⟨⟨(R Z455 u77 77),Z5471,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u93 Z1535 93),Z6016,(R u93 Z1535 93),(R u93 Z1535 93)⟩,Z2664,Z3613⟩,⟨⟨Z960,(R Z5568 u106 106),Z960,Z960⟩,⟨Z1852,(R Z6500 u28 28),Z1852,Z1852⟩,(R u103 Z2823 103),Z3878⟩,⟨⟨Z1141,(R Z5662 u96 96),Z1141,Z1141⟩,⟨(R Z2210 u44 44),(R Z6863 u44 44),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3018,(R Z4515 u96 96)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5386,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1400,Z5805,Z1400,Z1400⟩,⟨(R u113 Z2550 113),(R (R (R (R Z7672 u44 44) u64 64) u88 88) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3341⟩,⟨⟨(R u12 Z522 12),Z5497,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R (R Z1628 u28 28) u64 64),(R (R Z6124 u71 71) u88 88),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,Z2705,Z3654⟩,⟨⟨Z992,(R Z5587 u96 96),Z992,Z992⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6560,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,Z2853,Z4300⟩,⟨⟨Z1187,(R Z5693 u112 112),Z1187,Z1187⟩,⟨(R (R Z2292 u76 76) u106 106),(R (R (R Z7107 u28 28) u71 71) u88 88),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,Z3046,(R Z4549 u96 96)⟩⟩,⟨⟨⟨(R u72 Z174 72),Z5419,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u29 Z1468 29),(R (R Z5844 u106 106) u112 112),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u49 Z2588 49),(R Z7748 u44 44),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3451⟩,⟨⟨(R u80 (R u79 Z756 79) 80),Z5517,(R u80 (R u79 Z756 79) 80),(R u80 (R u79 Z756 79) 80)⟩,⟨Z1736,Z6215,Z1736,Z1736⟩,Z2757,Z3761⟩,⟨⟨Z1031,Z5615,Z1031,Z1031⟩,⟨Z1969,(R Z6632 u44 44),Z1969,Z1969⟩,Z2942,Z4370⟩,⟨⟨(R Z1222 u8 8),(R Z5719 u96 96),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u109 Z2325 109),(R (R (R Z7271 u64 64) u104 104) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3088,(R Z4662 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z5335 u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1341,(R (R Z5746 u96 96) u112 112),Z1341,Z1341⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R Z7572 u88 88),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,(R Z3182 u64 64)⟩,⟨⟨(R Z298 u78 78),Z5450,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u29 Z1501 29),(R Z5868 u112 112),(R u29 Z1501 29),(R u29 Z1501 29)⟩,Z2648,Z3559⟩,⟨⟨Z927,Z5542,Z927,Z927⟩,⟨Z1822,(R (R Z6452 u28 28) u88 88),Z1822,Z1822⟩,Z2785,Z3845⟩,⟨⟨Z1107,(R Z5646 u112 112),Z1107,Z1107⟩,⟨(R u45 Z2095 45),(R (R Z6817 u64 64) u128 128),(R u45 Z2095 45),(R u45 Z2095 45)⟩,(R Z2996 u106 106),Z4454⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5370 u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1360,(R Z5782 u112 112),Z1360,Z1360⟩,⟨(R u113 Z2521 113),(R (R Z7638 u28 28) u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(R (R Z3261 u111 111) u128 128)⟩,⟨⟨(R u14 (R u12 Z471 12) 14),(R Z5476 u112 112),(R u14 (R u12 Z471 12) 14),(R u14 (R u12 Z471 12) 14)⟩,⟨(R u29 Z1555 29),Z6036,(R u29 Z1555 29),(R u29 Z1555 29)⟩,Z2670,Z3618⟩,⟨⟨Z969,(R Z5572 u112 112),Z969,Z969⟩,⟨Z1860,(R Z6516 u28 28),Z1860,Z1860⟩,(R u103 Z2830 103),Z3882⟩,⟨⟨(R Z1145 u88 88),Z5671,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2223,(R (R Z6883 u64 64) u128 128),Z2223,Z2223⟩,Z3029,(R (R Z4526 u96 96) u106 106)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5398 u106 106) u112 112),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1409,(R Z5809 u112 112),Z1409,Z1409⟩,⟨(R u113 Z2554 113),(R Z7678 u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3355⟩,⟨⟨(R u79 Z556 79),(R Z5501 u112 112),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R Z6140 u71 71) u104 104),(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,(R u113 Z2719 113),Z3708⟩,⟨⟨Z999,(R Z5593 u112 112),Z999,Z999⟩,⟨Z1931,(R Z6572 u104 104),Z1931,Z1931⟩,Z2867,Z4314⟩,⟨⟨(R (R Z1198 u71 71) u88 88),(R Z5699 u112 112),(R (R Z1198 u71 71) u88 88),(R (R Z1198 u71 71) u88 88)⟩,⟨(R u45 Z2298 45),(R (R (R Z7121 u28 28) u44 44) u71 71),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3050,Z4578⟩⟩,⟨⟨⟨(R Z191 u76 76),Z5425,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u29 Z1473 29),(R Z5849 u106 106),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2602 113),(R Z7776 u44 44),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3456⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5523,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1759 u106 106),Z6256,(R Z1759 u106 106),(R Z1759 u106 106)⟩,Z2768,Z3765⟩,⟨⟨(R Z1038 u88 88),Z5621,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R Z1974 u104 104),(R (R (R Z6651 u44 44) u64 64) u128 128),(R Z1974 u104 104),(R Z1974 u104 104)⟩,Z2957,Z4386⟩,⟨⟨(R u29 Z1255 29),(R Z5723 u96 96),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 Z2331 45),(R (R Z7345 u28 28) u104 104),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3098,(R Z4670 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4711,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 Z1292 93),(R (R Z5735 u96 96) u106 106),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R (R Z7505 u44 44) u88 88),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,(R Z3103 u128 128)⟩,⟨⟨(R u14 Z255 14),(R Z5432 u96 96),(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R u93 Z1485 93),(R Z5855 u112 112),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2613 113),(R Z7803 u104 104),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3495⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5530,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1765,(R Z6408 u28 28),Z1765,Z1765⟩,Z2773,Z3793⟩,⟨⟨(R u29 Z1056 29),(R Z5634 u106 106),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R (R (R u103 (R Z2027 u71 71) 103) u104 104) u111 111),Z6676,(R (R (R u103 (R Z2027 u71 71) 103) u104 104) u111 111),(R (R (R u103 (R Z2027 u71 71) 103) u104 104) u111 111)⟩,Z2970,Z4414⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5347 u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1348,(R Z5751 u96 96),Z1348,Z1348⟩,⟨(R u49 Z2505 49),(R Z7582 u28 28),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R Z3207 u128 128)⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R Z5458 u96 96),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R Z5988 u28 28),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,Z2653,Z3569⟩,⟨⟨Z933,Z5553,Z933,Z933⟩,⟨Z1831,(R Z6472 u88 88),Z1831,Z1831⟩,(R u103 Z2816 103),Z3864⟩,⟨⟨Z1117,(R Z5654 u96 96),Z1117,Z1117⟩,⟨(R Z2157 u44 44),(R Z6833 u28 28),(R Z2157 u44 44),(R Z2157 u44 44)⟩,Z3005,(R Z4486 u106 106)⟩⟩,⟨⟨⟨Z88,(R Z5377 u112 112),Z88,Z88⟩,⟨(R Z1382 u28 28),(R Z5798 u106 106),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u49 Z2526 49),(R (R (R Z7660 u44 44) u88 88) u104 104),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3320⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),(R Z5488 u106 106),(R (R (R Z507 u76 76) u78 78) u106 106),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨(R u93 Z1590 93),(R Z6072 u104 104),(R u93 Z1590 93),(R u93 Z1590 93)⟩,Z2675,Z3635⟩,⟨⟨Z983,(R Z5577 u112 112),Z983,Z983⟩,⟨(R Z1869 u104 104),(R (R (R Z6532 u28 28) u64 64) u128 128),(R Z1869 u104 104),(R Z1869 u104 104)⟩,Z2841,Z4258⟩,⟨⟨Z1154,Z5678,Z1154,Z1154⟩,⟨(R Z2236 u111 111),(R (R (R Z6981 u64 64) u88 88) u128 128),(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3034,(R (R Z4535 u96 96) u112 112)⟩⟩,⟨⟨⟨Z141,Z5404,Z141,Z141⟩,⟨Z1443,Z5815,Z1443,Z1443⟩,⟨Z2574,(R (R (R Z7704 u28 28) u64 64) u128 128),Z2574,Z2574⟩,Z3384⟩,⟨⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),Z5508,(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6164 u71 71),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2742,Z3722⟩,⟨⟨Z1017,(R (R Z5603 u96 96) u112 112),Z1017,Z1017⟩,⟨Z1943,(R (R Z6600 u64 64) u128 128),Z1943,Z1943⟩,(R (R (R Z2891 u88 88) u104 104) u128 128),Z4330⟩,⟨⟨Z1206,(R (R Z5710 u96 96) u106 106),Z1206,Z1206⟩,⟨(R u45 Z2306 45),(R (R (R Z7169 u64 64) u71 71) u128 128),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R (R Z3076 u28 28) u44 44),Z4606⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4730,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1315,(R Z5739 u96 96),Z1315,Z1315⟩,⟨(R u109 Z2363 109),(R (R (R Z7545 u64 64) u104 104) u128 128),(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨(R Z270 u8 8),Z5439,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u93 Z1490 93),Z5859,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2617 113),(R (R (R Z7811 u64 64) u104 104) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3505⟩,⟨⟨Z907,(R (R Z5535 u96 96) u106 106),Z907,Z907⟩,⟨Z1800,(R Z6424 u44 44),Z1800,Z1800⟩,Z2777,Z3800⟩,⟨⟨(R u93 Z1082 93),(R Z5638 u112 112),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2044,(R (R Z6700 u64 64) u128 128),Z2044,Z2044⟩,Z2979,(R Z4426 u96 96)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5358 u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1353,(R (R Z5769 u106 106) u112 112),Z1353,Z1353⟩,⟨(R u113 Z2510 113),(R Z7614 u44 44),(R u113 Z2510 113),(R u113 Z2510 113)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u65 Z441 65),(R Z5462 u96 96),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R Z6004 u44 44),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,Z2661,Z3591⟩,⟨⟨Z953,Z5558,Z953,Z953⟩,⟨Z1846,(R Z6488 u88 88),Z1846,Z1846⟩,Z2820,Z3874⟩,⟨⟨Z1121,(R Z5659 u96 96),Z1121,Z1121⟩,⟨(R Z2162 u44 44),(R Z6849 u44 44),(R Z2162 u44 44),(R Z2162 u44 44)⟩,Z3011,Z4506⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5381,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1394,(R Z5802 u112 112),Z1394,Z1394⟩,⟨(R u49 Z2531 49),(R (R (R (R Z7666 u64 64) u88 88) u104 104) u128 128),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3335⟩,⟨⟨Z512,(R Z5494 u112 112),Z512,Z512⟩,⟨(R u93 Z1594 93),Z6092,(R u93 Z1594 93),(R u93 Z1594 93)⟩,Z2679,Z3645⟩,⟨⟨Z988,Z5583,Z988,Z988⟩,⟨(R u109 Z1905 109),Z6548,(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2847,Z4278⟩,⟨⟨Z1167,(R Z5689 u106 106),Z1167,Z1167⟩,⟨Z2276,(R (R Z7042 u28 28) u71 71),Z2276,Z2276⟩,Z3042,(R Z4543 u96 96)⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z5410 u112 112),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R (R Z1462 u76 76) u96 96),(R Z5841 u106 106),(R (R Z1462 u76 76) u96 96),(R (R Z1462 u76 76) u96 96)⟩,⟨(R u49 Z2578 49),(R Z7734 u44 44),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3433⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),(R Z5514 u106 106),(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨Z1712,(R Z6192 u28 28),Z1712,Z1712⟩,Z2750,Z3758⟩,⟨⟨Z1024,(R Z5607 u96 96),Z1024,Z1024⟩,⟨Z1957,(R Z6620 u104 104),Z1957,Z1957⟩,(R u113 Z2927 113),Z4354⟩,⟨⟨Z1214,(R Z5715 u96 96),Z1214,Z1214⟩,⟨(R u109 Z2316 109),(R (R Z7240 u28 28) u104 104),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3082,(R (R Z4654 u106 106) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5331,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1330 u28 28),(R (R Z5743 u96 96) u112 112),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u45 Z2394 45),(R Z7568 u88 88),(R u45 Z2394 45),(R u45 Z2394 45)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u72 Z286 72),Z5445,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u93 Z1497 93),(R Z5865 u112 112),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2645,Z7833,Z2645,Z2645⟩,Z3536⟩,⟨⟨Z923,(R Z5539 u96 96),Z923,Z923⟩,⟨Z1818,Z6440,Z1818,Z1818⟩,Z2781,Z3829⟩,⟨⟨Z1096,(R Z5643 u112 112),Z1096,Z1096⟩,⟨(R Z2056 u8 8),(R Z6794 u88 88),(R Z2056 u8 8),(R Z2056 u8 8)⟩,Z2990,(R Z4443 u106 106)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5367 u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1357,(R Z5779 u112 112),Z1357,Z1357⟩,⟨(R u113 Z2515 113),(R (R (R Z7635 u28 28) u88 88) u104 104),(R u113 Z2515 113),(R u113 Z2515 113)⟩,(R (R Z3258 u111 111) u128 128)⟩,⟨⟨Z459,Z5472,Z459,Z459⟩,⟨(R (R Z1552 u78 78) u96 96),Z6020,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,Z2665,Z3614⟩,⟨⟨Z962,(R Z5569 u106 106),Z962,Z962⟩,⟨Z1853,(R (R Z6504 u28 28) u104 104),Z1853,Z1853⟩,(R u103 Z2827 103),Z3879⟩,⟨⟨(R Z1142 u88 88),(R Z5667 u112 112),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z2211 u44 44),(R (R (R Z6868 u44 44) u64 64) u128 128),(R Z2211 u44 44),(R Z2211 u44 44)⟩,Z3019,(R Z4517 u96 96)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5388,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1406,Z5806,Z1406,Z1406⟩,⟨(R u113 Z2551 113),(R Z7673 u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3351⟩,⟨⟨(R u79 Z550 79),Z5498,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R Z6128 u28 28) u71 71),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,(R u113 Z2708 113),Z3675⟩,⟨⟨Z993,Z5588,Z993,Z993⟩,⟨(R u109 Z1917 109),Z6564,(R u109 Z1917 109),(R u109 Z1917 109)⟩,Z2856,Z4304⟩,⟨⟨(R (R Z1195 u71 71) u88 88),Z5694,(R (R Z1195 u71 71) u88 88),(R (R Z1195 u71 71) u88 88)⟩,⟨(R (R Z2293 u76 76) u112 112),(R (R (R Z7111 u44 44) u71 71) u88 88),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,Z3047,(R Z4550 u96 96)⟩⟩,⟨⟨⟨(R u72 Z179 72),(R Z5420 u96 96),(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R u29 Z1469 29),(R (R Z5845 u106 106) u112 112),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u49 Z2589 49),(R (R (R Z7753 u44 44) u64 64) u128 128),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3452⟩,⟨⟨(R (R u79 (R (R Z776 u71 71) u77 77) 79) u111 111),Z5520,(R (R u79 (R (R Z776 u71 71) u77 77) 79) u111 111),(R (R u79 (R (R Z776 u71 71) u77 77) 79) u111 111)⟩,⟨Z1750,Z6216,Z1750,Z1750⟩,Z2762,Z3762⟩,⟨⟨Z1035,(R Z5618 u106 106),Z1035,Z1035⟩,⟨(R Z1971 u104 104),(R Z6636 u44 44),(R Z1971 u104 104),(R Z1971 u104 104)⟩,Z2946,Z4374⟩,⟨⟨(R Z1224 u8 8),(R (R Z5720 u96 96) u112 112),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u111 111),(R (R (R Z7277 u44 44) u64 64) u128 128),(R (R u109 (R Z2328 u77 77) 109) u111 111),(R (R u109 (R Z2328 u77 77) 109) u111 111)⟩,Z3092,(R Z4663 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5339,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1342,(R Z5747 u96 96),Z1342,Z1342⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7573 u88 88),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3183⟩,⟨⟨(R (R (R Z322 u8 8) u15 15) u39 39),Z5453,(R (R (R Z322 u8 8) u15 15) u39 39),(R (R (R Z322 u8 8) u15 15) u39 39)⟩,⟨(R u29 Z1502 29),Z5869,(R u29 Z1502 29),(R u29 Z1502 29)⟩,Z2649,Z3561⟩,⟨⟨Z929,(R Z5546 u112 112),Z929,Z929⟩,⟨Z1824,(R Z6456 u88 88),Z1824,Z1824⟩,Z2787,Z3847⟩,⟨⟨Z1108,Z5648,Z1108,Z1108⟩,⟨(R u109 Z2121 109),(R (R Z6818 u28 28) u88 88),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R Z2997 u106 106),Z4458⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5371 u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1375,Z5784,Z1375,Z1375⟩,⟨Z2522,(R (R Z7639 u28 28) u88 88),Z2522,Z2522⟩,(R Z3263 u111 111)⟩,⟨⟨(R u14 (R u12 Z472 12) 14),Z5477,(R u14 (R u12 Z472 12) 14),(R u14 (R u12 Z472 12) 14)⟩,⟨(R u29 Z1557 29),Z6052,(R u29 Z1557 29),(R u29 Z1557 29)⟩,Z2671,Z3619⟩,⟨⟨Z970,Z5573,Z970,Z970⟩,⟨Z1864,(R Z6520 u28 28),Z1864,Z1864⟩,(R u103 Z2832 103),Z3883⟩,⟨⟨Z1146,(R Z5673 u106 106),Z1146,Z1146⟩,⟨Z2224,(R Z6952 u44 44),Z2224,Z2224⟩,Z3030,(R (R Z4527 u96 96) u106 106)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5399 u106 106),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1410,(R Z5810 u112 112),Z1410,Z1410⟩,⟨(R u113 Z2555 113),(R (R (R Z7681 u64 64) u88 88) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3357⟩,⟨⟨(R u79 Z557 79),(R Z5502 u112 112),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6144 u44 44) u71 71),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2720 113),Z3710⟩,⟨⟨Z1001,(R Z5598 u96 96),Z1001,Z1001⟩,⟨Z1934,Z6580,Z1934,Z1934⟩,(R (R Z2887 u104 104) u128 128),Z4318⟩,⟨⟨(R (R Z1199 u71 71) u88 88),(R Z5700 u112 112),(R (R Z1199 u71 71) u88 88),(R (R Z1199 u71 71) u88 88)⟩,⟨(R u45 Z2299 45),(R (R (R (R Z7127 u28 28) u64 64) u71 71) u128 128),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3051,Z4586⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z5426 u112 112),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u29 Z1476 29),(R Z5850 u106 106),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u113 Z2603 113),(R (R (R Z7781 u44 44) u64 64) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3458⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5525 u106 106),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1760 u106 106),(R (R Z6292 u64 64) u128 128),(R Z1760 u106 106),(R Z1760 u106 106)⟩,Z2769,Z3767⟩,⟨⟨(R Z1040 u88 88),Z5623,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R Z1976 u104 104),(R (R (R Z6652 u44 44) u64 64) u128 128),(R Z1976 u104 104),(R Z1976 u104 104)⟩,Z2958,Z4398⟩,⟨⟨Z1278,(R Z5724 u96 96),Z1278,Z1278⟩,⟨(R u45 Z2332 45),(R (R (R Z7352 u28 28) u64 64) u128 128),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R Z3099 u128 128),(R Z4671 u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22476 ok22476)
