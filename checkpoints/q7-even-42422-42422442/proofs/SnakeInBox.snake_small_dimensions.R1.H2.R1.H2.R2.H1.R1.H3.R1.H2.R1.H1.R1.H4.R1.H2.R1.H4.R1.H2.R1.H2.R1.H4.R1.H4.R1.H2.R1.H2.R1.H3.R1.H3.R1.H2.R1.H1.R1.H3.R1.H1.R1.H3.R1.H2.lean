import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s31918 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 13087801360) (lf 8560226107782356140102) (lf 286725)) (node (lf 25841409253391) (lf 131951998779420) (lf 25841409253391) (lf 25841409253391)) (node (lf 61028331806735) (lf 1080976072835170356) (lf 61028331806735) (lf 61028331806735)) (node (lf 7449927759) (lf 1071986464089030764) (lf 7449927759) (lf 7449927759))) (node (node (lf 112161729912970) (lf 810742501865848876) (lf 112161729912970) (lf 112161729912970)) (node (lf 134702322573477) (lf 123159530078236) (lf 134702322573477) (lf 134702322573477)) (node (lf 65426781003799) (lf 16644833472) (lf 65426781003799) (lf 65426781003799)) (node (lf 1117028513516142774) (lf 118758262374436) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 963870386419851410) (lf 954875276826345539) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 11584834534455200006170) (lf 123155906150430) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 6241820701) (lf 16845930564) (lf 6241820701) (lf 6241820701)) (node (lf 3522847) (lf 134155988795496) (lf 3522847) (lf 3522847))) (node (node (lf 100617059360903) (lf 954858784151683088) (lf 100617059360903) (lf 100617059360903)) (node (lf 1026937276964839618) (lf 136354475638828) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 16443547813) (lf 1130537656821645332) (lf 16443547813) (lf 16443547813)) (node (lf 3539285) (lf 9076545764274534137878) (lf 3539285) (lf 3539285)))) (node (node (node (lf 7158066364012550996100) (lf 94560953065500) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 131403384938639) (lf 105564793585692) (lf 131403384938639) (lf 131403384938639)) (node (lf 1513254010252492816) (lf 954868686333313078) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 132507191877809) (lf 135249326424076) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 86871016292486) (lf 95668451000366) (lf 86871016292486) (lf 86871016292486)) (node (lf 1499191) (lf 7895981169550786134046) (lf 1499191) (lf 1499191)) (node (lf 118211661586583) (lf 16644833352) (lf 118211661586583) (lf 118211661586583)) (node (lf 1121531563521933496) (lf 135251071254566) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1302683) (lf 16644833315) (lf 1302683) (lf 1302683)) (node (lf 9224227824150015983770) (lf 1008901985585709100) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 14967038111) (lf 16846340214) (lf 14967038111) (lf 14967038111)) (node (lf 3408175) (lf 6789194529629104635916) (lf 3408175) (lf 3408175))) (node (node (lf 7046897701) (lf 918834384642424848) (lf 7046897701) (lf 7046897701)) (node (lf 1035945575395639430) (lf 954868685796442158) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577847527) (lf 1130534359360454692) (lf 16577847527) (lf 16577847527)) (node (lf 3211625) (lf 9002803831672416895012) (lf 3211625) (lf 3211625)))) (node (node (node (lf 4764917767) (lf 116553870237724) (lf 4764917767) (lf 4764917767)) (node (lf 132504104607919) (lf 105565330522140) (lf 132504104607919) (lf 132504104607919)) (node (lf 16309182611) (lf 963870381587415094) (lf 16309182611) (lf 16309182611)) (node (lf 16577880243) (lf 90169885884436) (lf 16577880243) (lf 16577880243))) (node (node (lf 12013707411) (lf 918834384642531382) (lf 12013707411) (lf 12013707411)) (node (lf 101717107859607) (lf 810734799580200990) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709622509781) (lf 131955623100494) (lf 123709622509781) (lf 123709622509781)) (node (lf 3219847) (lf 129754720993336) (lf 3219847) (lf 3219847))) (node (node (lf 12819095703) (lf 15032614928) (lf 12819095703) (lf 12819095703)) (node (lf 516143) (lf 1116992774689177644) (lf 516143) (lf 516143)) (node (lf 1892581) (lf 1130522263121756172) (lf 1892581) (lf 1892581)) (node (lf 3391803) (lf 7305658328797149446158) (lf 3391803) (lf 3391803))) (node (node (lf 26941055082509) (lf 116553870278672) (lf 26941055082509) (lf 26941055082509)) (node (lf 15772262603) (lf 131953072914478) (lf 15772262603) (lf 15772262603)) (node (lf 136355549880550) (lf 828759092217905179) (lf 136355549880550) (lf 136355549880550)) (node (lf 3252619) (lf 9002839861568947552294) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1155085) (lf 107212987498526) (lf 1155085) (lf 1155085)) (node (lf 8929043885775664726162) (lf 116553870278684) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 134704738771141) (lf 954875284074168396) (lf 134704738771141) (lf 134704738771141)) (node (lf 1117027414004367540) (lf 101165136543766) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 116560313360530) (lf 116561118134339) (lf 116560313360530) (lf 116560313360530)) (node (lf 3825655861) (lf 954868684722700318) (lf 3825655861) (lf 3825655861)) (node (lf 1810635) (lf 16845471756) (lf 1810635) (lf 1810635)) (node (lf 3490065) (lf 130855172161606) (lf 3490065) (lf 3490065))) (node (node (lf 1351717) (lf 819749693805658128) (lf 1351717) (lf 1351717)) (node (lf 614467) (lf 7822338316140471222316) (lf 614467) (lf 614467)) (node (lf 7852597349) (lf 1130512367651176462) (lf 7852597349) (lf 7852597349)) (node (lf 3408201) (lf 6124994653782087483412) (lf 3408201) (lf 3408201))) (node (node (lf 130304007577765) (lf 123159664312336) (lf 130304007577765) (lf 130304007577765)) (node (lf 130305886871693) (lf 105565196451892) (lf 130305886871693) (lf 130305886871693)) (node (lf 13429720636300764741676) (lf 1130537659237564472) (lf 13429720636300764741676) (lf 13429720636300764741676)) (node (lf 3473791) (lf 7969885253729721565240) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 1204357) (lf 10939383824) (lf 9076770970644182138950) (lf 1204357)) (node (lf 91277957943850287122169894) (lf 819749693805658140) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 100948774286038799349235726) (lf 136351522078772) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 132507192058031) (lf 90169349013516) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 17043571204107) (lf 918841537910636588) (lf 17043571204107) (lf 17043571204107)) (node (lf 134702859493557) (lf 131955757334556) (lf 134702859493557) (lf 134702859493557)) (node (lf 103367511405016791359471638) (lf 123158993141832) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1112522164304265398) (lf 134151425392676) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 3825393685) (lf 136353133649996) (lf 3825393685) (lf 3825393685)) (node (lf 1548443) (lf 1080980469405351966) (lf 1548443) (lf 1548443)) (node (lf 15101305045) (lf 16846028880) (lf 15101305045) (lf 15101305045)) (node (lf 3162407) (lf 135255768875116) (lf 3162407) (lf 3162407))) (node (node (lf 1035927981531652258) (lf 819754091852234768) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1630279) (lf 810743595673223214) (lf 1630279) (lf 1630279)) (node (lf 7449944167) (lf 1130512368188047382) (lf 7449944167) (lf 7449944167)) (node (lf 3359067) (lf 7231952421693516349462) (lf 3359067) (lf 3359067)))) (node (node (node (lf 2483200005) (lf 98966985670684) (lf 2483200005) (lf 2483200005)) (node (lf 8781442908838841073806) (lf 963865983540641820) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16107839692) (lf 136352328237110) (lf 16107839692) (lf 16107839692)) (node (lf 132506789224625) (lf 91268994875406) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 783713206178758790) (lf 136351120121902) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 65424767508503) (lf 864786796570329118) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804116066455) (lf 131955086180428) (lf 135804116066455) (lf 135804116066455)) (node (lf 1121530463204868280) (lf 114361021104176) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 10478164980977407000588) (lf 16644964515) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 499765) (lf 810742495758942252) (lf 499765) (lf 499765)) (node (lf 123709890961617) (lf 738675560435449868) (lf 123709890961617) (lf 123709890961617)) (node (lf 3522863) (lf 8707691942095406694412) (lf 3522863) (lf 3522863))) (node (node (lf 1333122668064800804) (lf 123157516566544) (lf 1333122668064800804) (lf 1333122668064800804)) (node (lf 57729259987013) (lf 136352328171566) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577781927) (lf 1130500274633703462) (lf 16577781927) (lf 16577781927)) (node (lf 3260781) (lf 8707755005684329529380) (lf 3260781) (lf 3260781)))) (node (node (node (lf 13355835527) (lf 15033983004) (lf 13355835527) (lf 13355835527)) (node (lf 131954281685166) (lf 963870381587218460) (lf 131954281685166) (lf 131954281685166)) (node (lf 64327403610181) (lf 1008923976489680950) (lf 64327403610181) (lf 64327403610181)) (node (lf 7852679253) (lf 107762072190996) (lf 7852679253) (lf 7852679253))) (node (node (lf 14161436819) (lf 131953610481718) (lf 14161436819) (lf 14161436819)) (node (lf 135801968418983) (lf 1080962877219045406) (lf 135801968418983) (lf 135801968418983)) (node (lf 136354006221012) (lf 136353803845710) (lf 136354006221012) (lf 136354006221012)) (node (lf 3482023) (lf 108864805060676) (lf 3482023) (lf 3482023))) (node (node (lf 15101075615) (lf 783713199668314128) (lf 15101075615) (lf 15101075615)) (node (lf 12953575583) (lf 954868685662224428) (lf 12953575583) (lf 12953575583)) (node (lf 1876131) (lf 1130533258238197772) (lf 1876131) (lf 1876131)) (node (lf 3350935) (lf 6789194530728616263694) (lf 3350935) (lf 3350935))) (node (node (lf 90671650296583557193433100) (lf 954875276826345488) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 44535388921925) (lf 1080980470479093806) (lf 44535388921925) (lf 44535388921925)) (node (lf 7449960491) (lf 1044931880975925296) (lf 7449960491) (lf 7449960491)) (node (lf 3219847) (lf 7305739412282139934768) (lf 3219847) (lf 3219847)))) (node (node (node (lf 24740957921293) (lf 107212987547678) (lf 24740957921293) (lf 24740957921293)) (node (lf 64325255864357) (lf 16643588124) (lf 64325255864357) (lf 64325255864357)) (node (lf 121510330671253) (lf 116561118134350) (lf 121510330671253) (lf 121510330671253)) (node (lf 7986896983) (lf 118757322850326) (lf 7986896983) (lf 7986896983))) (node (node (lf 3691241495) (lf 15033983168) (lf 3691241495) (lf 3691241495)) (node (lf 136901614297269) (lf 954849988058873886) (lf 136901614297269) (lf 136901614297269)) (node (lf 1827019) (lf 16845537300) (lf 1827019) (lf 1827019)) (node (lf 3424537) (lf 127557308317776) (lf 3424537) (lf 3424537))) (node (node (lf 99517413499013) (lf 94563234840592) (lf 99517413499013) (lf 99517413499013)) (node (lf 1663171) (lf 954857684640317484) (lf 1663171) (lf 1663171)) (node (lf 7315693605) (lf 1062934733740933134) (lf 7315693605) (lf 7315693605)) (node (lf 3490125) (lf 9002749779680795328532) (lf 3490125) (lf 3490125))) (node (node (lf 6936768500368374268044) (lf 16644833296) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130306155323533) (lf 963875885453852724) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507057823949) (lf 1130531062973005892) (lf 132507057823949) (lf 132507057823949)) (node (lf 13086457872) (lf 8781587028970692018232) (lf 13086457872) (lf 13086457872))))) (node (node (node (node (lf 1204359) (lf 15033720848) (lf 1204359) (lf 1204359)) (node (lf 105015240155303) (lf 94563234840604) (lf 105015240155303) (lf 105015240155303)) (node (lf 1712209) (lf 1008923976355463220) (lf 1712209) (lf 1712209)) (node (lf 131957436268718) (lf 107761535320076) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 43432789811215) (lf 123158389948460) (lf 43432789811215) (lf 43432789811215)) (node (lf 103915996881045) (lf 16644964380) (lf 103915996881045) (lf 103915996881045)) (node (lf 135804250415315) (lf 16106766408) (lf 135804250415315) (lf 135804250415315)) (node (lf 136905775456473) (lf 107763280150566) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 153935386165268) (lf 15033024579) (lf 153935386165268) (lf 153935386165268)) (node (lf 1564827) (lf 131956429013022) (lf 1564827) (lf 1564827)) (node (lf 6376054863) (lf 16846225512) (lf 6376054863) (lf 6376054863)) (node (lf 3424553) (lf 6789068428839538032652) (lf 3424553) (lf 3424553))) (node (node (lf 3288653861) (lf 98961281417232) (lf 3288653861) (lf 3288653861)) (node (lf 47833655336967) (lf 819750794525327406) (lf 47833655336967) (lf 47833655336967)) (node (lf 7449927751) (lf 1130494776941264932) (lf 7449927751) (lf 7449927751)) (node (lf 3318163) (lf 7969885235038023893014) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074117765) (lf 13087801372) (lf 11074117765) (lf 11074117765)) (node (lf 1450033) (lf 105565196288028) (lf 1450033) (lf 1450033)) (node (lf 5839167571) (lf 123157516714038) (lf 5839167571) (lf 5839167571)) (node (lf 1085498367919390896) (lf 108861181181966) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 44533509398541) (lf 954862087988478004) (lf 44533509398541) (lf 44533509398541)) (node (lf 65424633159703) (lf 7822203200455068467230) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076770979996205891734) (lf 1117009269511323724) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 958525) (lf 130853695766576) (lf 958525) (lf 958525))) (node (node (lf 1302559) (lf 98959536390160) (lf 1302559) (lf 1302559)) (node (lf 12953559221) (lf 1008905284120641580) (lf 12953559221) (lf 12953559221)) (node (lf 1013431976714764496) (lf 792718755963994124) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3375413) (lf 8707836057283482812428) (lf 3375413) (lf 3375413))) (node (node (lf 11745468587) (lf 112163071557648) (lf 11745468587) (lf 11745468587)) (node (lf 48933703852101) (lf 918829986730311726) (lf 48933703852101) (lf 48933703852101)) (node (lf 7047258185) (lf 1130511269750145062) (lf 7047258185) (lf 7047258185)) (node (lf 3309935) (lf 7305703377987562766374) (lf 3309935) (lf 3309935)))) (node (node (node (lf 891803995751956615) (lf 774708756708950046) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 3691405331) (lf 12885540892) (lf 3691405331) (lf 3691405331)) (node (lf 102762089264516544363790356) (lf 112163071557704) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 136905641320629) (lf 127553281785876) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 3557007381) (lf 13087801416) (lf 3557007381) (lf 3557007381)) (node (lf 7010591510958326464662) (lf 819741998834958366) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 761939) (lf 131956429455444) (lf 761939) (lf 761939)) (node (lf 3195149) (lf 129755526299716) (lf 3195149) (lf 3195149))) (node (node (lf 1835200) (lf 918821190502694928) (lf 1835200) (lf 1835200)) (node (lf 12953575609) (lf 136352328155180) (lf 12953575609) (lf 12953575609)) (node (lf 1892515) (lf 738675560569667598) (lf 1892515) (lf 1892515)) (node (lf 3227973) (lf 8781478919489890746382) (lf 3227973) (lf 3227973))) (node (node (lf 90673421238057828838834188) (lf 116553870327824) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 59928551661581) (lf 1117010367009701934) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943787) (lf 1071953478740197424) (lf 16040943787) (lf 16040943787)) (node (lf 3441021) (lf 9002839867066505691184) (lf 3441021) (lf 3441021)))) (node (node (node (lf 80999653353768227677749252) (lf 963857187447791646) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 93089501971846011145191444) (lf 123158993141788) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 9003002018649834406036) (lf 16644571214) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 136905775538391) (lf 134150485868566) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 100615985488019) (lf 16644571299) (lf 100615985488019) (lf 100615985488019)) (node (lf 136351858475188) (lf 136350045634590) (lf 136351858475188) (lf 136351858475188)) (node (lf 2056403) (lf 16845668388) (lf 2056403) (lf 2056403)) (node (lf 3473693) (lf 135253889826896) (lf 3473693) (lf 3473693))) (node (node (lf 1026919682631049378) (lf 131952938418192) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 55531042086981) (lf 7896161321232462676012) (lf 55531042086981) (lf 55531042086981)) (node (lf 15906709733) (lf 698140415546802196) (lf 15906709733) (lf 15906709733)) (node (lf 3457359) (lf 9002839851673342902292) (lf 3457359) (lf 3457359))) (node (node (lf 8707709974640019669132) (lf 810734797835190300) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707854109071898132676) (lf 918833285130944564) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1080994218402152652) (lf 1130534361642156102) (lf 1080994218402152652) (lf 1080994218402152652)) (node (lf 94562496643088) (lf 7969885260326791331908) (lf 94562496643088) (lf 94562496643088))))) (node (node (node (node (lf 1335435) (lf 16106676240) (lf 1335435) (lf 1335435)) (node (lf 131404458762415) (lf 131952938418204) (lf 131404458762415) (lf 131404458762415)) (node (lf 44535388905489) (lf 136355549446196) (lf 44535388905489) (lf 44535388905489)) (node (lf 132507192107217) (lf 127552744914956) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 81605370723245044522893318) (lf 810743601377476654) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 9002857885867424759956) (lf 774706002158518302) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804250415303) (lf 136353669611592) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905641238713) (lf 127554489745446) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 153937533927444) (lf 136353670258772) (lf 153937533927444) (lf 153937533927444)) (node (lf 2056371) (lf 864786797509853228) (lf 2056371) (lf 2056371)) (node (lf 6375989279) (lf 16846274670) (lf 6375989279) (lf 6375989279)) (node (lf 3440941) (lf 6789140486433576091660) (lf 3440941) (lf 3440941))) (node (node (lf 7046832167) (lf 131953475354640) (lf 7046832167) (lf 7046832167)) (node (lf 127008023044231) (lf 1008906383766503470) (lf 127008023044231) (lf 127008023044231)) (node (lf 16040927463) (lf 1130504672546062372) (lf 16040927463) (lf 16040927463)) (node (lf 3228003) (lf 6789194542823244169252) (lf 3228003) (lf 3228003)))) (node (node (node (lf 13221798021) (lf 112155286855708) (lf 13221798021) (lf 13221798021)) (node (lf 3288702993) (lf 963869282075574300) (lf 3288702993) (lf 3288702993)) (node (lf 16309199059) (lf 7822338321638029361206) (lf 16309199059) (lf 16309199059)) (node (lf 16577896691) (lf 129751902421006) (lf 16577896691) (lf 16577896691))) (node (node (lf 1225023082331250702) (lf 123158390014004) (lf 1225023082331250702) (lf 1225023082331250702)) (node (lf 93696104703966975552176150) (lf 1116988375703076894) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 48934106603593) (lf 131956429389900) (lf 48934106603593) (lf 48934106603593)) (node (lf 1720439936224313406) (lf 108863999754296) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 10551960982613777399830) (lf 112155286536208) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4228309039) (lf 819749695013699628) (lf 4228309039) (lf 4228309039)) (node (lf 942187) (lf 1130511268005314572) (lf 942187) (lf 942187)) (node (lf 3408183) (lf 8781325797102559870990) (lf 3408183) (lf 3408183))) (node (node (lf 15772016811) (lf 15033958416) (lf 15772016811) (lf 15772016811)) (node (lf 12101460473106039095364) (lf 1117004869451481134) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1117024664621465828) (lf 1130533259983028262) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3228021) (lf 9076590809066900946982) (lf 3228021) (lf 3228021)))) (node (node (node (lf 11476770955) (lf 819744752982736926) (lf 11476770955) (lf 11476770955)) (node (lf 16308936883) (lf 16107700252) (lf 16308936883) (lf 16308936883)) (node (lf 102762974726248130400518164) (lf 15033958472) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 136905641074869) (lf 135249863294996) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 117110136283283) (lf 12886237262) (lf 117110136283283) (lf 117110136283283)) (node (lf 9076653869361651826838) (lf 1080963976730689566) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 680011) (lf 136354475982934) (lf 680011) (lf 680011)) (node (lf 3326223) (lf 114362497499206) (lf 3326223) (lf 3326223))) (node (node (lf 1351843) (lf 131951998779408) (lf 1351843) (lf 1351843)) (node (lf 12953526449) (lf 123156845625388) (lf 12953526449) (lf 12953526449)) (node (lf 1990819) (lf 1130500273023090702) (lf 1990819) (lf 1990819)) (node (lf 3211591) (lf 8707800029585975410702) (lf 3211591) (lf 3211591))) (node (node (lf 130304007577771) (lf 963886874261880848) (lf 130304007577771) (lf 130304007577771)) (node (lf 114912724082885) (lf 864791196093300788) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315742765) (lf 1130522266074546232) (lf 7315742765) (lf 7315742765)) (node (lf 3359103) (lf 8560262124484747264048) (lf 3359103) (lf 3359103)))) (node (node (node (lf 112711552835717) (lf 136350381883422) (lf 112711552835717) (lf 112711552835717)) (node (lf 101716973740197) (lf 117653516173340) (lf 101716973740197) (lf 101716973740197)) (node (lf 1761367) (lf 123159665180758) (lf 1761367) (lf 1761367)) (node (lf 136905775308983) (lf 101166076067876) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 118209782210711) (lf 13086867528) (lf 118209782210711) (lf 118209782210711)) (node (lf 499755) (lf 1080976071358775326) (lf 499755) (lf 499755)) (node (lf 9224371956932425629850) (lf 16845766704) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3408159) (lf 134154915053656) (lf 3408159) (lf 3408159))) (node (node (lf 1368103) (lf 105564793585680) (lf 1368103) (lf 1368103)) (node (lf 97926681115941660810297348) (lf 1008923975818592300) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443613413) (lf 1130504671472320532) (lf 16443613413) (lf 16443613413)) (node (lf 3244369) (lf 6789140491931134230550) (lf 3244369) (lf 3244369))) (node (node (lf 26941189349391) (lf 86866653331484) (lf 26941189349391) (lf 26941189349391)) (node (lf 8707854107422429315212) (lf 918833285265195060) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1067481769849749676) (lf 1130537661385048152) (lf 1067481769849749676) (lf 1067481769849749676)) (node (lf 98960543219728) (lf 8707800059272789360708) (lf 98960543219728) (lf 98960543219728)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 13086818320) (lf 8707800060372300988486) (lf 77978150488493595035746308)) (node (lf 61026049810447) (lf 136350045290524) (lf 61026049810447) (lf 61026049810447)) (node (lf 43435743043599) (lf 963869282075787316) (lf 43435743043599) (lf 43435743043599)) (node (lf 7449731119) (lf 78074720927756) (lf 7449731119) (lf 7449731119))) (node (node (lf 918828891447050372) (lf 819749701120606252) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 134702322573461) (lf 131955623100444) (lf 134702322573461) (lf 134702322573461)) (node (lf 65426780905495) (lf 16644964544) (lf 65426780905495) (lf 65426780905495)) (node (lf 1117028513516011702) (lf 127554355527716) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 963870385950048390) (lf 131955087138892) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1564861) (lf 131951999172638) (lf 1564861) (lf 1564861)) (node (lf 761933) (lf 13288824902) (lf 761933) (lf 761933)) (node (lf 3178789) (lf 135255500439656) (lf 3178789) (lf 3178789))) (node (node (lf 127005875364007) (lf 963865983540641808) (lf 127005875364007) (lf 127005875364007)) (node (lf 954875284410613892) (lf 136355549380652) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15369543845) (lf 738675561106538518) (lf 15369543845) (lf 15369543845)) (node (lf 3359063) (lf 6789194535126662774806) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1089541) (lf 94568939094044) (lf 1089541) (lf 1089541)) (node (lf 131404458745999) (lf 95662343831580) (lf 131404458745999) (lf 131404458745999)) (node (lf 132506252353741) (lf 963875885588070454) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507057856721) (lf 81373390077966) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 95667109314694) (lf 123156980588590) (lf 95667109314694) (lf 95667109314694)) (node (lf 31339772796967) (lf 1080958479172468766) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804116164759) (lf 16644964424) (lf 135804116164759) (lf 135804116164759)) (node (lf 1121531563521802424) (lf 101166881374256) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1269907) (lf 16644833443) (lf 1269907) (lf 1269907)) (node (lf 1548349) (lf 1080959579623637036) (lf 1548349) (lf 1548349)) (node (lf 123710025179345) (lf 698136016963354636) (lf 123710025179345) (lf 123710025179345)) (node (lf 3440943) (lf 7305703363693911605260) (lf 3440943) (lf 3440943))) (node (node (lf 7046897713) (lf 100060793061392) (lf 7046897713) (lf 7046897713)) (node (lf 1035945575395639430) (lf 963875885051199534) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040911047) (lf 1130537657895387172) (lf 16040911047) (lf 16040911047)) (node (lf 3309929) (lf 8560118002699601379364) (lf 3309929) (lf 3309929)))) (node (node (node (lf 4765048839) (lf 117653516083228) (lf 4765048839) (lf 4765048839)) (node (lf 132504104607917) (lf 100060390408220) (lf 132504104607917) (lf 132504104607917)) (node (lf 8929188018558074372242) (lf 123157516763190) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16309182643) (lf 91269397528596) (lf 16309182643) (lf 16309182643))) (node (node (lf 14161191059) (lf 963870386754863158) (lf 14161191059) (lf 14161191059)) (node (lf 135802102669479) (lf 7822230222052832739358) (lf 135802102669479) (lf 135802102669479)) (node (lf 136903762043093) (lf 136353669611598) (lf 136903762043093) (lf 136903762043093)) (node (lf 3293443) (lf 130854232637496) (lf 3293443) (lf 3293443))) (node (node (lf 12819095695) (lf 16106356752) (lf 12819095695) (lf 12819095695)) (node (lf 516127) (lf 105564659580972) (lf 516127) (lf 516127)) (node (lf 1925349) (lf 1044920335097200652) (lf 1925349) (lf 1925349)) (node (lf 3440955) (lf 7674593210272011567118) (lf 3440955) (lf 3440955))) (node (node (lf 59926672416805) (lf 15032975376) (lf 59926672416805) (lf 59926672416805)) (node (lf 13758980235) (lf 136351119425582) (lf 13758980235) (lf 13758980235)) (node (lf 136355549880548) (lf 882802294390292528) (lf 136355549880548) (lf 136355549880548)) (node (lf 3277175) (lf 8781541983078813581350) (lf 3277175) (lf 3277175)))) (node (node (node (lf 42332338626571) (lf 918821190502998046) (lf 42332338626571) (lf 42332338626571)) (node (lf 1482805) (lf 117653516124188) (lf 1482805) (lf 1482805)) (node (lf 119311307415701) (lf 963882483328925772) (lf 119311307415701) (lf 119311307415701)) (node (lf 1103514964915290292) (lf 107762206408726) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 954862087049461892) (lf 117660630409302) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 466999) (lf 131954281529374) (lf 466999) (lf 466999)) (node (lf 2056413) (lf 10403037198) (lf 2056413) (lf 2056413)) (node (lf 3522833) (lf 134153707094086) (lf 3522833) (lf 3522833))) (node (node (lf 3557138469) (lf 105564659351568) (lf 3557138469) (lf 3557138469)) (node (lf 680003) (lf 7896125292435443646508) (lf 680003) (lf 680003)) (node (lf 7047258181) (lf 936833944174329870) (lf 7047258181) (lf 7047258181)) (node (lf 3457353) (lf 6493929535256949604372) (lf 3457353) (lf 3457353))) (node (node (lf 103915728511117) (lf 131955757334544) (lf 103915728511117) (lf 103915728511117)) (node (lf 130306155323589) (lf 918839889180065844) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507057873101) (lf 1107986673805738040) (lf 132507057873101) (lf 132507057873101)) (node (lf 3506559) (lf 8781541992974418231352) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 1335429) (lf 116553870237712) (lf 8560262142076933308496) (lf 1335429)) (node (lf 91277957943850287122169870) (lf 105564659351580) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100949364581849158054887438) (lf 1008922876843819060) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 131957436268774) (lf 91268860657676) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 43431850270731) (lf 94568939372588) (lf 43431850270731) (lf 43431850270731)) (node (lf 101716973625493) (lf 136353803845660) (lf 101716973625493) (lf 101716973625493)) (node (lf 103367511432038939215052822) (lf 131955086164040) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 136905775554793) (lf 135250937036836) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 5972877333) (lf 116553870327875) (lf 5972877333) (lf 5972877333)) (node (lf 2056381) (lf 1117009266424315934) (lf 2056381) (lf 2056381)) (node (lf 15101305037) (lf 14496784472) (lf 15101305037) (lf 15101305037)) (node (lf 3227943) (lf 8781289767206029213708) (lf 3227943) (lf 3227943))) (node (node (lf 1035923583015338118) (lf 105565196288016) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 47834058006599) (lf 1008905284254859310) (lf 47834058006599) (lf 47834058006599)) (node (lf 7986815079) (lf 1130531059885998102) (lf 7986815079) (lf 7986815079)) (node (lf 3391835) (lf 7305739397988488773654) (lf 3391835) (lf 3391835)))) (node (node (node (lf 4630683653) (lf 100066497314844) (lf 4630683653) (lf 4630683653)) (node (lf 8781505959783715651726) (lf 123156979630108) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16107962577) (lf 918834384642572342) (lf 16107962577) (lf 16107962577)) (node (lf 1085498367919587536) (lf 96766553096206) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 26939175854093) (lf 819754099167117364) (lf 26939175854093) (lf 26939175854093)) (node (lf 30239992635415) (lf 783713201413275678) (lf 30239992635415) (lf 30239992635415)) (node (lf 9076798002144061571270) (lf 136353132691532) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2056435) (lf 118759067680816) (lf 2056435) (lf 2056435))) (node (node (lf 10478164998020038606868) (lf 86863432089616) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4094009373) (lf 7527082324569524437036) (lf 4094009373) (lf 4094009373)) (node (lf 15101305049) (lf 1130493675819008012) (lf 15101305049) (lf 15101305049)) (node (lf 3211569) (lf 7969876222341210996748) (lf 3211569) (lf 3211569))) (node (node (lf 1400875) (lf 131953609588752) (lf 1400875) (lf 1400875)) (node (lf 48933703852103) (lf 95662746697774) (lf 48933703852103) (lf 48933703852103)) (node (lf 15503777959) (lf 828753594659684379) (lf 15503777959) (lf 15503777959)) (node (lf 3309933) (lf 8781541981979301953572) (lf 3309933) (lf 3309933)))) (node (node (node (lf 11208417415) (lf 16107462684) (lf 11208417415) (lf 11208417415)) (node (lf 131954281685164) (lf 123157516566556) (lf 131954281685164) (lf 131954281685164)) (node (lf 48933972254741) (lf 1080981570527608886) (lf 48933972254741) (lf 48933972254741)) (node (lf 7852433461) (lf 108861583835156) (lf 7852433461) (lf 7852433461))) (node (node (lf 7748434236364146507923) (lf 136351656992822) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135801968418967) (lf 1116991674238009374) (lf 135801968418967) (lf 135801968418967)) (node (lf 136354476007638) (lf 16107962446) (lf 136354476007638) (lf 136354476007638)) (node (lf 3514795) (lf 114362363281476) (lf 3514795) (lf 3514795))) (node (node (lf 1573022) (lf 810734797835190288) (lf 1573022) (lf 1573022)) (node (lf 12819292335) (lf 963875884916981804) (lf 12819292335) (lf 12819292335)) (node (lf 1925351) (lf 1071941932861472780) (lf 1925351) (lf 1925351)) (node (lf 3547567) (lf 7969786151448175050766) (lf 3547567) (lf 3547567))) (node (node (lf 90673421238059478307651620) (lf 123158993141776) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 59928820162629) (lf 1117009267498057774) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040960235) (lf 1130531061630828592) (lf 16040960235) (lf 16040960235)) (node (lf 3375485) (lf 7674674293757002055728) (lf 3375485) (lf 3375485)))) (node (node (node (lf 42333143965709) (lf 954852741804097566) (lf 42333143965709) (lf 42333143965709)) (node (lf 64325255864341) (lf 112155421147164) (lf 64325255864341) (lf 64325255864341)) (node (lf 134704470204565) (lf 117660629778510) (lf 134704470204565) (lf 134704470204565)) (node (lf 7986798647) (lf 127553416003606) (lf 7986798647) (lf 7986798647))) (node (node (lf 5838725143) (lf 16107700259) (lf 5838725143) (lf 5838725143)) (node (lf 136902151184567) (lf 963857187447832606) (lf 136902151184567) (lf 136902151184567)) (node (lf 2056415) (lf 10403102742) (lf 2056415) (lf 2056415)) (node (lf 3375389) (lf 129756331606096) (lf 3375389) (lf 3375389))) (node (node (lf 125906229502117) (lf 954857684640038928) (lf 125906229502117) (lf 125906229502117)) (node (lf 1728707) (lf 963864884029276204) (lf 1728707) (lf 1728707)) (node (lf 7852564549) (lf 1130533258372415502) (lf 7852564549) (lf 7852564549)) (node (lf 3539277) (lf 6789149498030877360148) (lf 3539277) (lf 3539277))) (node (node (lf 8707709976289488486564) (lf 16644964368) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130306960629957) (lf 123158188687412) (lf 130306960629957) (lf 130306960629957)) (node (lf 132507057823917) (lf 1130533261996294212) (lf 132507057823917) (lf 132507057823917)) (node (lf 89620801110032) (lf 9076770962947600744504) (lf 89620801110032) (lf 89620801110032))))) (node (node (node (node (lf 1335431) (lf 15032934416) (lf 1335431) (lf 1335431)) (node (lf 97318524477583) (lf 954857684640038940) (lf 97318524477583) (lf 97318524477583)) (node (lf 44535523156041) (lf 1080981570393391156) (lf 44535523156041) (lf 44535523156041)) (node (lf 131957436235950) (lf 108861046964236) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 43433863553039) (lf 131954482970668) (lf 43433863553039) (lf 43433863553039)) (node (lf 134702322458773) (lf 6420241643651337650206) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311441748119) (lf 16643637320) (lf 119311441748119) (lf 119311441748119)) (node (lf 136905775456441) (lf 108862791794726) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 153937533648916) (lf 16106766403) (lf 153937533648916) (lf 153937533648916)) (node (lf 2056383) (lf 136354475524126) (lf 2056383) (lf 2056383)) (node (lf 778327) (lf 15838961772) (lf 778327) (lf 778327)) (node (lf 3457321) (lf 8707538819708075819020) (lf 3457321) (lf 3457321))) (node (node (lf 3825524773) (lf 954862082686615568) (lf 3825524773) (lf 3825524773)) (node (lf 98531217785703672605851654) (lf 7527091332868290822190) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7986798663) (lf 792723704772952100) (lf 7986798663) (lf 7986798663)) (node (lf 3514795) (lf 6494001601647080685604) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221601413) (lf 4832387100) (lf 13221601413) (lf 13221601413)) (node (lf 3288719405) (lf 98960878764060) (lf 3288719405) (lf 3288719405)) (node (lf 7718215763) (lf 131953609736246) (lf 7718215763) (lf 7718215763)) (node (lf 1085498367650955440) (lf 114358739402766) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1225005488064806924) (lf 963869287243235380) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 93694038668630720082395158) (lf 7895990176750040891422) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9076798002144061472918) (lf 1008923977966075980) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 893021) (lf 134152230699056) (lf 893021) (lf 893021))) (node (node (lf 34636696838159) (lf 100059182235664) (lf 34636696838159) (lf 34636696838159)) (node (lf 12953559213) (lf 1080962878158569516) (lf 12953559213) (lf 12953559213)) (node (lf 843877) (lf 1130500272888872972) (lf 843877) (lf 843877)) (node (lf 3391797) (lf 6789068429939049660430) (lf 3391797) (lf 3391797))) (node (node (lf 11611234443) (lf 12885540880) (lf 11611234443) (lf 11611234443)) (node (lf 57729796874309) (lf 7896125293534955274286) (lf 57729796874309) (lf 57729796874309)) (node (lf 1621353597059760200) (lf 1044926383417786406) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3342703) (lf 7969786164642314584102) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1138699) (lf 878296495940796446) (lf 1138699) (lf 1138699)) (node (lf 7717969971) (lf 116561118134300) (lf 7717969971) (lf 7717969971)) (node (lf 102762974726248130400632852) (lf 12885540936) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 134706483601589) (lf 129752305074196) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 5704491029) (lf 112163072270412) (lf 5704491029) (lf 5704491029)) (node (lf 9076653869361651925158) (lf 7822239229252087496734) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 761931) (lf 136354475966548) (lf 761931) (lf 761931)) (node (lf 3244301) (lf 130855037943876) (lf 3244301) (lf 3244301))) (node (node (lf 303139) (lf 86866653331472) (lf 303139) (lf 303139)) (node (lf 12953575601) (lf 918828887084433452) (lf 12953575601) (lf 12953575601)) (node (lf 1990891) (lf 747682759824424974) (lf 1990891) (lf 1990891)) (node (lf 3260741) (lf 9002839848374808018958) (lf 3260741) (lf 3260741))) (node (node (lf 90673421238059478307602444) (lf 117653516173328) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 100344827939109294114947140) (lf 131956429144110) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9224444023324234301610) (lf 1130538758212337712) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3473789) (lf 9076626843361478115376) (lf 3473789) (lf 3473789)))) (node (node (node (lf 81000833945388945089052676) (lf 123156242350110) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 93091568025198314593337380) (lf 131955086163996) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9002984002601856041108) (lf 963886881375436884) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 136905775538359) (lf 135249997512726) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 118208171532435) (lf 16644571203) (lf 118208171532435) (lf 118208171532435)) (node (lf 136352328261814) (lf 918821190637289502) (lf 136352328261814) (lf 136352328261814)) (node (lf 1728667) (lf 11141341222) (lf 1728667) (lf 1728667)) (node (lf 3490077) (lf 127557845188696) (lf 3490077) (lf 3490077))) (node (node (lf 1026915284114751620) (lf 136350984929296) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 46734412128261) (lf 1008922876306948140) (lf 46734412128261) (lf 46734412128261)) (node (lf 16443580645) (lf 1130493676355878932) (lf 16443580645) (lf 16443580645)) (node (lf 3539279) (lf 7969930269934786052116) (lf 3539279) (lf 3539279))) (node (node (lf 8707709976289488437388) (lf 819741997224149020) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8117504253868195217548) (lf 954862082686779444) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1080994218402152620) (lf 1130534362313244752) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 107213926793232) (lf 8560181070686570725444) (lf 107213926793232) (lf 107213926793232))))) (node (node (node (node (lf 1597579) (lf 16644333584) (lf 1597579) (lf 1597579)) (node (lf 131403519221903) (lf 136350984929308) (lf 131403519221903) (lf 131403519221903)) (node (lf 1513254010252525640) (lf 105565330669622) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 132507192107185) (lf 129751768203276) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 96217938911371) (lf 819750800632234030) (lf 96217938911371) (lf 96217938911371)) (node (lf 9002839869819446395028) (lf 7527046288075924013086) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311441649815) (lf 123159664312392) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905641107641) (lf 129753513033766) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 237595) (lf 136353804476502) (lf 237595) (lf 237595)) (node (lf 1400987) (lf 7527055302971760164908) (lf 1400987) (lf 1400987)) (node (lf 778271) (lf 16375832692) (lf 778271) (lf 778271)) (node (lf 3457325) (lf 7305649320498383061004) (lf 3457325) (lf 3457325))) (node (node (lf 7046897703) (lf 136351521865744) (lf 7046897703) (lf 7046897703)) (node (lf 126458200121538) (lf 105564793798702) (lf 126458200121538) (lf 126458200121538)) (node (lf 16577798375) (lf 1130531060825522212) (lf 16577798375) (lf 16577798375)) (node (lf 3309923) (lf 7305703376888051138596) (lf 3309923) (lf 3309923)))) (node (node (node (lf 1105927) (lf 112163272884252) (lf 1105927) (lf 1105927)) (node (lf 1369121227842879504) (lf 123157382332444) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14295916691) (lf 7896125297933001785398) (lf 14295916691) (lf 14295916691)) (node (lf 16443662547) (lf 130851414065166) (lf 16443662547) (lf 16443662547))) (node (node (lf 1225023082331250700) (lf 136351522775092) (lf 1225023082331250700) (lf 1225023082331250700)) (node (lf 93696104730989123407757334) (lf 6715425577628246376478) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5973401685) (lf 136354475901004) (lf 5973401685) (lf 5973401685)) (node (lf 3162371) (lf 114361557975096) (lf 3162371) (lf 3162371))) (node (node (lf 10551960982613777399822) (lf 5234720784) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4228309023) (lf 7527091331768779194412) (lf 4228309023) (lf 4228309023)) (node (lf 876611) (lf 936833944040112140) (lf 876611) (lf 876611)) (node (lf 3424567) (lf 7305649321597894688782) (lf 3424567) (lf 3424567))) (node (node (lf 8633859947400709554314) (lf 16107700240) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12101532535098593321028) (lf 954858784151945262) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 1117024664621465828) (lf 1071947981182058534) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3277173) (lf 8560118003799113007142) (lf 3277173) (lf 3277173)))) (node (node (node (lf 13624254603) (lf 105564056305694) (lf 13624254603) (lf 13624254603)) (node (lf 12282388627) (lf 16644571164) (lf 12282388627) (lf 12282388627)) (node (lf 119311307530437) (lf 16107700296) (lf 119311307530437) (lf 119311307530437)) (node (lf 134705544077493) (lf 90170020102166) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 117110136283269) (lf 12885540931) (lf 117110136283269) (lf 117110136283269)) (node (lf 9076653868811560468630) (lf 1116992773749653534) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12765570287955020955674) (lf 136355549724758) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3375377) (lf 118760544075846) (lf 3375377) (lf 3375377))) (node (node (lf 1368227) (lf 136350045290512) (lf 1368227) (lf 1368227)) (node (lf 869299194305118384) (lf 131952938647596) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 8929278100447367282850) (lf 1130504671069667342) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3227975) (lf 8707836058382994440206) (lf 3227975) (lf 3227975))) (node (node (lf 130303739125925) (lf 123159530078224) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912724082829) (lf 819754093060210740) (lf 114912724082829) (lf 114912724082829)) (node (lf 7315693645) (lf 1130534360702631992) (lf 7315693645) (lf 7315693645)) (node (lf 3383707) (lf 8707836077074692112432) (lf 3383707) (lf 3383707)))) (node (node (node (lf 94567463469188) (lf 783720896249823267) (lf 94567463469188) (lf 94567463469188)) (node (lf 101716973740181) (lf 15033024540) (lf 101716973740181) (lf 101716973740181)) (node (lf 65426915254343) (lf 131955758202966) (lf 65426915254343) (lf 65426915254343)) (node (lf 135805995245751) (lf 107763145932836) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 118209782145159) (lf 116553870278723) (lf 118209782145159) (lf 118209782145159)) (node (lf 516147) (lf 1117004868377739294) (lf 516147) (lf 516147)) (node (lf 1810525) (lf 12349300792) (lf 1810525) (lf 1810525)) (node (lf 3440927) (lf 135254426697816) (lf 3440927) (lf 3440927))) (node (node (lf 3691372583) (lf 95662343831568) (lf 3691372583) (lf 3691372583)) (node (lf 97926681115943859833552900) (lf 1080981569856520236) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906676933) (lf 972862741596012564) (lf 15906676933) (lf 15906676933)) (node (lf 3375445) (lf 6494001593950499291158) (lf 3375445) (lf 3375445))) (node (node (lf 26941189316623) (lf 954849988058529820) (lf 26941189316623) (lf 26941189316623)) (node (lf 8707854109071898083468) (lf 7822338320538517733428) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1080994217999302828) (lf 1130533264412213352) (lf 1080994217999302828) (lf 1080994217999302828)) (node (lf 100060054863888) (lf 8560262135479863541828) (lf 100060054863888) (lf 100060054863888)))))) (node (node (node (node (node (lf 1106053) (lf 112163272884240) (lf 8560262136579375169606) (lf 1106053)) (node (lf 61026049777679) (lf 783720896249823260) (lf 61026049777679) (lf 61026049777679)) (node (lf 61028197523471) (lf 123157382545460) (lf 61028197523471) (lf 61028197523471)) (node (lf 13503516619794991923246) (lf 81373255860236) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 112161729912964) (lf 105564660326444) (lf 112161729912964) (lf 112161729912964)) (node (lf 103916265447589) (lf 136353669611548) (lf 103916265447589) (lf 103916265447589)) (node (lf 103366625961301253300994070) (lf 112155421147208) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 9150697582724241866934) (lf 129753378816036) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 963870386419851398) (lf 136353133387852) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1548467) (lf 136350045683742) (lf 1548467) (lf 1548467)) (node (lf 6241755165) (lf 16845946950) (lf 6241755165) (lf 6241755165)) (node (lf 3227941) (lf 130857722298476) (lf 3227941) (lf 3227941))) (node (node (lf 127005875298439) (lf 123156979630096) (lf 127005875298439) (lf 127005875298439)) (node (lf 1026932878448541828) (lf 864790096179003438) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9003074085041038983332) (lf 828747553654112278) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3424599) (lf 8781442895090918227990) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1409392645) (lf 107213926793244) (lf 1409392645) (lf 1409392645)) (node (lf 7010555477762724118670) (lf 918829986595848220) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 131956429430988) (lf 123158188703798) (lf 131956429430988) (lf 131956429430988)) (node (lf 132507057856689) (lf 82472901722126) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 95668115988618) (lf 123158389964846) (lf 95668115988618) (lf 95668115988618)) (node (lf 31339772698647) (lf 1116987276191432734) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804653068487) (lf 963882476215320652) (lf 135804653068487) (lf 135804653068487)) (node (lf 9187586568371679461560) (lf 107763951239216) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1269899) (lf 16644833347) (lf 1269899) (lf 1269899)) (node (lf 4094074925) (lf 1116988376642601004) (lf 4094074925) (lf 4094074925)) (node (lf 15101321433) (lf 1130481581190922252) (lf 15101321433) (lf 15101321433)) (node (lf 3457327) (lf 7969786150348663422988) (lf 3457327) (lf 3457327))) (node (node (lf 1333096279248781348) (lf 954863182198259728) (lf 1333096279248781348) (lf 1333096279248781348)) (node (lf 44535120453701) (lf 123158188638254) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040911015) (lf 1130538757407031332) (lf 16040911015) (lf 16040911015)) (node (lf 3178861) (lf 8707691955289546227748) (lf 3178861) (lf 3178861)))) (node (node (node (lf 10134610055) (lf 15033720860) (lf 10134610055) (lf 10134610055)) (node (lf 105564995961004) (lf 918834384642424860) (lf 105564995961004) (lf 105564995961004)) (node (lf 1744981) (lf 136351656296502) (lf 1744981) (lf 1744981)) (node (lf 9224480056519836713138) (lf 96766955749396) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12013723795) (lf 123157517459510) (lf 12013723795) (lf 12013723795)) (node (lf 135802102669463) (lf 7896017198347805163550) (lf 135802102669463) (lf 135802102669463)) (node (lf 136904298930391) (lf 123159664312398) (lf 136904298930391) (lf 136904298930391)) (node (lf 3326211) (lf 134152767569976) (lf 3326211) (lf 3326211))) (node (node (lf 14966579343) (lf 16643227664) (lf 14966579343) (lf 14966579343)) (node (lf 12953575607) (lf 918839888643194924) (lf 12953575607) (lf 12953575607)) (node (lf 1990885) (lf 1130531059214909452) (lf 1990885) (lf 1990885)) (node (lf 3473723) (lf 7969741115451901263886) (lf 3473723) (lf 3473723))) (node (node (lf 59926672416781) (lf 16643588112) (lf 59926672416781) (lf 59926672416781)) (node (lf 1053954476615417994) (lf 7896161322331974303790) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1925227) (lf 1130511270421233712) (lf 1925227) (lf 1925227)) (node (lf 3449251) (lf 8781587019075087368230) (lf 3449251) (lf 3449251)))) (node (node (node (lf 42333143932939) (lf 89620801503262) (lf 42333143932939) (lf 42333143932939)) (node (lf 64324987412517) (lf 15032975388) (lf 64324987412517) (lf 64324987412517)) (node (lf 134704738771093) (lf 131955087114316) (lf 134704738771093) (lf 134704738771093)) (node (lf 1117027413064843444) (lf 108861718052886) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 116560313360516) (lf 117660629778499) (lf 116560313360516) (lf 116560313360516)) (node (lf 466997) (lf 918821190503039006) (lf 466997) (lf 466997)) (node (lf 1810587) (lf 16845488142) (lf 1810587) (lf 1810587)) (node (lf 3375385) (lf 135253218738246) (lf 3375385) (lf 3375385))) (node (node (lf 3020201989) (lf 94562832187408) (lf 3020201989) (lf 3020201989)) (node (lf 1614019) (lf 1008918478260371500) (lf 1614019) (lf 1614019)) (node (lf 7852630117) (lf 1130517865209397262) (lf 7852630117) (lf 7852630117)) (node (lf 3391821) (lf 6789077440436839301140) (lf 3391821) (lf 3391821))) (node (node (lf 130304007577741) (lf 136353803845648) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912724033677) (lf 105565196501044) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507057873069) (lf 936856485035114564) (lf 132507057873069) (lf 132507057873069)) (node (lf 10938974224) (lf 9076689898154307928120) (lf 10938974224) (lf 10938974224))))) (node (node (node (node (lf 1597573) (lf 117658683621392) (lf 8707836094666878156880) (lf 1597573)) (node (lf 91277957943850287122137102) (lf 94562832187420) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 100949364644900102929465358) (lf 1080980470881746996) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1080995317913796782) (lf 96766418878476) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 43431850270727) (lf 107213927071788) (lf 43431850270727) (lf 43431850270727)) (node (lf 134702591025317) (lf 16107962396) (lf 134702591025317) (lf 134702591025317)) (node (lf 103367511432038389123694614) (lf 136353132675144) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 136905775554777) (lf 96768163708966) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 5973155863) (lf 117653516173379) (lf 5973155863) (lf 5973155863)) (node (lf 1564851) (lf 1080981568916996126) (lf 1564851) (lf 1564851)) (node (lf 14832804045) (lf 16846094424) (lf 14832804045) (lf 14832804045)) (node (lf 3326247) (lf 6051198665889813790732) (lf 3326247) (lf 3326247))) (node (node (lf 1035927981061849222) (lf 98960878764048) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 43435608825863) (lf 1080962878292787246) (lf 43435608825863) (lf 43435608825863)) (node (lf 7047274567) (lf 1107970730551590934) (lf 7047274567) (lf 7047274567)) (node (lf 3473755) (lf 7969822184643240591382) (lf 3473755) (lf 3473755)))) (node (node (node (lf 4630814725) (lf 12886237212) (lf 4630814725) (lf 4630814725)) (node (lf 8781505959783715618958) (lf 131953072652316) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 131956429430988) (lf 100060793208886) (lf 131956429430988) (lf 131956429430988)) (node (lf 1085498367919587504) (lf 101164599672846) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 44531361898509) (lf 105565197197364) (lf 44531361898509) (lf 44531361898509)) (node (lf 65424633258023) (lf 7527055295275178770462) (lf 65424633258023) (lf 65424633258023)) (node (lf 8191327264458147414166) (lf 7896161338824648720460) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2056427) (lf 127555160834096) (lf 2056427) (lf 2056427))) (node (node (lf 10478164998020038606860) (lf 94560953008144) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 499757) (lf 7822230229749414133804) (lf 499757) (lf 499757)) (node (lf 15101305041) (lf 747682759690207244) (lf 15101305041) (lf 15101305041)) (node (lf 3244337) (lf 8707754992490189996044) (lf 3244337) (lf 3244337))) (node (node (lf 3154485291) (lf 136351656099856) (lf 3154485291) (lf 3154485291)) (node (lf 57729796874311) (lf 123156979843118) (lf 57729796874311) (lf 57729796874311)) (node (lf 9076870068535266164902) (lf 828753601303609382) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3162479) (lf 8707836070477622345764) (lf 3162479) (lf 3162479)))) (node (node (node (lf 13355901063) (lf 16644333596) (lf 13355901063) (lf 13355901063)) (node (lf 1466419) (lf 12885491740) (lf 1466419) (lf 1466419)) (node (lf 64327403610133) (lf 131956429209654) (lf 64327403610133) (lf 64327403610133)) (node (lf 13724904574675183108148) (lf 114359142055956) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1220629) (lf 12886237256) (lf 1220629) (lf 1220629)) (node (lf 105015642742935) (lf 864791194616905758) (lf 105015642742935) (lf 105015642742935)) (node (lf 136354476007636) (lf 16644833358) (lf 136354476007636) (lf 136354476007636)) (node (lf 3547567) (lf 118760409858116) (lf 3547567) (lf 3547567))) (node (node (lf 1835166) (lf 819741997224149008) (lf 1835166) (lf 1835166)) (node (lf 12819292319) (lf 123158188621868) (lf 12819292319) (lf 12819292319)) (node (lf 1990887) (lf 1098963530625744908) (lf 1990887) (lf 1990887)) (node (lf 3178821) (lf 7305739393590442262542) (lf 3178821) (lf 3178821))) (node (node (lf 90673421184014633310388236) (lf 131955086163984) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 44535388872717) (lf 1008923975952810030) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726091) (lf 1062946279485440048) (lf 15906726091) (lf 15906726091)) (node (lf 3391869) (lf 8560118009296671146032) (lf 3391869) (lf 3391869)))) (node (node (node (lf 42334217707533) (lf 954849988058832926) (lf 42334217707533) (lf 42334217707533)) (node (lf 33538661720085) (lf 954875276826345500) (lf 33538661720085) (lf 33538661720085)) (node (lf 9003002018649834406084) (lf 15033958478) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7986667575) (lf 129752439291926) (lf 7986667575) (lf 7986667575))) (node (node (lf 5838921751) (lf 16107700387) (lf 5838921751) (lf 5838921751)) (node (lf 136902151184565) (lf 123155906101278) (lf 136902151184565) (lf 136902151184565)) (node (lf 1826971) (lf 16845553686) (lf 1826971) (lf 1826971)) (node (lf 3391773) (lf 130855843250256) (lf 3391773) (lf 3391773))) (node (node (lf 125906229436549) (lf 963864884028997648) (lf 125906229436549) (lf 125906229436549)) (node (lf 1613893) (lf 123156845674540) (lf 1613893) (lf 1613893)) (node (lf 7852564517) (lf 1071941932995690510) (lf 7852564517) (lf 7852564517)) (node (lf 3359055) (lf 6789194534027151147028) (lf 3359055) (lf 3359055))) (node (node (lf 8707655931444491223180) (lf 774706000279355420) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 121509793800333) (lf 131954281709620) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507057627309) (lf 1130537660042870852) (lf 132507057627309) (lf 132507057627309)) (node (lf 86865915133968) (lf 9003083065844430651448) (lf 86865915133968) (lf 86865915133968))))) (node (node (node (node (lf 1597575) (lf 15033982992) (lf 1597575) (lf 1597575)) (node (lf 131403519221927) (lf 963864884028997660) (lf 131403519221927) (lf 131403519221927)) (node (lf 44535523155985) (lf 131956429193268) (lf 44535523155985) (lf 44535523155985)) (node (lf 131407344877742) (lf 114358605185036) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 43433863667727) (lf 136350985904172) (lf 43433863667727) (lf 43433863667727)) (node (lf 6936804533563976614036) (lf 6641602572536254922782) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 122610110881991) (lf 123159530078280) (lf 122610110881991) (lf 122610110881991)) (node (lf 136905775325369) (lf 114360350015526) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1261056277933637652) (lf 16644595790) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 1466539) (lf 136355549265950) (lf 1466539) (lf 1466539)) (node (lf 6376054815) (lf 16846258284) (lf 6376054815) (lf 6376054815)) (node (lf 3326251) (lf 6125057699778824273932) (lf 3326251) (lf 3326251))) (node (node (lf 7046750245) (lf 963869282075574288) (lf 7046750245) (lf 7046750245)) (node (lf 98531217821732469624815622) (lf 819750794927980590) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7986798631) (lf 1130500274499485732) (lf 7986798631) (lf 7986798631)) (node (lf 3162467) (lf 6789149506826970382372) (lf 3162467) (lf 3162467)))) (node (node (node (lf 11074183301) (lf 13086818332) (lf 11074183301) (lf 11074183301)) (node (lf 26941189365777) (lf 918833285130780700) (lf 26941189365777) (lf 26941189365777)) (node (lf 5704933395) (lf 136351656247350) (lf 5704933395) (lf 5704933395)) (node (lf 1085497268139327664) (lf 118756785979406) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1225023080250851340) (lf 123157383241780) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 93696104730989123407855654) (lf 1008901984646184990) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076798001593970114710) (lf 1080981572004003916) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1711431637323710524) (lf 135251742343216) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 10551816850382935736334) (lf 12885131280) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12685058221) (lf 1116991675177533484) (lf 12685058221) (lf 12685058221)) (node (lf 876645) (lf 1130504670935449612) (lf 876645) (lf 876645)) (node (lf 3424565) (lf 6124994650483552600078) (lf 3424565) (lf 3424565))) (node (node (lf 15772000427) (lf 116561118134288) (lf 15772000427) (lf 15772000427)) (node (lf 57730333745221) (lf 1008918478394589230) (lf 57730333745221) (lf 57730333745221)) (node (lf 136905372803303) (lf 1130531060959739942) (lf 136905372803303) (lf 136905372803303)) (node (lf 3482023) (lf 8560081975002093977638) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1006739467) (lf 783715955963707422) (lf 1006739467) (lf 1006739467)) (node (lf 12282405043) (lf 117660629778460) (lf 12282405043) (lf 12282405043)) (node (lf 102762974708232082422267924) (lf 116561118134344) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 136905641205973) (lf 130851816718356) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 5704687637) (lf 112163071557699) (lf 5704687637) (lf 5704687637)) (node (lf 9076653869361651925142) (lf 7896026205547059920926) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778323) (lf 136355549708372) (lf 778323) (lf 778323)) (node (lf 3244303) (lf 134153572876356) (lf 3244303) (lf 3244303))) (node (node (lf 319523) (lf 954849988058529808) (lf 319523) (lf 319523)) (node (lf 12953559225) (lf 954857684640268332) (lf 12953559225) (lf 12953559225)) (node (lf 1925315) (lf 1130494775464869902) (lf 1925315) (lf 1925315)) (node (lf 3293509) (lf 7674728318260832927758) (lf 3293509) (lf 3293509))) (node (node (lf 97318390292645) (lf 15033024528) (lf 97318390292645) (lf 97318390292645)) (node (lf 100344237589254090412032012) (lf 136354475655214) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1941613) (lf 1130511270958104632) (lf 1941613) (lf 1941613)) (node (lf 3506557) (lf 8707755012281399296048) (lf 3506557) (lf 3506557)))) (node (node (node (lf 81000834017446539126980612) (lf 123158389833758) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 93091568025198314593337364) (lf 136353132675100) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9003002017000365523092) (lf 131955623985236) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 136905775440087) (lf 91270471270436) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 100615985488007) (lf 112155286896707) (lf 100615985488007) (lf 100615985488007)) (node (lf 136352328261812) (lf 7822338308443889827870) (lf 136352328261812) (lf 136352328261812)) (node (lf 2056395) (lf 16845684774) (lf 2056395) (lf 2056395)) (node (lf 3522845) (lf 129756868477016) (lf 3522845) (lf 3522845))) (node (node (lf 1026919682161262724) (lf 810743593928343568) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 97926681115943860034904130) (lf 1080980470344876076) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15638241477) (lf 747682760227078164) (lf 15638241477) (lf 15638241477)) (node (lf 3178833) (lf 9002947938064399990804) (lf 3178833) (lf 3178833))) (node (node (lf 1433647) (lf 86866250678300) (lf 1433647) (lf 1433647)) (node (lf 8707800064226900869260) (lf 123157382496308) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8855504637150434525356) (lf 1130531064315183192) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 95668450738192) (lf 7969930296323065118788) (lf 95668450738192) (lf 95668450738192))))) (node (node (node (node (lf 1335443) (lf 89620801110044) (lf 1335443) (lf 1335443)) (node (lf 131403384971431) (lf 810743593928343580) (lf 131403384971431) (lf 131403384971431)) (node (lf 12396576851988690042896) (lf 918839889314283574) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 132507192074449) (lf 130851279847436) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 96217938911367) (lf 105564794544174) (lf 96217938911367) (lf 96217938911367)) (node (lf 9002857884217955877012) (lf 774706002561171486) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804250415255) (lf 131955757334600) (lf 135804250415255) (lf 135804250415255)) (node (lf 136904835801273) (lf 130853024677926) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 253979) (lf 16107962531) (lf 253979) (lf 253979)) (node (lf 2056363) (lf 783720898397323308) (lf 2056363) (lf 2056363)) (node (lf 15101321431) (lf 16846323828) (lf 15101321431) (lf 15101321431)) (node (lf 3506477) (lf 7969732107153134878732) (lf 3506477) (lf 3506477))) (node (node (lf 3825606693) (lf 105565330522128) (lf 3825606693) (lf 3825606693)) (node (lf 117661100425350) (lf 918839888777412654) (lf 117661100425350) (lf 117661100425350)) (node (lf 15638257863) (lf 1062939682415673380) (lf 15638257863) (lf 15638257863)) (node (lf 3342691) (lf 7969786163542802956324) (lf 3342691) (lf 3342691)))) (node (node (node (lf 4764852231) (lf 5235040284) (lf 4764852231) (lf 4764852231)) (node (lf 106114751783085) (lf 131953475354652) (lf 106114751783085) (lf 106114751783085)) (node (lf 16309215443) (lf 1008918478931460150) (lf 16309215443) (lf 16309215443)) (node (lf 16443662515) (lf 134149948997646) (lf 16443662515) (lf 16443662515))) (node (node (lf 1543675923) (lf 105565331415094) (lf 1543675923) (lf 1543675923)) (node (lf 101717107957927) (lf 810734799177547806) (lf 101717107957927) (lf 101717107957927)) (node (lf 5973401673) (lf 136355549642828) (lf 5973401673) (lf 5973401673)) (node (lf 3187075) (lf 118759604551736) (lf 3187075) (lf 3187075))) (node (node (lf 86441664369572064459407374) (lf 116553869918224) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 516151) (lf 1008906383632285740) (lf 516151) (lf 516151)) (node (lf 942147) (lf 1130517865075179532) (lf 942147) (lf 942147)) (node (lf 3506487) (lf 8781388847497343172622) (lf 3506487) (lf 3506487))) (node (node (lf 1417261) (lf 16644571152) (lf 1417261) (lf 1417261)) (node (lf 1663051) (lf 963865983540903982) (lf 1663051) (lf 1663051)) (node (lf 131957033582820) (lf 1130534359494672422) (lf 131957033582820) (lf 131957033582820)) (node (lf 3162487) (lf 8707691956389057855526) (lf 3162487) (lf 3162487)))) (node (node (node (lf 13624270987) (lf 105563720015902) (lf 13624270987) (lf 13624270987)) (node (lf 16308953267) (lf 112155286896668) (lf 16308953267) (lf 16308953267)) (node (lf 134704470319301) (lf 16644571208) (lf 134704470319301) (lf 134704470319301)) (node (lf 1117027414004498644) (lf 91269531746326) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 98966046916740) (lf 13087801422) (lf 98966046916740) (lf 98966046916740)) (node (lf 1515577) (lf 105563720056862) (lf 1515577) (lf 1515577)) (node (lf 1827037) (lf 16644964576) (lf 1827037) (lf 1827037)) (node (lf 3408145) (lf 127556637229126) (lf 3408145) (lf 3408145))) (node (node (lf 1400995) (lf 783720896249823248) (lf 1400995) (lf 1400995)) (node (lf 565315) (lf 136350985158700) (lf 565315) (lf 565315)) (node (lf 1876069) (lf 882790748645785614) (lf 1876069) (lf 1876069)) (node (lf 3293511) (lf 8781623034677966864398) (lf 3293511) (lf 3293511))) (node (node (lf 103915728511141) (lf 131955623100432) (lf 103915728511141) (lf 103915728511141)) (node (lf 130305886871749) (lf 1008906384169156660) (lf 130305886871749) (lf 130305886871749)) (node (lf 7315693613) (lf 1098979471933243419) (lf 7315693613) (lf 7315693613)) (node (lf 3408255) (lf 8781623053369664536624) (lf 3408255) (lf 3408255)))) (node (node (node (lf 112159649513604) (lf 783720904101576748) (lf 112159649513604) (lf 112159649513604)) (node (lf 134702591025331) (lf 16106766364) (lf 134702591025331) (lf 134702591025331)) (node (lf 48934106488855) (lf 136353804714070) (lf 48934106488855) (lf 48934106488855)) (node (lf 135805189939383) (lf 108862657576996) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 819742003734659206) (lf 116561319460936) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 417835) (lf 954849988058923038) (lf 417835) (lf 417835)) (node (lf 6241820749) (lf 16845832248) (lf 6241820749) (lf 6241820749)) (node (lf 3473695) (lf 129757942218856) (lf 3473695) (lf 3473695))) (node (node (lf 6912663591) (lf 918829986595848208) (lf 6912663591) (lf 6912663591)) (node (lf 125908377247941) (lf 1117010366875484204) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906676901) (lf 1130522263658627092) (lf 15906676901) (lf 15906676901)) (node (lf 3391829) (lf 6789149499130388987926) (lf 3391829) (lf 3391829))) (node (node (lf 61026184060967) (lf 963857187447488540) (lf 61026184060967) (lf 61026184060967)) (node (lf 61028331806791) (lf 7896125296833490157620) (lf 61028331806791) (lf 61028331806791)) (node (lf 1957999) (lf 1130534363923857512) (lf 1957999) (lf 1957999)) (node (lf 12886237200) (lf 8707836088069808390212) (lf 12886237200) (lf 12886237200)))))) (node (node (node (node (node (lf 1138821) (lf 5234778128) (lf 8781623065464292442182) (lf 1138821)) (node (lf 91276186993368266130636814) (lf 810742494416699420) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 100949364644900102929465414) (lf 131953475567668) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132507192090799) (lf 82472767504396) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1171471) (lf 918828892922937388) (lf 1171471) (lf 1171471)) (node (lf 103916265447573) (lf 123159664312348) (lf 103916265447573) (lf 103916265447573)) (node (lf 103367511432038939215151126) (lf 954875276826345544) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1117028512710705334) (lf 130852890460196) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 7896026205551422750854) (lf 136353132675139) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1548459) (lf 1008922875367424030) (lf 1548459) (lf 1548459)) (node (lf 761885) (lf 13959913552) (lf 761885) (lf 761885)) (node (lf 3309861) (lf 134156257230956) (lf 3309861) (lf 3309861))) (node (node (lf 819750800901554310) (lf 136351119163408) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1026937276495052932) (lf 7527082325669036064814) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1892455) (lf 1130504671606538262) (lf 1892455) (lf 1892455)) (node (lf 3490135) (lf 9076590800270807924758) (lf 3490135) (lf 3490135)))) (node (node (node (lf 4630618117) (lf 95668450738204) (lf 4630618117) (lf 4630618117)) (node (lf 8781505959783715651750) (lf 95662746484764) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 15034097868) (lf 131954281726006) (lf 15034097868) (lf 15034097868)) (node (lf 132507057660081) (lf 90169483231246) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 95668115988614) (lf 131953073610798) (lf 95668115988614) (lf 95668115988614)) (node (lf 65424767508519) (lf 6715398556030482104350) (lf 65424767508519) (lf 65424767508519)) (node (lf 122609976533143) (lf 123158993158220) (lf 122609976533143) (lf 122609976533143)) (node (lf 1121531562716496056) (lf 108863462883376) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 10478020865789331144716) (lf 16644833475) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4094074909) (lf 864790096044785708) (lf 4094074909) (lf 4094074909)) (node (lf 15101321425) (lf 1130484879725854732) (lf 15101321425) (lf 15101321425)) (node (lf 3506479) (lf 8707655913298387664908) (lf 3506479) (lf 3506479))) (node (node (lf 1333122668064800806) (lf 963870381587218448) (lf 1333122668064800806) (lf 1333122668064800806)) (node (lf 48933166964805) (lf 131954281660462) (lf 48933166964805) (lf 48933166964805)) (node (lf 16577781959) (lf 792724804284579878) (lf 16577781959) (lf 16577781959)) (node (lf 3244397) (lf 9076626836764408348708) (lf 3244397) (lf 3244397)))) (node (node (node (lf 11208351879) (lf 15032934428) (lf 11208351879) (lf 11208351879)) (node (lf 131953275027628) (lf 100060793061404) (lf 131953275027628) (lf 131953275027628)) (node (lf 48933972369477) (lf 1008922876978036790) (lf 48933972369477) (lf 48933972369477)) (node (lf 2007157) (lf 101165002326036) (lf 2007157) (lf 2007157))) (node (node (lf 14161207443) (lf 123158390030390) (lf 14161207443) (lf 14161207443)) (node (lf 100617327796375) (lf 1008905283181117470) (lf 100617327796375) (lf 100617327796375)) (node (lf 136904298930389) (lf 131955757334606) (lf 136904298930389) (lf 136904298930389)) (node (lf 3449251) (lf 135252279214136) (lf 3449251) (lf 3449251))) (node (node (lf 8191210140077751713934) (lf 774706000279355408) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953575599) (lf 105564659630124) (lf 12953575599) (lf 12953575599)) (node (lf 1876163) (lf 1062934733606715404) (lf 1876163) (lf 1876163)) (node (lf 3506491) (lf 8781397854696597929998) (lf 3506491) (lf 3506491))) (node (node (lf 59926403915789) (lf 112155421147152) (lf 59926403915789) (lf 59926403915789)) (node (lf 1679437) (lf 1008922876441165870) (lf 1679437) (lf 1679437)) (node (lf 7449976939) (lf 1130522265537675312) (lf 7449976939) (lf 7449976939)) (node (lf 3187075) (lf 8781623047872106397734) (lf 3187075) (lf 3187075)))) (node (node (node (lf 42332338626565) (lf 86866653634590) (lf 42332338626565) (lf 42332338626565)) (node (lf 31339638464533) (lf 16106717212) (lf 31339638464533) (lf 31339638464533)) (node (lf 134705007206597) (lf 136353133625420) (lf 134705007206597) (lf 134705007206597)) (node (lf 2023543) (lf 114359276273686) (lf 2023543) (lf 2023543))) (node (node (lf 1237015) (lf 15033958563) (lf 1237015) (lf 1237015)) (node (lf 106115288719541) (lf 86866653675550) (lf 106115288719541) (lf 106115288719541)) (node (lf 1827027) (lf 10403086356) (lf 1827027) (lf 1827027)) (node (lf 3408153) (lf 118761215164496) (lf 3408153) (lf 3408153))) (node (node (lf 88255274414894044026257412) (lf 918828887084204048) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1630403) (lf 1117004869317263404) (lf 1630403) (lf 1630403)) (node (lf 7315693637) (lf 1130531059349127182) (lf 7315693637) (lf 7315693637)) (node (lf 3457357) (lf 6789140490831622602772) (lf 3457357) (lf 3457357))) (node (node (lf 130303739076749) (lf 16107962384) (lf 130303739076749) (lf 130303739076749)) (node (lf 121510062301325) (lf 954868686199095348) (lf 121510062301325) (lf 121510062301325)) (node (lf 130307900154029) (lf 1130522266879852612) (lf 130307900154029) (lf 130307900154029)) (node (lf 4496523280) (lf 8560226100085774745656) (lf 4496523280) (lf 4496523280))))) (node (node (node (node (lf 1138823) (lf 117653516083216) (lf 9003074071839315427408) (lf 1138823)) (node (lf 97318524510375) (lf 918828887084204060) (lf 97318524510375) (lf 97318524510375)) (node (lf 100949364644900102929432590) (lf 1117009267900710964) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1080995317913796782) (lf 101164465455116) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 25840603766799) (lf 123156846370860) (lf 25840603766799) (lf 25840603766799)) (node (lf 134702591025301) (lf 16644833308) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311441748167) (lf 15033024584) (lf 119311441748167) (lf 119311441748167)) (node (lf 136905775554745) (lf 101166210285606) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 5973155861) (lf 117660831105102) (lf 5973155861) (lf 5973155861)) (node (lf 1564843) (lf 1117010365935960094) (lf 1564843) (lf 1564843)) (node (lf 1826911) (lf 15570526312) (lf 1826911) (lf 1826911)) (node (lf 3375401) (lf 6493920523659648335884) (lf 3375401) (lf 3375401))) (node (node (lf 8486322024707295297670) (lf 918833285130780688) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 56630687899719) (lf 864791195690647598) (lf 56630687899719) (lf 56630687899719)) (node (lf 7047274535) (lf 747687708499165220) (lf 7047274535) (lf 7047274535)) (node (lf 3539291) (lf 9076626829067826954262) (lf 3539291) (lf 3539291)))) (node (node (node (lf 10000375941) (lf 12885450780) (lf 10000375941) (lf 10000375941)) (node (lf 8781505959233624260750) (lf 136351119163420) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1728595) (lf 963870381587365942) (lf 1728595) (lf 1728595)) (node (lf 8892402629997261095088) (lf 107761669537806) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 44533509398543) (lf 98966985883700) (lf 44533509398543) (lf 44533509398543)) (node (lf 65424633258007) (lf 783713201815928862) (lf 65424633258007) (lf 65424633258007)) (node (lf 9076798002144061571222) (lf 1080980472492359756) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 958573) (lf 129754184122416) (lf 958573) (lf 958573))) (node (node (lf 85837127663780156267462668) (lf 95660598853648) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 499741) (lf 7896017206044386557996) (lf 499741) (lf 499741)) (node (lf 15101272273) (lf 1130494775330652172) (lf 15101272273) (lf 15101272273)) (node (lf 3309873) (lf 7969930265536739541004) (lf 3309873) (lf 3309873))) (node (node (lf 90068884478223274941366282) (lf 12885491728) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57730333745223) (lf 131953072865326) (lf 57730333745223) (lf 57730333745223)) (node (lf 1908841) (lf 1130504672680280102) (lf 1908841) (lf 1908841)) (node (lf 3285391) (lf 6789194543922755797030) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13356032135) (lf 16643547164) (lf 13356032135) (lf 13356032135)) (node (lf 3691421747) (lf 112163071557660) (lf 3691421747) (lf 3691421747)) (node (lf 64327135043605) (lf 136354475720758) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905641320661) (lf 118757188632596) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1946329107) (lf 12885491779) (lf 1946329107) (lf 1946329107)) (node (lf 135801968320663) (lf 819741998432305182) (lf 135801968320663) (lf 135801968320663)) (node (lf 778333) (lf 16644964430) (lf 778333) (lf 778333)) (node (lf 3178765) (lf 127556503011396) (lf 3178765) (lf 3178765))) (node (node (lf 15033958558) (lf 86866250678288) (lf 15033958558) (lf 15033958558)) (node (lf 12819226783) (lf 131954281644076) (lf 12819226783) (lf 12819226783)) (node (lf 1892547) (lf 1107970729880502284) (lf 1892547) (lf 1892547)) (node (lf 3195205) (lf 7674674275065304383502) (lf 3195205) (lf 3195205))) (node (node (lf 90673421238059478307651596) (lf 136353132675088) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 59928820162573) (lf 1080981569990737966) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040943819) (lf 1130533260654116912) (lf 16040943819) (lf 16040943819)) (node (lf 3416479) (lf 8707691961886615994416) (lf 3416479) (lf 3416479)))) (node (node (node (lf 42334217805837) (lf 963859941058854942) (lf 42334217805837) (lf 42334217805837)) (node (lf 64324987297813) (lf 963882476215304220) (lf 64324987297813) (lf 64324987297813)) (node (lf 8117540287063797563540) (lf 16107700302) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 13798700558169410289718) (lf 130851950936086) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 47832447049751) (lf 16107700291) (lf 47832447049751) (lf 47832447049751)) (node (lf 105565532897460) (lf 131951999123486) (lf 105565532897460) (lf 105565532897460)) (node (lf 1728715) (lf 11007123492) (lf 1728715) (lf 1728715)) (node (lf 3440925) (lf 134154378182736) (lf 3440925) (lf 3440925))) (node (node (lf 810742502000967812) (lf 123156845395984) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 46734412161093) (lf 136350985207852) (lf 46734412161093) (lf 46734412161093)) (node (lf 6778560549) (lf 1130534357884059662) (lf 6778560549) (lf 6778560549)) (node (lf 3408207) (lf 7231952420594004721684) (lf 3408207) (lf 3408207))) (node (node (lf 8707709976289488486540) (lf 783713199668314140) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130305886822541) (lf 136352328220724) (lf 130305886822541) (lf 130305886822541)) (node (lf 130307497500845) (lf 1130517868967493702) (lf 130307497500845) (lf 130307497500845)) (node (lf 94568939094032) (lf 7674737355146901635140) (lf 94568939094032) (lf 94568939094032))))) (node (node (node (node (lf 1204363) (lf 16107462672) (lf 1204363) (lf 1204363)) (node (lf 105015240155279) (lf 123156845395996) (lf 105015240155279) (lf 105015240155279)) (node (lf 44535523123217) (lf 136354475704372) (lf 44535523123217) (lf 44535523123217)) (node (lf 132507192107241) (lf 118756651761676) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 81605370723237347941498886) (lf 136352529481772) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 9002857885867424759972) (lf 6715389548831227346974) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122610110881943) (lf 131955623100488) (lf 122610110881943) (lf 122610110881943)) (node (lf 136905641238745) (lf 118758396592166) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 153937533927446) (lf 963886874261880899) (lf 153937533927446) (lf 153937533927446)) (node (lf 1466523) (lf 6641611587432091074604) (lf 1466523) (lf 1466523)) (node (lf 778319) (lf 15973179502) (lf 778319) (lf 778319)) (node (lf 3391789) (lf 6493992581253686394892) (lf 3391789) (lf 3391789))) (node (node (lf 3825606695) (lf 123157382332432) (lf 3825606695) (lf 3825606695)) (node (lf 98531217821735768159698950) (lf 7896026214343152943150) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 6912794663) (lf 828752501791981604) (lf 6912794663) (lf 6912794663)) (node (lf 3195235) (lf 8560036937906308562980) (lf 3195235) (lf 3195235)))) (node (node (node (lf 13221666949) (lf 112161125400604) (lf 13221666949) (lf 13221666949)) (node (lf 3288719377) (lf 98961281417244) (lf 3288719377) (lf 3288719377)) (node (lf 14430150867) (lf 918834384776822838) (lf 14430150867) (lf 14430150867)) (node (lf 7986913395) (lf 127552879132686) (lf 7986913395) (lf 7986913395))) (node (node (lf 10035389090457605750796) (lf 123157382455348) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 93696104730989123407855638) (lf 1080959578684112926) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1777753) (lf 1117010369022967884) (lf 1777753) (lf 1777753)) (node (lf 974959) (lf 107764488110136) (lf 974959) (lf 974959))) (node (node (lf 10551960965571011592206) (lf 4832067600) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1564735) (lf 864791195556429868) (lf 1564735) (lf 1564735)) (node (lf 876647) (lf 882790748511567884) (lf 876647) (lf 876647)) (node (lf 3359031) (lf 6493929531958414721038) (lf 3359031) (lf 3359031))) (node (node (lf 11745452171) (lf 117660629778448) (lf 11745452171) (lf 11745452171)) (node (lf 57730333810761) (lf 1080976072432517166) (lf 57730333810761) (lf 57730333810761)) (node (lf 136905372803301) (lf 1062940781927301158) (lf 136905372803301) (lf 136905372803301)) (node (lf 3178869) (lf 9002803832771928522790) (lf 3178869) (lf 3178869)))) (node (node (node (lf 9597722763) (lf 810737553727979550) (lf 9597722763) (lf 9597722763)) (node (lf 12148170899) (lf 15033958428) (lf 12148170899) (lf 12148170899)) (node (lf 102762974726246480931749908) (lf 117660629778504) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 136905641205941) (lf 134150351650836) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 46732801187861) (lf 112163273834572) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076626847213796245654) (lf 1008906382692761630) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 778315) (lf 131956429471830) (lf 778315) (lf 778315)) (node (lf 3293455) (lf 135253084520516) (lf 3293455) (lf 3293455))) (node (node (lf 352291) (lf 963857187447488528) (lf 352291) (lf 352291)) (node (lf 12953559217) (lf 963864884029227052) (lf 12953559217) (lf 12953559217)) (node (lf 1925283) (lf 792718756098211854) (lf 1925283) (lf 1925283)) (node (lf 3162439) (lf 7969885230639977381902) (lf 3162439) (lf 3162439))) (node (node (lf 97318390292621) (lf 16643637264) (lf 97318390292621) (lf 97318390292621)) (node (lf 100344827939109294114947084) (lf 136355549397038) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7315742797) (lf 972878684984377400) (lf 7315742797) (lf 7315742797)) (node (lf 3539325) (lf 8560226095687728234544) (lf 3539325) (lf 3539325)))) (node (node (node (lf 112711552835723) (lf 131951999082526) (lf 112711552835723) (lf 112711552835723)) (node (lf 93091568025198314593222676) (lf 116553870327836) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 9003002018649834291348) (lf 136353670496340) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 136905775440055) (lf 96768029491236) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 118208171532423) (lf 112163272884296) (lf 118208171532423) (lf 118208171532423)) (node (lf 516157) (lf 7896125284738862252062) (lf 516157) (lf 516157)) (node (lf 1663131) (lf 11812429872) (lf 1663131) (lf 1663131)) (node (lf 3359007) (lf 130856380121176) (lf 3359007) (lf 3359007))) (node (node (lf 8412526040113556504708) (lf 819750793317302288) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926681079912863791333380) (lf 1117009267363840044) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638241445) (lf 828747553519894548) (lf 15638241445) (lf 15638241445)) (node (lf 3211601) (lf 9002983966861419020308) (lf 3211601) (lf 3211601))) (node (node (lf 26941189349415) (lf 918821190502694940) (lf 26941189349415) (lf 26941189349415)) (node (lf 8707854109071898132620) (lf 131953475518516) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1080994218401956012) (lf 1130533263338471512) (lf 1080994218401956012) (lf 1080994218401956012)) (node (lf 98966985670672) (lf 8560226106682844512324) (lf 98966985670672) (lf 98966985670672))))) (node (node (node (node (lf 1597587) (lf 86865915133980) (lf 1597587) (lf 1597587)) (node (lf 131404458746023) (lf 819750793317302300) (lf 131404458746023) (lf 131404458746023)) (node (lf 1513254010252525584) (lf 105565330718774) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 132507192074417) (lf 134149814779916) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 783713206178758790) (lf 918841538044854318) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 9002857885867424645268) (lf 7822194193255813709854) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804116164807) (lf 16107962440) (lf 135804116164807) (lf 135804116164807)) (node (lf 1121531563521933528) (lf 134151559610406) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 221203) (lf 16107962563) (lf 221203) (lf 221203)) (node (lf 2056347) (lf 7822203208151649861676) (lf 2056347) (lf 2056347)) (node (lf 15101321375) (lf 16510050422) (lf 15101321375) (lf 15101321375)) (node (lf 3359023) (lf 6494001588452941152268) (lf 3359023) (lf 3359023))) (node (node (lf 7046832165) (lf 100060390408208) (lf 7046832165) (lf 7046832165)) (node (lf 126457193447558) (lf 105564793847854) (lf 126457193447558) (lf 126457193447558)) (node (lf 15638257831) (lf 1130533259848810532) (lf 15638257831) (lf 15638257831)) (node (lf 3178857) (lf 8560081973902582349860) (lf 3178857) (lf 3178857)))) (node (node (node (lf 2617434119) (lf 116559171977244) (lf 2617434119) (lf 2617434119)) (node (lf 132503030849709) (lf 136351521865756) (lf 132503030849709) (lf 132503030849709)) (node (lf 14430134419) (lf 1080976072969388086) (lf 14430134419) (lf 14430134419)) (node (lf 16577880275) (lf 82473304375316) (lf 16577880275) (lf 16577880275))) (node (node (lf 10134659219) (lf 100066497462326) (lf 10134659219) (lf 10134659219)) (node (lf 105015777091751) (lf 7527082316872943042590) (lf 105015777091751) (lf 105015777091751)) (node (lf 5973385289) (lf 123159530078286) (lf 5973385289) (lf 5973385289)) (node (lf 3195139) (lf 127555697705016) (lf 3195139) (lf 3195139))) (node (node (lf 10671546511) (lf 117653515763728) (lf 10671546511) (lf 10671546511)) (node (lf 4228243487) (lf 1080963977670213676) (lf 4228243487) (lf 4228243487)) (node (lf 106994141370981130044981282) (lf 972862741059141644) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3359035) (lf 6494001589552452780046) (lf 3359035) (lf 3359035))) (node (node (lf 26941055131685) (lf 112155286896656) (lf 26941055131685) (lf 26941055131685)) (node (lf 5302231115) (lf 123156979892270) (lf 5302231115) (lf 5302231115)) (node (lf 136355080093924) (lf 1130538757541249062) (lf 136355080093924) (lf 136355080093924)) (node (lf 3211639) (lf 8781478932684030279718) (lf 3211639) (lf 3211639)))) (node (node (node (lf 7453250302387237781643) (lf 86866250981406) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16308920467) (lf 5235081244) (lf 16308920467) (lf 16308920467)) (node (lf 117112149942421) (lf 112163071574092) (lf 117112149942421) (lf 117112149942421)) (node (lf 1117027414004498612) (lf 96767089967126) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 116558232961156) (lf 116561118781524) (lf 116558232961156) (lf 116558232961156)) (node (lf 3825655861) (lf 105563720106014) (lf 3825655861) (lf 3825655861)) (node (lf 1810643) (lf 10403020812) (lf 1810643) (lf 1810643)) (node (lf 3457297) (lf 129755660517446) (lf 3457297) (lf 3457297))) (node (node (lf 1466531) (lf 810742494416699408) (lf 1466531) (lf 1466531)) (node (lf 581699) (lf 918828887218683948) (lf 581699) (lf 581699)) (node (lf 7315726437) (lf 891797947900542990) (lf 7315726437) (lf 7315726437)) (node (lf 3342663) (lf 8707908115977032499214) (lf 3342663) (lf 3342663))) (node (node (lf 97318390243469) (lf 136353669611536) (lf 97318390243469) (lf 97318390243469)) (node (lf 112713566560397) (lf 1080963978207084596) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315497005) (lf 1098979474550980664) (lf 7315497005) (lf 7315497005)) (node (lf 3441023) (lf 7674737348549831868472) (lf 3441023) (lf 3441023)))) (node (node (node (lf 918828891447050372) (lf 878297596391964716) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 99517816152213) (lf 16643637276) (lf 99517816152213) (lf 99517816152213)) (node (lf 65426915254295) (lf 16107962560) (lf 65426915254295) (lf 65426915254295)) (node (lf 1117028513516142806) (lf 114360215797796) (lf 1117028513516142806) (lf 1117028513516142806))) (node (node (lf 963857191810515078) (lf 117653516124227) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 417819) (lf 963857187447881758) (lf 417819) (lf 417819)) (node (lf 761941) (lf 13154607172) (lf 761941) (lf 761941)) (node (lf 3490079) (lf 130857453863016) (lf 3490079) (lf 3490079))) (node (node (lf 88859811120685952352403462) (lf 95662746484752) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 117111747289221) (lf 131956429127724) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443547845) (lf 1130531059751780372) (lf 16443547845) (lf 16443547845)) (node (lf 3424597) (lf 8781397859094644441110) (lf 3424597) (lf 3424597))) (node (node (lf 61026184060943) (lf 123155905757212) (lf 61026184060943) (lf 61026184060943)) (node (lf 44535523106831) (lf 1008918478797242420) (lf 44535523106831) (lf 44535523106831)) (node (lf 7449960527) (lf 1130537662458789992) (lf 7449960527) (lf 7449960527)) (node (lf 12885450768) (lf 7969930297422576746566) (lf 12885450768) (lf 12885450768)))))))
set_option maxRecDepth 524288 in
private def p31918 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13c82b507d86ca41f28a9c3e5070914d621b84aa83e714d430241ed83da0c1c0f951518b4e41ca86bc02b21ad453e06e914d802e01ea8a5c5a320e5441e2bd9106a2930924394824a8f2b0d2c3ca5147818a040a379c6f306021e4c3a3470d8e921c328a2c34f029d450e1e183f6a2830af4190506382b60b3c83147598d7e1d62342c68d0d0944fe0ad82c30b5206220c6c15b031916e62d385b88efb1f3c3be50d786ba158c86b513d86be44f2863c63b09f2031c221446988d2431a1bcc35d06f1063e025815b059e063a89dc15b227544f623e83948f0f056c1618786a2770b043c3418d8b52063289cc04f20b1440e2529102a26f1c3429f87490f39443e026910ea26b143423851338ad6113c3265131838a159c1e89110a25f15d4877512d827e03fa877c46321dd1cfe3ed873f060144ae1ac824aa253167408251278a9616ea892c3350539448e2a285bea24318e433f511f8ae2172c30b85f4a23b164420283928e17056c3c344778e16025a239c47309be11da88dc67909610e1e1b28386a233025c36a875aa22f13bc27484aaa22b0c5411251138ae616fa883c3650066441a888c5c70bc1443e2ce83a0a21b04fc050510b84264232884c54f0aa20082883c3ef070944161f683df09f1440e24f84f8a20300bc03e50ff8b3a16f23cbc7c90f2e14fa3dec7c70f7943f62ce90fb8aea16fa3d8c75d0c0a1e443d850f98aea43ba87bc5cb0be90636161818ca1eb18e434050ef86ca43ba879c6e10df143c60dc8320a1df00dc1c350ed8b3e119a875c15b031943a61b28575070d439e0178084a1cb0d7c2c9847b0729438e002801108c6037a870c28f01c5437e27483f0a1bb168434484978aa61852249c497092613e2259c35d0ad611241bc44b18962139c2595065809e419286dc437095d436631c857f0ab5435e22583788c270d9430950d5805e42ea869c35902950b662c9848307290b5e16b830d05b143462b986990b7d1c2e38586d58f821b52867c009000a03f21cfc00501fd0e6e1b3839a853f01241cf429b853e0c1414d4787809e1e1a2dcc499073504162ba85b88203041400881008ccb0564018816e8cc302fc06e45fb8cca151433045f78bf6150c2fb50cd8fa61c6e3da871aa19706b410550c98b0605da863c45f09f118362e5860ca18b015c03d50c386960b42860c0bf01fd1a1e02b809e80ff015c03f46838d061534343418f8b52063a84cc347213142fe05181b300ae07c285ec2b70fbe1cee3e2873aa177015c03e50b9824a01f285bc4390c8942d602b80a084f709ec06e50b382ba06cc01050b18b2e0e4e1af8392a15f0d7c02183948f771ebc3dd50ad84aa0c82855c03701bd42a60ad85a50ab5429e063849308851cb63e0872ca14b1d5c3ba508b8022422a851c3ad1a0937860d882249b0337841338d808eff1f143bf50a18ab61aac31f84f886ef0d741bb47578f8e1d5a31dc6ab0c75427e1ae856307660dda31dc63b09f1021605f80de810302040038084a13b047419d80e90271426e08e833f012a04ea84cc1b1047a08aa84bc515023a03ac09b8487890e039636386fa81c3038400480e4a12b00dc1c146c1887e007c00884af095a169c1cf46bf80061b0435f50938b9e0f121d1c04d07451ba63e286e887470d9c25485a7074542462ba8380a11f15dc2de446782b6119a1d0c3670741119e160818c88bb117423384f8a11b056c2cf818aa117005c050508984ba0c82843c50d07ed421612a82d2a10704fc04f801701fd29d65b38a7500da286a1cec367073942061b281590072008283fc43709f11eb63e387ac9adb35bc6b684f8a0fb160c01c83848eab1e443aa507b827e03f400b809ea0f318a412446858c721a121cec49b073940962ce90728743126c1d04211827e409202fc12500bd083e108820f064141de02e80a0a0eb0d9c1ce507386ce0e7a838c5a320df16ac113506586ce4192836c34706b541ae20490698d921bf2812c0a1002e03f23b8d0250ee1419e2e5860aa0cb16ac1cf50638b520632830c0bf01f9417e0d8822aa0bb1434237505b86ce0e8a82cc3670b560e8a82bc15b0b56063a82ac33306b5414e3a886d38f821b4a3b6c7db0ed91e9e3e087a6a0a3052457c504f8c721972826c50b07e51d3e3e4874e8f0f16ac0c647838fb61e0a364c6c90ee11c5e3e787168f0b1e4c3c346c78d8e1e1239ec7870f261cf2825c333205d412639a87c50ddd411e3a787c90f41411609081250141410e2e585f2a0831684305503f8362089a81ec59b0b71170e2a086808b8317042a085c2a07715342a9860aa07315042a1860a8fab40643ea50378b421a0281ac2db20670c54117503182ba057c190502f836207ba376c3c309f102de36486df016d1b863e786ec8d971b2c37047338f9e1cca816c36906d613e2815c431090d40a603c816903e1409e13c87288f2b0954394c1b1066a0c82384c11b0a0e04aa309c57f070d18463e38708814f18442a58612814b029400780a68d9b1b3439446bd8d7a1e5429f50258f6a1f82811c20b20431f84392c7b50e491c7e3ed871ea03f10dc23847cd8f9e1f3237bc7db0ded40763f186ff8f261bfa3ecc7db0fb1406e18282d2a0331b2c3795017816e405637687cf0db92d9e80a8b6700d625ca80ac06900de273a809c3c107e140462e9831b09f1) (ReplayFast.packedGroup 6 0x10c425d8452a39f140c8e7922e8793154c331422d89b20f242284229845a0c3c114525188621d12223c4470e89493e04a924d8c06082a925c7670df9408e30190230d7149261a38226a48f16a40c452458c9609d2921c4df095d04f628d83430cda04f2920c047030d48fe03781cea0b30e8c82c82d2a47b1cd413951e18afa05ca366c20b0d9a103280ec32b23c2192c37a87d7245d04f607786b9203a04f291dd235041548e602581868e330c9412782df02c609c438c81d2a46f15f40b847398d761ce415952358dfe1c9a919c17b040d48c617e8272a45f177c28186b48e331cd438c522d877e0f5a915c1790cce0b5a914c1812185489e361878aa44b17ac2f2855aa4470e24255522186da11b290fc679095d487612a8298a43713a41fb52198af60e1a90bc4ef07ed48561df83d2a4271cec37d52118afe0e12907c5a503114836023822aa4171bd43c052098a32025409e520783d248162be8174a40710dc256520182f60ad28ffc30d053147f60668298a3f7011c0105069a0d210328fcc24f02f647de38a91f58e4a08228f9c5a70735120604a85190c0610343b787730d921d0c38087e1027a120435c51f18a3203bc1c5906b0279479e8f38406a3df034409551ed853a47ae18a81eaa3d30c3c0f551e78ee21ae266acca3097e33528f2c3470455478e127873e83a309940e851e1864a13f403780d7025d477e81c91dd8b3216f28edc59f03111b363668772a3b3473408851d787ae47563b386f08f0b1e143f151d38b0205c28e8c3c509f1473e3e9876707ad473637086e6a39711c423691c9806e1f228e3c03502dd47163648408a38715dc0b851c1809a41d28dfc6df0df946f68de8043008239728dece93007e39928ddc5750b7946e60608260a36f082c3928714a36b01248a5507b889e41ea8d9c5830f1d45c60239170a36318742de43ed80660fb41c251a58b0646928cfc035233d46be190863d8c7a09828d6c033070546ae05f828b01c546a601a82932309469e1468174a34b00e41c34495892a123c27c51a38aea1e3a235c03708d51e3e019878ea3431d9c3a3519f8aee46761458174a337013481251998782174a8cbc25505a946560249024a327167434e85bea323013c812518f851603728c6c5ab0315462e0ea8320a31303a44d151878b7e166431851858b0205d28c1c4dd095d46062a09072a2ff0cd4817517d8aee05ca210c3ff084145ee2cf857721d6062c0ba879502e545e62c18174a2ef0c3c0f751758b0605ca8b9c1df02e50fee1ac815087eb0fd427083faa2e308843da516f869a0b5289ec04122791a162d482cf0d091e3631b84b30cde1e343a9511d868a0d6a88cc03d223a07fc88c516d84aa0a528b5c5a9031545a60dc855aa2cf11fc33751658a9617c28b1d0470b65458632c846ca0a70ffc4e945678ace015401381c500ea414c1bb515f8b3215c430b85baa13f0f2c84f4759a13e1d6420e515d8a1614c28adc55f0b65454e098814aa29f0a3c23650d98e8a1baa86bc50908dd431e28583f0a14b036406547cf804e1f3a841c69d0b8141ee2b58378985f40d457580e9185d40d607680eb159d40461a681469f570c0c16d4fa38aea0e127cfc59b0d2616fa1cbc0eb072d3e5e02d807c9f2b139c29847c38f863e8c7ca81991f3114ce29983769f2713bc1f947598ef21d421c9c759072511ae235861280bf0f0c02f4f3d869640d279dc69708e91f6e2c68392884316341c990a508411f3e1e6909e8f9315ec1c247c786960b4a3e2c7c51e7610047d547c587fe0ff479e47c38f863e7c0cb8f968f87066c0d18f928f8308543dac5a5031511de02a820508ee05fa3d7c59d20b51e7681690c68f3700bc8a74799808a41ea3c9c0452105084602282108f231ab4808478f86ca454a3b4c36521b10b661af82d884f7030413d412b823604aa09ac11d026904ee08e813a82cf054c0b3412d823604b2097c11b025d049e08d81268253046c094437586ba0dd21bdc35d06f504f608e813c8273047409c4137823a04da0bfc15502fd0e561af8394872f0d7c1cb474b876a435a380c74b0e011bd63a586f48dc71d2c37147498f261da20d7c749035d1b163a486c48db31d2436c46c38f221b0a3aec7910eb91b5e3c886d68ecf1ed43b347638f6a1d8a389c7b50e251b7e3da86de8e6b1f1439a47118f8a1c423a1c7cf0e851aee3e786ba8ecb1f3c3b247458fb61d1239bc7db0e6d1e363d787c28ef31f043bc46d18f921b42001c7c7000514fe3ce853e8f171e6c29f47898f3214fa26dc78f09b51d1e3c684da8e8b1e2426d47438f16136a180c74706011d063a183008e2b1d1418046bb8e820c020d7c715035d000e35d80028d871b0c00146c58d8a000a8acc5530be5455e2d1839aa23b00f488e429f86ce0a7a864c159219142de35590b6a14f0dac85350b1808642c2849c3692125426e28c909aa12b0d9484a439d809a0e72848c3652121119e0258466874301341d051558b3e423a065c123019519163558644837705740dd418b82b6062a0c4c15b03110f161b483c482ef05640bb417582b205d20b8c15902e105ce0ac8172830f056c0c3438386ca0e0a2e9c6ad0ba509860af826088870dac221416f82b205ba0a3c121028d0e161b2838487030d941c050638096418a876c04b21d9442e023910aa0af)) (q (ReplayFast.packedGroup 6 0x155c2a58021107635a467981971b6649a467d4d699a96000c2b886230be6152c18d83111ad120ee18d8311107635a6822822b031520ee68b831b062233cc11381fd1076338c0558db31a3633fc27284f3006a339c23a844f13013576184831106b62e9a6a5c0030b9618646a5874b1a1d355e30c860c9a9716643054d47832e33ea3a5c0030636048c18481250e96352c6a38d57210207a46984d57a296354e68183a919fd351e3a58cf7024604946a38d519a0e0ecc67f4d4b9a96350c67b4d4b8e9633dc18d8123062204948408cff0752340c6a5822b033246346794d4f80de25726a5c31b0622049409080a920de0a7a698c57b1a611d2e3a58d0b0e06353c6a585af0c65353e6a58cf7208a345c18d831119c608ac0ff8bae9a9b015405584052231352e00185cb19be352c67f874b1a1633dc6a68d070c32066467985a50c1535362b187cf0e9e1e842d985870b16163468f8d030932416a6a5ccf7024604946a3474b99ee048c092874b19fe351e8408d43833e33ba69bc0370cc134c61f190f68e971d2c67b4d2d824600d406f474b8346158c66f8cfb004e067c0cc8cef19e634b43a584b319ce46a468d4d2d831a347c2c591629a531e842d94d238b9642a25a9c12309ca13cc06f914f01b9227e09180de912f15ec1f18384912715c42de488d8246049488448538a9617e2402c59f0b791fce31185bc800733dc0018d128f572594506806b16a5041630e84288007000c184831b03de1fcc4028cdf038a1eac42983d110a233fc01b888d078e13942799091020a11c2429c8050fe60c2418d81ef19be000c8a58d031a160714011889310a233fc01b8ce710a61c143698075208a338a03ac055015601d2449c4f709ca0db41d383f916a522360cf8d0e8f570714184831b03de13dc27684e507ee341c1e7853116c9000e184831b03de337c0e284f709ca000c1fb8d07079e1eaa444c3a51a05000e184831b03de337c0e284f709ca000c1b683d107f214bc5b240038fe6201466f81c50046214467f8153006e339c429914b1a060d7c444904519c6015405580029113049401e804119c64434675487f833a067c67d8d0f0c3a420a429c56902c207140b3819d1b66067c1378cfb0b4a343c8688d1a8007000c673470382421c0a3d5c0b112cd1c0e297814c80071c0c38280030da6033c03841058b320c24188861d020a1a641ad8b4e8acf0f442b347558f561d541bb485199fe00e4677480586360c444029045045520164028cef100a36cc0cf818b0b3e343a402cd1709ca13dc092812321020fe4184831b03de337c0e28cff07a22c6c3018b5e8fe70c2418d81ef10a21fcc184831b03de048c1888125100a224c44f888d10a6089c0ad802110fe49d46a5926f1a861adc3578d4f112e1a2c6a6487f913e20949398d4690a7227c092812110fe214c70081ff013e35a2429c87f024a04840548123024a22240ad802106ca214a44fc89f24da351a449c8050fe60c2418d81ef09ee048c18884e5024a0fe41b2802102b6089c41d888910fe227c4498d46913f07040e28d9c911322240ff81fb1b75222627b84ed09ca13cc6a981fd1ad920ee0928121015120163f98309063607bc27b81230622139409281211b9a34c46e88d931076071c1fc83650042056c1138da710fe08140548d568fe70c2418d81ef09ee048c27281250fe6373469888051b2620ec1fb83f906ca00840ad8da70aa215240ca91b11b9120ee6c981c70246049444683d11b860d940108549070920166988dcd06120c6c0f784f7024613940928159210200841fc8dc307a2222441d80691009224e6968d231a5207ec0e1887e90a3048c0928d368fe7224c184831b03de1fcc091812510a2070c0e28d2902b200840e281250246070c694908109ca13dc1fc8d2d06360c4482282251a4607ec2ef889e9a6f05cc0ac854700412146184831b03de1fcc4498d5109ca13dc1fc904510a122360918125110e2224010488b91160f3c1e58d36911734ec1e88de490a30c6c0918311024a0484112887f10a6008444588511aba221a429c121111a22244298d5d812a35741e88d229b6733bc0c88cf29aa30c2418d81ef024a048c1b280210a921fcc27b84e5070a0fdc6a885510a92067c0c891b11b65354609281232102363c822812502460d940109081062249746a881fb10fd224e184831b03de1fcc09181251b6e224c010815924e1224e184831b03de1fcc6db889324e306446ce48938a8e05ca3f9c4f702461394092815b00420d942a383f90fe6351c44981731b39224e0e092768fe7139427b836507f249c40e188890fe6224c0cf8d429127139427b836507f2070c44487f31a6e0f2c4498d3a8fe7070c412806b0fe5224e30e88928fe7070c3f952718a8e49c40e29277911249d6412927380d61fca937c309063607bc6988123024a49bc0ad8021033e151c938c1731a5149be69881991a5921fe091812510fe21f4010526d838634a2935c0eb026d0ab635c82ad041149a61468170a4cf01bc09652658c1241ca931c5e30bd2156a930c5210cf203e4257525f8d5a173c27c525d82ba056c112525b81e603dc0105259896212d421b84cca4af0d941b483f085f308e405d41d389de13a425741cd83a60be40e65255865601a409650f78c3243da929c3a51d7117362e683c4a45f) (ReplayFast.packedGroup 6 0x18942fa8697224d21466878cf3033633ea3acc4f70e06139448186d7007200c41f9800502c21f045ab80bd0046341c4288ce319be345c1e684011a1e35443ac4b5783c218942fb49038da2227c67d88070ebe343a44fccef19e6064c67d483b9076343a43fc1e10be521ee34b85c0907733cc0ca8cee900f068467741e78afa079c0b940978122025a3bbc10b1bad1d7e312857110091cbe349903c8beb18942b885f48e5b18942b890fe8e57037c14e46d783c2478236ac04520891b4e2c091a68da3048486946cf92be01bc4c746bf80660f9485c460d86360c24092807d010200c40f5456783d613dc2728125010201ec01983f0884b084c212453380960b040c344658a3604ea212c1250242011c05444218b66411c3e7439781de19b46c64393809e463211dcb67128902f66718cdf015a341a04bc4f709da13942798d631ada0ff46af4073875a1082038c12102950156090814c804b000c0028cf7004a338c023805506120c6c0388055000600946718049008e01142b88cf319ee0c6c188819719f6025c68b822703fa3e7c0394097802600542cc8d4a80ab000c0128ce319ee0154687407399d633cc68184ed06220c5c2798d1f05b612d424182b1172d0156023819919e5009667b8003004a340c0278cf300aa0664687405599ee000c0128d03009e013418d80bd19d6001418480730ae2015404b81e8817b351c6794097a326467c68580758216339a039ccf700060094681804f06360014184807183de01568be8db2804b33dc03881ff1a2e14cc685802519de21fc66f8cf719de0704184831b03d21d2c68383ff12d100960398cf700e207fc68b81f5241e000c0258ceb06be337c02a874b007608ec687858d072e339c05e802500ea341c1ff83ad100e0e4a03ac07319ee01c40ff8d1703ea483c11d8d0f0b4a14cc685838919be1d2c04b8cff1aa601d43af4397978a068c67d423b8006012c002801506360c248be86cf03dd025e67b8003000a0c6c184889703de45d443f8cee80e314cc685870300e101d667f86190c3a344c6878d530acd01c6001807300e206040258ceb0e96048468383ff2312254a038c74b0eee000c039804b19d6337c02a874b0076048403880970daa1d6c03a8d170b220e5c5574075800600ec3a58cdf00aa025c36b872f00e633dc2d2823b0c1a33dc66f831b061207bc68981c5163901c62998d0b000601cc1c4835f19be015467b874b00760c6c18484051a2e169403a8ce7084a186411d81ef1a261cac0e2887b00e1109666f8cf706360c2430681ef1a26071459140758a5e001444f90e308ca111467f8d1b004e15ac21287510da61cb411d860d1a2607141e880748477186411d81c51a25109667f837906f6354c1e38d0f0c3a1092039c5331a16021c67b874b06360c44679822503f620ea038c6d1004a1afc067807100e606f40e281c1078e344c677857d21ed20ee090814d0a5e1dde68383ff12fd14ce25b83890e96000c27684f30eee33cc0258ceb095a11f429990531a0d14ce001877719e6012c675847d096e13b42798389095a337c67b831b0612048429981f503fe345c41d81ef1a260714550809516d520ee2d28d568d9f172c2d28311062e15c46ae915f215219cc16a453380061ddc679804b19d612dc27684f3071212b441d853308fa337c67b874b06360c240f78d13038a25b2299c31b010e0c4411580030096337c67b80050a661b3c0e091e119dd1b3e6988cff074e33ac23e84b709da13cc1c484ad16ad14ce18d8087062208ac30c85cb0006012c675847d19be33dc01d8309037a07a42be85f1078e0f8c67f8027074e01d436786d30eae1d4429983949077000c0258ceb08fa12dc27684f3071212b43a589828eef12dc0438cf70e96000c002831b06221394279817903f608946d98199032e343c67d8577233e05d4673828d1a3611c422689808ebf18342b38d128e9733dc3a580ab19bd1d2e66f8cf7000600ec1848311024202c46838ce30092011c0228d0319e633ac2cb814b029a14bc1ad8d0b08fa1ddc3af870d046e1d2c0bf82b11a3d1dde679859706360c440908395075e0e9c0528d0f19fe089c2ba87758c3a47723a5ccf319ee000c002831b061236cc0cc8d0f0aee45f4349859b03de188c2dd460f9566024c57f441d833e39fa0f9c9bf126e01bc4b240039076341c0f983c719ee1d2c6b48d0f00060c6c0918309024a337c68180b1079a33fc84081e919de447c0e08da683e7000c67b874b107635a468784f7024613940928cdf1b3a33bc84083f319fe07cc2cc86170b960564681860f083a0ffc671822119e6240c6a58d46883b185c65441f39a060e9401380b1024a048468b83fd0b22353420e8ce30eee1dd4054874f0f5a07d40f983769b3b0c2418d816103d2337c67b81c1016235a46818d9d1b4f345c1fe89689b3b000c3a58d0f1b27172c2cc86170c1510761fe841c9ad31d2c8128d0e9abb056c6a5c571062e13cc2e5915f0ab61a643498644978b048c01a918e90771d2c6878d4b19ee000c18d83090ae2188c41d81e90b7a345c092812321020c6c188859f0b3a166c4468cf3044e00d40fe8bc5210635725e2cce71a3e340c67f84ed09ca13cc68584ab08de112c23d8bc49077000c41d862307c617da41dcd4b19be000c311857119ee048c09285f30aaa))) (q (q (ReplayFast.packedGroup 6 0x954169833525424a7c33b867324594b860a892e125c7090c5e951d9865e476438452e182a2090c96fd2d318994b7613f8320a5b738f43578e38a5b3090c62652d78126332a810c66d0c06145c95b90210d714b5630180931c754b4e0bd92d185c63a3a94bd18f0b3e4a5a6a1c16b1a854b3e6e186070c1236dc966c6ab23dd49e639b86e48e530d3c3944dc38bd6370a815c4bb2055083610682fd040e082404386b724f2051a106c2b3056a039c35b8147010e083295bc603256d4b2e33c80f905a94b2607482b6a58f12fc66952c58a364272961c005030d415e9239057030e012c25852c181264afe20b80b8a56f024c106522784aa4a7c3ca86ab256d19ae3359226a57b03b433682b8a577095c14b52b9a1e645ba95bc2550f2a0d2c3568dd0a56b199c2fe86b8a56717b40f652b188320be2957d0f307d54ab633382b4a557058414b41f1861e07c2954c5ed03d54a9e26f84ef07f14a960b0829aa3f7057c8fd52a381ce0b5290dc4dd24354a8635681b506414a7e19a816b0cae0a5a8b7c51b22dd4a765bf8dd7151902de05b86fc891b4a641c584d909194a6e5908dd714554a169428b3ca533105c1c58408a52f18b431985ed084d4a5619f813aa527048c12b8728a4cf027493352919e9249047d7528f812608d4946c0691bae4a2e37886df0165420e047833f21054a2638d86f0a50f17b431552859bae292a941ca4b07d630f2940ca2b07d62ed293fc169217549f67e786af1fa149ee025818aa37746ec37c527981ce0ae293bcd8d052949d61d1922920b549c614d8d8d08e5438e28185df21c549be2e9855a9a9710c46a5526d80c234c28b4c315060e0c6c8b4526b814208ba934c315060e0a5a933c09b004148ee12c8644a4630a5c14c803502e548b648e891f0ab54836281850714e147ee12b8020a3e3195c35051ef866a1ca481882590ab547ae84d833f2475477604380b2a3771b846eb51b19246249c93151a7836e00828c7c22722ea08aa8c6c3c1078606ea8b4d03122d20c828c5c03122f9310e621809317314626023818ca2eb011c875517384b20c828b7c08f0275453e0778134a2672f540478b12a25b0c8481881b50ab5443619a910c977f333420a8cba96032c045df809115692c060478093160144a619a82792315449e00b8102a04f06c419a8075204e07a288cc0910a3204ea886c1eb221309e419050f78126105405c50e380da434e20a922ca19306d48cc50838a2a04ea83dc093180941be1a68320a0a706d42e95047806245ca700c0ef0a2a04e26f2c4ef07e1375e28392549ba3156c3a4818305a5192632487969b9b07b40f881b104911d2633986770ab51c763a4871c9b9309548b74dc3866a08fc0b581b103d536ee03682f89b6f181c304855a89a70cec8f84073815e01ca116c4d3045936ce28a926a9b4f0c9c8f741af808a44b20abc157035d358e1958d629a630cbc6984d9d8b3a46ea5e2c02b20f51a1624e86848b7315dc0ba42d986ce16e2020c04105b11646202859103fe171c302428385062f126c6c03922e935b601c90c89ad348c40e44d638a0a499a6afd07d220e07a26aec4ff01a60cbc0954d578ce619dc9314d538a16108c29843eb8a0a0faa6a0c65908e134fe6a08d3f09f1121e24381389aa304ec8df80b89a9b145407581389a970efc27e84da9a8f089c115805723f5350e19a91eb052d34c6283812c9a2f17b40f74cf3949a01ac6284cef806e11a490c43eb80d604b2151c2a3040d0aee1ee83eb09f10ae615d82fb0571339e28c906b026d2f16060863c96cf166c34885be96af38a471581991c6d2d4e71481911c4d2b6e07580ed15b5082e11b8341041517d609181250be9240e002907290ff200c430809111f102a602280a88fe715c42ce87f2900f17b403e478d809241123acc04721691cbe06a80d3126117d60ac8031004115ae1f1907c80eb344c03a84b38966009467b8d0f03ce350a259c4b3004a079e01881e6896711342cf8cf719de067467d856b22be345c25986b71a3d15ae0ce8cfb0d26347c44986170ad512ce18d8311227e48340c6444d9b6633da03acd1300ea17d2212c04b01fd01d63af84251a1611346758075089a33ac67984251a1618942b884ed06220c5c2798753113e1cbc25782db1a3e0ac423f8c4a889b33cc22684b3113e1d4e01a86d68967109468586250ae2048c27684f302421cbc8cf8d1f19de165425982a10ea633fc5a98759005a001407f8479095616742dd86990f1a346a3a9c2a10ae21cbc68f8595233e33bc6858123006e1d4c06f80dd1a361114131856d0c6e19343db87bd05d219bc894847b1a0512ce27684f302424184080804d095511362128d0b0c4a0c24272831709e6339c25985c5113e33bc3a9829d1a3611c4226826f18191d4e34c85c08b8b00e436b44b399ce1094685862519fe12cc2e2810f19f517162b8872f0d32347c8af856b8d6e345a259c759084a342c673802b06ba33cc0aa86250ae2346c2b584b30e9a1d4c3dd88070e5e347c2ca863722661af413785c510fe33ba403c309062e227c14c81e123851d662128d0b074e1cb468145f59a261b442fa870399f6201c68745f5884a1b5c01a8cfb19ce043c685442589ee0c2427283170e061b44481857d0dae078401a8031007205c41f982990bea214421287588beb) (ReplayFast.packedGroup 6 0x2de419787090682144c37587d90d72180c5b64bb5866206a40a6834906b608c4105870f82360cbc3878069035a375c37586f10e3607240b08297049a1cfc19c92fa8e1f022459e82e302f62ed419786eb0e1e1c240d280cd25492ed619c871f256e2db20d4c1a917a9127601990c483532f4c044929b0dde1ba437886df164201a445288a30662082c5da830d062a096412a835b173208c40a682f905c64a2c2088087093a033414d81610351127608c91d9096e039c35481470b6e13a493741a9a5361bc43899309035217542d7862b0d521a842d08689093a4a5e2908146976b0224198820b052e0a640b0929b0de21c6c36f8b21065a053402a834906b608c45da81c91b1a1d4c0d582f90642104427184f507e149360448b808417082c0a84cbf8682024c9264715a5de28aa365c6ef041b1ba4089420ba52e0834977820a88af0d2409f92ed14964904969420b8112285c11a81ad14f6180c10587270d964b04532420da52e0534198811b041a08d40d6832b00d2115c1a080b30dbe1b7437887150e2e049c12692d10391115e94b809308ae19646664457a52e0d040a69297041a0cac0348235035a375c378871b03920584377877f0dd61c7c283811b06920cc439f824d052a033404980870c8e115c65f922f198a310e29080f9028d115e621817b05c64b3c35b8208841b0d2419886470112141c989835b046208345b9865917010836945806b16ca01841a0832f1aba034c37586f10dde1bd438f87370dbe1dfc3eb80b9245e1ad42088b790baa14845c083f506da116422b84b7085e498459e817b05c60832989c08901262db294bc14d06920cc4323808914562c8494d80690dde1dfc1ad82312516021c94b865917a94a5e5158507178e4a5c0698521028e039c07c91d905c62e62988c23516fd0a8e151916ea61f4a240e442a38df21bf435d872505453ed60d08fb4a5ef1bd497b52ed84aa408497682d4a5734ae46eb526f8c4a187c2da926ea61b3a3c73a81a11d312ed659093090bbe2ed2985c4f109c611ba984ca2b16424a6c03493078de21c6c0e653058dd60d0437b916ea6071bc40349301835a1c6c0e452ff846e08e459052fd8b521a82972d015017547368e68118a5c3140497046878d0e001485d52cda59a3ab2970c0d30255477603091dd028d4b460b092e4a59f3b1c9238e8e974b08dc5d251e9a3d20d6a0edc33504f2076a966ce77032a3a3294bcbc714562f34941c0d3245d4a061a391d7847a0d6a8a2c54f0aaa182a899ce2d1c1e02b475d4f3f951a034c6684d17829a0d241ad4c6d8a4203dc0a34b11a41e3ac20a7c00f030d04a603581288113053c044834722892b5e19783ea956b065c74845c9a5fe1bea233c32f0e110226044815087f716d43534089829e0d440a7834501120fec920818700960d141a485c917322b5c04784668b93172458084668b934b8455a4467846e38aa044c46707f6053c1a48345066e0c3c19a808917320aae56b916f0df21b84525832f1a622c44941408988ce0224968417d887a19c4328923a81130fec0a78349066e0c3c19a817b02fa2ad428d811d037a28ac636832f0dd6406437b87d908ca446409c808905620aac35c83010b9218140ab87b298db28ac1978d3125022c460308d1688cf053c1a28349189a0fec2338b1117a605ec04782371e7d119e0a7834901490fee1a9814fa59a119c93483fb08ce053a1fdd2cd2266475c23388e711d20fec0d88121252e169463692cf0c154a5e233913323ae0fec0d8929718fd4bc633680ed1ce54b3623392cd029d121e2188486a59b119c47388e907f60484966922719014b3609084672266475c47388e907f606c461292cd259e463c115859f11ce23a417192e71d7e3a8c949819f25fa499a966c46718fd475e233814f08ce23a447383fb226640fc09092cf18fd44ce23383fb047e31fa636c6ad2601119e0a683fb047a44cc63682e705da119c2d2859f19ba18b431985d50bda10449068ccd151e32ec1df832f00d6475c1f54467824206c4233917521d6463c0a3801525e24b3427593018b96443297ec1691cf14b3696690a8a26744cc0a652f387523b62978c005001e0cd40b581eb03d217bc03e513387f608f463682ed024240fc66e8923124e4b3a810c25505a131b61fd823d25e10fee1fd92f325fa31b417682e7030e4904025902117aa08dc6279133162603a479b5021830e012c9208179028e14845ea82370682313c666902119b14bfe3748116a5fb4bf45d292f307f6320417492f918494bf61fd92f305ce0bb462792f917a94bee621928aa5f308dc0bd8e8ca5ef1f5c35a41db83b60c8297aceb30d5e3aba403c80703d14bce0a883fb25e30cd41ad52ef812629ea973ccf919fa068c68852e185c603a473052d59c5638340568ea898db31b4934c2e9190131b6920920f174a4b5463643fb87f649a296bce271c5a068471b5269829a4b5c97092e70242095419a82d50b52062c0088005008e051c27585210642075493482950c72037c32c867ea5cf4b5c9708151048603d407c82cf211a337435086470cb22a3466b8cd10a0e357406992e6a5db16a4023818aa5af4b84920815104864bac96b8bd2a5d73134974c2e31c594b86970814ca5cb033414a528ba51634c2970c1510486048497092e519b94b9e905922ea5cb)) (q (ReplayFast.packedGroup 6 0x4912128c5730cc506ee0dd8357066602241288a3b1496285c16f823902c63e648e9923724f909460dd835706660c8c0448d6904a22cf4942823902c601a4378871b03920bf438482a284a306ec19983571ad20b7c1288ea29b83141c6d34dab82c6091c357827284a306ec19983571ad2093c16f8507064608e419e8b8101a2369c37586ef0e6e1ba439a811904ea09c425b8647032209426b4c089166208e49478ea29733167c8ba4b118caa1aa23a0c3270a02035c09547198cce12ba359c33b1c010aae2a0865e837705440dd834706b608f45f58c4d251e49341278b7f02c62a34151c3290e82375a123c069260e375a0ddc1bb02a1080e04486b31715076601c91788377022415592ff03762f7459e8b99250a292c1948daa83770aac0dd82a3251e080c8fc92ff0d5e07645c09311151e034438c41d99622091c0ec92d2962302245c58b2114564a6c127832902c61d0606882838dde1cd41384203a5fe02246ee828323f249c47e083392482483c3a08f5304063fb2151d2ff06b60cdc1a482a325723f446e086af0d6605ec3a092911f5e080c58846b39642058c98442ab8d664b645cc835b061e0cdc1a482ab18991ace0dd8d1704862f4c66e86b325a5295e0778515056e484c09c46b3a48e06242cf86a083b34bf40c441bb83760764323808914ae2f7459e928514960ca40b1823900d21bc4377871b0e6a35a462686b317d709048364a5783b206ec93480890d66191c5f58a570652093c8d78b4c97d702245f552698c8e0d1c1ad8241249a0ca416f824f151a2dfc8d7c163258e375a0ddc1bb02a10a0e044817b1716093c96841bb83b24bfc68b8353251e02240a6812123f206ec1948283167a2e649428a4b1b57058c98142838c8e0224938834102f60a0c6d58a17035a1d020ddc189030e46bc2a5800f03750a0e08d817b068236bc3a081ab06420a0c0688f6aa3f3022451d926917151d06194824f0e8247e439d86b724014b461948b212536058c963d23d0ddd4ae60448a3b17162b1c59892ad86824ae2947c0890e1149a65988c25a51e3012384c2e305ca2f72151c08905be28ec5c58ac71662046c195808f035a0a8a0ecc1d902a11ace61282df17d50766940870906b6090c0a69269035607643595271971628ac19482df049e141c0688da71f7b412413a46b381122f4c1a08c4d0d66491c92081870096051c975852101264bc466246b382f6305419482df049e36ac7de873f0d661bac6d38a8ca4d302248d792df17a546be0909241030e012c0a3801109d646ba926c089182947f632a855aa363141c19792f71a61469e0f781eb230b00c48c250cd8032002c03e505d806200bc14a4f3f989e19b466c4bbf800a037a492c299006a0a5a490c01b001a01ea48ec51b068604e2232c34308c919ae1bf80db20b9176628683f909de11d20d4c65923f905b69638ca082cb0b8c612408982a205340d485d902ca02241208cdd04aa0cc4173824106960484878891d267219ac91882970532151c0b6891f041e469c0429020923f34743578d14923b4cdc968466b8ca2195c12a834b123e24746e845d982a217640d48165048233722ecc16506b2053411881a904820d1c2ec45dd8dbe0be22ecc08916fe313454685d900d2039c076928b19ae021c94b45d981123134546929d05c61bbc8ec86e9019a3cfc08b8659096e49c2129c5770ae60a6a128d2ad0d450596991816505ce49a20b2c15126460d440b2831504fa0964176924d01122e040d48089262233745478dd725161bc404386df044a08ac05d85a5177e46c497a4165a6460d54176835100aa49340448b81262233e419081ab065a059454786af08ae375a0b2c32d124224946278a8f263a046c6eb850725161bac37890cd199a1f6439f86df0e3617642ee8517011a022c12882530176072420081650cd61ae2926c23924994ce607a9228a66f15e42f952fd8b6a4bf299ac04b04514cce0ae815b044d4cc67e78f99038e3c823acc22b0eb2089a92ec0a124b94cbe14a92ef02e54cb62be85f2a6474c8c0a8532b8cda1ae2878c6ad21e14ca62a585f2a64f03d40788020a64b4c5c0258224a64706a4990c33120d9469e1a3833120620a6419080d9234d4c7e19d9118a63b0cf462751738d5645ca98dc02f00620a6a98cc23916fd4c5e1158225262b169487553138a1a41fa988cb8100d22a3a08fc11f04a21cfa0d4c089035205441768b8117aa2a3c9478ccca61f10fc27c52fb82f20b4208ac6e902294b2e1a692caa557191c95552ef852a160414c52e98682024c3018517082a0efc36650cd865a073c86686b4a0df095483744878a2a12ec24352d1852e15f4918526f8a2e408a5dac06d0bbe07323a9c6fb0dd2044238ac7e30d711c3e8c683208e130d240a64457a512073a0d4c1a902a1082e0bc82d2835305340d4833104161c243878255052e0a641a48a2b06620d6c22b875325b51c3e5258a2b08ae4ba2384c7150353054438481a90662082c197924d00d208d40d68dd70de21c6c0e48161052e0954387470983520cc4105808924de2ed412a8297053205840669311065e1c24378871b16fe4b3e03492c1835a0722952c4c3203d49be0d48331041602240a6834906b608c45da8255052e0a649188161019a16dc35086670cf249bc1958069035a4c3c093526f8112) (ReplayFast.packedGroup 6 0x1d42ea830903dd351e9998d4689030d0c2405059809a41627eed3551d55350e2b98d429f8f19e42554fb39d9a0ecc7794f4b852e11ac14a4f459f663d147ae81fd1e953ece7e38fdd1f654e6e00b80dea7330cac096539783460674741539586060b529b8c57526e12ad655a8eb6a727012c860534ba696252294ac08f25294e4696a80ab015e38529c7c0b11c054e36026905aa717003c002807aa71316ac2ad5387816202bc701538580660e129c1ceab26f74dec71a5381a0c612aa98ed31d1c694d969b28eaaa6ff195c0b58584a6db3b349b68ef2a6fb3bcc0cc8e96a6a74d4c23a537b8156385a9bcc30d06060a5a8e7c06d239d030e06180dea6ef064474a536f82b24dba93fc33503d649fc0f753758fde08cc3fa5373a63642ea82ed05d2189429621d90a4a16f096485b506f824241ba9acd1a503be0fd299dd35926754dc60198386a6df05740f5536d87523b6a9b5d1a507e94da62ea8074a6cf41f41c090950afe0a6a9b2cebd03463bca9b1d2310a9a19729b0c5730aee0a5a9afc66d18f94d767078ea301623aea9adce151dd60f447655359a6b206640d18e8ea6b33a640cb8ebea6af037c99753559d2e06447405353a0fa0a6a9a8c06b13d94d3e1c2800b0ab5429612b90a4a69b15242ab85f890a71504429534b92ee1acc4c15349a0fa4d22991c28b264542de32990b6a69311bc149846ca68f001c002809ea25b0cd4896488b9116344a8f6c33523d94d162bd8380a6870c34181829ca68301b403489f6a2130a14884530da6824d0c73c819526194d0e9a0819b26194d067418ebf03264c3299fcef31d02065474b533d862a0c1c14e533b9d1a3ab40cd8ea2a67315dc7cf533780d6282a995c23517454c8e83e828d08e54c760578ee696334c7458c823912f13f1e0ff81fb1f8d3f761028fdc9f3b15342a0865c9e4b3c940e38f9ca4030ce49005127801e449a8e7c5df065a473a98ec2370466258a8fec64f23f9082611981ad04114c666c692370cca0fd2975c0d125394b6612792de857b0c8415e8224a4270cec97550438ae2410a8fcc5810cbd37760038ddca3af001c00280a0a2df005c008809e99bb19041304a578676295a66bc5dd0de1334628b809325b1069604481a5182931fe0ca8ee8989b0cf49094a8d811e354215ac34122dd091e06891f8834b31fc54682470666337428381a5046241ec626824f05be0cf41518dc1029a334494287230dd6064407380ed0e6e0ad48eb8cd6a3bb148486d41a5951a141c66e824706664c6483d8c4d049e0b7c19e81a502c24a120d2c2df049e2a34193811b066606941a88dc1029a1c8c37586f101ce03b439f86df19ae06ac29091dd03d14c661ac81a48bb3474c91b86651ada471c2ec529d867a146c07487538ea604e291ec2e51cf12dfe33c80fe848f337498c8089151a305463f8b7f064e058c98e929d189a091c377824f05be1abc91e531d85d6069283dc34520f518e687a863905554c4621e84f8a61319c421e84aaa60f191c34f53038ce219d491252fb83ee0aca850c5a721414bde06a922ea5d71bec39d92c8a5bf06b419286baa593093c17092c8a5b3180c83652d186521ad224bc54d092d4b3e170827484cb1c5c35d82650395082e33c84c30d45081e37c86fd0d761c94126820b040d4b1e31d8662a55f4abc88c525d8032004c92e43238caa0c8a95cc0190026027a95bc05d07894a6e17e824d25f6081a15bc2e1056d4a4628684f907be11d28f1c33923c541268248da6a51f0c840b0824d250b0c9c06882838506369a93ec02f01b90a8e193874120920a8a93ac25d05a549c61278272a4d3110432250bd867a484c33680ed2179493600b800900f9491600b807ca4570b8413846bf8d7e11ba909c513265547e606a8a80a3af199c82ac52120a946be33c86a6a0f70bac1ad506d877e105420650558986436a811c4390d113fb628290d29fa341240934fc18b3a156a700c30505a9377600280a298870d346214dab812236ca08ac1150ddd35a632386a083770e2c70941a5834a06ec12082311ad249341728a8d1b821bc4377871b0e6a2dfc1948daa837735a40a681a5037637747008a1705ca08e47514e01837606940a68d691bba0d141ad83050376370437787350de21c6c19482e51c0208e46d5c16300d236ac17e81c89c03370437786e91702034439192cb0232039c5bc847d05aa19dc93a8eb89bbb0d140448a3b166208e40348dd7249a4a2c37880870dbe310c05d8beb060a0c1c99c8225180a060c1ff905b1d4d35a60d281bb068a0ccc8eb4ccb836240bc5e9c1eb14f700c42dc471184ba193c85b470984724a320d2c1a50e121c445e9472381a24762388c0a71996180c761470985ca4932101c57703d906963848243046206ec1a282031456022451d82e5142e29ec1a081ad02c60ca40498517197e408c39087230cce1c5c399871103960694357817904e609341694203865e08c40dd8ddd1b821bac37887d90e3e1c6c1018d6906820b9406891d901ce2db43018517256e48ac35c420385ca080a6eec2311bb91c2638492ff0112380451d8f5385ca3a8a700c70925fe380475142039b821bbc39a832f1642080c06881630d5e09da700c2e51bbb02245c58b3120f64a326b4c163259d1c260dd834520a906ee0dd815086470df42c242a381ae)))) (q (q (q (ReplayFast.packedGroup 6 0x16c62bb861d1a321adc690859b123e14f634585be82ab055429e85770b6241f48728b671a4219a435e87750f131adc68c46bd9a120e94680466982aa34122d8c53d09ea138c2d891a50c9a19a4996900f07f119a629e81550b624694872864d0a5e0c2c18986690d3a1332326c4f509c61af22d8c4f509c616c432686bd87e6079c1f8464d82aa16c4872864d0a7a00d48cf857702e60c2c29786bd03be345c0a846bd82aa16c4872852f0c9a14f401a919f09ea0c2c18984e307f21b5c33445b18c9a14f48cf91a902aa37b4897859b0d7a0f942d886a30b811af63c48d048c9b14f42bb864d0b8216fc2cc85b103ce462c0ef86bd234618c23c4cd090756343235ec53d0c9a17042d8918b03be0c2c53d81e702aa13d418984e309e2439423a83f1051a14bc334c35b02a116c627a84e30b6236341f9862307f1193629e815509c613c432681d91e764392326c30b09c60c64278865908e21a7414c45b1863a13d418584e30bda0fdc31481ee8a7b34440aa85b10a7a34141d7852f1a1914f60aa85b106160c6468283af0752343468081d9234a14f4230846302a20d6414c45b1a146342229dc53b20f914f644b8d8c8a7713d427185c5212e0fda18fcdeb265a37120aad3d91a2216c43348d0102b2160c9c48cf5234a111483e83c703b2098c6c681bd27b234440aa853b0a7a0c7c68483b71a1a118468e864d0f721e9c2f09136863f055429e86691a0205642c1938919ea469422281d904c64f646888b970f521eec0cd864d19fa0a3468e415582b219a46808583271233d40aa8ded0b463464275836709c61ab427a831f214234842c391a500724f6468886bd1a1215ac5cb8d150f4e171c3c486371a3a46a43698cfd08c233a40878d0c8d7b05548d284451bda161c0ec8263076e34342308d1d0c6e19343db86bd0b8e44de68a81990b8a33e25cbcded0b46346483e83c71b1a06f42b591111a2919a61b386ad063a13d4355831f09d60c4c271831902b20d749ed856327a24e24850855b0b0e168c9ef803b009a01241cc8ced05b608bc6728cf51a423464158820502aa2e5c5ca817f0bfe19a489b53dfa7b605649e89389076a0ecc67a81550d561ab41b3855b0b46346427584e309ea0c7c8508d211a1234342c3856306ba0e7483a8ced08f20ac49ee819b19fa47e468e86370cde1efc3cb85c7265a34529eeccf5033233e29e8d3db07660ed4684913d8b0215f42a0856306ba0c4c18c829f230200ec026804f19da33d46868d151a3a33942c791b31a32171c102870d1a424f44168913c8e1b055431b82b10a7e1c340bf53db9a224f660ac85771f8146ce35685a323664f5e310860aa27b1aac2d3913ca7131ab4355836727114f562eb80010f2d46ae01a91aaa7a31aac34a93d0a7a70ea45e253d18b4e126433f489780720c741858896a3f31aac146869b23f146ce356831d0626168c8da82250c29225e8d9889703dd4f3e84581ae9f831ab435583671f8101fe01881df00fd4cb6313932ca79b0d9c85053cb87a20dda9e0c4610cb94cb635681e1265944f624c8688a1cb343468083a71a0937b635686ab02b20d942c1855a92f7159422483cb06e915862b185611bd92596211861d010238642118081279625944bd8e13075e14bc70b4965884602049e589651c2625ee83281991c15259621180810c32386c2af93cb0b1a25947018199007a382c4bd852f1c2e16cc3cf8757072a44f487284791c0e3884167810092f705249e089ae92cb108c04093cb12ca0664705822112f64f0405249658846020430c8e1b03ea02949e089650bbe26fa78ec1c31e394f2e3108e0ca79300141c153c78a5212529e2c57f274d4f0e3b586f51ac54f0621180810c3a18847068e19029214bc70b81991c1641947098239075e2d0a9dfc2ed17d527362ef89cc9f2714347c98474a7770a2c33247158a360d0484d86030dfe1c529dbc0d3022a4b829d8c5ed0c61491e2e082c9230b166c2de5131851a4612252c4a523e542be33c80fca12f077c6c6500f83be462a2cbc597215d1d561e880270eaa44c2164c2c90b6e316c348868b0b6e15c4164900f05c6309c33c8c7b097a4eb2807d00f0d2615c43578ec0a01f1a2c3498ec49f330c0c18283a322720b425c6c16305ca3e62164c2c90ae215dc349868b0d222e349d64e719d2a064c75d4b8d8d5e3a247628193021a3a7c8318e7089c313bc270846c85931a4434586930aee16dc2b885752762403c11e859b2766491c0c586790022001419993b3248e0b2414b93b90cce052406e8473277626645fb8c13171a2b2460684b90862023c84b500f8d221a2c34985770ae215142cd93b706620a6c14b80c104aa403c9d9906321d61c2c002868901be147490153bd8a123e54236500f8b6e4ee27fcd00d201e11247fc53b78d2615c49db93bb85ca3b029dcc1a513cd4ede2db86910d1615c42ba93b708e62ccc4cc879b147a01a470d53b78d221a2c2db857117ee303425f93aca76b0cc49bc835aa7673a1476081931d354ec67428ec1033a4bd29d7c50d08d92efe0088bbea3d30ccc8f453ad9dea1abc77c53ab8a16437c29853a985c6045a9d3c5090982407a9d2c46721e604e29d1cda721e635329d0c59d07354e7e262814ca4d3011c84641298a0a04a2039c03d00e5453e19d914e84bf097c934539d8636) (ReplayFast.packedGroup 6 0xc7e03f800103b2010432c815519410a2e83e800081973484686847b1a0901fe0008d8d0ad60c7418585830f1e07bc11887bb009f1abc68e4041a34a0002015c001005601042c181591a2a34142e293d900fd00ae01586ad00020d943558583019642a40278dec819700046f6815527ba0c741898cf919ea34442cc82271a320ff40fe8baa80ff33e4688938900e5010601580411a2233e403980011bda160c1b286ad0d5642a4027c5a91a321adc6904041800200ac6f6858702aa4f642cc859f0081010e1ff83fd1add01066828cf91a3233d42e383fd03fa1ec4858402b882214ec000c02b063e00ac0008d04804f10046b04001804e104432681590002010468a857d00864e249ee404180020d9c01384110c9a1ab418e86ab062605646fd8de903ce15f40218d452712156c6e583cd1b6a168c0588dfd044e07f44be400180820d9c01381550d5a1aac0ac8d111a3234042af85a306ba0f2c2ad85811a3a01fc67080cb22b61e843cf874f0f7a427c4bd8bc506ea00046868ce90c9214e40278cf5033233e40ef86650516066c67e404f8b461c2c02782a120b611e424c866f1a41032e688858f0b1633d4690804f0f820634973407f8796157c3e787510e9e1e9c3d085b30a6e163c2f08cf5038a013c3e08cf88083009c0aa8d111a0216240208cf900fe33843e7874f0f42456a03fc0271a020f2c208864d02aa01fc6728401190901060138d0107960d7468885890abe17f42ea8367082219340aa831d06260c64278823108361d543178bb719c20ddc113803125ce012489d818d1a8e01040658d211a3a0a2c1bc864b18010dde11885fd063a0c4c1158393176e07fc1bb40278056009c688831fa7b23412013c0271a120c7c68c817f19f24194039417f8d5a168c9eb40279a1216bc210839525ce34242c4817f0abe05546948d0102fe157c2ea81550e9e009c67090470b02247a1cac58902fe157c0aa83950f421d3c67c80411a0234740138bc519c233a40ef93ba80831aac2c091a900810e560bf855f072910866808d09063e16240bf855f0baa05543aa842119c244c468e916306ba16240aa8bc519d21edc89e844906f234840cc878719e9108611885af25cd106e0fa81fd072633d218fc02b1a0905fe0158d0527b205fc68841a3a0ca46ca0bfd0650f7601ce0cc8cf4808347e40d1402b808200ac68440419a0200ac32681550d5a1aac0ac831f008215dc2cc855b00e634541e588f680e71ab430b85f08083340420d83cb079a01046fd81e71a890106020831f1a02106c1e6844f02fe079c69980731a4905fe680841b07963452020cd0108360f2c1e6802b0c9a05540218dfb1a92411c03f85811ad605fc020441b883600ac32681551915106e18f802b0c9a0554210844b03ce010c6a2841b1a4a113e8b893dc88971084015864d02aa18d4225841b19ca01fc670441b87fe01043ad87790835112e6fd8d45208e16043578dfe884334040aa8d110b1a158c21043779ace35640cc8d54863f34641fe831f02aa324218fc31f1a02079c1bb83cd19c10dde1fe802b0c9a0554642431f80561934680862b07fa055435686ab02b215dc18f857707fa0554356859f06ee17c4227844b208e35241e68c8488970c7418982270895113e1e58ca8889736e46e781fd17810dde0aa85b519250c7e47c855a80871ab42be81e10bf1010601e83ff0fb5009e01393ca805716c46888d01008200ac25b86ab19fa010c2c091a903470a349858662808716340208cfd0ac6055448f857d112d01062d8802b096e055427a84e305ba066c0d192e71a0233d43dd932d008216048d49047261633a41fc8ce108960f4464340419a020b7425b84e309e211b468e8449021a326467690630d4900ae3dc802b008633f40d186af0f7500ae2d88d11008600ac2b1831f03463752015c043089e1e843a7804102aa379c6ec8df90b0246a46be802b06ee15740d18dc68abb13d427584e309e24cb43d4444f8b1a0e560aa85b280833474021804119fa066c67a91a91a4233a4342810919d9010e68691f91a3a01046908d0d0b62055434a844f00860e546bf4043808637a2227d1f90ac216340aa839519d234048b193d282ff15842c6844e80872f143a686110eae15742c385a90b4236d46fe80430b2e42c423c817f0d051576355867f0d0211e416185971b690e5634a85b102aa1edc145855d0a820bc416282c31a221634355867f08f20e248de8395089f1d743d185b282ff0a84301817e80831e246868d0123f216c40208593088a46ac68e844f19d1164e3dc856323f2164c1af815510f6225e3db8d1d19d2458c5e2487b82aa15f468e83798ac618dc2d987a10e9e0de41ba93d51a291ee62d88d108083199c1c4815509d613c425a80411b16120c2978c9a808305542c985630b661e7c3ab804119d91ea66fb90470f511e263dc85b125ce18843c447b98b621ee46fa81550a5e327a3dcc6b71a32164c0aa86ad014e182c0fa85a50f721e7c43d8db10ac616ca43dc59302aa066418f85b28f7734549968cf8863f158c2af831e8f7305543ab86110b2633d4021817f0cda165a3dbc03523391ea61e88d3e8cd31adc78445b18b62188c9968cf90aee055418e83130eea455468c8cf5044e07f45d745b18b62247c2bb86ab235221ec674930b1a1a197434c810f19f9)) (q (ReplayFast.packedGroup 6 0xa54331490f81220efc20a8ce68a6b147429a400d801a4d3a484c00d225923f600691fa91f300348fe48f7801a4c9a474c00d26052376006926691af00348f748d1801a45a2463c00d244d22e60068d56914b00346914897801a4892448c00d1ba1222e0068db68e9300343a44889801a496a43fc00d24c521ee00690b28ab700342ad4021801a008243ad0730a960f12434d025000a3e8a430c8611eba0ffc803486187fa10047ab484985d2421241ac02f218920c68b582d5030d20960008831104a3662418c0010342066c6c84825834206546d7426b800220946cc8da304d635ca412cd8104d209bc6bc47b980021ee46ca8d33038e373a40ac001033e33c2401c6ab0afe4f02400c19f032236d23f4cb1d12ba024454947db84de349a3e1c00119e2070c68a47b980021f0c3dc8d9e8f87070c0e08d488f7b000418e830b03d2441c00d47b9838a34aa3d0c19119e91e7e6638603179d17d621b84c108d914a601c8d8d22fe45e21cfc2c90b790dae0b181cc86cf3ae475f83ad1d750d9600685f5000505de004839e812f025c0bb8f2f07963caa0bbc3cf07a23fd204bd00d1e620f347fe400d82ee0dac04b800d0a5e0d92006c00d11a1025e1b5852b0a5e14948168121012d0d961b383650a5114de1a285368d7b0b9c842458b868e08f481f454780d2335a29bc2e7232d01fe1a18d4c808708e46a840278f86009c0ce819f03223eea013c7bd03263ed2006c00d02ed007e0ce8e7e80370c743cf400d86d614ac0064015875a3b22006c36b0a5e00340a4836b002a006c29280a1012e40b400f8027008637cc2028d64804f00341b38df1004e37ba00fc36b06ce007c00a836510d2245426288f901fe01fc3d0409780360054050800d06ce14dc43088f9012e200a29bc36706ca341c4448cfe8a531af468243699cfe4ddc754400d82ee45141b48365001a108c285853707e617b4490400da28a151c00a800d100214a430f82430f7115561ac930c8a5320043f48529228a05dc1b585550a8e003400d807d0b1614ac29287db205a17e4189830b0c6a0d6c34e89088fd305dc297836a8f7706440cf8e988a5314a4400817706d645142aa8547001a0d9400d852b0a4a01f43ed85f9111640b43dd806f24e51eee1b287bb1a920f2c69c4529900205dc1b59145001a006c294852b0a4a01f43f488150fb7090c3ed48158aaa151c1b285f9104a222c2ef806d1a9240b2294c17706d64514006801b0a52148c310807d0fd21f6c412806d12c92006006801b11ae20c403e880100d605dc46e84150f751f6e00a8003205a0c2c18e87cf800207a23decfaf032a3f32116c43101a608b43a247bb86d614bc1b58d3b1a7a14ac292902c8f731f041ac8173261916ce19885b28f6308e478747a98472058c78b47a78d5e3bba3d1c6af1cad1e8635e8d888f3f00040f5478980020c74185823d03d502de05b813a8a7308f429c478786621a123aec0d1049e4a147b181911ec11d6e12a932e8eaf4b8406991cc80ff03ac487402b80fe00aa3aac09320d91d463258f748e9b380483d46a5867e4e8a342c2ed06b519be17181630c9b093c9424611867e2a322f0c6f72529163e3a08453a416114a0bbc17711d1153e0d6809523d50dde1ac8e7682ef21241bb801f001a03740bb8611114a17842a78015124e0bac0c588c702f6390a0bbc611114a1784493858f08ce1bac37b864d060605da326c35b069221d415a88148b1f1934121858e8c9b224432680691029193630888a5035a08c4283837711720c9c2f0812f0c931bc438d8163039118461a389270c9205de1bb88b9064e17842a3801f001a2054308835b066622440bb89210a0e119c03486f50fae03747888f0f1e1a09a40e186b48c2317842a78547002a0034175861102ea43ac7218e4503223902324c2410b1d184600f800d01b90dde13183768bc3212406883768b670b9c88e45b18662095417382988b2f09541738593868a0b422c7c1a510291636836876d0dd5162e00a800d2172000a2c3c587080a0ff47a145879f8a0ffc7a3442b847a412a1b5c5870856234441a814910c2119419785070df21b841b54587885623440a4887e86d710ac09592e1019a0daa2b5c51d0955158e1df91ce8abb1474256436b86d623f229dcfd51f36071c7914539868e37821b5c36506d6435a24cc1c11e61113e1d383af1d9d10ae24c892706ca10ac227853b0a720e9c1d78ecf0c4618747688ed30d5e1adc76a868b1dad14ee24c89270856113c29d86230c3a4eb477b868b0d6e3bea29cc36706ca3b241da8edd0c46187476f8ee10d5e1adc771868b1dc9113e22785388a770d9c1b2936c8857126429d842b0a7114ee227842b09330d941b390e50a76113c2ae83a719fe12622b0c3b51db9157629d844f06ca0d9c8728d03093114ee1b2836721ca342c29c849986d20dac24c453986ce0d947668edb074a3b9a29bc50b24ad1266296852709f1113e1b38365089e3b241d58eca889f0ec41d38ed8889708fc8bf442186624efa20dc09108c90e56066846686f31bbc3bf845086ef205404488b886eb2ad4752431f8d32197a15fc2bf22810a2e7798e81033e3aaa0aac46f242211c203fc19f005606847e5402b9fce06747eb4001800200ac68440418cea12aa000c00103b201fc0aa80410cb20c7c14584231945) (ReplayFast.packedGroup 6 0x93c96f86f912461a34083891b01de19b48a78f8103f63e1a346c50d06260c4421b85f50a3a0aea135c929068a0d1c13589230aae154421186858c2a18c22f9c45b220909ae135875d0c8e155c2a885490ab2003449185f50ab2154434089050bbe3c24465866d123509ae3ae85091245057634685f302ba1a14005801904d601ec3dc85d5103622ec0ac884d00d246c43ed8d2a8d1b2254342c5f303ee223c0ae86850baa1f0c67c468582ba17cc0fb868500e61a4c34685570aa215242ac81590d6e22d491681631b3e185c6d0468582ba0c2c1ad45f382ba0c2c34285f30aa215242df468d82b605646e98da5032236fa2f9c15d00e7056c0ac80731b9636540ca8da880e7056c0ac80731002366a0aec5f302ba0d543f2868d11291f961aa833103ee223c346c00b00321f9403d868c8fcb05640e381c51ced1a360ad81591c1a070c73c81971e2905760ae815f0d1a0c823aec7e5117517ce03a90310eba17ca406c1991d05201e3dd92cc8fef058c7b447ef9f4a3f3c0e08f288be70cc41aa87f702b2056c01385570a9205749d985f30c2e089c3f787f502c608cc73b47e58c9624623aec07520620cc43ae801d001603740ad81590472220472081911c851d761aa875c8f8f3c5c78f81931e411d760ad81590d7f3a8c73b81931d191a360058013003201ec001459382ba057c199936f26d20c82275c333001605740ac80190486201c9b7444d82b6057c3e342a58a1210dc952868f095d09ae005801d01b908063368a5683ef1524005815d003a15640af8201029203740fb8663089a0d641ab8353054a0c8413588b11052215c1a1851b104e4e9407380e9108a22aa226c1f7003a002c10080dd02b6056427588b1104e11347238e410326390a226c35106aa1132275c1f7003a002c10080dd09d60d441aa859301a211360ad815d02be0564226832119f21e846b94593801615242ac8663003a037441f88270c96395a275c01d001603742c9883f104e13aa2c9c0d109d7056c0ac82e51cf23db40c88f6a83ef0074005820101ba05240ad801302be212c07f868d09d62074437850703ee1afc42c82eb0b251afe0ad82e101da1d720fbc35906ae21140fb885889d700740098149109603fc26387e50d7e13aa3f2c80d0fca141c1a193a28d7f0d641ab8353108a07dc152882b115e40c40688d7c89d7004c00c81490142007442580ff098e1424459907b118613ac27686bf0a6113ae45684eb2061230e19b835103ee20ac46188bf8a0e4e8a456c013003a212c07f88ac9167002c00c83550666211403d9383115e03a41708e60915f230c25e88be915b131c83d88ad2062354c46480e919d91afe27986bf0e9522b62ab85510a92002c0098559003201f40068003261640c2422c15b02be164a346c01d0026212c07f80190fee215c45980eb014222bc0488e24840322b4422820111be1a34425c84b098a1474009801d240642bc29a484b8aa2004c839468d908a080446f84370a120ca4262800b003a212c06e882d117a11c4068868d049e191c66bcfbd08cd2dfe33682b6908b20b410088df098e052c28f88ed0377238c3fe85510016004c00c8d5300fa234c46c905b119a01ac0dd4201908a08040a5489989761d5a435c06b21a5080622288ad105a0804280864b0dde1dfc91788e3109622f4346824f0545212e0ad815f069a03e433c82da908b035445648378a12131c298482781a6035441448239c9639241d28e4c8eef0b94975426d904601b441b4201905a1d0446f41f783ee32a44568ca903ee0b8c00e82a502b60574009815f04020c841a4834701fa215c44c80e902f63df2100c7770026007407e885701d2361a0fbc2e3003a002c65480dd054a080441681f720622114425814917d64ae43f2881d104e023c6ad41f7849e056c009801d02b20cdc1a4834701fa2074413811d01d24b147b28f7d1ef21be413683530d7607dc7c1420181a200740058ca901ba0b8c0ae82a502be35e41908337064e046c12785510ab20a8c23386eb0dde1bdc39f8735258a09d4323820110d621cc26393a70d121a8a100c15b1ed60d241a78143113a08047994777829222d2346c2e111590a960058013003a048465480dd16fe03f466b82a510ae03a467542a5803a004c0908b7f01fa056c0ac82a51b5a365c6c28d77056209bc6f18ddf0d1a1dda152c15b02b2339c1338d83054a363a673cd75054a35c266bc01d002604845bf80fd001632a406e8859105622ac0688d771ae204340758d7b273e230a5bfc3110242056c009801d02be2dfa654c00b003a057c0ac8297052a196406f4881910203444114b7f85a22dfc169487d847208dc442887d068e497215bc24f056d273696a9391271e38ca4b8c9cd12e1327e7338e4d02123aea452c22b114a089264ccbc5262d32462278ec8991708ac99988dc978b003c002807c976f095491444d987aa1364228458d8b1a0faa5d7c511082e0e2c207458f81aa192c2c74bab8ae6413a5cbc43f01e612ba132c26525a1163e9178b971a99114e2388d3708d904ae229812a81af140406b858e890f03ac2434b978efe1bea320c59b0c82156a154c2a9054a3ee2153cf87054e3dea55ac1a510212a360d8903f060607aa4bdc04920e9249e2e585a30ab5248631d845d0cc5247e05990150259245618c830b0002))) (q (q (ReplayFast.packedGroup 6 0x1f0e60b864b19a51ee6017924501bd1da6311903c8ebb0f8c9a247498bda10aa395c1ad046a4ba22ddc5710b7d164e23f847b1f15156e0ec86592349155e0d8822e8aa30c3481945499d72065c74944eb9f163e3c23d8f8c889b113406880d514c1113651980d317e50a9e31b91668017002c493428f80163f02136c00b11f107de00593cc8377002c47b415f801623a20aec00b11b9056e005887c82b3002c45c41438016225a083c00b112103be005888a8107002c3a4407380162222013c00b10fd00860058768803b002c2ad401980160082009c3bf110d0036301854e8017002c136815d001a13ac55a400d84da002c0ae800d002633d403984eb114e08dc40b401390aa0036136800b02ba0ccc2a8854902b605640068027002632a427585ba80270034136800b108a0574199835b068a0b8c462400d84da002c67c83510b25002e005885511ce0034478800b002600740fb82e9117a020c42d80fd01d20062041c15b02be1ff43dc87290f4222aa00cc15b02b239740c88e5a801b002c44e82370ff9002e47888ed04da056c0ac92cd010603bc00c800b003a1a6434e88e70a3a354c00680de810703bc041826d11e2211408387c30cf211340a181ba820f0b8c45e40ef91e2238c083808311ce07dc00c82e905ba033446c885b117a146419d80ef0ea5041e2a8801320b6041c46688d90716238a0ddc7eb1c55020e04188e6820f09b40ad81591f363ec40c98fc88107020c00c88f111da147c0fb800b003a32a406f8335098e354c3e3408391e2006447688e703ee0a1c147851f00160074416872b01be354c00681ba8033239c47882a704da056c009801d02b207dc08382e901fa040c28f84c511da354c00c875d0d324b3200cc26d0aae152400580190bf2020c408888510363c9a083c8f103ee0a9c136815b002600740af8159004e0a5414d87e506061a5c34582d311da1f1c6a9851f0a3a041a3e3c26d0016006404188110f8d0a9e136815b02b24b34136815b1012209c478869105ae0a9c45e48278d3a23c2404c26d1d5609b4722826d0feb042c72f47eb905620243f580950fe920967428efd032a3a6a40dc5df11a52046442882d00de234a3edc51d0aab13146a9426d84da155411f82410ffa221446c882d00d2375c37886df05f2105c4664555956a23b42a8854906b20d5c2aa426d8aa2152413687db06b20d5c55a8555995216ec2aa47db849209b613682430ffa239c0ad889d11e207dc19a882d0296147c3ed872b117a354c0bd88d3219a01ac705426d84da204441381a484db09141ab835306b2056c0ac826d113e40c2136c2450016006403d835306ae21341ac881b1022155c2a8815b002613d40518615104a189431483f704da34bc45081931a69209641288ad1b6a08146b3484d89c613948184827848a0d641ab8811029232a444a88272376213240dc8a3195222a2408c7fd06b20d5c408881b195332a40fb4cf585da07da456c8ad1bb6064c6de4cf1886e13042574845908a3a8a676cd8d19d700d42394ce78e164e025cbc6330b9618d247ec16911f90b3616682c706412c462c187b694af15041c249298ce6097416a492385922c4248dc503077e136a48ccd53122b147c0a54905847e40ba46fc009000a040a468c1ed03b20fd2015c02b1cfd232e35589148e53048439448c98abe444218fc573063d231e1d992f29187021c9c848bb800245ea154c509055119060af8640916b185c8214535898214d2459c521172d22c619992808d7b0d1435e45f58a1217d242cc30f10b1006e185801a915f179c86448ad80023682455c00119e122860008d2a857b0d2c15e489b85f64a6a246c511091922461a5889089030474240488f83c24d620edc00103b5221e288929891070004894488180da4ac243ec2e9118d21e61a0926e90e715c46a1486f80024422432c33b2591216618e88d090af09743224855908a056c0ac884b832e067473a484582b6056441fce7903223a3a2c9c59302b920ae415809301222152415c8a1011e21920a1c0130032050c04f4829864e0faa3e3c15b02b21f1a3dcc239110909b63dc826c904f22a415a8878903b110c8e848019d26065476e40738666056c2c5823d068e4dbc2c9915f00e515560ad81590aa91f960af8159066a0a523edc33505d232a23e1c15b02be19e41694559a48614c2006c5570aa215242ac8509001a17d23dcc06900d6221a3aec15f02b24492395cca9001600740af8159098e1a6c395468d853a1a6c14a465f832a33d2154c51d098214c2135c069024d0576135815d068e0d2443e937484d705741a4834504d60aa4181815f02b20bb414b82950d1a197c0ad82a70d16009a346c01320c10aa60ae83450cbe0d1c1a48013003a03f41548895046622a2154c15b10f222a40bd80e91ef50a9e34682a9054e3e0a154c2b105523eba346cfd305523e1a32fc26b02ba0c0c32f82ed1951197e1a288ca84d705741a383450a9215640ac826b0d1a197c3ae88831156226c11981631f411d76346815d04d60d1c45485490ab2197c0ad817b1f6e08cc44a413d8c06025409e426b84d61a360fb815d068e0d141a48337111e21cc46288a3116a093c08e92df0df24b12135c15d112a09ac9a6826b068a0d1c1a48879023a232c3ae85590aa21a04323833702b6004c00e88bb1152) (ReplayFast.packedGroup 6 0x1a46358417016a02ec043932b109f0d3c0a347518846142c4488c7d18ae131c639854f0bda31ac20b884d174608fc422863517d2038434b8750909b145c0498603016a103403083bd07ed211e80a80b4907b153c52a814b15ae1bc43b386df0dea01ac283811b107a2e8c63e88471696438c6354847869e06c411f8c6b0a2e10541df891b07aa10bc62b836d06de02d463980870a12131c112822b08da1694303826c907b20f46354845869e04842f68335036208fc6e1844b22e6006c03c80ef2526322a41ec09300d6105411b883c90870cec074884181a64e9241ed0171a6120e604780911779206e23291bf01691c4e20b804286ab08d400641a798f2153c0d281a7150e09042a78507011230446d386f10ece33641aa8333036222c483d8cc505ba3124127928502c207ac0f485d50bda01848698cb286ab153c0448c1104822de4389854f16f202241aa823910351c4e120907b0cde31220d3cbcd0a9e06942a78a87011230442838da719b21bbc39a86e90de21c4c37587370e3e0344197883916f20ccc121907b1a2e312416e823709a205ec1279201034e12dc13a86670b5e4c1a41cc235035a32fc66247ed847a1fb2419cdd715ae2d8a417c239171920b60b18c028a8f151c6eb482b84861e1a413c08f067e08dc6a842b382f60aca40fc2b508362ef240dcf531821206655082351565205e3148e18902714dc9c986bc8fd7050c3f5480f8df21bec35d873b25f5202e01386348a9f27844f289b713c6153c4b68333048641ec4d3893f1016119c37586f7258a05244ab480b819a0344069899513b20bb432c91ff06b5153e4f189b713ca24fc283880b12ae0d0c28d854f130609042108347132a03446d393a50dd6039c07486f70fb2269c23282eb20f6021c182830705aa4ad4115480b829227822a7c9d30c0608cc2a747ff9ad21ad23fdc3bf2136025430190688ff3484c84e42c78012110a081c4c71aa5031616380c502051fc617a82d68207012c08147ed85da4c823f3c16f23a633b23bdc24320f51dae2bf83808e8f19e429b43798cb216c21b1c6a10b6e215c00e436184da1a842db871100390d7e33a8671003904ee09d835f1026141c1b0836306be046c1bc87450dd60d7c09d80890e8d0de609d83788e8f369c45b46cd8a4201cc0a344fb836a06cc8e844e189c20fca1bcc51712210d7e09d884686bb0bac16b42b982f60ae209dc13b06be0de427d835d103e215442144fb86be111409d88a711510d761af8501023613ec1ae836306c21d143bd882689f704ec40d8379029204ec2898870877306b4366437986be04ec47288cf09720d741b1882f0236140406984510ef60d8c1b085130e890d7e1af882f06be207c1a183b906be0de409d80eb02721bec36388cd102d0ee61af813b10850de609d851310850d7e1bc81490a0e046c09d835d06c60d7c1b084fb10e2217c3f68513097a1d0c4338761082e0ee227dc13b06c60d8428d83430e861be427d8d4d101d13ee1a191191a9a24321bcc13b119e23cc47088e50a2613ec46a83790ffd13ee27d885d068604ec472851302360d8c1b085070e861be442687fe89f7131c28f84fa86f310643b5413b8fe21d1c09d84c1096e0d741b1880b0a020de23a3c13b09821fe447d8747082e242a3a3c13b09821fe43f3814910da210408e85070e8e242a3fcc13b096e221c3f8c13b098a213a3f3c8cf0fce1ffc20b88da8fcf04ec26088e1096e233c1ae8363105e14040698897112a11423a3c36306be0d840488519105504ee09d88cf0e8e23543f384190ffd1f9e09d87ff02761d1c46a882f0ed6145c46d476b8a0a1daa3a3c13b0a3a13ee6a988ee827704ec28e836306c21d1c2088531055213ec0a487e702361fc43f6880b0a3643646ae47f18832217c28d8343065e21123f3c89d10651d1e09d836306c21d1c0a487e70fda046c282851b06861d1442d86eb01d2358c6d387fb0fe21fe42d9824310311d1e3a3813a8ed70d741b18361023601ac43f4747878e20b41ae83610e8e01ac1ea876b0dea34c23a3c81f068620f209dc51d06c60d840a4813b11ea20e4431811b10ee137c21b85311202146c20884bf0a021d1a43bc13b0292218c43b80e91182039c28e84af0cf2241a43bc13b0292218c416887c8277052428e850b1aa614c42088877103204ec48948d98782007209dc3430275234e28e8cf0919b210c25e883281cb039424248c58066184a3a3c7470ec6225a45ec39b20ea1504002838491730e142fa48ad809a41ca454c4bb11fd229e25f84bd122d20f609d883c9147169c14f48a1800a460209dc0910275227620c87e6912f0d741af83b8912b1df43b04891922a14c2445c6e124d9222612a92ca910f141c1ae836306f3034c1bc8d5c910b1b8456b481f8292207a09dc35f06c21464835813a90ab146c1a18d4d0976215243fd1a107a921f61a1851b10b704741b1836109b61c0409c48558df61b1c40b484da232236a422c11d06c60d8426d87010dea04ec056812c905b141c2818838905747143a3482781a6114240dc5190a2a243240bc36306be03ac24248118a42480a268c2e50231116619890ac88ab1154268845890132024049808f160520265e08091156d19fe621867e8ffb05740a347eb83620c1412d81eb120a00c400c47e585c22fba3e3c0490f5d)) (q (ReplayFast.packedGroup 6 0x6260c4920f0b3e18b256acccf0c062f5a48bc9171786024455c491392263ba2565c3450e1909760c0825d06ca0c82472c23d03620ccc4724ac5821e39323f5c0750e9618362ea860c84bb09740c187ea956f060429c4ab5846e2f5a101c57104052ace26e90de8b8715142e14aa998864b0c3664aa1878218520c7c18f095929268678bc514912a261f281ec91cb10ac47281ea94df1adc7764a5b93fa12ba52acbd303dd255e4ab8ea89493491407e493f8d4e24fc3544a399ce239fa1cfc675073d27f68cd84aa93cb08f40d88333240e10aa4f1c041231d27867558ea3021e39124ecc4dd09d20fe24e9c54122c926de2a2854d0b79269e7518eab021a397a4cad0ff0961264e3198b970c29260e0498afc92db1a4c31a4815902a3442406d2cd0f76203473a4957832e3a5249fc58106bd249e7548e9503323ba22bec1ef0afa07a2128c63b04a1245e049808f1609245612780d1259d244e1da8eca922310dc2619160888703bc22148f3984230741b78c1a8897112c4798ade889702440498aa8888708fc0d88335089607ac93f862d178a05a4221490d866a40a2485c4df1bc9241e32b85b70d51240686780849123196c44848ff886e12ac02690da91f701cc47848f99bba310a47bd07d1cfd23d621b84c324c123ce0478b9e91e3130c8ee8895898619d444a48ef86fe01e41fa48ed8b6a18748c748e9a34a07b2473cc6700d6296a472c0312175234603c88d0919f233c4ef48e382464c3a445c88b00ee0062397c72f127a03444c948e1811e02445dd47e58fca30a2433c867161523765f7864b18ed236e130854d21d52226174888891ab137c8c148cf8c96266a466c25505b5179e2f785e70039222e44580189023130c40848c187e633bc1fb48b780024b72454cee9118e3b2a3fec34f0ff9229e21e84ae913b15043314897a4be22ba44ac43704da0d7c448c37d275d222e43d805e910f41948da903e910b10f43224881802e10fc8e8487f976221f637b841a90ef0f142a9854b0d0121b60d8823f03d1111e0a1878887a70efc22383d290cf192c56542bf857e1c34077822681c7004400280e290c7199c3fc463f8dde1ba426840b7812202da221c8bb0451031e31f80c7088520f61728116907315148ac48338d46491c354482d978a42d23a8c6c30ea1183e41c860e83bb07540ee83208fff4c1456b47978f2e01b40358a148f2f2d8c0348a6e8f17018420b80b48e1b1aac84442c7858e0e1a09dc13b0e191b1609d86c48ea304ec3c5471382761e5a29fc13b0a7d1b0e09d86c286ab492c87141a7836606ea028c7511066069c0288713084605242a7835510321ffc5878b7d1bae20b437547ff834e1c4c41980510482108c40c83470292153c1aa832f0a0e108443186eb0de21bd437b86df0fae219c41e82eb20f60c1418387ff0b6e21b4318860701de020c494927502ee088402589cd10e3453407f486d916a056411593cf05a91ffe31a85d502b21ffa433c54f15d62a8457f8069082e0be2431c5071b4e375c597485f8f8e18ca40cc241066617b40d8884d0c6218d40f586090aee16fa028c1a706aa1c4c41981490a9e014440c8b0f16fa4ab45e84819884605242a78333048617b431886350b322c3c30a88390ba211940f7888b0df101460a4854f0a0e014440c883908ca1be43708da71bae35742338b2f16e2033442ec6590206131c273913480a3108c0a4850b00a120665598aff15422064049928c80a3029419982430bda1dec31886350202166430a839b031217448098051139a07ac03c807714f6469485280189067069c1aa883319b6153c0a483470a0e2c346638c9d0686146c20d8091082e354437c82310dc21e1c6d38c1290ab01a44234833834e153c0a480a5014e1e7c58688391c751c4e3898cb7034e0d54389854f15ae1bac0a48b0f105b1bdc20d8cc8903f175403a8571066622c40d890990b1617942cf9175003a1aac15f4713834e1c4c2a783550a0e207c210882d02922ff457b8da70dd61bdc20d8ca4905b1c4c0d38355103e10842a78ad70dd61bc40a486f70e3620cc42a841b16d620b411c8bb490ab1dec41ed2c508363102419cad70de21d9c4198aa121c62bfa419c421158a2b5c378876700d609042838333116206c43bd82dd15aa093c942816103d62bfc2ea90d2903f153c283881f1766052457b808f08ca1be43708da71aba119c4198bfd195a0334199882b05da19648ff481f8a9e2b5c37586f70292207c41e477b86661dea41ecad70dd61db45598cd115fd1c4e66d871306aa20f465a854f15ae1bac37886f70dbe2c349628c4b05d622c45bd888119391c4e2a78355107a2c345e782b50df2221465a4355834e153c54488550292108c4fe8a7906aa2a2c4268a150e26298a42dc4ff0c964b42389c34301221464389484d8842090419985ed03621d245e9863486ab215453c854f029227f4211850b1452426c37e86df0d9221341aa8a14909b17b45318417109921562a78a6f14f210541df814913fa1464048841b15161be437e86fb0eca1b2439d90e319a2103450a8a290d6e0ccc12187ed20f628e44328a48839f06b411a81ce907b05240d34751834e295463d883d18c6142c2118891096e31f42638c731aba034c37586f10dde1b7c37481130296039c3b68c5714aa153c28f87511696) (q (ReplayFast.packedGroup 6 0x6c419a87cf11fa07a203bc78902420d2c0d8833308560c8403c807704b6057455b801884bb06c41a5870d01de08fc0d8834b0e1a22740c1825d028607aa6d1d0250c5d260e4c189549b4324ac6d089ee994b06c411e8ca49b43024c4fc4d9f812a023c49d4d9ba1e637026ccd33716890dae175907b06d605323d4c0690f51365e99f847f1cb511d63bd8333068e08fc0d887490bda1434426807907ca1e248d38321019209ec23a4c6398c61bc21b0c5e302b20fec1b0498393062ac263dc091011e2f0a5dec1eb03da16140d9803307ca01f2159cc7b05652cee59d8bbc913b08fc81f4511873647cc2a6889c84ef0c940b182e504ed04ce19780eb023610c406992e1274a1bac37b87830a2204cc6d94d95860a4e526c8d2a31aa9363e0b189ec961f2c3c662c0d101aa294a639c4311989134e6348c61184231cc1df84d29ad316dc6b44cf58a1a33d26b0c3391ac1207e280928283bb00040ee429189fe0a42130c617103d0326064826080bf01dc02f4b2f8a2e2cba440c12311012ef65de8a448933126479281c51e3912667d684991fb5362e06693a494eb02440094271833e3ba20e4c271039113663b2877d09b125860378960847729d411d4b7f8782440a2e9c8590ba51c3e019921a880713dc38741338266100c2424a9b96fe4d0454d4d8988b60aea2d4c70b0b5243aa6c3c045266936169b085be9b07438c629493d927a27226c0c31520e12cee0358b3a9aff060c46644578656115c9cc45a98b5212c2648c177265d158619593b6889f4db4648844f0ac135f677d8e6909063b6a6bdd31d1d5535e626f92169aef1a5c14d4d75845208942cc88589ae74d849184c7998f24c5a115c1b9045535c675380ab1c2519ae21b866a8d1315142a086889adf00148f04d6b800207749974d698b6a187c31291990039359e31886331acb16d40134d61835a08cc9194d5f85d246ba6adc6150b3218d2418c8310b2d0aae2a682aa8c870ef4290931284c3190c1304b2b80d601a45954d598c0631ba6abc66d13591c3e27a870e901f0d24415405f8366017a388c6730e211ce625b86a283f30474074880f026a07ec0fc87389aab0cfc9044d4fa46e470c3164d498dc23702132c3290f9a09926a3c5d5243523661fa908706fa23626a1cd431d1134ee75d8ebf07663ada489c9131a7535161828faa9a873c040ca8e9e9a7f3b0477e819b1d35244e48983b1076e3b3a69ecee91dce0ebc76c4d3b9f663b9a69cc037070915e602680fe879315e41e485f89a2f3b0c77b810f1ca9336668b8cd89a6f02fc8554d3587264c323c2cc490f0a31323faceab0fea3912699c5990b7d34be00280dc9a57150481c918e9893144c6244d29991641ca5d5c32b17551fee28d87fa9a4f0d04927412b8a0209548b68297019a191c0954d25802200149ab4d23a3ea1f82156c5170c061f6438f82ad0e7d34660dc90409a2f12f46504cf587ea0fdc1bf83c3003133c691a90ca99df0f043c84ceda22a0b6a675c5430b7d334e26092028773180c04a83b88a23144492847e38b6e03ba223c2430c1a06c41a38333057e2b2c4168759057a18242234407867a145c2038c4d0d720e240288667098a12aa238c50908e11ace3f186b2998f16dc2f58634998b192c06b4cb382f638a264ecc9d073532b69a290910c6908061278200994b42643ac8ca49953095414e4ca5a3ae279264ec97b19153246648936c9917168c63ed0650451045617281151b4d2fee5fd8a3501aa29b25fdc0d101a62fea63dd27927512cee4d08069167531e60db8018845b1bac11686ee822b034408a4c77849e0aca635cc1f0716306a566c0ed01d62b32631c2332601312e11992c0989303b4336902a98830b745f5422d8efe046c11642918c964bda0d3c33502420d341748255243a249414b92a1253e0a4404181a68fc71bfc3f18c4c98070cd48374bfd85ce45b217bc2f707d524f649e8d6312d52fce07680eb12990ace19c82b28f9f0cd40d887cf0e51069e0d38dc884e30bf413842b385c60aca5f4c0ed2751109629b84250d792f4e9af8c2886d70c1496542b784720daa139c325056e093c0b18667260e09ca5e8c5df15452f36495806f128d2ef6499806d14110976000825c97770b945f74bb582c62a922bec0e906760dca15fc1b110da4e742be8001057d2ece19c817b04112eae6b1806f08ad074619685df1ac601bc37586f123621cfc38d81d08de7046c92a832b0de51d361a286790e992e8e29b80e08e9b0bac3a642b985c60ae25cbc34125b12e36098814c96ff01b49a8418f831e12aa586cb0d125d2d4e49d8d6312d10a96152806b00da2812152cd4f125d04ee28e82a4807f00fc09d4aa996a638aa48acaa920ad0e7e1cf85c0916f0c9c48a4291852222da22cc34508b11da62b8876896c70cf45b14b7d8d162eaa5b8c23d264124862bf8920854b131c152413b8b2a04ea5b5c01b22192d8e0768b7e8ea30d3c645437381a24e921b8c37306e21d422afc55f0ea12d2e83e8cea965f0d0430186b9080e199c9114b0f81a62f9a586cd6312b92bfe4e385df12d1195e0be8657003909760d8825c8c1b01d4306939c829f49040a74af7930e02544eb4aeb930e426c4eb4aa9872644fc16084b0913b2274350414f9886053c554467b8cf649d256fd07d1abe07aa40ac81519f1) (ReplayFast.packedGroup 6 0x59475c8ebd074e3ada4f5c0d318152776035806d002526ae5d68b59186206b48f1495982f62e724a1cc6100d6294a496c101185e227a43bc8771d39231e71b8e29032a389a45fc881075a3bca454ce7f18fe3a52440cd3d076e0eac76e4877832a3a1a3f8c8cd0fe1219619a8ca8907b0a7412a82f29043118c69b47479cfa068476e45938b263f920f8c30303e100563a388a9118e00523c5ce491c9a0ecc728476585c630a23b1c2e318390a5614a868d05e51d1e4548ecf074a3b7227dc09520d2355218dc31b09f50b3616692388c7f15049b145ff997217fc65e8c6505da1d1c65a863f15f203ac1a1851314e621049d28caf019a131c1bc8101113d1d1e6328cb920a21d8c61f833d0e8e32e42ff851b01d232f45398843274a32bc06685090cb2407a3b1c7470bfe319465c82e702922be41a1851b197a19e453985370d46039c32c93a501a632ba3a3ccb9098a32f231fccb9029231922ffccb90bfe3194073814915f203ac65a851d01d230fc65e84c505d619e435388d311aa12bc0e986a30ae613cc96345ff9332319465c814915f229cc1a185fe81fb10dc07e90cf20c2220423785430709172625e8f908abf266406a8a8288e726ec239855f12b111ce2e4854f08e60d0c45f89428b93250c2e489ab01d20cec23985ff81a2146c9d245c99376279c28e847304c60d1428d834313d6131433c82eb0d4e1a8c4a1857301a24e9407390db1ab111ce4f58999137611cc07381310bfe17242a78101123a204c2d883790df2191c4ee877d103e250a239c3430a360bb431f894313ce4e9406680d313ba1964263829b08e61a8c3548583230918fe07480eb13561d1c2a745ff8cce039c09883430a3617242a78101090e27741bc8d8b1285172648e86f90dc20d0c28d89e712864e946ae80cd13ba163e32c93a68abf05244f3448d894621dc27c438da68a23a206bc01301ae12dc26284c716f62dd407585010229035e009848d16ea1d0437586f701ae01fc5bd40d78e821bac28e855f01ce03a459f8679095e10bc325838d01ad157e37b891c891b004c068848d16f60d0c28d93a501ce03a44698679167d12360758515002603441a193a488132dd41c6c4bf16b504e6068863f08cd004e505801313da052450b40638a360d0c2e481388027282c50c8a1b00c604c40094063942e14740318a1a802727b450a80eb071a28444968dab01221bf437d86df0d921b1c2048013141e157c504848d1419157e50b8423071a131c4968a1105d60d84506878b2435004e0098a0c881328544f68a17142236ac37e86c90206283453a8a0e871b285c50d8c131426102450a855f071a2812204ca170a3a018e03184c5140a354c204455f925a0ad437d86c70dd20d0c098847901d612ec2438c490cce282421a883d140d10d61a282eb066209544098c91232d1026507892d056a1bf43648cd114210e361a18063142a284c27f8a1b0842163c5034063942e14740318c151aa6131450d4063942e28445068411125a024428d8423141e0efc1a191190dfa1b24204838d071241b42ff86011036019c03186fb0e761d8c37c87650e0204744108503123610d450985350cce286c2108679140e21945044435897e0dbc2198435242a157c1dd4c15942e0aa45098241141e24b46568a0d06de10647654c13829227b2590cb8102c6305a093c12704820694093824113cd049e9718b21046226140448b8b064a058c515806901a20b9409381c98de21bbc38d8735039130360688fd117bd02ee05d9015024d0a96152806914492f462a09328976f0cfc0478cf121052b667368ec10212394a4b8c2e5132d227e7308e69021e38fa3c6cbd115f11b5650c85df14e513b607580ed15b10d962118634862f0c5c184834706b60c5c03a85d506360c241b2939d03d644c403a84ad8d5e346a1b2c1250242028418b938b00490c5e11e824122564114109823d04820d941a384ad09da0c2418b80451a4a2edc34486830cb248c2276c4ed09ee139484280750baa227c6c683f912e233ec66f82e3167513b6184831720b912b61b2823d06120c5c36a84ad208a34942608054895b13b4279878d09590d961208213047a44ac606400380060d942b3c31b061201d42ea8566981b227c8e18850980f19b4301887905fa42f2600c33304864aa25efc24f01a248aa599ccbf19992b262ba857b0c69274e4e98892947b057c45381428cfb0d2c33e8d7e933326645648c1502922fb2420c51501d621024ccd1531332301c60a8c19068628f404891190df21bf437d86e10dbe1b243638467019a034c60684c715ae375c6988c01166601841998bf7257e08c483d874b17be03a46dc8c13091b19b42464db98a1214741548437274e11bc490c7bd07b22482135c32b04d529165208933148e292c37d8db8943f287c6688a449b73052420d89f29b6f34440cf8cf89b6b03e40a54db19b6a24dc6d889389b6b36d452e841714d536d620c841514bd36c620c8413127509762ea85eb00ea09726d7c4ad22a212ba6d6c6ab0d5a00726d4c2e31339369618191768fdf08c43f781c3038a3c626acc9290cc531f61f291ac969b0a7c63e49b9969a08e44dc4ab79d7602bc7164a558c2e295247ed0530039134e62a8c690122134a2b1cc530ac63142288c39b0b3a144244ec1ad10f11f3e6ac8ba68e1b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14742608437025a1136175867914b61a9a1b0c05103e60c0415b82630de21d9c37586f7025a1dec1758149098e01fc4a78a9915ce438c572842302060d84559921b1ada0dfc03d938b002e03fc0b18a0483e707cc02886ef0efe1bac37b82b7052201fc26141f384c6038415b844d060204b43bd87db03e5178e28e82eb098a19e425781d311aa13cc1284301825a0c0415a82b70dd61bdc0a485e3190a2b9498f89be8bc71cdc3ed8b6300a10c0609e82b50dde1cd445b86af0601130e0a48ae886030adc37887670dd61bdc0a492c5027a253c57382fb80d63fb215bc13d02360bec1688bf5064e270c4a086eb0de21bbc80c82b70dee1d9c39a82b517be22dc127833d258a141c65081610c8e192c357830115da32540d58c8f098621ac64444c397ea1cdc15a8b631936130c21b8521027a0c9c08d850d1802114c4d588f10c0e178c6774941827a0b446e08bf4856f0bec15b877b19410ade4e182d117ea2d6409e80690dde1cd4378871b01a209dc35782b6926f493493e493188362b722aacc590a3a155462e44439b8605f4221487d8bda0d92128c6a304a21a9a096cc5d027a3284651887d16ba0524578834304860cbc28389c5192604b49578061191a1d2428584230bda0d941fb86310b322a8243ec32f0a0e32844e2806919260524096caf110fa04b244bcc5118ae352c62946cb8976034c36592e0910b0ad408082e31cc11c3e1c083870e1e354a43cc4df1f29156628e8558906324c44ee8a348d9f2cac36747d5873615342a587d4903b2a6c5e689508fff3a8423f8e5c8fbf2774536806916c11f5683a800f002220723d5c2e317b11df60c182448e830b944c54721848e27ac51d41f383e6020470241f383e61eaa1aac239002504f65338a69027a28cc3908a63149a29940a489f500fe03ac37c86fb0efa1cec1488b6314c20ad426382eb0ef60d54211810306c22acc90d837f27161e6c03d801701fe227a09eca4d0e8216cc15a83310e42298c5328a6914ce05241768beb13ea288c09e8a5e8e832934532823114ce0524120824313ea288c009800d14bd1ce68d28f4a8e43299439084c514d11c865338a5f0e4227d45268a6914ca14746a983550ef60ad496286fd0d921c04074824314ba24dc28d811d01223344487891b20da288c1c4842f0bfa0d1c0d889e286ab297449b89f50026297c1aa841a8e4329940a48a4c8d771a4c257465b8a6a23fc8a542b59486306c4cf8c310d762e4432d8b391bae1bac37b8149056a2b3a32dc6bb172230c460d899f0cb62b3c15a87ff0df230ac61986e10a16108c2f682431a6218c41b280610b321d2c6bc921b112e185235dcc33186a306c4cf8c3108422f6c6e086eb0dee0524567841b1859196e0a48c3084570f142e7822a864b0e149e2838285fb113423342fb834a270a010c6130afe008422e83c107090b46044806c855b09541a2883084cb481c6d24233864e335a0e8c163025d01b603689e882d717ac0b5865b23d904561988bfc80db279c08a89a900da05344a0850702a20d24415899712e2093c6e0928505461bac40389db0e6e26149008c770cce039c07690550a9d04560a8806d0ef6279a036c9e702a205344a0834903a2199c0368233132e0bac4b789710a0e058c0688dc1250a1bbc126873505aa09dc07386470e720452119c2eb069210844448b5b210a465c2a784670096062c28386ef25fa1dfc3238659245e276a036c1d1029a0d244b789410656046c4d4833d0cda153c4ea823308420cc43c382ed130a08c40d68603029e0ab45d982e302f61bac3908fbf1a621aec310806d049a072a119c96f13522504283866f132d07464b78941046626140938421132e07444d485070cdd0746210899701a225bc08d82eb12e2058c4428507250a3d9c7d382fd05f61e6c33b867303a20c9401389ca846725bc1a081ad029a0d2458789410656046c119887913520bac3ea86b90e821f743ef81790dc21ccc35d86c7049a4b2c168854f01ce40ac4ed8507150a265c06882650d5e09da5adc0cd01a60de44ed4a85872a0de243cc233035a2c3c0bd87410fab180c4ea47418682348c35c47278e821f5442d41cb8a0e1b840e584671a621754066806124ee0fd237fc0951a4e21e439386670dfe3642433c6b10c962a1435887c30a0e369c37586f711ba052443383432232330a358c8dd18121ac460787c3147e0524970899b10ce21f643e86ea967f292c0bd8a2a91b708dc515480783620d1c199824302c207ac4368c0104c249345e2860d1b6e0c8446d8806961f145c4ea4af993ba01b45b2473d98921cf495e48b38c8e1c5e82488b68c7b22cc31e41cb8f9a1c5c19686b52556072a541cd9b213529d611f905e87ab0efc20a83d4917f024c46348819a7a220445f8eda94e741c48394a1b81d603b45684a1981a203545424a17844a34641144a0985ca305a442c1bd246e471c3328ec11e2207147b647ef85564342192c7ef2661097e442825f01fd07261a58cec825f0c940e4812e80db01b44e5806f128101b6036806914e107ce0de8a0903e601a452e4a1596ee058c6074a139c0a042c70348b9941622e2508d0790d3d283e4ee8d9900d2293a506cb0f198a28c2505c5f5006e4e9a2afc99901a2157a504c9dd03e5281e2fd80e10e5e233c7b84a059d0239e40868e5a93db) (ReplayFast.packedGroup 6 0xd3c8388a73193a0a7c636444f81a2034c5964441a296368a21fcd570a9d0d9e2f48367004d03ce07980fa87e31a0c5e98ec6872b0d3c108932486cf36b498840f381e60d9c0a482f286df14ec1b78f1b03863cb21b7c1c1038a3ea21b3c06d01e6022417840f381e60d9c0a4876486cf01b40448301989e0b8460b416d82da13342fd80e10f861c847bb40f386de0c040798145072a052475189bd013a33f475d80b11c1e0d9c18f90251a750d9e04d809d069e04840199105093a0064443843f087611041b38575058d0e561ca86831e7e3b1a1cac0f3013a0c041b7814507e20e541b3813f0aea16fc2cd9258872b02741ca43f1863e0e56812906526750dbe211841101e6021c0368c81011222c460b8b81151e21546e0430181e60c0404e902504820bcc3b28213047e32042118d3b1b1a4c32180c3010a420904179876501e632042118d53063e0d9c154813f0c4a15d41c38b67006635e425a430184820c042118c8086030904079809d20ea1d94179831f06ce18947608c810a3e354c26484610d5e3b12079c0f3060205241208051193a3cfc3418ccd09960e2c66c900886031d94079836f00a20bcc180436f81e60dbc64e82f305fa108c2658ea313da26e41f283e30a5207b21b7c0f300a20d3c11f876505e60c0425e8e2d1d7a132c28f8423028e3aec89388df00f60dba180c0f30d06355c76340f381e609041798765060201b4211834f252e03dc7168ebb13ae0ffc2008eb924ca3b0a180c34f01e60904179929701ce0c042118ebb082e31c21b7c0ad1c1d0c7e75d92531d6d0c061688a8f189e305c170872281e703cc17982f102920b42079c34f252e4c940d8830701e6108c036808914123a8c5f589b881e70d3c94b932503620c1c18a80f301ee31e4694830102920dbc3f282fd063d0dbe1b080151b0a0aa431f43619b1a3d2a18fca070a6a18e4505430180da022450482fd956e3a8a15bc88101f50ad6564838680bb048427c805d028d005600a80fa845b113c07d420f86de03ea0d3c48b09aa1222096c0fb171e308c6358101193a2b342e440fb81f6316c11680fb18b2314c48c812c827b116c485412d8a2e04f4283812d0c8e03ec62c81a70a1226bc08d8c5119e62b5c1df86f10dea136c3b3842f24420f52096c12d041e04f4283832f034e03ec4d78c5918b6314c08184230a3e24c437c86e10f9a34c435a80611a8d08b60d380fb18b2131c62e420f834e03ec62c820f098e04b2107c0fb18b626bc6798c51027a141c62c81a70a12046c6298517082a0efc2b18b43025a34c48d886eb0de2175437b876d0e8a1d9c4988cd1085e0f545cd836d069e08fc236916108de19543278be101de18b453a831f21aa073e1728e0e834f04f407d832f034e0adc62b851318b2083c56e851f18aa046c97086f518b6354c44b41a7827a03ec62a8c59041e2b7406982b7099214ac29784b718ae10c42898501135e046c1978d5d0dd61bc437787830e8a1c6c3bf8c49077a207c1488451056a191c5f0836d034e0ba462d8b4300d208b462883f307e24c6c2ea815900f6073c350801700b22e6c31288b50ea108b607d820f15ba0adc62b8c55027a3574375878318920ad426486ef0efe207c323829117c2069c5a186f10dbe12dc2898501135e08b46dd42b781f626bc09e82b71686316c2aa8c511bae1bc43b38d82856f04f407d832f041e2b7462a812d056e4b8437886ef0dea1d9c39a80fb18b2131409089af027a046c62d855518a233cc629851712363fb421785d50d5e498422182b5116e2f8215bc0fb027a26bc5cd8c5b0aaa314456b86eb0eda3344629420f81f6454a0eec5ed08464eaa07dc2b7029204b40ee80fb056e04f410782fd1a6201841808b2906c22b5c5f88395106e486c2f68998872b077409e80fb15ae2fc415b842317ed0d860ee898c860304f4034898c841f03ec6e0813c83bb077407d813d1a6201840968d5d13822b5c6eb8c8716aa325c41582430bda36920eec13d01f60e540ee82b683e7130428e90370cb5077609685090cb20bb41bc84c7254a24b207dc12d056e07cc37586f701f601fc2f182b70dd61bdc07d807f0dde1dfc374813d02920cbc18084c3096e131c0ee82ed056e052433d8ae9086204f4069833106c2044c12a85b10256039c6928d2d0002165c10782ac83bb0adc0a48ae908620bb4198813d0cf60d841a282550b6204ac69681dc8cf716cc5f482b489871bbc3bf814906020bb435186a9248e0bb40a48331120e0d8412a877b24610d8623c903511090c0609e86470cb2130a07dc30100a20adc262867b06620bb41b082b50cf2095435386bd0a6e4d842cf80fb211a10842de467b856e07cc2f1c14915790d8615b86eb0eda05241b087db08422b94555894f19a22b9a1b0c3610dd50c0637586f700a20c0496282b486030adc26282eb0cf21a9c3518573060216cc35e85370b3e49ec12085bc860319e415b86eb0dee247407388d30bc507ce37586f7060207cc03f805083e70adc0a481f315dd130e40f8ae886c31bdc1b04301856e0c0415a81f30dd61bdc0a48361a58a2bba180c2b70a3a07cc131812d05d6131433c86a30d4e15cc180850b089a13bc2798437258d0c0626282eb0cf21a9c3518573068a098c40284c50cf21a9c35185730cf6198c21482a883e70adc18081f306c2)) (q (ReplayFast.packedGroup 6 0x16860a28a3a84d7090c05989dd010209ac6c68e1104820d6470785a10c5214bc70c83b51c2d16867088e150796386c3128e19002a066c1c98e0a84d709ac12180b313ba020470444cf88323852135c2430166277404083590832383c70a81a1102d02ce12185a1099e09ac0598a9b0a32105c41340b384d6133c2d08093046202cc36d86f721364a2c4fb426b848616840a4826a899f16841218231194e2d7c535832b00d2133c0a48af284d72d9457c8a7106560514068816318c609aa2d0c241144a09040938149155a168443f86ea8b43090c1208dd71635133e04780b3123e1b6c26785e0899701fc37c86e101d6146c1a18243048217941b984670b42132a2f2c2410486004c28d8343144e024420b80428b43033403f86f90dc2034c8dd8b1f15ae2c9442e8b1a899728746eb8b1687f7425c01890c7078601ea0f7c9cf128a277c80e897283bb0ec477a416985da090c3c3830d253e108419982d102d2131c295852f0e7207740f783fb0c66132c328800b0029132e176833305a2131c39c84c50a5e0a643508bbf0b42416c00a43fb8d2e1a442da8299124a050c061923a83df0c346d286350f721a5c14c41dd90fa17b480985b50d0905a616884210ef60bb41218787061a4a7c187880f066605a48f48da503ba142432c86a90d4616d40f788b920464d220f7c4230fb6437431841dd8e72077430341698bda0fec0b486592352181c0f4416987f617b48e486a90d46188c0af93bd020205a46d884ca82d30b4439c81dd0c0e07bc0f483fb23521a8c0af8051097a4a7c0f781e90bca05a41fd80cd177e46a406f8467030e1aa4351916f0dd6188c30b835f139a1bdc7a2934a87f70a6426a865107f60402303ca490f7213521fdc15f07f6050a22bc6070f990be625f875683132b845858b0903122bd44aa84570ef627ec40e8a9f15ae1bc436f841905f1115e0c48af515a61e9c54f85df08ae27ea3d3c24315a60b8c4aa818915ea140c3d3884d156208dc97c9241130638aa426cad31586093c1718807250a27ea3d3c95505da1fb47518237156119be31a8ebb1dd61a643d34189960e255421188550ef6090c2f6884d15a6062497c8ab088af255411c850700d219bc22b8ac3035a1084558485592aa2a7c4fd80691bae1bc436f82f91063255420b8afc90570cac91f48298b464e323b0c625201e0fd236ec32f065a004a26cc86f03b10f5e03785df07ad03ee10780fb09b21d8217bc06b0122105405a86db0dba1bdc37082f7223105562848154881f1474207920285bf158c16f897887772e8411b89b484cb0c3c181826481f70eec07d43b5876a03ea20cc41901f5104e20980fa87670ecc07d44bd897a03ea25cc4b901f50ebe1d780fa875b0eb407d43ab875603ea1d4c3a901f50e9e1d380fa874b0e9407d4391872203ea1c7c38f01f50ede1db80fa85070c9c14143b98a320ee2156c2e705590c6e18e831a9047187c05344fb8a3213ea3f2c235176d13f61938c0c857f08fc15f44a398f62bda1c6d1ad07190b7e11b89ba818f128c063427385be09ca1e9c4fd07a507e619c81f887730d041dc42bf86960afa3eecdad12111f366d688d68f874e8426d46618aea34e226bc0111a5d11be0bb8660881f142428e88d3086e4e9c2d3846f20e6001401043b1876203ea205c40f09ae102a265c4cb1d751e2e86d843713f91e269b091f0897f12fc07d46718ce2229a190c1b106660d1c190419383263a2a3a4ce2d1c4e064c71446cf81f6106425f8ee689b313f426c46b58cda227233dcbaf01f50a9615289dd1635196e1988d730ae618fc2df462f8c5e11ca29dc0f30295129e25084a70575135626a853a8c8702bc71244d589aa227a31cc015236a18ca2f5c6cf1061178e7228e4d015e388a2e4c4831cc116ae11c8b448b1b245c57b895a8ac708dc5d3455589e613bc88184a105b514ee44f8ebd0216391a289cee71c9a042c73345018b56167c00a431f863e03ea26dc91301f51356084810d1c9d133607d878b0f5e208a265cee7021a399a261c10d1cdd122e000907d234a0e2e1ec9312855f0ac415791f683d70e2c07d407780ee07ac0a640778ef6090c1998345028a02242f68055029a282403b8bd50a0e370411b80dd0dd606ac38f8b3283d71dec03b814519762f5441486f10dbe08dc87b8ccc81bb006c94781ea80ef04843bd824306660d140a280d1011206c45658a0900ee037412ec1b10bd6097404d88a481bb06c4199842b0f1207ac472924d00620af406e8e46828b054424581450986069203bc5ed00ed130e3bd8089182d05160a28089067a2f7220bc41701f505160d2808909862cc40a28b8b065e2e34563812102a2090c60285170126180c2c68bff0bda006c26587dd0fc21b8436484670e4203ec20b8baf081a190c60844cb9716180c12183490996304460b836b17ba053c97c44cb989a305c3bd8bdc898702240a28c25171505160d2848b0362054419981f5024e0cbc0448b8d158e0d240908c050a2e305c458907b072a201c5ee88ab064203240a284c30fba1b8469883eb00c21d245ff44c38bfa1ae462686671822148494b84b5013a49920a2cbdd03ea049c1a491e5044e05143859189096a4bc4608448b81122cc407d80690112375c37886df05f2105c60241d181a2141c17281d08913004c09c8b3088a3) (ReplayFast.packedGroup 6 0x254c1fd86031d8638ec77682e505c60ffc4ad894b129a3b843ed91f30869003602c806d0462090412180e50a9e1f6c4eb8987001a25ca072c05900da08c41208243029203940bc847906860824420801281cb11e402c806d084608c412082430292039408189730396261a072c06d0a3a153c274826301ca05e4103894912a612f40f5860304d60e4c9d0915710ee3bfa135c06d1db6131c4ad420780da14742a784e904c6143c0528207039625a407581eb012a38948e08e30840f153c4bf80eb097a07ac103810112ee39a473282d925e1081e1a1892f01d6141c9d193a512ea033408a41cb8a9e03ac0c281cb0202268c171817b25e2398489f8e5c839703ac0c2893b01d606140d685070d4a01fc4c886f906620b9c12a81ca82f325ac4e88955040e2602072c06d0a3a153c25c843102f20394104c2090a9d0396036851d0a9e143c4b4895d01d607ac0728d5484130d0c1048207108224ba104c343108224ea103c0eb030905e6036851d0a9e10c425c894912a6251c0f586030f0a25340bc86eb1aba24aa0bcc34100da14742a7850f0fb21c7c3c186b9041212144ad866702f2039c1ae4185835a355491a8d26826724ec4e38aff175502f64c0892f129225fc27f8515026501660c28059017a023c02e851d067d06161a9835906ae016405e8091011e081c059805d084605242858243048214c425b8b1d144e2e246eb86ef0dd20a045ca826b04aa0614201836102564132140c0e9275102f6140805d017a02cc21182a90fb601640a48241014a38cc20b8a7f014a38cc20b8cc3188a0dde28d88428503017405e80b30fb6081c121823104d628fc9468b3484d7017405984230a161474298835906ae0aa43ed824304820954692863f0e72196c15683a1002906161218241055a4e2c12082ad0b2e061429b82e706620d1402e80b304860ddc12a84230a16100c1fb82550bd2448491840bd80ba052402c805101d602f4080826a817b02f4028805901d60174135c1490482029471240bd81660174211814904860904095835706b21e4c05e826b09ea463422c82cd26321d22135c0b300ba108c1ac850b0486098c1fb862525ad04ae0bb938b10e103fe07684a31435016613580b300ba052412082070846090c1ab835906a60164312812b01fe079c69a801481ff368436e84230a16413427484030a62005407f82d926320a04350858c8257189436e8da11b1a0fbc07fc08708464c34899839305c60adc3a3858d096e14943ed883700a206240f58431158204ac56840598482090c059805d04d605241ac83fb06a60d5c04382070846142c31585e10aea01641fb8d7924360f048c684030a62190489982e30b1a16d46b4869706c6096455d405980ba090412180b304d605241fd84230c5617842ba84cb271600cc846807b1472005c02c858d0fb635a402880ff097a0e1c20b87111436131c73445e1848602cc02e8423048209ac0a483fb0c56132c6d093ab218e0fd41e1938b00f642340178a390b1a1f6c263883101a61332265cd8d0ec10fee21188230c36132c6c683fb07e9132e28584cb07ee0f0430a85a52619132e9c587b52619128e0498aa684d702cc02e81490486128c02887db04d5128e103805d0292128c265870913e1132e2518241048601740a4826b08f208c419882ed0bc24e2c2f282ad09951796080817721821d6a2f0c241048601740a4826b094611e4118837709971c244f789f90d6a27ca251c2430dba090402e814904d611e41038231152a2a4c54e80130a0e247c0308377152e0b8c6034377866202cc02e84230292142c1218241068a095421a840302b20fda135caa50e12280a131cd8d218e079c82642078996098c028851504d6081c121824102c60ddc592426380ba02cc21181490482081c0528263055217ec2658867094638f2135c0b300ba108c12182632632132c103824104d6128c713426b80ba052413544cb8652081c121805d029209045da8ab9154a178450142078c92179426580b300ba05243ed82070202014434280ed0166090c02e842304c64c6430346858652058c2f089f28c931794059805d02921f6c2118207020201441218648899702cc02e81490fb6081c08085e5099602cc028824300ba108c324c263263203ac303c16305ca0d647bc44cb816601740a487db0846081c08085e500a2090c131931904822a9c0b180ed1cb5081e2f2805d029209041188207099627bc097c16305ca03442838069025d132e10380b300ba1f6c19fc4cb00a1081e02e82eb068a179419480b30fb601442118241046206b4303811d067e023c6a687e50df21bf410385fd25be1c940ac862b11361a2c3c992da8c0f017417585e50166090c21182632632052411886071b1e48f2303c1ad0652141c034864927311796059805d0fb601441218013097a04e21bbc33f01d60dcc009426b848202920e7c4170c21017613581cf04c602cc121824102c6004c24482e50e46039c1bb84d701c214341ac8cfd029a0d4c25e8b79086e4a5c290805d01450dde1218013039e0b9439180e704c6122425b835909a909ae0e782630166090c135931906ed17860348c4b2512375a1bbc1cf04620ddc91e426b839e098c05982430c4e0d6491e85d923a6471c39087a31ca5073e16885a08167090c059808104d60d6416889dd039e))) (q (q (ReplayFast.packedGroup 6 0x398434e8e6882cb088c22b412d85fa1d940b28231025a1314028841d0846007c4bd830910fa065c1718b9918d63a4a184c16505fa1074211801f0eca04b410e82dd04622c6423e81fb0a8a096491883090a4a10b20fdcd670fc607ea216c423085a13bc1e084d90b6a16dc34884e98c8a007226cc4f509de108c31c82bb06c910b62858263085911f634b865103f510b614d8297106a0c2c460441d8ac61d940b2812d098a01441188c6f193a105c0f5852f1db104b617e8765043a0594118823704720b8c59b8c27171e1f6c422812c85fb1d9410e841d0cb210b40b28231046e08e41718b37184e2e3c19a81b105fa2b7c9de441d885a1d8c10e82dd26ce1072216c76502ca1314028821d05ba131c9b3819705c623cc748870b18d63b2217ec76302ca1d9410e82dd120e0bf41c0841d87da0b8c61043ed897e10b217ec9070cb222e435480510c4612f49d6421d85ca1eaa0fdc6390c662b24077401f843a14dc118801f0c6a08c40578ee9139a079c20e401f846213a410e80af139a07ec34e869705fa3bbc3578eeb03ce007a0fdc537046213a42db84d9043a02bc4e6931d09f607ec01983850fb6354c02893a10a3e3b64080847d09fd07ee98e84d90462087405789cd1d964eac1d38ed9097a1c2c0288593055207ec1f68bc51a5113ee2da82310c2e441c76583a71db21c2c3e1919b0452147451e8b1889b308c427d426d84da4e9a10ec23109d238cc118821d05fa105c10fc2e3183d087671985370462273410e86330d3a4c7431883b1220e38ba10ecce30a6e08c42e18b571c6e1c2c907819f002a087410f84d91c4d170e30b869925b5164e71480af1d2914de2b1833f0362052c118834f072a051c28f84fb85a213ea27fc6431ccd13ee0b282ef05f913ae04081b1193113a6179876505f9132e11b8ba88947385c1db8e18890b3e7c34985c289033c0c22cc3b51dad10d676983b51dfd10c61d48eda885b083c766440d9d920ed476e44039c22384c1d38e1687f73bc41f7c3ab1dc90fb61dd820f17390f9e76b83a51dc90d8602d8360879f3b5477183a51ddd0f3601983e521750ee611b8a2084d709ac63443a180d617fa1c5c23704722c8a19fc239169d0abe7728efb051f0e9c76b426b841e317a101c2af27420abc135833f1cee466c14787f50b3a41cc00290e91d4a15bc01690651d1a466c72f8eaf002246540a9820307163ad41d090e11d650e2e7468e2b0d2640f430e8eb1045208145ea8bcb0846083c5dc42038b3a41cc00290e91d4a15bc01690651d1a466c72f8eaf19f233dc0a985430ae63acc224820307420e2c75a43a188920ac42ca8637054e1efc3a787130bae0dea101ceaf1d4a080c70683d1038e2d845bb89d9254e1aea1c5c59d20e60014007836122060f9c03e436187b60f12147c2af04d60cfc2ce90652336465467b8cf9051e1a4c252836107160e84621814721ea0d442fa8c808743465467c8cf70b3a41cc00790650742440c2848426874338ac84982290b190e2e21b90d1275d0d861c58868851f3a3472f8e2b23ba3ad446982b1074109ae19f82af068215d41478cf706c209ac01983ed23220e1c1c2843707be13e4881852105523a348cd8e5f1d6a0ac49dc8631236a38ac1d0c3a10d324bd21d0cccd1626313c04a81c917a90d869d082ae84d70d0413582a90a3a4574848426ba77209ac1aed1b50c610cfe157859d0baa15c403a828f0fe64e841a09107067d0d0675483b11d490cfe196829f04d50cb615488790a3a0aec9a242af85023a9c1d38ea52346383415786230eba0f8c19687691d6a11ec2168535196e2a2c035854e865b0e9c75282810eba188c3498eb508f64ee429a8050855f3a9c14083a71d4a468c2ba8e771d5e07b415786931d6a1dd435b8eb0855f0e9c75291a31c1a071c2e08b8123463834211823a85033aa41d58ea684d72734036424d8a3a4c4a121c005070d07f612181fd03fe07ec7bf41fd9e6a07f479c42439ef63e141028f36848313ac1208fe109063faa120c47d0b25082620b8472840f26640e5c0cd1a8106b625e8d7c830b131c90c41338266061476583cf1da106161e683d11dd504ce70d8e1507963842072cee9079e3862006c05904860904118800d01ca25a44bf81ad026503960728343023a003402c82430462072c04a8603040e259c1968185035a22748db82af049a26844e7834505d61bfa103c603012a146c1a1811d00da140c20983bf090210341dc84fb0a9e1dbc36480e70a3a1d0c3f08973085e1ae426287188397003402c8243048225f44ae85df0826072c10386210c4e3c12103ceed0c363baa0e5c00d048201644be8413048625742ef80e50262029403681cb03d610142a782071eb20aa44c09345041e3d52103c06d0c4e18a47af83af130e13147ad41cb84820164121895d001a25f42ef81cb0c4e18a44c38edf072619a42d388251a7e41cc176800502dd072e2fe824100b2090c4ae800d12fa177c03681cb0c4a400c35b93a1130e3c2415484c50b6e2df44c083811ff1072e120800d048618ac4298ed9072641cc6b788a881cb003402c8243048203920bcc14900d9039603680e502922522072c06d01ca05244a940e580da08c40a48951128e104c1df81ad1256177c281882b0e3a0f5a006c05900da090c1208149084602941ac800d1292) (ReplayFast.packedGroup 6 0xbec5f24287820612fc17e41f3820611140a8805701c2034c00f82311ca63574377877f03621abc40f805101f209640f98bee84b30cbc17282f883e71314228911a8207054402b801f069a0484118851f0206096463a8a5301ea31a43ca8be7141a0b9409c91d9096e039c0a380871aa6318420a81f284b3015c08181b10a3e007c118845104b203e466942598462007c02b828700a212f412c8a5102722f9217eca5902722662143c1210447056c3ca8c8301eb0d3418586ab01e9040e11c8057003e08c45a4801304462c9c081825d80a212f45a3825983d6105c64e8ed90a5e3b6a111c13916a223d40aec4bd00a1040e07c867d18861484260829f240503d612e801a80af2e9400f83b90a3e0d3411b8057173a01ac56b86f10dbe040c028815d0776106405a8087028e03d426584c7173e41d40ddc4bd03d63b6a0aec32f069a1b2c073815d028d040e6218087016a10545cf4057974a158c02b80510fb6132a02bcba5003e0ee411b832f0a3e0d3402b814702ba040c1dd415d865e12ec44c8c7305ba4bb45c24103974a147c2b18103099503c60f584171db1015e58c85630bda2e94211801f01ce03d407886cb077623bc67a81bb00ae222a096c52f09a903ce0c88e8a81371ca40a5401f846204b404d80f3003e0574111935d1d7646b475b83b3074a3afc8ca8eb88447096420c822284b3057404d812d18c2293c19782f884470bcc0ae80f3003e021c04d81f30d9e083c34e8ecb04e223da0f9ca5312860cbc42383ea82bb05740f982d105dd07ce079809b025a3aec0bec419082e329a0aec0f3003e026c096823102ba0bcc9ae8ebb00ae106488085ff02fa13040f98eb70c721f1c1d28eb883e72b249c2417d85e6084426a415d81e6007c04d812d098e05741778ebb1d7a10641db83ab0bfe3afc75c85b5053d0576079801f013604b4118865902ba4dcc9ae415d898e03cc04d932304460aa402840f38136057417980f302fa131c177932303e60144111c4bd04624d54145870b21da1a4c0d641f3898e4c8c32c85090462163c21b89111172198414391cb177a0cfc2d581998c5a27744b2417d83e603cc04d823102fa0cfc1c685ff0a5e0fb20bec1f304b2057417980f3013608c40be8b19071a0664262891507da3a5c4ac8c1c833305f40f9825902ba0144118809b16320e34179812d033247cc8e0823725e22e3a0bec15d05e607cc12c809b025a08c40be8051193a066483e9091268a0e0c3168005262a20320ccc19903d631ac62f820f07da19b434a8ed683333b6c764869d11e63b740cc873c82fb03cc0ae82f303e60964177809b046213140be82fd1b86088c0778edb0e1608a48ca937c85fb08c42d583ed18fa41f484893451fba4dec8b8862c84470e346e18ecd01de0ea477b8ef30d6e121477d41f384b2057417982ef01e6104404d823118ea0eec610823916920e3411184c503e64df47668ef30e1610c2111c1b118d201442698c9d01da07ac0c48e651a0a147c1118729008a451a12cc15d05e6026c25f8c75097a0144177817d077608c411c8b49071a370c07781f3086a18b435b815f090107ce3f5862308850576079809b025a08c42978ebd097e10a40ae83bb04722d241c68eb7074e0ed475c8ebf032f1c2c0b2d1950c3a08a20aec0f3013614bc296812d1d7a12f40288429046210dc0ae84cb02ca22e42fa91cb0a8a15d40f9862c82cb05742978231032e15fc0b241979d7a3adc1d383b51d723afc8ca8c8b222505762978ebd0a4e14b40ae865502ca3adc1da8ebf0d161e2a0b2c5270a5a14bc67e82310fd60e143c78037000a383c20780fd015604fc716415d8d524a9433085f481e7109c04dc151013603cc641409b82960594079833f0ac606c428582310242147c1a784510446026c04e815d00f21c34177852f106624840cb822c84470d3c992814682bb03cc2b1816504620cfc0d884510a3e0484285812d013602740ae82230e1a0bbc297821110661b044908051045a491c120422381e6158c0ae816504620cfc0d88451069e147c090850b025a0f6c1f4801b2526238c27c82ef0a5e0844028843b048231d492384b926c90596079833f0ac606c409682310a6e052c04d834f013a11441118079036234ac0cb816484474d7438682ee832f477c5cc903e82cb0adc00a84c7070d03ce1188423003e065c8da80f30fb6217a079c423003e065c024823102ca2c6409682f326ba015c07980a0832f0594211801f0a1604b411882230baa17a403a819705e60fc49ae851d220e0f840f383670a9a0aa432e8835079e0a6c46e41978462059458c8423003e07ec111812d04b24d7488381970c71096600f854d22ea08c417782590ca20bf400a8d8d10190bf634e848510f21912111c1651632108c00f823104460bbc179896d0c6a07ec2db869d216e1c3c9d5422382ca2c6429d8231084618d40cbc423003e0594118812d26ba065c3ed810100a22b347304197a3161f6c58c84230a3e02746a98103106a12742668697053628320b2c231025a108c0b282ef26ba17b4468801b003e0d740a5851f1d763ae467d83ab075a0e9475e8ebf1d6e17cc8744165884608c443e93b10b3205942df82f310e505961188423276221f42cc801f198e065c0388164832f1f6c02884bd0846007c0968799032e03b411b8b8e832f)) (q (ReplayFast.packedGroup 6 0x12fc0ce81910a9e383c1288e0b142a0b0c16088d2839b02545c6852f0276108c040819712ca00346a78e0d1c2e382425e819d0322067c2a78e0f1c16386483290ed090a12c204acb8d0a5e04ec2118081032e259400684110b6602542108e17039a12f425f80870a9e277c11484370859073670182111c0e03a44d64095810204c40528e03012a0cac96286f90dc22d4c3fd8b0c82772e341328423026220b45e2813b0a5e0afa09dcb8d0846104413b81cd04e60d1409d4277971a108c1328bc5026220b400685b302d2061c13b809512fa32cc4d042bf866600340d891e51a522b7c30e822c832f0184132819685230ccc0988beb120a18641b341cd839a24e2139c51b065609cc3fd893b0afa2642139c92f0afa25d2132c29105f22e3421182bf06660034098841102760c3c1a28da504ca2b7c1958623219e03a41718e631cd60ed4031413b86662e34211800d08220d6c297813b061209ca09dc2dd02620bc419580e9253a018c066872f097a153c21b813b06d7433c0aa432b93461fec4bb42f9866604c41a38ca50c32241215fc333127207344c7877717d60afc4d04291971a108c006860d02d205b44e78277882209ce4c387fb13ad065e5c68423001a09dc0cb85b305a203a417192c5253a018c37c80cd097a12fc370854f0476163c49e4197971a108c2f582e504ee0d0c28d800d023a0a4416880e90eee4b143fc8201253a018c11d80130df21bec333854f0e5e12dc5cb87330e7614d4497819704e50b464b089328523018421185eb05ca0034012823b04a30bac293852d0a5e3af425e854f089a19e4277843704a109de5c684230686146c49c896706560a442f580d105ca1ddc13b875305f2268437380eb139204642a784b70a3a10dc22689ce85232e342118291012a108411d4291971a108c4b3800d08ca1be437e872504ee263c2d989a11ac2273c210897c84ef1b846e0893883f3093c17081f8839b271c4c78a8312f902564e3809512f907160e28e08834b03ac031416d866606c45b8834710de21b2097c1b1110e089203bd3b902a20694036807705a205b40a8800d025e01b45908e7704722e020b6c151001a01b40b68665238e1f9c2ec84b715f212240a787b0825f0544097877b277104be0a8812f05a205b447a8051097a1222097c2d100da06942d08239025e01b20b6d3b901920b4439080e102a2119c37886ef0e361cd43bf816d00da0034175877b06d601442d0829116e609dc03485a1001a1abc2c981cd04d23db22c9c5a100ee192c11c8b728abb4a7c3ee420d80fe083437d453b868621021c9c50908c6116c2309352831f0e4c0c74537a272069a27fcd110cbe22aa268c4d11dd511a61ec803708d243a20a7c14f019113f67898f31021a3ca227dc50b228513ae20c85fe86f7131c354402d805a0dea26fcecb1db20e9c77344d9838e3832269d10323e5134676f83a51da10d0669c84690a820d0400790728997491c3c5449d907a0bd223ed343119911de72883ad1c9511d675d8eb707663afa1c7c8611db60e3c71a8e971dee11dc70b43b987ea41345e8883907820e6c1dc801c88af1a746bb444f845a1f242184443a3e6455c8e08f3c88770ecc77544319dfa3b7c1d78ef4885b14743858ce70ab91036216840d1db510b61d783a91d99107677a8ed1076a3bf21cacedf1dea0e9c768425384a60a6c7ce85be86ab0b8c52043418a860df41e24321889e004a02cc059070215fc9a28bfb0e5e1064159ceef0d5e3baa0ccc6af1e0101663908bfb08521cbc0cc8059141906669a29091071a0662072c0e51df9096626e84df098a487a123c3411d55082e33c8848834f165c1d186bc82c70ba432c820a829f03440a2412783d612f40d340c981920542076c4bd022d0326036814d01da07d4093808927722a3c064801314760d540b182bd1ced032651d8329024207d40938347034a0ccc0d888b1072a201c064864b150211d4213825915be114413080148193069409088ab064203240d88a4b14760b840fa8127068e49c4398873716c62a1c2909297013a053c1238cdd14e612d2123c321001203044f290bb1cae4a44123414f8d1e1a6c31e40eda77206945258089147600345c689ff069228ac12788db167e03b4028814f1d1903b607684bd0565069603681a5151e01b400683450f0e28ec3bd801305d60d5415e882e87af14146b191d507ad0fc62a991b925410fa63018093189a1dc433d43d391561e8467c43b98ae200521b3c23d068e06c419990990eb20c5c8eb902f03d221bc902435d87b211a219fc2c724bd0c26199907a85ff0e9c75242fd87fa0ffc7a842bda46e474c97a42878c1a01b49068a8f028a369c66686f106021d9c06e85d505f632ea0a1c14311f909d61a38ca484bb2be461e8b6514e2093c19e84fd037e1bca12cc42b11ca13aa111c6af05f5006e199801b116206c447282bc83e714742628fc68207052c07ac01f0462015c0818151047203d40f98b2704b2004a0f9cb511112097207ac1510206111402b801f024208c40f98a5901ea29443ca851701c228c450682e50652192c11185d50bda216c52787cb0fa21f4c20a86e90e6a1d9c268827505fe0f4a111c4451cae17ec25f84171c9e14bc33741f380ae048400f82310446040c6ae86f50fae1bc43b3828703e617542f6885b17c6) (q (ReplayFast.packedGroup 6 0x1bac37886ef05461b7c3748079016605440a282e1049e034408d82a1277201741a4817d08220604088811900a2039c25b9297010e02e419e92ff0e7e02740d585a911da1eea0bec4172772017439b8647028a0b84068812102fa38540348b7316c61434028852102f24a9421b84e109ae114c68482bb088220420bec79b1c9902ce0a28dc10de21d9c12782e101a208cc28382a127722be4040815101663834111825c80f305146e086ef0dd20b84068812105424ee403c842702a202cc1a48333198e05f40c08e4d0222046402880e107e2039c25b835f23b901e60a893b90bda05146e086ef0dd2141c170824f01a20a0c0b082a30dd60cbc08d805d180207b40c081ab036606c40da807900a2478c47d8bc6830312f408c4179896e04620b6c04920ed02de20b80b682c74b94698415589d611ca09dc9cd0c5d04ce1db8ea881fb0ec473d81911d2103ee1d583b11d9100ee6858d07076e343a00dc01b08e600ec05d80fd00da00ec07d40fd80da04c4021851b135a210c2be92c501d2277c4cd86f90df60aa4370873b0a9e040421f86831ac634c41cb897300c205b415c8986803711cc0bc80fd068601b4021800d0b6600ec05d8505133637049d186eb0a9e1bdc15489df03de1c9c30685d500362baa07ec03b12b503ee0a4895a81b71c441758345098e0524198865904aa16cc1bc816301b6204c1bd82970cee248c36b917d0aba020c45884f71046414a01dc47301fa01b405d800d027600ec0a482ed02d21e1c2d9894d01020b449b38337134a210425f820f0a9e1314795403b827603f405d872f007626944c484bf041e192c22a87810dea370201dc13b00da0034397877b029200ec07d86350c5a025440e896481f7020405d85af212204cc20880950312207425f80fa826704cc05d403b827601b4006872f20f60c143bd808105d60d1407080fd268a0f2401d84c50a5e01143508f990029011634882d505a6012c266403b801a41ec3bd82eb0d521a8c88f86230cf23e6426a854f099a137c83184bd007601141c7413b80da052407e80bb0276254c4a683bf08261dec1eb8946827701b409d84c70292010c15488790a9e12f40758e6908de05dc0aa413b898e00340c640fd80da02ec282817908e6003407e84c70276254c1df8181031b0bb432c8169276a1aa45a5917c830301b44a98517098e142408d894b1b4e1c5c37586470e6e1d145b1842f0a9e11c4229851d09ae436c901867520e504ee036847301fa131c0bc80bb0a0a0cec0218837055221e4287854f213a4e8c37c86e11ac604ec4c8895f0cda1acc38a85fd04ea25d209dc4c70a120034176865926924ed207ec0fd02f211cc0c4833b01d24b1428d93a50df21cbc3708169127903f6036814901fa034c09d816908e504ee17682a101020b8c09d80e9103a383a09dc2ed088a02ec9b3820f1ede24047c4411d8a5e005207ec0fd01761414325871681fb0ddc4a540bb939e02ec4a8851b068603f44c789b112720cc41768473001a1e1c83d830d134203a442193a50352272207ec9cf017625441a1851b023a03f42a7411d8176254423989b10086146c1a1806d0a3a131429889390afa0dcc4d080e704b103f60758373127102ee03681491361023e4ee8b5f00d229aa021cb8d084604740408095008602ec0478347010e00343f585270a5a14bc9c184bd097e03f40078005045604ec4b28ce10452361c27c90651426030c22f840282771fac05587970fbe33e483f40fd971a108c08e80810086021c00680950a5e4e0c25f84bd0a5a149c05d808f026234a46b883af026a02ac3cb87df19f203f49014135884602040068965080638648f282290aea0e0469c859f037216fc1368050823b2e342118095008602ec0478087052214bc5e282be811f02440478a2717622e54962806b0df21b8469840bb812a010c048808f171a108c0068131082216cc08e8a2717622e24068832700d602ec09a83090b1904d611c87e8823b00345c685b3012a010c0488087084604c408b8081023a02ac2f589dd057a2d7c3d48a6a823b108c04089651c3a479411486b7060e0604710818d17d5010e04a84110086206a08bc4471161010e08e8b8d0846025400681310822018414889dd0a36119437d86e900862cec074823b084217ac17087f904024a7408b866700a203345fd84b7086e0dac469404388ca1be437083430a3616cc2f580431b82004a08ec0950822206c0068b8d023a04ec2d98131014a108c04a8411026a0c2471581cd00d629fc3fd8a2e839b08dc5dc4135854a17ac28d84650c2208d437c8d490025047604a8b8d08460cec07481350df21b8420886fd0dbe02e405a81cd0e02047417b86c903f22ee41f486030e2a357465b840b0cce32c41c4853483f302545c6842305ee07e415281691b822e1a0fcc237012904765c68423012a047411b8a24823b146c5c680e9012a047420889dd121e1fec1c481eb145e28a448d81690a3a13142178a1d10c612aa0e6c197144e29ac53f89dd02d228dc19481f8832f01a40358cab16be05a46e08bf882772e3421180950822206c09d8a4700d630da09dc4650dfa1b2450f84650dfa1b2437c86e105ee2e4c30187151aba102c33d866718720e2429a8c3a812b02545c6852f0276108c040819712ca00340e68d4f1c1a009470b8e09097a) (ReplayFast.packedGroup 6 0x2ec107859d204a003c9d0824f23360db41c48d13095e13e433383bd078a33ac345867908da26944e889810672180c28b91e68683409400793a1049e344c68a81ef092a08ac1e285cf068218c2262c473204a4e842ce829f20ca110c1b681f905c20fd48098005001e12ae4de800d00ee14e403d4341801a26f2164cc67083226f2151c22b049e19c41e081d305920072150c8bd049e0d041518007000a41cc43a854107021174150444388863b4477e85750b3a12ac4818384895706e42ba8d151a264e84812824f000a0e1c11a824d07b207ba221ced108863bd41db8eeb1a2a344c2558f09094a13042d391f3068241cc00282a2898306e41ec84d28957110c77a83b71dd616bc68990650956093c2458824895701448e0847f1cd9110e2218235234a16bc8328824888744e474d80c904863bac119897b1c720e7416c91571cda3c2478282b1040a1004622844317850d061a09094848741d41cd8541048512062af847788ee39321fdc1b3019244bc1438697234a0a6c39741799e0603cc77d80c902f23b92079c0f307f63b941d78f0287f712f4028824f01e60fec8328f030902347c750848b032a3a2a1fdcef1055f0edc78140f381e64e8425b824f0f1603cc812919b1ce6042c5df8e5881e712dc24484bd07f63b9468f82af075615d477881f90b7a01442cf8193049e122c75080f304050fee1fd81bf096e122425e8d211a3e3b1c157810f07b23964028931321f1122624493a109123bec2ce919b04ee39cc0858e59177e41ca244cefb097a0abc848827500a10f9e1f38ef088fb07ac637447185ea2334179445f85ea11f41794455a43607ba226c223037246b2223c223122111165df8512884f109c75544418146466c3fa442da0ca04ba149c2f704e60a4c26b44279d4e0ebc75644239c6a07fc77b44219782108471a8ef7080a3b6a210c4bf097a2f2413a8bce883f05dc26a44139dc23b4c1d38ef6881f29e43368a46880f1a5c2db84e887e32b241c243ef97760bd423a43e99cce398c1d98e6a8793277423943b9836a3ab21d4c397035622f21cbd09107020e0c2a08903056d0e3e10784bf1fe90dee20b841301750c96147805101f60adc0d59090851f12f40f58ffe848f091c19240fb89be03ec26f8ecd074a3b6a083c551020d064e14783770b820e3c1bd859f0b361504750839706b220cc763855b03250e5e124824b03620e5c3ae90e9070200dc486855f1cb10e5e13a815c872706c48d1859f0b321d7487491a5000e00140f8926a851f0e3c2cd828f1dc90e3e2cd8efa86f7166c77d837b0b363bc21bdc59b07dd0dde2da86250c5200342a08377044606e44de82b918ce106426f43778c5207bc100800d02950dce404847286d7007407785d2816f146405b433b8b820e7c193899480b701ec040805b05a5091e19d83b7048d0cee19d83ab07623fca19dc33b1fed0d965a7806914b10d2612781ee86770e9c8004247864a0ebc1da8fee81fb091c1b480fd1fb90cb61138b18824b06e409286ec85ef10dc17b432b849e18940d5825119590ca67598eef0162387a193c57305921a8a192c3251fea3fc41d68ffa864b0c947ff83a920150c961d283b32009036e7ce911280ab036c02a4135826a0152187c4fb00a90c061c9805485ff0ee402a4185830a015217cc32d00a9098e131805485ef435c02a424d849a01520f9c1f300a904b6096805485cf103c02a42e38b1e0152170c7db00a90b56826805485a7431c02a42d188e2015215fc87d00a90af643c805485731c3c02a42a994160152151c32500a90a8645c80548523156402a4287906e015206bc0d700a90a0e1b280548503101c02a427791a6015213ac53500a909ce2fa805484db259402a4265a74e015212ed3ab00a909669e3805484a3354c02a424f8a3a015211dc52300a908d626080548467131c02a422b898a0152111c50900a9080628f80548293052402a41f9884601520f7c53100a907462968054839b14ac02a41bf8a4e01520dcc50b00a906d675583b51d4906ce292805483570aa402a41a98b3a2d320c6cd89243106062b5805482fb3b5c77883b31e0505e61d68ef082bf01bc49a415185ce1cba0a7c5fb1a3a33a450c86b0829b000418c869d0d2e0a5a0a2c41926b5047675f83af1d7104460b684f881bb047402a40c98a5e0152059c6bf109620fa051ceab05fe3a9a044c67324e901e63bc841e80ef356c318406d85023aaa02ac06d029a01540448077019201e40518b3d01662db2051c239019201a40e8814480f303240a285071b4e1bac08d807700aa1b740448301189e2e04127864d00d20cf439f81bf03a1017690285b90c69015602a8077029901560a8808900aa0bc4088830111624ee40a8805d17aa029458082371e9101569dc815100aa0ccc044805d019205342d0814f0a0e37041a482e50dde1ba40af80dd030206cc0d887230232014407384bf0a42051c03c80a3188e0124408415f811216840648dc10dde1ba4172814f02be0604028415f811216849dc80c90a0e370437a87d70baa4b44323814d0e4e1bbc37482e5029e14840bc815f00f21a7c3c58c4682c30e94732411182a2022418093b9066601741a485a101920c9c6e0811b0a0e313c375864d067a093c0b0873f0356300414340b3828a034419785071b82093c17082330506))))) (q (q (q (ReplayFast.packedGroup 6 0xfa408cc5790202096c82c410b81e2025c0068235029208cc0854097846a0324027805d002a03c40a48233027a00548e0810b07d1017602e80f10466170400682350192013c08c85bf0a02167418f895706ea025c1d2854880bb08d4064804f00ba04662b8857300464e8435783ce80bb017407882330b8200340a480c9009e08d42df919316ce140408c86bd00a2040456d836902a305847314119819203c411985c1001a16fc2cc804f0a0201740a48119031a4ec42c5868702a10636280938b216a08a40a84119846a08cc07883510b7e03240278b670b8200342cc863100ba052425b87ef05e2166428082dd0b8200340c680cd08de046416d86e5062a09ec37b9249268e2734575895a831b14047c988530b1602940a8c58d155101760788351046617040068149046a032402785770f6e4ce42df85010b3218c42ea81e700ea06340b8805d0b1605dc0289347139a0544151418d851a076c7c9885281e303c411a93a1019208cc0ea40f18192013c1198235002a0fbc07884750eca06341a6814a831b095489c9059204103c60648233009e0fbc00a82f302960d3415340ef80362512027c23508c603c40648149036607040ee80ef009e0d640c6846108b608cc1598301082e333a180cd091dde341c15d82b0856705543e482b285631abc011418d86fe05dc0aa8c9e809f03c406481b3029207040ee80ef046a08cc027837f02ee05540858e66809f06cc230818d220e008c256804f04c3116c11184f90be63e5a0c6c0f1019206cc0a481c103ba03bc11a846100a208cc4618329004a042c3578b15004636cc37d87c90dd20634076830b05ba0c4c1ad40ef801a18d456486330baa441c03a89cd23ae0e140c686ab01de02920eec1c101e205240d980c9046617042ba90fb001a152c2cc859f0c62441c4e681dd06fe4d1c13085f883bb175403a8fa3031a0c7492480a4838303c40a481b3019208d4028823302a207742e0857521f600345b385990c6217548838075054605dc7d1818d27620702151ce6f0d6e39ca0eec0f101920774239826f801a18ca0eec23301e208d4028814902a203240ee8177105209bc6818d0f075a341a137c1b3019203c41198473001a18d41f891070bda06340e0c973115633e40e08ce083bb399c73583ad22ae39920a8c0eb12b503c606481dd046a08cc07881d905ea2eec13740f1846603c41798765137a31c420b8eba81e30a8c0ee846308c208cc12a80f1053a320c6c6800102a20afa078c23500a208cc18180f1054f08d489c82d923822332151c46308c208cc83e82a305ea0bcc4328081137a319c4ee84ce854708cc18081dd046a2eec83e826fa61a44e4134cebb1d720eb475f425398ce26f420c8a3883bb08cc87e81d5846a054e078805082a336340ea8c03029503c663880f11379051663889bd082e28e209ed1570c65043e04b8ea88217336c0758b14819f067473d40979d4a0e94753406f8e5e115c264402d83da0dbc4b9402380de00b476f80971dd60eac77a810b09a2008c01990e9046a08cc087402380de00b476f80971dd60eac77a80cf004608d4087c05103d6275a011c023012e486c0678d7900de00b4268810b1dbe3bac1d58ef5225e394c874810f027a26f40a48151090a433c25a413d805a025c26880cf00de042c76f8eeb07563bd48978e530e5e4694129410f812e033c0168edf1dd60eac2648ef4819f01bc016809709a2042c76f8eeb07563bd48978e530d3a0fea037c023037200b404b84d102163b7c77583ab1dea44bc037822b04661a7434b869100a246948748ec105363c1c78484831d0a00cc1348e6d1af20fdc4cc88df078216d41b1406f812e3bac011802d09a2042c76f83ab1dea3454689806f006643a409e81b3220901be04b8eeb082e00b4268810b1dbe0eac77a912f1c3602b40588e391d5e01bc874823518e205241ac93cf15b101be8eb8065829231c2011c02d012e13440858edf1dd60eac77a912f1ca641f47d1909102aa3a14011803308c208d41198e1b00a23c1c1c8856d04de019420c80b11d5e00346334065817636c40a980cf00de0194361870702cd042e04b802d1dbe3bac1d68efc8157006c4954097805a03241ca84310aea025c05586931e121dd41de40ab805a032405581f90b8210c2055c097005a032421883950aea3bd476f90911f3e3c2413a847b00a1025e76080c91dea00b421883951a2a344c0878e53037e01de2348660805b110c1b6802d083a0324016844308763bf2016d3a10b3a0a7c8cd844306da025c03b8e39028a0744016810b0c52386c0558eae8217170421482a307f100b68128077001e466c7368ef5005a44040858e52805b01dc221859d1a2a4e840a281d1233639b48328d13078e07e41ed85c122063c248478e9b0562165477a8e850ade077478382a708921efc3a7802c83bb1a640868ec0828b077477540778886025c9d0859d053e0db4064822b0b8201dc1fa89cd001a051463340779a2607349d0824f0886032468a848f09f2167411585c1204a001414f906506da0ce48098341001a01dc29c805a8683025c06493a1045631c420b8eea8673003c67583c4812f4094221836d067206e40e881cd01762f1404b83b11dd50ce6262847320ca0d04208861d0c5203240b283392742127c78483bd8d6e3c1219cc4431a2a) (ReplayFast.packedGroup 6 0xac0a880c907d1016607883e6806f00ac022822b04660324028803706f626cc20c8c5e806f3b6476581eb04d500ae119809f019200ac8489367212a016423b402b80560564064809f046604ac01b862a82570564064809f046604ac01bc037243104ae0ac8233234a4c3401580c902b218d411581cd036604ac11981fb842a169430a84970a860cfa015c09f019205640958233234a01140fe80370c260a6c9bc90ab04ae1ce4185914918de08240154037806e07ea0fec23301c2032404f815903f700a40634159813e08cc8d2804504561a44897845700a205648ef81fb0d6e11f477241fb8abe39520acc5b5008a08ac0ac823321d200cc89791a508ae1a4434b81cd019207ec46f813f03fa18944e683fb0e82391a0fec3f71af20f041b141fb808a08ac0ac8051225e08cc8d284570d2206cc064809f03fa08741a682d7028e24a4934910b03f507f676385c91d710566022814a82570114038409f845608cc1214045845608cc095824302b20114064809f07d10566095815184564e820a7cc9f1c920ecc728409f813e00340a4822b00a213b4115812b046614dc288412b813e00340228149019208ac119812b002a1a441f3805101e205345d184ec829b054473340f1863e327c07881508257027c0068045029203241158233234a04ac8978457193e0144104855f1c7e03ac581412b8466469402280c9018e02f623580e121560cc495d409f808a0324119809f017a031c00a80e108d646949da40bd813e08ac89c933a813f08ac9d08691008a0524064822b046602f40708c9f013e04ac8748005029a053c84680b2829f0d1c1ad83071b2a4c5a0a6c005027504ae0708051021e0f9c18f80f1033a396a078c4830212392a04fc0e114f616e40ec91c3000e001408788b1013e13349c3872e817b08ac34b8051039a06cc0228149019208cc25b83310b661e1c9da814d061a0c441a38577234a0a646b9892523b60f3c061816901be13b427c85bd22de1abc2a58599004617c40fe83e1139a02f2022c0c9045608cc0a48177020202141a2814f0232005434b85b1045603240a4814f02020d1408c80150d2e0f3c078804513a60ac2022c149029e08ac0808345046605dc04280c9001a41ec3bd830520b2005408780450e5e08e419040f18292053c1158101068a0324078800d20f61dec182812b20b20b541fa801509de0f040ac85b5080d03c60a4814f045604041198177010a032412988b10612223c3c980f10d2e443c1e7831f04b60794158425b87ea1d7c2af8a390e920b947028209015a2642129c22b02560bfa0a7c22b02ee08cc874814e847b07ac20b80c91db107de7278e51075e392a0f4cebb158a3b9a0eece691cc60ed473541a7849e1a9c35486750cf211ac2bf8dad09aa433c01040d9846a136c11682f701b209cc15584d720e503661398653086e08d4111916101b22244335824f03f217041169065038e075427c86ad1b5a320c0a481f70732069c830827683ab343c68583b519fd071e1e083c3003a0e6400c41c1846a093c26541af91c2260a0ccc60f0a9d0616052816782ce0ccc1a38317047a06c43ac8599030a332c52a9066830b06c411e83470fda2dc48af8b6a82cf02948eb89e502c30ccc11e81b103d2000421585d5068e409c5b8414f819200a2072c4831cd60eb473340c788ee09a464f81091cd60eb47324079937a105c638402981e200a402780970936208423b80f9045646940a581150abe01640ed800d0372053c1ee84b3092500a6078804f012e031c41491a500523ba473f88a903420b04134402981e2013c04b80c7105246940148edd1cfa1d1c0ca826905823a4a014c0f102c2008c063882900a2013c04b882108ee13248d281eb075a3a0c0148569030a09a41338199118a184c70c80e50012071c0d781671c6e1c14056807883331a840c6c2cf2619061602781610046132434d819882c303c402780971042031c4148477036607342649345030a441c2bd83dd0b9600240bb8083035e04840a4805102c20ba439789cd0382186c23e41618d42232c3ce413b8276475c1c1413ba3ae42d40509219061d031e02780f1073a025c8d284c9018e184c90c8821027618ac240413b85d20a6a063c0f1009e0e7426481b3039a025c8d28009006600dc0bb81af0242052409d818d268a15ec1ee816109f21e7406386a0831b0ba4160818d038222a446383ad015a38620e0ce131db202b4718418d8e5e11da0adc24b0aae092209dc62b0276092c124815b0901058618c830b09ea1ab46d6868d010616b496382c10d4103b602784c8812f03c4027809711be04042648613070e0524028839d1042039c34486a105ba05e407686e50dd211dc3c181610cda30820b0c0d31892291204bc04f01e208ac24d8161012e46940e090cf0c264864108818d1042076c23989cd03aa0d6414d41db801a0a0a0eac9cd001a12020e0c149027e06364de82f30eca44ca0b0d1a507060e0400290cf0a8243ac0a482f304a5025e02780f1234a113446291ad07be439c04b822b0216124c2b386d10e05042e18c830b053a053a04bc04f21ce06cc01983870a8a429c8d688c5234a040426481210292441434483190616025c35040f1873a005204bc29505dd017668883b31a01013e11a804f019203c40a4805d002a025c1ac83530216)) (q (ReplayFast.packedGroup 6 0x2541508313063a1ef40d1832d19f102560e880c90086004c100812103f203fc3118095204a466c8ca93a10b3a003c0028bc5028e310c6d283130186440c1e285530d021a4c58c89a681871e2c25780c31632110207fc1d10192010c0098165026a12f4028814301fe03cc0cc80f722961adc21a41998402051c1a7819881ff004c09081f90b4e440c83980ff001e17343164199897a014425f83b923ba0eea0a1d1b5114608cc21a413581920ee4832937c8213188c0fc8105002608042db81092612028c0a18b1880870524009c1f90026052c0068043026a03240da87eb068e06640d88333085a2b7c1164199810220740b4ce191c2e33841d783b51c260a8470841358192052c021801303f2188c08281990856207400681a90b5e05a47d18e1723ae12f409a4199905a426404041698856207420141659a2234041da8d0c8213093c00b81f9020a06a42db85b526120daa07fc1f92296003c8494095a0ca18a40b2408f887a0daa037c1031379004e009806f012a052a037c14b03f202ac009c1f9011e02940a5800d00863684084806b01fe02040378e0d1c3a07fc5498aaf0bbe004a07fc0c903a206fc0a5800d011e07e419980ff097a12fc2c68199035e05a4184843706362b7c17b84d702fb418405640ff8192052c02180fe811f052c052817d1c0606d4021808f071207e40de8aad00d627ba0dec04303f2207420881bd00d62bcc301850708161dbc3708da7157e05a457d41bd93ee27e466887730dc608dc05c408f811e06d60a581f9008602aa047c17d014a38c40da80a503f2380c83e81bd1c6e041431186291c7607b40478603054906f605283af019238d20bec1f9014a2f146728ce302fa38c40de8c7d234600cc71b83af1c6a08ec13041bd83f202945e2817d036b03240a7417d99c633940fc82a120e641d48128e2f0a9638dc1b083b504b238d2009c01302fa2ab454993c305f505f630180931e15004e00989ef0e5627da07fc0a503f234346858e35089600349c180810b1a05a43bd89371492393c734817d01fe0b9c0cc40e381c610a40af92470d6e12220afc4db07520ada071c1b902be038c0da85fd0496320c4578233248e3bcc25e84bf00a2225463a41b581c611cc0da9247046506d60818eac81c716bc0718473037a040c0da41bd87ca0f643a581031d56109c25e906500a2093c40a92cd26264692071c5890b5e087c01185c703720f1c2fe8249049607d40de88af1192320c3d287ad0d6e181407980e307ca0f6411e8243037706ec028424384960d7c33c857f0b0620cc6e6833505dd08f683291f3094a127c45184ff09f20c440ad40e38b5e10348f985a707460d7c33c889520e64dfc07182ef09a9087e23983e3047a040c10f423d8bfa092c45785ef190608cc923835f23e608b2119c6b701e703cc77d422fa0ca198c2a0829f02b609241a582ee845715344568670843f0ee43f980a2816f005c4198359041e02dc34f867905dd083e0a582ef027e310a05bc39f23be06e400b883322560d6412481b108e608c425881d30b3a0a7c832872d07f208bc0308337069e2b8c05b8c6e83fb005c12e41fb802e0c2c401829c833f10047a6419787fa10147a7417d835e034c06a8da11b3e28720bcc2451325057e0f781598402052a0a8c657051209f4878414f9c5e38d41d38e308257283c05d815f12c504265798093155903c615783b708fe39aa044c8a90112231a072c0791151031670b8e150756384a060c01701b502fe7708eed07563bda056c24f1b5d027e10789b4811302b4251406f83f22074136404586f6006e00d80450832317c0a48af2808b254c0a489b2803704c40a5801b02aa36c420c8cab008a1be437081971a610116006891d00fe4b1407380510e9a30da00dc9b3003624ea00bc0c9002e1a5434e804502fa02240378a6f07661adc769406f8456455c03740898456011406480170d3a01bc34a817d22ae1adc77f406f802e1a7406e80458466005c34e80c90d2a08ac1218179234a00a404486b700de340c73e8edd1dc206cc0cf8ea70f8201149e4408980b201be072805080b3200473e404ba59a1eec73e83ad1d0501160dc81fa806f08040a3403584e23aa2015ca7d19820cbc3ab4017819200dc115801700564e8418f804500a236a411e821e802f022400b8059009608ac062802b006e4e8434b83cf063e01143488035037208cc35780231aca1d7c2f6885704be043c27780f5033a0fcc13190e700de3902044c03700b2167c015822b27421a5c1e7889305610166015822b006e4e8400b831f0d221a5c01a8045046601640449085214e027c1728bec813f06e42da8d6520260d8a02cc02b006e1a4434b8035008a08cc186834b00b2429c04f824908e6158c087409f806e1a4401a81b9005616d46b29013080d016642b89b7121617b43128b19021d005e015822b006e4e8418f86910d2e0114119805100b2027c017814b01c2037c6e48017018201ec19a8da9003e0a5c807810e813f08ac01b93a100560534348805107ce120c01a83f51b261adc7704037805608ac119801508ea0e741f48109029e2efc83a4035839a02fc1158037046600d409082010fa900d601a809f045600dc02291f322720b5c5668050817f032401b822b00564e8402e8d08806b0e7401b4019817e00d400c409f806e) (ReplayFast.packedGroup 6 0x4194124815b01630d3c0a54075807606e403a80890b064694823804f08a9022603a9065037202bc04491c1073a0d22057d1f305b20d22044c8a90c560824044933f0522050a044c017199d01d683281b907ba15ec2e28075002e013c87781351006042a03ad0650b8a22a42ea8075220e4cfc1db8d11015e02c44bd91f3011203c42a740b1876e344417c40af894e470201dd06507a600ec2ea83e307ba15ec03a80af007205cc8d285e7009e09342d380b1238201440788926815f41941e981b9259a1eec09a81331d0500ee832803b015e249c4069065267600e48d286d31622013c13280b123e647040a1c0f100a102be05790652676004c3c78143234a00e40b986d3162214a40278da505a20994273897b23822d5c0a38372828702bc3c783d9002641941e9883b259a07b40a18c9d0452093c989838723ae052407a847282874b341c58472815f41941e985410b0615fc14f883b259a2aa411480af0026130406482df02921a7c2c640afa59a22a4057862e807741948da8b570076150c2c192cd028622a40578ac908e5050e2d180130c1500ee8a580050022455c127906507a60e1c0e39313046a00ec3c78024801715ec005413ba1fa04746ce4135802e013c26491a510761252099c0b1076e249a058d37d01623f62098c0170b7d04b69cb8e7703423ab2095c4151d75047600b82508213126c0804105817617fa06fd08b23ae037a062c14923ad02ee0958105001a031405d811d0b3a409414f8108823b003408e826e80fb088c03e412b820a0034062801b008a0c9476c8017009e32b400a812b0c623bb42b884050b7e38cc4298149030904ae02280c5020a006c1928017009e0034656801501b63bbc6c982b0823b46d48a58109978a2732082cc6701ff031405d85ff01ab035404f805081ab005c25e8ee701a3105c00d40c5802617fa061c33105da0d1412a86791abe082c3c48804816304cc755406da67e39ac23f8f0280cb19dc353406384a2057a00dc01300ca005c04f809500364e848ab83a904de0564128401b80ca006c04f8095002e014400980630b6e01b41cb937121d20ae412880050c4a080409d89cd13a214ec4a9406d80ca005c00d809f012a018c0288013057a0a1c28782010296003403684bd1dce030c022837f0161030e4a980c3034902c66bd80b1014a059c86280c48187088c00b895301d60d0c17293a50396264204ac0170026025204fc017002606ac1708397008a027c0af8013204a466c222409f802e004c07d401b8036019204ac7c301f5018e0098017056d006e03180170026052c1008251050e006a031c013002e0af4006814913f2027c02880eb097a025406680c314ee088c6a08a3705ca018a061c0d5146e16cc3c3840f066e121a04fc017002606ac170801b94ee29ac1cb801b071d02665df817c812b05244fc80eb097a0832032ca7f18e20034009832f012a275c03280990df2033406886e118120fac6558dd716de05ac9d88d33057d026603286f90dc2119a032c013012a06ac664806500fe2c1204acc7119860cbc4eb800d00ca4b8437586f7012a16cc07080d3160a004c23280870bc5025658292c5188901f602781ee80a705240804047868a406c83d40439dee130c761403d8852004e06481f9002600f40068043097a014425f8621012a04ac11f8047137a26cc4da897911ea180c82b899d02f63a72023c1f9007a004c0068043097e12f40288095025608fc09086290c4e008c35786210402250c473843711ea063c04c83d100d601f4023835500a5026660e8b9d18be05ec3018e9c812b00f400681f9008612f402884bf0c4e18a4009812102d22f1404081df03c608fc85f8c43030e025449a8a51117e288204ac00d0462004c10081f9082234c40b186eb017626cc4da89790fb21db41df8437165d01f60fc8629045a41f40098201024213fc9868d430afe1dac0e8838504ea480c003868f058a1232029cecf1d223b5475b81951cf60a3436988f905dd011e83284ff0541010e01e800d03f2010c0958043007a189c01186291de6188477b800d03f208fc023907d045a3b3483283d11d2e319c0cd8ebd00a638d41028b9c80a700346ee88a30da62842023c03d047e18a40fc80531bba4cfc8328047045a295c0c54053807a189c021806103e23a0411f8629002608040a3933f1de614cc0d08ebc808700f468686270c52004c100812103f2385c5e2808103be075c11f81e3217e4cfc0c382cd202100f60098131024207e402180c9012a027c7558edb018604143118ef7004603fc084811d1c2e468c01e8053005e01f420281eb1c6a014409f8ddd096204b48c48a8c80fb03d44d94053978a493477b8edb1d5642ec43d8751029e108c2028b9e807b2f1477b8edb1d5600c485d807d1176053c7a280530b22101401e87b30db2026208ec06107a207b483e8ecc821303d405d40ff83f2032404f8043010204ac70b40c38192025404f81f9045a41f4145409f812a032404f81f903a2010c00981210186020409581688187109c07a822d097a0144100838d240610dc07c831b1b522b7c19a82ef0239027e02181f9097a014404a80c90026030c05180f5017626f42da85b7021213bc88b81f31f3e1a2c6d48273013e3ada061c1f921223e8c2ba82750552166c29e4095a0ca010c009812103f2))) (q (q (ReplayFast.packedGroup 6 0x22a41fe83ad1dfd00c63b282f304d1007e00c800d009e469401885a5003d00c600d8003002e22a420b89bc803f08543e08615000a150c1c340198006013c8d280010c6600642d2880a8033012c1b44003809e005c000801f0062004c00d80030292003401c90e921f6475c2cf859915520da420080191d6100e60188003001a006c009801f002e000401c915f004e140402e4039800200c4009804f01820ac41e740038062004c00b80010006187c2cc802da1f601bc087400380620074127804f0026007c00b8001007243ec9b8859f0b36000c3128d79028a04c425a40038062005c01c90fb0b36167c02790e9000a001c8979371003a093c060801b0026007c000800307a602cc1b482f305ea127420b933d2686351411390a701f202a415d8aa907fe00b201cc031003a093c00d8013003e005c0008039021e017428080271216013417982c321da12d202ec10f06d2017473e81911d2501761fe83a51da5013618f80cf033a39fc1d28e7c807300c4000804f0182004c1e786250561007e00b85c1003e15dc02780170002004c011801d234a2d9c0f385ed0c4a093c08782d502e205cc27784b500de05242d990ce803f013c2ea801f201e00c4009936a8063005c2e0401f8baa005c2e08577002e004c8c3401d802e03b200cc7c50322161c7a084011f85002e0818472800341940058039003a007c02e933b001a006400091f30736470402881490a820b5c25e904707ea03240854019a0ca4cec00686d703c200145e89072800300e4832801d00ba4cec0058001009e032444783f50062016a000c01f00da00e400e805d001641944288001037200643538b7f127d0066832933b06ae093c006800101b201d4254804d094203cc092801901371adc68b407589aa010c0708bbf04fe2b545b8863f20e501b600f803920ca007402e933b001a2144000800b22ae452c026806d05262efc26a406da296001400891570372125481c81c680bb007c1ac801f00720174002914b00ea03140364075802609ba036d065029234a4036405d803e00e402e906506a2052415f812f014a01b61b98b5680bb007400f8039001641940b7817323c20bb42a0839b20e603649c583f5002603241dc8cd526f9007e00e80390016419400f805d00da0b641ce82d70eca032423a406d801600e400e801f01fa0176832933b0372005c26d8013049607840ef83f9078201748f986a680bb005c49f401f803a00e400581b900ba005c26d8075002601b404d80a1003e07840ef83f9041e074c34780b6803f005c03a84db00260ee4216834b003d02860b888a102dd026e00b84db002601d400082e904f2026c125801f077101b600b84db00260004832907512f6455c1cd8c9d000a15442a0824b013605d202ec00b00ba03b405887c280bb0bcc6da801d05ea09e417980010072002c83281b900ba075426d8075002602bc1a5867d114619fc8a4811080bb0bcc06c906505b211c4057834d0192029402e858d16ad01764478244803b00e4832801d01420b641ce805d261a0bcc23880af069a03c202ec0a10292002c01c801d00da41940dc930d10760324454805d092a05b446383590b1a0d1c09d8c8b004e076a050c00b00720074832930d09b604cc0098359026a0d1c0a4813b053e012405081b720e104ee8328c8b0452089481c8858826b41940a480f1814a03c2088d065022204d488181c905b6360414f413583a605b450b4111849e013425081111a5104ce0058039003a03f2098cdb505e503f626d80b18026320a057c34b08e101d626d801304920b7c1dc406da0ca47cc8e080ed00d9007601c800b20ca005c00e91f3238201b602881dd267e01b423f8458803b005c01c800b20ca0b8400e85a300ea4c3499f835901c610d203ac03920ca203200ec2e1015e005c01c800b20ca06e4839829f1b5a007441d930d009a231c1e0910301620ee403a80a70ba208940e48347003f007c23940b19b5a00741e0824d05c2005c8958359115e092434f821902a2198a057c039001641942a0839b053e0b8498688c7207201d489583590bce4dfc2c28323045d01d600b8229015e0ee201cd06527421674127829f007615dc01c801323be170400b807501662aa40d48fdd040602be16f814906e501d62b980170026477c419835902b602c483c403b8b7e04742de40398016409400280112742466c83281b900721cb416981fd038e17042b9800d04e602bc5df845f028900e68128005001e167414f906501fa0da400b81310b82150c2b8801b07ea105c255400b80164e84127813a8017419401d80390b46455c8a5800b000a01d4099883b261a04d41c3835920724194454915705c201e209ac24f06fa236421b8dad220904ce2c191a5208e236203ad14b000a455c127906500ea469424588510da62c44132407582fe0f64009914b000a455c832883b049a40e41c340398076419403a803901924cfc09991f32382014403687ff032a365c7454133a0ca20ec98683e507c60f6400981b9049e44ac0f8835902b63734182829f0a820c2c12684f9070e155498682ef261a243419a81b11b9a37740a482ed01e31634463403980ea0f6401d8001234a160c01c81d902e6013c457801d0b4e03c4127824d11fe2232078c04f0026470402880f1029214dc25e810b89da39a2078c97b0026) (ReplayFast.packedGroup 6 0x16ec318400980160d3c0098029006e002410982210c6500260028007002600546c6801701c9001e002801d009e005c005801320ca0b6424d814b069e00dc00c87f1013a46d414f8765204a15043198475070236340444005801608fc0d88077029600440048007000a002c11f804f002e004c0079081195a00cc959400f801608fc009800e8023002c11f804f002e004c15a800f821e03d44de4005803a093c005800f002200140a580730ff901de228814a80eb13bc047406f80160b748618764809b004c1798765009901b67198ed9080a3bb2034c9450ac2277a02cd0fb00b2424200cc2f3069a11c2005c0190026002c100807d00d226f400b811d01fe015c1f689b480af000c00b90910ed61aa200cc00b0402015c08e80010a8a153424b85bf00d2004c00c405780ae004c06a4057801601a402b801300da0b24754406d80d202ec4738013099e01a412280bb00262f140f181df03ae0794037806d05ea2eec095801a80df2ea4179818725a630a2036c00b0402004c12a906f09c6342468a81ef0796013c68087b903f501a60a4800b8016052a00cd28702f1002e00c800b013e029400d8013082e163471940198016027c00d80ef014a16344c380010c06125c71d400b80a212f4009801d001a007c76d93a10279000e00b806900da0adc00582ed002e01b4034822d03b200f41f2814907c610c41ac80750005002e01e801300160064037400385da005c0368069045a076400983591332000c03d4019802e01b4034822d07b200ac0058019097a014412686ad112901be25f8c74801701b403482dd001606fc01e801314b2005c11683e307b234340158013065e1d5c63a9313006a0142005c00b002e01b40348359007a08b400983e500ed002e00b806d00d208b400983cd00160bb40ec806f007a0f8c0a480750932266403dc0d7154501be1ac800b802e01b4034822d079a00ac0378013007a0f8c03d80a10016085c12588831b99002e11683e30a52002a050cd0d0056004c182830322920a14005407b802e01a4036806f007a08b40ec800b04264cfa005c22d002601d4005406f80de004c0368069002e01ec0524035802e00ac01a822c80df004c0368069002e08b401e83e500ee0d64037407b829201ba03bd38308e501d61f18a8880df092416f842680db01b4037801307360164214406f80da01bc02c839a80df005c034815e80db093c03480170456027c000842902bd01a603489b700da0004214406d802e01a4349806f00a24e8403680e3035a0bac029406f857a093c4fe829080db477c00b93a1017d01a603480d1002e004c04f801b00a24e84147406980d201442398017003e4e8425e8eda80d3027c239405d819a0b8a02cc54d0001013600d804d1fbe065c7f4404d85fa067c7f1404b803631ba01cd123000100be017939b00f500c61048cce803309d402880cb04460adc009802b045a06fc00c803107b210a200cc2b7037e09d40288013005608b434f8c83029212f4686803906ba0adc13a869f0026320c0a4803905a210e400c403980a212f46be8ef902ee1abc22740318c7615fc27c845d058d00ae6878d03075e342a012c22d01920074123401f80a207ac00d40038006070c26c4003838a39da000c01f08e6007c01891df000600640008051097a038c77b40018056007c01891df0032000c00088930b3e00e41f180248073491c258827501f64dc40a5813f0282056c4e6402b803e00c49238003000200e401580fa8073000c000801f0062491c0c084f104ea093c00c80710072092c08180a31d5601dc8d2820313c100e60018001003e00c4923818109e212c400c807123be00949238275049e15d41f28077234a23a42de8dcd04920e4c19a80f90abe08741778e468063000c00f801900020adc11683e307ca0f64005803100e200d4028824f049a122c1858dcc806b12f468681bf08ba4eb2005c24b0016109a018c22d234a373419a80e1141a07da012c0e30825007e00c80030002004c15b801f0b6a0092015c27503024dc46bc4025802609441278152803f004c15b80fb0aea056401d4019804a093c00181b9003209440f784110002491c0a481c123be007c25f81890056061484c8473198214644138420805700640128003049e09440e08149003e12fc0c481b903de104400092470962039c01585190062024409b86fd0dbe02e411c8b7480630094001824f04a211ca015ca7713a22da448e80690bba1bf200fc019000600941278251248e03cc8ef801e804b000c00080250376006a012c0030032491c8ef80f302ba007e35b8ef68033000c00081b9056e08b400983d907c600640a4801f00a212f46868edb1a1607ac5818a7d01d604e49d68e69133219640df879c803f000c00c8149000208b415b83e507c60f64009824f08e6007c176835903b2109c40a828b004a07b411c93130811007e0d386a90ab61c0a00cc003000208b415b83e307ca0064215800300020adc009841108e62a442a38b828033000c00082b7002611cc55a8ccf17ae052458a8519039d000e000800301ba0324001804f234a007c0188019025a12dc104802a806300d473f401f8032000c0008029009e007c1ac80c7004f469405e401f802e320a00cc04f234a000c00b800100360064006801f006200e4315800d0bda1df4013403980b2)) (q (ReplayFast.packedGroup 6 0x1bbc11886df0dd2011c043802301ce03dc01d8d29011209d421b801b0021007e00580850a2e020c02a834300f201f200ac01d0016052c016801d001601440258085002e019c01786f10dde1b7c3748015010e00c200ac507069e310c02f802300821b34073803b011210dc00a801f116600e2018c00b00ee015a016c01d0006002c0258017005a00fc037804f1c76029409f8042805f002c6e08d5d08ce00e402e8088803b001c0078517005e052404080550686119437c86e100b237046988031006600e4030807d02c20072029c1490101000602980008077034c25f8112806f016c8ea80748023005c0c0801106be0f0401b4005800a038a004c009007502260028c74806300140184027800a0d940134085800a0822041c00515c502060028b1480ff058c013407d9aa2009a03dc67b004d00860028021004d01e60818026803b0074013407781ea009a03ac2fb004d01ce1ea802680df00143e7406d80120a02035cdab004d01a63aa802680cf001452c40658836009a031cad7004d016e1f5802680b3375c01340578172009a02ac091004d014e002903a809f024c013404d80d6009a024c00511d5011e05a802680830014613403f800a2e9a01cc005133100de00484f8806700145c1402f800a2a42016c005014d00ae00481ee8053009c0458157023e009c045808d06e21b1403383d4801b000c9d091f30019009e00284728047002442740218742296200fc22308a500760028ab48037005c4914019802e0c9a00ac2350cd5004e00b9260801f006c667400d802e1a9a005c0030012002c1438013002e10a4419864f0001002e0058017001a00140078bbf0292418419d924700a21ebc0d6400f802e0034007801502aa10a40f440158012005c005805323364c2400040118012005c27880411b59003600b86a70d52002c0a4800d020247cc012846b09a9003600b800b02921a9c354800d09aa0264235849f0459003686784a90c2608b2005c017001619e43538327000a030c2de859f0b32167402382750326038404d400b868a0524005892900020044002800c80230524005801701022f1445882ad126e1352006c1490016003418488b1046200440288105002a1454239806b145a05543084015820a02ac0358a008023005c7038e0f021a385a006c1490016005c00880cd00a217dc00684fd08e61b543c6807f0df21b84094810480230524005800f802e1352006c3c90209002e0048177068a005c08c800f00160a1c1c380fa8017004c2148013068a005c0a48177001604649e7800f002a345c00680170f3e12f4008400d80120524005801702ee0d1408c93cf001e005468b800d007626dc2a58183020d005600480171066477c3538065005608b46d6802080230dcc71a400d82ee00340088017031a1a9a007c345002e0c9c35486a70afe0b2c0074011802e05d42bb85810d5100362fe800b02ee0d1419885b304aa4bbc08a800d0baa35ac00484f309ca048c27b879101061092006c25506624bbc00b8379001a16ca007d0590459003608a8537070e1b5c1ca400b82ee11bc02a80848013093c028800508e606cc004800b036608045818a7d01d601fc37c86e1001a14ec660400d84022c0c1a1850f09ba139c6e082072749002e66781b3001306fc20b84bd1dcd001e64180058026002c0028009103200140068011001205240dc80070036004c00c824f03de003c20b80151cce433c1088109012e0ad44e6806d0c2e016a00ac005001e004c006801b082e3aa40a48011002a007407482391549007611c8b40801f001400480110032004c0dc824f03de12dc00a800b12e6003c00e8331188100760028015029200744d680e912b5007600a800700d10066002800d002205240038013003a00bc00c80df13990076002801100a6004c00e851301a2006600a8683000a014c0288149087e2fcc7394015800e001400b8003013e0254013805309a900460028149000e003400985b301c2004400b8003013e025420f82b48023001400685b3001e005400880070bf60c8411c8eb2802b001400685b3000e219a008c005001a16cc00780070bf603844338e56801f001c00485fb00264c6407089730e5e233c3fb899a801300440078005000e00240774011801600141a3800d01022f140d888b10292045c1b39315216a0892007c0050292002c00280070012003c458811702c20bc2007c00f13ba02ea007c01b00260dec70a4009813e015c04a4007802606ac02884bd000a004c0d5804f001a002c64e801f1db500160058013000a052c100834f000e002407d8575002215342cf8377001e35d2008c575002616fc01d828700ad003e0058005000e052c1a78009002603ec09f809d001e01442da859b0b3e00643f887650481003e2ba8013065602b4258859b00e900268cd9025009200da003c14b002600141008062800b052c003801d002e002c0098009000a04fc07c82f30eca013418f860921f5001600481cd00160d3c090804f002e00dc00780050436189401180590026001c0a68017001e0074127804f001607d403c80db1dda3a541e78d090b8e159401f83e709222d9c2cd84f90a8600e495b40058026001c00b800b000a182401640058026001c0028017001618c41138571062a2d9c0378471063e3634059400f8016004c885859f0442) (q (ReplayFast.packedGroup 3 0x74479740018002000c0058089002211e4006804b03d612e400b8005200d000e0088479001a005c0dc802b000600941ec83e30069000e00884bd0016005c0018599000a3bda001c00300320022008c01d0016012c28b8011020a004c01f806f00d200543b7401380220414022801d0016014402581f50026020c03286f9002b1b8403180668027002c0828503077e145c02480670042046c197802f07ae00dc37586f10bae176c35787d90eda1d1436f8767085e01cc009836d00820cf438b806d007218042238089086614fc0148046802300740058051009606e4001808500e200b400a801f00ce009c017807f0de2) (ReplayFast.packedGroup 2 0x280030002014a002c001001e004403586fd0d92015403d801100d61bec36380eb0d6e049a001c0070003000400b8003007a00aa001c0030016088c04480670002011400b80110976034c0e88f7280070004082800b00ce01341118089008a005c00887b90976)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31918 : (runProg 6 (evenMask 217) (s31918,get4 s31918 0) p31918).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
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
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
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
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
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
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 27] [12] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [27, 57] [12] 0 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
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
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  intro h4 h12 h20 h62 h63 h64 h68 h72 h76 h78 h80 h84 h100 h103 h126 h127
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u128 := (R u64 Z3264 64)
  have u60 := (R u64 (R u63 (R u62 Z3265 62) 63) 64)
  have u56 := (R u64 (R u63 (R u62 Z3266 62) 63) 64)
  have u48 := (R u64 (R u63 (R u62 Z3267 62) 63) 64)
  have u32 := (R u64 (R u63 (R u62 Z3268 62) 63) 64)
  have good : Claims4 f s31918 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4008 u32 32) u72 72),Z7770,(R u1 Z6 1)⟩,⟨Z1160,(R (R Z5069 u56 56) u78 78),Z1160,Z1160⟩,⟨Z1987,(R Z5621 u56 56),Z1987,Z1987⟩,⟨(R u63 Z2804 63),Z6674,(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z4318,(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨Z1342,(R (R Z5173 u48 48) u78 78),Z1342,Z1342⟩,⟨Z2205,(R (R (R Z5744 u32 32) u48 48) u60 60),Z2205,Z2205⟩,⟨(R Z3047 u127 127),(R (R Z6799 u4 4) u68 68),(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨(R Z561 u76 76),Z4595,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z5287 u48 48) u103 103),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2336 45),(R (R Z5992 u4 4) u68 68),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3467,(R (R Z6871 u4 4) u68 68),Z3467,Z3467⟩⟩,⟨⟨Z979,(R Z4819 u72 72),Z979,Z979⟩,⟨(R Z1759 u100 100),(R (R Z5500 u48 48) u60 60),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u113 Z2557 113),Z6224,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3715,Z7330,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4129 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1193,(R (R Z5104 u32 32) u78 78),Z1193,Z1193⟩,⟨(R (R Z2055 u48 48) u56 56),(R Z5656 u32 32),(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨Z2876,(R (R Z6729 u4 4) u68 68),Z2876,Z2876⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R Z4390 u103 103),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1360,Z5216,Z1360,Z1360⟩,⟨Z2230,(R (R (R Z5780 u48 48) u60 60) u100 100),Z2230,Z2230⟩,⟨(R Z3100 u128 128),(R (R Z6816 u4 4) u68 68),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4697 u48 48) u60 60),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1499 93),(R Z5426 u48 48),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2421 109),(R (R Z6024 u4 4) u68 68),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3538,Z6971,Z3538,Z3538⟩⟩,⟨⟨(R u20 Z1004 20),(R Z4840 u72 72),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R Z1815 u100 100),(R Z5535 u32 32),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2612 113),Z6388,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3794,Z7509,Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4163 u78 78),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1236,(R (R Z5127 u32 32) u78 78),Z1236,Z1236⟩,⟨(R u109 Z2128 109),(R Z5681 u103 103),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u113 Z2934 113),(R (R Z6750 u4 4) u68 68),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4479,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1394,(R Z5239 u103 103),Z1394,Z1394⟩,⟨Z2269,(R (R Z5819 u56 56) u103 103),Z2269,Z2269⟩,⟨Z3320,(R (R Z6834 u4 4) u68 68),Z3320,Z3320⟩⟩,⟨⟨(R u80 Z756 80),(R (R (R Z4763 u48 48) u72 72) u78 78),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z5451 u60 60),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2506 113),Z6076,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3591,Z7098,Z3591,Z3591⟩⟩,⟨⟨Z1107,(R (R Z4861 u72 72) u100 100),Z1107,Z1107⟩,⟨(R u109 Z1905 109),(R (R Z5562 u56 56) u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R Z2679 u84 84) u100 100),Z6449,(R (R Z2679 u84 84) u100 100),(R (R Z2679 u84 84) u100 100)⟩,⟨Z3854,Z7585,Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z247,(R Z4216 u100 100),Z247,Z247⟩,⟨Z1304,(R (R Z5150 u78 78) u100 100),Z1304,Z1304⟩,⟨Z2176,(R Z5718 u32 32),Z2176,Z2176⟩,⟨(R Z2995 u126 126),(R (R Z6768 u4 4) u68 68),(R Z2995 u126 126),(R Z2995 u126 126)⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),(R Z4527 u32 32),(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨(R u12 Z1416 12),(R Z5261 u32 32),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u109 Z2315 109),(R (R Z5956 u4 4) u68 68),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3397,(R (R Z6852 u4 4) u68 68),Z3397,Z3397⟩⟩,⟨⟨Z883,(R Z4801 u72 72),Z883,Z883⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5474,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2524 49),Z6136,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3653,Z7175,Z3653,Z3653⟩⟩,⟨⟨Z1134,(R (R Z4889 u48 48) u72 72),Z1134,Z1134⟩,⟨Z1960,(R (R Z5598 u32 32) u100 100),Z1960,Z1960⟩,⟨(R Z2757 u56 56),Z6524,(R Z2757 u56 56),(R Z2757 u56 56)⟩,⟨Z3884,Z7698,Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4018 u72 72) u103 103),Z7780,(R u65 Z21 65)⟩,⟨Z1170,(R Z5090 u78 78),Z1170,Z1170⟩,⟨Z1999,(R (R Z5629 u60 60) u103 103),Z1999,Z1999⟩,⟨Z2820,(R (R Z6717 u4 4) u68 68),Z2820,Z2820⟩⟩,⟨⟨Z302,Z4336,Z302,Z302⟩,⟨Z1346,(R (R Z5179 u56 56) u78 78),Z1346,Z1346⟩,⟨Z2213,(R (R Z5756 u48 48) u100 100),Z2213,Z2213⟩,⟨(R Z3051 u127 127),(R (R Z6803 u4 4) u68 68),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R u12 Z568 12),(R Z4612 u60 60),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u93 Z1487 93),(R Z5294 u56 56),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2356 109),(R (R Z6000 u4 4) u68 68),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3498,(R (R Z6876 u4 4) u68 68),Z3498,Z3498⟩⟩,⟨⟨(R Z984 u84 84),(R Z4826 u72 72),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1765,(R Z5513 u103 103),Z1765,Z1765⟩,⟨(R u49 Z2576 49),Z6260,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3733,Z7343,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4138 u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1197,(R Z5109 u78 78),Z1197,Z1197⟩,⟨(R (R (R Z2079 u72 72) u100 100) u103 103),(R (R Z5660 u32 32) u60 60),(R (R (R Z2079 u72 72) u100 100) u103 103),(R (R (R Z2079 u72 72) u100 100) u103 103)⟩,⟨Z2885,(R (R Z6735 u4 4) u68 68),Z2885,Z2885⟩⟩,⟨⟨(R Z352 u103 103),(R Z4410 u60 60),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1370,(R Z5224 u32 32),Z1370,Z1370⟩,⟨Z2235,(R (R Z5792 u56 56) u103 103),Z2235,Z2235⟩,⟨(R Z3104 u128 128),(R (R Z6821 u4 4) u68 68),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4710 u56 56) u60 60),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u62 (R u29 Z1507 29) 62),(R Z5433 u100 100),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨Z2472,Z6046,Z2472,Z2472⟩,⟨Z3543,Z6987,Z3543,Z3543⟩⟩,⟨⟨(R u20 (R Z1015 u4 4) 20),(R (R Z4844 u48 48) u72 72),(R u20 (R Z1015 u4 4) 20),(R u20 (R Z1015 u4 4) 20)⟩,⟨Z1821,(R (R Z5539 u32 32) u60 60),Z1821,Z1821⟩,⟨(R u113 Z2616 113),Z6404,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3814,Z7534,Z3814,Z3814⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4172 u48 48) u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1252 u72 72) u84 84),(R Z5132 u78 78),(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨Z2150,(R Z5693 u48 48),Z2150,Z2150⟩,⟨(R u62 Z2952 62),(R (R Z6754 u4 4) u68 68),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4498 u56 56),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1401,(R Z5243 u56 56),Z1401,Z1401⟩,⟨(R (R Z2292 u76 76) u100 100),(R (R Z5825 u60 60) u103 103),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3335,(R (R Z6839 u4 4) u68 68),Z3335,Z3335⟩⟩,⟨⟨(R u80 Z813 80),(R Z4770 u72 72),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u93 Z1582 93),(R Z5457 u32 32),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2510 113),Z6084,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3613,Z7107,Z3613,Z3613⟩⟩,⟨⟨Z1116,(R Z4869 u72 72),Z1116,Z1116⟩,⟨Z1925,(R Z5568 u56 56),Z1925,Z1925⟩,⟨(R u49 Z2694 49),Z6470,(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3868,Z7634,Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z261,(R Z4224 u103 103),Z261,Z261⟩,⟨Z1322,(R (R (R Z5154 u60 60) u78 78) u100 100),Z1322,Z1322⟩,⟨Z2180,(R (R Z5725 u32 32) u103 103),Z2180,Z2180⟩,⟨(R u63 Z3011 63),(R (R Z6772 u4 4) u68 68),(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨(R u12 Z518 12),(R (R Z4536 u32 32) u48 48),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1443,(R Z5270 u100 100),Z1443,Z1443⟩,⟨(R u109 Z2319 109),(R (R Z5964 u4 4) u68 68),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3434,(R (R Z6857 u4 4) u68 68),Z3434,Z3434⟩⟩,⟨⟨Z926,(R (R Z4805 u72 72) u103 103),Z926,Z926⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5481 u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2529 49),Z6150,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3677,Z7212,Z3677,Z3677⟩⟩,⟨⟨Z1142,(R (R (R Z4895 u48 48) u60 60) u72 72),Z1142,Z1142⟩,⟨Z1966,(R Z5602 u32 32),Z1966,Z1966⟩,⟨Z2772,Z6548,Z2772,Z2772⟩,⟨(R (R Z3980 u72 72) u78 78),Z7708,(R (R Z3980 u72 72) u78 78),(R (R Z3980 u72 72) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4030 u48 48) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1179,(R (R Z5094 u78 78) u103 103),Z1179,Z1179⟩,⟨Z2030,(R Z5638 u48 48),Z2030,Z2030⟩,⟨(R (R Z2837 u103 103) u127 127),(R (R Z6721 u4 4) u68 68),(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨Z309,(R Z4352 u48 48),Z309,Z309⟩,⟨Z1350,(R (R (R Z5187 u56 56) u60 60) u78 78),Z1350,Z1350⟩,⟨Z2218,(R (R (R Z5764 u56 56) u100 100) u103 103),Z2218,Z2218⟩,⟨Z3086,(R (R Z6808 u4 4) u68 68),Z3086,Z3086⟩⟩,⟨⟨(R (R u12 (R Z586 u4 4) 12) u16 16),(R (R Z4631 u48 48) u103 103),(R (R u12 (R Z586 u4 4) 12) u16 16),(R (R u12 (R Z586 u4 4) 12) u16 16)⟩,⟨(R u93 Z1491 93),(R (R Z5303 u48 48) u56 56),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2393 45),(R (R Z6008 u4 4) u68 68),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3510,Z6906,Z3510,Z3510⟩⟩,⟨⟨(R u20 Z990 20),(R (R Z4830 u72 72) u103 103),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1774,(R Z5522 u100 100),Z1774,Z1774⟩,⟨(R u49 Z2587 49),Z6352,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3756,Z7363,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4148 u32 32) u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1201,(R (R Z5116 u32 32) u78 78),Z1201,Z1201⟩,⟨(R u45 Z2084 45),(R (R Z5667 u48 48) u100 100),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2890 u128 128),(R (R Z6739 u4 4) u68 68),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨Z369,Z4442,Z369,Z369⟩,⟨Z1380,Z5228,Z1380,Z1380⟩,⟨Z2239,(R Z5799 u60 60),Z2239,Z2239⟩,⟨(R u64 (R u62 Z3171 62) 64),(R (R Z6825 u4 4) u68 68),(R u64 (R u62 Z3171 62) 64),(R u64 (R u62 Z3171 62) 64)⟩⟩,⟨⟨Z724,(R (R Z4755 u72 72) u78 78),Z724,Z724⟩,⟨(R u93 Z1527 93),(R Z5438 u48 48),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R Z2482 u128 128),Z6054,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3563,Z7017,Z3563,Z3563⟩⟩,⟨⟨(R u93 Z1070 93),(R (R Z4850 u32 32) u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1829,(R Z5551 u103 103),Z1829,Z1829⟩,⟨(R u20 Z2644 20),Z6412,(R u20 Z2644 20),(R u20 Z2644 20)⟩,⟨Z3824,Z7569,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z4194,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R u29 Z1266 29),(R (R (R Z5140 u32 32) u78 78) u103 103),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2158,(R (R Z5708 u32 32) u100 100),Z2158,Z2158⟩,⟨Z2976,(R (R Z6758 u4 4) u68 68),Z2976,Z2976⟩⟩,⟨⟨(R u12 Z471 12),(R (R Z4516 u32 32) u100 100),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1407,(R Z5250 u103 103),Z1407,Z1407⟩,⟨(R u45 Z2298 45),(R (R Z5843 u48 48) u56 56),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3373,(R (R Z6843 u4 4) u68 68),Z3373,Z3373⟩⟩,⟨⟨(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),(R Z4775 u72 72),(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80)⟩,⟨(R u80 Z1638 80),(R (R Z5461 u32 32) u60 60),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2514 113),Z6114,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3635,Z7124,Z3635,Z3635⟩⟩,⟨⟨Z1120,(R (R Z4876 u72 72) u103 103),Z1120,Z1120⟩,⟨Z1943,(R Z5574 u60 60),Z1943,Z1943⟩,⟨(R u113 Z2720 113),Z6478,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3876,Z7640,Z3876,Z3876⟩⟩⟩,⟨⟨⟨Z268,Z4231,Z268,Z268⟩,⟨Z1328,(R (R Z5160 u48 48) u78 78),Z1328,Z1328⟩,⟨Z2185,(R (R (R Z5729 u32 32) u60 60) u103 103),Z2185,Z2185⟩,⟨Z3028,(R (R Z6776 u4 4) u68 68),Z3028,Z3028⟩⟩,⟨⟨Z550,(R (R Z4542 u32 32) u60 60),Z550,Z550⟩,⟨(R (R Z1463 u76 76) u84 84),(R (R Z5274 u60 60) u100 100),(R (R Z1463 u76 76) u84 84),(R (R Z1463 u76 76) u84 84)⟩,⟨(R u109 Z2323 109),(R (R Z5976 u4 4) u68 68),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3455,(R (R Z6861 u4 4) u68 68),Z3455,Z3455⟩⟩,⟨⟨(R Z931 u84 84),(R (R Z4809 u56 56) u72 72),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1729,Z5488,Z1729,Z1729⟩,⟨(R u113 Z2549 113),Z6170,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3684,Z7245,Z3684,Z3684⟩⟩,⟨⟨Z1146,(R Z5060 u78 78),Z1146,Z1146⟩,⟨Z1971,(R Z5608 u100 100),Z1971,Z1971⟩,⟨(R Z2781 u126 126),Z6588,(R Z2781 u126 126),(R Z2781 u126 126)⟩,⟨(R Z3991 u72 72),Z7734,(R Z3991 u72 72),(R Z3991 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4035 u56 56) u72 72),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1183,(R (R Z5098 u56 56) u78 78),Z1183,Z1183⟩,⟨Z2043,(R (R Z5647 u56 56) u60 60),Z2043,Z2043⟩,⟨Z2869,(R (R Z6725 u4 4) u68 68),Z2869,Z2869⟩⟩,⟨⟨Z326,Z4370,Z326,Z326⟩,⟨Z1356,(R Z5212 u100 100),Z1356,Z1356⟩,⟨Z2223,(R (R Z5771 u60 60) u100 100),Z2223,Z2223⟩,⟨Z3093,(R (R Z6812 u4 4) u68 68),Z3093,Z3093⟩⟩,⟨⟨(R (R u12 (R Z591 u4 4) 12) u16 16),(R Z4662 u60 60),(R (R u12 (R Z591 u4 4) 12) u16 16),(R (R u12 (R Z591 u4 4) 12) u16 16)⟩,⟨(R u93 Z1495 93),(R Z5420 u32 32),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2397 45),(R (R Z6016 u4 4) u68 68),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3530,Z6948,Z3530,Z3530⟩⟩,⟨⟨(R u20 Z996 20),(R (R Z4834 u56 56) u72 72),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1811,(R Z5527 u48 48),Z1811,Z1811⟩,⟨(R u113 Z2602 113),Z6360,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3769,Z7501,Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4155 u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u20 Z1213 20),(R Z5121 u78 78),(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨(R u109 Z2115 109),Z5673,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u113 Z2921 113),(R (R Z6743 u4 4) u68 68),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z378 u4 4) u16 16),(R Z4452 u48 48),(R (R Z378 u4 4) u16 16),(R (R Z378 u4 4) u16 16)⟩,⟨Z1384,(R Z5232 u60 60),Z1384,Z1384⟩,⟨Z2244,(R (R Z5807 u48 48) u56 56),Z2244,Z2244⟩,⟨(R u63 (R Z3237 u61 61) 63),(R (R Z6830 u4 4) u68 68),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4759 u72 72) u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1564 29),(R Z5444 u100 100),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2499 49),Z6064,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3574,Z7064,Z3574,Z3574⟩⟩,⟨⟨(R u93 Z1083 93),(R (R (R Z4854 u32 32) u48 48) u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1840 u4 4),(R Z5556 u60 60),(R Z1840 u4 4),(R Z1840 u4 4)⟩,⟨(R Z2675 u100 100),Z6432,(R Z2675 u100 100),(R Z2675 u100 100)⟩,⟨Z3845,Z7576,Z3845,Z3845⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4206,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1287 93),(R (R (R Z5144 u32 32) u56 56) u78 78),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2162,(R (R (R Z5712 u32 32) u48 48) u100 100),Z2162,Z2162⟩,⟨Z2988,(R (R Z6762 u4 4) u68 68),Z2988,Z2988⟩⟩,⟨⟨Z495,(R (R Z4522 u32 32) u103 103),Z495,Z495⟩,⟨Z1411,(R Z5254 u56 56),Z1411,Z1411⟩,⟨(R u45 Z2306 45),(R (R Z5854 u48 48) u60 60),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3390,(R (R Z6848 u4 4) u68 68),Z3390,Z3390⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4780 u56 56) u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u80 Z1649 80),(R (R Z5468 u48 48) u100 100),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u113 Z2519 113),Z6124,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3644,Z7147,Z3644,Z3644⟩⟩,⟨⟨Z1125,(R Z4883 u72 72),Z1125,Z1125⟩,⟨Z1951,(R Z5587 u32 32),Z1951,Z1951⟩,⟨(R u62 Z2743 62),Z6508,(R u62 Z2743 62),(R u62 Z2743 62)⟩,⟨Z3880,Z7667,Z3880,Z3880⟩⟩⟩,⟨⟨⟨Z292,(R Z4242 u60 60),Z292,Z292⟩,⟨Z1335,(R (R Z5166 u78 78) u103 103),Z1335,Z1335⟩,⟨Z2189,(R (R Z5738 u32 32) u48 48),Z2189,Z2189⟩,⟨Z3035,(R (R Z6795 u4 4) u68 68),Z3035,Z3035⟩⟩,⟨⟨Z557,(R (R Z4560 u100 100) u103 103),Z557,Z557⟩,⟨(R u29 Z1470 29),(R Z5281 u56 56),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2328 109),(R (R Z5984 u4 4) u68 68),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3462,(R (R Z6866 u4 4) u68 68),Z3462,Z3462⟩⟩,⟨⟨Z936,(R (R Z4815 u32 32) u72 72),Z936,Z936⟩,⟨Z1736,(R Z5494 u48 48),Z1736,Z1736⟩,⟨(R u113 Z2553 113),Z6192,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3691,Z7309,Z3691,Z3691⟩⟩,⟨⟨Z1151,(R (R Z5065 u78 78) u103 103),Z1151,Z1151⟩,⟨Z1975,(R Z5617 u103 103),Z1975,Z1975⟩,⟨(R Z2785 u126 126),Z6644,(R Z2785 u126 126),(R Z2785 u126 126)⟩,⟨(R Z3999 u72 72),Z7743,(R Z3999 u72 72),(R Z3999 u72 72)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4012 u72 72) u100 100),Z7771,(R u1 Z18 1)⟩,⟨Z1164,(R (R Z5070 u60 60) u78 78),Z1164,Z1164⟩,⟨Z1990,(R Z5626 u103 103),Z1990,Z1990⟩,⟨(R u63 Z2807 63),(R (R Z6713 u4 4) u68 68),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R Z298 u78 78),Z4322,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1343,(R (R Z5174 u56 56) u78 78),Z1343,Z1343⟩,⟨Z2209,(R (R (R Z5747 u32 32) u56 56) u60 60),Z2209,Z2209⟩,⟨(R Z3048 u127 127),(R (R Z6800 u4 4) u68 68),(R Z3048 u127 127),(R Z3048 u127 127)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4608 u56 56),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1484 93),(R (R Z5288 u56 56) u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R (R Z5994 u4 4) u68 68),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3488,(R (R Z6872 u4 4) u68 68),Z3488,Z3488⟩⟩,⟨⟨Z980,(R Z4820 u72 72),Z980,Z980⟩,⟨(R Z1760 u100 100),(R (R Z5503 u56 56) u60 60),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u113 Z2558 113),Z6238,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3716,Z7332,Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z35,(R Z4130 u78 78),Z35,Z35⟩,⟨Z1194,(R (R Z5105 u78 78) u100 100),Z1194,Z1194⟩,⟨Z2070,(R Z5657 u32 32),Z2070,Z2070⟩,⟨Z2878,(R (R Z6731 u4 4) u68 68),Z2878,Z2878⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4402 u48 48),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1362,(R Z5218 u56 56),Z1362,Z1362⟩,⟨Z2231,(R (R (R Z5783 u56 56) u60 60) u100 100),Z2231,Z2231⟩,⟨(R Z3101 u128 128),(R (R Z6818 u4 4) u68 68),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4698 u48 48) u60 60),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1500,(R Z5427 u56 56),Z1500,Z1500⟩,⟨Z2466,Z6030,Z2466,Z2466⟩,⟨Z3539,Z6973,Z3539,Z3539⟩⟩,⟨⟨(R u20 Z1007 20),(R (R Z4841 u72 72) u103 103),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R Z1817 u103 103),(R Z5536 u32 32),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2613 113),Z6392,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3799,Z7516,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4167 u78 78),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1242,(R (R Z5128 u78 78) u100 100),Z1242,Z1242⟩,⟨Z2133,(R (R Z5682 u48 48) u103 103),Z2133,Z2133⟩,⟨(R u113 Z2939 113),(R (R Z6751 u4 4) u68 68),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4490,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1395,Z5240,Z1395,Z1395⟩,⟨Z2271,(R (R Z5820 u60 60) u103 103),Z2271,Z2271⟩,⟨Z3325,(R (R Z6835 u4 4) u68 68),Z3325,Z3325⟩⟩,⟨⟨(R u80 Z758 80),(R (R (R Z4764 u56 56) u72 72) u78 78),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R (R Z5454 u32 32) u100 100),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2507 113),Z6078,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3593,Z7099,Z3593,Z3593⟩⟩,⟨⟨Z1108,(R (R (R Z4863 u48 48) u72 72) u100 100),Z1108,Z1108⟩,⟨(R u109 Z1906 109),(R (R Z5563 u60 60) u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R Z2680 u84 84) u100 100),Z6454,(R (R Z2680 u84 84) u100 100),(R (R Z2680 u84 84) u100 100)⟩,⟨Z3855,Z7601,Z3855,Z3855⟩⟩⟩,⟨⟨⟨Z251,Z4219,Z251,Z251⟩,⟨Z1307,(R (R Z5151 u78 78) u100 100),Z1307,Z1307⟩,⟨Z2177,(R Z5719 u32 32),Z2177,Z2177⟩,⟨(R Z2997 u126 126),(R (R Z6769 u4 4) u68 68),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R Z509 u76 76),(R Z4530 u32 32),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u20 (R u12 Z1421 12) 20),(R (R Z5264 u32 32) u56 56),(R u20 (R u12 Z1421 12) 20),(R u20 (R u12 Z1421 12) 20)⟩,⟨(R u109 Z2316 109),(R (R Z5958 u4 4) u68 68),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3399,(R (R Z6853 u4 4) u68 68),Z3399,Z3399⟩⟩,⟨⟨(R u20 Z894 20),(R (R Z4802 u32 32) u72 72),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5475,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2525 49),Z6138,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3656,Z7176,Z3656,Z3656⟩⟩,⟨⟨Z1135,(R (R Z4890 u56 56) u72 72),Z1135,Z1135⟩,⟨Z1962,(R Z5599 u32 32),Z1962,Z1962⟩,⟨Z2763,Z6526,Z2763,Z2763⟩,⟨Z3885,Z7701,Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4023 u72 72),Z7797,(R u65 Z22 65)⟩,⟨Z1172,(R (R Z5091 u32 32) u78 78),Z1172,Z1172⟩,⟨Z2000,(R Z5633 u48 48),Z2000,Z2000⟩,⟨(R (R Z2834 u103 103) u127 127),(R (R Z6718 u4 4) u68 68),(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨Z304,(R Z4338 u103 103),Z304,Z304⟩,⟨Z1347,(R (R Z5180 u60 60) u78 78),Z1347,Z1347⟩,⟨Z2214,(R (R Z5757 u56 56) u100 100),Z2214,Z2214⟩,⟨Z3080,(R (R Z6804 u4 4) u68 68),Z3080,Z3080⟩⟩,⟨⟨(R u12 Z569 12),(R Z4623 u103 103),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u93 Z1488 93),(R Z5295 u60 60),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2357 109),(R (R Z6002 u4 4) u68 68),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3501,Z6897,Z3501,Z3501⟩⟩,⟨⟨(R Z985 u84 84),(R (R Z4827 u32 32) u72 72),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1770,(R Z5516 u48 48),Z1770,Z1770⟩,⟨(R u49 Z2577 49),Z6272,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3735,Z7344,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4142 u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1198,(R (R Z5110 u48 48) u78 78),Z1198,Z1198⟩,⟨(R (R (R Z2081 u72 72) u100 100) u103 103),(R Z5663 u100 100),(R (R (R Z2081 u72 72) u100 100) u103 103),(R (R (R Z2081 u72 72) u100 100) u103 103)⟩,⟨(R Z2887 u128 128),(R (R Z6736 u4 4) u68 68),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z356,Z4422,Z356,Z356⟩,⟨Z1374,(R Z5225 u100 100),Z1374,Z1374⟩,⟨Z2236,(R (R Z5793 u60 60) u103 103),Z2236,Z2236⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z6822 u4 4) u68 68),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4751 u72 72) u78 78),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1508 29),Z5434,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u80 Z2474 80),Z6048,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3546,Z6994,Z3546,Z3546⟩⟩,⟨⟨Z1042,(R (R Z4845 u56 56) u72 72),Z1042,Z1042⟩,⟨Z1823,(R (R Z5543 u100 100) u103 103),Z1823,Z1823⟩,⟨(R u113 Z2617 113),Z6405,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3816,Z7535,Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4174 u56 56) u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1253 u72 72) u84 84),(R (R Z5133 u48 48) u78 78),(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨Z2151,(R Z5694 u56 56),Z2151,Z2151⟩,⟨(R u62 Z2965 62),(R (R Z6755 u4 4) u68 68),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z455,(R Z4502 u60 60),Z455,Z455⟩,⟨Z1402,(R Z5244 u60 60),Z1402,Z1402⟩,⟨(R (R Z2293 u76 76) u100 100),(R (R (R Z5828 u48 48) u56 56) u103 103),(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3337,(R (R Z6840 u4 4) u68 68),Z3337,Z3337⟩⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80),(R Z4771 u72 72),(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80)⟩,⟨(R u93 Z1590 93),(R Z5458 u32 32),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2511 113),Z6086,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3620,Z7111,Z3620,Z3620⟩⟩,⟨⟨Z1117,(R (R Z4871 u48 48) u72 72),Z1117,Z1117⟩,⟨Z1936,(R Z5569 u60 60),Z1936,Z1936⟩,⟨(R u113 Z2708 113),Z6472,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3873,Z7635,Z3873,Z3873⟩⟩⟩,⟨⟨⟨Z262,Z4226,Z262,Z262⟩,⟨Z1323,(R (R Z5157 u78 78) u103 103),Z1323,Z1323⟩,⟨Z2182,(R (R Z5726 u32 32) u103 103),Z2182,Z2182⟩,⟨(R u63 Z3017 63),(R (R Z6773 u4 4) u68 68),(R u63 Z3017 63),(R u63 Z3017 63)⟩⟩,⟨⟨(R u12 Z519 12),(R (R Z4537 u32 32) u56 56),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1446,(R Z5271 u100 100),Z1446,Z1446⟩,⟨(R u109 Z2320 109),(R (R Z5966 u4 4) u68 68),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3451,(R (R Z6858 u4 4) u68 68),Z3451,Z3451⟩⟩,⟨⟨Z927,(R Z4806 u72 72),Z927,Z927⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5482 u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2530 49),Z6152,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3679,Z7216,Z3679,Z3679⟩⟩,⟨⟨Z1143,(R (R (R Z4898 u56 56) u60 60) u72 72),Z1143,Z1143⟩,⟨Z1967,(R (R Z5603 u32 32) u48 48),Z1967,Z1967⟩,⟨Z2773,Z6552,Z2773,Z2773⟩,⟨(R Z3982 u72 72),Z7716,(R Z3982 u72 72),(R Z3982 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4031 u48 48) u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1180,(R Z5095 u78 78),Z1180,Z1180⟩,⟨Z2031,(R Z5639 u56 56),Z2031,Z2031⟩,⟨(R (R Z2838 u103 103) u127 127),(R (R Z6722 u4 4) u68 68),(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z310,(R Z4356 u56 56),Z310,Z310⟩,⟨Z1353,Z5208,Z1353,Z1353⟩,⟨Z2219,(R (R (R Z5765 u60 60) u100 100) u103 103),Z2219,Z2219⟩,⟨Z3087,(R (R Z6809 u4 4) u68 68),Z3087,Z3087⟩⟩,⟨⟨(R (R u12 (R Z587 u4 4) 12) u16 16),(R (R Z4635 u56 56) u103 103),(R (R u12 (R Z587 u4 4) 12) u16 16),(R (R u12 (R Z587 u4 4) 12) u16 16)⟩,⟨(R u93 Z1492 93),(R (R Z5304 u48 48) u60 60),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R (R Z6010 u4 4) u68 68),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3512,Z6927,Z3512,Z3512⟩⟩,⟨⟨(R u20 Z991 20),(R Z4831 u72 72),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1788,Z5523,Z1788,Z1788⟩,⟨(R u49 Z2589 49),Z6354,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3763,Z7489,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4151 u78 78) u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u20 Z1202 20),(R (R Z5117 u78 78) u100 100),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R u45 Z2089 45),(R (R Z5668 u56 56) u100 100),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R Z2891 u128 128),(R (R Z6740 u4 4) u68 68),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R (R Z374 u4 4) u16 16),Z4446,(R (R Z374 u4 4) u16 16),(R (R Z374 u4 4) u16 16)⟩,⟨Z1381,Z5229,Z1381,Z1381⟩,⟨Z2240,(R Z5802 u48 48),Z2240,Z2240⟩,⟨(R u64 (R u62 Z3172 62) 64),(R (R Z6826 u4 4) u68 68),(R u64 (R u62 Z3172 62) 64),(R u64 (R u62 Z3172 62) 64)⟩⟩,⟨⟨Z741,(R (R Z4756 u72 72) u78 78),Z741,Z741⟩,⟨(R u93 Z1528 93),(R Z5439 u56 56),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2490 49),Z6056,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3564,Z7042,Z3564,Z3564⟩⟩,⟨⟨(R u93 Z1076 93),(R (R (R Z4851 u32 32) u72 72) u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1830,Z5553,Z1830,Z1830⟩,⟨(R (R Z2649 u56 56) u60 60),Z6426,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩,⟨Z3825,Z7571,Z3825,Z3825⟩⟩⟩,⟨⟨⟨Z194,Z4196,Z194,Z194⟩,⟨(R u29 Z1267 29),(R (R Z5141 u32 32) u78 78),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2159,(R (R (R Z5709 u32 32) u100 100) u103 103),Z2159,Z2159⟩,⟨Z2982,(R (R Z6759 u4 4) u68 68),Z2982,Z2982⟩⟩,⟨⟨(R u12 Z472 12),(R Z4518 u32 32),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1408,Z5251,Z1408,Z1408⟩,⟨(R u45 Z2299 45),(R (R Z5844 u48 48) u60 60),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3375,(R (R Z6844 u4 4) u68 68),Z3375,Z3375⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4776 u72 72) u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u80 Z1640 80),(R Z5464 u100 100),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u113 Z2515 113),Z6118,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3637,Z7125,Z3637,Z3637⟩⟩,⟨⟨Z1121,(R (R Z4877 u72 72) u103 103),Z1121,Z1121⟩,⟨Z1945,(R (R Z5577 u48 48) u56 56),Z1945,Z1945⟩,⟨Z2731,Z6488,Z2731,Z2731⟩,⟨Z3877,Z7641,Z3877,Z3877⟩⟩⟩,⟨⟨⟨Z269,(R Z4234 u48 48),Z269,Z269⟩,⟨Z1329,(R (R Z5161 u56 56) u78 78),Z1329,Z1329⟩,⟨Z2186,(R Z5732 u32 32),Z2186,Z2186⟩,⟨Z3029,(R (R Z6777 u4 4) u68 68),Z3029,Z3029⟩⟩,⟨⟨Z551,(R (R Z4543 u32 32) u60 60),Z551,Z551⟩,⟨(R (R Z1464 u76 76) u84 84),(R Z5277 u103 103),(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨(R u109 Z2324 109),(R (R Z5978 u4 4) u68 68),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3456,(R (R Z6863 u4 4) u68 68),Z3456,Z3456⟩⟩,⟨⟨(R Z932 u84 84),(R (R Z4810 u60 60) u72 72),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1730,(R Z5489 u48 48),Z1730,Z1730⟩,⟨(R u113 Z2550 113),Z6180,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3688,Z7265,Z3688,Z3688⟩⟩,⟨⟨Z1147,(R Z5061 u78 78),Z1147,Z1147⟩,⟨Z1972,(R Z5610 u100 100),Z1972,Z1972⟩,⟨(R Z2782 u126 126),Z6616,(R Z2782 u126 126),(R Z2782 u126 126)⟩,⟨(R Z3992 u72 72),Z7735,(R Z3992 u72 72),(R Z3992 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4038 u60 60) u72 72),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1184,(R (R Z5099 u60 60) u78 78),Z1184,Z1184⟩,⟨(R (R Z2051 u48 48) u56 56),(R (R Z5653 u32 32) u100 100),(R (R Z2051 u48 48) u56 56),(R (R Z2051 u48 48) u56 56)⟩,⟨Z2870,(R (R Z6726 u4 4) u68 68),Z2870,Z2870⟩⟩,⟨⟨Z340,Z4374,Z340,Z340⟩,⟨Z1357,Z5213,Z1357,Z1357⟩,⟨Z2224,(R (R Z5774 u48 48) u100 100),Z2224,Z2224⟩,⟨Z3094,(R (R Z6813 u4 4) u68 68),Z3094,Z3094⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4682 u60 60),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1496 93),Z5422,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R (R Z6018 u4 4) u68 68),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3531,Z6950,Z3531,Z3531⟩⟩,⟨⟨(R u20 Z998 20),(R (R Z4835 u60 60) u72 72),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R (R Z1812 u100 100) u103 103),(R (R Z5532 u32 32) u100 100),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u113 Z2603 113),Z6380,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3773,Z7503,Z3773,Z3773⟩⟩⟩,⟨⟨⟨Z88,(R Z4156 u78 78),Z88,Z88⟩,⟨(R (R Z1225 u32 32) u56 56),(R (R Z5122 u48 48) u78 78),(R (R Z1225 u32 32) u56 56),(R (R Z1225 u32 32) u56 56)⟩,⟨(R u109 Z2116 109),Z5674,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u113 Z2927 113),(R (R Z6744 u4 4) u68 68),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R Z379 u4 4) u16 16),(R Z4458 u60 60),(R (R Z379 u4 4) u16 16),(R (R Z379 u4 4) u16 16)⟩,⟨Z1385,Z5235,Z1385,Z1385⟩,⟨(R u12 Z2246 12),(R (R Z5808 u48 48) u60 60),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3317,(R (R Z6831 u4 4) u68 68),Z3317,Z3317⟩⟩,⟨⟨(R Z748 u16 16),(R (R (R Z4760 u72 72) u78 78) u103 103),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1565 29),Z5445,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2500 49),Z6070,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3575,Z7086,Z3575,Z3575⟩⟩,⟨⟨Z1091,(R (R (R Z4855 u32 32) u56 56) u72 72),Z1091,Z1091⟩,⟨(R Z1844 u4 4),(R Z5559 u103 103),(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨(R Z2676 u84 84),Z6434,(R Z2676 u84 84),(R Z2676 u84 84)⟩,⟨Z3847,Z7582,Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4210 u32 32),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1292 93),(R (R (R Z5145 u32 32) u60 60) u78 78),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2164,(R (R (R Z5713 u32 32) u56 56) u100 100),Z2164,Z2164⟩,⟨Z2992,(R (R Z6765 u4 4) u68 68),Z2992,Z2992⟩⟩,⟨⟨Z505,(R (R Z4523 u32 32) u103 103),Z505,Z505⟩,⟨Z1412,(R Z5255 u60 60),Z1412,Z1412⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R Z5857 u56 56) u60 60),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3392,(R (R Z6849 u4 4) u68 68),Z3392,Z3392⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4781 u60 60) u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1654 u128 128),(R (R Z5469 u56 56) u100 100),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2521 113),Z6128,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3645,Z7153,Z3645,Z3645⟩⟩,⟨⟨Z1128,(R (R Z4884 u48 48) u72 72),Z1128,Z1128⟩,⟨Z1954,(R Z5588 u100 100),Z1954,Z1954⟩,⟨(R u62 Z2751 62),Z6520,(R u62 Z2751 62),(R u62 Z2751 62)⟩,⟨Z3881,Z7668,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R (R Z294 u72 72) u78 78),Z4313,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1336,(R (R (R Z5167 u48 48) u78 78) u103 103),Z1336,Z1336⟩,⟨Z2197,(R (R Z5739 u32 32) u56 56),Z2197,Z2197⟩,⟨Z3041,(R (R Z6796 u4 4) u68 68),Z3041,Z3041⟩⟩,⟨⟨Z558,(R Z4563 u100 100),Z558,Z558⟩,⟨(R u29 Z1473 29),(R Z5282 u60 60),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2329,(R (R Z5986 u4 4) u68 68),Z2329,Z2329⟩,⟨Z3463,(R (R Z6867 u4 4) u68 68),Z3463,Z3463⟩⟩,⟨⟨(R u20 Z941 20),(R (R Z4816 u72 72) u100 100),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1737,(R Z5495 u56 56),Z1737,Z1737⟩,⟨(R u113 Z2554 113),Z6206,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3707,Z7320,Z3707,Z3707⟩⟩,⟨⟨Z1154,(R Z5066 u78 78),Z1154,Z1154⟩,⟨Z1976,Z5618,Z1976,Z1976⟩,⟨(R Z2786 u126 126),Z6656,(R Z2786 u126 126),(R Z2786 u126 126)⟩,⟨(R Z4003 u72 72),Z7748,(R Z4003 u72 72),(R Z4003 u72 72)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4016 u72 72),Z7776,(R u65 Z19 65)⟩,⟨Z1167,(R Z5088 u78 78),Z1167,Z1167⟩,⟨Z1996,(R (R Z5627 u48 48) u103 103),Z1996,Z1996⟩,⟨(R Z2810 u56 56),(R (R Z6714 u4 4) u68 68),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),(R Z4326 u32 32),(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨Z1344,(R (R Z5175 u60 60) u78 78),Z1344,Z1344⟩,⟨Z2211,(R (R Z5753 u100 100) u103 103),Z2211,Z2211⟩,⟨Z3049,(R (R Z6801 u4 4) u68 68),Z3049,Z3049⟩⟩,⟨⟨(R Z563 u76 76),(R Z4610 u60 60),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1485 93),(R (R Z5289 u60 60) u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2338 45),(R (R Z5996 u4 4) u68 68),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3491,(R (R Z6874 u4 4) u68 68),Z3491,Z3491⟩⟩,⟨⟨Z982,(R (R Z4821 u48 48) u72 72),Z982,Z982⟩,⟨(R Z1761 u100 100),(R Z5510 u32 32),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2574,Z6250,Z2574,Z2574⟩,⟨Z3719,Z7339,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4132 u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1195,(R Z5106 u78 78),Z1195,Z1195⟩,⟨(R (R Z2077 u100 100) u103 103),(R (R Z5658 u32 32) u48 48),(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨Z2879,(R (R Z6732 u4 4) u68 68),Z2879,Z2879⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R Z4404 u48 48),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1368,(R Z5219 u60 60),Z1368,Z1368⟩,⟨Z2232,(R Z5790 u103 103),Z2232,Z2232⟩,⟨Z3102,(R (R Z6819 u4 4) u68 68),Z3102,Z3102⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4699 u48 48) u60 60),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1505 29),(R Z5428 u60 60),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u80 Z2468 80),Z6032,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3540,Z6975,Z3540,Z3540⟩⟩,⟨⟨(R u20 (R Z1010 u4 4) 20),(R Z4842 u72 72),(R u20 (R Z1010 u4 4) 20),(R u20 (R Z1010 u4 4) 20)⟩,⟨Z1819,(R (R Z5537 u32 32) u48 48),Z1819,Z1819⟩,⟨(R u113 Z2614 113),Z6396,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3810,Z7517,Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4170 u48 48) u78 78),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z1248 u72 72) u84 84),(R Z5129 u78 78),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z2136,(R (R Z5684 u60 60) u103 103),Z2136,Z2136⟩,⟨Z2942,(R (R Z6752 u4 4) u68 68),Z2942,Z2942⟩⟩,⟨⟨(R u65 Z446 65),(R Z4494 u48 48),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1396,Z5241,Z1396,Z1396⟩,⟨Z2274,(R (R Z5823 u48 48) u103 103),Z2274,Z2274⟩,⟨Z3327,(R (R Z6836 u4 4) u68 68),Z3327,Z3327⟩⟩,⟨⟨(R u80 Z759 80),(R (R (R Z4765 u60 60) u72 72) u78 78),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u93 Z1580 93),(R Z5455 u32 32),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2508 113),Z6080,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3594,Z7100,Z3594,Z3594⟩⟩,⟨⟨Z1111,(R (R (R Z4865 u60 60) u72 72) u100 100),Z1111,Z1111⟩,⟨(R Z1920 u103 103),Z5566,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2681,Z6456,Z2681,Z2681⟩,⟨Z3861,Z7608,Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z256,(R Z4222 u103 103),Z256,Z256⟩,⟨Z1316,(R (R (R Z5152 u48 48) u78 78) u100 100),Z1316,Z1316⟩,⟨Z2178,(R (R Z5721 u32 32) u56 56),Z2178,Z2178⟩,⟨(R Z2998 u126 126),(R (R Z6770 u4 4) u68 68),(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R Z4531 u32 32),(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨(R u20 (R u12 Z1427 12) 20),(R Z5268 u100 100),(R u20 (R u12 Z1427 12) 20),(R u20 (R u12 Z1427 12) 20)⟩,⟨(R u109 Z2317 109),(R (R Z5960 u4 4) u68 68),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3432,(R (R Z6854 u4 4) u68 68),Z3432,Z3432⟩⟩,⟨⟨(R u20 Z895 20),(R (R Z4803 u72 72) u100 100),(R u20 Z895 20),(R u20 Z895 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5476 u48 48),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2527 49),Z6140,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3672,Z7177,Z3672,Z3672⟩⟩,⟨⟨Z1137,(R (R Z4891 u60 60) u72 72),Z1137,Z1137⟩,⟨Z1963,(R (R Z5600 u32 32) u103 103),Z1963,Z1963⟩,⟨Z2764,Z6538,Z2764,Z2764⟩,⟨(R (R Z3978 u72 72) u78 78),Z7703,(R (R Z3978 u72 72) u78 78),(R (R Z3978 u72 72) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4026 u72 72),Z7798,(R u65 Z23 65)⟩,⟨Z1173,(R (R Z5092 u78 78) u100 100),Z1173,Z1173⟩,⟨Z2001,(R Z5634 u56 56),Z2001,Z2001⟩,⟨(R Z2835 u127 127),(R (R Z6719 u4 4) u68 68),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z307,(R Z4340 u103 103),Z307,Z307⟩,⟨Z1348,(R (R (R Z5183 u48 48) u56 56) u78 78),Z1348,Z1348⟩,⟨Z2215,(R (R Z5758 u60 60) u100 100),Z2215,Z2215⟩,⟨Z3081,(R (R Z6806 u4 4) u68 68),Z3081,Z3081⟩⟩,⟨⟨(R u12 Z575 12),(R Z4627 u103 103),(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u93 Z1489 93),(R Z5299 u56 56),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2360 109),(R (R Z6004 u4 4) u68 68),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3506,Z6903,Z3506,Z3506⟩⟩,⟨⟨(R Z986 u84 84),(R (R Z4828 u72 72) u100 100),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1772,(R Z5517 u56 56),Z1772,Z1772⟩,⟨(R u49 Z2578 49),Z6286,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3738,Z7346,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4146 u32 32) u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1199,(R (R Z5111 u56 56) u78 78),Z1199,Z1199⟩,⟨(R (R Z2082 u72 72) u100 100),(R (R Z5664 u100 100) u103 103),(R (R Z2082 u72 72) u100 100),(R (R Z2082 u72 72) u100 100)⟩,⟨(R Z2888 u128 128),(R (R Z6737 u4 4) u68 68),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z357,(R Z4426 u32 32),Z357,Z357⟩,⟨Z1375,Z5226,Z1375,Z1375⟩,⟨Z2237,Z5796,Z2237,Z2237⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z6823 u4 4) u68 68),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4753 u72 72) u78 78),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5436,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u80 Z2476 80),Z6050,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3547,Z7004,Z3547,Z3547⟩⟩,⟨⟨(R u29 Z1044 29),(R (R Z4846 u60 60) u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1824,(R (R Z5546 u48 48) u100 100),Z1824,Z1824⟩,⟨Z2626,Z6406,Z2626,Z2626⟩,⟨Z3818,Z7547,Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4178 u60 60) u78 78),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1254,(R (R (R Z5138 u32 32) u78 78) u100 100),Z1254,Z1254⟩,⟨Z2152,(R (R Z5698 u48 48) u56 56),Z2152,Z2152⟩,⟨(R Z2970 u60 60),(R (R Z6756 u4 4) u68 68),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z459,(R (R Z4514 u32 32) u100 100),Z459,Z459⟩,⟨Z1403,(R Z5247 u32 32),Z1403,Z1403⟩,⟨(R (R Z2294 u76 76) u100 100),(R (R (R Z5829 u48 48) u60 60) u103 103),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3339,(R (R Z6841 u4 4) u68 68),Z3339,Z3339⟩⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80),(R Z4772 u72 72),(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80)⟩,⟨(R u93 Z1591 93),(R (R Z5459 u32 32) u48 48),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2512 113),Z6090,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3632,Z7119,Z3632,Z3632⟩⟩,⟨⟨Z1118,(R (R Z4872 u56 56) u72 72),Z1118,Z1118⟩,⟨Z1937,(R Z5572 u48 48),Z1937,Z1937⟩,⟨(R u113 Z2713 113),Z6474,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3874,Z7637,Z3874,Z3874⟩⟩⟩,⟨⟨⟨Z263,Z4227,Z263,Z263⟩,⟨Z1324,(R Z5158 u78 78),Z1324,Z1324⟩,⟨Z2183,(R (R (R Z5727 u32 32) u48 48) u103 103),Z2183,Z2183⟩,⟨(R u63 Z3018 63),(R (R Z6774 u4 4) u68 68),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R u12 Z522 12),(R (R Z4538 u32 32) u56 56),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1452,(R (R Z5272 u48 48) u100 100),Z1452,Z1452⟩,⟨(R u109 Z2321 109),(R (R Z5968 u4 4) u68 68),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3452,(R (R Z6859 u4 4) u68 68),Z3452,Z3452⟩⟩,⟨⟨Z929,(R Z4807 u72 72),Z929,Z929⟩,⟨Z1712,(R (R Z5483 u48 48) u103 103),Z1712,Z1712⟩,⟨(R u49 Z2531 49),Z6154,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3680,Z7227,Z3680,Z3680⟩⟩,⟨⟨Z1144,(R Z5058 u78 78),Z1144,Z1144⟩,⟨Z1968,(R (R Z5604 u32 32) u56 56),Z1968,Z1968⟩,⟨Z2776,Z6560,Z2776,Z2776⟩,⟨(R Z3983 u72 72),Z7727,(R Z3983 u72 72),(R Z3983 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4032 u48 48) u72 72),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1181,(R Z5096 u78 78),Z1181,Z1181⟩,⟨Z2034,(R (R Z5643 u48 48) u56 56),Z2034,Z2034⟩,⟨(R (R Z2839 u103 103) u127 127),(R (R Z6723 u4 4) u68 68),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z320,(R Z4358 u60 60),Z320,Z320⟩,⟨Z1354,Z5209,Z1354,Z1354⟩,⟨Z2220,(R (R Z5769 u48 48) u100 100),Z2220,Z2220⟩,⟨Z3088,(R (R Z6810 u4 4) u68 68),Z3088,Z3088⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R (R Z4640 u60 60) u103 103),(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u93 Z1493 93),(R (R Z5307 u56 56) u60 60),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2395 45),(R (R Z6012 u4 4) u68 68),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3525,Z6946,Z3525,Z3525⟩⟩,⟨⟨(R u20 Z993 20),(R Z4832 u72 72),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1789,(R Z5524 u103 103),Z1789,Z1789⟩,⟨(R u49 Z2590 49),Z6356,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3765,Z7490,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4152 u78 78) u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1204,(R Z5118 u78 78),Z1204,Z1204⟩,⟨(R u45 Z2090 45),(R (R Z5669 u60 60) u100 100),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R Z2892 u128 128),(R (R Z6741 u4 4) u68 68),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R (R Z375 u4 4) u16 16),(R Z4450 u48 48),(R (R Z375 u4 4) u16 16),(R (R Z375 u4 4) u16 16)⟩,⟨Z1382,(R Z5230 u48 48),Z1382,Z1382⟩,⟨Z2241,(R Z5803 u56 56),Z2241,Z2241⟩,⟨(R u62 (R Z3183 u61 61) 62),(R (R Z6827 u4 4) u68 68),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨(R Z745 u16 16),(R (R (R Z4757 u32 32) u72 72) u78 78),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1531 93),(R Z5440 u60 60),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2491 49),Z6060,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3566,Z7055,Z3566,Z3566⟩⟩,⟨⟨(R u93 Z1077 93),(R (R Z4852 u32 32) u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1832,(R Z5554 u48 48),Z1832,Z1832⟩,⟨Z2659,Z6428,Z2659,Z2659⟩,⟨Z3830,Z7572,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4198,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1281 93),(R (R Z5142 u32 32) u78 78),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2160,(R (R Z5710 u32 32) u100 100),Z2160,Z2160⟩,⟨Z2986,(R (R Z6760 u4 4) u68 68),Z2986,Z2986⟩⟩,⟨⟨(R u12 Z475 12),(R Z4519 u32 32),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1409,Z5252,Z1409,Z1409⟩,⟨(R u45 Z2302 45),(R (R Z5847 u56 56) u60 60),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3385,(R (R Z6845 u4 4) u68 68),Z3385,Z3385⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4777 u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u80 Z1644 80),(R Z5466 u100 100),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2516 113),Z6120,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3639,Z7129,Z3639,Z3639⟩⟩,⟨⟨Z1122,(R (R (R Z4878 u48 48) u72 72) u103 103),Z1122,Z1122⟩,⟨Z1946,(R (R Z5578 u48 48) u60 60),Z1946,Z1946⟩,⟨Z2734,Z6496,Z2734,Z2734⟩,⟨Z3878,Z7655,Z3878,Z3878⟩⟩⟩,⟨⟨⟨Z270,(R Z4236 u48 48),Z270,Z270⟩,⟨Z1330,(R (R Z5162 u60 60) u78 78),Z1330,Z1330⟩,⟨Z2187,(R (R Z5734 u32 32) u56 56),Z2187,Z2187⟩,⟨Z3033,(R (R Z6793 u4 4) u68 68),Z3033,Z3033⟩⟩,⟨⟨Z555,(R Z4555 u100 100),Z555,Z555⟩,⟨(R (R Z1465 u76 76) u84 84),Z5278,(R (R Z1465 u76 76) u84 84),(R (R Z1465 u76 76) u84 84)⟩,⟨(R u109 Z2325 109),(R (R Z5980 u4 4) u68 68),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3458,(R (R Z6864 u4 4) u68 68),Z3458,Z3458⟩⟩,⟨⟨(R Z933 u84 84),(R Z4813 u72 72),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1733,(R Z5490 u56 56),Z1733,Z1733⟩,⟨(R u113 Z2551 113),Z6182,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3689,Z7269,Z3689,Z3689⟩⟩,⟨⟨Z1148,(R (R Z5063 u78 78) u100 100),Z1148,Z1148⟩,⟨Z1973,(R (R Z5612 u48 48) u100 100),Z1973,Z1973⟩,⟨Z2783,Z6632,Z2783,Z2783⟩,⟨(R Z3994 u72 72),Z7741,(R Z3994 u72 72),(R Z3994 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4122 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1187,(R Z5102 u78 78),Z1187,Z1187⟩,⟨(R Z2053 u56 56),(R Z5654 u32 32),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z2872,(R (R Z6727 u4 4) u68 68),Z2872,Z2872⟩⟩,⟨⟨Z343,(R Z4378 u32 32),Z343,Z343⟩,⟨Z1358,(R Z5214 u103 103),Z1358,Z1358⟩,⟨Z2225,(R (R Z5775 u56 56) u100 100),Z2225,Z2225⟩,⟨Z3098,(R (R Z6814 u4 4) u68 68),Z3098,Z3098⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4694 u48 48) u56 56),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1497 93),(R Z5423 u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2409 109),(R (R Z6020 u4 4) u68 68),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3533,Z6952,Z3533,Z3533⟩⟩,⟨⟨(R u20 Z1000 20),(R (R Z4838 u32 32) u72 72),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z5533 u32 32),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u113 Z2604 113),Z6382,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3774,Z7505,Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4159 u78 78) u103 103),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1229,(R (R Z5123 u56 56) u78 78),Z1229,Z1229⟩,⟨(R u109 Z2121 109),(R Z5675 u48 48),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2928 113),(R (R Z6745 u4 4) u68 68),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4470 u32 32),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1388,(R Z5237 u100 100),Z1388,Z1388⟩,⟨(R u12 Z2251 12),(R (R Z5811 u56 56) u60 60),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3318,(R (R Z6832 u4 4) u68 68),Z3318,Z3318⟩⟩,⟨⟨Z750,(R (R Z4761 u72 72) u78 78),Z750,Z750⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z5449 u48 48),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u49 Z2502 49),Z6072,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3578,Z7091,Z3578,Z3578⟩⟩,⟨⟨Z1095,(R (R (R Z4856 u32 32) u60 60) u72 72),Z1095,Z1095⟩,⟨Z1871,(R Z5560 u103 103),Z1871,Z1871⟩,⟨(R (R Z2677 u84 84) u100 100),Z6436,(R (R Z2677 u84 84) u100 100),(R (R Z2677 u84 84) u100 100)⟩,⟨Z3850,Z7583,Z3850,Z3850⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4211 u32 32),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1293 93),(R (R Z5148 u78 78) u100 100),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2170,(R (R (R Z5714 u32 32) u60 60) u100 100),Z2170,Z2170⟩,⟨(R Z2993 u126 126),(R (R Z6766 u4 4) u68 68),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R (R Z4524 u32 32) u103 103),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨Z1413,(R (R Z5258 u32 32) u100 100),Z1413,Z1413⟩,⟨(R u109 Z2313 109),(R (R (R Z5863 u48 48) u56 56) u60 60),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3393,(R (R Z6850 u4 4) u68 68),Z3393,Z3393⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4799 u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5470 u60 60) u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2522,Z6130,Z2522,Z2522⟩,⟨Z3649,Z7154,Z3649,Z3649⟩⟩,⟨⟨Z1132,(R (R Z4885 u56 56) u72 72),Z1132,Z1132⟩,⟨Z1956,(R Z5593 u48 48),Z1956,Z1956⟩,⟨(R u62 Z2752 62),Z6521,(R u62 Z2752 62),(R u62 Z2752 62)⟩,⟨Z3882,Z7669,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R (R Z295 u72 72) u78 78),Z4314,(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨Z1337,(R (R (R Z5168 u56 56) u78 78) u103 103),Z1337,Z1337⟩,⟨Z2198,(R (R Z5740 u32 32) u60 60),Z2198,Z2198⟩,⟨Z3045,(R (R Z6797 u4 4) u68 68),Z3045,Z3045⟩⟩,⟨⟨(R Z559 u76 76),(R Z4564 u100 100),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1477 29),(R Z5285 u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2334 45),(R (R Z5988 u4 4) u68 68),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3464,(R (R Z6869 u4 4) u68 68),Z3464,Z3464⟩⟩,⟨⟨(R u20 Z945 20),(R Z4817 u72 72),(R u20 Z945 20),(R u20 Z945 20)⟩,⟨Z1755,(R Z5496 u60 60),Z1755,Z1755⟩,⟨(R u113 Z2555 113),Z6208,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3708,Z7321,Z3708,Z3708⟩⟩,⟨⟨Z1155,(R Z5067 u78 78),Z1155,Z1155⟩,⟨Z1983,Z5619,Z1983,Z1983⟩,⟨Z2787,Z6660,Z2787,Z2787⟩,⟨(R (R Z4006 u32 32) u72 72),Z7749,(R (R Z4006 u32 32) u72 72),(R (R Z4006 u32 32) u72 72)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4017 u72 72) u103 103),Z7778,(R u65 Z20 65)⟩,⟨Z1169,(R Z5089 u78 78),Z1169,Z1169⟩,⟨Z1998,(R (R Z5628 u56 56) u103 103),Z1998,Z1998⟩,⟨Z2817,(R (R Z6715 u4 4) u68 68),Z2817,Z2817⟩⟩,⟨⟨Z300,Z4334,Z300,Z300⟩,⟨Z1345,(R (R Z5178 u48 48) u78 78),Z1345,Z1345⟩,⟨Z2212,(R Z5754 u100 100),Z2212,Z2212⟩,⟨(R Z3050 u127 127),(R (R Z6802 u4 4) u68 68),(R Z3050 u127 127),(R Z3050 u127 127)⟩⟩,⟨⟨Z564,(R Z4611 u60 60),Z564,Z564⟩,⟨(R u93 Z1486 93),(R Z5293 u48 48),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u62 (R u45 Z2339 45) 62),(R (R Z5998 u4 4) u68 68),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3495,(R (R Z6875 u4 4) u68 68),Z3495,Z3495⟩⟩,⟨⟨(R Z983 u84 84),(R (R Z4823 u60 60) u72 72),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R Z1762 u100 100),Z5512,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2575,Z6252,Z2575,Z2575⟩,⟨Z3722,Z7341,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4134 u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1196,(R (R Z5107 u78 78) u103 103),Z1196,Z1196⟩,⟨(R (R (R Z2078 u72 72) u100 100) u103 103),(R (R Z5659 u32 32) u56 56),(R (R (R Z2078 u72 72) u100 100) u103 103),(R (R (R Z2078 u72 72) u100 100) u103 103)⟩,⟨Z2882,(R (R Z6734 u4 4) u68 68),Z2882,Z2882⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R Z4406 u56 56),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1369,Z5223,Z1369,Z1369⟩,⟨Z2233,(R (R Z5791 u48 48) u103 103),Z2233,Z2233⟩,⟨(R Z3103 u128 128),(R (R Z6820 u4 4) u68 68),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z4700 u48 48) u60 60),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1506 29),(R Z5432 u32 32),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u80 Z2470 80),Z6036,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3542,Z6977,Z3542,Z3542⟩⟩,⟨⟨(R u20 (R Z1014 u4 4) 20),(R Z4843 u72 72),(R u20 (R Z1014 u4 4) 20),(R u20 (R Z1014 u4 4) 20)⟩,⟨Z1820,(R (R Z5538 u32 32) u56 56),Z1820,Z1820⟩,⟨(R u113 Z2615 113),Z6402,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3813,Z7520,Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4171 u48 48) u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1250 u72 72) u84 84),(R (R Z5130 u78 78) u103 103),(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨Z2138,(R Z5688 u48 48),Z2138,Z2138⟩,⟨Z2946,(R (R Z6753 u4 4) u68 68),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z447 65),(R Z4496 u48 48),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1400,(R Z5242 u48 48),Z1400,Z1400⟩,⟨Z2280,(R (R Z5824 u56 56) u103 103),Z2280,Z2280⟩,⟨Z3333,(R (R Z6837 u4 4) u68 68),Z3333,Z3333⟩⟩,⟨⟨Z776,(R Z4769 u72 72),Z776,Z776⟩,⟨(R u93 Z1581 93),(R (R Z5456 u32 32) u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2509 113),Z6082,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3595,Z7103,Z3595,Z3595⟩⟩,⟨⟨Z1114,(R (R Z4868 u72 72) u103 103),Z1114,Z1114⟩,⟨Z1924,(R Z5567 u48 48),Z1924,Z1924⟩,⟨(R u49 Z2682 49),Z6468,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3866,Z7614,Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z260,(R Z4223 u103 103),Z260,Z260⟩,⟨Z1321,(R (R (R Z5153 u56 56) u78 78) u100 100),Z1321,Z1321⟩,⟨Z2179,(R (R Z5722 u32 32) u60 60),Z2179,Z2179⟩,⟨Z2999,(R (R Z6771 u4 4) u68 68),Z2999,Z2999⟩⟩,⟨⟨Z512,(R (R Z4534 u32 32) u48 48),Z512,Z512⟩,⟨Z1440,(R (R Z5269 u100 100) u103 103),Z1440,Z1440⟩,⟨(R u109 Z2318 109),(R (R Z5962 u4 4) u68 68),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3433,(R (R Z6856 u4 4) u68 68),Z3433,Z3433⟩⟩,⟨⟨Z908,(R Z4804 u72 72),Z908,Z908⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5478 u60 60),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2528 49),Z6148,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3675,Z7204,Z3675,Z3675⟩⟩,⟨⟨Z1140,(R (R (R Z4894 u48 48) u56 56) u72 72),Z1140,Z1140⟩,⟨Z1965,(R Z5601 u32 32),Z1965,Z1965⟩,⟨Z2770,Z6544,Z2770,Z2770⟩,⟨(R (R Z3979 u72 72) u78 78),Z7706,(R (R Z3979 u72 72) u78 78),(R (R Z3979 u72 72) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4027 u72 72),Z7809,(R u65 Z24 65)⟩,⟨Z1175,(R Z5093 u78 78),Z1175,Z1175⟩,⟨Z2002,(R Z5635 u60 60),Z2002,Z2002⟩,⟨(R Z2836 u103 103),(R (R Z6720 u4 4) u68 68),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z308,(R Z4350 u48 48),Z308,Z308⟩,⟨Z1349,(R (R (R Z5184 u48 48) u60 60) u78 78),Z1349,Z1349⟩,⟨Z2217,(R (R (R Z5763 u48 48) u100 100) u103 103),Z2217,Z2217⟩,⟨Z3082,(R (R Z6807 u4 4) u68 68),Z3082,Z3082⟩⟩,⟨⟨(R u12 Z581 12),(R Z4628 u103 103),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u93 Z1490 93),(R Z5300 u60 60),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2382,(R (R Z6006 u4 4) u68 68),Z2382,Z2382⟩,⟨Z3508,Z6905,Z3508,Z3508⟩⟩,⟨⟨Z988,(R Z4829 u72 72),Z988,Z988⟩,⟨Z1773,(R Z5521 u32 32),Z1773,Z1773⟩,⟨(R u49 Z2579 49),Z6350,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3741,Z7351,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4147 u32 32) u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1200,(R (R Z5112 u60 60) u78 78),Z1200,Z1200⟩,⟨Z2083,(R Z5666 u100 100),Z2083,Z2083⟩,⟨Z2889,(R (R Z6738 u4 4) u68 68),Z2889,Z2889⟩⟩,⟨⟨Z363,(R Z4438 u103 103),Z363,Z363⟩,⟨Z1376,(R Z5227 u103 103),Z1376,Z1376⟩,⟨Z2238,(R Z5798 u56 56),Z2238,Z2238⟩,⟨(R u64 (R u62 Z3169 62) 64),(R (R Z6824 u4 4) u68 68),(R u64 (R u62 Z3169 62) 64),(R u64 (R u62 Z3169 62) 64)⟩⟩,⟨⟨Z696,(R (R Z4754 u72 72) u78 78),Z696,Z696⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5437,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u80 Z2479 80),Z6052,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3550,Z7009,Z3550,Z3550⟩⟩,⟨⟨Z1065,(R (R (R Z4849 u32 32) u72 72) u100 100),Z1065,Z1065⟩,⟨Z1826,(R (R Z5547 u56 56) u100 100),Z1826,Z1826⟩,⟨Z2628,Z6408,Z2628,Z2628⟩,⟨Z3823,Z7567,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4179 u60 60) u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u29 Z1255 29),(R (R Z5139 u32 32) u78 78),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2156,(R (R Z5699 u48 48) u60 60),Z2156,Z2156⟩,⟨Z2975,(R (R Z6757 u4 4) u68 68),Z2975,Z2975⟩⟩,⟨⟨(R u12 Z460 12),(R (R Z4515 u32 32) u100 100),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1406,(R Z5248 u100 100),Z1406,Z1406⟩,⟨(R u45 Z2297 45),(R (R (R Z5832 u56 56) u60 60) u103 103),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3372,(R (R Z6842 u4 4) u68 68),Z3372,Z3372⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R (R Z4774 u72 72) u100 100),(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u93 Z1593 93),(R (R Z5460 u32 32) u56 56),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2513 113),Z6094,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3633,Z7120,Z3633,Z3633⟩⟩,⟨⟨Z1119,(R (R Z4873 u60 60) u72 72),Z1119,Z1119⟩,⟨Z1940,(R Z5573 u56 56),Z1940,Z1940⟩,⟨(R u113 Z2719 113),Z6476,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3875,Z7638,Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z267,Z4230,Z267,Z267⟩,⟨Z1327,(R Z5159 u78 78),Z1327,Z1327⟩,⟨Z2184,(R (R (R Z5728 u32 32) u56 56) u103 103),Z2184,Z2184⟩,⟨(R Z3023 u60 60),(R (R Z6775 u4 4) u68 68),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z531,(R (R Z4539 u32 32) u56 56),Z531,Z531⟩,⟨(R (R Z1460 u76 76) u84 84),(R (R Z5273 u56 56) u100 100),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u109 Z2322 109),(R (R Z5974 u4 4) u68 68),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3454,(R (R Z6860 u4 4) u68 68),Z3454,Z3454⟩⟩,⟨⟨(R Z930 u84 84),(R (R Z4808 u48 48) u72 72),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1723,(R (R Z5485 u60 60) u103 103),Z1723,Z1723⟩,⟨(R u49 Z2532 49),Z6156,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3682,Z7238,Z3682,Z3682⟩⟩,⟨⟨Z1145,(R Z5059 u78 78),Z1145,Z1145⟩,⟨Z1969,(R (R Z5605 u32 32) u60 60),Z1969,Z1969⟩,⟨Z2779,Z6572,Z2779,Z2779⟩,⟨(R Z3990 u72 72),Z7733,(R Z3990 u72 72),(R Z3990 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4034 u56 56) u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1182,(R (R Z5097 u48 48) u78 78),Z1182,Z1182⟩,⟨Z2037,(R (R Z5644 u48 48) u60 60),Z2037,Z2037⟩,⟨Z2867,(R (R Z6724 u4 4) u68 68),Z2867,Z2867⟩⟩,⟨⟨Z323,(R Z4360 u60 60),Z323,Z323⟩,⟨Z1355,Z5210,Z1355,Z1355⟩,⟨Z2222,(R (R Z5770 u56 56) u100 100),Z2222,Z2222⟩,⟨Z3092,(R (R Z6811 u4 4) u68 68),Z3092,Z3092⟩⟩,⟨⟨(R (R u12 (R Z590 u4 4) 12) u16 16),Z4651,(R (R u12 (R Z590 u4 4) 12) u16 16),(R (R u12 (R Z590 u4 4) 12) u16 16)⟩,⟨(R u93 Z1494 93),Z5418,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u63 (R u45 Z2396 45) 63),(R (R Z6014 u4 4) u68 68),(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3528,Z6947,Z3528,Z3528⟩⟩,⟨⟨(R u20 Z994 20),(R (R Z4833 u48 48) u72 72),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1791,Z5526,Z1791,Z1791⟩,⟨(R u49 Z2591 49),Z6358,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3767,Z7495,Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4154 u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u20 Z1207 20),(R (R Z5119 u78 78) u103 103),(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨(R u109 Z2110 109),(R Z5672 u103 103),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u49 Z2895 49),(R (R Z6742 u4 4) u68 68),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z377 u16 16),(R Z4451 u48 48),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1383,(R Z5231 u56 56),Z1383,Z1383⟩,⟨Z2242,(R Z5804 u60 60),Z2242,Z2242⟩,⟨(R u64 (R u63 Z3216 63) 64),(R (R Z6829 u4 4) u68 68),(R u64 (R u63 Z3216 63) 64),(R u64 (R u63 Z3216 63) 64)⟩⟩,⟨⟨(R Z746 u16 16),(R (R (R Z4758 u72 72) u78 78) u100 100),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1553,(R Z5443 u32 32),Z1553,Z1553⟩,⟨(R u49 Z2495 49),Z6062,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3572,Z7056,Z3572,Z3572⟩⟩,⟨⟨(R u93 Z1082 93),(R (R Z4853 u32 32) u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1835,(R Z5555 u56 56),Z1835,Z1835⟩,⟨Z2665,Z6430,Z2665,Z2665⟩,⟨Z3842,Z7575,Z3842,Z3842⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4202,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1286 93),(R (R (R Z5143 u32 32) u48 48) u78 78),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2161,(R (R Z5711 u32 32) u100 100),Z2161,Z2161⟩,⟨Z2987,(R (R Z6761 u4 4) u68 68),Z2987,Z2987⟩⟩,⟨⟨Z478,(R Z4520 u32 32),Z478,Z478⟩,⟨Z1410,(R Z5253 u48 48),Z1410,Z1410⟩,⟨(R u45 Z2303 45),(R (R Z5853 u48 48) u56 56),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3388,(R (R Z6846 u4 4) u68 68),Z3388,Z3388⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4778 u72 72),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u80 Z1646 80),(R Z5467 u100 100),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u113 Z2517 113),Z6122,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3642,Z7138,Z3642,Z3642⟩⟩,⟨⟨Z1124,(R (R (R Z4880 u60 60) u72 72) u103 103),Z1124,Z1124⟩,⟨Z1948,(R (R Z5581 u56 56) u60 60),Z1948,Z1948⟩,⟨(R u62 Z2742 62),Z6506,(R u62 Z2742 62),(R u62 Z2742 62)⟩,⟨Z3879,Z7661,Z3879,Z3879⟩⟩⟩,⟨⟨⟨Z283,(R Z4239 u56 56),Z283,Z283⟩,⟨Z1333,(R (R Z5165 u78 78) u103 103),Z1333,Z1333⟩,⟨Z2188,(R (R Z5735 u32 32) u60 60),Z2188,Z2188⟩,⟨Z3034,(R (R Z6794 u4 4) u68 68),Z3034,Z3034⟩⟩,⟨⟨Z556,(R Z4556 u100 100),Z556,Z556⟩,⟨(R u29 Z1468 29),Z5279,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2326 109),(R (R Z5982 u4 4) u68 68),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3460,(R (R Z6865 u4 4) u68 68),Z3460,Z3460⟩⟩,⟨⟨Z934,(R Z4814 u72 72),Z934,Z934⟩,⟨Z1735,(R Z5491 u60 60),Z1735,Z1735⟩,⟨(R u113 Z2552 113),Z6190,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3690,Z7275,Z3690,Z3690⟩⟩,⟨⟨Z1149,(R Z5064 u78 78),Z1149,Z1149⟩,⟨Z1974,(R (R Z5613 u56 56) u100 100),Z1974,Z1974⟩,⟨(R Z2784 u126 126),Z6636,(R Z2784 u126 126),(R Z2784 u126 126)⟩,⟨(R Z3998 u72 72),Z7742,(R Z3998 u72 72),(R Z3998 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4123 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1192,(R Z5103 u78 78),Z1192,Z1192⟩,⟨(R (R Z2054 u48 48) u56 56),(R (R Z5655 u32 32) u103 103),(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,⟨Z2873,(R (R Z6728 u4 4) u68 68),Z2873,Z2873⟩⟩,⟨⟨(R Z347 u72 72),Z4388,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1359,Z5215,Z1359,Z1359⟩,⟨Z2229,(R (R (R Z5779 u48 48) u56 56) u100 100),Z2229,Z2229⟩,⟨(R Z3099 u128 128),(R (R Z6815 u4 4) u68 68),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4696 u48 48) u56 56),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1498 93),Z5424,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2412 109),(R (R Z6022 u4 4) u68 68),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3536,Z6959,Z3536,Z3536⟩⟩,⟨⟨(R u20 Z1002 20),(R (R Z4839 u72 72) u100 100),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R Z5534 u32 32) u103 103),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u113 Z2605 113),Z6384,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3793,Z7506,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4162 u78 78),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1231,(R (R Z5124 u60 60) u78 78),Z1231,Z1231⟩,⟨(R u109 Z2122 109),(R Z5676 u56 56),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2933 113),(R (R Z6748 u4 4) u68 68),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4474 u100 100),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1391,Z5238,Z1391,Z1391⟩,⟨(R u12 Z2257 12),(R (R Z5818 u48 48) u103 103),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3319,(R (R Z6833 u4 4) u68 68),Z3319,Z3319⟩⟩,⟨⟨(R u80 Z755 80),(R (R Z4762 u72 72) u78 78),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1567 29),(R Z5450 u56 56),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2505 49),Z6074,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3589,Z7095,Z3589,Z3589⟩⟩,⟨⟨Z1096,(R (R Z4859 u72 72) u100 100),Z1096,Z1096⟩,⟨(R u45 Z1873 45),(R (R Z5561 u48 48) u103 103),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R (R Z2678 u84 84) u100 100),Z6444,(R (R Z2678 u84 84) u100 100),(R (R Z2678 u84 84) u100 100)⟩,⟨Z3852,Z7584,Z3852,Z3852⟩⟩⟩,⟨⟨⟨Z244,(R Z4215 u100 100),Z244,Z244⟩,⟨(R u93 Z1299 93),(R (R (R Z5149 u78 78) u100 100) u103 103),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2171,(R (R Z5717 u32 32) u103 103),Z2171,Z2171⟩,⟨(R Z2994 u126 126),(R (R Z6767 u4 4) u68 68),(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R Z4526 u32 32),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R u20 Z1415 20),(R (R Z5260 u32 32) u103 103),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u109 Z2314 109),(R (R Z5954 u4 4) u68 68),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3395,(R (R Z6851 u4 4) u68 68),Z3395,Z3395⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4800 u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5473 u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2523 49),Z6134,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3651,Z7158,Z3651,Z3651⟩⟩,⟨⟨Z1133,(R (R Z4886 u60 60) u72 72),Z1133,Z1133⟩,⟨Z1957,(R Z5594 u56 56),Z1957,Z1957⟩,⟨(R u62 Z2754 62),Z6522,(R u62 Z2754 62),(R u62 Z2754 62)⟩,⟨Z3883,Z7697,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R Z296 u72 72),Z4316,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1341,(R (R (R Z5169 u60 60) u78 78) u103 103),Z1341,Z1341⟩,⟨Z2199,(R (R (R Z5743 u32 32) u48 48) u56 56),Z2199,Z2199⟩,⟨(R Z3046 u127 127),(R (R Z6798 u4 4) u68 68),(R Z3046 u127 127),(R Z3046 u127 127)⟩⟩,⟨⟨(R Z560 u76 76),(R Z4567 u100 100),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1478 29),(R Z5286 u103 103),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R Z5990 u4 4) u68 68),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3465,(R (R Z6870 u4 4) u68 68),Z3465,Z3465⟩⟩,⟨⟨Z962,(R (R Z4818 u72 72) u103 103),Z962,Z962⟩,⟨Z1756,(R (R Z5499 u48 48) u56 56),Z1756,Z1756⟩,⟨(R u113 Z2556 113),Z6212,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3710,Z7328,Z3710,Z3710⟩⟩,⟨⟨Z1158,(R (R Z5068 u48 48) u78 78),Z1158,Z1158⟩,⟨Z1984,(R Z5620 u48 48),Z1984,Z1984⟩,⟨(R u63 Z2801 63),Z6664,(R u63 Z2801 63),(R u63 Z2801 63)⟩,⟨(R (R Z4007 u32 32) u72 72),Z7769,(R (R Z4007 u32 32) u72 72),(R (R Z4007 u32 32) u72 72)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31918 ok31918)
