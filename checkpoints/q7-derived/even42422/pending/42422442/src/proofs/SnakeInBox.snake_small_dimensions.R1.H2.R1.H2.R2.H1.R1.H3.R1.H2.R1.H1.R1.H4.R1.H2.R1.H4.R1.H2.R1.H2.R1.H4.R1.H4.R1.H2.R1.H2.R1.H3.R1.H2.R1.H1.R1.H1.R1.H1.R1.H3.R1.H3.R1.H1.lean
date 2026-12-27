import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s38521 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522863) (lf 114358336749576) (lf 57349)) (node (lf 15772016811) (lf 10603446288) (lf 130853024677926) (lf 15772016811)) (node (lf 1646665) (lf 8264961087021922041886) (lf 1646665) (lf 1646665)) (node (lf 9003074085041038983332) (lf 698134917183275016) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 7305658333200028598407) (lf 3342697) (lf 7305649321597894688782) (lf 7305658333200028598407)) (node (lf 12148170899) (lf 1135006070465789968) (lf 9003056051943247773766) (lf 12148170899)) (node (lf 8707854109071898132620) (lf 1008918473160097832) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104127393965) (lf 1130533258372415502) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 14161191059) (lf 12080144436) (lf 936845489449074708) (lf 14161191059)) (node (lf 11511308765289750364200) (lf 917544) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 12617996332616565440534) (lf 918829989012013102) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 134705544077493) (lf 1130512369261789222) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1843359) (lf 138549404860456) (lf 8707908120375079010326) (lf 1843359)) (node (lf 12953575607) (lf 136352864600136) (lf 12953575607) (lf 12953575607)) (node (lf 6510338079) (lf 1116992771199991862) (lf 6510338079) (lf 6510338079)) (node (lf 17114718431) (lf 1130534362313244752) (lf 17114718431) (lf 17114718431)))) (node (node (node (lf 1335435) (lf 3440961) (lf 792723703766220812) (lf 1335435)) (node (lf 103915728511117) (lf 86864103194640) (lf 936857585956028486) (lf 103915728511117)) (node (lf 57729796874249) (lf 9150548917749667250206) (lf 57729796874249) (lf 57729796874249)) (node (lf 1892519) (lf 882790748243132424) (lf 1892519) (lf 1892519))) (node (node (lf 2885787659) (lf 3375485) (lf 1062946278613024782) (lf 2885787659)) (node (lf 134702591025331) (lf 954873077803057168) (lf 134702591025331) (lf 134702591025331)) (node (lf 7583965257) (lf 1135030259721961512) (lf 7583965257) (lf 7583965257)) (node (lf 139654017663206) (lf 891797948303196180) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 14295670933) (lf 14362001443) (lf 108861583835156) (lf 14295670933)) (node (lf 499755) (lf 139649520484396) (lf 499755) (lf 499755)) (node (lf 12691900407449786155080) (lf 7527136372163099492404) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 17114751191) (lf 138001864065092) (lf 17114751191) (lf 17114751191))) (node (node (lf 88253503491431971867082756) (lf 1144009973803499566) (lf 1062946280089419812) (lf 88253503491431971867082756)) (node (lf 175926223011896) (lf 123159664394326) (lf 175926223011896) (lf 175926223011896)) (node (lf 1585320401457348688) (lf 1008911877164236864) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3547567) (lf 16846274670) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9463472261) (lf 3391821) (lf 7305793435686459179020) (lf 9463472261)) (node (lf 11142328842320922066958) (lf 112155286634512) (lf 8560172056890246201400) (lf 11142328842320922066958)) (node (lf 1044949476249747592) (lf 864786790262095912) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 136355080093924) (lf 1130494775330652172) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 112711552835717) (lf 1597456) (lf 8707800029585975410702) (lf 112711552835717)) (node (lf 1499191) (lf 1117015860944044048) (lf 1499191) (lf 1499191)) (node (lf 123159329734856) (lf 8264961094718503436332) (lf 123159329734856) (lf 123159329734856)) (node (lf 16443662547) (lf 1130504671606538262) (lf 16443662547) (lf 16443662547))) (node (node (lf 10671546503) (lf 17046986878) (lf 9002749780780306956310) (lf 10671546503)) (node (lf 1466539) (lf 112162266251316) (lf 1466539) (lf 1466539)) (node (lf 1810643) (lf 9150539922645040398388) (lf 1810643) (lf 1810643)) (node (lf 8121131065) (lf 1130517868027969592) (lf 8121131065) (lf 8121131065))) (node (node (lf 56628003282983) (lf 900825483422728227) (lf 114360215797796) (lf 56628003282983)) (node (lf 55531042086981) (lf 810734797835272222) (lf 55531042086981) (lf 55531042086981)) (node (lf 1876163) (lf 9371909869724328706120) (lf 1876163) (lf 1876163)) (node (lf 3178773) (lf 792723703497785352) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1543626759) (lf 3391835) (lf 7305577264003856629774) (lf 1543626759)) (node (lf 7010555477762724118670) (lf 1144008871808172048) (lf 7674737355146901635140) (lf 7010555477762724118670)) (node (lf 100344827939109294114897932) (lf 1144014369366392872) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68726792478797) (lf 738668406630473742) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 86871016292486) (lf 13087146000) (lf 6125057704176870785044) (lf 86871016292486)) (node (lf 12819292327) (lf 117658348077086) (lf 12819292327) (lf 12819292327)) (node (lf 7852433429) (lf 7379517380278345973806) (lf 7852433429) (lf 7852433429)) (node (lf 112434676557187076642734132) (lf 882795697320525860) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 12416360585) (lf 107212987826206) (lf 1098975076168925206) (lf 12416360585)) (node (lf 16980123837) (lf 138550679928886) (lf 16980123837) (lf 16980123837)) (node (lf 6510321741) (lf 9371810780636921724982) (lf 6510321741) (lf 6510321741)) (node (lf 14020088513050675347516) (lf 1130533261996294212) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 31338833174537) (lf 1135019267223158860) (lf 8560118003799113007142) (lf 31338833174537)) (node (lf 7822338331541218279556) (lf 9371720695450234617886) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7047258149) (lf 9371909876321398472788) (lf 7047258149) (lf 7047258149)) (node (lf 3260709) (lf 1098975075229401096) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 548871) (lf 3408183) (lf 129751499767816) (lf 548871)) (node (lf 59926403964941) (lf 12080021520) (lf 936849889374634040) (lf 59926403964941)) (node (lf 5436416071) (lf 9298023791147809767454) (lf 5436416071) (lf 5436416071)) (node (lf 7047274535) (lf 698139315229851656) (lf 7047274535) (lf 7047274535))) (node (node (lf 22541129293829) (lf 3375473) (lf 90169483231246) (lf 22541129293829)) (node (lf 1482805) (lf 954863182198259728) (lf 134153707094086) (lf 1482805)) (node (lf 5436399631) (lf 1144026463994478632) (lf 5436399631) (lf 5436399631)) (node (lf 1135037413930401964) (lf 10403037198) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 7748434236364146507923) (lf 13087719478) (lf 7674674278363839266836) (lf 7748434236364146507923)) (node (lf 12416639157) (lf 95669054717996) (lf 12416639157) (lf 12416639157)) (node (lf 14967038151) (lf 9150548926545760272430) (lf 14967038151) (lf 14967038151)) (node (lf 9150688575524852891828) (lf 1130533259983028262) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 303139) (lf 1008900885470511148) (lf 130851950936086) (lf 303139)) (node (lf 12819292335) (lf 117661435084876) (lf 12819292335) (lf 12819292335)) (node (lf 1040479) (lf 8265042170506912530496) (lf 1040479) (lf 1040479)) (node (lf 3187075) (lf 1130533264412213352) (lf 3187075) (lf 3187075)))) (node (node (node (lf 7158066364012550996100) (lf 3547567) (lf 7231871351402665394188) (lf 7158066364012550996100)) (node (lf 6936768500368374268044) (lf 864777994168942608) (lf 13288996934) (lf 6936768500368374268044)) (node (lf 110514274869385) (lf 9371954882630858309662) (lf 110514274869385) (lf 110514274869385)) (node (lf 66528037642281) (lf 936833943771676680) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 13624254603) (lf 3473789) (lf 7674674275065304383502) (lf 13624254603)) (node (lf 103916265447589) (lf 1008918473160097808) (lf 103916265447589) (lf 103916265447589)) (node (lf 7583965201) (lf 139646433361960) (lf 7583965201) (lf 7583965201)) (node (lf 139654017630382) (lf 1130531059751780372) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 30238650327059) (lf 15033720928) (lf 9003056024455457079316) (lf 30238650327059)) (node (lf 516123) (lf 109962840309806) (lf 516123) (lf 516123)) (node (lf 1549304248956272712) (lf 9298023803242437673012) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 17114652855) (lf 127555161251944) (lf 17114652855) (lf 17114652855))) (node (node (lf 88255274414894044026257412) (lf 1008905283517022260) (lf 8560118002699601379364) (lf 88255274414894044026257412)) (node (lf 12953526449) (lf 139652339056726) (lf 12953526449) (lf 12953526449)) (node (lf 843877) (lf 7822338331533634011208) (lf 843877) (lf 843877)) (node (lf 3227913) (lf 8559919828922833928200) (lf 3227913) (lf 3227913)))) (node (node (node (lf 10000375941) (lf 3359055) (lf 8560181039900245147660) (lf 10000375941)) (node (lf 97318524510351) (lf 136347495235600) (lf 9002902921859335503928) (lf 97318524510351)) (node (lf 15772262603) (lf 95665028186152) (lf 15772262603) (lf 15772262603)) (node (lf 136355080077512) (lf 882790748511567884) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 112161729912970) (lf 13086556176) (lf 129751902421006) (lf 112161729912970)) (node (lf 11437260579666835947558) (lf 139646433361936) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 15034097864) (lf 7822320301741961707564) (lf 15034097864) (lf 15034097864)) (node (lf 16309182643) (lf 1130517865746268182) (lf 16309182643) (lf 16309182643))) (node (node (lf 14429642887) (lf 774708756708950046) (lf 7231871356900223533078) (lf 14429642887)) (node (lf 2056363) (lf 12080513076) (lf 2056363) (lf 2056363)) (node (lf 1827027) (lf 1008905280094470196) (lf 1827027) (lf 1827027)) (node (lf 16712114361) (lf 1071957876786708536) (lf 16712114361) (lf 16712114361))) (node (node (lf 88859811120685952352403462) (lf 105564055928896) (lf 129753378816036) (lf 88859811120685952352403462)) (node (lf 97926681079912863791333380) (lf 918821190502776862) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892547) (lf 9372062992111659581512) (lf 1892547) (lf 1892547)) (node (lf 3162391) (lf 792724803009429512) (lf 3162391) (lf 3162391)))) (node (node (node (lf 4764917767) (lf 3408225) (lf 792716007318929422) (lf 4764917767)) (node (lf 8781505959783715618958) (lf 918829986595848208) (lf 9002947964452679057476) (lf 8781505959783715618958)) (node (lf 130305886871749) (lf 105560632983592) (lf 130305886871749) (lf 130305886871749)) (node (lf 68727060930605) (lf 1130494775464869902) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 783713206178758790) (lf 10940039198) (lf 8707601874500905631764) (lf 783713206178758790)) (node (lf 1515577) (lf 138549069316126) (lf 1515577) (lf 1515577)) (node (lf 134704470319253) (lf 819750797209681966) (lf 134704470319253) (lf 134704470319253)) (node (lf 139104664576213) (lf 1130531060825522212) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1302683) (lf 1144021518340046878) (lf 101165136543766) (lf 1302683)) (node (lf 1135012671898681516) (lf 116561118134336) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 8389369933) (lf 9371846809433940754486) (lf 8389369933) (lf 8389369933)) (node (lf 139104664527069) (lf 16845930564) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 57728185999397) (lf 963886881576763476) (lf 8560172046994641551398) (lf 57728185999397)) (node (lf 1630279) (lf 8264925058224903012382) (lf 1630279) (lf 1630279)) (node (lf 7852564517) (lf 1135023662652325972) (lf 7852564517) (lf 7852564517)) (node (lf 3211559) (lf 8560117987306438590472) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1204357) (lf 3211577) (lf 792711609138135052) (lf 1204357)) (node (lf 11068532865973856059404) (lf 13690830864) (lf 1098979475960266808) (lf 11068532865973856059404)) (node (lf 5436416069) (lf 7896125284738862252062) (lf 5436416069) (lf 5436416069)) (node (lf 16040927463) (lf 738675560167014408) (lf 16040927463) (lf 16040927463))) (node (node (lf 9740205152082650513412) (lf 3195253) (lf 7674593210272011567118) (lf 9740205152082650513412)) (node (lf 64325255864357) (lf 1135007169977434128) (lf 127557308317776) (lf 64325255864357)) (node (lf 12322848423588385046542) (lf 1135023662652096552) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 69826572574823) (lf 738675560972320788) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1243039680132456466) (lf 13422362691) (lf 101165002326036) (lf 1243039680132456466)) (node (lf 16711622839) (lf 109962706092076) (lf 16711622839) (lf 16711622839)) (node (lf 5839167561) (lf 9371954891426951331886) (lf 5839167561) (lf 5839167561)) (node (lf 16712098007) (lf 1130537658029604902) (lf 16712098007) (lf 16712098007))) (node (node (lf 1368227) (lf 1135001675037114412) (lf 7231871364596804927524) (lf 1368227)) (node (lf 17114325167) (lf 138552156323916) (lf 17114325167) (lf 17114325167)) (node (lf 17114603743) (lf 8265060184905422045248) (lf 17114603743) (lf 17114603743)) (node (lf 3285391) (lf 1130537662458789992) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2483101701) (lf 3260741) (lf 936845488912203788) (lf 2483101701)) (node (lf 8707709974640019669132) (lf 1116979577059786768) (lf 13960085584) (lf 8707709974640019669132)) (node (lf 128107132035269) (lf 9298275992726942973982) (lf 128107132035269) (lf 128107132035269)) (node (lf 108807751488355205487820840) (lf 1071941932593037320) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 1155085) (lf 3383707) (lf 7674728318260832927758) (lf 1155085)) (node (lf 134702859460757) (lf 1144026463994478608) (lf 134702859460757) (lf 134702859460757)) (node (lf 53331750395921) (lf 8264925065921484406828) (lf 53331750395921) (lf 53331750395921)) (node (lf 62129856913489) (lf 10403086356) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10256777031044682629126) (lf 917571) (lf 134150351650836) (lf 10256777031044682629126)) (node (lf 1548467) (lf 123156980039726) (lf 1548467) (lf 1548467)) (node (lf 1007709) (lf 900818889037381684) (lf 1007709) (lf 1007709)) (node (lf 1144050661036179638) (lf 138005085290612) (lf 1144050661036179638) (lf 1144050661036179638))) (node (node (lf 810742502000967812) (lf 918834390481076278) (lf 8560172045895129923620) (lf 810742502000967812)) (node (lf 614467) (lf 139653010145376) (lf 614467) (lf 614467)) (node (lf 876647) (lf 9371864833728054919240) (lf 876647) (lf 876647)) (node (lf 3178765) (lf 6789041405042750504968) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13221666949) (lf 3244369) (lf 114358605185036) (lf 13221666949)) (node (lf 131403519221927) (lf 810742494416699408) (lf 114361557975096) (lf 131403519221927)) (node (lf 1679437) (lf 954862082686615592) (lf 1679437) (lf 1679437)) (node (lf 15906726091) (lf 1130517865075179532) (lf 15906726091) (lf 15906726091))) (node (node (lf 25840603766799) (lf 100059182293008) (lf 792716007721582612) (lf 25840603766799)) (node (lf 12416639155) (lf 94568603549726) (lf 12416639155) (lf 12416639155)) (node (lf 14295916691) (lf 954857686519414828) (lf 14295916691) (lf 14295916691)) (node (lf 68727597867093) (lf 1130534358420930582) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1237141) (lf 819744752982736926) (lf 91269531746326) (lf 1237141)) (node (lf 4362575925) (lf 105565330604086) (lf 4362575925) (lf 4362575925)) (node (lf 1728715) (lf 1116991671688364084) (lf 1728715) (lf 1728715)) (node (lf 1024123) (lf 12349300792) (lf 1024123) (lf 1024123))) (node (node (lf 819750800901554310) (lf 954873077803057187) (lf 882802295128490022) (lf 819750800901554310)) (node (lf 125907840344261) (lf 1116979577059868702) (lf 125907840344261) (lf 125907840344261)) (node (lf 1925283) (lf 8265105227498765598796) (lf 1925283) (lf 1925283)) (node (lf 3359007) (lf 91268592222216) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11208302727) (lf 3539297) (lf 8559964868217642598414) (lf 11208302727)) (node (lf 105564995961004) (lf 1135002771930857488) (lf 9003074065242245660740) (lf 105564995961004)) (node (lf 121510062301325) (lf 954873077803057192) (lf 121510062301325) (lf 121510062301325)) (node (lf 110016382146554406048989228) (lf 828740405016592398) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 44531361882121) (lf 1597480) (lf 7305658332095684329492) (lf 44531361882121)) (node (lf 35737953558569) (lf 12080021544) (lf 35737953558569) (lf 35737953558569)) (node (lf 1098999269653364932) (lf 8265006131814288850990) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 139104933028053) (lf 96768164585510) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10551816850382935736334) (lf 109964249595944) (lf 8781532967083465801750) (lf 10551816850382935736334)) (node (lf 4362592287) (lf 136352327729216) (lf 4362592287) (lf 4362592287)) (node (lf 14832804045) (lf 954863184077553718) (lf 14832804045) (lf 14832804045)) (node (lf 1139548161054572732) (lf 1130533262130511942) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 3154485291) (lf 123156241973344) (lf 8560181054193896308774) (lf 3154485291)) (node (lf 118210990497927) (lf 9371729702649489375262) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638241477) (lf 1008923971792142422) (lf 15638241477) (lf 15638241477)) (node (lf 3309867) (lf 7674728314962298044424) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1204359) (lf 3473723) (lf 6789068428839538032652) (lf 1204359)) (node (lf 95119232770189) (lf 917520) (lf 1044942877501489220) (lf 95119232770189)) (node (lf 4899512329) (lf 8265096195010743402526) (lf 4899512329) (lf 4899512329)) (node (lf 1958119) (lf 96767426232328) (lf 1958119) (lf 1958119))) (node (node (lf 13490004101) (lf 3424633) (lf 882802293517877262) (lf 13490004101)) (node (lf 93091568025198314593337380) (lf 1116998268757737488) (lf 130857453863016) (lf 93091568025198314593337380)) (node (lf 6510223437) (lf 1135024762163740712) (lf 6510223437) (lf 6510223437)) (node (lf 7584210991) (lf 138000521658388) (lf 7584210991) (lf 7584210991))) (node (node (lf 14295408787) (lf 13691805772) (lf 8707745989688981749780) (lf 14295408787)) (node (lf 16711688377) (lf 123156845821996) (lf 16711688377) (lf 16711688377)) (node (lf 8120885321) (lf 8264961099116549947444) (lf 8120885321) (lf 8120885321)) (node (lf 17114800311) (lf 101166882185272) (lf 17114800311) (lf 17114800311))) (node (node (lf 29140078370853) (lf 1008901984982138926) (lf 91270471270436) (lf 29140078370853)) (node (lf 1441187619047702584) (lf 14227996756) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 17114587295) (lf 9298113881832055013440) (lf 17114587295) (lf 17114587295)) (node (lf 3416479) (lf 1130537662727225452) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4630618117) (lf 3211591) (lf 7674674273965792755724) (lf 4630618117)) (node (lf 61026049777679) (lf 98959536488464) (lf 15973351534) (lf 61026049777679)) (node (lf 1044949476249747652) (lf 954857684640038952) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 108807751488355205353373736) (lf 10402988040) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 42334217707533) (lf 3506559) (lf 7674737325460087685134) (lf 42334217707533)) (node (lf 9002857885867424759956) (lf 1144030862041055248) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 62127843385361) (lf 8264952087519248678956) (lf 62127843385361) (lf 62127843385361)) (node (lf 1657386792662138960) (lf 1130494776001740822) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 84023517546408279781031942) (lf 16644595832) (lf 7231862349700968775702) (lf 84023517546408279781031942)) (node (lf 1564851) (lf 139649654702126) (lf 1564851) (lf 1564851)) (node (lf 778267) (lf 7896125296833490157620) (lf 778267) (lf 778267)) (node (lf 1144047361695858870) (lf 1130511270958104632) (lf 1144047361695858870) (lf 1144047361695858870))) (node (node (lf 8412526040113556504708) (lf 1008913531129298998) (lf 8707755005684329529380) (lf 8412526040113556504708)) (node (lf 1663171) (lf 138555109113976) (lf 1663171) (lf 1663171)) (node (lf 106994141370981130044981282) (lf 9298113886230101524552) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3408145) (lf 792714907404632072) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1006706695) (lf 3277145) (lf 5534689832924518449166) (lf 1006706695)) (node (lf 96218744414351) (lf 1008900880973791248) (lf 9003074058645175894072) (lf 96218744414351)) (node (lf 59928551661581) (lf 900819985864507432) (lf 59928551661581) (lf 59928551661581)) (node (lf 15772246187) (lf 1130537656284774412) (lf 15772246187) (lf 15772246187))) (node (node (lf 3154370575) (lf 112163272884240) (lf 8559964871516177481748) (lf 3154370575)) (node (lf 12416639143) (lf 105563719991326) (lf 12416639143) (lf 12416639143)) (node (lf 1744981) (lf 9298167914032467279916) (lf 1744981) (lf 1744981)) (node (lf 112434676557187077582389332) (lf 10067337238) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1515671) (lf 963877533244899358) (lf 936845489583292438) (lf 1515671)) (node (lf 8389107765) (lf 117659958689846) (lf 8389107765) (lf 8389107765)) (node (lf 1663131) (lf 7527136373262611120182) (lf 1663131) (lf 1663131)) (node (lf 2056435) (lf 936856485035114564) (lf 2056435) (lf 2056435))) (node (node (lf 8486322024707295297670) (lf 1144024264971190339) (lf 1062946280223637542) (lf 8486322024707295297670)) (node (lf 125908377247941) (lf 7822194193255813709854) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876069) (lf 1117004865827897420) (lf 1876069) (lf 1876069)) (node (lf 3490079) (lf 936845488643768328) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13355835527) (lf 3211625) (lf 6125057700878335901710) (lf 13355835527)) (node (lf 12886352044) (lf 918833285130780688) (lf 8560226107782356140102) (lf 12886352044)) (node (lf 130305886822541) (lf 1135017065582231592) (lf 130305886822541) (lf 130305886822541)) (node (lf 130307900154029) (lf 1130512367651176462) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1225023080250834952) (lf 11678277678) (lf 91269397528596) (lf 1225023080250834952)) (node (lf 66524816023605) (lf 13690830888) (lf 66524816023605) (lf 66524816023605)) (node (lf 9003002017000365523092) (lf 900815590502498350) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 136905641074869) (lf 1130504672680280102) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 86441664369572064459407374) (lf 117660831105064) (lf 9002902903167637831702) (lf 86441664369572064459407374)) (node (lf 8523341879) (lf 116561655005256) (lf 8523341879) (lf 8523341879)) (node (lf 1826911) (lf 1008906379606097974) (lf 1826911) (lf 1826911)) (node (lf 1720444884832075870) (lf 16845946950) (lf 1720444884832075870) (lf 1720444884832075870))) (node (node (lf 11745468587) (lf 136352529055856) (lf 114360350015526) (lf 11745468587)) (node (lf 963880284776317062) (lf 9371756724247253647390) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15906676901) (lf 1135030259722092640) (lf 15906676901) (lf 15906676901)) (node (lf 3522861) (lf 8560181037701221892104) (lf 3522861) (lf 3522861)))))) (node (node (node (node (node (lf 155653) (lf 3391797) (lf 8707908112678497615880) (lf 155653)) (node (lf 15771984011) (lf 327696) (lf 134151559610406) (lf 15771984011)) (node (lf 4899528773) (lf 9371765731446508404766) (lf 4899528773) (lf 4899528773)) (node (lf 1892455) (lf 1130480481410842632) (lf 1892455) (lf 1892455))) (node (node (lf 1122313) (lf 3195245) (lf 8560027918612425900046) (lf 1122313)) (node (lf 16308936883) (lf 1144013269854748688) (lf 127556637229126) (lf 16308936883)) (node (lf 8707854107422429315212) (lf 112157702848552) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1135037413930598604) (lf 1071941932995690510) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 12013723795) (lf 13087703092) (lf 1044931880506163220) (lf 12013723795)) (node (lf 11511308769138242404392) (lf 16643981352) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 14430134471) (lf 8265096203806836424750) (lf 14430134471) (lf 14430134471)) (node (lf 9298276040563618513108) (lf 936839992360697894) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 15101075615) (lf 138551552344104) (lf 9003056025554968707094) (lf 15101075615)) (node (lf 12953575599) (lf 138551887888456) (lf 12953575599) (lf 12953575599)) (node (lf 778327) (lf 7527172407557188288576) (lf 778327) (lf 778327)) (node (lf 17114718399) (lf 1130537660848177232) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 1597579) (lf 3473729) (lf 7305649320498383061004) (lf 1597579)) (node (lf 130304812916909) (lf 774706000279355408) (lf 1044943977013116998) (lf 130304812916909)) (node (lf 7047028745) (lf 1008893185466564638) (lf 7047028745) (lf 7047028745)) (node (lf 15503777959) (lf 1130511267736879112) (lf 15503777959) (lf 15503777959))) (node (node (lf 5033271307) (lf 3391869) (lf 1071953477867782158) (lf 5033271307)) (node (lf 99517816152213) (lf 109958679560208) (lf 99517816152213) (lf 99517816152213)) (node (lf 5436416017) (lf 1144037459110920232) (lf 5436416017) (lf 5436416017)) (node (lf 1144045712696983726) (lf 1130512368053829652) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 117110136283269) (lf 14362632278) (lf 8707800032884510294036) (lf 117110136283269)) (node (lf 499739) (lf 98967723868206) (lf 499739) (lf 499739)) (node (lf 1549291054145634376) (lf 7822284277342989189172) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 17114751159) (lf 108863463579718) (lf 17114751159) (lf 17114751159))) (node (node (lf 88255274414894044227608610) (lf 864790095440904244) (lf 11812503588) (lf 88255274414894044227608610)) (node (lf 12953575609) (lf 14362214486) (lf 12953575609) (lf 12953575609)) (node (lf 15101321425) (lf 9298167925027583557696) (lf 15101321425) (lf 15101321425)) (node (lf 3383707) (lf 16375832692) (lf 3383707) (lf 3383707)))) (node (node (node (lf 10000343173) (lf 3457357) (lf 8560172032700990390284) (lf 10000343173)) (node (lf 11142328850567594852366) (lf 116553870016528) (lf 9002893914660080746552) (lf 11142328850567594852366)) (node (lf 1044949476249731208) (lf 900815587817930792) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 128108541542600) (lf 138000521592844) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 94567463469188) (lf 89620801110032) (lf 8781587005880947834894) (lf 94567463469188)) (node (lf 34638441930775) (lf 1135030259721961488) (lf 34638441930775) (lf 34638441930775)) (node (lf 123159329734856) (lf 7822284272944942678060) (lf 123159329734856) (lf 123159329734856)) (node (lf 16443662515) (lf 882790749182656534) (lf 16443662515) (lf 16443662515))) (node (node (lf 12282224791) (lf 17046683715) (lf 90170020102166) (lf 12282224791)) (node (lf 1466523) (lf 116560312827956) (lf 1466523) (lf 1466523)) (node (lf 1810635) (lf 9298113875234985246772) (lf 1810635) (lf 1810635)) (node (lf 8121032761) (lf 1044936279022436408) (lf 8121032761) (lf 8121032761))) (node (node (lf 56628540153895) (lf 900825483422752832) (lf 8707908128071660404772) (lf 56628540153895)) (node (lf 46734412128261) (lf 819741997224230942) (lf 46734412128261) (lf 46734412128261)) (node (lf 1876131) (lf 1008916275210747976) (lf 1876131) (lf 1876131)) (node (lf 3195157) (lf 6789140484234552836104) (lf 3195157) (lf 3195157)))) (node (node (node (lf 2617368583) (lf 3539291) (lf 8559955861018387841038) (lf 2617368583)) (node (lf 8781505959783715651750) (lf 810743593928343568) (lf 8560181070686570725444) (lf 8781505959783715651750)) (node (lf 114912724082885) (lf 900825483422728232) (lf 114912724082885) (lf 114912724082885)) (node (lf 68727060930661) (lf 738675560569667598) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 95667109314694) (lf 138549404860432) (lf 6789140490831622602772) (lf 95667109314694)) (node (lf 12819292311) (lf 123155906297886) (lf 12819292311) (lf 12819292311)) (node (lf 64327135043605) (lf 7527091332868290822190) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104933028083) (lf 891802896575283236) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1515657) (lf 1116982328389730334) (lf 11812388886) (lf 1515657)) (node (lf 12685058221) (lf 139650191573046) (lf 12685058221) (lf 12685058221)) (node (lf 8389402717) (lf 7896107283534492270646) (lf 8389402717) (lf 8389402717)) (node (lf 14020088513050675216444) (lf 1130534361507938372) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 57728185999399) (lf 1135019269370642508) (lf 9002839861568947552294) (lf 57728185999399)) (node (lf 8412634141899923931268) (lf 6641611579735509680158) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852630117) (lf 1008922872280514644) (lf 7852630117) (lf 7852630117)) (node (lf 3309861) (lf 11812274184) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424567) (lf 130851011411976) (lf 77978150488493595035746308)) (node (lf 59926403915789) (lf 12214255632) (lf 1044936280431722552) (lf 59926403915789)) (node (lf 7047028807) (lf 7822320294045380313118) (lf 7047028807) (lf 7047028807)) (node (lf 7449927751) (lf 1130484879457419272) (lf 7449927751) (lf 7449927751))) (node (node (lf 40134926016521) (lf 3408241) (lf 792724803412082702) (lf 40134926016521)) (node (lf 29140480991253) (lf 963870381587218448) (lf 8707908152260916215888) (lf 29140480991253)) (node (lf 7449747471) (lf 963886874261880872) (lf 7449747471) (lf 7449747471)) (node (lf 9298226494919463764140) (lf 16845488142) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1220629) (lf 12886237248) (lf 8560117993903508357140) (lf 1220629)) (node (lf 136901614297269) (lf 98967589650476) (lf 136901614297269) (lf 136901614297269)) (node (lf 14430036119) (lf 1008901981559586862) (lf 14430036119) (lf 14430036119)) (node (lf 9298262528114529304756) (lf 1071947981182058534) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 319523) (lf 1008913530458210348) (lf 134150485868566) (lf 319523)) (node (lf 12819292319) (lf 123158993305676) (lf 12819292319) (lf 12819292319)) (node (lf 778271) (lf 900825486107148352) (lf 778271) (lf 778271)) (node (lf 3195139) (lf 1071984265065775208) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1089541) (lf 3178821) (lf 91268860657676) (lf 1089541)) (node (lf 8707709976289488486564) (lf 918821190502694928) (lf 1044949474571255888) (lf 8707709976289488486564)) (node (lf 128107132035271) (lf 1116979577060458526) (lf 128107132035271) (lf 128107132035271)) (node (lf 62129453998121) (lf 1044920334828765192) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 11476787339) (lf 3506557) (lf 8560117990604973473806) (lf 11476787339)) (node (lf 101716973625493) (lf 112157702848528) (lf 101716973625493) (lf 101716973625493)) (node (lf 53331750395977) (lf 1135043453861691432) (lf 53331750395977) (lf 53331750395977)) (node (lf 1144045712696983726) (lf 1130533258775068692) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 47830836371475) (lf 15033172035) (lf 127553281785876) (lf 47830836371475)) (node (lf 417835) (lf 112161863598126) (lf 417835) (lf 417835)) (node (lf 1549304248956256328) (lf 7527172400960118521908) (lf 1549304248956256328) (lf 1549304248956256328)) (node (lf 17114521783) (lf 138004279984232) (lf 17114521783) (lf 17114521783))) (node (node (lf 99517413499013) (lf 1135006073083625524) (lf 9002839860469435924516) (lf 99517413499013)) (node (lf 869299194305118384) (lf 15033303136) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 942181) (lf 7896125307828606435400) (lf 942181) (lf 942181)) (node (lf 3260681) (lf 6051171642093026263048) (lf 3260681) (lf 3260681)))) (node (node (node (lf 11074117765) (lf 3408207) (lf 8560226075896518934540) (lf 11074117765)) (node (lf 131403519221931) (lf 138546786926608) (lf 108863999754296) (lf 131403519221931)) (node (lf 13758980235) (lf 1116988373152940072) (lf 13758980235) (lf 13758980235)) (node (lf 7449976939) (lf 1130511268005314572) (lf 7449976939) (lf 7449976939))) (node (node (lf 918828891447050372) (lf 94568939094032) (lf 130851414065166) (lf 918828891447050372)) (node (lf 11437260579666835947542) (lf 1144050653250650128) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 123159329734856) (lf 9371846803936382615596) (lf 123159329734856) (lf 123159329734856)) (node (lf 2007157) (lf 1044920335768289302) (lf 2007157) (lf 2007157))) (node (node (lf 14429905047) (lf 783715955963707422) (lf 7305658333195195957270) (lf 14429905047)) (node (lf 2056347) (lf 136351522422836) (lf 2056347) (lf 2056347)) (node (lf 1827019) (lf 9150593965840568942644) (lf 1827019) (lf 1827019)) (node (lf 16712016057) (lf 1130534360702631992) (lf 16712016057) (lf 16712016057))) (node (node (lf 100617059360903) (lf 1135012670153392192) (lf 130852890460196) (lf 100617059360903)) (node (lf 97926681115941660810297348) (lf 954849988058611742) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892515) (lf 8265096220299510841420) (lf 1892515) (lf 1892515)) (node (lf 3211543) (lf 6789149491433807593480) (lf 3211543) (lf 3211543)))) (node (node (node (lf 4765048839) (lf 3473761) (lf 6789077437138304417806) (lf 4765048839)) (node (lf 8781505959233624260750) (lf 954858784151683088) (lf 114362363281476) (lf 8781505959233624260750)) (node (lf 112713566560397) (lf 1116998268757737512) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129722466349) (lf 96767426281486) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 9346855575561) (lf 10603749406) (lf 90169885884436) (lf 9346855575561)) (node (lf 35737953558581) (lf 139648580960286) (lf 35737953558581) (lf 35737953558581)) (node (lf 134705007206597) (lf 9371765740242601426990) (lf 134705007206597) (lf 134705007206597)) (node (lf 139104664576181) (lf 1071946881670430756) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1269907) (lf 95668450738216) (lf 7674728322658879438870) (lf 1269907)) (node (lf 1564735) (lf 117660629778496) (lf 1564735) (lf 1564735)) (node (lf 15101305045) (lf 7896125297933001785398) (lf 15101305045) (lf 15101305045)) (node (lf 139104664527037) (lf 1130517868967493702) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 57727112224777) (lf 1117009268907638868) (lf 8707745999584586399782) (lf 57727112224777)) (node (lf 5839069255) (lf 783713204097630238) (lf 5839069255) (lf 5839069255)) (node (lf 6778560549) (lf 1144030862041284692) (lf 6778560549) (lf 6778560549)) (node (lf 3260711) (lf 9002839845076273135624) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1335429) (lf 3277113) (lf 7674485122781442850828) (lf 1335429)) (node (lf 11068532865973856010252) (lf 14227767312) (lf 12349472824) (lf 11068532865973856010252)) (node (lf 57729796874309) (lf 8265060166213724373022) (lf 57729796874309) (lf 57729796874309)) (node (lf 1908967) (lf 1130493675550572552) (lf 1908967) (lf 1908967))) (node (node (lf 9740205152083120300038) (lf 3277173) (lf 8560036925811680657422) (lf 9740205152083120300038)) (node (lf 64325255864341) (lf 918839882200645648) (lf 129756331606096) (lf 64325255864341)) (node (lf 12322920488879407054862) (lf 1144030862041055272) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 7584211047) (lf 747682760227078164) (lf 7584211047) (lf 7584211047))) (node (node (lf 10182981059645083369476) (lf 13423370312) (lf 7305793440084505690132) (lf 10182981059645083369476)) (node (lf 12953526453) (lf 112161729380396) (lf 12953526453) (lf 12953526453)) (node (lf 8120885333) (lf 7379517383576880857140) (lf 8120885333) (lf 8120885333)) (node (lf 16712097975) (lf 11141341222) (lf 16712097975) (lf 16712097975))) (node (node (lf 1400995) (lf 1144008874291871788) (lf 7305658340891777351716) (lf 1400995)) (node (lf 17114325151) (lf 139651667968076) (lf 17114325151) (lf 17114325151)) (node (lf 15101321375) (lf 918839884616663104) (lf 15101321375) (lf 15101321375)) (node (lf 3293443) (lf 15570526312) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630585349) (lf 3293509) (lf 1044931879969292300) (lf 4630585349)) (node (lf 8707709976289488437388) (lf 1134993975837704208) (lf 1071984266475061352) (lf 8707709976289488437388)) (node (lf 114912455598217) (lf 9372062969021915398174) (lf 114912455598217) (lf 114912455598217)) (node (lf 108807456308923179341512744) (lf 1130534357481406472) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 42332338626571) (lf 3408255) (lf 8560172033800502018062) (lf 42332338626571)) (node (lf 134702322458773) (lf 116555749425168) (lf 134702322458773) (lf 134702322458773)) (node (lf 62127843418129) (lf 7379508371979579588652) (lf 62127843418129) (lf 62127843418129)) (node (lf 62129722695761) (lf 16845537300) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10256777044239291965458) (lf 1597552) (lf 6125057705276382412822) (lf 10256777044239291965458)) (node (lf 1548459) (lf 11677859886) (lf 1548459) (lf 1548459)) (node (lf 761883) (lf 9150485879449511854132) (lf 761883) (lf 761883)) (node (lf 1144050661036048566) (lf 1441947) (lf 1144050661036048566) (lf 1144050661036048566))) (node (node (lf 1026919682631049378) (lf 963870386754863158) (lf 8707745998485074772004) (lf 1026919682631049378)) (node (lf 680003) (lf 16643981424) (lf 680003) (lf 680003)) (node (lf 942183) (lf 7896161336625625464904) (lf 942183) (lf 942183)) (node (lf 3195149) (lf 7674485120582419595272) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13221798021) (lf 3424599) (lf 8707908114877520871436) (lf 13221798021)) (node (lf 105015240155279) (lf 918828887084204048) (lf 8781695115361749106744) (lf 105015240155279)) (node (lf 59928820162629) (lf 1116991671687872552) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906726059) (lf 1130531059214909452) (lf 15906726059) (lf 15906726059))) (node (node (lf 2080514063) (lf 100066497314832) (lf 7231799298206673846292) (lf 2080514063)) (node (lf 105015777091751) (lf 95668115193886) (lf 105015777091751) (lf 105015777091751)) (node (lf 16309215443) (lf 9371900847131911159852) (lf 16309215443) (lf 16309215443)) (node (lf 68727597867061) (lf 1130537656955863062) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10134659209) (lf 864780749256523806) (lf 828759098526203926) (lf 10134659209)) (node (lf 4362575917) (lf 109963377180726) (lf 4362575917) (lf 4362575917)) (node (lf 2056403) (lf 9298276004821570879540) (lf 2056403) (lf 2056403)) (node (lf 1040507) (lf 16845832248) (lf 1040507) (lf 1040507))) (node (node (lf 1035927981531652258) (lf 963880277192015907) (lf 891809494383247398) (lf 1035927981531652258)) (node (lf 112713432342661) (lf 1144001175226744862) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990851) (lf 963882477960216652) (lf 1990851) (lf 1990851)) (node (lf 3408159) (lf 828759097586679816) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13355786375) (lf 3162467) (lf 8781325797102559870990) (lf 13355786375)) (node (lf 11879694508) (lf 1144009971319816208) (lf 129755526299716) (lf 11879694508)) (node (lf 130306155323533) (lf 963880277192015912) (lf 130306155323533) (lf 130306155323533)) (node (lf 110016824868412175078228012) (lf 1130504671069667342) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 1224988445433233416) (lf 11544059948) (lf 7674593213570546450452) (lf 1224988445433233416)) (node (lf 66524816023607) (lf 12214255656) (lf 66524816023607) (lf 66524816023607)) (node (lf 990909030104334484) (lf 864786793483468846) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 139104933028021) (lf 138000521805862) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10551960965571011592206) (lf 112163272884264) (lf 107762206408726) (lf 10551960965571011592206)) (node (lf 8523358271) (lf 138551351017536) (lf 8523358271) (lf 8523358271)) (node (lf 16980353237) (lf 9150539923744552026166) (lf 16980353237) (lf 16980353237)) (node (lf 1139548160517701820) (lf 1130534361642156102) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 3154468875) (lf 123158389456992) (lf 9002902911963730853926) (lf 3154468875)) (node (lf 127007083520135) (lf 7379508364282998194206) (lf 127007083520135) (lf 127007083520135)) (node (lf 15638241445) (lf 9298167937122211463254) (lf 15638241445) (lf 15638241445)) (node (lf 3375405) (lf 8707745983091911983112) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1335431) (lf 3350935) (lf 8707529812508821061644) (lf 1335431)) (node (lf 103915728511141) (lf 16643981328) (lf 1062957276011003972) (lf 103915728511141)) (node (lf 57729259970569) (lf 954849989938020382) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911047) (lf 138000521560072) (lf 16040911047) (lf 16040911047))) (node (node (lf 109960357789828) (lf 3449251) (lf 891809492772634638) (lf 109960357789828)) (node (lf 93091568025198314593337364) (lf 1135012667535654928) (lf 134155988795496) (lf 93091568025198314593337364)) (node (lf 7583965261) (lf 1144031961552699432) (lf 7583965261) (lf 7583965261)) (node (lf 8523735087) (lf 828747553519894548) (lf 8523735087) (lf 8523735087))) (node (node (lf 117110136283283) (lf 14228414548) (lf 8781532965983954173972) (lf 117110136283283)) (node (lf 1116998273120780468) (lf 11543642156) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 6510256201) (lf 9150404814656219037748) (lf 6510256201) (lf 6510256201)) (node (lf 16711999703) (lf 101166881923128) (lf 16711999703) (lf 16711999703))) (node (node (lf 24741763391493) (lf 1008913530592428078) (lf 828759099465728036) (lf 24741763391493)) (node (lf 1441187619047702584) (lf 136353669906516) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1843297) (lf 963875880890449984) (lf 1843297) (lf 1843297)) (node (lf 3449251) (lf 15838961772) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2483200005) (lf 3260743) (lf 8560117989505461846028) (lf 2483200005)) (node (lf 61027123585039) (lf 100059182333968) (lf 16376004724) (lf 61027123585039)) (node (lf 936859236700815496) (lf 963864884028997672) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 136904835915977) (lf 16845438984) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 81000834017446539126980612) (lf 3539327) (lf 8560181040999756775438) (lf 81000834017446539126980612)) (node (lf 9002839869819446395028) (lf 1117010363385823248) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 62128917192721) (lf 9150395803058917769260) (lf 62128917192721) (lf 62128917192721)) (node (lf 1657386792527921232) (lf 96767426347030) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 10671546515) (lf 16912769148) (lf 7305649325995941199894) (lf 10671546515)) (node (lf 1564843) (lf 100067638165556) (lf 1564843) (lf 1564843)) (node (lf 680011) (lf 9298077846437966217268) (lf 680011) (lf 680011)) (node (lf 2039929) (lf 891813891691561016) (lf 2039929) (lf 2039929))) (node (node (lf 1368103) (lf 100066497790006) (lf 8781541981979301953572) (lf 1368103)) (node (lf 1728707) (lf 139654620758136) (lf 1728707) (lf 1728707)) (node (lf 1892581) (lf 9371900862525073948744) (lf 1892581) (lf 1892581)) (node (lf 3457297) (lf 792716006916276232) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1543577607) (lf 3293529) (lf 6051198666989325418510) (lf 1543577607)) (node (lf 131403384971407) (lf 94565516541968) (lf 129754720993336) (lf 131403384971407)) (node (lf 100344827939109294114947140) (lf 1008906378532012072) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9224444023324234301610) (lf 10403020812) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 96217938911371) (lf 117660831105040) (lf 8707538824106122330132) (lf 96217938911371)) (node (lf 12416639127) (lf 109961766567966) (lf 12416639127) (lf 12416639127)) (node (lf 5704933397) (lf 1116987273641852972) (lf 5704933397) (lf 5704933397)) (node (lf 112434676557187077582389300) (lf 16845553686) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 12416376969) (lf 1008895937332641822) (lf 1044931880640380950) (lf 12416376969)) (node (lf 8389107757) (lf 123157516910646) (lf 8389107757) (lf 8389107757)) (node (lf 9224371956932425629850) (lf 8265006136212335362102) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2056427) (lf 1130517868833275972) (lf 2056427) (lf 2056427))) (node (node (lf 31338833174565) (lf 1008918479804039244) (lf 11812519974) (lf 31338833174565)) (node (lf 117111747289221) (lf 7895981169550786134046) (lf 117111747289221) (lf 117111747289221)) (node (lf 7315726437) (lf 1144026463994773580) (lf 7315726437) (lf 7315726437)) (node (lf 3522847) (lf 1044931879700856840) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11208417415) (lf 3228009) (lf 792723703900438542) (lf 11208417415)) (node (lf 1466419) (lf 954862082686615568) (lf 8781587036667273412678) (lf 1466419)) (node (lf 8707854109071898132676) (lf 1144024264971190312) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104127590605) (lf 936833944174329870) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1543675923) (lf 11677491246) (lf 828759098391986196) (lf 1543675923)) (node (lf 66524279119913) (lf 14227767336) (lf 66524279119913) (lf 66524279119913)) (node (lf 1098999269653250196) (lf 9150485876150976970798) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 139104664461525) (lf 882796796832153638) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10671546511) (lf 123156241842216) (lf 108861718052886) (lf 10671546511)) (node (lf 4228243487) (lf 117661166649416) (lf 4228243487) (lf 4228243487)) (node (lf 6510338135) (lf 9150593966940080570422) (lf 6510338135) (lf 6510338135)) (node (lf 1720444884832075838) (lf 1044949473161969744) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 11611234443) (lf 138551552344176) (lf 9003056034351061729318) (lf 11611234443)) (node (lf 1035937878814244998) (lf 7084369466302363254814) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16443547845) (lf 9298276029010826690656) (lf 16443547845) (lf 16443547845)) (node (lf 3359023) (lf 108860778528776) (lf 3359023) (lf 3359023)))))) (node (node (node (node (node (lf 155655) (lf 3424565) (lf 8781695088973470040072) (lf 155655)) (node (lf 8633859947400709554314) (lf 11543085072) (lf 882806693846089784) (lf 8633859947400709554314)) (node (lf 57729259987013) (lf 7379562407478526738462) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449944167) (lf 698136016694919176) (lf 7449944167) (lf 7449944167))) (node (node (lf 22541129293831) (lf 3244397) (lf 8781388847497343172622) (lf 22541129293831)) (node (lf 12282388627) (lf 864791188308672528) (lf 129755660517446) (lf 12282388627)) (node (lf 8707854109071898083468) (lf 1117004865827602472) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1135037413930598572) (lf 1130534357884059662) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 14161207443) (lf 12215148598) (lf 11812372500) (lf 14161207443)) (node (lf 11511308769138242388008) (lf 16912449576) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 118211661586583) (lf 9150539919346505515054) (lf 118211661586583) (lf 118211661586583)) (node (lf 9298276040563618513076) (lf 1044926383417786406) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1843393) (lf 139648916504616) (lf 127553416003606) (lf 1843393)) (node (lf 12953575583) (lf 139651399532616) (lf 12953575583) (lf 12953575583)) (node (lf 8523604055) (lf 7822320312737077985344) (lf 8523604055) (lf 8523604055)) (node (lf 1148555359906676926) (lf 13959913552) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 1335443) (lf 3506497) (lf 90169349013516) (lf 1335443)) (node (lf 130304007577741) (lf 783713199668314128) (lf 1062958375522631750) (lf 130304007577741)) (node (lf 114912455614661) (lf 9150593953745941037086) (lf 114912455614661) (lf 114912455614661)) (node (lf 1908841) (lf 891797947497889800) (lf 1908841) (lf 1908841))) (node (node (lf 2885804043) (lf 3416479) (lf 1098975075632054286) (lf 2885804043)) (node (lf 134702322573477) (lf 1117002666804314128) (lf 134702322573477) (lf 134702322573477)) (node (lf 7584096337) (lf 136347495825448) (lf 7584096337) (lf 7584096337)) (node (lf 131407344877742) (lf 1130517865612050452) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 954862087049461892) (lf 14362001475) (lf 9002947938064399990804) (lf 954862087049461892)) (node (lf 516147) (lf 100067235512366) (lf 516147) (lf 516147)) (node (lf 1549304248956272724) (lf 8265006135112823734324) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 16309215415) (lf 138001998282822) (lf 16309215415) (lf 16309215415))) (node (node (lf 88255274378863047984037892) (lf 900818892459933748) (lf 7231952429390097743908) (lf 88255274378863047984037892)) (node (lf 12953575601) (lf 136353804124246) (lf 12953575601) (lf 12953575601)) (node (lf 15101305041) (lf 9298276011418640646208) (lf 15101305041) (lf 15101305041)) (node (lf 3178761) (lf 16846323828) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11074084997) (lf 3490125) (lf 8707745985290935238668) (lf 11074084997)) (node (lf 11142328850567594819598) (lf 123151745089552) (lf 107764488110136) (lf 11142328850567594819598)) (node (lf 1663051) (lf 954858784151683112) (lf 1663051) (lf 1663051)) (node (lf 1117020816129425608) (lf 828747552983023628) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 112159649513604) (lf 107212987154448) (lf 114358739402766) (lf 112159649513604)) (node (lf 31339772698647) (lf 136347495825424) (lf 31339772698647) (lf 31339772698647)) (node (lf 14027423944) (lf 8265006130714777223212) (lf 14027423944) (lf 14027423944)) (node (lf 1990867) (lf 1130511268676403222) (lf 1990867) (lf 1990867))) (node (node (lf 14429708439) (lf 17047249022) (lf 792724803948953622) (lf 14429708439)) (node (lf 2056371) (lf 117659824472116) (lf 2056371) (lf 2056371)) (node (lf 2056413) (lf 8265105214304626065460) (lf 2056413) (lf 2056413)) (node (lf 1693419988130267192) (lf 1130531062167699512) (lf 1693419988130267192) (lf 1693419988130267192))) (node (node (lf 88859811084653856798556166) (lf 918839888039215168) (lf 9003056033251550101540) (lf 88859811084653856798556166)) (node (lf 97926681115943860034904130) (lf 864777994169024542) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1925351) (lf 1144024264971518024) (lf 1925351) (lf 1925351)) (node (lf 3277077) (lf 8560027915313891016712) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4764852231) (lf 3318163) (lf 8707529813608332689422) (lf 4764852231)) (node (lf 8781442908838841073806) (lf 819750793317302288) (lf 108864805060676) (lf 8781442908838841073806)) (node (lf 130306155323595) (lf 918839882200645672) (lf 130306155323595) (lf 130306155323595)) (node (lf 62129722662957) (lf 738668412469018638) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 95668115988618) (lf 138551552344080) (lf 7305649324896429572116) (lf 95668115988618)) (node (lf 12282290327) (lf 10604118046) (lf 12282290327) (lf 12282290327)) (node (lf 134704470319301) (lf 7896026214343152943150) (lf 134704470319301) (lf 134704470319301)) (node (lf 136905641320661) (lf 1130512369127571492) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 101165137297544) (lf 1134996726899245086) (lf 7305739397988488773654) (lf 101165137297544)) (node (lf 16980091061) (lf 109964048269376) (lf 16980091061) (lf 16980091061)) (node (lf 6241820749) (lf 900819988549009462) (lf 6241820749) (lf 6241820749)) (node (lf 14020088513050138345532) (lf 1130537660042870852) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 57727112241161) (lf 1144026468625399884) (lf 101166210285606) (lf 57727112241161)) (node (lf 8412670170696942895236) (lf 7084333437505344225310) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315693637) (lf 9150593983432754987092) (lf 7315693637) (lf 7315693637)) (node (lf 3326245) (lf 7231952413996934955016) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1106053) (lf 3473719) (lf 134149546344456) (lf 1106053)) (node (lf 11068532865973856059428) (lf 12885426192) (lf 1062950678941237304) (lf 11068532865973856059428)) (node (lf 4899528713) (lf 9150485867354883948574) (lf 4899528713) (lf 4899528713)) (node (lf 7449927719) (lf 698140414741495816) (lf 7449927719) (lf 7449927719))) (node (node (lf 9740205138888510980100) (lf 3457393) (lf 6789149494732342476814) (lf 9740205138888510980100)) (node (lf 64324987412517) (lf 100063074762768) (lf 8781695128555888640080) (lf 64324987412517)) (node (lf 7449665551) (lf 116555749425192) (lf 7449665551) (lf 7449665551)) (node (lf 1135037413527748780) (lf 698140415546802196) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 1243022085866012676) (lf 12885450816) (lf 8707691946493453205524) (lf 1243022085866012676)) (node (lf 12953526455) (lf 100067101294636) (lf 12953526455) (lf 12953526455)) (node (lf 999917328870719638) (lf 9150593962542034059310) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 9298276040562678857908) (lf 1130534359494672422) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 352291) (lf 94568939651116) (lf 792724804888477732) (lf 352291)) (node (lf 17114325175) (lf 13691125836) (lf 17114325175) (lf 17114325175)) (node (lf 8523603999) (lf 9150485886046581620800) (lf 8523603999) (lf 8523603999)) (node (lf 3219847) (lf 1130534363923857512) (lf 3219847) (lf 3219847)))) (node (node (node (lf 872488965) (lf 3195205) (lf 882802293383659532) (lf 872488965)) (node (lf 8707655931444491223180) (lf 954849988058529808) (lf 1062963873080770640) (lf 8707655931444491223180)) (node (lf 114912455614601) (lf 1134993975838375966) (lf 114912455614601) (lf 114912455614601)) (node (lf 66527500509225) (lf 1130531058946473992) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 13624270987) (lf 3539325) (lf 101164599672846) (lf 13624270987)) (node (lf 134702591025317) (lf 1117004865827602448) (lf 134702591025317) (lf 134702591025317)) (node (lf 62127843418185) (lf 1144050653250650152) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856946281) (lf 1130534358286712852) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 47830836371463) (lf 15033983072) (lf 9003074038853966594068) (lf 47830836371463)) (node (lf 94905178124558540946620442) (lf 116559910174766) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 778333) (lf 7822320306140008218676) (lf 778333) (lf 778333)) (node (lf 15503909047) (lf 138004548419692) (lf 15503909047) (lf 15503909047))) (node (node (lf 125906229502117) (lf 1144013272338382900) (lf 101166076067876) (lf 125906229502117)) (node (lf 565315) (lf 136354475212896) (lf 565315) (lf 565315)) (node (lf 827459) (lf 918844282663174216) (lf 827459) (lf 827459)) (node (lf 3293449) (lf 6124958618387998687240) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13221601413) (lf 3457359) (lf 8707800028486463782924) (lf 13221601413)) (node (lf 105015240155303) (lf 139646432772112) (lf 8560226100085774745656) (lf 105015240155303)) (node (lf 15772246155) (lf 1144009971319816232) (lf 15772246155) (lf 15772246155)) (node (lf 7315742763) (lf 1130512367516958732) (lf 7315742763) (lf 7315742763))) (node (node (lf 112161729912964) (lf 107214061027344) (lf 6051207677487115059220) (lf 112161729912964)) (node (lf 11437260579116744491030) (lf 1144052852273938448) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 14430150867) (lf 8265060173910305767468) (lf 14430150867) (lf 14430150867)) (node (lf 68727597867123) (lf 1130531059885998102) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 118209782210711) (lf 878297595452440606) (lf 7674593214670058078230) (lf 118209782210711)) (node (lf 9224227824150015983770) (lf 138550545711156) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 2056415) (lf 9298167918430513791028) (lf 2056415) (lf 2056415)) (node (lf 136905641238713) (lf 1130537659237564472) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 127005875364007) (lf 1144019869408149568) (lf 134151425392676) (lf 127005875364007)) (node (lf 97926681115943859833552900) (lf 1008893184392364062) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990891) (lf 954875278705459276) (lf 1990891) (lf 1990891)) (node (lf 3277079) (lf 7674593206973476683784) (lf 3277079) (lf 3277079)))) (node (node (node (lf 9597689991) (lf 3490145) (lf 7231799294908138962958) (lf 9597689991)) (node (lf 106114751783085) (lf 95665028186128) (lf 8707908145663846449220) (lf 106114751783085)) (node (lf 130306155323589) (lf 1144019866924613672) (lf 130306155323589) (lf 130306155323589)) (node (lf 68726792233005) (lf 138000521609230) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 44531361898509) (lf 13087522846) (lf 6789149498030877360148) (lf 44531361898509)) (node (lf 31339772813353) (lf 11543085096) (lf 31339772813353) (lf 31339772813353)) (node (lf 121510330671253) (lf 7527136368864564609070) (lf 121510330671253) (lf 121510330671253)) (node (lf 134706483601589) (lf 11007123492) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1269899) (lf 98966985670696) (lf 8560172038198548529174) (lf 1269899)) (node (lf 4362592311) (lf 123158187999296) (lf 4362592311) (lf 4362592311)) (node (lf 15101305037) (lf 8265060179407863906358) (lf 15101305037) (lf 15101305037)) (node (lf 1139548161054703836) (lf 1044943975603830854) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 57728185999369) (lf 1144030866671910996) (lf 8781532975879558823974) (lf 57728185999369)) (node (lf 98531217821732469624815622) (lf 9150368773764572102686) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906709733) (lf 9372062998708729348180) (lf 15906709733) (lf 15906709733)) (node (lf 3309863) (lf 101164197019656) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1597573) (lf 3359035) (lf 6124985642184786214924) (lf 1597573)) (node (lf 97318390292645) (lf 14362001424) (lf 891820490170613828) (lf 97318390292645)) (node (lf 44535120437257) (lf 9371864810638310735902) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257863) (lf 747682759421771784) (lf 15638257863) (lf 15638257863))) (node (node (lf 9740205152083120300036) (lf 3309941) (lf 91268994875406) (lf 9740205152083120300036)) (node (lf 64325524299813) (lf 954868679756480528) (lf 130855843250256) (lf 64325524299813)) (node (lf 12322920488879407022094) (lf 1008923970718318632) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 8523751535) (lf 1130494775867523092) (lf 8523751535) (lf 8523751535))) (node (node (lf 1243039680132456452) (lf 13691543628) (lf 7674728321559367811092) (lf 1243039680132456452)) (node (lf 136902151184565) (lf 116559775957036) (lf 136902151184565) (lf 136902151184565)) (node (lf 6510272585) (lf 7527091336166825705524) (lf 6510272585) (lf 6510272585)) (node (lf 17114800359) (lf 16845684774) (lf 17114800359) (lf 17114800359))) (node (node (lf 1466531) (lf 819750800632234030) (lf 8560036937906308562980) (lf 1466531)) (node (lf 1581121) (lf 117661971955796) (lf 1581121) (lf 1581121)) (node (lf 17114587351) (lf 954868681635692608) (lf 17114587351) (lf 17114587351)) (node (lf 3318163) (lf 16846225512) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1409392645) (lf 3342661) (lf 1098975075497836556) (lf 1409392645)) (node (lf 1433647) (lf 1144001175226662928) (lf 15570698344) (lf 1433647)) (node (lf 128106595131529) (lf 9372080983420424912926) (lf 128106595131529) (lf 128106595131529)) (node (lf 108807751456828358694338600) (lf 1098963530357309448) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 24740152582149) (lf 3441023) (lf 8781532962685419290638) (lf 24740152582149)) (node (lf 6936804533563976614036) (lf 1117009263874179088) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 62128917192777) (lf 7527082324569524437036) (lf 62128917192777) (lf 62128917192777)) (node (lf 13577312605488510992464) (lf 738675561106538518) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10256777044238822162438) (lf 16644333688) (lf 792723704437309462) (lf 10256777044238822162438)) (node (lf 1548443) (lf 136351119769646) (lf 1548443) (lf 1548443)) (node (lf 778315) (lf 9298059832039456702516) (lf 778315) (lf 778315)) (node (lf 1117025763931635894) (lf 2056368) (lf 1117025763931635894) (lf 1117025763931635894))) (node (node (lf 1026915284114751620) (lf 963877534855512118) (lf 107763145932836) (lf 1026915284114751620)) (node (lf 1614019) (lf 16912449648) (lf 1614019) (lf 1614019)) (node (lf 843811) (lf 954873079682203720) (lf 843811) (lf 843811)) (node (lf 3293453) (lf 8559928836122088685576) (lf 3293453) (lf 3293453)))) (node (node (node (lf 7231862348606289805445) (lf 3178841) (lf 127552744914956) (lf 7231862348606289805445)) (node (lf 131404458762415) (lf 954857684640038928) (lf 9003056044246666379320) (lf 131404458762415)) (node (lf 44535388872717) (lf 1135006070465789992) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040943819) (lf 1130533258238197772) (lf 16040943819) (lf 16040943819))) (node (node (lf 3154255887) (lf 105564055535632) (lf 7305586274501646270484) (lf 3154255887)) (node (lf 12819308727) (lf 98966650126366) (lf 12819308727) (lf 12819308727)) (node (lf 14430134419) (lf 1008900882047959084) (lf 14430134419) (lf 14430134419)) (node (lf 66528305913909) (lf 10066550806) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 12416376981) (lf 918823944785068062) (lf 882802294054748182) (lf 12416376981)) (node (lf 8389140541) (lf 112162400469046) (lf 8389140541) (lf 8389140541)) (node (lf 1728667) (lf 9372062981116543303732) (lf 1728667) (lf 1728667)) (node (lf 2072827) (lf 891820488761327684) (lf 2072827) (lf 2072827))) (node (node (lf 1035923583015338118) (lf 963880277192015939) (lf 936845490657034278) (lf 1035923583015338118)) (node (lf 125908377215173) (lf 6715389548831227346974) (lf 125908377215173) (lf 125908377215173)) (node (lf 1990819) (lf 1008918474234003532) (lf 1990819) (lf 1990819)) (node (lf 3440927) (lf 882802293115224072) (lf 3440927) (lf 3440927)))) (node (node (node (lf 10134610055) (lf 3309923) (lf 9002686725987477143566) (lf 10134610055)) (node (lf 105564995961004) (lf 819754091852234768) (lf 130855037943876) (lf 105564995961004)) (node (lf 130306960629957) (lf 109958679560232) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104127639757) (lf 1130511268139532302) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1225023080250851340) (lf 11543273516) (lf 8560036929110215540756) (lf 1225023080250851340)) (node (lf 66524279136297) (lf 12885426216) (lf 66524279136297) (lf 66524279136297)) (node (lf 1098999269653364884) (lf 9371810776238875213870) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 136905641205973) (lf 828753594659684379) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10551960982613777399830) (lf 116553870016547) (lf 8560181045397803286550) (lf 10551960982613777399830)) (node (lf 4228309039) (lf 139650862661696) (lf 4228309039) (lf 4228309039)) (node (lf 16980353229) (lf 9298113876334496874550) (lf 16980353229) (lf 16980353229)) (node (lf 9335178535360133824700) (lf 1130537660177088582) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 7181033515) (lf 1135030262339436640) (lf 108862791794726) (lf 7181033515)) (node (lf 127008023044231) (lf 8264952079822667284510) (lf 127008023044231) (lf 127008023044231)) (node (lf 16443613413) (lf 9372062999808240975958) (lf 16443613413) (lf 16443613413)) (node (lf 3391789) (lf 107761266884616) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1597575) (lf 3375425) (lf 8781316788803793485836) (lf 1597575)) (node (lf 97318390243469) (lf 16912449552) (lf 1071964475265761348) (lf 97318390243469)) (node (lf 7047094345) (lf 9150539910550412492830) (lf 7047094345) (lf 7047094345)) (node (lf 16040911015) (lf 828747552714588168) (lf 16040911015) (lf 16040911015))) (node (node (lf 1138699) (lf 3187075) (lf 936845489046421518) (lf 1138699)) (node (lf 101716973740197) (lf 1144019866924613648) (lf 134156257230956) (lf 101716973740197)) (node (lf 5436448785) (lf 123152819290152) (lf 5436448785) (lf 5436448785)) (node (lf 140203773485231) (lf 1130504671472320532) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 12147925125) (lf 14227767363) (lf 8560181044298291658772) (lf 12147925125)) (node (lf 516157) (lf 136350985551916) (lf 516157) (lf 516157)) (node (lf 8120967253) (lf 9297978767246163886132) (lf 8120967253) (lf 8120967253)) (node (lf 16711999671) (lf 138001058758712) (lf 16711999671) (lf 16711999671))) (node (node (lf 29139809902597) (lf 95668451278894) (lf 891809494249029668) (lf 29139809902597)) (node (lf 175926223028284) (lf 138552693194836) (lf 175926223028284) (lf 175926223028284)) (node (lf 6510338129) (lf 9150548936441364922432) (lf 6510338129) (lf 6510338129)) (node (lf 3482023) (lf 16846258284) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630683653) (lf 3293511) (lf 9002839847275296391180) (lf 4630683653)) (node (lf 11142112669538808283150) (lf 105557411561488) (lf 7305793459875714990136) (lf 11142112669538808283150)) (node (lf 8560226109437932765320) (lf 1008900880973791272) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 136904835899593) (lf 698136016963354636) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 9887797121270128132100) (lf 1335312) (lf 108861181181966) (lf 9887797121270128132100)) (node (lf 9002857884217955877012) (lf 1135024762163740688) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 101553901350691461164236816) (lf 7379517379178834346028) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 7852679251) (lf 138000521674774) (lf 7852679251) (lf 7852679251))) (node (node (lf 12282159251) (lf 16912449603) (lf 8560027923010472411158) (lf 12282159251)) (node (lf 1564827) (lf 105565196386356) (lf 1564827) (lf 1564827)) (node (lf 104576584825608356753915930) (lf 8265096207105371308084) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 8121131113) (lf 1130512370469748792) (lf 8121131113) (lf 8121131113))) (node (node (lf 30239724216359) (lf 1135007172595253302) (lf 9002902910864219226148) (lf 30239724216359)) (node (lf 1613893) (lf 139654889193596) (lf 1613893) (lf 1613893)) (node (lf 1925349) (lf 963880278936961096) (lf 1925349) (lf 1925349)) (node (lf 3490065) (lf 82472499068936) (lf 3490065) (lf 3490065)))) (node (node (node (lf 2617319431) (lf 3342681) (lf 792714907807285262) (lf 2617319431)) (node (lf 131403384938639) (lf 1116987273641295888) (lf 130854232637496) (lf 131403384938639)) (node (lf 100344827885064449117683724) (lf 100063074762792) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1941613) (lf 16845471756) (lf 1941613) (lf 1941613))) (node (node (lf 96217938911367) (lf 123156241842192) (lf 9002686729286012026900) (lf 96217938911367)) (node (lf 12282388647) (lf 112160789856286) (lf 12282388647) (lf 12282388647)) (node (lf 7852433477) (lf 8264952088618760306734) (lf 7852433477) (lf 7852433477)) (node (lf 112434676557187077582258228) (lf 747687708499165220) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 1220745) (lf 1008913529518686238) (lf 1062946279149895702) (lf 1220745)) (node (lf 12953559221) (lf 12214730806) (lf 12953559221) (lf 12953559221)) (node (lf 1810525) (lf 864791191529979958) (lf 1810525) (lf 1810525)) (node (lf 2072701) (lf 1044942876092203076) (lf 2072701) (lf 2072701))) (node (node (lf 22542605918217) (lf 112161125695564) (lf 7305739406784581795878) (lf 22542605918217)) (node (lf 125908377182341) (lf 8264916051025648255006) (lf 125908377182341) (lf 125908377182341)) (node (lf 7852597349) (lf 963886876006727764) (lf 7852597349) (lf 7852597349)) (node (lf 3178789) (lf 1062946278210371592) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13355901063) (lf 3260777) (lf 6789140487533087719438) (lf 13355901063)) (node (lf 3691421747) (lf 98963563118608) (lf 114362497499206) (lf 3691421747)) (node (lf 8117504253868195217548) (lf 954875276826345512) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104127590573) (lf 1044920335231418382) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 5570224147) (lf 13087653934) (lf 882802293920530452) (lf 5570224147)) (node (lf 66524816023593) (lf 14362001448) (lf 66524816023593) (lf 66524816023593)) (node (lf 1761367) (lf 9371846805035894243374) (lf 1761367) (lf 1761367)) (node (lf 139104664461493) (lf 1130511269750145062) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 8191210140077751713934) (lf 123158389325864) (lf 8560226081394077073430) (lf 8191210140077751713934)) (node (lf 8523341871) (lf 123158724870216) (lf 8523341871) (lf 8523341871)) (node (lf 794719) (lf 9298167919530025418806) (lf 794719) (lf 794719)) (node (lf 1720444884831944766) (lf 1130531063778312272) (lf 1720444884831944766) (lf 1720444884831944766))) (node (node (lf 15772000427) (lf 139648916504688) (lf 127554489745446) (lf 15772000427)) (node (lf 8486466154191170060422) (lf 7379517371482252951582) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16443547813) (lf 9372081019704308629600) (lf 16443547813) (lf 16443547813)) (node (lf 3457327) (lf 8560226073697495678984) (lf 3457327) (lf 3457327)))))) (node (node (node (node (node (lf 286727) (lf 3359031) (lf 127552476479496) (lf 286727)) (node (lf 1417261) (lf 11677319184) (lf 891813893100847160) (lf 1417261)) (node (lf 40136939708425) (lf 864777997390446622) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047274567) (lf 1130481580922486792) (lf 7047274567) (lf 7047274567))) (node (node (lf 40133315338247) (lf 3285391) (lf 9002749776382260445198) (lf 40133315338247)) (node (lf 8929043885775664726162) (lf 918834384642424848) (lf 130855172161606) (lf 8929043885775664726162)) (node (lf 7449747527) (lf 1135019264605519912) (lf 7449747527) (lf 7449747527)) (node (lf 1067481769849749676) (lf 1130537656418992142) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 14161436819) (lf 12214362166) (lf 7305739396888977145876) (lf 14161436819)) (node (lf 106115288719541) (lf 17046683688) (lf 106115288719541) (lf 106115288719541)) (node (lf 14430134423) (lf 8265105211006091182126) (lf 14430134423) (lf 14430134423)) (node (lf 9298276040563618382004) (lf 1130531060959739942) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 15033958558) (lf 918841537910636588) (lf 129752439291926) (lf 15033958558)) (node (lf 17114341567) (lf 116561923440716) (lf 17114341567) (lf 17114341567)) (node (lf 6376054815) (lf 7896107289032050409536) (lf 6376054815) (lf 6376054815)) (node (lf 3162371) (lf 16846028880) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597587) (lf 3522881) (lf 792724803277864972) (lf 1597587)) (node (lf 130303739076749) (lf 810734797835190288) (lf 1098987172541661254) (lf 130303739076749)) (node (lf 128106595147973) (lf 9298167906335885885470) (lf 128106595147973) (lf 128106595147973)) (node (lf 66528037642313) (lf 1130512367248523272) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 9597722763) (lf 3441021) (lf 11812323342) (lf 9597722763)) (node (lf 134702322573461) (lf 954875276826345488) (lf 134702322573461) (lf 134702322573461)) (node (lf 6510223377) (lf 138546787516456) (lf 6510223377) (lf 6510223377)) (node (lf 139654017663150) (lf 1044920335634071572) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 1237015) (lf 14362894422) (lf 114359142055956) (lf 1237015)) (node (lf 516139) (lf 105564793733166) (lf 516139) (lf 516139)) (node (lf 1549304248285167688) (lf 9150449850652492824628) (lf 1549304248285167688) (lf 1549304248285167688)) (node (lf 17114652887) (lf 138002669371472) (lf 17114652887) (lf 17114652887))) (node (node (lf 88255274414891845003001860) (lf 954870335466537012) (lf 7305739405685070168100) (lf 88255274414891845003001860)) (node (lf 12953559217) (lf 138552827412566) (lf 12953559217) (lf 12953559217)) (node (lf 123709958095056) (lf 9372081002112122585152) (lf 123709958095056) (lf 123709958095056)) (node (lf 3211529) (lf 792710509358055432) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221568645) (lf 3539277) (lf 7674737324360576057356) (lf 13221568645)) (node (lf 97318524510375) (lf 7516520464) (lf 8560181064089500958776) (lf 97318524510375)) (node (lf 630859) (lf 1008901980485435432) (lf 630859) (lf 630859)) (node (lf 136355080093896) (lf 1130504670935449612) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 918828891447050372) (lf 10939072528) (lf 127552879132686) (lf 918828891447050372)) (node (lf 93694038668630720082395158) (lf 138546787516432) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 15034097868) (lf 7527172396562072010796) (lf 15034097868) (lf 15034097868)) (node (lf 1990835) (lf 1130512368188047382) (lf 1990835) (lf 1990835))) (node (node (lf 12282159239) (lf 89620801191966) (lf 6789149499130388987926) (lf 12282159239)) (node (lf 1400987) (lf 123157382692916) (lf 1400987) (lf 1400987)) (node (lf 1810587) (lf 9298122882434240004148) (lf 1810587) (lf 1810587)) (node (lf 16712114409) (lf 1130533261190987832) (lf 16712114409) (lf 16712114409))) (node (node (lf 88859811120682653817520134) (lf 1008911880586788928) (lf 127554355527716) (lf 88859811120682653817520134)) (node (lf 97926090784102505085681668) (lf 900806791724859422) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1990887) (lf 9298276015816687157320) (lf 1990887) (lf 1990887)) (node (lf 3293461) (lf 90169080578056) (lf 3293461) (lf 3293461)))) (node (node (node (lf 2617434119) (lf 3375457) (lf 6051207674188580175886) (lf 2617434119)) (node (lf 8781505959783715651726) (lf 864786790262095888) (lf 8560226106682844512324) (lf 8781505959783715651726)) (node (lf 114912724082829) (lf 1008911876090232872) (lf 114912724082829) (lf 114912724082829)) (node (lf 68727060930637) (lf 747682759824424974) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 95668115988614) (lf 139648916504592) (lf 8560027921910960783380) (lf 95668115988614)) (node (lf 7010591510958326464662) (lf 136350046027806) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 117112149942421) (lf 8264961095818015064110) (lf 117112149942421) (lf 117112149942421)) (node (lf 136905641320629) (lf 1044925283906158628) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 253979) (lf 1135014319085289502) (lf 8560117995003019984918) (lf 253979)) (node (lf 16980091053) (lf 112163071557696) (lf 16980091053) (lf 16980091053)) (node (lf 8389369941) (lf 9150485880549023481910) (lf 8389369941) (lf 8389369941)) (node (lf 114852565098911132447113276) (lf 13154607172) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 31338833158153) (lf 963886879429279828) (lf 7674728331454972461094) (lf 31338833158153)) (node (lf 8412670172895966150788) (lf 7895990176750040891422) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7852564549) (lf 9298167936022699835476) (lf 7852564549) (lf 7852564549)) (node (lf 3162407) (lf 7674674271766769500168) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1138821) (lf 3178809) (lf 6051171644292049518604) (lf 1138821)) (node (lf 11068532857727317475340) (lf 13422362640) (lf 1071957878195994680) (lf 11068532857727317475340)) (node (lf 57729259986953) (lf 9371846796239801221150) (lf 57729259986953) (lf 57729259986953)) (node (lf 6912794663) (lf 1130485978969063432) (lf 6912794663) (lf 6912794663))) (node (node (lf 79791760605864921497911300) (lf 3482023) (lf 7231871352502177021966) (lf 79791760605864921497911300)) (node (lf 31339638464533) (lf 1116992771199516688) (lf 9003056057440805912656) (lf 31339638464533)) (node (lf 12322920488879407054918) (lf 1117009263874179112) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 1957999) (lf 1130485979774369812) (lf 1957999) (lf 1957999))) (node (node (lf 1243039678052057092) (lf 13087801408) (lf 8781478922788425629716) (lf 1243039678052057092)) (node (lf 136902151184567) (lf 105564659515436) (lf 136902151184567) (lf 136902151184567)) (node (lf 6510272597) (lf 9298167915131978907694) (lf 6510272597) (lf 6510272597)) (node (lf 17114800371) (lf 1098969578946330662) (lf 17114800371) (lf 17114800371))) (node (node (lf 1351843) (lf 107213927350316) (lf 6789149506826970382372) (lf 1351843)) (node (lf 12819226783) (lf 136353133035596) (lf 12819226783) (lf 12819226783)) (node (lf 15101321431) (lf 9371846814931498893376) (lf 15101321431) (lf 15101321431)) (node (lf 3260675) (lf 1099005862830047336) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1409359877) (lf 3227973) (lf 891809492638416908) (lf 1409359877)) (node (lf 8707709976289488486540) (lf 86868935032848) (lf 1098992670099800144) (lf 8707709976289488486540)) (node (lf 128106595147913) (lf 1144001175227334686) (lf 128106595147913) (lf 128106595147913)) (node (lf 108807751488355205487820872) (lf 1130533257969762312) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 7453250302387237781643) (lf 3359103) (lf 7305793436785970806798) (lf 7453250302387237781643)) (node (lf 103915996881045) (lf 1135019264605519888) (lf 103915996881045) (lf 103915996881045)) (node (lf 62128917192781) (lf 6715398563727063498796) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856946257) (lf 1130537656821645332) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 47832447049751) (lf 1335408) (lf 129752305074196) (lf 47832447049751)) (node (lf 1564861) (lf 117659421818926) (lf 1564861) (lf 1564861)) (node (lf 761931) (lf 7896107282434980642868) (lf 761931) (lf 761931)) (node (lf 1144050661036179670) (lf 138004682637422) (lf 1144050661036179670) (lf 1144050661036179670))) (node (node (lf 125906229436549) (lf 864791188308672547) (lf 7305793448880598712356) (lf 125906229436549)) (node (lf 581699) (lf 138553498501216) (lf 581699) (lf 581699)) (node (lf 827427) (lf 9150503904843137646664) (lf 827427) (lf 827427)) (node (lf 3326217) (lf 792711608869699592) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11074183301) (lf 3539279) (lf 8781587004781436207116) (lf 11074183301)) (node (lf 97318524477583) (lf 783720896249823248) (lf 9002947957855609290808) (lf 97318524477583)) (node (lf 1053954476615417994) (lf 900818886352863272) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16040960235) (lf 936833944040112140) (lf 16040960235) (lf 16040960235))) (node (node (lf 1171471) (lf 98966985670672) (lf 6124994653782087483412) (lf 1171471)) (node (lf 101717107957927) (lf 10603528222) (lf 101717107957927) (lf 101717107957927)) (node (lf 16309199059) (lf 7896161321232462676012) (lf 16309199059) (lf 16309199059)) (node (lf 68727329415221) (lf 1130533258909286422) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 7896026205551422750854) (lf 810737553727979550) (lf 8560036930209727168534) (lf 7896026205551422750854)) (node (lf 1548349) (lf 139650057355316) (lf 1548349) (lf 1548349)) (node (lf 1826971) (lf 9371954894725486215220) (lf 1826971) (lf 1826971)) (node (lf 136905574121656) (lf 12348489755) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 127005338427527) (lf 918844280247222307) (lf 828759099599945766) (lf 127005338427527)) (node (lf 117111747322053) (lf 86868935114782) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925315) (lf 9150539935839179931724) (lf 1925315) (lf 1925315)) (node (lf 3326231) (lf 8560036922513145774088) (lf 3326231) (lf 3326231)))) (node (node (node (lf 10134560903) (lf 3514795) (lf 7674521152677973508110) (lf 10134560903)) (node (lf 105564995961004) (lf 1116988373152940048) (lf 127556503011396) (lf 105564995961004)) (node (lf 114912724033677) (lf 918844280247222312) (lf 114912724033677) (lf 114912724033677)) (node (lf 110016824881924623630630988) (lf 828747553117241358) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 44531361898505) (lf 1335336) (lf 7231871355800711905300) (lf 44531361898505)) (node (lf 66524279136309) (lf 11677319208) (lf 66524279136309) (lf 66524279136309)) (node (lf 134704470204565) (lf 7896071250339426730030) (lf 134704470204565) (lf 134704470204565)) (node (lf 139104933028069) (lf 16845668388) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1302559) (lf 109962102112296) (lf 8707745990788493377558) (lf 1302559)) (node (lf 4362592303) (lf 12885819456) (lf 4362592303) (lf 4362592303)) (node (lf 16980386013) (lf 9371864823832450269238) (lf 16980386013) (lf 16980386013)) (node (lf 1139548161054703804) (lf 1130531063107223622) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1400875) (lf 1008923977362178134) (lf 107763280150566) (lf 1400875)) (node (lf 127008023060679) (lf 9297942726354516951070) (lf 127008023060679) (lf 127008023060679)) (node (lf 16443580645) (lf 9372081013107238862932) (lf 16443580645) (lf 16443580645)) (node (lf 3326247) (lf 7305793433487435923464) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1138823) (lf 3391803) (lf 792714907673067532) (lf 1138823)) (node (lf 97318390292621) (lf 15033171984) (lf 936856486444400708) (lf 97318390292621)) (node (lf 7047028805) (lf 7896161313535881281566) (lf 7047028805) (lf 7047028805)) (node (lf 15638257831) (lf 1130494775062216712) (lf 15638257831) (lf 15638257831))) (node (node (lf 13490004103) (lf 3252619) (lf 828759097989333006) (lf 13490004103)) (node (lf 64324987297813) (lf 105560632983568) (lf 134154378182736) (lf 64324987297813)) (node (lf 1712209) (lf 117655261069352) (lf 1712209) (lf 1712209)) (node (lf 69826572574767) (lf 96767426330644) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 12147925139) (lf 13690830915) (lf 8560172037099036901396) (lf 12147925139)) (node (lf 16711622837) (lf 117659287601196) (lf 16711622837) (lf 16711622837)) (node (lf 8120967255) (lf 7822239241346715402292) (lf 8120967255) (lf 8120967255)) (node (lf 17114800343) (lf 101166881374235) (lf 17114800343) (lf 17114800343))) (node (node (lf 1351717) (lf 864786796906020910) (lf 9002758795676143108132) (lf 1351717)) (node (lf 1441187619047702584) (lf 123159530176596) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 14967038111) (lf 9150539929242110165056) (lf 14967038111) (lf 14967038111)) (node (lf 3350935) (lf 1130534364192292972) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483134469) (lf 3162439) (lf 11812306956) (lf 2483134469)) (node (lf 61026049810447) (lf 95660598951952) (lf 15839133804) (lf 61026049810447)) (node (lf 128107132035209) (lf 900814488306286632) (lf 128107132035209) (lf 128107132035209)) (node (lf 108807751488355205487591464) (lf 1130537656016338952) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 42332338626565) (lf 3473791) (lf 107761669537806) (lf 42332338626565)) (node (lf 9002857885867424759972) (lf 1135023662652096528) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53331750363153) (lf 7822230229749414133804) (lf 53331750363153) (lf 53331750363153)) (node (lf 1657386792662171728) (lf 747682760361295894) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 10256777044239291965446) (lf 16643981379) (lf 6789140491931134230550) (lf 10256777044239291965446)) (node (lf 2056381) (lf 138550143057966) (lf 2056381) (lf 2056381)) (node (lf 1007711) (lf 9371846808334429126708) (lf 1007711) (lf 1007711)) (node (lf 1144050660230742198) (lf 882806692436803640) (lf 1144050660230742198) (lf 1144050660230742198))) (node (node (lf 1026919682161262724) (lf 1008906383028650038) (lf 8560181053094384680996) (lf 1026919682161262724)) (node (lf 1630403) (lf 17046683760) (lf 1630403) (lf 1630403)) (node (lf 942187) (lf 9150539933640156676168) (lf 942187) (lf 942187)) (node (lf 3375377) (lf 78074452492296) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1105927) (lf 3211609) (lf 129751768203276) (lf 1105927)) (node (lf 131403519221903) (lf 963864884028997648) (lf 127555697705016) (lf 131403519221903)) (node (lf 59928820162573) (lf 864791188308672552) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040943787) (lf 1130534357749841932) (lf 16040943787) (lf 16040943787))) (node (node (lf 2080497675) (lf 112161125400592) (lf 7674521155976508391444) (lf 2080497675)) (node (lf 101717107859607) (lf 100066161770526) (lf 101717107859607) (lf 101717107859607)) (node (lf 8929188018558074372242) (lf 9150593961442522431532) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 68727329169461) (lf 10403102742) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1237129) (lf 918841536971112478) (lf 891809493309505558) (lf 1237129)) (node (lf 4094074925) (lf 116560447045686) (lf 4094074925) (lf 4094074925)) (node (lf 2056395) (lf 7379562420672666271798) (lf 2056395) (lf 2056395)) (node (lf 2089211) (lf 1130512371275055172) (lf 2089211) (lf 2089211))) (node (node (lf 1035927981061849222) (lf 1144024264971190307) (lf 1044931881714122790) (lf 1035927981061849222)) (node (lf 117111478853765) (lf 7527046288075924013086) (lf 117111478853765) (lf 117111478853765)) (node (lf 8929278100447367282850) (lf 9150593979034708475980) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3473695) (lf 891809492369981448) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11208351879) (lf 3178857) (lf 82472901722126) (lf 11208351879)) (node (lf 12886352046) (lf 864790088797028368) (lf 134153572876356) (lf 12886352046)) (node (lf 121509793800333) (lf 1117002666804314152) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104127639725) (lf 891797947900542990) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1225023080250851336) (lf 13087637548) (lf 8707610881700160389140) (lf 1225023080250851336)) (node (lf 35737953542185) (lf 13422362664) (lf 35737953542185) (lf 35737953542185)) (node (lf 1098995421161226388) (lf 7822320302841473335342) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 136905641205941) (lf 828753601303609382) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10551960982613777399822) (lf 116561319460904) (lf 8707754997987748134934) (lf 10551960982613777399822)) (node (lf 4228309023) (lf 112163608428616) (lf 4228309023) (lf 4228309023)) (node (lf 1135030266232471756) (lf 8265105215404137693238) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 2089087) (lf 13288824902) (lf 2089087) (lf 2089087))) (node (node (lf 90068884478223274941366282) (lf 1144037461594194016) (lf 8560226090190170095654) (lf 90068884478223274941366282)) (node (lf 1035945575462789314) (lf 9150395795362336374814) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15906676933) (lf 1117015860944175200) (lf 15906676933) (lf 15906676933)) (node (lf 3457325) (lf 7674737322161552801800) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1204363) (lf 3408193) (lf 82472767504396) (lf 1204363)) (node (lf 130304007577765) (lf 17046683664) (lf 13154779204) (lf 130304007577765)) (node (lf 5436416009) (lf 9371900839435329765406) (lf 5436416009) (lf 5436416009)) (node (lf 1892551) (lf 1130504670667014152) (lf 1892551) (lf 1892551))) (node (node (lf 1006739467) (lf 3219847) (lf 1044931880103510030) (lf 1006739467)) (node (lf 101716973740181) (lf 918844280247222288) (lf 134156391448686) (lf 101716973740181)) (node (lf 6510223433) (lf 1117015860944044072) (lf 6510223433) (lf 6510223433)) (node (lf 140203773452463) (lf 1130511268542185492) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14295408773) (lf 14228676692) (lf 9002902902068126203924) (lf 14295408773)) (node (lf 499763) (lf 138550008840236) (lf 499763) (lf 499763)) (node (lf 8120967241) (lf 7379562419573154644020) (lf 8120967241) (lf 8120967241)) (node (lf 16711868599) (lf 107763951951940) (lf 16711868599) (lf 16711868599))) (node (node (lf 55528894341157) (lf 1135002774548742190) (lf 1044931881579905060) (lf 55528894341157)) (node (lf 175926223028280) (lf 139652204838996) (lf 175926223028280) (lf 175926223028280)) (node (lf 6510321745) (lf 9298122889031309770816) (lf 6510321745) (lf 6510321745)) (node (lf 3514795) (lf 1130537662861443182) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630814725) (lf 3342663) (lf 101164465455116) (lf 4630814725)) (node (lf 11142328850567594852390) (lf 109955994943504) (lf 7674728341350577111096) (lf 11142328850567594852390)) (node (lf 1044945627757707400) (lf 1116987273641295912) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1117020816129425608) (lf 1130484879725854732) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 112711552835723) (lf 548880) (lf 8560226076996030562318) (lf 112711552835723)) (node (lf 9002857885867424645268) (lf 123152819290128) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 123709085556937) (lf 7822239236948668891180) (lf 123709085556937) (lf 123709085556937)) (node (lf 2007283) (lf 828747553654112278) (lf 2007283) (lf 2007283))) (node (node (lf 14429642899) (lf 16913031292) (lf 8707601875600417259542) (lf 14429642899)) (node (lf 2056383) (lf 109963242962996) (lf 2056383) (lf 2056383)) (node (lf 1827037) (lf 954862084565925940) (lf 1827037) (lf 1827037)) (node (lf 66528306077753) (lf 936849887965347896) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 25841275035655) (lf 1144014371850010678) (lf 108862657576996) (lf 25841275035655)) (node (lf 46734412161093) (lf 783713199668396062) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990885) (lf 9150548940839411433544) (lf 1990885) (lf 1990885)) (node (lf 3522833) (lf 6125057697579801018376) (lf 3522833) (lf 3522833)))) (node (node (node (lf 4764803079) (lf 3359067) (lf 6789068429939049660430) (lf 4764803079)) (node (lf 131404458745999) (lf 1135001672419213328) (lf 134152767569976) (lf 131404458745999)) (node (lf 100344827939109294114947084) (lf 1135007169977434152) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68727060930667) (lf 1130485979371716622) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 783713206178758790) (lf 10939662352) (lf 82473304375316) (lf 783713206178758790)) (node (lf 12282388631) (lf 116558836432926) (lf 12282388631) (lf 12282388631)) (node (lf 5704818709) (lf 7084369475098456277038) (lf 5704818709) (lf 5704818709)) (node (lf 112434528969722038816768052) (lf 828752501791981604) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1515669) (lf 89620801781790) (lf 1071953478404653078) (lf 1515669)) (node (lf 12953559213) (lf 136351656640566) (lf 12953559213) (lf 12953559213)) (node (lf 6510321749) (lf 9298023804341949300790) (lf 6510321749) (lf 6510321749)) (node (lf 14020088513050675347548) (lf 1130531062973005892) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 57727112241189) (lf 112163273179212) (lf 7674674288259443916838) (lf 57727112241189)) (node (lf 8412670172896167502018) (lf 774706004842872862) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7047258181) (lf 9298122900026426048596) (lf 7047258181) (lf 7047258181)) (node (lf 3195173) (lf 1071953477465128968) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13356032135) (lf 3309929) (lf 7231862345302922264590) (lf 13356032135)) (node (lf 12282405043) (lf 1116991671687872528) (lf 8781695123058330501190) (lf 12282405043)) (node (lf 8707800064226900869260) (lf 963882476215304232) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 130307497500845) (lf 1130531059349127182) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 12013707411) (lf 12080930868) (lf 891809493175287828) (lf 12013707411)) (node (lf 11511308769138242404404) (lf 15033172008) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 5839052823) (lf 8265060175009817395246) (lf 5839052823) (lf 5839052823)) (node (lf 139104664330421) (lf 891803996086911014) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1581215) (lf 10939662376) (lf 114359276273686) (lf 1581215)) (node (lf 8523341855) (lf 13422690376) (lf 8523341855) (lf 8523341855)) (node (lf 8523620447) (lf 9371954895824997842998) (lf 8523620447) (lf 8523620447)) (node (lf 14093884496544365527102) (lf 1130533262801600592) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 11745452171) (lf 1144052856904466556) (lf 129753513033766) (lf 11745452171)) (node (lf 1035945575395639430) (lf 7896026205547059920926) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15369543845) (lf 1144050653250650224) (lf 15369543845) (lf 15369543845)) (node (lf 3506479) (lf 8707800026287440527368) (lf 3506479) (lf 3506479)))))))
set_option maxRecDepth 524288 in
private def p38521 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4ef60fc8260a5831d4496053bb8bae1d64362855aa773184432053b783124c740d4489986de0e623cdc79b11314ed61aa876087930eb41e453b3913a20da9d8c5470ab211f20d2c18903491d863a88760a7571d649d553af875a177c20983c8a75b1a940fc834ca7571b042ad53a9851e178401d81a6a74f177c20b8634a73f062c03382c5038a1f9e18087e7113a203a9cec6ff0ee14e6e0a2859702f903362cc83930f090326064800f01994e3e0b3837b01b205da9c3c36f27354dce37d86e90bad4cae1ad866d0ec94c461aa85630af645862d0839d22bf21b443788248ee71d5c30c83610ade1dcc3279070a2bb164489a446183f209b4133445d88ba14bc23051578eaa15cc3788774a29b15a433392c0a26b1d5c1c38784a0eb15d43b95073894a1a5494a50718eaa1dc43b986bf0bea175a837c18f008a17f415681b6a0db01441f0478d8f4e1e2e005878d0f1541ae32a844e8fcb01f49ce47c78b421dfc3cad2af10cd13ae2f883de85af17840d2408583220b5c0eb400789d6016c003805f22f5001e27580f100b6017402c8057000e45648a6906f07fd00263ca87c6800f017400384eb00b64542003c00909d6001c02b805900b602141ffc623010f06440ea4085849e09448394009800e188c0c884eb00b6016402b906922be09740ea40078c46064402b81d507fe13ac02d805900ae093c003873b26560024838874305b241aa004c42b0c8d001e9c382d907fe093c275862303220214043805b00b2020c02b937726be41c4212860502ca41b4004800709ba419c83a804f0bfa0acc0db43ff8c460edc275805b00ba017c02b915726ee0ffc212915b09fa4554275805b010a021c89a874322a61f940af90d0a26b18140c893110012001c9b9845909ba44d4868915d22c2013c15985f5036d13ae9cf805d00be4e3c8fa44e589ca13ac2ad53a58b36061a9c7c2e5271d4e8e0c8861703a94dd600f80e0801300240009374a74315c4240539f80ae4e761db850b0c3e0ffa9cdc355073921669be88108f231e4442c8526a7332e3c05c8b1ca72f0d4c955539581722c32409c88710254e4e1da818f00a600a29c8c4cd0ab54e3e02b938d83224d6a9c5c5f708ea0f9a9c4c61f26bd4e1e02b932a8f87227c3e14e8586ba061a44ac79511293a0e7428e830ab54e162ff805307c54e0e4328832a70306440e8537389be00140009372a6ff215c9bec89f0fbd4dee27e8526a6f305ec072537788564cfe30a935e8fcb177c00480050002137c99083ca800f18142ef800700024cfc31a80b9110206943cbc7970fc902be0b680ae849b0934123834ca6eb177c31a930f07954dce2938857113e1f0c087537190fa4dbe4438858a6db02b4070536b852635021fcc3b707f141be837824f22994d7e1db83faa2af455c1db935ea6bb186c3118262a6ab0edc9ae47d1a6aa1f429b4c68f04cd4d9e24893658f3a1f5a3d1c7a30fa14b260c881d68ebf1d443af484da59221329b1c50f173d4d8632786a083b318840ec535fa2ae45149aec62307f54d6e31081d6a6b306440ec535783022b62424c84926ab22c443353538232047c01453518d8e1cd29a7c5cd0e094d362b884f2a697187c9a4c3b707fd4d1e99185a0a68b0edc31183fea68715b425f847ca683197435b533f8c0a4c4299ec8b110914cee41887c5910e1f12442c89711094ce635f8702a66f15b423e5335a62a148a989d3130f854cce2b7933186ca4cbe3aa8772a65b227c416532b83224ca631181d6a64f221444b882e8f3b1e7442647f5914a1fd23d1c7a3264b219c2d05323a57a21a2429c79b10a54c8641887910f8a043a98fcaeb02fe2dd298ec83310ca1f8a98dc57509054c661af92f0a62f149c98ac82d2627227c42b5311801200042ef83c90c6a4c3e416889f10f14c360b4816d01c14c2e36983590ec54c263278684915f22bc35b53078c321a82982c1f904c54c0e309863e8c9316ec39846478c8e16ec32453018b8e173435048a38b7616f4350488b8c321cc23ccc8a30cd21e6444586baa5ff1a5497b92fd8d7222be45788b111114bee09183db09f522363ce888ca5f34abc45052f78ea6162434a8778a5eb0d0413552f3832606541a652f183f208ba955c7530d2a4aaa977c7e7113a20aa976c44b0ab54bae3aa83670d021dd2974c6290d714b9e03a80e0a5a70db496952e58f3a1eec07a52e3a5aa0e623dec82501ea1e7e3cf87bca5c3207c401c8a510054b7e1dc83bb0ab54afe95f86baa5bb09fc96b52db86aa2e0a96cc0d30b164ae296bc1f906c60d3296ad2bd103d4ab63a8835b0cd21adc444888b0f461e6442488a30eca14b49564ce186de0db467052d384fa0b2a968c5fb07c94b3e44e87e68d534a9c1cf46a78d4e171435452cd81a64aca072c0e5002e039a439c81d0731209e45d83990f431e8441348018f4220023c4c78910e616e2965d2c70efd4b2644788b6a58f22dc3fec88f0ff94b1612188890ff722c43fd52c3899a13d2960c6b70eca4afe44592bd914a228a95dc06d01c14ace3a992b2a573059c1b8839d02ee4ade40e92b591621f42959c58b02ce1a541bf877f02ee4ac645c87d990de1f62957c8b1115d4ab62978492a5570dcc2c4877f25530e74953c8af11622072952c4a5074315f42d0439f87420c741cf52a38d321ae2950c44908f5) (ReplayFast.packedGroup 6 0x1d963a887648eff1d4c3bf4829882e52ca3edc8290fb51efe41487be908b21bc436481b90de21123d7c81b0f5d1e4e432879290a3219442d483d90ca20f23dac8650f69210e44788428f77223c3dd4805913620123f8c8a50fe11e3e452878e9083229442048179162205a403c8b1100d206644b88508f67227c3d94787913a1e1a2dcc8750b7114f6431853c902f217c29e47f190c214f2196c81906591e3e40b832c83ef1fc40fb400b8f1e002a3c3c78700151e4e3c9800aa98b186c1fb543d80d650f2a0ec3b728390afe1db82bea7fb063c9fe54078b22501a9cdc169273541ae1dc906aa0eb1d5483a538f8b164e3a9d4c1e9275141b61da906ca7170ed49c544eb876a13aa042c07b010904260b58108840b064c10247858eae1e120e9c19103a5113e1dc844e8373063c0dc41b7831e06da0d9c18f036506d60c781b487c30ed41f043e7876a0f9a32dc75b0cb51dc63aa87708edf1d543b7476d8eaa1db21fec3b707f90a1e0ca828689af0eec26b41b1831e06c20bec16902f91dd63aa877487c70ed41f143df876a0f7a285c61f0a1550ee03d943aa74701dc9d140cd8eae03329c2c3b527094bae2ba92eaa987464c8d7860929455306032806b20f1075623783e283a300a42e481d481cf0644073814303a152fe09d8028a947105ca5154a18d7e1ce20e3c609031652840e354bd854e0d32119c0710322093c0ea422d845a0ccc11954bb88524d7aa5cd427262a14aaa5bc6ad0c5d504e033818b28ce5034a0952d1882e4b42a5ac07326bd52ce01e92d0a963186c9af54af8c9e1a0aa2ec5f728b952b613b92d704f14b761c492dca95701c4a2447ef90361fbaa35c1e328d552a62258480a94f0b3c1a653c1a78218caa52c6190c9e175aa51c03d274e4c3c96854a1a78218d23e7c78b107104d63e78134a93f064416c862103a5075e0c881d703aa0b3c126544983225122968c3ad0bbe4b42a4ec033012152461d79490a7f7188416c941089db13b49fd535b80f60644172935a87970eb41e5549b8316071aa35c18b0c1251aaa4cc3650699525e30c944483b301ec0c882e503b152562ee873d27fd524e0178090a92313fc1f6548f80f24d22a24c62128915236328855aa91701fc9a253eba7d61ebaa2cc50928b1142e1db807d0a160ff2a07c067281d52262b884f48f8f15fc3e354878c22190a441c89f11055216023809a910f007c07448159162205419647cd8f9a221c3d55483875209e2a40c0fb28ff137c01e8112a8fb092c1a6547b8d7e1cbaa3ac4ff28e951e62f68094a8eb0ebca3a547786ca0ad2a3ac1e10c1e51d4994c2c528790fee1db8615085e0fea27dc191265113de27b854109f51f3e3e7881b10b90f961da83e4a8eb50cc1f654738c261902a38c34104c151be2df872ea89f10d4a27546d807a137c07d83cb026a20ac3e4c89d0f9116be2d785a928d70b140e3545d876a0134a2e482d905a137c44f88570a5551a63258670a8cf03ec09a546582f603829d1c24f2745518e2e485cb005150cea19883ca8c317c421d545f905a227c3d38090a8bb11e41f1545b80b6024223bc47708d6156aa2cc5030ab5515e02480c4a8ab1c3c2eb545385ba0b841a64895884e190a419c8951065514630a8427289f17c4322544d814e038aa25c5ed0c81025632786868127024c0008094a8930b640eb5447875a00cc1e554458c9e1a92a21c6110d4950a6a148682a88308041a653c3a78620b2a1fc033284d50f60c5860f038d50ee30b8084a87309449d1543780a20592318c6310fdd505e30482c50e86505c9e0942ea86b088410b834ca86721943f654318a9611ea063c22508f2031aa17c5db0c6950b62e686aaa8574ecc43b54298b9a1c0aa13c3ad0bce13741e554258e621a742eb535580fe4d52a11c6bf0bf6175a968c4df079522061da92d08c63206c4408630a843502c41d541fa7fe017c43f80910f5b21943d6541d8c3e01cc1fe541b8bde1d3432253a983124ea2a0cc70305061a32a0bc18b282550560c581e1038a4f1c04854138c12019c0e354118d7e1d2439a43f7876e0fdaa07c18b01f60b140e38135281b1faca05c8870f990afe03c83fa85770afc19882baa813059c3a9857f06fe1df49588174a65301fc994470d831e012c0d8470781a603545df468d8e1a16fc38346898d1a16f43445407866e0cbc3c25405897e15b424254038ea215a405c932b0cda084445487f7911e1fdaa00c6d30daa36623fcc8290ff14ffe3038634a7fb17fc0dc53fb89ce156a956c4a925594fe605380c2a7ef1afc38253f58d7e17ec38253f385aa0b441a653f187120b9a9f4c5d500514a3e9f4928f27e14fbe25493eea7e34fa4926528f8e824a3a9f7c0d50d32430a965c2430ea64b2a9f6c0b917154fae40d8880a7d31d0c39e924ea7cf029c06f53e5814e031a9f1d2f3069a1b1c14347378d7e1c22399c7330b8e1cda230c38308c14f8607181fb014e08c29efc3b50ad615b41f353dd8cce4a4a45ac2cb116a202e44d880aa7b71cc439782e50a194f6605380c4a7af05b40624891913e22429eac0a701c14f4e0c981fb00514f4600d85d6a79f0ebc03583eca79b1f84449c88711254f2e13f834ca793064430e85d6a78f4b3c3d253c5866a156a3efc7df2787227c3d353c1a59e21da41bc837113a1e929dfc01926e9)) (q (ReplayFast.packedGroup 6 0x11c219809aa9cf17fc0da54cd843a06d21fdc07307f51e46a4884ff0f2220ea3e7c0fb013e00d41d787cf29214e76039933ea6b301cc217809aa10b1f143f05081808e10d404d507f88de4f62560c25701c5202630481e503890a2e3d387a526fa4b3c0d381a5038a526c1ab828b03e20dd43c788090595121602e81e5292511fe23f854309092aee55d8ac10a1e2ad2833c25d0c3a4d6282dc25d27393996a669022814721e4996849d275d018e03180711cca028c9a290808147399403180a3080241fc842860b02ae419c03484ff292220eca05807102ba416ca3394db85824e3283fc3af00e2100430e92c9058205740ab905b20ce01a427f9467281620eca4885a90c0e51b4841843520fd52460349490a26f13fc89b519d84fe0ad2732ce65233946ee3108086a33b46eca6d919ca9cb08042eb54e38bea1d3a8ddc06300e247049ed93452375538637c86f707cd537e27783e6a9bb171434154db80c601c49a254d5a61e18baa0fc619283d530e37c84f0a983228c9dc51338c22512a031c063211114f627f913280c7018c8e084890a7a028a031c06302c6471c3a191aca6af114c9d7406381461004031842f086a4d5c83c908120fe5304307815720ce13fc1f6883b26de530aa65c4df0a4d530e0ae852709be416aa3ac52b262a0f1a9abce6526ad51ae27f9466a84717bca10c6130e8e19029abc0a300c614f621791be821f0e341a6406380c6028c200810f20f2420c840853d2982055c83384ff07da20fc3f7946b26ad50569b7883aa6434c0439c50e18ade1db24e8c5db0d6618ba087c06313a24702031c063232a028c2149191021e0574870410f807a20a426f88310f8a055c89980fb021d018e051842900c6420c83f932126af058c83e53298c364d22990c60903c64e9ca51887720b64b3c0a990672273019ca35406382c6471c0518063085244e40ab81e302ba44dc87180fb007a20a426f9320905b20b44145139a362078c8d2406382c6028c214840102ae018c8e3860926ae21dc967815d0c124ca4a35913929464332a01c56b09e504ae0958786a6af18d42ef91b4a65346a430491a521c620a4a51861f10561cec39e92cf2356526c35f82c10e694c2e98a83c4a37315b423d411b82360422843c5dd0e7e18d2811c03928e9403e2f383ca8c73011c2f883e28a7b182430791b68587184c3a586448147507416180a30082055c29e9067210213fc034815d02c6416ca6c907d20f20b14307946728420fb229ec2c3283a14f40ae81630c72399624491c08c73470431c91a721ca17c42f791af09ee0aeca1191bc8a7b14f403880a31cc3010404d453d82c6507416180a302ae057429e906720b641f4841907929b6420229ed1c10a7a12248d3453d8a7a12248db90e52326078c3a1889b2372530a161d1c126520b0a6d5c5490b4d274624491be939f184c3a3947a8b5b0a14084459fa806466a051c0a302ae4704161859f201e41fc8338455283a420427f8dab02ba416c26f85ad1b65167e8e080a30586055c2cf94d702ba450c03091c1091246bc81190e5075a00e404f845501f6137c1e3882b0f0e273c4e885ad8ae213cc2a8847c8b3f470405182c302ae507429e806102c6057424491af236e408c87291a7075a00e4a3a85df09be1d0c04f80fb105620c4996878726de21e42da852b094a18ba2cec07127b514f6244913a85874d5c039930b2995028e0ab85ad201e4ca48e080a3210617c4a6b9081290e5052051d0671cc23994023941d21020ebc03484ff0c0e274c1f688391076502c9b790870b3a167c0ae816320b641f407d803528ce1d0c098878b0586149c051817709b7136c3ed853ca10f14a4291873d09b2421a2d6c5ad0be2535ca6a4639a90e46ea2d6c16302ba5074994804702ae4704244913b236e408c8d390e500c2027c3a180fb006a16b4a6c91928c6f18e42d48636a9b7078c16284ff28255366038809a8b5b062c162946b03c6071c3f485ad0f155216277888097fb2f1c5fe82f518194ca68e09329290a535c2049080a9af01cc9855485a90a01cc99485f129ab521c8dd91c0a9a71cd4397838b299f16640be51bb8912122c8dd5329a382533c0399328a9a3112c0574ee59dc63b942ad54cfa3820fe499454cda61e52caa65c41d082246c2a64c0a908d641aaa63d4b30bbe00f443c932d079546e6a2e91b8a967177c3195495a86650f2a3ac455275d509635f874ea847137c1498d2ca83f4c04397508787ca17ec843541785821ce2a0ac489090e4212a01d19f03c646329edc251273b18740435357882210248d7532b8f8a002a994c41d081246da1fec62307f94c2e30a83fca5f71d0ca5152d38c3250928a6c62127b5039e03a80e691630174a0a48a5881e507a44fc7512299227603594749137078ca0b489786b6500a0eac3b503a9223e20594948b5f019c2d74875876a508a437c06b26510b5e0c482d690db1d4499548658eaa4e723b9c77322b9218e0c2935690c315c497d417182ce05c20bbc16702ed1d9e3a88766834706240d141a9831206a20d0c1890341069e0c481a6878b0eb41e243c7875a0f1a1e6c3ad0799217e17592d282f3059c0bc417582ce05d20b9c16702e507260c581c887db0ebc1f641c5831607123bdc7530ef51df63a9877c8ef31d4c3bc485b8ea24c2a3b1c7510ec5) (q (ReplayFast.packedGroup 6 0x774047565782d605b4b2b5671855613d2b37c58d02ed3e2e2ed81e50c6503a60b6816900ee03a2781cf7b03ca3c0a741c07f07fd393e03f94489c7b3bac0f58f8a9c0338f470080eb01da38a2700ce0101de393a71ece051c7a03c473d4e778ab2153c2a385551cf63a0c2438e76acdb05a40c3566b86e24e3c439d2b510e54cae9958112acd3193c2f691330e264f22b33c5ed0c852276206889caccb13fcaad56638c1e503ab30c0d517cd2ffe7788ebb067a0d0c0b48f1905ce0b145ff80d119c9597e2e085c30051590e2fb80470866590ab2ec3b70a9e151c2aa815d02ae058c2798e9b0a1a3afc79b8f3b09be596e27f89e8a887193ca21565982d605b41da80470051595e0c78045005159560a58164aca71a54741534fa69e1a12b1ac33506865584b1a804f0571594630886a0ac9f13744bb40958bee11b404a552d805a54b2b26c05f07d9592e32793c8ac930ed41db843eac8f17dcb2156458c9e1e129f4c16b02da174c9f4564388da0f8ab20c05f2c7f079c048563d83c20242a31c16b02da518ab1dc0f1011958e69db83c881271004049563788b2106c1e44e219c42014c0238e109c4338840228ee0ac6b05ac0b681b5031e17040144f5986e20e6a724cf5908ae114c7244f599c9e11647ac48658ae60d9443256338c4601fca9d5631855a06cab17c51b0a3a2a92b16c3bb076e1432b15c5f70bea13c2b14c39b2c4f202c41056258eb6588e32a855aac43064c0c88260ac3f048c37c84f6ac3b1334279561b876a0ee423d56198dd61bf42eb52cb83e2035496556178b8e16ec38455dd888610ec30a9348a5970df496547bf86f25772109c7bf10e1083e1098321041d5856264847eac27481420c8fd2882b10542099006ac2349ac7fa842124dd583e328844eac1b4abcae25419a8320ad2134c5fd03710996134833b04c9582eb058d3305e6344ab05c2f905d6359aaebc66b2bad582633596078936575aaf1c59111530e443c248a78d36090a3fbc6d306b619a43b088a7115220143fb95e2ac0b4a9c3be52cb8d364b2ab01c7fb0479580631081d2abff158c42d55fd89aa0422afdc0b920ad57e61b0932eabef01dc9c055f58d2e57ce1bf858d0efd57c62ca9134abdf17e40da556d848655b424955ed8ad21d92af5c6c509ad4da60679368abcb579412155e9a34648dcaf3c5f9036557963ec87feabc70664106832b053157863fd8242abbf06cc2fe85f90ee957762bf877c90db15a443655db888e117aaecc6f30ee1575e1b986952bab162445755d38cba1dd2ae8c1cb27e1573e1b995cd8b0a1df2ae5c3730ef9226617b8898ab3b1624ace52538c52494aae4c4b30d6d494e16081bd05ea4784ad29252ab8f0d6436b8762ab4715bc1b38591071a4cbc3c286772b4557162c5837f2b39570e17b8398ab831a5c3bf55bf84fe0ae2adec54b090156ee9718762ab734b543b255b78d2a22baadac551090156ce1b395b18ade1dc222dc44708b556be09084f4ab5b0ddc2c3812f02f256ae16595a990161f52ad3c5fb07c5569630e81d2ab47186483855a189a20422acfc1dd23ad567634a877eab37162c06c8178ab3308a4acbc5f9036d565631486baab27223435c5591899a1432ac7c1bd059156362238492ab171a5c45755638b7e558aac4c4b3113d561e36886d31a59203612287fd101922be457877ea6434d94249432d8c324c8211fc27d037a0cb43fe823eab0b0dfc3be9583a56205daac0c61f07ed2136426848eaaff1dfc4268492aafb1334278557b867608aaabcc5670da21d8aabbc53508bd55d62c49570aae719b45da52f9a5f21d8aab8c3790ef955be30b81d2aadb2004427556b8c3e52d240dc81b115555a62fe81b2aacf113c2ad55658bea1c14ab1c5cd0d0555862f981b2aabf01f41fc555d8f761f5aa53c389294e09aaaadc05d081a183c048883707d94c5e26f803d262e0f2aaacc5f32aaf01140da54d7885e535aaaad51505222162aa9c1010051554630781c4a9331c24381827f2931553e07f8286a0cf01dc833554d82f6221e03a8887029d54b6a968090aa971ff4196554980f252c2aa3c03328be509a9e1c02f29264f0c968500f89c6403a82dc07720b555163048743274d550e017841929ed550640e839c912b17c444a55278bfe549aa9fc7ad011d54f63618286aa7717fc02994eeaa73021c96e92c8aa6f17fc02983e6aa6b195c10255338202135aa98c5cd0b7a1c22a97c24f04e554b60038092aa57013c1599502aa530ab40db552780a60f92a92d30f0791548e231855aa10b42140d35521849e5132a8fc2391011075621281d4a8cb01d4a32551d8be210c40ea548580a252120eac04d03a954262f89508aa370aac0db551585225452a8cc07d267d545e2f583c8aa171854a8555158bd2069aa89c4310c85544609082b8aa1f112432d485990b20c02842d08502255436306805d01de08e404793c70389542e21582be83af542c0eb85bb036e06d414e8215049a0d341699380aa17086c15481b0aa13109c1f15507807a0a3c0d3550580ce0b14a4d55038bfa06daa80c36325e153fe09092c2a9fb04fc08454f1808a01c4a7854fb8be606d2a7cc8350f2e069aa7bc4df079553d642c8304a9e717ac0d2931d079553c630b85f329df4b2404381b725ba06d2a76c5ff036d53ae21b8642a9d3) (ReplayFast.packedGroup 6 0x118c9e2932ea5a34abc7aa4795ab8a1e549524f558b1a3d527c7c561095e16827aec57f094a56da7aac37f0ef93d261a983969e771be427a4f3784fe050c1848ef708ea3c8e12e80cc9e3f0bc41cf4f1982ee557407b4f0f813e00d49954f0b8b021d4c2d087c710ce1a3c95a8461019e05da782c7950ef93bfe29f85491df71be4ad74ef782860e2c1734ef18de61dba775c3552af13b9e34090749dcb1c54a2a44758726533a234c46908ea156a771c0330bbe181c04888a50f4e1e9499693b30796144cb264edf8b164d9c0b94edd8062178445240ff81fe54f2404c05d10113b2e2ef943f0e7a5352761c42d1cc13afe02894de9d77176ca5b4eb7886a4e7275ad49128665412753c0710c4254ea750cfaf213e07948454e9ba0f6422c0ee8fae9d2f193c749c61b0d413a362fa94289cfb153c19e87849c0305b40b480df1c0139de14b81a69cdf00349af4e059f363ccc10f85f9066a0d0c70282b9036539ae1e784429cc74f040e24e45858a071a71ec6f10ee138d603a814e9c2b17ac70a4e318bd600fc7184e15807e3852718d00f052e53e2710c03f0bd6069270ec01d27a138561e4931d0349384628687349c1b17aca834e098bbe0f225ffc4252c8d27a69a3876481d303a479949b39de2078478c42278096089a074cf9b136603a42f683ff0c265a143208a8b0e8e57bc02789e881d3383407485ed0c2e19045ff96850e8e3824af7821f001a58d2706c61727b6094400e966903a503a62f686170c8203a4af7821f001a06cc964830b0e8e58d2074c5ed0c2e19040748bff2d0a383403f84fb0e3e4d22706c5590a9e151c2aa8e0d03ce398c2468ee49c1b39bc2468f3a9c133bac0f396851e91381602795ee9b67014caf749e987fe0cd41a18a8b0572087cab049b39f360ffc0b58169136627a40cb85f92bde087c0279631001a00ac02981b3051238446d98e211c56382471a85df082e53dc26f873d10621f149b794811c1a0b6c9bd814e9b6736cc70281591d9538160f281591d6d36ce6d98ea71f1e3d742f38e049b6707942118e931e1e36cc77d4e119f3627a44d995ef001a51226d9cdb3287d3816aa18db3a67652024f4c9e917ff0ffc71c49e987fe279c5ff8db300fe3db403b8e45091a27a471e4db393660ffca2489e688e7089423980c897ff0ffc4d989e703d615642a785470aaa5124a4f807f00ee09447728e45091a38f24d9c3ff1b66269e4d989a717fd26ce70e89b31c5536ce1ff89b5032e57bc10f804f001a4f6ca978db31c42381470e8e091c6238ac2ef8743082e4c5c27e848d268a38926d9cf9303da3d424dac9b51c5638540f18e1c951736cc7088e1503b638724f3ca8b13ce38aa722ce7d03d6398a4f4c61d04a251124dac9b513d136ce6d981e703c23b726d9cef703ba3b7a5ffcf4303d63b7a4d3c1ed134d2a2e5458f0503ba3b9a545c1e503d63b724f4cf4303ca3bda4f3ce1503be38424dac1ed03c23c124d9c1e903da38424d3ce2b03ce3b9a3e7c6172ccd089e2fc822703690ffe0ab815d0f9e0ffa46dc613289d1f3e968816302d6153c2aa816d0f9e2a2c21b8435085e14344d9819100e200a44da88db0aaa151c27981631d1a3b0c26f8ebb066a0d0c4d349b58aaa151c2798163066a0d0c7508f5509be3c8c4d3d683136a0ad414789a691b715542a384f302da05ac0388191005205a427f89e911b625644f3859d2746034c73b49e79d2e137c78f49b5ad064e8c03149b38a9e15542868163067a0d0c1738db313ce0b140ed89b509fe025c4d949b58ab2153c2a385551e465a0c77249b382d605b44d989b50051279e2aa854709e605ac0b68e931dfe279c77d4a8b82c64b443e785ed29b2026c03680731516399c77f9487091a3c2a545cdb30a9e1554286816306860cf41738347058a076c72282611e4639ac27f8bff151539162f69683290e3b8c731848d1dd536ce75b81db1d765a0c75a47cf9b6653643e78ef69b673a6c75f816b0a9e151c2aa816d086a10bc2798f370a1a3cec4f3c4df09fe27a44f3809700511f3e75f806703163a6c2a78555013601b40398e6f0a1a3cec27f860f1b66590ca2e8f3f1c8a10243e74db39d36151c2aa84f31e6e137c2018db2a5a30264770c6132ccd0ffe0b18ee1008a0ffc7488f299e863b9c0ed8f049d233a440f481e31db93a4676f81df1ded0ffe02280471e523a4475f8e9b001a3ccc2ce8f490c0a011c79b802b25a2105c41593b30f92524479d83ff09f64d1412782c109fa39bcb2cc06128cd3a460068045010607a475a8e911c42177c3a18417262e13f427f93451dc53ca619a8343056a3a9c7a18ee7051e3d7475385470aaa13cc26f8b429dc3058c0b583350a8e0d0c2aa816d1dc23a9c7a18f292d060ad477381db051e3c140c880712cb200a47ae84f309be269a770cee11e65596e21c809a9dc3058c0b5816d2d063b840f481df1dee064403896592cba00a2770c55902d6153c2a3855502da3ad47488edf03c63b740c880712cb200a42798ee1076e58b426f965b1dc95a163a59472ad070114af7565f82d605b4b2f568182d605b42e785d1005159fe30c86a4abdf087caf7567d8a3a2b9aa94c5fd2a5142162f48297210959ee2f98642acf30d1c19a816d018a0324025822aacef05ac0b6819100fe00a2b3ac25701c903a612780e8ace7)))) (q (q (ReplayFast.packedGroup 6 0x8aa44bc7830eae2eaca568275187a22b43d093871962225c33489f3246d30f690983552a4227cc91b866919ae0bf461e49f388021a2498485d90bf20f442f689f2a95b09fcb368363295a0d32b6bc6192cda0d5420092132dae5b5445687a1270e343417e8c46adaf0d8c15b82b9035a05742eb93b92c915b56a9086cb10ea1d843b186630aba4b7c2eb81ad0bde27cab69c0d118455ab609096aca45b262414f8bb104ee48b2a7cc1d9270201dc23a522d8e321c540e98b5b16622bfc0de82f1239d26265d889892d210d1e1a08333068e53926f1c4a901ed372e21f8dcb0881276e1a08333056d262e06d802893132ec45a3829f13b610049168451131626242ec83d12daa53e46f196d32dad5b561e885d908a21004b6a4989a45a1a7434f868f13b61a144c487230d7e378cb6bc279198348dc909866919820bcc66b4de39bee35e4179925f2a3e1b446f156d38bf217b4b694bdd81a62f72b6ac5fd0bde5b4e13c89f293131a144c4498b97622d1c14f898aada30a0cb67c2b705725b0e02781b4a9f33cdc0c3498b8d3a276c4c586850bea17b43a749f3a346484c90f923528aa00fc0f494f893171c3c34e869f0d1e276c4c4863d0dee1d3a4c4c3550eae26240b4859913e224a42eb898b25be19a4254855d258127c64f889f30bad262670e96c30bae00844ad89f1131203840698669219148b634789db06aa1a2426396cf0952227c666866904f248b2b67cdd5112e3352b66c6cb0df21d8cb65c567172d5b0e4ae858b2d85276e4ed9690ad931d94b63d55d11595b169ad826aad870d54ad7895cad1b0a040145501ab26208a4edc9db03f20d8c1c895010b82170c33f81ad045608c412b80c1017e061c2cc817d297e59e62cc814102f9540634e869f07221d5cb36892d2d81276e34e83912a02095c4ed8683043e17d415d81872b131664ac449db8d1e276c0fc83632d1a5b0c0d685ef046259e415d56c38d3a1a7c1c887572cda5b02b46d50104ae131cb468186ad830d8c96b92f30506175a4edc35513b55a361c8859902fa1f94b4655018d3a1a7c34781f906c60e443ab95010d0617d40d682bb045259e60c38049072216649ec958982a205f2a80c1f906c60d54a80822b2cf2063c0d692d70506175c4edc9f32b12276ab5fc571079e54bc27856bd837a422aaf2d38f06f65792b1ac7292c691e7e3cf8824ad77098cb538266853f2ec414f8b46840b11242258204ad7307fc13556b787221d5c394872329c95ad60268442ad5b5ab45d654e5a5e653941a656b381a63c62b58c37106da3002b57c04b29f55ab67758b969d430394b498ea0ad430dbcb5056ab80f210fab54c07728915a9e03b92c8ad4b07bc11856a3837a0c246ad56a186da339ab4fc15908e95a76141834cad3703440bb5699825e05c2b4bcd0d01a23092b4ac5bf0b761cd2b23c3632c8d5a4e06a80d317d15a460668186ad1f07ec071568d82ae1102b45c04d07cd5a2636285d6ad0f131c918567780da11d214fc29f16d9525e0de91da9f0b110c21c8d6d80e64d22349c07127010a7e174840106aa1a4c32e8317053e0e7c40f92bd0ec21d942b3827902be058c0ac91051fc6458c01781150f861f1442b88310a4614ac9fe84ff0e7a487c914889524690a7e32e835505d20e7c40f8823257a22343b087650d9615a42b3966d0cba0a7c13b830902be2eac7c28d6c9baf525c066429f8eae0e4496b829f17563e146408dd709525652349c3170d25372e1e884c68d27372c13c8693246d59a605582048d2709e4174839f1046223440f92bd06aa10040b1815902be3f8c8b19105005e03ec5d58669187a335c3149579095248d408992310d721f04215869327665244914565d81a6162c0bb4dcb86aa0ba41cf881f257a372cb2e5667acfe0332b2ec75704ee061c1c980cd2cba52b630c94ac9adb375c6408d6d19fe55be31481bd246a55bc8ed54ad83fa1a926e5c757072207e4b2e8bab1b9659b4a5682a1053e2eb4abc8f85aa262e5a6e5d5210eae375c64084c7095255e43148f851b964a44a56815f054213dc1ea9684acbb0d8c79996478456590614e834cac7b1a7c2eb56358e46175ab18c68f0d7157b605c849d2bb5571e0fe950eab830db497155b78b0e05daad7c0d32571562e34e950eab0b1a3c066489786aa21b444b88ad064e55763d0839caaa30e2c1a6554583fa196aa66c04b2999550e097953b8b0e05d295fc66709664afca90552f8aa211eaa90c6672bd9547e1e79517824213daa89c3cf09ed1c761a08230845b08b411881f904ed1c4e389871d0bad541e1be958a8f8f1d4c3e3532b8aea4caa771c4051dc53b2e2118eca9d6b183c75a4f8b8c123e2aa7bc05d2c7953ce2069640a787105c9e14e6588263992416c41710593aee1be95c09cef181475d45e98bd239da965c58925951fde17d87f6a9cf1634ac254df83c65512242c423090953562f89512a99f0174a8f54b7807e53ca0fbc03d29ed031e02680c6831b06340fb54a586f25732778c3651de1517603b95209d8701cc7615455807e545aa27c06b2aa150ce036930ca853159cae348958c2a22529fec419287d403e01e900ea7a317cc0db42a78c2e512a07fc2a701fd3afe2fd8ebea78b0edcb3b53c180a6539a31cc4350c710ff603f83fca6f7014c9fe5345a94a44d2995c75508da) (q (ReplayFast.packedGroup 6 0x87410a902b069a03ac1408e3521295d060de8d7eae7f339c6838d1117d25cf62c3837f294a04bcb874d7f9af230046bf973b86f64ac262dcc47193a316c5e68ca306ea4ac2b9cc3632e6e0d3410a82b7258e273c0f181e1200d5cde71d81e11e295cd60bf9726ae6712a4b98c1e101ed5cbe10a972d85460d32963d1e51fa2079c8cc4e059c0a4b1cb74572ba3ca466415d81e90e8e47f2b94d6f70e255c9e14f8b6cadcf01041144df381a25a6c34b96e70fad20360688377101a37ec6f997258fae1ff434c82449be75b6438b8df2ab1f0394846480d86ee0bd4ad68df30b2a1e14347880d2b1d52b61b1834d295a04749e957238a9e0d32b84c0e521295c1e03891baadf701c49644dd79bae3fb2b79c4010c690a7e1ca829ea5631a5cb4d92b12be55aee26e9244aba70e3c96b4e058d36381296ecfc703be401a702c0d50489201e4038d7c993f0d543b1429f993e0a7cb7983531631327eb5d9709193e1bcc18b83650eaa0a7cb7d827f25ba0adc2a395d31c095bee1b98b5b15fe2eac78f881d255e5672b5dd709193e1bcc18b8365053e09dcb5d827f2dee0adc0c7892d2df55aee5ad8aff16620bc40de8bab239e1a5cad2920e993f327c14f83092e0d327eb36970906ca3b9c3aa96bb25ba327c5d584c709524942b6ad03701d6429ab5dc29f2e125c1cb6a8373073e207495a92af04fe0d943aa8b312d365734b9186eb0dfa5aec571572384fe0d943aa82b7035a2b8c5d08ef707165aec9cd80770b8e021ab83cc9f06e65c1c1cf572186420e5ab8fc6f92e3b048415d471d86c61c7415a571981d63fb26ebc69323c90a7e14f8dd72e122ec41b286f3062e3bc43b8853f0aea22a4b8c971ba8f21d3ab8cc6f306ca1dc429f88a90d3a3bc433e97189baf2ec4b84829f1de2375c0c3564585760ae42fc83392c8a1a1ab8cc92d12523b92b89cbe90d32308ab75c5950e6932862548ca09ba312cc6e8558980ea01b40b24ca1acba034c9724657a15a57dc8f2429f853e5c4c6508657175e2ec4184827f06ca061c12cc38902d2050c77b834d04b211d232bcca1053e5c4cb848bb104fe0d940c3838d02d203341a686572cfd56162c392b8aadf5bac6234ca1853e5624650956f06ca0ba45d58bad16322bfc1cf8823104222343cd9584ad834b7c838556f853e5c4cab7958919422ec40c3839106ca05a4066859925ae1a7c34e82a105061dbc39a867d028a58b4b6055858c520ba425495950cba19ac5c585750eea1b2c3a24ca19bfa35f46fd8df919420db43148f1f103a208c25492b5111a597435c9585184d562664f829f2ade2ebc5d8839106ca061c066869f2e324e6cac4873505061bac15c571984ae484ab8bc6ff2a2555be13b8bab175a2d6c598956f15fd5c5619d8230ae271d5c3aa8dfcae130a7c5d756bb82d23bdc1c5834d0c4207f470e8086ad63207495a965caaeb24b4b0c4807994206f4687429f900e0a7c174835506e60e6c40e92af061255d45ad429f8eba0a2414f880706120c5c5d88aff16fa5aecb5880cf2d3d5c0e0a78164900f0d5440396f386e65c2279bc3712cb9201eb7988072dea2b8c79b8bb0adeb0d5496c56f386aa5bd43ae8289053e2ec45be84c906aa2d6c5d584b92e062bfa08ac823072d04463e1811500060442b58d6b106aa2d6c5be8ae301a65bcab88cf552e1f4ac40ba570d8a821544241570b871e4e6ab84c39d2e0f207495796fcade72bfc25196f2addb048414096ecad77022c25180f70f76208cb5d839eae0b055c23a570381160db417896f31fce033cb80c15708ea061ab7fc1952d195beeb7d8186a6d357cc9b4966eadfb16243be55bd8a7e56f2b7ad2ab1755201e59888072de95bee0b4838b0e265be63ad81fd06995bde1b181ad0dee0adab7ac36f06aa0e7440e92af2dd22ec2b4dc58d2d355bce178808b072e1e7e3cf80f6ade30d5491654bf828252fab77c06d01355ba634d877aadcf1ff412256d3add22cc2b50d6d31a15580e0ae82baa95b0d8c1a682b503564f4a4f9c1ad0dee0aea403c807295a1cacb0189f306aa0e74598881d256a5ba2b01c27f1dee050c0dd8475019e2cc4b018b18a95b201c0c3836304fe52b2972d2e50fad201eb738b5b16625a841aa839d103a201c57f56ed82765682b6bc397256e05d2403c8070ff606f417896d6add72f34b6c8c94add32b8cb6c8ba0adcf035459856e586f605dab71c16b05024b5a166c2cd0596070c45856e1847a0cac166498b81ba262ab6fc1ab023a0aea4c4d1f922fe0b14928481b90da206c4c456dda12e57dc8e756db853e2db2b6cc0d106f656daaf6cef7028657b2a56c38d0eae05a477b8143069a11d40fd807701c5327eb6c94ad193d5b6617e82f11af55b5eac7832b04795b5657f96bb85fa2eb2b56c6cb0ec55a461e7961cac070dbc9c381f12c062072af6c47500ee021aaa0c70305714c9e9938670a95b0bcc62d522da56a5502660c2bb19634f0427b4c3da56e05da4c4c5690cda57b244bc1f92d750a7e14f8b471762262491688972d2127ce1b7837117d1225e1aa88972d420e7440f92bd1756548461e827513e6330261ec7570f061e045d582772cda0d8c97983552d420e7440f92bd187a0d340fe96d70d7e5ab415c4c3da4260d542008c3d24761d046bd82f1193d30f6141834106c61864b6a82a50c9e) (ReplayFast.packedGroup 6 0x1b49ea575d914606d2badc5f90d095d3eba79726a8831bdc3894b978eb651025c5c2b902422e5a3b0c35b2e1e1b2c5d68929176224b457182a325a20734450886d2af21d845c58b970cba1c0437685d70402543ab66c35b2d9a22849688bb0abab1a5425495d4aeb313342b883cf09e14b9606984a925ca5d2ababd2b52e955d561c1835d07555d4e5d89751a59a2eaaba7c35d2e1e0e0c1d5574daa6a01ec130574b86ee5972b4ec7592d3954d613382610c3a4b229f6c3652bb14e462b89390a0574fb458c40ab815654d2808d02b202203ac0779030ae9315d483a86751f81192635f86490e055d1e26a855aae8b4a9cba1c35307395d0615a85fd0571554613f95509af357946bc573f83e25792b9cc2b7069a065c0f7820c8ecf15a43338766ad9f0adc2fc96ceae6b22e43bf4205840a0d32b99c08301ed5cc668592cd17d15cbe1b9839cadd30df4b74572b8b2e05f2b94c2b705720474a7d874eae1f5c3cb9348a786fa035445357238ae211eab8cc597029a05f2b88c61f0e615c3e0bf8fcf16622b8c0f880d11756579634c95e4ae13188439856cb8ece1be4b65478d8f1a02427e7c29f16313f2e0f491d698530dec1be8c289f7f3f2c7df81e91f9d03ce3eb87bb01e62bfc0de908d03ce41e2b73c53f09e556962a9854509e5549622c9524ab3f166496f557f893a467e06a80f499ff33fc8cf959f1fb533fe67f81e503d64632abdc5892afd494e1bb8f1890f7221443d523380da01c4130520f828e57427e0c755019a166430c96c0853f0a7cb934e69aaf60eaa6bbcfe323b607748d14cff9f82077c7e4429f86260a7a678c3e72a6e01341144c238b92173c350429f86c60a7c609c38319e127be1b181ab2dcd256e30e86a2853f05fc57f829f2db635dc1b1838707563b9c4ad95a528e633fc6118c1313de309267fd6db070e0a7c1b18ee7075635dc4ad95a528e633fc0688bab175a18a407284c7095242fa67fcd0b1a1a33fc4f7c62909660394b4984c7217d256e14f96db1aee0d8c1c383ab13de256c4ae8be918465c4c907947324a630924f7c2c12c020a7c6bb89ef28e648cc06881bd2e1239a46fb5709837a2eb417a862923c148ce1b18ee71a16343467f82f50c5212cc263924c9aef0d8c37e867d0edd27be14f871724660654907899b13de03440de812f1aed5696919819504fe26e4907523386c61bcc778821f056d483e1b186f31de219f433b821f056e0a0c3a78fdf8c26175a702c1d32b4a1a4c30b8fdf241e07b491942a38b1a0dfc4d381272e210a7e151829f07060e3c0c343a380e24e3214fc29f16da0a8c1d18e04adb72eac5d88b312e762b8a702c2a307025c240dd96db03a657dc349861707020e14b498e0515fd5c26151838116b65b6c57f91db037a2cc2b6dc3a505455b562ca88a8ad47095cb4f556fae1e57ca151c2a32e4d378e0698de2a93f15542a7850c85470c4c1b182a319e309b41d54c678cfe03124d3c27f05cd0a8e4d3949f053e55bc67889a70546319cb5191da98cf0a7cab78c66acef01bcb3b556f8626269aa31d6d51fc5269e4d39726a0233ebc80880f121394b7670d8f1d03da3caa815cfaf1f4e03b47ec4fb18e060ada702cfaf2dba07b484f4d899e3a3bcc0f08e1a934f0a8c1b183aa85470a8ca4f82a30612269a5e6d2dd1fa1269e1518baf053e0a244d383a919e2356c1ba81bd02c63f440458d891c0a5b6a4d3c2a3053e0ea463342a3ae4e0a8c0c89463179a5cd43108087003a01dc03889a69cb73eac7d881e91f69269e13f8363134e396c32081ad0bde0ada72dc9a704fe0d8cab787472df20adc10e8c479cb63a224d3c27f06c6269cb7c956f188e40ac1a696a12d2e0854314900724ae079c8e3556f84fe5ca24d3c9a7043a40ac72dce3901d6396aa56cf531f2a07a47774c479ea63e540f68e3a979b09fc0dd8363188e3274a568707179a0decb9d8ca30eae1cacab787d70ffa091411e868f03de5c8c89a54ad837652b465180cd2dc34d6c82d8474a95b0df47025463ac020a8a87cd69320573edc86381ed21590a8e1518aff205643e2989d719207d43e613f82e706c6051c09e814b02ae054415c82b50d7e06b40d5821521f21d5ca3989b5069943e639785c928c652b4b9c8f52a05709fcb7b82e706c6055c0a882b9056a1d1c0c789b52df224b43894e35837a4792151caff05465cd45ad8e35166139a617a958e9c6b06f48f282f52d2e5c226bfc6130e6135de1bb81710fae1f543fe880b2dc135b66bf8ce68a4b135c2ad42a3ae6a2bfc15187170a4a342c6738d0717d20ddc097858702ea1f5c3dd80e52d2612a485697312129149638b87571aee38d48a88f130eae0d8c292902b02c9149638a871702ba149427f8d6d23e938d6789836302ae3f4471a92c69aef1c5c0de8d79180235dc06896d90fae1eec072973321590a8e15184fd1cd243e45984f0f89c23c3a87cc3632e82454478a8f130a4a0574815d72f258d14967898f150e760d8c14490f92e5603ec10e821520560d3401a82a52406138408993130a4939a60ab8e692e822cc2734cfd1258e087481580eb2e110a8e734973f2e8247947899743258e5ce41518164ae873c4c78a836302ba5cac10a834d05060a9439c86130e9d39a60ab97429ccf39a4733834cae870d8cb9f97411fa23c549638f131c6b))) (q (ReplayFast.packedGroup 6 0x33740de8bf501a25804ac7480d81e6497c402c08905da0bd40bf8cdd17ea352c1ba81bd01a2352461387171a8a5c94b6c40f395fe2d6c04480f32ad2342c402880c9a330e5c9708298901b022411e8d191851201661482ed100a343c66c48058d960e0c1d58c2905da09f404483592ef2203458c8ae303320ddcb2e8299100a1f5268ccb191a1f06648d64d0b95fe201c5ad96011c6a2cc2614c089168d201e04490f916b503ce0798187100e2bfc044823d071e07e40b492131ea60d34361953d0022540c8d68d0b18524792685c4fb049e339e1288c5ba49642b4246925c9853077c92b8747180317bc382480d871e0a8c2cc80cd2a7a040c12b817c900f2bfc0799601011208f45988e3516b508fe909823d847a346417b8d5a847b0bb41788d24846f06f4176827d212e3c5c8e78e05046e2052079cc1302fe55d40798aff03de08f4b00823f100e343a11fc1ef166208fc60080d11af108fe0f780e5037a0dd43a8880d06b20bb477a908d047e0344b89480d837a02245fa80d1212908f66f98d6d166230a40de8ae30ea2059c0688c27047a0d6413e954a81e755d41d58dfd01e608c457f85f50cba0224074880d0eae5804979834d0d8603fca9e810702061c2c00f80270022006406f93452d26059429f809b09e64204bb8964304f642a485f81e3212120360448d6d101a4e0459881bd2b5a034461382ed1df242341a680df003e54f2613c0891a9e5cec6a4480d9ada022400c953d069a203473381bd00da57dc963480d99ba0bb47a940f395fe37f462d960101620224b1e8ce727ce03ca403c0891a9a35f44038c271bf209f440640f3ac0203cc5ad81bd258d03ce62d96010eae02c4044815d0082026c685834d2a7a041c00f80c52ee21a345ad87172d2603ccb694d0b8aaa597c9eb93e92ee21c2a673cce717d24b9468556458dea175ab1ec757003254f4a1a85550a9e2a2c748878502ae01cc35f86190a1a1cd43a38f2898b7316c6b68b312c7a06f4afb93e700da4b1ab1ec0891ada2cc40de8e67270256b4068908d21f30bb45a34e679ada022400c953d1cce1a4c0e98e018c2e43e26fec089043a540c0298045043e003c008800d2702037ca9e8dfd1c021d5c1a685470ab2120a700cc5b011235b47008e67837a56b40688e66ab5b2fd417691e49c0333741768f53188e0d326fed3811bfa1d5c1a684c71c0137f6ad68c5a9be7343c6fe837d1be556b66b68b31037a5a4c7335575870e0e14b6d4df39a1e201c6fe8c271be637e2a3ec22f04564e2e0259502a103057484084f2a073008400980c4a0630eec1da84f092bb1bcc2ba895c8dc315d426346dda5a220722d5c6e10b561b726ead0391fce03ac8544d7b86e65672612c69d2c790226b938313011126e6263827b019225f6815903092f74f5403c806d087925761b296cf0ee90a7e15c804f056d09ee254849d1ba90226b87838301120d943aa829f2ef20eac13d827f28fa57e43b886fd12ba09344d381512d6e0054bb0495d8cba03a473e897b12fa1a74b1a427bae1e0e0c04483652ef20eac432817f053e5c0c0ca827b06820a0c4ae89b90ee25a0c29f8575226a591481584c728f204749c5874f0886370c9478c251af526e6571970f0112257437986fd137256b434f9574ab5b5c3c1c191352ed6165413580cf16b65e04ad68ba09373173c2e296eb26892576b87808906ca0a7c778876f2bf241d437e853f205644d434e869f25a627c44ae92e513715c0eb87838301120d94bbc83ab0eaa51f43b8829f01121d541b2970f07065de41d5947d2bf25e140bf86f30dd61bf4bc592f3069a09341258249226a165439a978d0022003408e9702af1b187cbc2976102a2045c0408b8aaf1719740748e7d12f625f4969547d870614fc2a3947d22695e26011801501855e1e2c6837f02e95d460bf975115c55ae61b286ff0ae61dd2612d6b918495e160ae9728af070104a6c566f86fe59babc0caff16b60bd45d6568382ba5a0c15d577f87b6048c9a6574f8ae2120c2a884f89b8712a46e15729aec2011415a56cd88025152b5cd2e51bed55e62e386409f9f01ec1354089975e0224b934b8b8b921864b5c8028811305fc044476183c63f42151c1690eae51f40664089830e5c3cba78089060e0d741c4827f15c65b345d682a30eae1cac7e78bab0cd22bfc5d0862901d2161c06984a90d76093444489a7256a049c0b942a3853e2eb4b87838904fe2ec458c82a325a20d6c12888a10ec255e45c556cd84fe0a7cb948719053e5b3458c577d891242b2bbdc4b920015ce61f78440ad970db41cb4089ae4e5decb87835d06260e0c0bf8089175e3f3c5ad8bab0cd22eb457f82f50c52496c92b85ed28e5202ea3982cd8be617bc15d4089975e5d4c3ab87171f9e2d6c571835b2e1e08d41bb974b0fa61f543fa92bd10162eac5d0866915fe04bc074808901165b2c1669738ad971b2cb6542cd84f60b32bbdd72702fe2b8c5ad974b0fae1eec6f18baaaef305fcba9d75315c55dde1aa92aaae9f5c9c189974ea4a7162c06984a924a55dd62e685c50e695dce2669771879e4d326e1c4a31b855dbe2fa8684aedb06bc15d576b91521654bb4c6210e695d9e06994e6aecb064c0c88262858f56a41635583abe60dfc2c69582aec7099c131807727a958860709620aec30ad4ba081b4aebf) (q (ReplayFast.packedGroup 6 0x372caf3870d26f6370c264847f12f91b862f7913315c61b843b64bab836651cc67f4b5ba056409c7d381e520652b8e323946128e51fce5b68729019a0e34165818d0fe626e419881432bda3bdc12e8474937305a43ab92f32e911fce13c89b8859705fc5b68387031a0d840448aff2f1a0b2c1d5816306320b4467f8bad23461fcc66a8bdd0c525aa484f47f395fe066461442d186c251cc2f785ed0edd0b2e1d48b1915fe05fc1688b6d04e630a40cc8089031a0d84bc6838705961e1412b8ae316b60bb43f942cb96da16541688aff02fe2b8c5d08b5b06ee0bb413e82ca85a32db41c3818d06c20b443fbc30d07550b461d48b1916da09cc044838705a21e1412b8b4716da1c64044818d06c22bfcbc6817f03322b8c05087f381a641f2168cb6d0e3202240c6836115fe5e3429f95f90ee217d4a398bab168e2eb405081990c5246a2081c103175d06360c68187031a09e40448aff05a237e466c95e91a990b4658c8aff01122db41c980cd02d2063413c87570fee0b4401b969f02c60c6c3a5906719ad0b460c6808906d22bfc5b68393019a05a413c871905a230a43f992131bee36823fbcaff01122db41c980cd02d2063413c87570fee00dcb00969f02c60c6c3a58cd7815633fcbce8cd68fef2bfc3fb8b6c99af0da49f14baf8d8e0a1a326c27d046f0ddc165418d98522ebc57f818d06322eacbc8823719ae1b4c314923b0c9a48d211bc319046d5e7600881b085a31d5c16882db069a096c23a579b8ae613c2bccc82729492ec637c951096db2ec40448b6d168d5d461c1826d2b595036a0681c896db2eacba8949b16d95e5e0f291daaf2b077c7fe413786f204dab4dc37d2d355e4e9b293e8af230ea40c6578f993a066466a55e9833257a43348bae9a7b1b4469e423795fe2eb411b8baeaf1b55a4af3876eacd3194cb34578b831a2bfabc0c361061f0e04187577986c238f2ba9c23923b537de6a482f91bed5cc61a8829aae4f0d441ce572586aa1d929ddc61f277507c60f883570f1d5c663e988030535589e95e95209dcf0d9c77342c984fa0db4b65962705915c4e1b386e30ee15886010801b2c415c3e95b96ca93eb4bcc1b389f4ae070d9c1a656fd815a58f2b75c4c92461217e175885eac7b15c4241963d09015b762fd8708adb708a432796a58bf21a0aa4cc5fb2931065e0cb96a4ada7008400d80dead9f02b422756838cee19f4b1a4fc187261d5c0b492f31f824cbab2fc01f0032038ab1ec3cf09913f0633b8fc0ac534fd427a4de78daa379aafbc5f5090557ce36484d5050d56b618c83aaa8fb0d9c340947d25d556ae7f1903701e248c2a50d4a10e9d56a62648dc32461563e2e585d10d4155d62e98027050d552e00f80110189353e95a92af1a9d4da61a89368826f16143bf4133826e001409955438aea05a42cb84cd0e5a156c2249372a9db1bc49754d1984fa0bac68c549b86a24aaa187c30f075538f62b98e3ca7d3111c24e8492a7cf010406253818c12526a9b4c373269f0be41cd5081a56a4abcb3795f3019e42023dec7bd073d342e95a8d0aa5cb399c77248b1881a183c45850f988d213c2733c5751ccd4206347826a9e9f033412b8f49828611d278dc65d0d961dd278bc6bf0e613bd632e95f89ccf19ec377876c9c6b18542eb4e058de21db2700c00d01c537f61c597189be715cc3844d79a56e2012685c81d1e91201e3638d0a841b095c13a40ab84b602aa0f7c5f5269d06360bf8baf031a00dc1c080891be609b41d381ef041a1fde6148bab0e321fce3fb8bac841b335465c87191af2201c66b41ef806e02245718c2906b22eac58c8bb10cd206642c6837f0fe6083c10681ef1bfa539c07480cf01da22bc347945304d537f67ce95e71ddd1fce96887f29be700dc1c083ab06be02245a38bab1632066433495e89baf07ac9054d7d808a06da6bcccb905f6335a598c37f2cb906360bf803716622eac571973b17621c640c68bac848b0784120c245064e0902403c6d30c52497c92b864d8bde51ca11fc04b036d08de3fb8baa831b4e3c25486990fae223497440f383ce420a050cb4705f62eb201bcaff175e2d6c3a880f30112201c1b48207047a08dc11a8337066a0d3c1978331047e50d4111821b185209f45b68bab06da0e6c40e881f257a54847a7903f24b646b440a8037014202f432687b5031935b626491c090bf58a442f46578dea1b94612423f8112201c11f4375808a059211bc0f30112201c1b4823d066e0cd41a7832f06622d1c5988b5b16da0dd40de8397103a08dca1a8657207d356e37a874e8caf195c0758dd6900f03cc1d388072425353e1bf9368900b0ddcaa1423786ea3c6cb6e80cf046d03ce57f808901e608f40c38805242634445b68b5b06da3c7c40e92af2dfa2ec2688c38f0546033412b86c708ea343609d82869a0f0de4ace40f381e62eba613c6130e7103ce079880702fe2d6c614827d2ea6497c57186d306ee2eb438b8ba12e9604bcad5480596b62cc40de8805011208f48f2823d03a64e0430b85bb001a06dc8d68dd717d307ac92b480d80a653b2402cbaf16b620340bf8805184e1b4c13e8d112c022fa40de96932b1d2fa66868be90e2e0ddc68382cb825e161c16595a902e9344668881bd1bae479404181d32bee3802688d7311a21309e0bf8c269a1700441434c278112) (ReplayFast.packedGroup 6 0x3bd60a589a69b5f12dc2588da90a3a36ba692cef51a4a28fa9a3cfd903c24752989c5ef0be60ada984c5f107c949061a98b1ca4230dcc6f94c218ac2157c5c34c179842145c28e8c16984330742878c209beb37d428b851d1bc137d66fa850f1bd9475e1b296190ee914961408345050614928d4c73f114936766c3851f1b39046e140811aa31f17e4aab50ed850253f2864c51716e1430e1b8839ca1574d6c13250918ac615845c8508d8ac61584557507d85760ae41b181b4a0cf158c2af8b9ca0af17dc1ef503b8bee5a2a815c581268d3fa61a98355163d3f160398fc3808a026a7dfc7d102e93ece05c8adc987b0dc461e4fb1808a5bba7a7c2a92c81043e3ab827f021d3d0e7a18fb11e9e077c0f58fbe9f633d0c0f681e31f7d3d3e7e181e5231d3d0e7a18f4f03b6079c7df4f4fa3c207747f44f43a35246540f08fc49e0705ec0b24ef5896e12ac5204ea18bf61c0a74dce9b239e475c0f68fc89d373a6c7ed81e31fa53a6e0f281e12415396e0b182ba9c230a0408b81089c0b05142864cef80ea01dc4d3499186a60d544c84cdf99de201466f4e01a5e65a341a64df9a5aa0e7a550d62f156a147c5504df78b8e16ec3814de7831e06546f34df386aa5b1c64f4de78baa170c7d84dcb9dd60d549714dc38b020dc46a6c5a10fa205da69ecd3d1b2e146c6c64d458c1a503a69ec51f0a3a3612692c4b118dd344615c86bf1a075d04aa04cdd86a60d5452f479f8f3e0e7a66cc019001a049266ac6e52c89319e1b988272b9926e61c989b8983315cc702423d82d208f40be4bf5a782579c386847e97bb151c77a80e8975b06648d14bab833234925b6c2dd04992d6e2f6930895ff0d5495c49f58d3e1cd24f8c809278e12124cdc5fd0e09217e42f8de71a99217e3698d3c8fe70d5495f478186aa561216fd0c70e8642b206fd6d301be175a11ec34d02070b7c081421ba0ae03ac8644215a62642b20c6c36d10bd00de10d8037030d028603a9375029d00de57f80a116da033401b96e123b6063490981631aee3f8c1ff81e5246906360ed81e323460ffc91a403796da033430c839302d22bfc10d80a1011206343ab87170e3208f44be80370eba0d9c61489f5042a1e043a587228f03473c3f9919a806f2db457f80cd0c321c644be80890e2e028401b969f0e961c8c0c781630f021a7406e93492b5259246e58ee48f0359fc2de81b70e6f003c700472382c633fa10ac21517ba3b9210dc0a116da0e1c0c6835f07562bfc044821b02fe0c340ac81630e460ffc3c08736900f003c00680e08f0307e41af83870eae201c23082612a6a1e0430c84fb003200345d781b7069a16fc2aa8e10900f07e4b548263100e07e40c78f3325e20d342fc86c72aea4b4a403c04b27aa06dc00c80791b962ebc2648dc3069a3c0c7ec4737ac023a82391c0a116da0e1c0c6835f075605fc0b1830d04362bfc04487570e4607e4b10822b04521974bb180e9069a1b1caba8baf25a6007c0088c668e475804b4980e51d350ffe2f99472843702845b68387031a0d7cad642158b7a5be440381b681432db4050821519aa09da10ac3a9014103ce96f96890ab5028610a818d16da028410d821f01e609dc5ad818681e70224bc595f90ede15cc2fe8736814333640c38cd9031a2bfcbc58ee704da0284b0080f32d262eaa13dc1db238103ce0c6826d19b20392050cb6d042a06341af978b04da3364044872301ca09ec05085bd0c9e57e46f9876e81432db40c68cd904da0e1c57f835f2f16085477382d10e5203cc072827b0f021d5c1ff854725e602843b7892d2d0502865b6838715fe06341af978b0e52085466c826d1dce0b4407980e504f61e0404480a113350ffeafc83ff0cba03a4979499b96da1d5c5d696a12d2e18a48d491e11e86077497996c11fd221d42b9815d2482335c26f8d0301a2306213dcb6d0e521c8c773835f070e1d5c3c2853f0a9e57e49799693098e09ec33e86772d06430c4f886991335037e70e802301bd0ffeb6095f907fe2a2a079caff0112021c00b800d00e201dc0628d1101e65a5c17d8bf501a23372079ce5b03da03ca688cd112d425a5c314903b01d63fa2688d07d215607ac72d4cd9831a2db40bf827716b73d3c5ad4cd7a1da442c0ef90e2975b423483e81df215508565b6821504ee2eb466ac1872d4603325eec015036d2eb65b6821504ee063438c818716b7022401b83671a2108561d4818d06be2db41c380890eae5e2c5d68c2916b6087c10a81b72bf21dbc00885470dc60a1c1a64bab898e09ec5d58bdc96b7063457f978b04da05fc7738b5b19aa5a4c07284c704f647040f38fb299ab03945ee4b5b96da063457f978b02fe2eb413696011dce1c5c0728cd52d26131c13d8b5b00c533560c6978b1dce2f72614c67d0dde1dba5eed693098e09ec8544bad8e322db25d5d1c116b7076c84846e1887e1322165c98b2cfd0636165818715fe0b2c04486e1047a09e40c68b6d019a18644be8b5b0636484a5adcaff01121c5c5d5874b02c633fc38681b31cce2d6a5d5d1cf0fe6466cab081b1008a482c0f28fd292fb0e4c96496a72cf11fce0ef81dd24163f4ca6b874702ae0574903921122a643ec27f82971a891b86165818716da1cac1658aff04f202240c680cd0e321ca43f9969f05b2058c5d585bd2cfe03749a486e119fe))))) (q (q (q (ReplayFast.packedGroup 6 0xa5c0ae911084771d2c54f87470bb218f42f985ed0be228fc3348a57187606141368451006e08ec25a851b15521df4b418c7f075a100c0ae815714b2542c761935900560f3441a8797199e46b492f9111052e06a2667ccbf228642248cc9025239a43ac033818b052603ec7874cbf8352076c148920294b35e7c8fa81db249508ee3a5863d0e8e17642f985ed0be228fc54f862514ae30ec13684510e7608ec3be8a5909ba137c8e6925f2262079c605c15d2019296698585268efb28fc2f885f30e9646d492281db03ce47bc63f8ff4847700dc28780370af612ec2b185a110ce21ac95a888d0d721a3c11d8cf70d2e5b646dd80cd181508ee34780370ac6168443587bb10ce4abc2b884f12c2a1524058913501ea2e14594823b0ef9295e3348185162219a452c856308a212d428a851b14ae5e9cbd28ccf0e3e1c5c65f8cd32f5f0de4782c57f1e095e9627b811f2c2a37d404d4a5794aa5e9452b4a59806e2962bd6c57109e15e9e334808b1fea3f1c7f6900d2bcf00fc26e8291276d2aa655484191fa346d40f39244953f17c42f9863d0bb21d2c3a38a9f2bcd2aa67fa8fc71fda100c0ed8ffb1d063f4254fc6690cce06142658aa9153e5a0e8e0926b252e59e401f84dd276f4edc1e64a9f896a12ec54f5679a3824a5c1489250955300dc55455e78c7a579c0c284caac93010ca6c55e78c7a17b40c295e7252612ec25a8a0eabcf00dc50b51ffa4b647240ed91fea9eb47240f3925aa9730ff4734c71f09f5327626e94b898ff17c42f6863d2f0611fc0c284c8947f061451f4c3b86be39a251fc7470e9618f42f985ed0be25e9c63f83950e763274a7a86692bce158c61d84d90a365a0c61b817f0e2e2f1cb248a3f2e7612ec7858c4298771cec1ca94f50cd2579c61d835f1cd209b4b3c857109e2133457e851515ed59e663896791486311438b817f2c925cec5e54c3b986e30e428a85712afa30eaaf3c037148932763a3874b0c7a17cc2f685f12f4e31fc63a95e719394c7698e83ccabcf146c28a8c8d2f4a325a63fc18518fe15a4af38c75193a12ac28a8c9702fe1c5cb508bcf264a32a2af3cc7f0cce0e5439d94f5a53a496c8e49273052200fca7a951498ff56e46378c831902579c25a851518fe05fc38b96a117924c9464457ab89ba49cabd4d3cd0b555e9e3a385ed2b722c12a18c56d2862169abd2c5712af95e7e8df8403236956e61b0876eab5315ac961548dac561a0c3ad948caa8315fc2d08f5d9eba219a9a2c27f061254425fac3550cd256e4ba148278a5a5504ad4855f14264d145068bf5143e0dcc4138a1b0de24bac50283532f170e74b72c81d1ebb4abcae54827a68a28345fa8a1f06e6209c32e8f5d1431209e9a28a0d17ea157c50995a92d7228241a882f91432283450f8373104e56725fac55f142656a445e88c12a824b945fa8a1aa5cb306433a92e497eb4d145068bf52dab0e7c17e8a0297eb2fd41c985992f16157c509852d0a5e207499e85172f3e28525fad345141a28041b88bf50abe284cad495410aba166c26483cf2dca0d9c5029743103a4ad4bd28a15099a13c437d96d4af4b145c4028a1b0e32282ab72c55f142656a4aa0855d2e3e1dc4b6ad345141a28041b8855f142622f446095a90dd21bfc3788a0914360d4417c839b103a4ad49c78517140e285461296d4a68b157c50988bd118256a4aa0855d06c25de4b8f8a1b2dca287cafc87710dd24d142ca97a0adcb286497b88b90fb222dc3ce855f14265e9426695a92ef2286caa08a190aba0d84b8f8bf52f161d5445e88c10a5a14bc2cd84c90d2a123c24983cf2ee20fa406784f10dd205fc08f811914025b94a04938f024e281c28683830a9e539430986211716025c21f57a5ab52157c50997792f47286cbd0c51714292fd6aa0978b2b523b9c2af8a1310ca28245028a0317ea06648e0579f899a05149cd850d019e0fa4248579d8c2a0fdabc8c63b08715e2e2528a1898cf0d4417c8c66ae9319d4a87571f8cf61bec3ba534f86a24d3ab8bc0d926415b962af8a13099a5504252851f141e5dc408c95a92c3e15741e784f12a7a5b94444872b143e1a549748a02adcb4abcae296e18e56287ab69c0d92bc95a663d0839eac3f0484b8b4ee380be3b8a76ec1eb1db953ce01894f298530d9c614558b86ee5a62aa9c2012b1517a601d85e8851700ec1454f0b86fe3c2aa36c3ad28d927a62b189e882370f5c08d8028a9872e242878b86a0631be4818961f2986554c27b56c798da315cb9e8bc499d70dcc1b7836d19d55a8e1ad87629963048437c8cb12d2d5a862bf858117a55a5e18b971e83a306440e85693acfa2b7a876c11721d95a362fd83e6aadf0344b724df5802e00340614c17982e37d42c0837f2add4c9696893249f7f3efc2d0568b8c46175a81dc47920755a260f581dd23ed080e101865aad0759e4638850f18e559e628d85151915592663d851b192559162a8854309e959061b287749e0b3c142d0562f8afe572ab10c339065e0adaaf6c57f06e645828afd15f073d503e0c7940eabd30dcc3e355e78ac6158464355a98ac62872abac5631705558625884b716ed046e268811aaaa313440a755418ac22842a7ec1692aa15186a93821d08fd503e0c9822aa7c70d54b9750ed89aa43b23e6c7cd02614f1e594851f16694dd62b0855f154d) (ReplayFast.packedGroup 6 0xeb436786670cbe0624a2a882b0f1204b48f281c3025613f463f412dad4e13ec6739600825707743078fed29ae492a052ca3f0c261d1c3a5863d0be617b42f8808718ba08dc2e185c10e3e1c64052838b025604b463d82f72426497c92d8f53235a33443338669052e36ec6d88ccb222233dc2b8848309e2012410b822104ee1524080898b047904b63a3874b0bb218f42f985ed0be228fc309808718ba08dc38f871902560d541b9812d18e6274c4ea82f72b86491492f925b235a207436786670cbe4abca2a877b10561a443c4412d8c261d1c3a5863d0be617b42f88087147e31746058236814b1c6438f8a3f0c261d1c3a5863d0be617b42f8808718ba08dc052812b9a6e302c69740a58c7a1c6438f82c10c261d1c3a585f30bda17c40438a3f18ba08dc1aa875112fa31ec63f89d913ae303c17b816706e2161c1cf924524be496c8d6881d103e199c0ce828d256a51543c7817502ee20ac052812d025525f66058b7a846f16fc2ec8d1f046e1c642de85d912fa363c451869523960a4494f497d9b1e270c4e0924524be496c8d686cf0cce197ca2a882b0f121a44350925c846f270c6318d1f1382355c176827d248a497c92d91ad19a21b3c333865f1b0a360ca2a8571105613c43c484cd03861ce46c391e512fa08dc6024c5d98ba2d9264bd24524b646b43338669007e58e262ed69718ba2bdc5bc82f119a1317662e866916222d4c13f96f698ff31fc38f87191b8131fe6b187171ad1317655f8b7898170dcc2c2960527c528fe31e8b7f0e8e1d2c2f985f10c7a28fc63f8c0b2c062aa462e8c970a2234fa62ec71f18ba3fd420692650a1613ec8b982c523dd302e69887470e9617cc51f82bb083213746054d3fad2e3232698c5f3147e5a5c5cc4c7f95861d1c3a585f10c7a31fc6da8cd1ad76497a561c74b0c7a17c45614c7f8be65a5c51fcb490c7a2dfc3a3874b0c7a17cc2f685f1010e28fc5808cd118fe1d2c2f985f10c7a34c43098cb5010e0bb41488d5d0e3e2af2698d245052246d263fc4f718fe0bb46ae871f1a6205745544d3189ee10640ae8ddc98ff33dc63f92431b26100c20c85712e4649247f58ec3090533463a5863d0be22c0417b8ac38c2632d49224abd8be217cc8da979f0832535c7e34a3f8e8e1d2c31e85f30bda17c40438abd176a28fc6348c8d0dae2b0c62e82eb2486100c20c8cd095871c7c2888c96947f1d1c3a5863d0be617b42f88087157a2ed43098ac31a62365436b8a3f05da357438f85111b3528fe2018419249252d451f4d318e8e1d2c2f685f1010e18f42f98abd176a2b0c30982f7196b100c20c8cb499a31d1c3a5863d0c264924a5a8fea996b3fb4a5a924a95872b0c6ca82f7248931fe92c92430822100c20c8459249e49247f58ec320792b0e36b92430a220bdc1768d9b0e3e357255ecef1183230a43b6856f157a36846c5851b1b292af65bf8b01157a0bdc65a8d48957b31fc55e8ac3196b146c69f4c7fa356469426e8b9895875e3c6a44abd83325e3c28d8cd0947f3f9426e8fea810f021c3a385ed147e56e45da4a3f947e31fc3a3874b0c7a17b40438cb52b72061456184b51a6128fe63f87470c7a17cc2f68a3f010e32d4adc8abd030a2b0a55ec51b0a2a2adc55e96970e3e2a041768a9098ff061463f4d658806492488384dd1ac936f68fa840323dd35c67ea84031fad359614b8d4298ff1d1c3a5863d0bda021c65a84b918fe34c6264925098ff1d1c31e85f30bda021c65a84b91ada1d1c3a5863d0be617c42f68087147e32d404584b903b6359469896790522132c8068c7f240535961ae82b72c0609fc55492c7080613ec7fd4d318e8e17b4adc8087169932d6adc8b82953f160499244ab88b2082c65a4087810e12ac54f851b1ae12a7e3a3874b0c7a17cc2f88a3f010e12ac52b8a9f2c061b5c6984a9f8e8e1d2c31e85f30be228fc04384ab14ae580c6988185153e143c6de925f0e3e0bb46b24a579552137480691cd03ce497a255c087147e17c42f9863d0e961d1c52b84aa95533f447fa44ab95522dfc0c28a9f0956022c50c44ab9cc237747e3871f099a13c429f85710a1a132c25584fb1e1d3986285935b1cc237747e384cd09e215c426584ab1e1f3f340ed8fe69cc31064206923d03ce46ba6eecddd1f8e076c7f64ddda58e3fd41fe84031ff52aa66da8185153e14546ee871f0e2e2aa26b8c185153d33de2a8854309e1295e0438a57173130ee1368c3a999f163cac844ab999e2a8c2558aaa999f12dc2588dac955336d455984b715512afebd5929c9553158c6f597af1ae12a7e01b8abe94af17c43a3877d82ba13da17fcdf51cc108ee0f391a0810f1d2c2f985ed147e021ca7a9009153e31fc8ff408784761d2c2f985ed0c261d1c2ec863d0be228fc54f866914ae30ec1368451072a1cec3be8ccf15520bfc8d68fed007e51540ee8835010e479217fccf7197e51540f3960110624034160881305220bfa67bcfc7239a4ff401981e1106a4664043c7af010e015c0464ccf953e1d1c3a585d90c7a17cc2f685f1147e19a452b8c3b0efa08ec13684512c0631fc6678cbf2332473426e8cf7078a0f34bcf802b26b133de1ca873b1062204c67b829302ba43aa67bca63037a0bfa65fc03f03b632fc90187e309ba334e9c183cc999f46b492f803f09ba0f3441a87970352)) (q (ReplayFast.packedGroup 6 0xa36095874b051a492c213850a851b1d2c9ad91e502561d2c309828d0f4a4ecc3a59213034613f4095874b0c2653549288489090e42b492e82570d4e1c64aa6428d851a0f36a6a9250851b017c24490ad00ea05ec9ea903f005a58ea11cc0312ce5066e10e93c082571d2c909874b248a1d1c92f819b1fda4ff441a87af006604ac11c9251051a45a402d8091011a03bc07890ad207e4e8c8f281dd235a0efe10e96ae851b08e40cd808704761f9421d423b8c26190a11cc0870c26190c3a592450e8e497c0cd8fed27fa20c49b7812b19a2021c39d842b2496149c7f6805f27fa20d43d7883126de20ac96784ff22d24d6c8f2860f047246b411d8fed006651d4046859b051a5abc0da8215001e5192146c21d042a05ec9bc826d030d08ee228852b0b36131a11cc1dd296e0714103823504e5066e09587470e963344922925f010e184c39d819b044353ac928419b8336149c2f38857265a0f14a13845308aa00fc92d903f044e46b20d1c60f279d066e27e94d7249613fc0ab916882571d2c9228613080232d2043c74b0be202940cd80872496100c92240878336088411d812d0256029451f80870be217cc2ec87470c261cecbcf827704f208d410381a3080600fc71082392511068e93292770522068c3ee87e1259e204ca278301051a47ba166d26b080649f2146c2c12df5088609680a50be217b4110828c847702942f885ed033608ec146d27308064a1211dc19b0256029451f85f10be617643a587470e765e7c90f8403007e492c9449515047308e426e87e30cce334a0cec6df0b6654120cdc613025a18f4a5a412d8256029451f85f10bda17cc31e85d90e961d1c39d812d033606748068fc71fda08e601f84dd05225ea4a8a419d8e8e1d2c2ec863d0be617c451f80a5025617b40968ff50337103420c91b524ee491439d80310522069caaa87dd0fc20b0496788930db616cc932850b09f647bca829172825b04b4804841924e504b639d812d081a1064922926524ee46d4285803122e6555416082c509f647ba096c6690cce3f1c8068ff509ba388401f931c825702942f885f30c7a1d2c309812d02562aa420c84031bba3f1c38f81db258e3fec03f92c8825704b42f885f30c2604ac8da81db243e47bc9d1859d2df642dc93a871f29ae1234932412b825628fc0cd86690cce04b405285f10be618f42ec874b0e8e184c20884032d0608ec38f96fb14b232fc8cc850b00e63b0ca8594b1033a4094844914300ce472c01c82c5047218341e692ef039108ee20185d929ae2af4af39288833702942f885ed0be61d2c309927323fe100c03892c9250a1c7ca6b412d95860292095c12b014a021c3a5812d033608ec7f6808b153508ee096812b014a28fc04385f30476125c54d808b051a368c0c08c09059a1c7c38c8d9f1b4e16141bf96b2859b06046048a9b0116494c6af423b833604b409580a5147e021c54d808b2ef5066e095812d0476029404385f10e8e1df40cd8d991a5214441768d9f0e3e357a146c51b0a2a36646cf96970e3e34a41768d5e8477021c2f8874b0e8e33443be8d98846f0a5c884412d8e8e1d2c31e85f30be20294095812d14ae0884668819d05ee0bc40ed8237008653646de4237814a1d2c1668d1d0e3e14446a3419b8be61d2c3a39602825b1d1c3a585f30be2029409685d90e76066c3a3874b0c7a029409582210be217ccbcf82370086536452c8dbd0806076c92242378be617c4bcf82cd09ee350c17b8d652489088631e939c838700fc0d4419b955210647e38fed201a00fc17b85ab279a06a2096c0870be6081c09681c304f2029451f85f10bda17cc31e85d90e961d1c39d819b2436483411d840303b63f7491291d91cd2535a0cdc19b033219ac105828d044208dc208921e846f48bc11b9216851b584c0f38fd51fc208de1e688330b5508861109205205a076c02094d923a1088620183cd1062224c2d592271d8640d20e1c279234506768da84dd239904b604385f10e8e04b491d84dd243d04b610382788257029451f80870be217b42f9863d0e961d1c7788c191852399c3b6856f025604b40ce851b168e0bdc0e1419d96860bdc687412d825a32dc17b8279242504b6096851b199904b609682f70a3632e2096c3bf095a130491f412b8256330c28d8cc482572da4095866b1a4236440cc84b509824702095c12b077e146c6c8412ba366146c5d540a5810e18f45b280a5147e17c42f6863d0e8e04ac63c8c191852399c6388c37025a31ba095c7470e9618f42f985ed0be228fc052812b05ee46b439d87470e96176431e85f30bda17c451f80a50256088417b819d0be21d2c3a3873b24be3274922422185ee166c92f924524b646b4668803f03320f2c4178831110a224c36c85b70ce6114425784cb2cf1070e0cc91ab09ba4692095c12b1a6a30646148e671a5a32cc695812d8cd62afa095cef11705029651f80870be217b42f9863d0bb21d2c3a3861318ba08dc052812b189e325c1788d128257029430987470e9618f42f985ed0be2021c51f8c5d046e0d542ec812d05ee04ac922925f24b646b41b983ad0d9e199c32f81892b86515440e882b255e1e24348877a825b3164175924524b646b433386691c2904ae0528a3f0c261d1c3a5863d0be617b42f8808718ba08dc2ec82f72426491492f925b235a) (q (ReplayFast.packedGroup 6 0x1d643aa952b2b4a1c0a3f5c7eb1756357405285f30eb61d642a28755031e18ec2eb8e1d004600540da93d1043a40c449989ed0d2a347c472891900461d543338983062e2b0472b8e4727b607847204ac188b203ac7b18ac11ce92396472866711b1347e3ad87571a3d27b63aa875713ca27fc4f686671ec2137c26e8eab2a563e626b1cf69287e3e926aecf350fd61312696c6990d36371255fcbab1c35029671d8437039202923f5c5570a8a2eac1df84828393072469684010fd6549c55f4d478aae151423e822708f51fae6a387eb009e04849e84d478fd6100432381c91a5a2aa44068abe955315142a98f3a8fd71fac0e48d2d1c5a10347b747eb839234b4211840b1c4d0726696804503924f4440687eb15523dba3f5cd2d0392203402293d108062aa47af41c99a5a10040e487eb1a8e355e6a493848fd707243f584091e4d1fae6968f24839334b40e487eb1ede359479247eb9aba01bc6968ec700e23c040368e790a9a0cfc1a287eb02fa0ba40f182c505ce2af651d80d31785072620581c88fd734b420085450aa62aa455e952720de59c20e4cd5d00da01bc03880571ac635947838ecd1ad208d46ab860f058a07243f5940b02ba51ac7544d698eb61d5c6b486190d4535a673f848d1f1935966ae807100da10041a4833f0be6521c13584c9030a09da6b1cd5d00da358c79586111e5e12347364d639aba00743ad8759031e295c2eb85f308063d7a6aec0450802026a6a3cd470822100c7b54d479eae10247ad4d2d8802351c7e28d2c9aaf058c7a24d498aae15146d9819b0901351e2118d439a563e5269fc64b0d5a19c269bcf611a6b2eac7904d318a9a0edc0c785450eb6155c1a585ff277534b60c78d2d1c4617fc2a683b71a5f15143ad855706964eea696c4171a56106471684011f8934ae0c785f3196d347e3508f969a3b00cc9ab4d138eb61d641db968a9a1f1d0c7a64cfd8ac6550267cc7590eae188439746618cc20f12673c7590eae5c42669c405201d22c63ac87551161334639e93a6999b1cf47b24c378c12017479080330bbe33347988c370e7a18d2666c5df0eb21d5415685fd0e16266c26c873b07964c3c4494ccb8f4a1eb49d9887f034618dc27e873b0e6522c6156899a8cbf123473f8ea9005e22c411a865e998b1d643ab872f0e6213f41608cb8998713f4aad848d005600b473f8e53043a4fe265fd60b1aae347c1778d8c997352540d14cb78eb61d641db8e34996b012c10e93e499671d6c2ab834b0a9a15147ab83b72775325ea2f9446881f00b40178e3e80eb103c02e875710ee21fc96787ad038a08d43538f4b091a39cc03a944d2a5a391a63fcbab1e8e1ab430c8f4a98bb33f434a8cf8986f21fc3d68b46981f00b42ed9636879311641e44bab8eb61d545d54c058eb61d543568e2f1757087cbad4b4788365272561cf69080e38ea55fcabf1c4610347ab4abf880610647134abd88163cf2554c40b082e3d5a54dc1571d99296630d8f2e94af1d6c3ac818f076a17fc2eb45e38bc6137422983c4947f177c2ee8f6493b3549c25f953693af0d843b849d580e23f0a4e9c5fb2b51270e257866713d127064e08ac70cda2aaa4e0c66b0cd22aba4bec5df080a4ffa449c6090c6922463a393f6910f0aac38648338c12398a408c58d06fa4e3c34d87d92e69203e1b7839d0642090a3f3c6970f8d1f8625d80d10db51f761b8858122c11df606c973e8dbf0d6c33489e88db716042b18d4c8477034c2538dc2814b191c052823a8db30d942b795d88d230bccb6545b38bd64eda293c2ad27150f363c884ff0b66149c36f889110ad0b3616683cd1ff516be148819d858a0c04407819d259e16ba0cec811101e2244967819c8ce70d0c19e82e68a131424ac0465f9e06221a306c7e7287916de2db840d083e49f22dbd00108123fea2d5d2c703c2076c7e3428d851a49f4208926489cf0a44265c4e118a1130604386130802190a1e6c41924c90b36201840d1fe90a361f48409059908e622484808443076c8ed412ba18a123494a408d810e1d2c309812b011a08e47f68eb72496102411042398c26107c1e641d583020392063c2c1259e50f2046c74b025602347f68087086a08ea046c12b0e96184c146916900b6031c81f802d03aa023407883cc83ab1d2c146916903aa492c27f812b0e8e497c043873b0f4a1eac9d9936f0346524429391e50c16130492e843124a2416cbbe40c78e960754925812b2a3a4944bbe80c70e9604ac146916903aa492c27f805b047247949d192128473068c41f87af047246b40cd9212818f1d2c095951d24a20134146916903aa492c27f874724be03bc90990ad2746029c8f280c70346496c41c85e326fa066c9fc91ad040e00c40ee81a483ab1d2c0958613084e0754265951d24a203bc15f90ac8997020c81f821501e2542c92841d58e9604ac041828d22d2109ca1b950908a2016c0438613099649440ea8bff2a1640fc92d90ad005a027c04687a70f6602ec105967b2359132e30987470e96021c095828d084e020ca1b9509092e132c1f28f511ea6139c23585b709d9139e0958087084e1d1c3a58083051a50dc1f286132a12132c27385711ea23d4c2d584690b6f14241fb45ab810e184c2409581267e11243888e1c8997020ca1b83e50ae24b0c1fb44c189b213841f280512221) (ReplayFast.packedGroup 6 0x1b4431d8c848793137463840a381460f0e0528f86860300e41e440a381ce25d422984550602028a1e0c5f307823952180c04f0be60c0411383c1a99a3cb2180ce552bde390a051c45508a654ac0e4830112f231c41e083c302ba260c7238e591ca6380c39f805f12fa21fc051953e930754ac1138f471f123e648d48e2e92f302941f48438860354ac05283e903921d544f682ab0bf20c047cc4975814a351c4b981c918de0fa43ad8759031e10e42f98fde92e3114c22a86619d56089c71f40e7814a039a180c4391ab904e6bc885d681cf3a943ad8757090e4c1c75640a581ce04e430383012a560f3439d80a529463aca052c3010bfa1d643aa952b2b4a1c2c15680e707d207243ad854d0aa6063c79c80a50a1a3b1427f8eb512f23bf431085d6814b0c042fe952b031e072405280e71d3e055c1f4843f1c46017ca4989710f490c0609c860701ce02941f481c90eb215143aa87570aa6063c2788a3f0cc233347b2863510ee21f49d9881329223b144ba84e11d3e054c21f8e231aba593414482ab09fa3ce44b883010b76505a4bacf650aa6151427881c9066e0d14638843f02a63a7c0ad89831e7119862a9854509e204e430380e7014a0fa40e48ee30cc225d4638843f02c22a6c447873d10ee528c9d9949102b63a3a54dc6071d5e20a441593b32922056c769497589ba137c71b86cf82c23aba330c13901ce3b8c30381c90cc2137426f8f4d1c6e3abc3a18153274e3b4c43b93b32921198609c8a3f0aa61514278860701ce02941f481c9066e1d541a28c7112ea324421f80451536054c15c81b718a217e43308f4d25f63aba330c607075e223c39e86cf10f221dca518789265a19847554a9b87d215342a9850d191613fc76087430e9e323a09cc0e7014a0fa40e4854d0a8a154c7af813909e23e4426e8c71087e2b0454d81530a1a3b3427f8c8a95373d147c88337068a3aa44c1c2b90526314209cc0a51ebe039c1f481c92a560f34ad28ea909be31c454d843e81cf02947ca80e707d21d642a687570aa604e439d873d079a38dc0f2914d1e210f362fe89828273181c07381c90272388c0f28efd1e42256c5d58f631ec239dc43b93b329224d6c76241398272181c05283e901ce10fc3ac87551a6e0f34664c5fd2a560ab4ad2870a879b0f34607cbab1e690f3679a85530a8a13c430380a507d2039c21f81c90eae0f347cc8e2f09ba07947658dbb1e12256c34a8f96879b154c2a284f1014a039c1f4843f0c0e303c66483cd1c6d33260e485570a8a1d5426e8db91b0619a43338cc91a3e36a26c1cecb1c75303e4ad8e3b0392360c7cf8e7710f24cb4607848d1cb251747434d838c0e3b2c356895b1f4134de96e8e1f175607944f58ef91a6e3d3476586ad12b63d2a69bc1c90aae15142fe952b299a569474e84831a6e391a09cc607014a0fa4073843f0392155c2a282e903da078c3a192dd1c46385c55f8bab027217f4a9594cd2b4a382c2418e031a6f137c22c8da88273388c71b84dd0f224d6c70740e7814a072402281390bfa54ac4c1906f036a1cec54d80e70bbe360c74e81e31d2a3a645d5859d043a3aac7568e3f1cee00e4a9240e78392029409c952b0bfa260c8378a9b0c0e1cec79c8d3703c63bf4790859d1ec639dc43b93b3292212347628e75049e039a6c1c13920de3d4c0e480a5027254ac2fe89831536177c39d860710524cb443c862f10564ecca4881e31b0a3c5254dc73b1ebe3aa426f81571d9a13fc3c885a9262d04e605281c90a8a154c27881391ebe3e445608a9b1e8a1d042f384ff262e05747544ac189ba179c1f481c90a9a1d542a981611d5207dc41887c526de056c2868ecd09fe532ca4086d31bbd04e60e48607147e04e47b28ac129223b4c0ad81390392181c51f8f65158252447698f4d03c64d6c7884ac1839220e441e932d10fe07dc75781611e9a078c3a18f111e622eac2ce8f991cee3e7a09cc1391b06362c0e48607292220e499681611581362e0e48607292220f443f855307d21534093850d0e7a1d6419f8757068a0b9c39c86191b16078c7a58f1d1cee2eac7a34d8b9dfa13743c84d8382721cf46c181571b133ae40f18ec09b0707243ad87571b12056c6c181611d1e20a499688791cee4c1c7684d8982b63b1209cca3f0aa615142788607039218849ad813929223af42ce82331da2123472f41398c425bec160855307d215349ad850d0e7a181c24b81c90eaa1d5c41c883b107a4cb4a05936f10fe18bc6c280691b1234dc26e9427000604e26c4c73d0c0e1ab43c884dd1ec6361e2ce8f209b0b4d6c6c18ebd0d5a1674768413989fe37842908ddf0272158c54f4d839d7a2eac7674d6980be524a4b8d2cf0eb61d643ab897118f6175c31086191dfa3d8c34d944e9acb1d643ab862105b21cc26aecc7918e21b5c6274d1f843a120a4adc75b0eae09444ad4abf957e38ba669c1e51e292b067d28f6919a63aca4f6c04f2a3527ae7a381ed1c5d1fae7c48bab1e550f360f28f10814b1fac6ae80a50be607243ad87590a8a063c4f5863b0bae3874011801527a240c479082890e76020c3a3874b079a4d6c7988d892c9d0f367988ebd0bce13741e649eb8fd63c842a985450be6260c27887eb0eb61d642a68757031e184c398872f0bae58b416d8f3109ba27ac3a092128fd717cc3f594729307)))) (q (q (ReplayFast.packedGroup 6 0x4cb480784dd078a05744b843cd8272125c6a3873b079a1cf44c18f988787039c09c84971a8e3e241e08f2a81cf0edc09c81c90eb61d640c780e70c960f0c7af8f8d0c36175c2fe8f910bc620c43e2815702ba058c7668ea91e8a0a4ca4043c387863d8c0c787590eb60edc30d85d70bfa3d940e485450aa613c46c38efd02c63ce40f1889b1d8a054c79c8337068a3a7cba0829309950f0e09c8073092e351c2a28553031e114c1e1862309f6344c2fe84f10d9e4f6c7cf84dd0d991b3e0c783c31a2617f4798818f0786344c2fe85530a8a13c409c8453092e351c03984dd09f6188c366d3490e7a1c7c6e743c383920f0c786815702c63b4444d8f4a878704e422986b30bb63c540c787590eb60edc30d85d70bfa04e424b8d470a9a15142a9860907860ba40f184f10b4e1d3c63e8c810a3a32121e1c18f0eb21d6c1db861b0bae17f409c81c907864ebc99688790c5e19be39e8fa48787072401e866f265a21e4317873d0d9e0f0a337c1c9078a1374757816112b5192e07383b70272125c6a381c90eb61d640c78e2d1c66388c30d84530bae17f471b873d0c96274443c932d0bc5192e71686091c2e01fc9ed944925ba0eb62218c6e81cf04e40e4864b0d5e039c7168e230bb618142298e1b0fd6380c7329023105620bc996888510f219bc4e8848b1c0e0eb470b824f1d050eb671183ad0316078c3c48e1f0d9a25d471b47eb8272388c0e494cd0bfa1fac71b488782ae0422073cf69039204e444385fd01ce18144b9887913a2058c1e14973839204e43f584530bb61abc24b8d4711064cb4a349023040e032472c47eb8fd6178a458ce7710f634fa443c54d076e063c69740e7808a04e4357864b03923d7c2f284531e56221c0da94cd040e039c72948878bfa3e4409c8f5f08a61abc24b8d470a8a154c27884dd1b9904e60518f791a8604e4419c0a31ef11a2e0f2805d106504e609c8fa10a4f1d6c27cc7571d250f0e39e8d0e82733e1c1e185db0c4a07243568605027213e429388b11e42386c78e92dd0066221c319932d10fe1eb4765882929ee1a2c79848b19f0e149c27c81390c0a0f0c3568e3b110e4cb445883c30bb6028c0e4818f12b607b4319887f0f5a25cc7b285fd196525ce2ed81c9060207240198e0908a207b441494f7168e01643458e59196a3a1a345c18f0bfa54ac345495b9e723d34414952b1d3922c67c383c309f2149c09c8e3b110e07244ad48878c0a1ab42ed81c9031e21e4319862f1f1607b477c8d130bfa1cf47a6452789f204e430283c30d5a176c0e4852710f221dc99692cf116225d472789731c4638dc180900f1c06221c705497392ea4cb41e185db039225cca678efd1e220c048078e411d2a221e10e888692e70f0c99689750392256c2ed8f1112e608d440449758eb21d5466449739eca3a1c1808079289a39624add32d0d96358a458c1c91c36393c77981e5186d149e1e185db0392149c317470d9f163bca293c73b11620f0c0e4873d1c6e3e2c6b28f1089f304e430283c30d5a176c05181c91eae3c9471384f90a4e4cb443c8f8b0c5e3c0439d8d648a4f07241808e4d043a149c3868f750556403c75144f98066181435685db03923cf40f694b310f24cb41808e091c9a114427c4139814604e47bc47eba65a1cf443c8e768d17344c74a43c381460f0c7b88bab1e4910f6b288f72878734ac3f583b70eb61d640c783c30c36175c2fc8f9c87873cd45d58f611f2e181409c8e2f00660f0c7b081c907923e64a9583cd1d561ceca5143c9a84e4c3c66843c3975604e471789eb03ca393c7844139885a3f12073d3270601028e05183c2814b1d6c30887570d41028e3ad875712e659447b480a308aa0f240528f690146114c79640a59ed2028c2298455014a351c1e08e55196a10f2051c97301463cac3ab80e704ae1a9a073c4891cfd028e0528d4707d20724345897301ce256c0528d471306028c1f486b31e1207947178139087b122474040e7814a351c4c1897307d207241a483370eae25d407380b1045e10f4022975c887b3cb421e86b31b5925d63ad8349067e1d5c35086a70c3a0982073d05b1c863bcc02580a3014a0fa40f280e71c3525ce2438fa08d1710e46d644f9843a0322271c4551c850f261138e5c87831d6c3aa85f9043e1a2a09cc04501cf01b4b2d40a39ed202946a3875b0eb2063c07381390be6028c22989731fbd028e09c85f301ce028c08580a51a8e07240c783c12b4a1d643aa87470e050f06085875b0eb215143aa855309f23e0c1e484e312ea32443338c8c8273039c051803d021602946a381c90a8a1d542a981390bfa13e41e0860712ee3e0c2718c9118fa199ca634977a6ae4c3c4be43c19efa3e4422984e318f904e607380a51a8e1d6c3ac818f02723df422989731906175c35786191f1904e607380a51a8e04e422986b3190504e607380a3007a02946a381c90eb61d640c783c1299a04e472886ad08b23e044b986190bad0f060528f2682731794303863310f24cb49ab83011ca1039e0528f870146042c05283e903921d6c3ac818f2b4a039c2fe83cd09be31c44bb813881cf028c08595a5014a351c1f481c901ce25e42718c7108720f044c1c75b0eaa5a92073c45515f1028e2a2855301ce54ac27880a292fb181c35994b292f33e641138e5892eb321c4b98c7d0bae) (q (ReplayFast.packedGroup 6 0x5ad2301c4370c8d17e62dd85c50d0d138e02d84e289f3178431944e3806258fa21ec4cd2dce5642207c6ff26890f361ad86690ac61d92180c301179e189c5e843c389e6569c27a43058e7e5552180c62b0c5a30aa0e4d22b03d2482209cc4350be2521a088c03f0795031e30f88748147014c03a93c52c6501d6051813900ea031c26c83cc818f01d409c80a314ae031c03a81390146295c08886191f01044609c80751e4e04e403a83052a563a9418080a3101a0a240e48db31efe39dc0888878860b04e403a81c90146295c4068301066e0c141a282b90c4a180c30f8f6b0f223b2479381530882355a182c13900ea028c40685ff0a8a154c15689ed09ea0f32180c13900ea028c52b880d06023d041568f830e7a031a180c743018f184c7be4075814620342ff87590eaa103ca9582ad00ea1cec38180c707861152063c0a3081e20341568f53014610c421e8075981e138c18080c700ea028c406840f055a54ac365813914ae180c9e082070bfe0ed40e4875b06921d6419b87550eae0d1427c95371a061144237822f0e360c144f581ed03c6176c70b93c91c66301473b887b28d10c161448afb0bf2183464a8c9920ce0c12306c50f011229122fccc9b0a1e328a182c57f0b4248444348305257a204c3af887d285d13e637c8b0303da13e2271c301018e028c406840f055a014c0e4854d067e15141a2855308663ec44ea8fc50136549c77d806f18ee56441738d8902fa36fc6b3812f17f90c06051880d00a607242a685450aa6138c21983010136549c77d806f2b2236fc7bc85e389fe3b6a271c0a314ae17fc1da875b0aae0d2c2a68545031e138c9dd86131edd138e06380a3101a103c156952b0512295c27195270862178c3108f068bc73aa4716802f113a07843068ecd2ab60b0427e86190cbe3e32271c0c70146203420782ad2a56295c30182890392136437c879109c610c47168ecd0c3218847c68f0703c218347958cc30582197a271c0c70146295c0e48c771f2a185cb9b40c78146203420782ad14ae138c06386131e89138e051880d081e0ab452b860300a607242198fc50136549c79e806f09b21e4476040c78146203420782ad0bfe07240c78e1f018e3cf468984251df2549c0f286f918ed031e20780a3101a0ab470f840f2a56028c40682ad1d3a295c0e487570c423be424281e5018e31fc78e40758146203420782ad2a56295c0e489d90df2138c9c28433086210944c185e30bf23a747a38f451c3e3cf401780748bf313642cd85f90c9638bc29588510c3221fc73b8e328c971d540f68cab190a32943338f9c8bf33aa4716802f0a56217431087af29ee3c1a2f1c1c901462034207952b055a276437c84e3270a260c21284310866295c21e87571d3a3d1c7a28e1f1e7a18643108f4b1df21ab424281e5018d138e25f83c3170211567a9843d8e863e52207c0a3101a4f04103843d0bfe27b42a2855309ea549c21984312a6e1144237846d1f2a10941da81c90cde38ec207875b0eb211547cc8f750bb622940f28f11279222c47cf4455862e3acc2708b9a887b028c21e952708623e5405193c1087a54dca9384510866081c52b81c908aa387c55f84e309f3078c3108e1689c738dc2ee8e1f0c06421c43c8619110634fc71944558146295c21e952708623d4c0f684550c321d3c3ab8cad194a1a547d040758c0618643108f4b1df239dc0f280752cca3b0222ac73f1a1d10f6051880d066e0d14a8843cdaa6e352479343c5885250721e1caa90c8d031e3d280c719950c0605184291f8904e6051830114ae186409c43c1896237621d6c50d0e650c0669880a28557129c52341399f42121c7bc40a390660aac69580a3010604e424b844326a90aae1808f2102720aac0e480a3106634ac1808f2b0d66347499688790e190c064198d2b1f2a0aac0518139092e351c0e4875b0eae1acc2ed83011dfa07947c5868b10ee08d496783ad08ae392ca668cb50b7639d4a6786ab1ec50eb64198d2b0146020c09c84971a8e07241d643018392028c15581390d66347499688791f163c52155c8331a560edc0518139092e351c0e4875b0eb2063c18083c11ec23e2401984551caa012c1e18f970c36175c2fe8f99078a3c2430481e500ba3cb465a821d1d0206c4077808f0f4e1eb4996887f201e421c75582ab1e8d0f161e0883307863e5c03f93db1e590f0e1e08f61106634ac7c480a30272063c358860507863c2468985fd1d963e621e1c3c102720c047b084551caa20cc6958f89014600cc24b8d4703920794a868e81196a3cb21e0c3010272125c6a382270782138c69a43018146020c4198d2b0272125c22188331a56028c09c84971a8e0724637830107823e240f293551e110c064198d2b0146063c7958f2d03ca17e46898ef281cf1abca3440a38146039c6958f2501ce028c6958e272ab2081c7ab85f30272125c6a381c90eb61d5c0c783c1299a3dc472685e508a60c04417888507861abc21e43c38eb61d64a348f730c22277c2eb40e7906604e424b8d4701ce0f0c1e28e2f0782386a1e2c3c5079a1d6c27c8f96879b0edc09c84971a8e1d6c3ac818f0bf20f0452c85d6878b04e424b8d47078a3d841e08f20878b181409c86b10392177c1e6862f10f24cb48118829078a25e4a958660878b072430281390d62177c1e6862f10f2) (ReplayFast.packedGroup 6 0x18243a1863510f221dc9be92cf275244e475981531db5174e00a85cf1ea601d4777875b0eb20cdc2a28755068a154c2e98f1503b625bc30985d70bde4c4c2f88fa509e235722e9d7830f9e115a2e7cf870b9e10447b445cf9f0e173c023840926b23de22e7c41d1f29172603a8eef0b923d4c0f381db1c76592478a45c980ea3bbc0b08e3b03d60b347ca44579f3a3e1c03a8eef0692155c19b85450902397411884570416331a1d0c4a7074117069c392b72d350eee25d916087730d0419982b4859b191c309812d0c85032e17e839e802b0b340658015030d0ede1a895c283a30dccba140cb9136032c0e889390cbe1b3c49f41d1876e0eec28b864b124d032e0c0892d13060edc1dd864a802b23040bf80cb002a0744136889683a323f40c2892d002a25f41dc4015802a24e2013c57f1d75008e25d801d86fa1f9a00ac027003a005401185c111b207422e0c91f019623b439d85cf0b9217042e9817f01be23dc1d48641118a0b7a47bc17f123e032c47688fd11ee24ca4a2c38713c523de2e485cf0ba6170448f80cb11da037c34c88c5214523c68539753247123b61c1826d26092366065891f003a008c4ac8460912f032c1af830f123e17241c18896913b15fc419448d979a07740f591fc819724cc478817f019617242e08641123e0edc00e8023127218a494c928301c2123486340cb830a24b44be8945019605fc44e88ed030a24b4bbc8979092e2a7a458c1ed03d23f1a2cfc59f13f2076c7e5489d830a24b44be80cb092e24b449989450afe23da1dcc93311da5cec4a240cb8772032a1dac40724f9032e44e83b5076e10e446c83b5076e10ecaac91c10b9e17043438015076a008c94980cb11622534828412b825649f24fdd00103ba47e246cc18511b224b24c3c37d0d360354abd495982fe03824a6c20b130d23361a48958918b231446680d31299231606c80d5118927e68e781df24152366253849911b11de62bf877893d70de43e349e59fea3fec202900693bf030c241495980ea08aa20ac4152c21247e166892d003a008c4ef88c118461d5c4be8939123e256447680e101a63a2428b92df0b2a249a48fc939059a24b42b8851d123d277e16684c7059a24b4611897d13be22724f1c36107551ebe13687ae8773173c2e083b9076a5e2423e847f0aea1a124efc5c90b820edc1da86410871274617583512e1e201247bc8f70dbe24fa4c7d627103d260e493850f123d25f64be86cf123e1c5c287892692fb197c49f49798abe247a421c84310d525de1b7839c92eb0d9c9974973893216824acc16912b125c695a880492d303549f44967a71e111c06c84992641258603a94ee92b71be4a8b49598eae567a4abc49b2bb5246617c839e92274b547ac490f8aea4fb2484c6d112070d54add48e586b24b8ca1448c98ae613ca458d26b08b24142345c38105cd197e345890f059a24b42e0801511620a240db831906b205fc32f89331192230447686df13d2198447b865d187623f2458c68b121e0c64458889b126605fc460865f11da12ec33086df11fa304c47b48b186ba240a43dc0d106f63c62345c8b112060d5434588f105ee5b2c1cd890906e621ea470c2f7073d1a2e41288450d160b3449689270ac615ec2d088c9894a24ca458c68b059a0ed449689270ac622c440f92bd193e1b2c2879517123d22c6478835511620bc4b65465f8afe16042bd865e916324249f1887b8e322512345c68b0e2e226c43d894491370b34496487b8afe0d5443d96e52d9521ee17888f0906712c42d046aba55e58ba345c71f121118b606c90ca859b18b4166856f0d160cd4997865d01d22322345c6ab0d160b32316c6ab0c5a227421b82cd0d56227425f801d10661a2c9868c468d171d5434548338eaa00549eb868a8d570ee4166856f076a20cc23e8023002a1aac34080c290670b343f5862d0ade169c2c785cf0b8220cc3438367139e1dc2419c2cd0ade169c2c787eb0c5a273c3b647eb8ade1e462c885a6859b23043c882cd0c5a24cc3f585910b4e15b42e785c10d0624fc48c84a927b91fae3ab801d0d164c344898015004610dc25f80c5188d1f8613693188f2324cc0c088ed11824b344a2462d91820ed41db889d087210fc44d868b0eaa169431681630f22060c4878933128a5ddc49f4791913a173c2e083b5076e10e425f843f0b46226c34587550d0617242d2862d0d4201d41a48337068a00742e9802301c21f843f5887b0462515c3c882b50e161d3c419489b892e020c0b4943311da24cc0b1858b01a60b7c78c837f113522761668912913724e447689450e32494c48447eb892e27ec4f187eb11c921ee43d89df0cda263a43dc6670cd2261a419c4970b9e170434185c9003a008c35080e10fc220cc470896113f2034c73987431cfd20ce011801d01c20ee41dd88e50fd6255c4f280d32ca51fae33389ff12ce111c34a837f01a655ea3f0c3b71d023dc42468f968f8b163c28647af87064ef2166c2cd0802007400a809a8f230ed41dd94028f1315bc3afc58f0b4d1c3620684230832498a381c5950ab51b3e37886ce8b6700fc2d946cf876a0eecbcd42cd876a0edc166468b87720eec34546cd8b020ddc7df46ab8ada586a345c5a50b46156a337c3091de919861bd87e08cbf256438b89688c97165c702462d8eae164496f460d8082))) (q (ReplayFast.packedGroup 6 0x13fc87f48e384025d2246fc66d118123762f7933891b72cc446cc7d10741235e393872103ed23162c0956e91830d54b6448798ade163c2d38c190de256a4abe959100a22ffa43bd2b5271d0a8e2c8856f10261e1212ad717271d029643c81390c221a3c3128021031e065400985c30ba24ee4a75825510ee029435286a105462314b8283a708fe0d3c13c83671182236446f88d711c6126c44f48d98b1611fc06988d913c22bfc4e248d9893a430485884592025231619a943501852306461895f12aa4afc4b242a3832606540108083069a0a8c2a385591f361c6423d93e71c92235c4aa89dd24a626c244dc03711b921e609c86110bda53ac43c425584aa09dc1c386a2912f026404b802890f3193c30886a128860e4405291330bda225c43c874711271dc42a38892912f1a0c3428223044a4ec4449d2f30ba521e6111836104f121de0368257288609cc13b835f27c120f6b42874b2d2920e62ef805d03ca2d1c9f5889290570d9cb898c29265e19dc0fb48138c324cbc32782da8fdb193c30d81f68e174eac272870a8fd30d54861410f8e6a043c3974015802a4b9208dc01502351f9e00a91d68f9f0054b7f42cb802a0b2a3e6c0151c011dce00a8cd48e270054aa146cf802a52fa32fc0152881195e00a8c248c6b005432b460b802a262a2f4c01529c90d1e00a83468bc70054b1a45d7802a5ada2e9c0151dc9173e00a964a8b9300543894545802a595a27cc01526a5138e00a961889570054ad14455802a4b4a1fec01527a50eb600a9372860700543b942db802a41c20fbc0150bad00a600a8028834f4d7c2e2844e80b7016c07d87cd034d04561b787fd0229071e03994ba838b01249fc41a78062516a0d1c7a102b70bacb6541538a9a1d5c2a98ce7075904466968c5c808701d4777804306063de40a98f950222172475981a71ed217ac20181f710564ecc0ad8f15034613f43a5812c82b7010c0a98f950222056c17480751dde077478a808d1ac9069e0a98f95008605862f882c28223054c7ca80430e9604440a98f9506063de40b0840d11b638ea0b0c4031ed104b63ac87570c261cba088c1531f2a010c09684fd0e96044467c8f14822300540a98f9502c23e84308812d09fa0c0c7bc804300ea3bbc3ad87590eaa1d5c4b78c792836175c7d285d90be23da408887e9282e50f20b0c75718f61a5463a412d82a63e541818f79008631cc0968fa10c16058441f87ef034e3c5403581c50eae1a6c63d41a78a9a154ca1d850c82c3068c1f68f1500d250ec76d412d802a054c7ca83031ef2010c03a8eef0eb61d643aa861112de31e4a0d85d71f4a17642f88f691c623acc088883903463c540b0812d1ac9044601f932d26fa044436b81a682a7010c03a8eef02a6077c0f58f1502b752ac71d415386063de420580430eae071c6b28f15198a16ec0a9873305820b6c2f18cb882a70c0c7bc81531f42102c03a8eef0c0e010c2a6855309fa14340d1815b07fa00c471d41c78816181c03a8eef0bc21cec3a486351f4a21e443b937d276617a4a488eb302aa3b6a0a9c3031ef2102c303804300ea3bbc3ac854d0eae154c0a98f150c3a453416c94ab0e921ce471d8fa509fa07acb26942b111d054e03580751dde077c20586070bc21864662873b1126071c43b82c12766054a1fec0751dde1d6c3aa8839107a4df443f82d709f2081c35686851f390c0e02182e90eb21d5c30f850b1db60c0c7ca808d1aca12ac3978f1509fa019c1fe94510582010c03a8eef1ed217aca36815f1d650ff61818f950c3e4e243ad875900e6387471d85f108323da2181c61f060652d471d43038a163b6c02180751dde00c40f5805b084602443d292cf06061cec6b28ce71e2a0b049c043038a163b6c03a8eef0062108c0f5805b01221eb443f85e111264d5478a404380ea3bbc7a980431c76079c18183fd08aa3e542f084e31ef2339c2858edb0846016c72294b91e29138e03a8edd1ddd115600a83031ea601d4777875b0eb20cdc1a286130956021c3a384c10bae3e9415b829113490ff639d84ab08a90c0e2e98455008638ec2e98f950a8a06442e78f791a2601d47778f530062079c16083051f4a17ec7b4841b07fa13f43aa875702963b6c271871f0f5637246e3881326de0c0c29485632421174e2a281910b9e3de46898f5300ea3bbc0218e3b03ce00c42f785f11f4a3da4a8a87e327064ff22e7c0150a8a06443ad87590ba63e5430b85cf0bad174e1f4854500ea3bbc0218e3b0eb215343ab85531dba1cec8a6454585823d4c03a8eef008638ec0f3833f068a3c54173850b1ef250f42a287ec8b9f3d4c03a8eef008638ec0f38337068a17bc2f893131f4a2b0c1488c4e8a8b1eb4a79404380863cd2255c7590eae35fa0a9c6190eb21d5c445873909fa0fb420584c11f29010e2558f1502a63d4c2a6833f068a010c036806f1d163b6c173817d058a2af2021c1531ea601d47778337068a010c04d44ab82a63d4c03a8eef066e0d14a6c804380863acc15a828f15e1054e0a98f5300ea3bbc1a48557066e15141a285c9295a076c75982b51e2a0a3cbc180710f9e3974a748f9d0462120c2558f6888af16ec39741539ea601d42e785d3295a3e5400a8f870eb61d640a98f1503225e0c2ce86210bae397422b8fa10bee18143588e651ed1054e03a8eef0bc2) (q (ReplayFast.packedGroup 6 0x24d4494801b0042038c1a985d10b96064413a86a5019a23c44ce92ab1341253e13a9036929b24a448549358e4624a63aa836103e20e94491d2f312372f7447748e99d623bb41478f508e47061c012c02513c51706391859e804b0604012891b0b2223a41b583710f0a258c4af868f095217041cf8823111a1ae431489468b830dc40ca818f05d20be42e0894f02a251da474c91b0036008407087550326065447480d32cba3a2495a881d073a0c841a7834d125e0e44af288f8804b1b6401241f18326063c1b0822903e1246e474892f128226c4959491581a22692484c563118122be34a849b115d24160c8835f074a3c5478992f2920706540c78363056917060c8819506d60b9c4c9439983be385a14dc8bd120624a414d8025062e24ec2e089050732246c2b3836d032a063c6f986cb056e0d8c4c8490392761704482829b0732246c2b3836d06aa0e7446fc825119f21141d0439986da0d540c79697004a23fc49482eb0ac60e6440e92af2c5e250438b89230af6458445e88ad897624ba3a9c3552b821d8a14dc5c1120a24d4179893b06da172c2ea87310536372c48d429b91be24ec49a85c1120a0d540c7829b02de233c3488929103e158c95e89ad10b61b2cb8e88fe8537240c2e08905126a0bcc49d83550b86175447487530e0a23fc529827d14be24a4ad4810b0536200c40f86908ea723a448188df126a1704482893b031e048415d86cb115a24a4266859505e624ec1b683550b96006c3a9852d0ad25b5c48a81271211240e2e085cb0baa1cd246fc5c10b96175439a815911bd1d4e179893b06da0d543488753103e56a495e96ac91bf24ec2e089031252158c4a68563126a24140ca818f115a1b2c368891b02420af41b188f3099a24141b6948911be2452456c355115a26b2481c93b0b96170c00d85d50b1e240c2b385691536246c48a870502421334484c9f92b21240e2e08905126a0bcc49d836d129a24243658902921324b4484891a929b1704482893512760d5447f885b115b22b43d086908b8324ec2e185d5139a24d44e08923029629644748371129a1c1447f82f914a6297c49485c112062a6e2b3891b02be56a22e0c93b14b223a44e08923029606440ca872b27e2250447c85c1117925360c88195031e0c244d3832f1299297e2b1891386aa0be4489885a94b32704491893b139a06440ca8ef703021cac17483091252250447f856306e6294c48149c1939a24d44e088e90302145c49449c19276273449a89c1061223fc52988ef05d20d547ac88210f361d14314892e9383161c27e893b139a0d5452c89c0939b24ec0c883110e3e248c0ca8ef711d2161c1aa89cd14b3049c1b88175a45a05d24e6c191032a0b9c1c68c0b1281264649d891b0ace2644482836d11de0bc41cc881f257a5c944e6892e935b158c64f420b82d2082a4c9c37106da25423a9c91b1b9624ea18ac5631be5082e3ab839325e507c610581f10ea60cbc0ca818f062a0adc0c887470b3e23ba3a9c20b07020e1c2e585d50e6108860c8818f23460884909438586b619a425a89e883e3082c1c288e904160e0c1c0838703e226b44c989bf134226140c8818f037a06648c641f194be082c1c088ff120a1d4c0b3820b06d609f40f887d32d36296446541f184160dac0f888f294bf082c1c188f894b309f40b3875303e21f4cb4d88bc84173cd4105494d856a04846f3420b8326065410583611299082e10588f293ff1dfc35785a0841727fc52c9037031e082c8d14a59802600840614a57a04e3e9c0ee902094a724ec3698934948b0bb48d64a3fa3363f4c0ee91ce93ff17442e18685246d27f60ed88ee931b1a041b3940e9293006c01080e12b1e264c4a4898d0d2a034c865499d931a27f4965899c939b24ec33488f2935715ac3a492c2804b22f40c28025121626ac46749c585d60e7a4d5c3712d625c9a4d1c953138a2732467c18111d1009601288cf135606140c089a32dea253a345c191032a1a2a4fcd77126bd271696689c890e715ac2d34565897e169a012c18111d2009445e44db802600840618ee7207100960c089c513c60dc40128ee711e6342cb2e4025803600840c080e111fe271443989e3002600944fc8125122a0dc40b3891b0aca26c42c5965d088e39c426d905e93f317442e18e3d18320d9c3434873917a0c444f1837106a22414439974a93c7061448549c591d223fc4e28719030a278a4e2c9ff11fe15bc3aa89c506ce4cbc979865d01d223ba4e2c18513c627e40c282e90322065417381570026008406182e904f227142b785d10b96170c00d80210c8650843b680e10d0e12fc80849f9830a0ba40c8819511aa239c17583710b1a234c173812713f205d24ffc18511fe0dac4f18719071224bc4a088bd256223e24fcd2b5103a5c9c48549e392160bac48249e18de24b0a4eecf5325e527160c8818f1e8623ba4e0c5cb032217540ca82e7071a1cba42cc28f10b24ea24d8c0d311d1269661e839e93170cbc17349838a86196a4bec49b2b1925e637f94fe92df1854a474965893e129455149599382294c52d866714bd25569668ae88b9f099c2e78260842703dc10985a0929b3ccc1a6493f84ce5d943054939802e0034062493384fe5742496c1212b51249e13f83090571247e1b8922d2add23f62c184a311ef0fac24a48eda1a2) (ReplayFast.packedGroup 6 0x1a54254957a8b1b163448b8987117e3b9c1bf965d256a20744c2974311e916362c688be909b35ec34a884c8b1b034c2c6966f0fae1e741d783b1093a12424c3c93d130a0d542c595af117d15962b68564930b06144864981871a0a8a4bfc5972b2125b61ae93ca92d703540698bea838f187c0e348f981aa0dbc253857d11f245841d083212bc2219a4b1cdfd29a5257e37681f682fb178c0be4953a4ae401c0f091fc92a32b0456a4949921614bc4c3489d8ad222724a3c67503ed2506b1089a690bf217c6a58de50dae37ea49dc46d20ad24d61b983550ac60e6c3a092f92c5d24be2d0857f0b0230cc28e8c1e92170df4253869b0f8d24161b7916091df158444e48e986a657b2009c3610aea004a473cfe303c2476a46bc80d0df2549a46ac1ff015d234e0fc826a91970ce497a48c7904a211440e92af06e615fc2b189ff1211008633380209187184ca7580870c0522f62fa865103ed004e00989409137004c4b14897802624d243ac013131920ae00988968fdb004c3f648138026235a3f3c01310251dce009882a8547004c15140c78026031a00ac01300291c4e0098cb68237004c08d46cf80261f9a165c013059503ce00980f28d47004c3b9468b80261c4a32fc0130d9d195e00989b68c6b004c32f462d8026195a305c0130c69178e009860a8bab004c2f145d3802627022e8c0130ba5172600985c889f3004c27c44e38026138a255c0130955115600984548b97004c43a43ad80260eb2181c01306050b6e00982da83ef004c0fb4029802600a2110c0532a51004e47780130441170e270803b17fd16ae2b0848d86a257b220ac58f26910e9e1b888c0874b0d94384429b8cd20a6a1b5c6990c590a6e25285632581064eb0884152522106c80041918b5647948d681dd1fd9063e0ed91fc81bf495c8f281df235900862b488c0803712345e6919903ca471a009c93b0042006c0c88193187a037c14d892f0026235447388c3074a09b484088cb11420f32009c29b01be30f44d180df125e0a6c009801b0ba2170c0c8818f075209b434288ef23fe19a44a4429b82fe313a105c57f1295037e61e80df04160e9c48541958b02252a06fc0210b36061c0c8818f074e065414d8eed13fa3c4a052c0d30b162692010c8bd1135006e13b801b030a226a00dc01b04ee0e542e885cb014a1a8c01089050d16158c14d80df134226140de89be81bf037c162940902fe0dac4af429b87523d444a840df91a6265401189ba814b0294009829b030a265c05281810026029414d818511aa17442e585c30baa037c4a980d1139217442e586a50d32432a345c0210036004c4e5899f137a24140de8980814b004c14d890b002606440c783a9074a0e9c0ca889b0416153c3c2868b15163a440528f288d17231c4c0868b12d5008601082768d1725fc33089468043006c1d483a5074e1a2c0c88157031e054401089c725e62a2c474896c938f06440c78f530b5623ba45ec0130536278a00dc8bd138e17542e185d10b96037c62783a5074e006c7448e8b25e5313e009829b121524ee009893a938f05a40c8827507520e941d3895125e63c544fe89c6987b004c14d49dd8ac60e824a8c3a5074e27724a5c4bb0dbd0dae0c88951128e0dac4a54c3b871e1c8a009c0131179013e9e0804f09ed30de2ba8774984b06ac3e7496180e201142fe89608f0f03ec030878698470a14afe4407880e35a2609c1e71c19303e2ff89ec980b109415f4bff81f642125fec0871ab52ec62b98bab8bde17b43b64b8b8066325a5a3c4192a8d2b0e1ad8df90ec92b06574942915bd07260e491c085930d4416449b186a226c24d4c06713512afe0b495d2957b01d4a564aa980ea3a9a3afc56b0ebd27862b989e095470d7c6094a9f8ad655f2207c365081d2a6e2ba971e838717ac0e148918bde22421a3c33b068d297e03a94f094b317cc6be48cd866e2332529c1911a2527e633c95c693ef01d470949cd80ea3ba24e3c0751ddd27063aa96c08e271d5438949b78c422e2a164c2eb059126c61b68d189353078c72242598eae0962292c3430a49267610f9460831b0d440c641d780ea075a4ccc0751e9d264e18b8bb093230d9c7e0434786920d1a4c6c8e311ad24d62ca89629247158457c892315fa246c7738935123614b42ae8aed160225e4578835700264b340698b072572165457a896386c225064099134926b157c57d49238abe2bec49185171605248e0b7891b0b365de40c3491b8ac62c1247cc36f0a5a14bc249956d109e0c84aae487790ee219a456c285027a4fc20cac193032a1d5c1c3834c8e471d54b81469787220d3226dc5692e490dae34b81bd240107c635495f4804b0bac13e973080370354069894a802700943aa801306ce006c979891b2cd9006e00d83a509b607c200dc36b0036004c1b38193031e1c8c1c7838b124622b449a82310cba24bc4a088f9129b15fca8349358e460e3c009903904ee2632491c025136e006c4fb80891352271c1a882eb072e2074957893492070d441dd40218612240a00dc01306ce1d5400d83871245006e009836704161c8a009c0130042030c00d42218322063c6bb8163044124d6b74899891ff129c8cf48f382be13ca00dc8f311fe006a494c3732f1523fe49a838f0eaa0094494966d25e60d9447f818f04f22eb4477401b929a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24c2059c9a5073e14b440e88230f724ad43dd888d016602dc0b881290f191e3e069858b16621a54bc94745830202d2332cc290ba114d6421845c841314745ca40b597422e8c05a8c9916d6082458b83530a674aac5d442099dce0822298c3511689082665a890d1751067e332819f041d02d65d18535193228545b58745162e211c1a980b515c21604ad740b5897615f457e8ba518fe207440f8823104a4cf43dd888d108a4a9428e851f0a5e14c42998b9516f6587c5a2820916b20db405a4209828611d406780dd01b6124c27c868f2a26238c0c6c6fb0ba902d61a9818d04fa0b24093878f08ea033c07a80f7092202d410495952cc92bf60668e67064d1d1650a8b6b0a6a326465b855d0abe32d422f8b950d024bac5d296b90d9631c41cf8afd104218a43cd8744996f07e41b3875504760e8457088710f420e7c65b8ba518e20bcca7e8b58996f30a419380cc8a6b14d45d14847962e08445c447f98c52565478d87448a6b2dac50a8a45165d135e1a992d888bf1c543b9400ba816002a193c70f0c5908461a984bb0ac202e433583271f1e14d422f88470f421fe4108432786a621a443887f50f42084610883272e85084605c866b04210416362810509ad32d62b08b88996719f433b81f6995b0d4448e4ca38d3225f20d1c87106a2068a64dc6210e711b1ea2986c72ed132663c98ba6992f19ac35b4c81837a09023c6c0f70d76565400386270f1920ce46292b510ce16042b088328f271e4c0c28c80992b17eca0c4c8b80de053a643c93927a932161ed84f699031e4c50a818116d60d5496c8ae0939318349ec479393920e543c949c99742061c5b58a1513920d542b18ba9094e57b263fcba5073e0bf457e4c7d873e31c65a282f917492726638816f16d608d44e4836d019a205c5ac814308ea097412b91db2452458c033860f281a04ca4e4c9c9142931c66388ba095170dbc5454c718f26285463889c898f733bcb474c7186de2cba4e4c35513920e723c9cc710f262daa498ca150192307c81b479397421e4c50a817f18de31fa3c9c793142a05fc47584a70ac62b8481589308f272e8463d8c7c8b731e4c2dc4c7f9746252c58b4c7d8afa2e8c4808b1698f70c6455147d187421f44ba54c758ac61684991886c98e32dac0bf8c71174131ceb00949698e32854597856311b22b82637c58115c131765ac8b4505da2bf246cc8d91189120e4068482987b42548568c3d03c210dc7db4c4f81a659823b0c1ed0ec130f6856909503c6431a60fcb8901722c5a3d1c5810f4623125ffc4bb1ba124f612b923092570dc41aa839d127a20723c3c92b07c90c8e19187868f1b0c8c3c6400b8646002a2dcc3230b711e4e19187928f170c8c3c54be787ae13da5e6c37106de2f9a44fc0d50d32199c259889f0d6e0c8418e92c4958715b425f8790958310e430f8f848f73034407a87b70f724ad442095772add2a2e1b68ce4948b1a6447c49f386de219c43887fb0f425c8412149e38ac223a24e4c56311bd0a6e1ad829a821f5a74087423dadf208f4b2f8286926324c45d249c3897612c46e9498d86b2270a4c3c4a71291250e4c68762927b4ad4598493789763c2a498c85b168920560cc8a448a6f162c29b453986ce0a8a29bc69901b24e3c9b2897c853315fc24c8447271e036434d9320832f14e429b8815032e0a62495c01109ad249618b89f2923b0dcc9548eba922f0dcc1a992a92dd1244624c869b2bd1243625289078d2a57a2480c4a50dbd06b60d682b68db70dec25280d90db523ee40e88a107361d044d648f58d96261a0d8c1b12ad2013a463c8c727c523ae13683132ea922fe067939a902f187c40b484d8b2a13342b987550eda4cbc37d832f066a204cb11878490931bcc1b28926902f4d243f2807908e91dfe38d871103ed16362fc9444876715cc3b683b18cf619d42ea43af8ca24cba191c58d12560c8c2af8563123a24f41d797791262243442683230ac624f42af891d075e158400a8916875f0c8c2b1893d0abe24742b089170aba24dc28f851712222494b48961f2eb2042c48086cb075e24344e482f907621cac48396cb004b4b8401243b1926e0ebc486884d12610ebe1918563127a145c49289310a5a15740bf889711d6250c1bf877e86531be4a8f4323926212942be83af254a1a3c34a869910ce21a4438894311f64cf495e87a113c6033c191893d065224dc28e8517123a24942b9872b112e25e4483890d12020d4434843298e2e2494287891d0ae65de49f6890d019a1c6448088eb13a2241a191c3b307621d441e6881711ea0ca41918461117e0eec48643af894a0eba247c66915850ebe9528849075e0ec42be848e93ff1d5426686f121f2455a3bfc3af07621a543bf88b70f3a129424749fd87264e6a4f1c3af0762272e2be8490909b21344a149c986a20d4c48089bf11e92136252884c913715cc44d49c7889207da4e0c4f900520f6c27949bf8dfe4baa426c589075e0ec442643f787ee0fe42dd800d07c526f61f18a9e93771e849b449b78c3e0afa4d1c3df20ae17ec3b649a1867a0cd4151499f87220a8a4cbc35509361a6444f499587ae58722c6c1810b1a23aa4c6c6cb0eca261e32e96be8b1b261c4c6858d060624324c6c9870b1a1fac24b898d01a622fa4c6c371075e0ec42c5936702ed16362c68942930b) (ReplayFast.packedGroup 6 0x2dba0a6cdfd029a033c619897e8223129c2cd8111030d130631688748223165c0b484c102221a443cd84cd0ff222fc3aa83670ae6156c325861f075f0ebc2e948bf899a15f432583e90c3e22fc6fe80cf129214bc2b1849117722ef44dd884e92930e844338869255e4af4b178bbd10b62eea45fcf172eb242441d0886710e24abc3d0962f138a2d8a3fcc79b099a1a442be859702d21d5c4fe872b019e1fe42b9855b088a192c1f48ee70922213c3ce87a110d627141d088218ac22d523fcc79b0e561334348857d0ff227f406780cd17da192a3fcc84f0f3a1e8443589c513ba2d823cdc4c10d2222fc3cd855f074221c43d0839f05ee0be4581479b86ce2e6c5cc82f9073e208c4108825111a1e6c42283a10aba1fe457d48bfa0ce0e8443492bd1a3a50a428e8bb88d23165c0b484c116961a445a6875517f22d0c26685730ab611146708b4f06e62524591838f169e2d2445f898499c3165c2608b4b0d222d345fc8b430ae605a43aa84cd0ab611144fe872b019e2cec179839f103a192c99e8c3387d2272a5fcc4c113ff14745a5469186aa277443887a10d2224d459d872b169d13062cd84c1030d211e1b388468983165c0b48bf906a230cc2ae85610abe13041b38ce125562e644ff8b8c99c31c5c2cb8169173e27fc5c944c18aba165c0b49067212213342604c3397f20e844338871255e1e844e287170e3e2d8c1b9959d16b92fe62cd81870b2e05a45fc855d0ac615842af8b4d16822d0c1b389fe97f30e8443392af0afa1c5cae58b4e97db1a3c1f4849482230444506811112ca04445f68a1b0a3e283a5f6c111104e28242be85a110e21e844e2871f141524c659e8b7312622dc25f1cbf912922f8a49ecc3312922fb2498d5ff26462772421c56316e504462cd8111030d1dd623b8463138513064d2839b8e3624c2146ccd902c904462cd84c9094e13040a2828d12fe1334ab5861f0e1227f4681939b0b7e0e3c800863f0222108c948428d898234f4260828d07363b9c6704709828a165c4db850c87371304146839b13f91a9665f839e87370d9c0a2859702d21c84393872b057e32cc286854109aa1dd45d787090bfa1a5c9f08cd906365622146c4a70b36419c1468d0b20ce3462146c4c9028a27f43958727019a343c2cb850d0a8224f435294450e6e0a342de83e525410a3639b839b07c20a32260c4a70b3613244218717028a25fc38d84c1057e5c2c088484390862d9428d8b68908734b438b84a71dce34ac4214c3b83f230ea695c1450b2e05a40fc838f27361c8c695871f2be61432695c71b057d210e6108d2b10862e12696d0670b3613242cb8717028a34b41c7939b01ba34bc28684d502fa16dc5c2857f1eba0e822dbc5b7008e0a32697c71b26bd34b62539067022234ae28d8b43091a2e7a691d231214e03bc7f14d1f9696147c59f4d1d973a216c5cd4ce1984236bc6708d19970a123459f4ce1896e342a1cdccbf25b633841cd881f257a2e0c64f95871b6e50a46994d1387ae10fa687c0cd2a9227f2260c4c12522105c211926b038e4002685cd3d0a3e146c6a0848d1bd9340e4fe8dfd0e6133be0b5974699cf09dc91843fd87fa02fc0144ce5894a12645554cd586a22412668d67f288a07f411746978eae07e434b4a7586e24d3a3a9c2f30ea514c653a8531147129d617b82f114e933362dd83e699971c843ab8ccb050e5be44094ccb8b7616fc2de8287275933262c08d4c988b31145e58c910cc2323260ec6552d9d1e363c68c1c998f59fc3c243c189760f02662c0d317dd330e6618d271b4a1b5c6cb4cc3a80234a43688d22997312ec2588d92996f4da45134cb5921a24445364a8f921a2aaa535ca6b0a3a32d2535c81114d52a26547851d151132d64088a6e993b20ac0b24c7f9596147455c4c7d953a2b345658eeb1571196e32d81f6945b28b428e8a3098e319fc33c81f6989f172c21f43fd87fa00a2241d5970905304639687251c392ffe9e88bf7901a10fa3b0c76112a52f3637992ea82231a9c0889294974301d4b964b898c7618f40fb417d871e05f2423c84722ad27963888cb28e1b1c344f24a8b842a32fc25b89c3a00243140759050934b58944fc4931899a1a8c3bf892187b25eb21fec3fd29a1211e33e86770efd210e08895e8803f007c26a95668e8b05243a247f7850a1c8a3dcc3392bf91e3636b86d117ed1d1609f80288a672ab42578ac48a630bac51d417187021fda05aca150b36326477380b5016605c4136968682e312ac2cd8a1519323b9c05a84c702e112ae0bf80b282e3285462780e5218902d65ff89c31be102ce3a28b6b142a02cc64c8ee7162e135c57040b3974602d450a80b3171206045d4878f15c102ce5c48c99016a16443bb8b6b142a05c4059899f11520d941b3868f18fa12cc411888d192e2c5a0b8cba3193202d45b581710db214c42994171816a164464c8a1516d605c4454869d0ba21bbc87085f7010e15bc22f8c1f01921cec2cd87910e9e13140b1840104f240d47d3902d006632720b8c6d90a6214cc36c85310e322a2c0b88d391ad60bac0c083972d6230420b8c181165e14dc5704129839a17a205bc3671c7902ce0948ba916d62f3450a84b3193202d42b78ba5016e0d9c2558921165e2b849978b5901a2197417980b28253326405a856f016e26445d440b784ea)) (q (ReplayFast.packedGroup 6 0x7260e48949054222fa63dc4a70b36132408d9230989b4d1c904494992921d3a4c1c319001123363ac8c711199046e004871706be046c35383a91306313431d877318f627964f2876e98f7150c37187692a8a2e22626c7170d4e254c4c149498872063c220427b8c72055c0ae843d085e254a08dc7170d4e046c4fc839b04f5046e848811a917f22fc3a7427ba0ce002438b86a717da166c2d9811b13f2252413d8c49099109ee00487170d4e27e44a483a90e3e580413d8c498e222e2213dc4a7133a47e413d925092930ea438f874f2c021dfc2fe80de8237002438b8bed0b660394353859b098e129c54290c50b4225ac4a483a910d6035438f9251111a580408d91f90c4a078435d90010cce055c4c48ce2986730cc26e84df02ba4492619d26902ba138488a49538e36190e0438642831f011cb4640df81be063c0f181e923311d864a987611fda07948f24c25984a07a40ed91f6984b49340ef91de823749448fc811b03c64a42351d75913f21a8a601c6ad2401063e0c791c6930730a4a12871b0efe32cc3b981fd13051f8613681f906be56643f04bf981ca2fb60bf8008950b15fc2c08aea8237046c54245b3894e16ca5f2c5bb29b92efe2df85c70c8516ceb50891b0b6616843d18867189258346264a85a12216cc3d18aee929325ac9f78cc4917f17f43bf45b397a62efc00e8bce876b12ec2588d00823712ec2588c8282230d645b940098012283408d89490b36061c0048cb90222046c2cd84c7117e339a08dc00902361a420d0c193200249ac31f86150769046e38b80090236209c54b8a9d094a1a544f5871f1509046e0d084510236044414482070b36061c1c790ed062e2a3c9cd81ab023a3c0c04c80470992129c93591272382137c2d941a182360024088859b184232e40d081868237002408d8a0c957f0364664490b895e007208dc1110e22242c38d811a9217002438b890a951f165c0a2817c92172dd4833890b164d21de43b92a492f315cc4bc4a6b81a603545f249918872011c220494d8a8254ba423c1212ee51fe61b6836f14c919fe5168a6b18fd0a862269458823732cc77840098b36061c150811103f20d8c0a290ed0b2e05f40d5811b018208c433f8679108e00243bf87be854300242cd81110236211c15086a713f21efc18b877f0dee021c3a742cb8d4e27e2150c59b0222046c0c388470e2e0e4c3ab814521da59b400483630e421c9c6388aa1059607f41508277045e08ac05f8ba119390a8613b96468237166c0c38145022243b42cb8991099a0484286861f0ff20e3c0be939b001e003415f882b0236059427b95a505422afa3fcc9910ff2166c0048827098e25323fcc59b0222061c4fe81450b2e1334286861f06c61cdc9ec87f9019926464c880090f7d27be24c8ab09377187c30984409323166c0888317030e05148768597001213f44c881f9071e05f49cd84c719ca06ac08e91c11e0627bc12b824f24a245fc893929523f2076c6a249918b36131c38b8009104e253667286a7129a4a5465a8ac9130b1a64539494d951e2ac249ac7011241211e2b884cd126a061a004c009108e25262cd8187022215c4266893582d2165c4d284cd024205149a69489018e25fa165c9fd019a597c39b82ca908f166c0048847030e04442cd84a7117f0e3c2638f872dc6165c0b484cd09b2081c0a2939b12fe05f406e87090c3e06ac1eb80992a7210048e0926b13f652da423c59b094e131c67347f984ee3342114c37306da300a099c4bb129900262cd81870012044409987f904523b9c83383a110d221c495e87a1108e22fc5de890d176922fe49a8eeb173d211e5d9890d177508a61c781f902d20d8c3ab89fd0d2e5b8c06e80db0bc63094060822904ae03323fcc111026600242538bcd20ce06861d0886b0f762612099c133034214743e0cb99148a2cb20d0cbb3148a2cd2099c00902222f3483383a110e21e84423890d0e2e1fe2004c59b030e252461083a104760022086cbb90a3a2e72004c59710e21e8425381110512081c27e859b098e3e1c45f838f2dc605140be917f005606ac08e91c1224e03ec08687c100121f243f181331e3e068245fc59b094e131c7c3811106c60e7c17488bf29fa0e2c63d8dfc917f264452288be93232ecc1798b5c9293166c0c38c21074221ac3dd84a7022225244c2c38f21da0c5c0a2939b0bc6033c08e973302c9252638b894912e72ccc4868b389293242c498ca45176d22fe59a82f31649211e5da938716651fe659c938717791b3e2ba86ce8f371b446f9451b8f36146c28f8b9a8f372de428e8b80829b2ee428f8b82822304440a68a0c892315f42238499092105360a681110f36286c3fc88710f4227149b496e114151fe641392a514311efe50d851d14251e6e08888270e2e287c2e9c90d1431053650481118222174c0a684a715b2034c3df89310f3615847738b668f7f1efc43392b516621c5c5ba47bf874227742b08b7329da2d9a0a6c57d094e165c0b485d3099a04443fc89310eaa15cc2ad8445108e2dd47738b670ac225cc43392af267a1efc0a68b50908f04442e987f9126215cc4c847f98afa211c38f8b7316a2277443392af0e2e55c45ba479b91b633245ba83770e562d422e9c5d302221a465b4851d16e1174e0888b690abe0e8443392af0e3e1c5c5a88b751a0e) (q (ReplayFast.packedGroup 6 0xe243fb4c838886185421d4c7f87de10fa63dc6292c6131d60ff8028989f25ac536489386c61d5c3798ef1185219dc4494c4daeea59fa2a2c4990a8931160ff8ba0871709fc1c5816906c65be46224c4b86820ccc15c4c498bf24d82622c30b2dee172247dc35506e61aac47d4c43894e23a260ac37306e23052611c5732c5621325fcc19914992fde8af92a497e30d4c1a88a5097db12c463a4ba187124f2a55fd39514152a861aa8ae8932b12bc335959492db1a6414d496799de00a24b2c4af096229b24a9c66b2ae524fe2c0896692474244bbc8c20893f1a6c24f87c690db2b344368a60923702e456847018e02048cbb6491187520642484ca0701722c22480cb330d362eda299c573132909ee34a8bf08457129c11541ad84f606b21e0c3c10a65239e2b0891091bb254c32348cd894e2592464c4a719c90abe1578ba0911717142e84859823e321241cc57d12010e061c0896c8fc317b498147b98e861ee2088c351022108a61b88228816b002405a47cd8e8e2372385c5fb0e151ee60f488588ed30e3c49f430583d20c121e4c41707911b8e1b7837117d51a4e1aa8b908cff0d9427187708cdb12945b745b38ac22caa241c36f090515161bd8abe890719b4484447186de5d0a187cb331af62ce216fc0b92afd0b2e1eb805485331584782423f84de4042115c4991525080e2268202803b106c41c400980120d7c00e826d07060eac0bf88eb02e20c641158471090508ae1c1826d03f20c3ca9a800d12721f8210bc811140d06b653980d91469046e06c8a6e80df006c501401d801205fc08d835f0b36209c11f806f01ca1a9c2d9801d035a0b2c11596011d0605c40a595910a9615342a786210e4a514c63882172c7908ae08d800911e20ea411597732eb20574a9581908457166c323896509924a448fc81e324a106b6037823f001205fc08d8299073606b2037c23f001205fc08d835f0eae1c5c2ca838711921e1430c80e52cfe16f40fe865528e608ac1d582df0dc6037c0378045043a15140db80af0f990b7e0728a371492288406c82de847f046c004817f047e23243b4867e847f046c004882702fe08fc34947af91ce484a11fc00906be0e1c2ca87850c3259fc2de81fd04560eac38b94730caa05fc072811b14061b8c06f821d008a2a8405781b721da20aa115d44506be0ea41898cd1047e08aa3b4c71f2c011a4e2d98a1f1022280230ec1eb2345180e5fb801a803b00747738a47146e2904526836b8ac2242a00eca47146e293448d84a500390b2e3538ce506d50a6616581ad853233940d6436b835a15845558a6906d628aa14cd3752ef242320d6c6030b6606b400e82991555180e5178a25003a28d22d9ca6d144a0a863ca8a72835b2b2451a85371561046e00481ad02360a842418bed11d611c62388079100e4f543f04471954605641af826d02e223ac1c181f902a64efc238448395460e0c13681f906be11843d7861d010a233447581712a6a13ec00c8471975e527c1a6430f900e321c47587e0854300240d6826d0b36131c551816305422fb440393d92b550a860d680090b36131c1368d22835b00240bf80e511161da400481ad05420d7c04c809702c6055c0ae83fd0f720eaa150cbed01ca2fb40d6888b1dce046c004835f0b36518c69180c1017e119c238849702e21d14264960105420ff40b584d521da1c0c18781192ee506b63b4800911163b9c08d81ad17da039404c8097094e0ff4876813f075216cc0ae84d501065dcc611906707421a34349886b0f7603e40588923085a180c28680df0a7e152c2414923a24e49444c4929707ff0a4c2708d16835b1da4004888b1dce046c1d484a70b660d7c37186a713f20ffc74196010296248c0b2975923760b7466c81ad18211b8e395960107ff1d841ff81908b6705fc48d85b30dc616541c387852cfe16f45fc884727ee5d625fcc51d18891da600484a70b36132408d864711163b9c948817f01ca43144b587690c5218ac06a8cfa97c7224421f488b8012222caf8817f01ca166c26384a7218a25ac839827a930722c4803488b97f200241af898302e2046c5f1816307560e1c4454be38012166c4c1835f02e21a9c1c383ab06263ccc1af86a7098e0e1c808954b1995222e44586192859279684f8fdb01d640ca4c1c11b0012166c0bf86a7098e129c39596012cfe16f49dc83a923f24a4492881e310b61d0c3714237852208da4a4c8070fc124f62b088da92471884a118c4e91931cacb0047038eae1c0a45fc4cd11910c3e833830f0741196e220843b0be24ee2187c869257a219c95a90670cb60c3a42dc923159d1da648d86e30c4e310c5e386db18f11b8e62587a317a11a8e2698730861f0c3c59a406f80de01ccac8465b918a24f45f195ff130e30d22bbc56302990c3e59b885b16450a861f880808393150429f956b0a19046e004835f2ea200240e4811b06be260c1d5833b0e2e1a9c38d8c290ee6150c4f286e30ed2196a13dc0d301aa2fc20e4c00906be046c18787170b36260c1d5817f06721a9c0e4899318f658042d982a10c761a8c25384c704f63132150c74f1d36167c04c95028393002408d835f130605fc07287170d4e0eac19f833d06720c3c63d96010b6607244fc8c49117e167a0e4c59b094e131c2bb8c4d02ae057404c80972bfa00a40e4842f0255) (ReplayFast.packedGroup 6 0x16cc569858d12ae2f342d9897292af32d4778458d8b022f346798ced1f1e219c95a858d0e321c5c66f4921850e32c41438b2712422fd44b949218e2e255c5974287966a0a1c28b80b4850f009c1438b0912422b4c2c0875d140e2fb459585171932211c9e34caf96122ccc4a58a06850f2cdc1438ce31a12143c6574ce38a2e2cba657c8651a092fd62af8b2c92af143c596489d804e4e92364c4af021d16363ca8cf4850f25e44908b34821f04bc3664027821e009c0bf8b26821f043c013817f167908f6364828684571d5c0b4966703fa08f2099cb4d1616252c5a4410f82fe16340138133141a08ac087889d12ae2dc244ec89d045602cc28a812116de2dc45b98b650df2227ca898b66821f1cec1b1810e91f34ba451e489d845602cc2878b688b1b05fc09980270b1a08ac44e458d8b1a2fd2115c5990eae05a42cd817f001209d465780cd11f2131c1159230995f05fc63ec7170d2131362cc875702d2033447c8c4c97eb2dcc5b7896d161d2dae25380d509252a0650e8a0512da2862087c39302d20334b3f861903fa043a531cd9d0a2e14546c64133804e04ca52ac9bb0e7104ce0bf81328653143c28b8b9a826704cc19488fd801222765b8851716d50ca65ba8a4f141904ce5068b75065204cc5b7432996ea28345b98a4f00120e2c5b58b51294a22e44228329113a2d9a194c38b16a2529445b879d0d36035428788fd16d20ca45b24a4fa5962c3a2abca19143a0f3450242058aae08124f9d2bd1285271e257954093730f64409497f894a2e62104c517041125de48b8b1e8b1b0d941c986f311261dbc06689b90b1923e69c884492cfd09be2ba8681266107ee0fd94d0804f09bc591802704de281a013c26f004e23e459a839512ca25e4490c51d165923e61378027166a2cdc4ee88710f42032c577426f84de282413788f9130e1a3c0668b4e8923158c5a6426f892209bc013897712fe271c413851d124225e439589fd15662a240678699254a0bcc4f949c7904e4904562857d19c125fe4bf83950a2e1474059897914aa245c55c497f94ba245c5654977801224861ca88fb921602ca248c491016a009c28b8a4517651246137802711f612444bb89c712fd12461b783952482129c4e0849122c225e449049c18ac22e3a47dc26f004e23ec4bb851d148a2e624bfc51d130e2e7a4bbc39512f2259628b80b291f70e5424889792c3e02cc436c5151701124692083b511be25da1dac55f173509be01383b504de242c05a426f943a0d54413839506de0e7418a881d103e1b2c99e92bd143623ec3cd85170166051443684750e5653e40678a1302420514266897f291213dc1f494512782124413785c11481242e28b8a1a90db31f44368121099a522455843b586de009c1da80b51316145c5dc457785fa2c121dac36f004e0e547f4839d104a21144ee8bb90742145c84890670166211c2bb40279382009c1da890b14c62f341c58957104e29a43fc8a7312ca3c12485c3b5004e27045048bcd12ae209c50c8a111216287a1dac0271382293c5918bcd0716255c1da85b319d63c1459c4a4f948a2d241b78bcd12ae2edc5c684a70531009e4e08a4f17ea281c5048a0508e2207495780271502287a5faca4f138229145918a8116124e5c59c4a818de60d9418b80cd13725c6c7784a4f94322ccc4e08b4906de0e54527871727da2c6c059855d06a615ec2539160949f293c528c55d27d9293e58d8c43176d27064e08a4f14a202d45048b2309760dbc9888b4c94a327045278bf514a22a0453183cd25aa11c25fac9c1149e29145914a4f949e0e2c5fa8caf140e0d5405a857b0ac633862528904995f0d542b180b50af612ec1dd890519c12fd650e8a45166d293e6718ce7166e158c38c8caf149e1fe45fa4caf99c61c646738b3709761c5c64c857b2622252c1b68cae99cf0dbc7f4839d104a211452288272549338e6718b37118e2ce2671cfe906de0e7440e92af004e2ef42b18bf5164127064e08b3299c30db45924cd1966e2ce4665c4a719f927064e08a18984f0c5c37c8993268a1d3c1418c269383270405a836f13162ed24e0c9c11431271e066868f11f127067f48977104a21144ee8bb49317129c98849578726224a099c0230266157432e9330923b0d4c48e49218af602ca47bc37b2b35238e2b889c0916b079483c42c784fa06f4402812f058d222e23f93a107b2271a43ac011001a053a3f8d54f06d20d323f3cffd08163fda3edc05107c51d9e0af962911e51d4630c81f68d9f151c3f38e7c8d7b1ccc78b861f12fd179e198898a850b0a1408c95a0860f0c1c13f931328e5173e37e9640826f0dfc09788b5026d16e62668702831b0ec40c643b3894223da0c6d553031a0eca299c5330cea19ec40945338aea5904aa986cf0dfa1a7c43a445b8df624820face6711161c3c31688e303ed070633d86ce837f0d0414185ce82f300a427c853282cf0dccbcc40fd8d32126c22386670ad21d440b3858b06f625f4ab6884b109e0c840f981f510824af43f887db1002255c22d876702f2090401c85e70d7a03f40df81c10b7133162c580d91945199608b811d0051117e22f853f11521a743324c23899a308a65cc159228932d633b866482eb161c0ba4c9d835600a2151c365054525262b584f488c31184bb189488dbb1b749b447f783f2)))) (q (q (ReplayFast.packedGroup 6 0xa7e0a28bed11b107061ba8317053e12640e0876905fd070614f8375093205fc6588317037e1bdc37382ff031e555c4ac89cf0166326c06f8d250381256684889cf0afa326c56080df092e264217fc17f037e0a7c17f4499862e1cec1c7859b09fa05149cd88d901ba047478182b9008e0114261849924d6470489385eb262e16dc20b933f25210dd614f837502c605fc0df82ff81920bfa1bac17f06ea256446c8cdf13b704846604959823a0aec022804f02ca051466f42ff8d120bfa351c12119bd0dd61ba88d90e650dd60df838f023a0dd439944e3849a1d821bac597028a4e6c15c8709099a37dc35142ff8b3623242638279252656ac4ac429f89c60bfc1ba8317053e1da60ae82bb008a2ae214fc4e302fe0bfc1ba8317053e2ae44ed82bb022e0cb413c8768957315140da429f89c60bfc18b817f023a0a7c1c781651e061be613c974c85ff06fc27186f920ce1b2c0bf859b05fe02cc2878a950742219c43492af257a2ae44d68b68957335d4a528dee952b2adc55c921115290bfe18b838f028a4e6c46c811d0572059438482ff008e15042a88c7f899211f246cd0ed151d21862b18bb889c7138c0bf88d910c2337a46cc8d90f32129c3df48d989c62364430d6ed02422184a4484f70a924f040be81592e3923660bf8cdf037e138c0bf838f0512165c0a2939b21da2a3c06e811d1842058c63f851b08020f4c46c929722fe449c93594812676403a46cc8d9087e09e427d8a2c98ff419c63f4c21823a059415c8fb10575138e27187990e6526464c885a08f335bb43cc8a8e8d470ae415f86a289c706fc32442b9813205920dfc75506ca06fc13f81430612483ca7e93f103fe073433282b8837f138c0bf86f306ea06fc65880b312bb143c50941bf894e06fc2718cb102fe1bcc1ba80b30383143c2bd8c210b42219c43892af0f422d5ca528c931e3e2dd20dfc17f09c61bcc18b8365071e07044ae8c3704f20a040df80db01ba178c33282bb008a3c0a1bac3170b2e0514876817d023a0dd415d4cdf865202ca24cc4992ac2284263fcc7f149214745214c7f8742264643887a115e62bd45768b0706f25d0a271c4e30e65073e0ae81cf0cc9138e2cb90ed028a05f41c7939b02fe166c13c8cdf02c633ac06e859706ca166c2ba81c120ea1dc433a84e318fe48c4466947307de264263fc4c908da236463f4cdf82fe09e42cd8cdf19d72324b434cdf84f2165c876814502fa04741b2857520ea1dc433a86eb09c6337c1c797090c32098a66fc3412e5205924f5c69513d5336e41c8ae899a32e7cb9e8b56839f073c0404c6f8af631ba125c3910c5a092cb4e41c18b7616f40e04ba184a25daa15bc27f174201d415b4c7586ca38f261cc6f7185f18b40664c2ba2fe13fc93e4c1b8a8256d2540d2350c3b18747f14a2d9fc65e5c91a429f86820ccc14f42ab894a0aaa511d53514460d0414f4a2398ea54d2363c38f02d20d0436389fa92bf1d84a7d81908e030a7c380895e8247048c02782bc93f70d04141862d04c50ae61c78169172e138c15c49b9960a2c0441c8aec8e0713340b485710e0611244dc496d8c425a9a49acc91191a20e461c405ba24e45fc4fd805b2001236630993770d471a8c286489d83fe53423ccc4cd2efd18fe2528bb68a8b16fc2dd8738802702d4013828700262b84011cba30efa2c5a009c287002615842a280228aaf4af42ab40238026009c00484510192166c24c84c720a2246c500401380460a1c009863f212225e4610463f91b221dc5554013804e0a1c011859b002618fc42380e5119a132406c90c48c7f00244b64013913a008c14380130012243c4bc8ceb0c7e147443b8cde8c7f21dc5628dff2596336a009c287004e004a2cac51d1435046e50e8caf1769004e2ca80130e2e1d5c00483130b3603944b684cd0ae2048442384f5126a1e649a688cd0992171422484e50c7e39ec79f8f7b01a21d0c08d496da0ce23645404799899a24d44094023913a0a1c01380228eef1e641e6402380461c5c6158a008dbf1a6c34c8c2e804725b456e857f0eee00240118979108e339c36f8d028047338c5168023183525b656e8aeb0b2a004c4b68ce7001223342be85a110d24af46688ae492db16540098009108e2ba44b68ad08dbf288c61588cd0dbe28ba681cc2d1466008c61a4a239446261c5f04c2b930e2baa4b6c96d183730ac28e8c1a99f715842a24ceb8abe33a64088b9e99cf158c5744ce38abe2b7a66fc8111bd5334656883cd15d132d64088b74995f12ec3d14bf581b203f2407c7d7256a1ff440e880e92432ecc28e8979173116364669230850f2c8c087c287004e1634087892092af09fc4c9492192422b4c2b18a0711b62ce2490cad316722ccc53287938abe1e52087c287004e1e4c05a87191242158c5698a0716662c9425d810e92430a1c3c98957166d1e4e2c68287004e1c5c49087930af632ba490c92114cb2cdcbbc8b2c92432b4c38b892112e71c6459249218abe281c59784a7021d1636143858d12422fd45938973196a0d8c3ae8cdf14ca09fc4c98b2c94cb33445324cdf816a5cf46688a7297eb0a1c2c6802712422b4c5fa8b26996b143c05a4bf5816a0dc41aa85810ac61c645fa8ce9077629925fac3712de220125f6c11d02c92f362b188da92e7009c569458d850e009c4908b37179a) (q (ReplayFast.packedGroup 6 0x424217ac7d116c10a762b1829c8597145c4308bb92d462284161c97116bd0aae1238281024201149d2831319821b2c6738ae9053b5a8c46788aa848f091c14f81af05390a9e28b8b1c853b0a74152c563163d0a7608b837716190a06124829f035e419c12c851d04b7045c1bb8b5e84b3045c1bb8b56835f0c4c1ae81af00b509260229692848f011456841c1839e5ca20d7c27f2f0904ae28b8aba82530e5414f411d92363ecc5eb405b80b60c4c14f4117894e034c664407b89f64b2430b844080b701142cd8e85022e1d5402d807b023a061c1c183ab17ba257c12382af05fe0ae4153876e80f70594093805b022e166c0228e85030e0e0c09483ab10ca2f7403d81490256257c0c88761035e4f0432393b90c82185464184970ec2191c12d8c3d18b65a4c0e0855f076a0bd45ab41c18d9a034c544412b8eaa4b2430b824d05720a943b8876f0aea17e2094c3830eaa09fc49383072e821bac0948bdd09c504a674d8f330251016e08b87550b36011474281c1025604840e7825905020aac4978867256a4abc7aa805a8257045c0e08165008a04ac1248979024e096414082ab125e1b344338c61256a5e1a140c85b104d09665e5851d17a10926093859b008a3a14161887504f25d841c1886505020a743478c16825705942cd8e8504fe483c8ce814b2782061c183934b0491045e2cd80451d0a070412c89b9022e048408e82cb12bd045e4dc8165022e33049ad94230ec101ee43a976112be0a0403d814e822f166c0228e85062a05944dc829f070607041d5825904b60d040a4812b03221d842f994c10c82045c135412b8b3613ec12892c90c2e10fc26488cd02550d061948c98853b21d40a7976106820a7218ad3c1192a0aea165c6492e1216fcb6842c390ea5d8419c828105850ae615c89831fd90ae615c8be923590ae60f388b1238d096e127880712bd09662cd80451d0a0a7c1838259039e2af44dc4259860e05944dc824ba6b61d82124c70d087e2bda0e7c27f241e048c33241c1872201142cd8e8503820ae40c3894504b2096c08e815112be0aac0e785332be2032426396751386262451d41cf82a20e4436787572d2a5dd412591350a7e275c33f82ff0c3e07fc12481ce84b70ae42cd80450382061c74286cf128a059412d880b05560b2c29984c716064a443a1925085970e4443a96952ec2092c1a08281053a053a15cc2cb023a07042cd80451d0a0e444dc82b904b2257a165c1c10b36011474289b904b60ae2161c875029e5d84ac4807b28e1096e1c8825a85730a7c2cd80451d0a0e441d5429f8b3601140c3429dab123f3a0e0c59b008a3a143ab827f241e048c33289272e820704375862d030e44d42a785d68383166c022827f241e3a143ab81230cca5d0449393a5060e0704376862d01c226e414e8e7d09c50a7631683910eae3ccc0948264838309fc9078757024619940e0425b84b2202c3b0425984a2091c5d08e7d2d39070613f835d1a2106fe9898644824705b462241179bee312a02dcbd318c25d2c526404582fe045c0228317009e016c06d80dd0cca0aec24c8045062e045c0bf825900b7013c38c8317071e11d40a081511896015613c9534809f1b9c61c4045822e013cb3b816302fe166cb8080db00aa19941b281bf06ca036cb3b838f12da5ca413c87cf13f6011437e82ba80ab166c0bf8117009e59dc0b180db0cca01540a2872b11b20ae43938041008e0114ab587092df6308421e86cb0f9a419c99c85f52e1a130c13c859f0b6e0dd202ac117009e59dc06d866502c60154b4a955705761afc6174055822e013c0b1827f02863c8c9f8404f822e05fc027825b2d3e045c027817f04b6166c09185330192131c46488d912f214cc0a280dd01b619940e0896d0eae05bc3908727053a01548e0805b0e120f7c82b85410b9d016e27e840100b5048e0bf8117009e096c40b81c112da09e41b287572d2a20f4363829f2dda1bfc09185e2853f02cc13c829f0a2a0c5214fc0b3087e4f042e0850f0a2e323a12dc1c104b211d409d814108ea0d941c7827914461bf4375862d2155013e08b829f2d3e0a7c0bf81170382036c06e866504b65bb42f1804f05861e6426680c905961c22161d695102e0ee430982c328222f9a1dcc0b31a260ab628b886c809f0ab4027425b853e05fc08b96a905d20e3c0b49067019a09e412d89991aee24d428e8cab18d632942478c3e85532a044dc429d871e05a4154829d035e17a218ac5170a1e36da14fc11704b211d40a8817f053e02cc0e09775071e1be41a083330772312cbb08d1127821b2c38086130c3e1c3421f8b6517060c541b685171acd0dd662c8c7918ee1d4c631425981b603743328f02838309fc0a18309241e11d478180db0cc906fe13f8258822f0704184811702ba0dd40df82bb093355643a741bf837e070413f817f022e0dd465883090e3e5e141a786cb0166143c8338a95074221a495e87631bd22ef49558d9886eb09fc184815d02864fc40e6837505760114aab88d928dd0dd60ae827f0612050c9f881cd0b361afca3d896311b20ae411984c90b19045e0e0827f0612050c90781bf02fe0e3c1ba871f196202cc2be906702ca045c08e86650bc607fc13c82670d1e12642d0850f12fd126643392af0ef24d8a1bac1c10612050c0bf829f0d46059217fc2b12979) (ReplayFast.packedGroup 6 0x2cf41bc9744809705fc12d84d90986012c14d848f06a2059c49883aa8097096c261817f058213f402281b906d208dc37286f5009609a402a829502c6520c3a682a8852b166c16084fd04b60a540be811909a20baa14ac17f0b360e3c16084fd04b605a40228549052a0baebb884c9119a326c4c442958a9a152c1b4857101fe13bc3f88b9703fe1a144ef4055871e05fc0bd81410cbe07fc02a404b84b61bd4372838f0ae205a4022859b001e004400683db2a7a238c5cb85510d0a5c3423d804b008213245c48d132916006c4dc423784b6011442c8237052a096c2b880450b365224278815f26f60f3c26488cd2cf106e612d84c3008a1bc442c823703720a562a484d102f906e612d86f110b2130c0bf8571008a166c22d948909e206e40af83cf099223348e082eb249e0a5428a8b8502ce2d9211bc85902fe05ec0ac81510cbe227427b951305fe4dec23791c1046e0bac927448f891e283214dcb3916122ccc1ab869502ce0a6c5328b2685d70bac28dc51516c9130e0228a09169e2c2c5a483792baa19743348b4d2ef2455c59e834f255513065b0977916a11266353827524720fa634d869514d90e062528a6c84b71264261825b09321f04509425b8932130c1c0849904b601144fe87170a8e033c5a18b15173616342be84a7073e1ef440e881f104a02c405c933d257a21145c395ff0b422e74390852f0a3613044e5867b07a20fa4b86864a8a8f01144138a7b156a0be45fb8ab284b712ac2bd825b09320e045098b151732252c1088b9d15fa2e1a238ca6f06de11c49a78a5c893312640bf838118fa0e042af84990a8e15d438b858d11be0e7a2c6c72b06b915d60228b0b06820d4c2be916106da1cac59d4547808a282438b8a1914364a9417c915e893305fc24c44e386da0eea24cc50f01650e061c08499098705fc5b4449987022e7c58a83732e861aac40e448f96ea293c593443d86de0dcc59c43ab943e281448b8a06870305fc28780b307560e0438f8690870305fc022855f070210f45028b21091b129c246443d808a157c0bf83810afa0e842af8c432dca238450143a1943e0e8443887a108790eae022855f02fe0e040b783ab16a24c7c241ca0d06f2129c78243ab8abe01141d58a05161a237c4e243ab8afa157c1d5881d104a4abc42285a12b9618fa21ec8e1160d0e0659e83811615103e5ba94a516a10ee65a794a516750eae1c089c503a22d8a1c0cb4f068223a21bad4a5254e27121aec2eb05f22d7a0b3c2eb02cd0d6e2528bb48683129c504430fadd20c3a194c6bf13e90b0e2878ade808b0ca414482c3008a004c013850f19622b7a194c32905860d04658906686830d0414482c3008a004c287871919620964509434186820ca41448045021e0dec009835d0a2a143c1ba835b07021f746058483118237cc24b8b9f170a23d45c943818512011465a810e86eb0a24022810f177a25dc5b9435d85120b0c0228013021e0d741ba827f1326143c674437585860a2402280130a1e0dd21a0c289008a0b0c009850f19622c52194c2c314a20d0419482c305120114009857b021e143c1c0840f0e322e7c5cc891d16d10e06144804500260b0c2878c75121e2d5c5cc86c9170d0dd66588cd086830a2402280130a1e0b0c63a8b1486530a241618317008a004c27e93ed0a8e14fc4878ef10de61d543a7808728f244d42fc86870b9a194c1c0873885870b0c1448045004e2b9c14480450a2e004a189c51715cd0b0e1618289008a004c087851710c20dec08b8a1a85870a24022810f0652004c20783130a2e0d048648471058620721a0c289008a0a9c009431386260ca437f89da86530a24022832900250c563148ace860f2ba4572894b1401016e5dc8517174d01160228cb100b50bfe464951311990bd625d8bb285574af45b083cd16b906be4648517138216820a6cb1b0f262c82022c2ab008a2b94671814d140212ecb4981af05ea2bacbd78ad685eb0c5c1b28755039e2122155c2ab05ea2e7c5cc92cd14250bd6155814d0abe016c17a8bb706fe045c50c42f58abe160416584bb0b4221ac44686f3062e3bc432e86bb0c4a1d3a165c795143d0aae0a6805b035f0e4418b86f327da07d4778853f2e361e120a6c1af029a28120d7c14d008a28040d7906705562ed43ca8bbc85570534140c839143106be0a68281035d0a7638b850f17450a0638b8a150a1e2adc41c8ab2829b0a040a69067053a2c542878b170e2e236c590429d829a0a7483387170e3232642878258853b05342c0829d1932143c14fcb9912962e7214ec14d20ce1c7c17a85811296092646d8bb684172f345db414da0ce011402d814d17b2143c5ef8bdb09761c5c38f8be113d62f520a6c05b008a2ba40a68ae504162baa0e0c2290739053656f81298a1e1c5c64c405b80b604a40a681212d721bfc8c78e5a829b1efc02d81290eaa0d940a682490382016c094875506ca0534124825b01061474490925316ad096e10483291749091e58a851d163907061da825a829b09fc18481c08253053450e81af024204a40a6829d193228341898cc10d9601141238a010b02209cb5188ab108a168450d851f0242283cbb98ce4853b05344854247829a28120d7c14d0f7d04ae2cd812b193105361408121048e0aac14f8313035e330436582cb19320a740a682f5108e))) (q (ReplayFast.packedGroup 6 0x2bc1a686c32c89036e0228b3f16ca27141558cbc81570054064804b04b6166c2b984c70156036c1eb80dd02a6033206ec599023227f4b808475102e197c22081ff0c2602bcb22844d0759036e12d804b002a166c26388c901c6051406d84cd0e11036e025825b002a02ac2cd84c71192038c0a280dd01b613e40aa80472ddd0556255857b028a005478182e9035e21c43d0839f14c5054e2cc875702d230742ad84d1099e178c1ee862c828b0054464859b098e0324025804513fa5c0423a84ab028605640dc8dd50a2a32fa055c0150b36012c263825b0ae602ac0a080db01ba13e445f84f3077257720a0c9fd02f211d2055c25b009602ac06d80dd09f208dc27b40ab84b6012c00a859b098e2324071804513fa5c0423a84ab028615ec0d788710f4202aa071c7170de212ac0668c190e1e18b440b85f717fa30ac0aa84f681575a540d086a516c900560bf825b009601142cd80150e2e038c4fe401582a6129c0558015009612ac12d8275102e05046269229028613fc8b1414184ea166c022825b00960da41c9875702d21c640a0814508ea597c39b93f9175e08141a696692c7905161e7815102ae2f8ca8941418b365baa055c045002a012c12d859b102e0da41c985990eae05a414a847501b6037427c830f02764fd49fb81ef019a4d34b4a80ab073613449f982eb27f104ee30580cc823304640a8817c802b096c0258015095605ec15683cf027611d439b93f902820ec4b86931b08b611242ea4141802a313209dc3cf102e00542b885990eae05a40a1814102765dd4b4a81450aa2055c0798613087d0ee6268882a82f7012c2cc825b02f611d406e80db09f20c3c11bc6fb0dd230ba0bdc04b0eae16640b4825b0ae200540a196952eea050409d81450aa203cc31084cf0c5a05ec13c826482a7012c12d804502a608dc24b88cd079e2b04066889116b65afa1cdd70d269908de0a9823709550c3e2b884f509ee13441ed817c846f209c2bd8236852b15c40b481410276040c0a28b97069a15440ff84f90cbe0f6c27b88912ede58f423d80410dc108fe0a18d0c846f16842ab886882a7012c12d859b002a054c24b88cd079e205c560843b2e0202649fc94730cf611fa0bcc14102ae57720b3c151023e04640be415384b6012c00a8827095615ec0b385a110d621c444687a102f2009c0a98a6715322a5c34c88f882f311d42cc80dd01b613e40bc828507621ca40be9553075a32120bcc47501ba036c27c8817002a1664bba81b92ee2544c26883ad02fa20ac3098d1282cf012c255881704b60054413857b02865dd4b4a8167004e168443887a10a2e11c454c41678276050400a8571072616643ab816902f6055c0a2855101e606e43098d130cad054e48c8470828b15c42ad844b11c5012e0bf804b016605140a9817902ce129c848857f008a1684aa0823710d21c7c95e8b71161e10f4aff8294846f5504782837916a105e612d804b016605142cd816702f2278426388c9023e046454781c584ea48c20b3c14511920c3a0a2c17f04b6012c1cd857102d201142cd80b30b2e0514266850d038a08dc071972b1bfa1d9c19f86bd27225d64bd6956b08ee118c54540e382ce07142668597028a1434384807901c65d6422580a703de58f211bc25b009602cc0b3849902a5059e2668597028a14341c7939b0e1201e406d8166838b13342cb81450a1a187c0b48755272211241d697592f5a1c24234972b065e30da0a9c17f02a6012c059825b143e07141dc81798b2e0514266850d02d21d542b99459046e37f4142870900f202b40bc42378b2e05140b484cd0a1a15cc3aa94590c3e032435e873109ea13c42df85cd023e04641f181c7089e05f421280ad047d07160a98a1f0772012c059814504b6165c4f0811f023205f411b415382fe096c025839b0ae201140598597028a133428681531bfa0a143848079079e5dc4bac88e3038a1a2c9fb844b2bed054e12d804b0166165c0a284cd0a1a0e6c2b88a1f02d21af40a997592f5a516438484a72ad61dd21cdc4ab0ae205a42cb8145099a14341cd875b0892516221ec4a7087a348440d8d28887b23a467e85611a750eae28b8b8e852b2dcc4748bbc8423319c1ba8b5e8097012c464859b098e03240b7817f052a08441d5843d171a278c58d443d808a4e5c58585ab1625084698f8b21176e08445c9429582fe0a521dccb211726206c5de43ab96ce2c3c5b7866b01721a548268c49209d0c3e50f8a19140a2834aeb8a1085ff287c5048a0d18ce286a154cb21176e252c5de404b82fe011411b804b05360aa45a48bb318ce2dba154c04521924e5c5858c6716390a6e28b8bba846f0a54013848f06a210f41ce881d255e0c3c4988b388097166c12d804b02fe08dc0a1828506220bac14a84a7053605f42a482a916de0dcc9888bb50de25eb428a83cf16fd0aa62bd82a905fe0a944868b0e85ff252c9cb8b7285d715c4007800d023e0f6c47181650aa2010404c8c7e8553096c02286f110b205f42a497ad079e146c9cb949b16150a6e0bf82950af62c845db894b177a1bc442c817d0a925eb41e7851517090a5650f8a19140a4e5c50642698c3e523a11bcb63161a2d749cb8b508373145c28a8aa480ab456427f92208097012c022817f00aa145c5dd837516e1059e27c977080ab0b045a78b0b0772) (q (ReplayFast.packedGroup 6 0x143c5324173838a05ca0e7c1672a2506be50a8a07141606bc50141c589fe12520d7c2ed06f60b1a0cccb0f167a066457a41a19142250a086c6df021a2faa0cbc65d032d06561a88898829b1a64297814c831b2cdc4c68b2a82f73b9c00a415390d221c495e87a1138a054a0bcc309039d056e2be8b6a82ab160c1d9414d8b160952025c54b009504ce1b8817a82530cd4367411982d61fda08bc1691875004e1448012821f041c11e40dd817e07ea06dc289021d01ee1c395ac8097150c1d740238ace1e6a00fc16b003d005600a802300f6011456885810096036c58f404b8046012c58940db9616263458d407b80f615cc0bc802301b6225c58b817900f65de401182a681b7036c011804b16420dfc06e8117023103762b08b1281b700540118ad08097008c0228b0b00962c7c06d8b1d2bfe22ac42289dd1409036e011804b054a2814011801515a2236c08b8b2106ee1c64586404b804605e403d8a0516365de400a8ad10ae24b345908897054e2c5a011c04b00461d7409480dd008a036c50c8b491766145caff8c9911421cac95a974b16b9036e41c802280970374011804b04162862025c3cd11424abc0ca81a0804704cc0118a1d00961a240648b9112a657ea025c07b0266008c0228b4d0252036c06e8a1d06ae2ee402d872b2ee65d645b0810b0d960532011c12900f605e42b988970096008c5d985171745012e2cd80c91192131c0259051183e2852011c17900f6036c094857313ae1b2c44d8549112e03740229771021605540ad8517168a008c1ab814d165e06345ac415b96961df459a818d035e2d7cbab87b682ab04a4bd1413381ba04cc5da8bbd259a2872099c04500f6136406e80db080204a4099815b02aa286449e8b8c82ab04cc03d804509b2037406d8401025205540adc581143e2eec5a78bb717263e3c434886b0fea1eec446815a8267037409981c52ece28620e2c13301ba055696688270f2904ce03d817906c2036c2b9812901ba011450f8bbb169e0d5c0998ba92ee65d6408586cb029a2d8c39683ad0cea4cba0a6c2ef04fa5c64ba54133853604a606e814d02f201ecbbc8581008a04cc09482a902aa158c4a5811706ee06c638c8b5c82ab0c64bbc8395160a06c440a8719098104a606e814d179a05e403d977901ba04a40a6c17900f65de41408a1c82534b345da40db81ba160406d812916fe252c5074129808a01ec06d875d029a03742c0859b070a286458084b70389036e0bc807b008a036c59f8af716fe2e0cbbc83610ae6191c5c095df0251036e03d804502aa07bc32381b10a3e2ecc581862b01b507be0aa817900f601142cd9779160a0d6c0e2c1b1033235b20aac0dd0b0205e403d804502665de468f414d96922d345788b3f096a055206ec01515ca037400a8cda81bb0054572817900f6005450084bb008a2b54bbc8ae70ae603740d88acf033204a48e08431029a133427886fb28e503760e280dd002a07bc64c871715ce147c56d41ef8af60c1a0e2c17900f615cc06e8015112e5de4573814d8a2e2b8206ec01515ca005406e817900f60054022977906c215cc32395df029a0c0456a80db159d05365f98bc7181a04a631480db8332471a03dc0db00f62c5206dc0db00f6091a06dc07b01b61c5c2878b1681b701ec0a680da823329843ca8a5a81b7036c03dc01500f62b7c08c8581053e011403d817902522d0c0e281ef1736157444b820883df05e41b08045002a01ec0948adf02322e6c57d978d04b2066417d830d235904a603d80150252284c56f8581053d04a608c807b002a2b7c0f78717025107be00a817900f6046456f81c50b021d745cc8b95097607bc95a88670b42248c0fa877d14c907be402871916ad071603d8119002a2b7c094cb9f259a2e6208cc07b1425043636f827a80f701ec0e28581025207bc086894b023107be3df812980f604a403d81c503de16042af88db055107be03d8129038a287c2af87951431071600a969300f604a400a80dd950a0c1a03dc07b01ba046628e8bb281bb147406e84bb023216042af85a110d61eec657804502f201ec4ff8b35035f0d84bc68b0301a6378c0cc8bad2112020c12789108233005403d967c81bb165403dc1af00f6037414e855f049103760bc8361097603741c395ad04e605e438b8319008a166c0fa8719098e49442878c5c81bb157c25d8361008a166cbc680dd0232470426383611cce41d433a877e8233236c08c40dd8b02157c25d85a110ce4abc28780dc80f7011400a8ad502f20c641b08015008a2b3cbc6881515ae1c7c03d41af94320054500850f142a1c5c2af82ca8343571450f4133826628220cfcb9d0a1e2e9a03dc2c315c101de03b807a82b712c405c866b132a056c07c80f5033e01645c5415b895e14d47c74025804a056a0bdc37f06f633d20bcc015274905563158776827b04f4142415396c250a45ab4145a59a2dd20a0c37d093d04665a78199160d038e3be8b2881bb57145d440db802a2b42055cb492b3a2d3a00ac17f0029012e06480aa802b005446480150096166c26381c48157414428b93991435012e05580150096166c26388c9019a083491840ab8096166c4fe84ab0af611d40a88143002a02ac848804506d203241c9875704b605a426388c90b4221a443887a10a2a036c0a083d707aa197c06681ff0c5a) (ReplayFast.packedGroup 6 0x13c7738bbc8247004c013804f022e005405a857b02460dbc0a98cd5120612c46ed414d82fe004a091c01302fe016a08bc04f0ac22e4a06dc49713e5016e0278b748027004c02d80db130e2b4a06dc04f15d5016e500801380b6036c009837b022e048c46287d9117257340278bb68247286408bc05b01b6004c091973b195e19842af814d022d048e009804506c6048c0a9973d0a2e282c4ab8a1a82472574009405b80b62ccc0aa92cd0245055609d805b8246261c0278bb70246016c65786610abe08240a6c517029a013c00a8bbd29da2eea0a6c04f173d048e0918a6d104e013c15041239022013c564882710ed016e02d8123027624f49668d008277013c59c412381a2539c08bc833009e2e4a02dc58100b6045c1438a6d131a29a208bca1100b6160408b836b03dd045e0278ab115062634564405b940e045c09e8a15024604ec0a6805b2ef2054c0f7836b0a1e2a9a0a9c04f143d05362c0804f029a2ac453c8cad155505362c08561029a0dac53e92d1103a0654523414d809e2a0c4f78cd48277013c5658ac506d62ab2091c04f159a2b1c1b58aae822f04f4bd0405b809e2a7454b8a9306d6299a027c757022e016c02283912dc601ec00481f906c605ec0b485992d3a048c18b804f2dbe178c0be8151124a18b4b624123819a5a5422a407b86c60c24091817904fe46749078c9c80b701ec5a48015029a04ec03d805b092202d42bd81170682168443492bd135a0d544f4866302f621c43d0886b111a219c99e9311073e0db40a987191675054e03d8341019a1a3c35c873f1a363d240a180cf04ae09748b181551352476a0a6c07b169a016e08b807b002a117c5a5805b027a259209dc07b00b62cf208bc07b004e05ea03dc17b02b6005405a807b035e1c6408b8a1916ba068c4ee411780f6071438c8015016a06bc2b18289029a0d442bd85990b3626340e784bb077627a42d0836d0cba054c5aa81170276216432f8166839f282c0d192a4838b005405a81af0ac60d442bd81c514322ccc2538904838b005405a81af0ac601ec1a8857b038a12ec1dd890506da25ca0e2cce1140d06be144807b002a05341a8857b0b322ed450e8a45166e1c645b0836d0776419c84885150276073caba415b82f6016c00a80b5035e143c144807b029a0444421857b0b32166c5b7866d141a2da44c689e90b422d9c32e8869022e4af43b186cb10b2197c0ad8b2702cf059c187415b8af61684435888d0f76219c99e85710b3205a402d875702b614540e241af80b60a2403d801516e605361c9871906ce117c387814c831b280406a8ad282e328cc06a8bee8257034c0fa411781ba029cb7e407b802a06e45d981b900f605ec0c6817102561a041b38a9b25d61ba40d782f50d960a245228b35022e554c11f85d508ea0d745af80cf16060b244d881dd0f3d06be0dc8a1a82e3016c0dc8b71027a02cc4e08170831b06e402d8b71002a06e45d981b9016a286c2bd83b5097606320b8c171035d07161e78b648373145c104417b80b64e9209ec009002901ee03d805b002a002405985170af6158c095813d02f62e3c258818d8b4205c643887a111c22c0a09ec12b02e201ec02d8015001202cc287851706b2158c0bd8b9b13ba08ec434887115ce4af43d085990eca1d8c4e2865d0d962d7caa98143027a17540b3817d07b20304ba7417b80b6005400488fa82e304ac03d805b002a0024059851712162cd41b7898a8257016c08dc8fd002901ee00a8bb900b600244b2405b82fe005408d826d070e0024475805b025207e4391894508be0c340c6869f26a1016e00a811b04da0d7c03d811b00b600541a08009193215ec24885a110d622341c38b491696063463d8af080b705fc08d859b00b605ec46484c7002a09b4918405b8256046c00a835f001202d4136857b00f605c41d5898d00b506be2bd8517078216820c6c1f904da11820b8c0b50a2e2eca095c01506be046c136807b016a0c4c00a811b1546057c174835f04da05c403d80b50012063428b850f10c204ac89a86190e6a1934a0886c5291235ca095c015016a143c28b851502be15ec2a4812b0976168443392b5100a359cbb88d72825714fc2a48015001204ac0dc83cf11e5063608d8aa305d202d432685171b01046e0e28717035e0a1c013811b070e166c0c68923002a224c63780e50682131c0f78319218a081406c8a26838b046c0d78027031a082a0d7c17f041a06342cd811b03de1c5c00a8319016a1c6407288c9098e07140d78a00841b063408d820b85a207bc2cd88c9098e039494890c50416036406a8a0084172cd43148aee841302d400a41ef8b36039446484c7218a25ac6278aab19f628ba0c6c17b0235056e34c88ff02b61adc05884450cba5c342ad414d8b3208aa08dc17f002a046c0a6828706b2158c0048c990af6166c2878a0715a62ccc596818d097616844f4851510d221ac32e8b2901a64af43dd83cf01ea1d8c05886cb03dd053608d8563002a002464c857b029a129c2d087a310ce21ac57287fb111a035434c82130d7209040f28ace840b12ec2d088670ff632bc5e080d50d32084c12290ac829b280436d8a1882372cdc5da84a515d2053408d41fbae963cdc6b041f581b229c20f7ccf72c7907160e28ad315ae2b3c17680d521510716bbc81c529861a6449f41c58eba))))) (q (q (q (ReplayFast.packedGroup 6 0x469a036c06d2d5503f60fc96db25e103562b785a681a31d643ad81f6819b060406880cd0e3218ec31e811703a62b0c08b871901fa035408d8a470a6e288208dc71901aa046c5198a2f132e0614514411b8e32035408d81bd030a09dc8ed411b91a22a445fa8a8c81fb045c50340d594822a1c5558a2b037a1a6406c82410ffe1c5c3ec958b1931034606687190c7618f408b81d315861b6408c83030fd609c406481b3086e28345f885310ff20e5c40e92b51402280c52b938f121229a2066c63b0c7a045c08d80d10db204642b7830304f206cc0668a6b01ca066483d40cd819a1d1ca21876c81a3046c38c863d022e2b0c07e80d10e2e033464c868f030609dc59380d518e6319206ac0d50b0625a44278af510023202068c0d102361c6431d863d022e074c561818501ca09dc6208a6b19da33cc84584b3213a10dc7d781e10e96425a068c0fd02361c6431d863d022e074c068818501ca09dc5e28a6b2d79034607e811b0e3218ec31e811703a603940c280d104ee422c0de8af481fb18f40d881170e322c9408d8ac30c7a050408b80e50e3203540a183871abe2fec4d78c5701fa35620a1c0d5022e1c642c88785295e061413b8d5f1ab2199c85041418e32060c5a8412395da02e457c411b8c7a045c0ea863d022e0e5413b811b214e06044b5411b8e3218ec31e811703a60e5413b91db1586048c81b811b028210dcb4287ae82831c6491884b3165606f45aa41238c7a045c1ca82770b2202c409187912b5615040ab842f0a1a04f68b1922909fe02ca091c0b10c7a045c21b81d528c5046e5618b010c76189457c80c902321fcc58241198ade1dca08bc3272bc504460048b7c816b0e74048c81d256a3cda044d20b240a105c004920b240a43ec41484df2669016e02d8c910da6314202dc6d10daa3152027c78d186100961a88024806f002401b40458012022200ac4010121004e5fc8a608013082402d80b5181602d402d8015008a00241048363009e045c00994a5117222ec42287a10a1e23bc78f851702222e746138bb882230054022826f15f1004e02d80b5002a011400981f9001204441c7811916ba2d84137812316a9045e05a805b002a01144138a1d143209bc4e38a10816b02d42b1805b002a011400981f9001204441c7811911d6120c5a840b580b60054022801303f20024088838f023223ac5b98b5116de2834137837909760a645b3405b816a016c1aa8563002a011400981f9001204441c78119041215ec0278a1f16c6138c5db405b802a011400988eb00b502d600a8045002607e40048111071e0464104857b11d6013c5de8b7516c602d413781170b4221c43d08f1f160d04661b1838b29fa050c1848cf9134d044600a8045002623ac9d240db8eaa046403d401581b604f400a8013022205fc08d856314122d2449b8ad4827b044408d80db1692231c59e411b8236036c5a6813d2ef206e45a5413d81b62cf45a4804f169e00547738b4102471584486411b8222036c5a180db0afe157c504814d1691044606d804f169d036e1048515002a036c08d8123027a04441ac814102fe054c2b182090af6129c2d08867255e4b4497b8ae482a7004c13683830ac607e45078a011e16353c24b81a0828304440a08563091a158c104857b16de053625d85a110ce4abc97b41418ac6174c5064111943a2ed4088817f12a9044608892ab16e504f609182090a1e0054004801320ce067c5098ccb16d205fc5cc893715bd048e104857b002600540fc804f143e2ef42b18359016a048c4f485a1072a0e0c136835f0cba219c0bf822f263e4ad499e976301a61a3c0b94123809e2dd45de85630741046e104857b01b6424408d8123027a05040bf84a70b42219c9688add131a2b920a0c209023604f4848857b094e168443392af2b961de434a8b6e827b08242bd8a11131a2862091c11b17222874477886710e24b443d08ae902fe2dcc1b983b71609046e027813d1779036e06d836100260e0c00a826d2b5a048c104851701b6046c1048b5f2e7a05fc57341238412145c06d8013002a09b4bc0817f0236004c136978103f2286c5d98ae709763c2ca3e89c08237013c5dd40db8246053408d8015041208441ba83730afe036c5058b5d29da2084481411b829a048c506811b009e0054104850f081e2da445c94ed108a23bc5b341238412143c0a68015024605041a880b725562e620a0c36702822da2091c517029a013c5b882ff1dce048a0a6c14d009e2d8c50f8b7506da013c00a82090af6145c2878bbb173e53b45db811712050536027801504120d9c28b850f17762e7c0a0d1570cfa04ee33b85c8824727040918bb281b70dd45058b570abe048c5ae40b5809e18fa013ccbb272e3542009c01302fe004c09d80db016a009c00a8ee70282053405a838114da209c48340db816a16cc46480db14ce241c536413b816a04ea0a6cb371666158c0914141816a2c9a06dc0b50b66036a091c57f06e6240a06dc57f016a004c0138b2706e6240c59940b5829a02d44c38122816b2834009802706a2048c00a80b502a6056c2878a13104e0df434d96e902821f1c45980db141d056e0918153002a05567738a1c82a7239c5084123802605fc00a80b50af6004c01381230ac6016c0a984a719a904f6027875d027a32642bd8b93131a2eda091c123002a) (q (ReplayFast.packedGroup 6 0x19bc19781be877300dc0a5837686b30ee4175835887d7118c27643599ff60b0c941435786b2042c1ab43e9a2c613fc91443e182c6064a1eed3eb00290f562728ea0879b0ab47d443cba08e0b4482543c79fea0b1c7fd43c3a00e042c7fa43c1878242fc16590ba87830ab416890b887770eec857810b21750eee16382d121650ee680382d11ff504460889049058e410a088c2d102210ed6ad4955112910ece270874126d50eae05483aa8763013483f43298652578a1d7c2af02490eae233844e874b1fbc42e43a18ebe08dc2c7846920ad0c9e7f182eb245104d609a817e82e705cc98a83268737163c9c84397808e0f8c2dd94b4872707b458143858c0e1cf41c2438f846e1f121c5c7430c0e0e160bf9415063d0e0e26e93fd262a05ca1a0d3eb0681095e1c4825687031afc3a8427d8cf617f43b6413784fa04da1bec6cb2b52016a0b5c16d02d620aa1bcc313055629221bbc5412ad61f120f0ca0d03c228721bac02116090dae25986672b290da62b583c286c346dc16391b086bb0d8c117435b9c2216b418d4359a4320b1c911435785a24852047c401011d0d16200862e8683100431941838802060a0bfc40102fd05ee200817a865710041e5432788020f1a0bcc40102f105ce2008172863f10041f64319880218da011c41900450c4e3158022861f106c011408b8116008a183c4a300450c06250802285ff12e401142fb8826008a17ac41f00450bbe28c802285db144401142eb881a008a168c40b00450b2e20480228593101401142c78806008a161c42300450af62108022855b107401142ab8c4e008a0fdcb3103f509869ae826080f3182403c42a38e2e56020dcc423037105062b981408097156402541058a0e04120d9c337036506be2f881ae808b0a8c02241718db20112079c0d101e504ae09581708247048c50142a98822008a153d501270d0a9699783a50ed90a8605995f919310a7e18892c885030a0450c429d8cd657ea14dc69514990a662339390852b427c7ed80ef24550a1e311807f08290a166348c65178a1e3c636428187d22612106c20d0327064c221802284f712b4011427380ea4e14a93846327210986a45948f04c109c61f5802281c71104071426f8b1e13343af932b117d0976266948c84b719acae442598712010c12bd6e300f508de2a08daa83fb282411b8b40823b047450041bd8b5a20aa0b4c70d00450446820810b882e008a071c1fd004500960de80238222008c5c1802517021b6459f825915b606145b280e3170a1c645a989d10e2e2dea071c111030a2d945bf8023170600945c086d929362cfa012c11100462e0c0c2818116ca2b6c0128b7f10ca2de428980e316f503fe26b8090804b04440c28b65167e060456d825b14e9008e0118b65030a0442011c25704ba2e14011836d0e562d4a011c023165209745c2825704de1c5c5c0402384ba2e1412b875d25b61c5c5bf8b8100420e740118b77103e2de495e802504b62b6a012c25702221cac5a984cd16fe0e443ab81690e062a7c9a686cb021603fc9da80250cd22cfc96b8b1084df095c507875d25b604441b793870046207c5bc92bd04b22b6c48f852d193e244c365892d167d097612e825915b5097612d93e284b30604088425796f6044412b818115b5038e507858b01a62bfc5c182590fb222e46bd8b85256a207439587eb16a613144e28ee7167e024429980e284b7207495a82599e6e283a12bc58706aa56bc507425587c6274c1f04079a272078c318404f80f24ca2004c04f030a0022027c00904aa060402742559aa6330c1aa92d914fd09261978266848f1aa47aa4243a40e13fc8a9405b80b6090c65542458b7e115a121c75d00b6323c36b8c52848301444de423f846e2d9a028ca9f00a256a211ecb3d16762d3c5a68379004108ee80486ad201508de05c8090833f137c0cf42338cf6251a115c047286d084e83683e1008e0592108c537166908363208c830c8d082e1058fb521260774841420b84163eb40ef8faa841707ac45a41d583aa31a2104d0c703d64222102d1c12d125e547e641fd83fa107c20e84091ff1020604083fc83c30d540f041fd8fce108c206927883ab1b8c0ea41f5a3c6077c0a641ef865e5c520d8d537057a17dc0d841e1931e1fa20eacca7194a008c64641d3861259520e7c87902a227820e2c591067607e40fe8cc6822b0cac18f8115048506f66b88419081a48520b3c4bf01a902460488ad10302059a048c167037a2c3c0488b1d0b1628140698aff25722c7c1a881c48123024459081d3163502460488a050b1606f45878167039e2c241c882a301a62bfc58f41cf837a2c3c0e7816681232c2c0de8b0f14ea024450241cf923e24541a78fe905e6073a0e9d2cd1409073e4c08b0c838b1b6458541bd830a059a0adc16b16da22b201bc03702b506e63a1817283670d1403a82b4808b01140ad41b180a20f9a0d7c435008e0f920d1c623046506863a18194833f105c414931503050666266856f0eaa163c4d0884d1846156c32888128013002442f4195801220b20c1c0090a4505fe004852882f7002425e4179801214820b9c0090a55059e0048b1882b7002450b414182421bfc27a411b823605040ef916709fe491a0a9c1e903c6465a0a6d1fb238a076c92a41439d9a13fc7b74141a3ba13fc8a3411ba26e) (ReplayFast.packedGroup 6 0x1c5c22a8311062e06cc0fd824884bb0dd457c424996922dbc1148b9911ca2ed20fdc1fb028a0eaa0fdc39f103e4af44a8839f103a4ad40fd41b39422286450f8a0d06e606c60108a1c821b0e6406a81630732043432381b30326415c1bc825c821b2f940b18181083e0ac40c980e30bee0fc406886830ca2043418484fb03620de41eb968128b106c634483630bee1a0c32994af1d1a0f9c67881b1100e232c13b410d82c60ac40c985f70d06194ca578be501a21a240af8181083e1974ab2844107ce201c08682490446128418d837d01d2529a124c24919e11286111831b1f46529a086c41f021a0c6a24fc49f05960aa490a449fa4420b1c90b445988b20ab4168927a88b349fc165928c814f11645c64037814e00da0a9c153006d05360a68036818f031c01b4411882200da1d0c3a1006d0ca619480368933333c01b438f871e00da24ac7c5006d1246a01803687370e6c01b43b5876a00da1bec37d006d0a1e1438036891f4cdc01b448da37200da241c949006d11fead8803688f7159401b4237846e00da12ac255006d0906120803688eb21cc01b41cf839e00da238c789006d06660cc803682cf059c01b41c5838a00da066c0cd006d035606a8036822f045c01b4119823200da234c539006d119e561803688c3267c01b445f8f2200da22dd0e1006d115eaf1803688ab26ac01b444f925a00da222c7eb006d1106ad48036887f50c401b443d93b200da211d5b3006d10869ef803687ab501401b43c3a80e00da181c303006d0ee68ae803687674d0c01b43ab90c600da1ccc58f006d0de62b5803686ef164401b43698b2600da0c0c181006d0d2e25f80368693169c01b43438b4a00da19fc5a3006d0cf62b78036867715b401b43318586042c7ea430d8ebe00da185d3712de50c1e03693d485ff01cc9944285850a28f2173cbc909662f3a02dc2ff00b628420b4c43f02d10b6e08d81e903b6453a16ac9f7073238b215bd16909fe492a159c1e723450a968d182a5147d0ac65f2944a854b076c0f38fc884ff538c3bf427b8586488a0fac7a7002907c685280ef245d06fe82e80ef2201061e077907b213e429482e906903d6170a0c2c7df0029029e05680a7268505863ad834906960cdc1858635056d054e26a87c4821b00dc0c2872b0d4e00dc0c080e504ee429c91c828101a604320a6c3672b624cbc35f8cb280b709ec17f8a1880a307d40a9814c80970b0c1568fd88027016c01b818700261c7c0a58ccf00a22a7c396935500964d7c339801702c2118c021839a82c32a7cad480510b1e010c0f8405b80261c7c01b805b02c6108c0ae956b0c8e05840df873d05a2492c1199120837f495c1d9912a82c34a24168929a80b7052c02d8161037e0d641e3822b2611058602d818702c206fc1ac4161a6ee05841e341bf8e5a4d7a02dc18700261c7c0a5800d00b6057c66c872d037e084c1ac89d926aa25020dfc27f26120f1c9aa85e7037d016e0c380130e3e074c323800d00b6084e1e182c3004649ba02dc9d912764c24870835926aa006c02d900d05864a6a0c3c14b083e00dc2c7875f071e169c396956b0ada084c9af8187001a336412a819285330bd416582a91fdd09be1808307143108ce270936a8463491c0d7923c83e341b41f183b909d907560528ace836706cc7bd82c31c5106ce17a82ad1c55004e01b871f0296163c0d980130ad61d7cac881850e4a1cb44db935526be003402581650242179c0ea8705133630047a180430e561314451823105ce4fc419e81f084630d0c46581f1853209dca31842083ab4cbc11984c4809713342b583090ece057c1378368802706cc0c0871f00960c2418695312c2e506c00985cb02d1004e3469617283654c49af800d2a064d7c15f93550ade0ba439582d505b6304419983671bea09e44518267234633fc009870713ca0b0c7d74013943228dc51c8a21002607c451e404b8366060438f814b02ca0614a4282a502d2064c9aa85a50e4a1cb44db935f19b20ac415989a712663d0c19d833d067e516402588bd267216f41d5823104ea075491a946306f10a963f0858f054a4cfc66c93330f990a962f7850d0e4a1f342a082a4836706cc0a5858f02c655ac28685510e5a1c9466783770e3e0f54119932f054a0cc419785fb05ce5e0c98d43d58296163c1bb84c50b4d06ce0a5956b199e1c7c346956b0e4a084c396858f0b4e1c7c26281b304664cca0d9c14b0b1e14342aa85510e4a0c240ae81b3199e09fc99c83d51a2217d4197970d2f0619ba211c30902ba249c15d832f13aa19ba063c481183611fc22480c70f8910864788a36883f061401b441da4ae4914164924a8837161449441f583ea46aa20cc589115d105e2749532882b35ec34a92fc88274dc41a2440798261f7c20344118ada52a2207c6110c86191a17fc2ff093a2e32206d21f058e48a21e3c3c705d6008c932440b88163fc417592608817008c1638ff688135164ac0440580b2023a201c7db09da16ec1dc801726bd10061a992aa87fb2f145e78bd32c0e2f2213ec67b07b209f437d8bb10c010e361c68044877316f41ec844e86a70d4c048418787fa15042b583b9030d0ff627583ed87da49ac17a8ff487db0aa4011900087731c246fe42138a82052c29f80370e3e15b4184856b0426143439685a50772064c184827f26aa))) (q (ReplayFast.packedGroup 6 0x26ca74802905821cac38f81ff016a0274a4c82bb00121d0c303817f10aa4ecc18f800100d2009c3dc91c1228244fc35985dd007d009e866830521b9002627e80672252439c3a08291001235546938723004d019e033913d238a01a407d87410269019e147800b230601863a084e11a81002e03480fb28ce062401d800a80a3055c00181c700c200f40018157038e12640d7816300260e8c8ee82d123c100f60ab8003038e12640d78163007a014403282d124ad01960ab8003038e0182028c03d0c1e01ac0ab8003038e12542a08499035e054c0ae841f09fa0144219882b063e02d441d883f28164dbc3f7817f0e821d0c03282c510de519c0ed91032252439c0c7819b018d019621981c7092a150424c81af2306063c06380bf04f2456a028c03d0006055c0e38499035e011c0b1815d030213f400982d12dde549c44082bb00a2436489e9183051e076c2654051857606ec162806503b601441ff90e680cb0b14b318a3b1786034c831403d8006055c0e38499035e011c0b1815d030213f401e806500265bbca9388810576019c03c911d236e4a040ed85c280f30b140f1941314762f0c069906080cf43548ba913b22f2078c2734065807a000c0ab81c7093206bc0a9815d09fa10cc41580b500ca45d48bb87430c12078c2ed830b02fd019604e8433031612542a08499035e13f403382c500ca447407d9467026a1f2c3a0878b250200ec0c780c7074e46da032c74322720e940bf403d82ae000c0e38499008e0ef40b1815d220e4594118803d00c310cc1c7403f89c21cf42098182807b549c44091a72492077c2e140398732150c1a4403583fe2354133943504f100161cc83488007000cab5800480070014039815702c605740c084fd085e026421680b5000600d401e9109221a114c01c905f00c2030c04482072216177c229821d21c65b3401f882f106a22143cb80e7034a443c9ed8cd680c30f5480c80ed142100e6886910b22121acc18383d5171900d600181632489000e002842d016a05ac04c842f02ae05740c084fd000600e493783ef00e613f43a1817f10ae21543e1937d259e1f249d48035236645bc07d913923d64e344b082c124e2519c14984e10002044a01ac4fd0e8605fc42a87c9259e10b42ed80350d5a1acc032916b2272479a01ac4fd0e8605fc42b937d2752214443f88550f9210b418c834503c616d43028065232245248f691d101f659d484780610262035c191803520520874061406580e613f49c682c100ca59648b893db22a90196032909920b64872032c1a30b3a42d201cd115222e434c88c86b30e86176c03c817f21de214443f83450c0a43f42ce911a8007001421680b502d6026421783ef00e605740ab818109fa00f403287430bbe05fc42b8851265a4df443f94df07ce1294001832b26ae30cc8e0896121e5000e27e874302fe214443f94df10ae220c00080030072129c86b90f329b604d2253c5df0d66114c1a285b10c0a19c410380c3203a40549ed90168187030c06480a90919129627e817f10ae4cb42ef912321ee43a486d9023271a258480d82c1225a0c1c26e906506560184001813487cf177c0f496cd007e069418c8451040e19ac06491232046406a032c15d09fa055c2178099085a02d4895803d89be067c01e818310ae4cb43e1832b0bb217ac2f29181095a470a002c15702ba107c27e83e70132129425384ab00ca137c0cf803d0306215c99687c3065617642f5800522ea46dc256c4ad2901001601e84df0306215c996832b0bd617642d4885527661f0c0cf831f000a01a4a3f913d095b0a240db4065a25613f43a1817f10aa21449d9887f29be4484303831f00ca01a48689059219e093c13b44ab894a49bc25383e709fa1d0c0bf8855276649940ab84fd0c0e0c7c0349172894f12940b1815d09fa495c888819f248912960ab83e7092a15041cc843706910f9e46e845487af0f9c15683d687cf0f9c16582a924c50f9e1f3926688ab1154163810b2505128e00780170135128625082c702164472250d11705a2444a24ec455058e44840ca928289372b7c0698a7a833b0a4c0ce4455a4ca0b4493743e7858e49e21ebc2d1021649821d3c0bf27810d4e1a9972e821b0cec0b692ec816b0e640d9837d073202d418683d6816b02d420f8b67083e02d450680b5083e2dbc1d3841f06fa02d4086878f16ea1c9ca25410d883e02d40d8837d021a4a3c5b841b1836228442548b8c8363127424d8a18816b0e9c1be865d036211c405a8f370fa64ad495e881d09b62ed45dc839f0f1e0bcc5de872b16c102d61b88693016906c60d88a1114321974b038a1e8363284450c83a706e211140d843a7874e060457583e70302107c2228ad915ca2ba456e802106da1cac56b43e7873206ca1ebc0d51d190e9e1d581811402060457283730cba57521bec181083e19741cc80d50e2e0df41d383d7181230b461a83732ba90f5e1d38717073203545de837f074e0df41cc80d50cba57545da43a786fa107c1eb83e712560e9a1f3c3d706fa1c5c20f96f516e90f5e38b818115d60eac0c0865d06e623042b3830d15bd0e9e9668b6e86fb0e6406a841f14321c5c50e8a0d2eee287a158c56914020e9c50641fb899a12420e4c157073207241a4410d873204340d9c33b069104360af82e90302107c1cc810d01aa) (q (ReplayFast.packedGroup 6 0x475407780f121162724813423183ca2c020c5c06b009610940c2813d0e76476c00e921e830b13ec38f948a8097036401d84c50095036601d80d9030a0b0c70c4185807603640c2804b00d6062c70d80c683170b0c06cc03b030a0cec03583d307a208c406c83ef0e2243b40688f330316516206cc625007601ac118831705120d2c0c0873b29163a6c3f2826923b6484c8b18d23214e18249cf80d9144108c601d862500d608c41a58e6b067600143f2828d269508c601d818500d61cec3128317062213ec40691a319fe17847f191db058600c40e7c60900ba06f61ee96f2830b1894198810d8696064a049c37728f501ae01d810d00d63f8c9098743072501ae04984fd0076189403580e3069605a40ac84992a6e468c30e813d006248a4303805f063e20dc00a413d80763f8a086c03b0c4a05a40868317101a468c035873b0126178427e817f10a221fc09e81eb1fae33fc38f8749271a3f8402b8384827b5bcc3039228821b024c38f87170e7600ec312806b01c60d2c0b4841f03021d3c38d830526b60d0c74d8285045204340e787732a6e032409191a31f4e3b74817410d883e0a1414d8b00812700ec312806b01c60d2c0b4809300a62034086831729c21d3a086c10d083e02cc1f48b0302b21d0c909410d807618940b48093101a038c21e85ff021a3f5c0f2817323a5043601d862502d2038c049843d101a17fc20f80b3021a079420f80b3007613fc09e8173824208c49ad862102ca07dc18b83092ee904f601d8cb91d35043601d84ff1f7605649ad8e9a8127107c05986250076468c0498cff03d63f5c27f935b1f75024e8d1803b0c4a01ac0b480e3021a081c09e8fd700620b5c3f187ad012600540038059205e0ec484d413d807618940358fe30062017c0c282d6821b00ec312806b01c60d2c0648123206d00ee02a8497007604f4086800d013209ec1fc8356827b071c0ab841f000204f2086c10d0076026c0398356825b17d41c0410d8076015424b834480ab04340b1803b02ba0154195842d083e055c00080b30486055c0ae810d02c600ec02a832b085a107c00080b311da0ed40d0922309fe456a02ac10d083e10cc214815700020154059410d8076107c00080b3283a043491184ff02ae456a086c001283a0b44914403b883e0e9401d810d074e0e8a086c4fd29ae055c4618054807713f4a6b84370076055c02a403b82ae10d41c7843709fa535c0ae803b0c7a17b4b4a8245025a0ddc0d8894d021a06f201dc3b500aa184c320873b0362137c228833b087e11ec2a5847d044e468c01d8172876b485427f9154874f125c21a8232874b000405943a3892e0fec24f438f82ba43f420f82a9085e057400080b302ae23b21c5c193068b0004560432ba42e48ac90481a122010c2e03e8181029d00f6185811f007907860f08a0086372b3c12ec37104b90a6e501837517924b346444137943228545108a3b149a28e414d8136863316fcabc430b83f60f6c01e4135826a2402183c3170c8d0c161a584331d7e059217dc00111ba084a170d519078d0a4e1b98c150cce30d20bcc179262a0caa095c29302550b162fd84212a0636cca66848129c10a4e14981ac8577055c08d4255883e283211fc23f1419082e102825504150a661e582cb055a4122149cc0b14d50a4618d816484f700040c9425581da03bc1e641f183e23f82120c807199a523a119c41f2ad609bc0ab8001185602ca118c4cf0d7e120a0ffd27909fe45f20efcfd903d648aa0ddd17f05f646120d3c61126c106965218a4b0dae28e20c7c1930696084a0c5c449089607dc1fa8028826b1a5434c8b38826309e44698276822756241da40fb867624e2061c0c301f604d4098818b0226063a0d1d5270442303c2209580831f3e6c17a80c72515044e0c580c301f604d47cd979d267e00340899308831703ec93686152f3a030c19d81351f36191ca2c81538e22112404381f6818703ec09a8f9b24e60fdc1cc80c304aa003c006935f034e16ec1ef84e5048104d67c48f610be21c4a098c0fb1fe6400c2f88615026239bc1f141318be238bc7cd979d267e00341f281138736118c18640fb85863fcc1568fff1c5e3e6c06bc509018e035a073c34328b1035e30f958101864d7c0068254818f0cec23184088187100c836408981120bd4175927c81133fec165900080f3021c323406b80d60bac13d406b9fae0b447ed40698eaa13943b64067867a4cba032cee1087d018614c840a80a3107c059403f822e191a01ec3990e8a141c0864027add22cca004c96b1431000e51d8c611786315c4958c5e8003000c0ab81c7093200242198153105602d4009800100a200f424a84d30aaa154c0d7816302ba13f401383a32e0e0b84160871f03fe526415d803f236e43948de8743046500fe01f911d25020a3c030403f8e861ee40f4911f0522314a013d1f121e2464c3a193a926fe05fa009d3c12a6e02fc20840098002014401e800302ae071c24c81af008e0574009952711020e8c8c991f3229647c487881e90b850006028803d0006055c0e38499035e011c0b1815d030213f4000800900ca5bbca93888105760b44849919523f60a3c270849a8013433c87a806907160b42000c05102ae000c0e3849509a615542a98499035e054c023816302ba107c27e8aa900e20e8cb8382e105ba) (ReplayFast.packedGroup 6 0xddc77f80b30c8e02141e084590e66095c095828080e7010403a803900e617fc4069527278211bc231846d02420d8c19f8081013e058c4ea8157013619cc27295be813f0b341ac409b8002309c3994085881e1a9c1ac825900020cb2040c41f038a08bc13b862d08ad01ce01c83c71186115202ac41f04ee1032020c055008200ea01bc0372575010602a80411186184c20f827900e607dc63885f1087d01ce2de85c5089227e433c94eb0272123202ac041083e00e419d8055030201842f8807307a611ec002854d0a9e0ddc0598ae30c762e243a58739010a0a9413b8279071222b44fc823100f650d4b3a8103010102163a5935b010a468c12181e71fae13fc7dd4085883e09dc13c825113f101ce01c808900ab01041a582cc808300e402a804101c611bc0b4404182ae107c00080b302c60154020803900c601c404d834b08720f4423c86212e0e0d1c0fb950f27b600ea031c11b013e018a02ac41f007201cc00081630166015404281570236027e0f481e30a7a464a042c07302c6000420f80b30576107c0398163000202cc0ab806380c60b6c0ed84ff23e1018e8db84ff2279015601c80730076015401c834b08720f4420f82790c4208c202ac03900e605740b18001083e11440318a1906260214038809b002200ac0238111083a0f5c2508361092e0a3c0c4805504ee09e40c093db049e081c4fc83bb013e02ec3d887b506461f8c0d481c30bb245b40fb81cd191502160318a190626107c01c8073000202cc0ab8085060207fa042c03900e6058c042804702ae5bbc2cf806314320c4c19f80e8810b107406081e903c6464c164919080c700e403984a30002055c0c092bb00c6125c19f80850626015405a80e9883e09e4773803900e60004059814302ba058c19d811b0182590c231871d045a07bc19a85e702621c2c30c874f0e6903061b081db23e20b1c8f440b5883e09dc000815d00e2167431094e908ae1cbc39d849c80c7058c1eb82990782018c02380ed29b23092042c07302c6037c03984a303024aec0ae816300e253a420e83bb010a0bf424e4085883e034c603407381c60d2c1ac4039816a03a431180c1038e00e40398085003502d620f803901820f440e38073010a03a41a5833b03ee08c4224810d016a1202060c03900e60ecc05fc54b08f5021630a842707660f542248b89289501ce01c834b017e03a4039841f0182064c23c846b07a20f3c306827903160cec799810d050e522c03f862309f63a0c1698a53010a0b3c67781f7068e554c0be834d27aa0d3c0af81d3053e5b748d181df027a061c0488bad15064aac53b4187830e06fc14a413d94322d2409e829703e1043613c8cfe818309e40b180012916167a05fc41f0072109c30a807301d20d2c19d80bf03ee4a8413c80c1016b02d4a4540c187f635da05fc34b0bda109c21f407380720d2c10580730c2a31c421f4073841602fc06080e900720d2c08680730052107c0b1815d00020604a4582ff12f6167c098822506722534443410d8416043401c423785aa334c4e681dd1e0d082e0e380e90072109c19d834b018202fc1e8846b0416089ea45801a84170e64b9c83f101a2259a074c22701d2066c01c820b038e028e0518a2c81d3089c9e0803907a20d2c11883f301d108c619d81f718e208e2074c2270072082c0748c0f101a0f4c0e380a306960c5c0ac82311b6628b2118c41f0676306ca54835b0051089e01c834b04160f8407441cf8676073a105c34b0676185421385f303ee073e22492a1044e123a074c039069603a4214838a81d300e41a5833b0326028c1e883d3278226d474d94cd2bde306cade89a501d106d617881a3073a207495a953b15ad068e1aa8b60818f087c10e83d4818707dc4fc81b4807356040008039042600e417d979c807322540d180c30c36073c063820b04620cec2408039298908c60e3804329924d544f394c507320cec11b855a841717fca9394cd1115031ea58800d298a0e640e39355018e10f413989b52a52303c22040c78a4e071c9aa89e7018d030e0d180c3041656049aa81c713ce3d0c237846d08c6520c0f783a9026208b460285bb066e0e6c1f28181100d082e2ff8053036a27e4074c61f03ed030e0d1833b01d2030c2ff94cd2b7a0d22061c0e9038e4d541028043055a0bd48029581038e0ef40619355040a1abc4f383990a06187c23b82bf04162862074c1c726aa36cc102865d01d2560417a81c7055a38b41d041a3838e4d5467f9355038e068c74d41cf8bee1fb20dfc6b31fb9062e0c591a303ce07a47ed418ba346375c7e940618876018209ec1bf1f7104963c1804506061cac00081690fca0a4206cc15d024a05a4007906b28b101ae22d84690d0d012e304805d2de64fac04740318e76189401d806b01b2012c09e818b032608c413d91a319fe17840188a03039e091213dc80d00a64f042ff9537062e53841b184210242113c77d84d12b7e0c2c0b24231846200ec312818b032604f406c806b083e13ec03f8623050e028c14f82c103021c6406a91a303d600c413d86b10d660a2450882b114950a2607784b305ce560c644427b8e764824aaa87b9245e3afc8804231807618940c58193027a012c06c806b083e2864118824509f60a1c05181810e3203548d181eb18d22f3c654892b194d08c6118813c848b)))) (q (q (ReplayFast.packedGroup 6 0x1240e480511856019402d4047809208cc024804702ba058c02994e900e2015406f8639177e004a02ac43d270a17fc406801305061bb483e40538092590c1a1800105420cfc0b1815d098a118ca0e8053087a275426c8043002a0bbc27f82b71eee44848fa8055033a4a22029c04900021314a0e84632c860d0c150833f02c6011c021801529b213fc0298f7700aa4a22029c01505da0bbc27f82b723ea16bc8df404f89fe42f2024c049009702241f6805700964a4417a900680970b0c156900080930b341ac801d0426010c06b401d9c720b0c7c940159db63b5c00e917f002a0d2c0249185009645ec30a93770c8e0fecbce800d1f7a0e640a9939100464c248b9404b803a45fc00a834b00960bac7de404b8092461400e88c322fd012600e917f002a0d2c08582d1058645cc8bd81c71f79005602490df002a3ef40259185003a45fc027843322e606840b19168809300540ae8fbc802b012c8c2801d22fe020c024816922f6017486f802f002a450c21e85ff00a6126402f918b0bba1cf445281e5036e05cc8a8405f8096461400e917f0106012402e8169002a450c1108164802b012c8c2801d22fe020c024805d02ca0ba486f802f22f6017c303804f1db23b542f081eb1dba005439e87a50516462c9d99151063e13f49fd405d8096461400e917f010601248bd81691d7e462c39e805d1dba450a02ec04b230a00748bf8083009205a475f918b22f617fc02e888f03da27b48b4405d8096461400e917f010601240b4843d09b221f49b781b9181e45a2027c04b230a042c16882c322e645ec1cb8fbc809700748bf804b086e1312025cfbd003a45fc262801d22fe10c48b9804b0c26508c8c593fd09ba0e0c418873b0e824dbc18c864122d2060c2f984fd22861cd40ee82d922a1012e00e917f086245cc215917b00be2d1ca11918a803b06c400e804b059645ea025c04b003a013c8b9849700af4cfcbce800d061a4c22025c01d055a461200ec33b009e45cc24b807508f60ddc1b4801d1f7a0f148bd848920ee4aec243918900965d7ca54404b8c324d8200ec45100ea013c8b983cf08f60da4030804b230a0ddc2a583d30676125c04180e3291601b48a8805d003a407c240802d011e1e943d492cf103220240bd86991d2e462200ec6090106013c8b9903b003a461c86f85db0d660d04242404b892e01dc8c480571f7a012c0714057809e45cc1e2917b00ae59d48b14077891641dc8b1804f22e60394127823522a201dc7de83c5090e45ea03bd185092e020c07889f101c6407c00e90de80c3013c8b9842722f601dc0279173079e06bc7de847b06d2018407791632cea41da030c04f22e611ec1bb81a700ea273c22d918b092e56f41e793010d4e507c19680130e96458c0cd81a504a22502027c2a900fe06c403a804f077a125c23d8061087e0ddc4b781a720ee122c8c4407f8362013c1de8497085e11ec21f917b06ee069c03bc4872311015e2449076809f125c0dd81b100ea0ef4560404b81de013c83b40499f7a0b0c1a1842522e6012427e804b203e00740cf90de8097012476d8ed728b213f47de842522e600cc1a58077001e02b4036907700b203ac9e1840521be1eac9b7815f02fe1d0c8b440498c3e3ef4212917300660d2c3128ed71db6522c9a49151002e015c30481e507924f0c8c590df0d7e007420b901f009601dc39d80930ab5007603f801d22a2522c7de82c30696012476b8edb018a02a4073407f8c4a064c7de917f03620af403a8479230e1acc50c80ef04d241da00ecfbd05863ef42129173003a1d0c0af916880db3b5c0f581ed03ca450c8b4915122c601fc0eb404ba30a45cc2ef803300da01fc83b915101d60794025407ba8b24d2a03bd06b2c1e46248c386ad014d01d61cc847a80e71d5449d89a308b6118c02ad3ab0bf6156c272878680830154168804080ab38ac1758f6c80830b0c71240398c9e04b201bc4d10921001601b80130632038c19d8005044d00de00985bf041a0f4c01b95ef299a56f423d4037802616fc10683190146038a009c039008201541a58181002610e403081cf0be655645c4816b006e297c03d80c727720992009c0550696010403a80390bfe014c40693c106c6004c06e8073046201dc071800102c6057404b816b0f9e41f403d869704ae2aa430c873304ca02fc162407b883e09dc01d407780aa0d2c02085ff278201cc309823080e701541a580410bfe5334039803b00a6119c353809e80e701049e082190bfe5334009880d067601541a5807504ae01dca9a923304ce18b40394077808217fca668055069600e403b803b01c501de1c8804100ea20349e08257067601541a5843500e7001452a401380aa0f3c02093c1101a014c2ff834b030201d401c93bf01ca01ec0fc807301c601dc040801301c24b9c04283bf0136097c04fc9bb0185026e131865b062e05941d789b31c3102160fc833b09020d742ac8253055e2664ac4408180aa0d2c02093c100e626ec6384073867601541a581810082025cbaf936d090236cc01d4055808201d401c80551f620f1c40693c103024efc072807b06b2549c406818102423ec4323830711ae044c0b24055808200e4039808100c20f5c02a89d5081e191caac8a5904ca256c4ce408180e6010401c9527101a4f044df833b030201d420f8349061a) (q (ReplayFast.packedGroup 6 0x2edc0108bbc803f30a409d8092803b107c50683950302007c0428025143e00fc033865d003a284420c8a18804b00fc1b380bb143d007e0c080250e2e285438c803f02e200742228a110082007c02e811d13a207f2020c715023100960128a1a807f060450c801d14220e540f0403d8caa1a82012c181143200745088041004a5824048402580820e5401e8085143200745088021143a1d54012949b14110096500803f007a095c0124041807a287a01fc03d1402286450f8a072bea22ec3d096d4807b286400e8a11140200fc01e8395003a284450c8391008a078201fc0090e76280450c801d14222824055835105f2207c41192bd111a548450e8445092e59ac5038391115211a43478c97012100f629b8a06804b282c1798247143d0076004847b00f2017c12a83950676007401e87170546031422a8025010e045a01ec05f007a007419d803f03f6191c0ae8212807f031432380d6803b030401e83d900ae0074021803e803b007402f403f80be09541ca80792b02010401f82751e65015e0048463007a0f6402f875707d6027c50a804300ae01d4061405784aa01e41ca805f007a01a466e86250c8e00fc38c80570ff206040b280ad024e05d2034c009067604a4222809b08da118c034409b8676026c0cc80c48137026c06380d72f3a00fc01240d7ab0205a2063c7170c8e063a01ec03d008d0316a0e84550c8e184c22f808729d500f602f80c52abe055c01e402584ea009201ec0090eae0cec08282cd0079031600087e5018900f601e80e2818b017c38b864706b1010e05f804280f302fc02f80c1092e01d406286250c8e01e438c87170ba2045c50a89f90d1e09543fc80bf1dce02d409380c7030202b2063ca192a76564c3eb4075817e56043f28074818b02fc061c04306b1030600481b2817f002423d40ab9402286c53a8a0880bf060450f805f04aa0e5404280bf143202ac6bd40bf801211ec12a8065143235ec45d87a1116e223434a826f017e28c415586b50cba5ae465b40bf80ca02fc12a80651432030453f9397137e0242060c39505de02cc4bc8a08817f095436e8a191af622ec3d083b7149102d6004847b008d0196004833b1c7a306437881671cce035419a867500ca119430980f280bf287c02f80b504aa02ee2008a18816b286412a8d7b11664af45098a092852055202fc181143e095450c805f016a35ec45d87a11e3e280a05ac2551432282c5019397002602443ac8256815b28645198a250d3209bc153403d82d20104a91401d8696000438b8757007a1264323801c80eb01d402340ab91761e849f18a1c8153002429282b4801713fc00540a783ce101a011c3830045028e21c83d6813f0de42dc409b86f209f204ac41f16cd024e19e8974811f1b0420b4089864a0452042c08506fe0dc454e408594520dcc51a407196e2212c3ce933d257a22dc444807101122dd434a959d010a0c74a908b7280e32c9c0388699010a2dca044c391011202442348b7306d62bd2044c07f04b5021619e933d111212cc12d8091268225d2040c3ab0e322d443ae871719322dbc2c388050fae1e74259844701a633142498b2700ff1a3c22b4071913e2c9a013c71b01a1002620f837706d20024013839901662b9c5008ad915d62b94ae784a925fe22ec3a19698804f00241b4837715b22bac57292ab06a22a840b88ad4801301c41bb807f02660e64059836901020024adb87d91172009a040c081259a01c2040c07100fe085a038c36906ee01fc0998579035a05dc0388a0d0502203c539407186ee0da403f86a701ca2ce40388bb680ff0ddc03f808106e22dd2040c39906ee01fc0598549143e2dd4069965d2dea56143ec8bbd06a222e4055814102e22e7c2898bba80ff0e64059854d06fe5d9c506973d25a220740e880911416095c50483b7140501de27f928680e30cfc9f7406f809230aa036c805025e1f5476f88530a761402035c16104ad007e035801f088901ae5ae866b0121007e55f84510192107c4a7833d08a20e4422b869d003e2eac1c0806a803f115c34e861908c20d942288abf00ba04a41bb833d0eaa0324036876b0b960eb41949053208a13f400f819f01b2406a036c4570d3a11841b2839108a22afc02e812906ee0cf43aa845b00d60254b4a8c23003e0364092405d898a033438b806d08c20e4438a811706661bbc3a7805d02c6520c130816880db032420f894e80cb015c3a74061a6da156a02fc2171401017619e877308b611fc04a83c280b7017c1888163062e016c174819301c613ec1b48377101a006c02e4031806248d2001c41f00065b1c1cf8d79159d017e06a831102c6038c27d83170326203402d8051083e017c0d8820515e201841bc845f0302000c14289d1159d018602f818102c60c4407184fb062e064c40681b1040a016c174824100ba117c03789c301f64d2a02fc47b00ad0176028841f2d8e075409b405b80ae016c03a81b080b7058c238871700ae064c071973907e2107c1888317053e2034102805b05d20604186828504520a6c124405b80ea015a021c157008d00761cc833b0692010c02382130a0a118c00e855a80af0564023405585c2011a029c34b000901260008047085210bc2168ac0808f012402380532ad61152029c05311860122029c0470092014c1eb81c92839014e02483fb008e) (ReplayFast.packedGroup 6 0x13140058425086210cc001800d04f209dc1288619023200443a782e9062e180c0528ace802317ec3a481170ec20a6c12e800f86e62baa006c4310061000e262800b086200c4262800b086610c4212803f072a010400780110166000c3a7830504960e5413c82770126115c14d825d05260032001c2e902b20c4418b801504f209dc406807100ee024c22b823b0d5a000c0f591c8802300fc020800b001e13142198431084a0d0c1ca87170e3e08a4008831704f2203438d814d0536180cb5492c91272009411d820903d6015c8124011886610c4212834300821d3c18285fb0efe04fc0a48507004e080c0088745272600ac02682b9004a08ec06286ad0bb62294943400f898a10cc2188425068617dc239800f004e005c3a7827f060a19440a48507002201ec0224017872a1c7c38b822902b20c5c24a827904ee1c6c2aa810f029a088c12686030535003e1ca800f062209e413b874908ae108c5f295630e71003e262843308621d3ca128305001e0b940ec84571935003e1ca82770ec21d3c32e8457001b0e5413c83fd04ba007c05b88752d19002e2628497007e0e54020800f003602cc01a8031001a05a4041815702ba058c04c801504ee01c400b845700ee002c00c86ad019e093c10f806d01be1edc1fe92b506e256da00bc39504ee1d3c059803904a2024c00b832d063601aca818062802f1d3c38c81170bfa037c5798af906da0dd2005c00f007e0e5400d80b3001a05a40ab801500e20574020803100ee0064239803f072a0104262800f003600d4018800d02d205740598157002a01dc03880190446087c356827708ae07e40b1816b0686002c2a88553015e20ac01b810702b602a4126808e801700fc0208395001e006c01884c5006a00340b4815d0166055c00a807700e2006410f86ad04ee115c0b1874f284a05ac04c8097002e00a404e88d50016232c9f894a117ca05c4047c0df15e20ff44e88af280e313fc941400b82d2188464d8961117a0b0400c92832256002c8e340198d5a44bc0ca9272802f04242d68c9b1195003601f8395001e006c01884c5006a0d0c9a5842d0fca09a430f948b002e0064006893900f6046413b807102be0c4418b874909ee57ac069845702621ce42a2832f2ac606dc1164071802e1d3c0b2808f00e2034e8358527008901c622b88cb241e528200ec07100390346b7a801c8013002406a40c784b60072062c21b0039030614e801c8117022c00e40bb89ae007205cc00908e902b643d801c814b029400e40ab85be0072053cf37003902863c7801c813f4ab400e409b801203ca046d57f00390216650801c8103229c00e407b988e007203ccf19003901ce95f801c800f001c00e406d81ee0072034c0d30039019e05c801c80cb12cc00e406180121e1202fc0f90039017607a801c80af03ac00e40458012156a01ec4a9003900ee0048348806b007406482790076518c1348168803700fc020800f072a00040b4871f0e2e08a438d8343030a00c400d82790ec2053414d401b803a00fc020800f006200040b48185098a0fc4281871f0e2e08a438d83430e92015ca4184230536006c11b821f043a01ec008803d004a08ec10d81e51805009600e9007218e03ac82a400f8012003c262863b0c7a034421b842b019a18941a18497007e0e540208747011a1d2c02b8165004a156c07980350e3e013c0648279008a5b0c7f182b30245013e114811905360bc40d181c11046223435c86bb0d1e1974aa240358d8a1d2c0b281010c4a033431e863b0e8e023401280d1072a02ccaf5873907d2047c090827704f22ffc1c4811900ce064416e81cb274609dc27c9439006900960048165002a0e542a88cf70a1a02cc1f4827704f2046401285c900d6113466c805d01c2013a012c22905360bc40d1841b004a35ba02ec06705ee13fc24d926509ba4a22007c009098a18ec31e80d1086e03341a1803f072a01040ac800f02960524388822925922e243a3808d0a0e015c2ad844d0ca21d1422d829b0f5e064417b82f104f206ac11e8d1480af38e47b380231f450046004930d00c1003e01f815102b20d0c020800f0e8e13da007c01d098a10ac046843700ba003c7998e391d623d9c9868f77014e311c1df8eec801f002400e83950166131431d863d01a2033402b800f0022201c43a87472bd617249ad82e30ab65894b078659026209ac22d812b214d015e02e8395098a18ec21b842b019a189424b805700be019413c811900ce0b940c84067853610541b88aea80cb484c7f19105234648a4053921e80bf53ec9e883630e8e56fa02bc01d072a02cc09384c50c7610dc0668229029e0284aa5946300ae085202ec01d072a02cc09384c50c7610dc06689392b12051ca3182150452015e13c8119036a0a6a020c03f1766010457280ff003901161ca8279206d010600e8ae500822d7458082f101490106020801f0089010600e83950e2e01040598bb501a61e02022c01d176e24ac5da403f883e2dbc20f8b71003a00fc56c804501661c5c0a240458012011406a833d09fa015c26280472b0201940ab83c7265615540394057801203540b3823f008601745ba4045803a01040a2403f803a2dc456c803f16ce0cec0218b750e2e117c38c84670166125c5a8858301a609c40364043a59a007201fc01d16e602043c78b74804b))) (q (ReplayFast.packedGroup 5 0x1cf4951400988c2115c0048014801b000c000845115a60dbc572800715aa0be41cf8823111a1eec40f8803103a4cf41a88065031a1a6404680ab19461adc04480b1023a00540cb40078002107c002836508c203940c68277214d0016000841f15b2001c002800d001e001c3bd88b70ffa000c000800f073a0c841cf82f3000e4da41a98aa115aa2b5c06d808115a5003e1b98006801b00040078001103a4abc3bd8aea800f000457540058d2a2b94000c01b000a007c001800500360004155803d000e009434c86b911124ad447b8127008d001e002801b00fe002c04a80110031001600d8001007a01a42c58371257201e41a7808b000a00742308016800b000c00d803d00020aac05387d7111a1ae401181348003000c01080070722000405d80d10122029423485768003008400383910036107c000809500321a3c03040018006003400080510696107c00d803d15ea18a40298013012e055c2e38319269207fa000c00d083e0d2c000800515e9001e0108023004a000c00d869906f600f42c585370efa4e3c05696d30fae0214003802d03e6223405e92e90f6607d2012c41f164d008e001801b00d2162c06892b9014a0c841a882f32da62c8c592838d166d008600e801b003f010c20f8b74803b000c00d8043014a0bf4583401b8006107c5b780a7256a20740658b0080230ee4347830300d205bc008809101921a2404f80c11721006600680690b1600744be401795fe2c1200ac367012100460e283b9070e1d5c1af8aa304da03f47998c8712724fcca9a400b8016003639d80038302000a004c68f018d000e0018009001702d405f81570c8e01d41ac400980062e3c00580030082003401f800b06e20104010800317720024048836708c20842006c0a11775002e0018ae680130104032803f2e8619ac033881f10461fd442087bb111a083c22e805f00ba031c35d80330bbe0c3c0f580590c0a06f2001c0030012011c005800d08860124051400d807e0e5402080030012002c023803b0a860cec31280cd0c760034008923124d6494413c801501661c7c388804f1711005603790010e8e008c94b4011867606c2006c0470c7a5a12005c0470076002c31e84212d0a08aa005c03b067602e402d822b2d1a1d3a004c00300760cec05c8009007e01040ac8157001654dc9ad81910635002e0018157009610ec03e815100760cec0d895dd2002449c93584fd06fa00bc26f92930bca05e2001c03f00060d2c05a8157001601541a58395016a055c0059519064e021c1a1846f08da118c207800d0c26026c4fc950f040209d2006c16d28ca01ea005c50b0185000e01f83950082) (q (ReplayFast.packedGroup 1 0x456c8003000200145728ae91542001c18a8072800b0014003c00100162b72002c001000600145728065000e2b5417c839f104622340048ad3001a) (ReplayFast.packedGroup 0 0x181083e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38521 : (runProg 6 (evenMask 217) (s38521,get4 s38521 0) p38521).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4585 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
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
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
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
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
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
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 27] [60] 0 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6289 := (m.poolC false [10, 63] [12] 0 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 27] [12] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h14 h24 h39 h44 h64 h72 h76 h78 h80 h84 h103 h108 h120 h123 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u59 := (R u123 Z2999 123)
  have good : Claims4 f s38521 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3543,(R (R Z6862 u64 64) u128 128),(R u1 Z3 1)⟩,⟨(R u93 Z1083 93),(R (R (R Z4751 u14 14) u72 72) u78 78),(R (R Z7629 u64 64) u128 128),(R u93 Z1083 93)⟩,⟨Z1818,Z5253,Z1818,Z1818⟩,⟨Z2574,Z5954,Z2574,Z2574⟩⟩,⟨⟨Z139,Z3800,Z7086,Z139⟩,⟨(R u93 Z1286 93),(R Z4836 u72 72),Z7784,(R u93 Z1286 93)⟩,⟨Z1974,(R Z5385 u84 84),Z1974,Z1974⟩,⟨Z2780,Z6152,Z2780,Z2780⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4139 u14 14) u78 78),(R Z7230 u24 24),(R u65 Z441 65)⟩,⟨(R Z1437 u12 12),(R (R (R (R Z5084 u14 14) u78 78) u84 84) u120 120),(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R Z2215 u59 59),(R Z5555 u120 120),(R Z2215 u59 59),(R Z2215 u59 59)⟩,⟨Z2992,Z6416,Z2992,Z2992⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R Z4306 u84 84),Z7383,(R u80 (R u76 Z810 76) 80)⟩,⟨(R u93 Z1580 93),(R (R Z5154 u14 14) u78 78),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2386 45),(R Z5702 u120 120),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u123 Z3254 123),Z6616,(R u123 Z3254 123),(R u123 Z3254 123)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3616,(R Z6947 u24 24),(R u65 Z29 65)⟩,⟨Z1135,(R (R Z4768 u72 72) u84 84),(R Z7652 u24 24),Z1135⟩,⟨Z1837,Z5300,Z1837,Z1837⟩,⟨(R u123 (R u113 Z2616 113) 123),Z5990,(R u123 (R u113 Z2616 113) 123),(R u123 (R u113 Z2616 113) 123)⟩⟩,⟨⟨(R u1 Z200 1),Z3873,(R Z7113 u24 24),(R u1 Z200 1)⟩,⟨Z1337,(R Z4861 u72 72),Z1337,Z1337⟩,⟨(R u39 Z2036 39),(R Z5410 u84 84),(R u39 Z2036 39),(R u39 Z2036 39)⟩,⟨(R (R Z2834 u103 103) u120 120),Z6198,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R u76 Z501 76),(R (R Z4165 u14 14) u78 78),(R (R Z7264 u64 64) u128 128),(R u76 Z501 76)⟩,⟨(R u29 Z1470 29),(R (R Z5101 u14 14) u78 78),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u44 Z2263 44),Z5599,(R u44 Z2263 44),(R u44 Z2263 44)⟩,⟨(R u123 Z3037 123),(R Z6456 u24 24),(R u123 Z3037 123),(R u123 Z3037 123)⟩⟩,⟨⟨Z904,Z4418,(R Z7507 u24 24),Z904⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z5178 u14 14) u78 78),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z5743 u120 120),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3339,(R (R Z6700 u64 64) u128 128),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3672,Z6992,(R u65 Z62 65)⟩,⟨(R Z1171 u24 24),(R (R Z4790 u72 72) u84 84),Z7691,(R Z1171 u24 24)⟩,⟨(R Z1869 u108 108),(R Z5329 u84 84),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R (R Z2676 u84 84) u120 120),Z6052,(R (R Z2676 u84 84) u120 120),(R (R Z2676 u84 84) u120 120)⟩⟩,⟨⟨Z292,(R (R (R Z3980 u14 14) u72 72) u78 78),Z7147,Z292⟩,⟨Z1360,(R Z4895 u72 72),Z1360,Z1360⟩,⟨(R (R Z2077 u103 103) u120 120),Z5449,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u113 Z2927 113),Z6252,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u76 Z543 76),(R (R Z4186 u14 14) u78 78),Z7317,(R u76 Z543 76)⟩,⟨(R u93 Z1493 93),(R (R Z5118 u14 14) u78 78),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2314 109),Z5635,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u44 Z3068 44),Z6504,(R u44 Z3068 44),(R u44 Z3068 44)⟩⟩,⟨⟨Z943,Z4513,(R (R Z7545 u64 64) u128 128),Z943⟩,⟨Z1729,(R Z5195 u84 84),Z1729,Z1729⟩,⟨(R u113 Z2509 113),Z5778,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3412,(R Z6794 u24 24),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3735,Z7044,(R u1 Z99 1)⟩,⟨Z1195,(R Z4812 u72 72),Z7733,Z1195⟩,⟨Z1950,(R Z5362 u84 84),Z1950,Z1950⟩,⟨Z2742,Z6113,Z2742,Z2742⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z4036 u72 72) u120 120),Z7202,(R (R Z348 u72 72) u103 103)⟩,⟨(R u123 Z1404 123),(R (R Z5067 u14 14) u78 78),(R u123 Z1404 123),(R u123 Z1404 123)⟩,⟨(R u44 Z2152 44),Z5522,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2972,Z6362,Z2972,Z2972⟩⟩,⟨⟨(R u76 Z605 76),(R Z4240 u120 120),(R Z7340 u24 24),(R u76 Z605 76)⟩,⟨(R u93 Z1530 93),(R (R Z5136 u14 14) u78 78),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2331 45),Z5662,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3180 u64 64),Z6552,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z997,Z4614,Z7582,Z997⟩,⟨Z1760,Z5221,Z1760,Z1760⟩,⟨(R u49 Z2526 49),Z5842,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3493,(R Z6826 u24 24),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3574,(R (R Z6877 u64 64) u128 128),(R u1 Z11 1)⟩,⟨Z1105,(R (R (R Z4755 u14 14) u72 72) u78 78),(R Z7635 u24 24),Z1105⟩,⟨(R u44 Z1823 44),Z5266,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u49 Z2579 49),Z5962,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z153,Z3826,(R (R Z7094 u64 64) u128 128),Z153⟩,⟨Z1307,(R Z4842 u72 72),(R (R Z7795 u64 64) u128 128),Z1307⟩,⟨(R u39 Z1984 39),(R Z5389 u84 84),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R Z2784 u120 120),(R (R Z6166 u64 64) u128 128),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z455,(R (R Z4144 u14 14) u78 78),Z7240,Z455⟩,⟨(R u76 Z1442 76),(R (R Z5088 u14 14) u78 78),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u123 Z2232 123),Z5574,(R u123 Z2232 123),(R u123 Z2232 123)⟩,⟨Z2996,Z6432,Z2996,Z2996⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4350,(R (R Z7394 u64 64) u128 128),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1590 93),(R (R Z5159 u14 14) u78 78),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z5712,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3318,Z6656,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3620,Z6961,(R u65 Z34 65)⟩,⟨Z1142,(R Z4773 u72 72),(R (R (R Z7659 u24 24) u64 64) u128 128),Z1142⟩,⟨Z1848,Z5306,Z1848,Z1848⟩,⟨Z2646,Z5998,Z2646,Z2646⟩⟩,⟨⟨(R u65 Z227 65),Z3877,Z7120,(R u65 Z227 65)⟩,⟨Z1344,(R Z4871 u72 72),Z1344,Z1344⟩,⟨(R u39 Z2040 39),(R (R Z5414 u84 84) u120 120),(R u39 Z2040 39),(R u39 Z2040 39)⟩,⟨(R (R Z2838 u103 103) u120 120),Z6212,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z524,(R (R Z4170 u14 14) u78 78),Z7280,Z524⟩,⟨(R u29 Z1475 29),(R (R Z5105 u14 14) u78 78),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u44 (R Z2267 u12 12) 44),Z5606,(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,⟨(R u123 Z3043 123),(R Z6470 u24 24),(R u123 Z3043 123),(R u123 Z3043 123)⟩⟩,⟨⟨Z908,Z4450,Z7516,Z908⟩,⟨(R u80 Z1649 80),(R (R Z5182 u14 14) u78 78),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u49 Z2490 49),Z5754,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3353,Z6725,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3680,Z7003,(R u65 Z66 65)⟩,⟨Z1177,(R (R Z4796 u72 72) u84 84),Z7702,Z1177⟩,⟨(R u109 Z1905 109),(R (R Z5336 u84 84) u120 120),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R Z2680 u84 84) u120 120),Z6062,(R (R Z2680 u84 84) u120 120),(R (R Z2680 u84 84) u120 120)⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),(R (R Z3988 u72 72) u84 84),(R (R Z7166 u64 64) u128 128),(R (R Z297 u72 72) u78 78)⟩,⟨(R Z1382 u59 59),(R (R Z4900 u72 72) u120 120),(R Z1382 u59 59),(R Z1382 u59 59)⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z5466,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨(R u113 Z2939 113),Z6264,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u76 Z547 76),Z4194,Z7322,(R u76 Z547 76)⟩,⟨(R u93 Z1497 93),(R (R (R Z5123 u14 14) u78 78) u120 120),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2318 109),(R Z5643 u120 120),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u123 Z3082 123),Z6518,(R u123 Z3082 123),(R u123 Z3082 123)⟩⟩,⟨⟨Z962,(R Z4538 u120 120),(R (R Z7560 u64 64) u128 128),Z962⟩,⟨Z1735,(R Z5199 u84 84),Z1735,Z1735⟩,⟨(R u113 Z2513 113),Z5787,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3422,(R Z6806 u24 24),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3759,(R Z7056 u24 24),(R u1 Z103 1)⟩,⟨Z1199,(R Z4817 u72 72),Z7745,Z1199⟩,⟨Z1956,(R (R Z5369 u84 84) u120 120),Z1956,Z1956⟩,⟨Z2749,Z6120,Z2749,Z2749⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4122 u14 14) u78 78),Z7210,(R Z352 u103 103)⟩,⟨Z1413,(R (R Z5071 u14 14) u78 78),Z1413,Z1413⟩,⟨Z2172,(R Z5528 u120 120),Z2172,Z2172⟩,⟨Z2978,Z6380,Z2978,Z2978⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4252,(R (R Z7352 u64 64) u128 128),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1552 u78 78),(R (R Z5141 u14 14) u78 78),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u45 Z2337 45),Z5671,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3201,(R (R Z6568 u64 64) u128 128),Z3201,Z3201⟩⟩,⟨⟨Z1004,Z4652,Z7591,Z1004⟩,⟨Z1765,Z5230,Z1765,Z1765⟩,⟨(R u49 Z2531 49),(R Z5848 u120 120),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3500,Z6833,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3582,(R Z6889 u24 24),(R u65 Z21 65)⟩,⟨(R Z1119 u24 24),(R (R (R Z4759 u14 14) u72 72) u78 78),(R Z7640 u24 24),(R Z1119 u24 24)⟩,⟨(R u44 Z1829 44),Z5279,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u113 Z2602 113),Z5974,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z165 u12 12),Z3843,Z7099,(R Z165 u12 12)⟩,⟨Z1322,(R Z4847 u72 72),(R (R Z7807 u64 64) u128 128),Z1322⟩,⟨(R u39 Z1999 39),(R Z5401 u84 84),(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨Z2792,Z6178,Z2792,Z2792⟩⟩,⟨⟨(R (R Z482 u12 12) u14 14),(R (R Z4151 u14 14) u78 78),(R (R Z7247 u64 64) u128 128),(R (R Z482 u12 12) u14 14)⟩,⟨(R u76 Z1449 76),(R (R Z5092 u14 14) u78 78),(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R u44 Z2244 44),Z5580,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R u123 Z3028 123),Z6440,(R u123 Z3028 123),(R u123 Z3028 123)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4362,Z7491,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1594 93),(R (R Z5163 u14 14) u78 78),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2411 109),Z5720,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3324,Z6664,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3637,(R Z6974 u24 24),(R u1 Z38 1)⟩,⟨Z1146,(R Z4781 u72 72),(R (R (R Z7666 u24 24) u64 64) u128 128),Z1146⟩,⟨Z1856,Z5310,Z1856,Z1856⟩,⟨Z2650,Z6014,Z2650,Z2650⟩⟩,⟨⟨Z247,Z3881,Z7129,Z247⟩,⟨Z1352,(R Z4875 u72 72),Z1352,Z1352⟩,⟨Z2045,Z5426,Z2045,Z2045⟩,⟨Z2846,(R (R Z6230 u64 64) u128 128),Z2846,Z2846⟩⟩,⟨⟨(R Z534 u12 12),(R (R (R Z4175 u14 14) u78 78) u120 120),(R (R Z7291 u64 64) u128 128),(R Z534 u12 12)⟩,⟨(R u93 Z1485 93),(R (R Z5110 u14 14) u78 78),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2300 45),(R Z5613 u120 120),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u123 Z3047 123),(R Z6484 u24 24),(R u123 Z3047 123),(R u123 Z3047 123)⟩⟩,⟨⟨(R Z930 u84 84),Z4478,Z7525,(R Z930 u84 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5186 u14 14) u78 78),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2495 49),Z5760,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3372,Z6737,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3691,(R (R Z7015 u64 64) u128 128),(R u65 Z70 65)⟩,⟨Z1181,(R Z4800 u72 72),(R (R Z7711 u64 64) u128 128),Z1181⟩,⟨Z1924,(R Z5345 u84 84),Z1924,Z1924⟩,⟨(R u113 Z2713 113),Z6072,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z308,(R Z4001 u72 72),(R Z7176 u24 24),Z308⟩,⟨(R u123 Z1390 123),(R (R Z5058 u14 14) u78 78),(R u123 Z1390 123),(R u123 Z1390 123)⟩,⟨(R u109 Z2116 109),(R Z5490 u120 120),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2958,Z6280,Z2958,Z2958⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4206,(R (R Z7331 u64 64) u128 128),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u29 Z1501 29),(R (R Z5127 u14 14) u78 78),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2322 109),(R Z5647 u120 120),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z6530 u64 64) u128 128),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z983 u84 84),Z4561,(R Z7568 u24 24),(R Z983 u84 84)⟩,⟨Z1750,(R Z5205 u84 84),Z1750,Z1750⟩,⟨(R u113 Z2517 113),Z5802,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3460,(R (R Z6817 u64 64) u128 128),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3764,Z7062,(R u65 Z117 65)⟩,⟨(R (R Z1249 u84 84) u120 120),(R Z4824 u72 72),Z7760,(R (R Z1249 u84 84) u120 120)⟩,⟨Z1965,(R Z5375 u84 84),Z1965,Z1965⟩,⟨Z2757,Z6127,Z2757,Z2757⟩⟩,⟨⟨Z366,(R (R (R Z4128 u14 14) u78 78) u84 84),Z7218,Z366⟩,⟨Z1418,(R (R (R Z5075 u14 14) u78 78) u84 84),Z1418,Z1418⟩,⟨(R Z2183 u108 108),Z5537,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2984,(R Z6402 u24 24),Z2984,Z2984⟩⟩,⟨⟨(R Z745 u16 16),(R Z4276 u84 84),Z7358,(R Z745 u16 16)⟩,⟨(R u29 Z1556 29),(R (R Z5145 u14 14) u78 78),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2360 109),(R Z5689 u120 120),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3207 u128 128),Z6584,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u29 Z1044 29),(R Z4694 u120 120),Z7599,(R u29 Z1044 29)⟩,⟨Z1800,Z5234,Z1800,Z1800⟩,⟨(R u113 Z2551 113),(R Z5853 u120 120),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3524,Z6840,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3594,Z6906,(R u65 Z25 65)⟩,⟨Z1127,(R (R (R (R Z4764 u14 14) u72 72) u78 78) u120 120),(R Z7646 u24 24),Z1127⟩,⟨(R u44 Z1833 44),Z5293,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u123 (R u113 Z2612 113) 123),(R Z5982 u24 24),(R u123 (R u113 Z2612 113) 123),(R u123 (R u113 Z2612 113) 123)⟩⟩,⟨⟨(R u76 Z182 76),Z3860,(R Z7108 u24 24),(R u76 Z182 76)⟩,⟨Z1329,(R Z4856 u72 72),(R (R Z7839 u64 64) u128 128),Z1329⟩,⟨(R u39 Z2032 39),(R Z5406 u84 84),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u39 Z2797 39),(R Z6188 u24 24),(R u39 Z2797 39),(R u39 Z2797 39)⟩⟩,⟨⟨(R u76 Z489 76),(R (R Z4156 u14 14) u78 78),Z7252,(R u76 Z489 76)⟩,⟨(R u76 Z1458 76),(R (R Z5097 u14 14) u78 78),(R u76 Z1458 76),(R u76 Z1458 76)⟩,⟨(R u44 Z2250 44),Z5593,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨(R u123 Z3032 123),(R Z6450 u24 24),(R u123 Z3032 123),(R u123 Z3032 123)⟩⟩,⟨⟨Z894,Z4402,(R (R Z7500 u64 64) u128 128),Z894⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R (R Z5174 u14 14) u78 78) u120 120),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u109 Z2424 109),Z5736,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3331,Z6680,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3644,Z6984,(R u1 Z42 1)⟩,⟨Z1167,(R (R Z4786 u72 72) u84 84),(R (R (R Z7684 u24 24) u64 64) u128 128),Z1167⟩,⟨(R Z1865 u108 108),(R Z5320 u84 84),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2654,(R (R Z6026 u64 64) u128 128),Z2654,Z2654⟩⟩,⟨⟨Z263,Z3885,Z7137,Z263⟩,⟨Z1356,(R Z4888 u72 72),Z1356,Z1356⟩,⟨Z2049,Z5438,Z2049,Z2049⟩,⟨(R (R Z2865 u24 24) u64 64),Z6244,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z538,(R (R Z4180 u14 14) u78 78),Z7310,Z538⟩,⟨(R u93 Z1489 93),(R (R Z5114 u14 14) u78 78),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2305 45),Z5619,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u123 Z3051 123),Z6496,(R u123 Z3051 123),(R u123 Z3051 123)⟩⟩,⟨⟨Z934,Z4496,Z7534,Z934⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5190 u14 14) u78 78),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2505 49),Z5772,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3393,(R Z6752 u24 24),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3729,Z7037,(R u1 Z89 1)⟩,⟨Z1186,(R Z4808 u72 72),Z7724,Z1186⟩,⟨Z1943,(R Z5353 u84 84),Z1943,Z1943⟩,⟨(R u113 Z2726 113),Z6092,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u39 Z320 39),(R Z4016 u72 72),Z7182,(R u39 Z320 39)⟩,⟨(R u123 Z1395 123),(R (R Z5062 u14 14) u78 78),(R u123 Z1395 123),(R u123 Z1395 123)⟩,⟨Z2136,Z5501,Z2136,Z2136⟩,⟨Z2967,(R (R Z6291 u64 64) u128 128),Z2967,Z2967⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),Z4232,(R Z7335 u24 24),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u29 Z1507 29),(R (R Z5132 u14 14) u78 78),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2326 109),Z5654,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6538,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z988,Z4587,(R Z7573 u24 24),Z988⟩,⟨Z1755,Z5215,Z1755,Z1755⟩,⟨Z2522,(R Z5811 u120 120),Z2522,Z2522⟩,⟨Z3465,(R Z6821 u24 24),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3794,Z7082,(R u65 Z127 65)⟩,⟨(R (R (R Z1253 u72 72) u84 84) u120 120),(R Z4829 u72 72),Z7770,(R (R (R Z1253 u72 72) u84 84) u120 120)⟩,⟨Z1969,(R Z5380 u84 84),Z1969,Z1969⟩,⟨Z2770,Z6136,Z2770,Z2770⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (R Z4134 u14 14) u78 78),(R (R Z7226 u64 64) u128 128),(R (R Z379 u16 16) u24 24)⟩,⟨Z1426,(R (R (R Z5079 u14 14) u78 78) u84 84),Z1426,Z1426⟩,⟨Z2187,(R Z5547 u120 120),Z2187,Z2187⟩,⟨Z2988,Z6408,Z2988,Z2988⟩⟩,⟨⟨Z750,(R Z4292 u84 84),Z7367,Z750⟩,⟨(R u29 Z1566 29),(R (R Z5150 u14 14) u78 78),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2382,(R Z5698 u120 120),Z2382,Z2382⟩,⟨(R (R Z3232 u59 59) u64 64),(R (R Z6600 u64 64) u128 128),(R (R Z3232 u59 59) u64 64),(R (R Z3232 u59 59) u64 64)⟩⟩,⟨⟨(R u93 Z1070 93),(R Z4712 u120 120),(R (R Z7611 u64 64) u128 128),(R u93 Z1070 93)⟩,⟨(R Z1813 u103 103),Z5246,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2555 113),(R Z5864 u120 120),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3534,Z6850,Z3534,Z3534⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3564,Z6869,(R u1 Z5 1)⟩,⟨(R u93 Z1088 93),(R (R (R (R Z4752 u14 14) u72 72) u78 78) u84 84),(R (R Z7631 u64 64) u128 128),(R u93 Z1088 93)⟩,⟨(R u44 Z1820 44),Z5257,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2575,Z5956,Z2575,Z2575⟩⟩,⟨⟨Z141,Z3811,Z7089,Z141⟩,⟨(R u93 Z1287 93),(R Z4837 u72 72),(R (R Z7786 u64 64) u128 128),(R u93 Z1287 93)⟩,⟨Z1975,(R (R Z5386 u84 84) u120 120),Z1975,Z1975⟩,⟨(R Z2781 u120 120),Z6154,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4140 u14 14) u78 78),(R Z7232 u24 24),(R u65 Z446 65)⟩,⟨(R Z1438 u12 12),(R (R (R Z5085 u14 14) u78 78) u84 84),(R Z1438 u12 12),(R Z1438 u12 12)⟩,⟨(R u123 Z2229 123),Z5567,(R u123 Z2229 123),(R u123 Z2229 123)⟩,⟨Z2993,Z6418,Z2993,Z2993⟩⟩,⟨⟨(R u80 Z813 80),(R Z4308 u84 84),Z7385,(R u80 Z813 80)⟩,⟨(R u93 Z1581 93),(R (R Z5155 u14 14) u78 78),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z5708,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨(R u123 Z3255 123),Z6620,(R u123 Z3255 123),(R u123 Z3255 123)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3617,Z6950,(R u65 Z30 65)⟩,⟨Z1136,(R Z4769 u72 72),(R Z7654 u24 24),Z1136⟩,⟨(R u44 Z1838 44),(R Z5303 u120 120),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u113 Z2617 113),Z5992,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3874,(R Z7114 u24 24),(R u1 Z201 1)⟩,⟨Z1341,(R (R Z4864 u72 72) u120 120),Z1341,Z1341⟩,⟨(R u39 Z2037 39),(R Z5411 u84 84),(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R Z2835 u120 120),Z6200,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z505,(R (R Z4166 u14 14) u78 78),Z7267,Z505⟩,⟨(R u29 Z1471 29),(R (R Z5102 u14 14) u78 78),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u44 (R Z2264 u12 12) 44),Z5601,(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,⟨(R u123 Z3038 123),(R Z6458 u24 24),(R u123 Z3038 123),(R u123 Z3038 123)⟩⟩,⟨⟨Z905,Z4426,(R (R (R Z7511 u24 24) u64 64) u128 128),Z905⟩,⟨(R u80 Z1638 80),(R (R (R Z5179 u14 14) u78 78) u120 120),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u80 Z2470 80),Z5745,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3341,(R (R Z6706 u64 64) u128 128),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3675,Z6995,(R u65 Z63 65)⟩,⟨(R Z1172 u24 24),(R (R Z4792 u72 72) u84 84),Z7694,(R Z1172 u24 24)⟩,⟨(R Z1870 u108 108),(R Z5330 u84 84),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R (R Z2677 u84 84) u120 120),(R Z6056 u24 24),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R Z3982 u72 72),Z7148,(R (R Z294 u72 72) u78 78)⟩,⟨Z1366,(R Z4896 u72 72),Z1366,Z1366⟩,⟨(R (R Z2078 u72 72) u103 103),Z5457,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u113 Z2928 113),Z6254,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u76 Z544 76),(R (R Z4187 u14 14) u78 78),(R (R Z7319 u64 64) u128 128),(R u76 Z544 76)⟩,⟨(R u93 Z1494 93),(R (R Z5120 u14 14) u78 78),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2315 109),Z5636,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u44 Z3072 44),Z6510,(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨Z945,Z4515,Z7552,Z945⟩,⟨Z1730,(R Z5196 u84 84),Z1730,Z1730⟩,⟨(R u113 Z2510 113),(R Z5779 u120 120),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3413,Z6795,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3741,Z7047,(R u1 Z100 1)⟩,⟨Z1196,(R Z4813 u72 72),Z7735,Z1196⟩,⟨Z1951,(R Z5363 u84 84),Z1951,Z1951⟩,⟨Z2745,Z6114,Z2745,Z2745⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4042 u72 72),Z7204,(R (R Z349 u72 72) u103 103)⟩,⟨(R u123 Z1405 123),(R (R Z5068 u14 14) u78 78),(R u123 Z1405 123),(R u123 Z1405 123)⟩,⟨Z2156,Z5523,Z2156,Z2156⟩,⟨Z2973,Z6366,Z2973,Z2973⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),Z4242,(R (R (R Z7342 u24 24) u64 64) u128 128),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u93 Z1531 93),(R (R Z5137 u14 14) u78 78),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2332 45),Z5666,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3181 u64 64),Z6556,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z998,Z4616,Z7585,Z998⟩,⟨Z1761,Z5222,Z1761,Z1761⟩,⟨(R u49 Z2527 49),(R Z5843 u120 120),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3495,(R (R (R Z6828 u24 24) u64 64) u128 128),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3575,(R (R Z6880 u64 64) u128 128),(R u1 Z18 1)⟩,⟨Z1114,(R (R (R Z4756 u14 14) u72 72) u78 78),(R Z7637 u24 24),Z1114⟩,⟨(R u44 Z1826 44),Z5270,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u49 Z2587 49),Z5964,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z160,Z3827,(R Z7095 u24 24),Z160⟩,⟨Z1315,(R Z4843 u72 72),Z7803,Z1315⟩,⟨(R u39 Z1987 39),(R Z5397 u84 84),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨Z2785,(R (R Z6168 u64 64) u128 128),Z2785,Z2785⟩⟩,⟨⟨Z459,(R (R Z4146 u14 14) u78 78),Z7242,Z459⟩,⟨Z1443,(R (R Z5089 u14 14) u78 78),Z1443,Z1443⟩,⟨(R u123 Z2235 123),(R Z5577 u120 120),(R u123 Z2235 123),(R u123 Z2235 123)⟩,⟨Z2997,Z6434,Z2997,Z2997⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4352,(R (R Z7396 u64 64) u128 128),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1591 93),(R (R Z5160 u14 14) u78 78),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 (R u39 Z2397 39) 45),(R Z5713 u120 120),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨Z3319,Z6658,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z35,Z3632,(R (R Z6970 u64 64) u128 128),Z35⟩,⟨Z1143,(R Z4775 u72 72),(R Z7661 u24 24),Z1143⟩,⟨Z1850,(R Z5307 u120 120),Z1850,Z1850⟩,⟨Z2647,Z6006,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z232 65),Z3878,Z7122,(R u65 Z232 65)⟩,⟨Z1347,(R (R Z4872 u72 72) u120 120),Z1347,Z1347⟩,⟨Z2041,(R Z5415 u84 84),Z2041,Z2041⟩,⟨(R Z2839 u103 103),Z6216,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z525,(R (R Z4171 u14 14) u78 78),(R (R Z7282 u64 64) u128 128),Z525⟩,⟨(R u29 Z1477 29),(R (R Z5106 u14 14) u78 78),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u44 (R Z2268 u12 12) 44),Z5608,(R u44 (R Z2268 u12 12) 44),(R u44 (R Z2268 u12 12) 44)⟩,⟨(R u123 Z3044 123),(R Z6472 u24 24),(R u123 Z3044 123),(R u123 Z3044 123)⟩⟩,⟨⟨Z926,Z4462,Z7519,Z926⟩,⟨(R Z1654 u128 128),(R (R (R Z5183 u14 14) u78 78) u120 120),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u49 Z2492 49),Z5755,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3355,Z6734,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3682,Z7010,(R u65 Z67 65)⟩,⟨Z1178,(R (R Z4797 u72 72) u84 84),(R (R Z7704 u64 64) u128 128),Z1178⟩,⟨(R u109 Z1906 109),(R Z5337 u84 84),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2682 49),Z6064,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z298 u78 78),(R Z3990 u72 72),(R (R Z7169 u64 64) u128 128),(R Z298 u78 78)⟩,⟨(R Z1383 u59 59),(R Z4902 u72 72),(R Z1383 u59 59),(R Z1383 u59 59)⟩,⟨(R (R Z2082 u72 72) u120 120),Z5472,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨Z2946,Z6270,Z2946,Z2946⟩⟩,⟨⟨(R u76 Z548 76),Z4198,Z7323,(R u76 Z548 76)⟩,⟨(R u93 Z1498 93),(R (R Z5124 u14 14) u78 78),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2319 109),Z5644,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u123 Z3087 123),Z6520,(R u123 Z3087 123),(R u123 Z3087 123)⟩⟩,⟨⟨Z979,Z4546,(R (R Z7563 u64 64) u128 128),Z979⟩,⟨Z1736,(R Z5201 u84 84),Z1736,Z1736⟩,⟨(R u113 Z2514 113),Z5797,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3424,Z6807,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3761,Z7057,(R u1 Z104 1)⟩,⟨Z1200,(R Z4819 u72 72),(R (R Z7747 u64 64) u128 128),Z1200⟩,⟨Z1957,(R Z5370 u84 84),Z1957,Z1957⟩,⟨Z2750,(R Z6122 u24 24),Z2750,Z2750⟩⟩,⟨⟨Z354,(R (R Z4123 u14 14) u78 78),(R (R Z7214 u64 64) u128 128),Z354⟩,⟨Z1414,(R (R Z5072 u14 14) u78 78),Z1414,Z1414⟩,⟨Z2179,Z5531,Z2179,Z2179⟩,⟨Z2979,Z6386,Z2979,Z2979⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4258 u84 84),Z7354,(R u109 (R u93 Z663 93) 109)⟩,⟨Z1553,(R (R Z5142 u14 14) u78 78),Z1553,Z1553⟩,⟨(R u109 Z2356 109),Z5674,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3202,Z6572,Z3202,Z3202⟩⟩,⟨⟨Z1005,Z4664,Z7592,Z1005⟩,⟨(R u39 Z1770 39),(R Z5231 u120 120),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2532 49),(R Z5849 u120 120),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3503,Z6836,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3585,Z6893,(R u65 Z22 65)⟩,⟨(R Z1121 u24 24),(R (R (R Z4761 u14 14) u72 72) u78 78),(R (R (R Z7642 u24 24) u64 64) u128 128),(R Z1121 u24 24)⟩,⟨Z1830,Z5280,Z1830,Z1830⟩,⟨(R u123 (R u113 Z2603 113) 123),Z5976,(R u123 (R u113 Z2603 113) 123),(R u123 (R u113 Z2603 113) 123)⟩⟩,⟨⟨(R Z166 u12 12),Z3847,Z7101,(R Z166 u12 12)⟩,⟨Z1323,(R Z4850 u72 72),(R (R Z7811 u64 64) u128 128),Z1323⟩,⟨(R u39 Z2001 39),(R Z5402 u84 84),(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u39 Z2793 39),Z6182,(R u39 Z2793 39),(R u39 Z2793 39)⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4152 u14 14) u78 78),Z7248,(R Z483 u12 12)⟩,⟨(R u76 Z1451 76),(R (R Z5093 u14 14) u78 78),(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u44 Z2245 44),Z5588,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u123 Z3029 123),(R (R Z6446 u64 64) u128 128),(R u123 Z3029 123),(R u123 Z3029 123)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4366,Z7492,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1595 93),(R (R Z5164 u14 14) u78 78),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2412 109),(R Z5721 u120 120),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3325,(R (R Z6670 u64 64) u128 128),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3639,(R Z6976 u24 24),(R u1 Z39 1)⟩,⟨Z1147,(R Z4782 u72 72),(R Z7674 u24 24),Z1147⟩,⟨Z1857,Z5311,Z1857,Z1857⟩,⟨Z2651,Z6016,Z2651,Z2651⟩⟩,⟨⟨Z251,Z3882,Z7131,Z251⟩,⟨Z1353,(R (R Z4885 u72 72) u120 120),Z1353,Z1353⟩,⟨Z2046,Z5433,Z2046,Z2046⟩,⟨Z2852,(R (R Z6232 u64 64) u128 128),Z2852,Z2852⟩⟩,⟨⟨(R Z535 u12 12),(R (R (R Z4176 u14 14) u78 78) u120 120),Z7307,(R Z535 u12 12)⟩,⟨(R u93 Z1486 93),(R (R (R Z5111 u14 14) u78 78) u120 120),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2301 45),Z5614,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u123 Z3048 123),(R (R (R Z6490 u24 24) u64 64) u128 128),(R u123 Z3048 123),(R u123 Z3048 123)⟩⟩,⟨⟨(R Z931 u84 84),Z4490,Z7526,(R Z931 u84 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5187 u14 14) u78 78) u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2496 49),Z5768,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3373,Z6740,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3719,Z7022,(R u65 Z71 65)⟩,⟨Z1182,(R Z4804 u72 72),Z7719,Z1182⟩,⟨Z1936,(R Z5349 u84 84),Z1936,Z1936⟩,⟨(R u113 Z2714 113),Z6080,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u39 Z309 39),(R Z4002 u72 72),Z7178,(R u39 Z309 39)⟩,⟨Z1391,(R (R Z5059 u14 14) u78 78),Z1391,Z1391⟩,⟨(R u109 Z2121 109),Z5493,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2959,Z6284,Z2959,Z2959⟩⟩,⟨⟨(R u76 Z593 76),Z4210,(R Z7332 u24 24),(R u76 Z593 76)⟩,⟨(R u29 Z1502 29),(R (R Z5128 u14 14) u78 78),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2323 109),Z5650,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z6532 u64 64) u128 128),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R Z984 u84 84),Z4565,(R Z7569 u24 24),(R Z984 u84 84)⟩,⟨Z1751,(R Z5207 u84 84),Z1751,Z1751⟩,⟨(R u113 Z2518 113),(R Z5803 u120 120),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3462,(R Z6818 u24 24),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3765,Z7064,(R u65 Z118 65)⟩,⟨(R (R (R Z1250 u72 72) u84 84) u120 120),(R Z4825 u72 72),(R (R Z7762 u64 64) u128 128),(R (R (R Z1250 u72 72) u84 84) u120 120)⟩,⟨Z1966,(R Z5376 u84 84),Z1966,Z1966⟩,⟨Z2759,Z6128,Z2759,Z2759⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R (R Z4130 u14 14) u78 78),Z7219,(R (R Z374 u16 16) u24 24)⟩,⟨Z1420,(R (R (R Z5076 u14 14) u78 78) u84 84),Z1420,Z1420⟩,⟨(R Z2184 u108 108),(R Z5538 u120 120),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2985,(R Z6404 u24 24),Z2985,Z2985⟩⟩,⟨⟨(R Z746 u16 16),(R Z4280 u84 84),(R (R Z7361 u64 64) u128 128),(R Z746 u16 16)⟩,⟨(R u29 Z1557 29),(R (R Z5146 u14 14) u78 78),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2361 109),Z5690,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3208 u128 128),Z6588,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u29 Z1056 29),(R Z4696 u120 120),Z7602,(R u29 Z1056 29)⟩,⟨Z1801,Z5237,Z1801,Z1801⟩,⟨(R u113 Z2552 113),Z5855,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3527,Z6843,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3613,Z6912,(R u65 Z26 65)⟩,⟨Z1132,(R (R (R Z4765 u14 14) u72 72) u78 78),(R Z7647 u24 24),Z1132⟩,⟨Z1834,(R Z5294 u120 120),Z1834,Z1834⟩,⟨(R u113 Z2613 113),(R Z5984 u24 24),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3861,(R Z7109 u24 24),(R (R Z190 u72 72) u84 84)⟩,⟨Z1330,(R Z4857 u72 72),(R (R Z7841 u64 64) u128 128),Z1330⟩,⟨(R u39 Z2033 39),(R Z5407 u84 84),(R u39 Z2033 39),(R u39 Z2033 39)⟩,⟨(R u39 Z2807 39),Z6190,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z495,(R (R Z4162 u14 14) u78 78),Z7253,Z495⟩,⟨(R Z1461 u84 84),(R (R (R Z5098 u14 14) u78 78) u120 120),(R Z1461 u84 84),(R Z1461 u84 84)⟩,⟨(R u44 Z2253 44),Z5595,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R u123 Z3033 123),(R Z6451 u24 24),(R u123 Z3033 123),(R u123 Z3033 123)⟩⟩,⟨⟨Z895,Z4404,(R Z7501 u24 24),Z895⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5175 u14 14) u78 78),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨Z2435,(R Z5739 u120 120),Z2435,Z2435⟩,⟨Z3333,(R (R Z6686 u64 64) u128 128),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3647,Z6986,(R u1 Z43 1)⟩,⟨Z1168,(R (R Z4787 u72 72) u84 84),(R (R (R Z7686 u24 24) u64 64) u128 128),Z1168⟩,⟨(R Z1866 u108 108),(R Z5321 u84 84),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2662,(R (R Z6028 u64 64) u128 128),Z2662,Z2662⟩⟩,⟨⟨Z270,Z3886,Z7139,Z270⟩,⟨Z1357,(R Z4891 u72 72),Z1357,Z1357⟩,⟨Z2050,Z5440,Z2050,Z2050⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z6246 u24 24),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u76 Z539 76),(R (R Z4182 u14 14) u78 78),Z7311,(R u76 Z539 76)⟩,⟨(R u93 Z1490 93),(R (R Z5115 u14 14) u78 78),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2306 45),Z5623,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3052,Z6498,Z3052,Z3052⟩⟩,⟨⟨Z936,(R Z4498 u120 120),Z7535,Z936⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5191 u14 14) u78 78),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2506 113),Z5773,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3395,(R Z6767 u24 24),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3730,Z7039,(R u1 Z90 1)⟩,⟨Z1190,(R (R Z4809 u72 72) u120 120),(R (R Z7726 u64 64) u128 128),Z1190⟩,⟨Z1945,(R Z5358 u84 84),Z1945,Z1945⟩,⟨Z2731,(R (R Z6098 u64 64) u128 128),Z2731,Z2731⟩⟩,⟨⟨Z340,(R Z4028 u72 72),Z7183,Z340⟩,⟨(R u123 Z1396 123),(R (R Z5063 u14 14) u78 78),(R u123 Z1396 123),(R u123 Z1396 123)⟩,⟨(R u44 Z2140 44),(R Z5503 u120 120),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z2968,(R (R Z6292 u64 64) u128 128),Z2968,Z2968⟩⟩,⟨⟨(R u76 Z599 76),Z4234,(R Z7337 u24 24),(R u76 Z599 76)⟩,⟨(R u29 Z1509 29),(R (R Z5133 u14 14) u78 78),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2328 109),Z5658,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6540,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z991,Z4604,(R (R (R Z7577 u24 24) u64 64) u128 128),Z991⟩,⟨Z1756,Z5216,Z1756,Z1756⟩,⟨(R u49 Z2523 49),(R Z5813 u120 120),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3467,(R Z6823 u24 24),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3795,(R Z7083 u24 24),(R u65 Z128 65)⟩,⟨Z1254,(R Z4831 u72 72),Z7772,Z1254⟩,⟨Z1971,(R Z5381 u84 84),Z1971,Z1971⟩,⟨Z2777,Z6138,Z2777,Z2777⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4135 u14 14) u78 78),(R Z7227 u24 24),(R u1 Z408 1)⟩,⟨Z1428,(R (R (R Z5081 u14 14) u78 78) u84 84),Z1428,Z1428⟩,⟨(R Z2188 u108 108),Z5548,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2989,Z6410,Z2989,Z2989⟩⟩,⟨⟨(R u80 Z755 80),(R Z4294 u84 84),(R (R Z7369 u64 64) u128 128),(R u80 Z755 80)⟩,⟨(R u29 Z1567 29),(R (R Z5151 u14 14) u78 78),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2383 45),Z5699,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R (R Z3233 u59 59) u64 64),Z6606,(R (R Z3233 u59 59) u64 64),(R (R Z3233 u59 59) u64 64)⟩⟩,⟨⟨(R u93 Z1076 93),(R Z4716 u120 120),Z7620,(R u93 Z1076 93)⟩,⟨(R Z1814 u103 103),Z5247,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2556 113),Z5866,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3536,(R (R Z6855 u64 64) u128 128),Z3536,Z3536⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3566,Z6870,(R u1 Z9 1)⟩,⟨Z1091,(R (R (R Z4753 u14 14) u72 72) u78 78),(R Z7633 u24 24),Z1091⟩,⟨Z1821,Z5258,Z1821,Z1821⟩,⟨(R u49 Z2576 49),Z5958,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z147,Z3813,Z7091,Z147⟩,⟨(R u93 Z1292 93),(R Z4838 u72 72),(R (R Z7790 u64 64) u128 128),(R u93 Z1292 93)⟩,⟨Z1976,(R Z5387 u84 84),Z1976,Z1976⟩,⟨(R Z2782 u120 120),Z6156,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4142 u14 14) u78 78),(R (R (R Z7237 u24 24) u64 64) u128 128),(R u65 Z447 65)⟩,⟨(R Z1439 u12 12),(R (R (R Z5086 u14 14) u78 78) u84 84),(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨Z2230,Z5569,Z2230,Z2230⟩,⟨Z2994,Z6426,Z2994,Z2994⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R Z4310 u84 84),(R (R Z7387 u64 64) u128 128),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u93 Z1582 93),(R (R Z5156 u14 14) u78 78),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2394 45),Z5710,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R Z3261 u128 128),(R (R Z6626 u64 64) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3618,(R (R Z6958 u64 64) u128 128),(R u65 Z31 65)⟩,⟨Z1137,(R Z4770 u72 72),(R Z7655 u24 24),Z1137⟩,⟨Z1845,Z5304,Z1845,Z1845⟩,⟨Z2628,Z5994,Z2628,Z2628⟩⟩,⟨⟨(R u1 Z206 1),Z3875,(R Z7115 u24 24),(R u1 Z206 1)⟩,⟨Z1342,(R Z4865 u72 72),Z1342,Z1342⟩,⟨(R u39 Z2038 39),(R (R Z5412 u84 84) u120 120),(R u39 Z2038 39),(R u39 Z2038 39)⟩,⟨(R (R Z2836 u103 103) u120 120),Z6204,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4167 u14 14) u78 78),Z7269,(R Z510 u78 78)⟩,⟨(R u29 Z1473 29),(R (R Z5103 u14 14) u78 78),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u44 (R Z2265 u12 12) 44),Z5603,(R u44 (R Z2265 u12 12) 44),(R u44 (R Z2265 u12 12) 44)⟩,⟨(R u123 Z3041 123),(R Z6460 u24 24),(R u123 Z3041 123),(R u123 Z3041 123)⟩⟩,⟨⟨Z906,Z4430,Z7512,Z906⟩,⟨(R u80 Z1640 80),(R (R Z5180 u14 14) u78 78),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u80 Z2476 80),Z5750,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3351,(R (R Z6708 u64 64) u128 128),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3677,Z6996,(R u65 Z64 65)⟩,⟨(R Z1173 u24 24),(R (R Z4794 u72 72) u84 84),(R (R Z7696 u64 64) u128 128),(R Z1173 u24 24)⟩,⟨Z1871,(R Z5333 u84 84),Z1871,Z1871⟩,⟨(R Z2678 u84 84),Z6058,(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R Z3984 u72 72),(R (R Z7151 u64 64) u128 128),(R (R Z295 u72 72) u78 78)⟩,⟨Z1368,(R (R Z4898 u72 72) u120 120),Z1368,Z1368⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z5459,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨(R u123 (R u113 Z2933 113) 123),Z6256,(R u123 (R u113 Z2933 113) 123),(R u123 (R u113 Z2933 113) 123)⟩⟩,⟨⟨(R u76 Z545 76),(R (R Z4188 u14 14) u78 78),(R Z7320 u24 24),(R u76 Z545 76)⟩,⟨(R u93 Z1495 93),(R (R Z5121 u14 14) u78 78),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2316 109),Z5638,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R Z3074 u59 59) u64 64),Z6512,(R (R Z3074 u59 59) u64 64),(R (R Z3074 u59 59) u64 64)⟩⟩,⟨⟨Z959,Z4518,Z7554,Z959⟩,⟨Z1733,(R Z5197 u84 84),Z1733,Z1733⟩,⟨(R u113 Z2511 113),(R Z5785 u120 120),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3417,Z6800,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3756,Z7048,(R u1 Z101 1)⟩,⟨Z1197,(R Z4814 u72 72),(R (R Z7740 u64 64) u128 128),Z1197⟩,⟨Z1953,(R Z5364 u84 84),Z1953,Z1953⟩,⟨Z2747,Z6115,Z2747,Z2747⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R Z4044 u72 72),Z7206,(R (R Z350 u72 72) u103 103)⟩,⟨(R u123 Z1406 123),(R (R (R Z5069 u14 14) u78 78) u120 120),(R u123 Z1406 123),(R u123 Z1406 123)⟩,⟨Z2170,Z5526,Z2170,Z2170⟩,⟨Z2975,Z6368,Z2975,Z2975⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z4246,Z7344,(R (R u76 Z615 76) u108 108)⟩,⟨(R u93 Z1533 93),(R (R Z5138 u14 14) u78 78),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2334 45),(R Z5668 u120 120),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3182 u64 64),Z6560,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z999,Z4620,(R (R Z7587 u64 64) u128 128),Z999⟩,⟨Z1762,Z5224,Z1762,Z1762⟩,⟨(R u49 Z2528 49),Z5844,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3496,Z6829,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3577,(R (R Z6882 u64 64) u128 128),(R u65 Z19 65)⟩,⟨(R Z1117 u24 24),(R (R (R Z4757 u14 14) u72 72) u78 78),(R Z7638 u24 24),(R Z1117 u24 24)⟩,⟨(R u44 Z1827 44),Z5274,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u49 Z2588 49),Z5966,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z163 u12 12),Z3829,Z7096,(R Z163 u12 12)⟩,⟨Z1316,(R (R Z4845 u72 72) u120 120),Z7804,Z1316⟩,⟨(R u39 Z1996 39),(R (R Z5399 u84 84) u120 120),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R Z2786 u120 120),Z6170,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R (R Z480 u12 12) u14 14),(R (R Z4147 u14 14) u78 78),Z7243,(R (R Z480 u12 12) u14 14)⟩,⟨(R u76 Z1445 76),(R (R Z5090 u14 14) u78 78),(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R Z2237 u108 108),Z5578,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z2998,Z6436,Z2998,Z2998⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4354 u120 120),(R Z7489 u24 24),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1592 93),(R (R (R Z5161 u14 14) u78 78) u120 120),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2398 45),Z5714,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3320,Z6660,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3633,(R Z6972 u24 24),(R u1 Z36 1)⟩,⟨Z1144,(R Z4777 u72 72),(R Z7662 u24 24),Z1144⟩,⟨Z1851,(R Z5308 u120 120),Z1851,Z1851⟩,⟨Z2648,Z6008,Z2648,Z2648⟩⟩,⟨⟨(R u65 Z233 65),Z3879,(R (R Z7127 u64 64) u128 128),(R u65 Z233 65)⟩,⟨Z1348,(R Z4873 u72 72),Z1348,Z1348⟩,⟨Z2042,(R Z5416 u84 84),Z2042,Z2042⟩,⟨Z2841,Z6220,Z2841,Z2841⟩⟩,⟨⟨Z530,(R (R Z4172 u14 14) u78 78),Z7284,Z530⟩,⟨(R u29 Z1483 29),(R (R Z5108 u14 14) u78 78),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2297 45),Z5610,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u123 Z3045 123),(R Z6476 u24 24),(R u123 Z3045 123),(R u123 Z3045 123)⟩⟩,⟨⟨Z927,Z4466,(R (R Z7521 u64 64) u128 128),Z927⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5184 u14 14) u78 78),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2493 49),(R Z5757 u120 120),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3357,Z6735,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3684,Z7011,(R u65 Z68 65)⟩,⟨Z1179,(R (R Z4798 u72 72) u84 84),Z7706,Z1179⟩,⟨(R u109 Z1917 109),(R Z5339 u84 84),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u49 Z2688 49),Z6068,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),(R Z3996 u72 72),Z7174,(R (R Z299 u72 72) u78 78)⟩,⟨(R Z1386 u59 59),(R Z4903 u72 72),(R Z1386 u59 59),(R Z1386 u59 59)⟩,⟨(R u109 Z2110 109),Z5476,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2947,Z6272,Z2947,Z2947⟩⟩,⟨⟨Z557,Z4200,Z7324,Z557⟩,⟨(R u93 Z1499 93),(R (R Z5125 u14 14) u78 78),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2320 109),Z5645,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3093,Z6524,Z3093,Z3093⟩⟩,⟨⟨Z980,Z4550,(R (R Z7565 u64 64) u128 128),Z980⟩,⟨Z1737,(R Z5203 u84 84),Z1737,Z1737⟩,⟨(R u113 Z2515 113),(R Z5798 u120 120),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3427,Z6810,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3762,Z7058,(R u65 Z115 65)⟩,⟨Z1229,(R (R Z4822 u72 72) u120 120),Z7754,Z1229⟩,⟨Z1962,(R Z5372 u84 84),Z1962,Z1962⟩,⟨Z2754,(R Z6124 u24 24),Z2754,Z2754⟩⟩,⟨⟨Z357,(R (R Z4124 u14 14) u78 78),Z7216,Z357⟩,⟨Z1415,(R (R (R Z5073 u14 14) u78 78) u84 84),Z1415,Z1415⟩,⟨Z2180,Z5533,Z2180,Z2180⟩,⟨Z2982,(R (R Z6398 u64 64) u128 128),Z2982,Z2982⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4262 u84 84),Z7356,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1554 29),(R (R Z5143 u14 14) u78 78),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2357 109),Z5675,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3205 u128 128),Z6578,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z1009,Z4672,Z7593,Z1009⟩,⟨Z1789,Z5232,Z1789,Z1789⟩,⟨(R u113 Z2549 113),Z5851,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3505,(R (R Z6838 u64 64) u128 128),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3589,Z6904,(R u65 Z23 65)⟩,⟨Z1122,(R (R (R Z4762 u14 14) u72 72) u78 78),(R Z7643 u24 24),Z1122⟩,⟨Z1831,Z5284,Z1831,Z1831⟩,⟨(R u113 Z2604 113),Z5978,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z167 u12 12),Z3848,(R (R Z7106 u64 64) u128 128),(R Z167 u12 12)⟩,⟨Z1325,(R Z4852 u72 72),(R (R Z7814 u64 64) u128 128),Z1325⟩,⟨(R u39 Z2002 39),(R Z5403 u84 84),(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R u39 Z2795 39),Z6184,(R u39 Z2795 39),(R u39 Z2795 39)⟩⟩,⟨⟨(R (R Z485 u12 12) u14 14),(R (R Z4154 u14 14) u78 78),Z7249,(R (R Z485 u12 12) u14 14)⟩,⟨Z1452,(R (R Z5095 u14 14) u78 78),Z1452,Z1452⟩,⟨(R u44 Z2247 44),Z5589,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u123 Z3030 123),(R (R Z6448 u64 64) u128 128),(R u123 Z3030 123),(R u123 Z3030 123)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4374,Z7495,(R u113 (R u65 Z876 65) 113)⟩,⟨Z1606,(R (R Z5172 u14 14) u78 78),Z1606,Z1606⟩,⟨(R u109 Z2420 109),(R Z5734 u120 120),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3326,(R (R Z6672 u64 64) u128 128),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3641,(R Z6979 u24 24),(R u1 Z40 1)⟩,⟨Z1148,(R Z4783 u72 72),(R (R (R Z7677 u24 24) u64 64) u128 128),Z1148⟩,⟨Z1860,Z5312,Z1860,Z1860⟩,⟨Z2652,Z6018,Z2652,Z2652⟩⟩,⟨⟨Z259,Z3883,Z7133,Z259⟩,⟨Z1354,(R Z4886 u72 72),Z1354,Z1354⟩,⟨Z2047,Z5434,Z2047,Z2047⟩,⟨(R Z2861 u64 64),Z6238,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R Z536 u12 12),(R (R Z4178 u14 14) u78 78),(R Z7308 u24 24),(R Z536 u12 12)⟩,⟨(R u93 Z1487 93),(R (R Z5112 u14 14) u78 78),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2303 45),Z5615,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u123 Z3049 123),(R (R (R Z6492 u24 24) u64 64) u128 128),(R u123 Z3049 123),(R u123 Z3049 123)⟩⟩,⟨⟨(R Z932 u84 84),Z4492,(R (R Z7530 u64 64) u128 128),(R Z932 u84 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5188 u14 14) u78 78) u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2498 49),(R Z5770 u120 120),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3378,Z6742,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z87,Z3725,(R (R Z7026 u64 64) u128 128),Z87⟩,⟨Z1183,(R Z4806 u72 72),Z7720,Z1183⟩,⟨Z1937,(R Z5350 u84 84),Z1937,Z1937⟩,⟨(R u113 Z2719 113),Z6084,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u39 Z310 39),(R Z4006 u72 72),Z7179,(R u39 Z310 39)⟩,⟨(R u123 Z1393 123),(R (R Z5060 u14 14) u78 78),(R u123 Z1393 123),(R u123 Z1393 123)⟩,⟨(R u109 Z2122 109),(R Z5499 u120 120),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2962,(R (R Z6289 u64 64) u128 128),Z2962,Z2962⟩⟩,⟨⟨(R u76 Z594 76),Z4218,(R Z7333 u24 24),(R u76 Z594 76)⟩,⟨(R u29 Z1504 29),(R (R Z5129 u14 14) u78 78),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2324 109),Z5651,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6534,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z985 u84 84),Z4567,(R Z7570 u24 24),(R Z985 u84 84)⟩,⟨Z1752,Z5210,Z1752,Z1752⟩,⟨(R u113 Z2519 113),(R Z5807 u120 120),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3463,(R Z6819 u24 24),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3773,Z7065,(R u65 Z125 65)⟩,⟨(R (R Z1251 u72 72) u120 120),(R Z4826 u72 72),(R (R Z7765 u64 64) u128 128),(R (R Z1251 u72 72) u120 120)⟩,⟨Z1967,(R (R Z5378 u84 84) u120 120),Z1967,Z1967⟩,⟨Z2768,Z6132,Z2768,Z2768⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R Z4131 u14 14) u78 78),Z7221,(R (R Z377 u16 16) u24 24)⟩,⟨Z1422,(R (R (R Z5077 u14 14) u78 78) u84 84),Z1422,Z1422⟩,⟨(R Z2185 u108 108),Z5541,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2986,Z6405,Z2986,Z2986⟩⟩,⟨⟨(R Z747 u16 16),(R Z4285 u84 84),Z7364,(R Z747 u16 16)⟩,⟨(R u29 Z1564 29),(R (R Z5147 u14 14) u78 78),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2363 109),Z5691,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3209,Z6592,Z3209,Z3209⟩⟩,⟨⟨(R u29 Z1057 29),Z4702,(R (R Z7604 u64 64) u128 128),(R u29 Z1057 29)⟩,⟨Z1811,Z5242,Z1811,Z1811⟩,⟨(R u113 Z2553 113),Z5861,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3528,(R (R Z6847 u64 64) u128 128),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3614,Z6913,(R u65 Z27 65)⟩,⟨Z1133,(R (R (R Z4766 u14 14) u72 72) u78 78),(R Z7648 u24 24),Z1133⟩,⟨(R u44 Z1835 44),Z5295,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u113 Z2614 113),Z5986,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z194,Z3866,(R Z7110 u24 24),Z194⟩,⟨Z1335,(R Z4858 u72 72),(R (R Z7847 u64 64) u128 128),Z1335⟩,⟨(R u39 Z2034 39),(R (R Z5408 u84 84) u120 120),(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨Z2828,Z6192,Z2828,Z2828⟩⟩,⟨⟨(R u76 Z499 76),(R (R Z4163 u14 14) u78 78),Z7259,(R u76 Z499 76)⟩,⟨(R u29 Z1468 29),(R (R Z5099 u14 14) u78 78),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u44 Z2254 44),Z5596,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u123 Z3034 123),(R Z6452 u24 24),(R u123 Z3034 123),(R u123 Z3034 123)⟩⟩,⟨⟨Z897,(R Z4406 u120 120),(R Z7503 u24 24),Z897⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z5176 u14 14) u78 78),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u44 Z2440 44),Z5740,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3335,(R (R Z6688 u64 64) u128 128),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3649,Z6989,(R u1 Z44 1)⟩,⟨(R Z1169 u24 24),(R (R Z4788 u72 72) u84 84),Z7688,(R Z1169 u24 24)⟩,⟨Z1867,(R Z5322 u84 84),Z1867,Z1867⟩,⟨Z2668,Z6030,Z2668,Z2668⟩⟩,⟨⟨(R Z272 u14 14),(R (R (R Z3978 u14 14) u72 72) u78 78),(R (R Z7144 u64 64) u128 128),(R Z272 u14 14)⟩,⟨Z1358,(R Z4892 u72 72),Z1358,Z1358⟩,⟨Z2056,Z5444,Z2056,Z2056⟩,⟨(R u49 Z2901 49),(R Z6248 u24 24),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u76 Z541 76),(R (R Z4183 u14 14) u78 78),Z7314,(R u76 Z541 76)⟩,⟨(R u93 Z1491 93),(R (R Z5116 u14 14) u78 78),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2312 45),Z5633,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u44 Z3066 44),Z6500,(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨Z941,Z4506,Z7536,Z941⟩,⟨Z1712,(R (R Z5192 u14 14) u78 78),Z1712,Z1712⟩,⟨(R u113 Z2507 113),(R Z5775 u120 120),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3397,(R (R Z6778 u64 64) u128 128),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3732,(R Z7041 u24 24),(R u1 Z91 1)⟩,⟨Z1193,(R Z4810 u72 72),(R (R Z7729 u64 64) u128 128),Z1193⟩,⟨Z1947,(R (R Z5359 u84 84) u120 120),Z1947,Z1947⟩,⟨Z2734,(R (R Z6100 u64 64) u128 128),Z2734,Z2734⟩⟩,⟨⟨Z343,(R Z4030 u72 72),Z7185,Z343⟩,⟨(R u123 Z1401 123),(R (R Z5064 u14 14) u78 78),(R u123 Z1401 123),(R u123 Z1401 123)⟩,⟨(R u44 Z2150 44),Z5516,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2969,Z6350,Z2969,Z2969⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4236,(R Z7338 u24 24),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u93 Z1527 93),(R (R (R Z5134 u14 14) u78 78) u120 120),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2329,(R Z5659 u120 120),Z2329,Z2329⟩,⟨Z3158,Z6546,Z3158,Z3158⟩⟩,⟨⟨Z992,(R Z4606 u120 120),Z7579,Z992⟩,⟨Z1758,Z5217,Z1758,Z1758⟩,⟨(R u49 Z2524 49),(R Z5839 u120 120),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3488,(R Z6824 u24 24),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3797,Z7084,(R u65 Z129 65)⟩,⟨(R u29 Z1255 29),(R (R Z4834 u72 72) u120 120),(R (R Z7775 u64 64) u128 128),(R u29 Z1255 29)⟩,⟨Z1972,(R Z5383 u84 84),Z1972,Z1972⟩,⟨Z2778,Z6146,Z2778,Z2778⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4136 u14 14) u78 78),(R Z7228 u24 24),(R u1 Z421 1)⟩,⟨Z1431,(R (R (R Z5082 u14 14) u78 78) u84 84),Z1431,Z1431⟩,⟨Z2189,Z5550,Z2189,Z2189⟩,⟨Z2990,Z6412,Z2990,Z2990⟩⟩,⟨⟨Z776,(R Z4296 u84 84),Z7371,Z776⟩,⟨(R u29 Z1568 29),(R (R Z5152 u14 14) u78 78),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z5700,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨(R (R Z3234 u59 59) u64 64),Z6608,(R (R Z3234 u59 59) u64 64),(R (R Z3234 u59 59) u64 64)⟩⟩,⟨⟨(R u93 Z1077 93),(R Z4718 u120 120),(R (R Z7622 u64 64) u128 128),(R u93 Z1077 93)⟩,⟨Z1815,Z5248,Z1815,Z1815⟩,⟨(R u113 Z2557 113),Z5868,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3540,Z6857,Z3540,Z3540⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3572,(R (R Z6873 u64 64) u128 128),(R u1 Z10 1)⟩,⟨Z1095,(R (R (R Z4754 u14 14) u72 72) u78 78),(R Z7634 u24 24),Z1095⟩,⟨Z1822,(R Z5264 u120 120),Z1822,Z1822⟩,⟨(R u49 Z2578 49),Z5960,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z148,Z3823,Z7092,Z148⟩,⟨Z1304,(R Z4840 u72 72),(R (R Z7793 u64 64) u128 128),Z1304⟩,⟨(R u39 Z1983 39),(R Z5388 u84 84),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R Z2783 u120 120),Z6160,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4143 u14 14) u78 78),Z7239,(R u65 Z452 65)⟩,⟨Z1440,(R (R (R Z5087 u14 14) u78 78) u84 84),Z1440,Z1440⟩,⟨(R u123 Z2231 123),Z5572,(R u123 Z2231 123),(R u123 Z2231 123)⟩,⟨Z2995,Z6428,Z2995,Z2995⟩⟩,⟨⟨(R u80 (R (R Z827 u72 72) u78 78) 80),Z4336,(R (R Z7391 u64 64) u128 128),(R u80 (R (R Z827 u72 72) u78 78) 80)⟩,⟨(R u93 Z1583 93),(R (R Z5158 u14 14) u78 78),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2395 45),Z5711,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3317,(R (R Z6628 u64 64) u128 128),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3619,(R Z6959 u24 24),(R u65 Z32 65)⟩,⟨Z1140,(R Z4771 u72 72),(R Z7657 u24 24),Z1140⟩,⟨Z1847,Z5305,Z1847,Z1847⟩,⟨Z2645,Z5996,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z221 65),Z3876,(R (R (R Z7117 u24 24) u64 64) u128 128),(R u65 Z221 65)⟩,⟨Z1343,(R Z4869 u72 72),Z1343,Z1343⟩,⟨(R u39 Z2039 39),(R (R Z5413 u84 84) u120 120),(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R (R Z2837 u103 103) u120 120),Z6210,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z512,(R (R Z4168 u14 14) u78 78),(R (R Z7271 u64 64) u128 128),Z512⟩,⟨(R u29 Z1474 29),(R (R Z5104 u14 14) u78 78),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u44 (R Z2266 u12 12) 44),Z5605,(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,⟨(R u123 Z3042 123),(R Z6464 u24 24),(R u123 Z3042 123),(R u123 Z3042 123)⟩⟩,⟨⟨Z907,Z4444,Z7513,Z907⟩,⟨(R u80 Z1646 80),(R (R Z5181 u14 14) u78 78),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R (R Z2482 u108 108) u128 128),Z5752,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨Z3352,(R Z6719 u24 24),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3679,Z7001,(R u65 Z65 65)⟩,⟨Z1175,(R (R (R Z4795 u72 72) u84 84) u120 120),Z7699,Z1175⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z5335 u84 84),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R (R Z2679 u84 84) u120 120),Z6060,(R (R Z2679 u84 84) u120 120),(R (R Z2679 u84 84) u120 120)⟩⟩,⟨⟨(R Z296 u72 72),(R (R Z3986 u72 72) u84 84),(R (R Z7162 u64 64) u128 128),(R Z296 u72 72)⟩,⟨Z1381,(R (R Z4899 u72 72) u120 120),Z1381,Z1381⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z5464,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨(R u123 (R u113 Z2934 113) 123),Z6260,(R u123 (R u113 Z2934 113) 123),(R u123 (R u113 Z2934 113) 123)⟩⟩,⟨⟨(R u76 Z546 76),(R Z4190 u84 84),Z7321,(R u76 Z546 76)⟩,⟨(R u93 Z1496 93),(R (R Z5122 u14 14) u78 78),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2317 109),Z5641,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u123 Z3080 123),Z6516,(R u123 Z3080 123),(R u123 Z3080 123)⟩⟩,⟨⟨Z960,Z4534,(R (R Z7556 u64 64) u128 128),Z960⟩,⟨Z1734,(R Z5198 u84 84),Z1734,Z1734⟩,⟨(R u113 Z2512 113),Z5786,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3418,(R (R Z6805 u64 64) u128 128),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3758,Z7054,(R u1 Z102 1)⟩,⟨Z1198,(R Z4815 u72 72),Z7742,Z1198⟩,⟨Z1954,(R Z5368 u84 84),Z1954,Z1954⟩,⟨Z2748,Z6118,Z2748,Z2748⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R Z4046 u72 72),Z7209,(R (R Z351 u72 72) u103 103)⟩,⟨Z1407,(R (R Z5070 u14 14) u78 78),Z1407,Z1407⟩,⟨Z2171,Z5527,Z2171,Z2171⟩,⟨Z2976,Z6378,Z2976,Z2976⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4248,Z7347,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1535 93),(R (R Z5139 u14 14) u78 78),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2335 45),Z5669,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3183,(R (R Z6566 u64 64) u128 128),Z3183,Z3183⟩⟩,⟨⟨Z1003,Z4650,Z7589,Z1003⟩,⟨Z1763,Z5229,Z1763,Z1763⟩,⟨(R u49 Z2530 49),Z5845,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3498,Z6831,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3581,Z6887,(R u65 Z20 65)⟩,⟨(R Z1118 u24 24),(R (R (R Z4758 u14 14) u72 72) u78 78),(R Z7639 u24 24),(R Z1118 u24 24)⟩,⟨Z1828,Z5276,Z1828,Z1828⟩,⟨(R u49 Z2591 49),Z5968,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z164,Z3830,Z7097,Z164⟩,⟨Z1321,(R Z4846 u72 72),Z7805,Z1321⟩,⟨(R u39 Z1998 39),(R Z5400 u84 84),(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨Z2787,Z6172,Z2787,Z2787⟩⟩,⟨⟨(R (R Z481 u12 12) u14 14),(R (R Z4148 u14 14) u78 78),Z7244,(R (R Z481 u12 12) u14 14)⟩,⟨Z1446,(R (R Z5091 u14 14) u78 78),Z1446,Z1446⟩,⟨(R u44 Z2243 44),Z5579,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u123 Z3026 123),Z6438,(R u123 Z3026 123),(R u123 Z3026 123)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4356 u120 120),Z7490,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1593 93),(R (R Z5162 u14 14) u78 78),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2409 109),Z5716,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3323,Z6662,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3635,(R Z6973 u24 24),(R u1 Z37 1)⟩,⟨Z1145,(R (R Z4780 u72 72) u120 120),(R Z7664 u24 24),Z1145⟩,⟨Z1854,(R Z5309 u120 120),Z1854,Z1854⟩,⟨Z2649,Z6012,Z2649,Z2649⟩⟩,⟨⟨Z244,Z3880,Z7128,Z244⟩,⟨Z1350,(R Z4874 u72 72),Z1350,Z1350⟩,⟨Z2044,Z5419,Z2044,Z2044⟩,⟨Z2843,Z6224,Z2843,Z2843⟩⟩,⟨⟨Z531,(R (R (R Z4174 u14 14) u78 78) u120 120),(R (R Z7286 u64 64) u128 128),Z531⟩,⟨(R u93 Z1484 93),(R (R Z5109 u14 14) u78 78),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2299 45),Z5611,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u123 Z3046 123),(R Z6480 u24 24),(R u123 Z3046 123),(R u123 Z3046 123)⟩⟩,⟨⟨Z929,Z4469,Z7522,Z929⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5185 u14 14) u78 78),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2494 49),Z5758,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3359,(R Z6736 u24 24),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3688,Z7012,(R u65 Z69 65)⟩,⟨Z1180,(R Z4799 u72 72),Z7709,Z1180⟩,⟨(R Z1920 u103 103),(R Z5342 u84 84),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2708 113),Z6070,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z300,(R Z3998 u72 72),Z7175,Z300⟩,⟨Z1388,(R (R (R Z5057 u14 14) u78 78) u84 84),Z1388,Z1388⟩,⟨(R u109 Z2115 109),Z5488,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2953,Z6276,Z2953,Z2953⟩⟩,⟨⟨Z564,Z4202,Z7326,Z564⟩,⟨Z1500,(R (R Z5126 u14 14) u78 78),Z1500,Z1500⟩,⟨(R u109 Z2321 109),Z5646,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R (R Z3104 u108 108) u128 128),(R (R Z6529 u64 64) u128 128),(R (R Z3104 u108 108) u128 128),(R (R Z3104 u108 108) u128 128)⟩⟩,⟨⟨Z981,Z4553,(R Z7567 u24 24),Z981⟩,⟨Z1749,(R (R Z5204 u84 84) u120 120),Z1749,Z1749⟩,⟨(R u113 Z2516 113),Z5799,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3430,Z6812,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3763,Z7060,(R u65 Z116 65)⟩,⟨(R (R Z1248 u72 72) u84 84),(R Z4823 u72 72),(R (R Z7758 u64 64) u128 128),(R (R Z1248 u72 72) u84 84)⟩,⟨Z1963,(R Z5373 u84 84),Z1963,Z1963⟩,⟨Z2755,Z6126,Z2755,Z2755⟩⟩,⟨⟨Z360,(R (R (R Z4126 u14 14) u78 78) u84 84),Z7217,Z360⟩,⟨Z1417,(R (R (R Z5074 u14 14) u78 78) u84 84),Z1417,Z1417⟩,⟨Z2182,Z5536,Z2182,Z2182⟩,⟨Z2983,(R (R Z6400 u64 64) u128 128),Z2983,Z2983⟩⟩,⟨⟨Z724,(R Z4274 u84 84),Z7357,Z724⟩,⟨(R u29 Z1555 29),(R (R (R Z5144 u14 14) u78 78) u120 120),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2358 109),Z5679,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3206 u128 128),Z6580,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z1042,Z4676,(R (R Z7596 u64 64) u128 128),Z1042⟩,⟨Z1799,Z5233,Z1799,Z1799⟩,⟨(R u113 Z2550 113),Z5852,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3506,Z6839,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3591,(R Z6905 u24 24),(R u65 Z24 65)⟩,⟨Z1124,(R (R (R Z4763 u14 14) u72 72) u78 78),(R Z7644 u24 24),Z1124⟩,⟨(R u44 Z1832 44),Z5292,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u113 Z2605 113),Z5980,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u76 Z176 76),Z3854,(R Z7107 u24 24),(R u76 Z176 76)⟩,⟨Z1327,(R (R Z4855 u72 72) u120 120),(R (R Z7816 u64 64) u128 128),Z1327⟩,⟨Z2030,(R (R Z5404 u84 84) u120 120),Z2030,Z2030⟩,⟨Z2796,(R Z6186 u24 24),Z2796,Z2796⟩⟩,⟨⟨(R u76 Z488 76),(R (R Z4155 u14 14) u78 78),Z7251,(R u76 Z488 76)⟩,⟨(R u76 Z1455 76),(R (R Z5096 u14 14) u78 78),(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u44 Z2248 44),Z5591,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u123 Z3031 123),(R Z6449 u24 24),(R u123 Z3031 123),(R u123 Z3031 123)⟩⟩,⟨⟨Z883,Z4378,Z7498,Z883⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z5173 u14 14) u78 78),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u109 Z2421 109),Z5735,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3328,Z6676,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3642,(R (R (R Z6981 u24 24) u64 64) u128 128),(R u1 Z41 1)⟩,⟨Z1164,(R (R Z4785 u72 72) u84 84),(R (R (R Z7681 u24 24) u64 64) u128 128),Z1164⟩,⟨Z1863,(R Z5317 u84 84),Z1863,Z1863⟩,⟨Z2653,Z6020,Z2653,Z2653⟩⟩,⟨⟨Z260,Z3884,(R (R Z7136 u64 64) u128 128),Z260⟩,⟨Z1355,(R Z4887 u72 72),Z1355,Z1355⟩,⟨Z2048,Z5436,Z2048,Z2048⟩,⟨(R (R Z2864 u24 24) u64 64),Z6242,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R Z537 u12 12),(R (R Z4179 u14 14) u78 78),Z7309,(R Z537 u12 12)⟩,⟨(R u93 Z1488 93),(R (R Z5113 u14 14) u78 78),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2304 45),Z5616,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u123 Z3050 123),Z6494,(R u123 Z3050 123),(R u123 Z3050 123)⟩⟩,⟨⟨(R Z933 u84 84),Z4494,Z7533,(R Z933 u84 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5189 u14 14) u78 78) u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2499 49),Z5771,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3392,(R (R Z6747 u64 64) u128 128),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z88,Z3726,(R (R Z7030 u64 64) u128 128),Z88⟩,⟨Z1184,(R Z4807 u72 72),(R (R Z7722 u64 64) u128 128),Z1184⟩,⟨Z1940,(R Z5352 u84 84),Z1940,Z1940⟩,⟨(R u113 Z2720 113),Z6088,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u39 Z315 39),(R Z4014 u72 72),Z7180,(R u39 Z315 39)⟩,⟨Z1394,(R (R Z5061 u14 14) u78 78),Z1394,Z1394⟩,⟨Z2133,Z5500,Z2133,Z2133⟩,⟨Z2965,(R (R Z6290 u64 64) u128 128),Z2965,Z2965⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4220,(R Z7334 u24 24),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u29 Z1505 29),(R (R Z5131 u14 14) u78 78),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2325 109),Z5653,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6536,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z986 u84 84),Z4585,(R Z7572 u24 24),(R Z986 u84 84)⟩,⟨Z1753,Z5213,Z1753,Z1753⟩,⟨(R u113 Z2521 113),Z5808,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3464,(R Z6820 u24 24),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3793,(R (R Z7067 u64 64) u128 128),(R u65 Z126 65)⟩,⟨(R (R (R Z1252 u72 72) u84 84) u120 120),(R Z4827 u72 72),(R (R Z7767 u64 64) u128 128),(R (R (R Z1252 u72 72) u84 84) u120 120)⟩,⟨Z1968,(R Z5379 u84 84),Z1968,Z1968⟩,⟨Z2769,Z6134,Z2769,Z2769⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (R Z4132 u14 14) u78 78),Z7222,(R (R Z378 u16 16) u24 24)⟩,⟨Z1424,(R (R (R Z5078 u14 14) u78 78) u84 84),Z1424,Z1424⟩,⟨(R Z2186 u108 108),Z5544,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2987,Z6406,Z2987,Z2987⟩⟩,⟨⟨(R Z748 u16 16),(R Z4288 u84 84),Z7365,(R Z748 u16 16)⟩,⟨(R u29 Z1565 29),(R (R Z5148 u14 14) u78 78),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R Z2381 u78 78),Z5693,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3211,(R (R Z6598 u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨Z1065,Z4706,Z7606,Z1065⟩,⟨(R Z1812 u103 103),Z5244,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2554 113),(R Z5863 u120 120),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3531,Z6848,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3615,(R (R Z6931 u64 64) u128 128),(R u65 Z28 65)⟩,⟨Z1134,(R (R (R Z4767 u14 14) u72 72) u78 78),(R (R (R Z7651 u24 24) u64 64) u128 128),Z1134⟩,⟨(R u44 Z1836 44),Z5297,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u123 (R u113 Z2615 113) 123),Z5988,(R u123 (R u113 Z2615 113) 123),(R u123 (R u113 Z2615 113) 123)⟩⟩,⟨⟨(R u1 Z195 1),Z3868,(R Z7112 u24 24),(R u1 Z195 1)⟩,⟨Z1336,(R Z4859 u72 72),(R (R Z7850 u64 64) u128 128),Z1336⟩,⟨(R u39 Z2035 39),(R Z5409 u84 84),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨Z2831,Z6196,Z2831,Z2831⟩⟩,⟨⟨(R u76 Z500 76),(R (R Z4164 u14 14) u78 78),Z7262,(R u76 Z500 76)⟩,⟨(R u29 Z1469 29),(R (R Z5100 u14 14) u78 78),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u44 Z2259 44),Z5598,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨(R u123 Z3035 123),(R Z6454 u24 24),(R u123 Z3035 123),(R u123 Z3035 123)⟩⟩,⟨⟨Z901,Z4414,(R Z7506 u24 24),Z901⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R Z5177 u14 14) u78 78),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u44 Z2446 44),Z5741,(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3337,Z6692,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3651,(R (R Z6991 u64 64) u128 128),(R u1 Z45 1)⟩,⟨(R Z1170 u24 24),(R (R Z4789 u72 72) u84 84),Z7689,(R Z1170 u24 24)⟩,⟨(R Z1868 u108 108),(R Z5324 u84 84),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R Z2675 u120 120),Z6036,(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨Z283,(R (R (R Z3979 u14 14) u72 72) u78 78),Z7146,Z283⟩,⟨Z1359,(R (R Z4894 u72 72) u120 120),Z1359,Z1359⟩,⟨Z2067,Z5447,Z2067,Z2067⟩,⟨(R u123 (R u113 Z2921 113) 123),Z6250,(R u123 (R u113 Z2921 113) 123),(R u123 (R u113 Z2921 113) 123)⟩⟩,⟨⟨(R u76 Z542 76),(R (R Z4184 u14 14) u78 78),Z7315,(R u76 Z542 76)⟩,⟨(R u93 Z1492 93),(R (R Z5117 u14 14) u78 78),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2313 109),(R Z5634 u120 120),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3067,Z6502,Z3067,Z3067⟩⟩,⟨⟨Z942,Z4510,(R (R Z7538 u64 64) u128 128),Z942⟩,⟨Z1723,(R Z5194 u84 84),Z1723,Z1723⟩,⟨(R u113 Z2508 113),Z5776,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3399,Z6793,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3733,Z7042,(R u1 Z92 1)⟩,⟨Z1194,(R Z4811 u72 72),(R (R Z7731 u64 64) u128 128),Z1194⟩,⟨Z1948,(R Z5361 u84 84),Z1948,Z1948⟩,⟨Z2736,Z6108,Z2736,Z2736⟩⟩,⟨⟨(R Z347 u72 72),(R (R Z4034 u72 72) u120 120),(R (R Z7187 u64 64) u128 128),(R Z347 u72 72)⟩,⟨(R u123 Z1402 123),(R (R Z5066 u14 14) u78 78),(R u123 Z1402 123),(R u123 Z1402 123)⟩,⟨(R u44 Z2151 44),Z5521,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2970,Z6358,Z2970,Z2970⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R Z4238 u120 120),(R Z7339 u24 24),(R u80 (R u76 Z603 76) 80)⟩,⟨(R u93 Z1528 93),(R (R Z5135 u14 14) u78 78),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2330 45),Z5661,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3179 u64 64),Z6548,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z993,(R Z4608 u120 120),Z7580,Z993⟩,⟨Z1759,(R Z5218 u120 120),Z1759,Z1759⟩,⟨(R u49 Z2525 49),Z5841,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3489,(R Z6825 u24 24),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3799,Z7085,(R u65 Z130 65)⟩,⟨(R u93 Z1281 93),(R Z4835 u72 72),Z7783,(R u93 Z1281 93)⟩,⟨Z1973,(R Z5384 u84 84),Z1973,Z1973⟩,⟨Z2779,Z6148,Z2779,Z2779⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4138 u14 14) u78 78),(R Z7229 u24 24),(R u65 Z440 65)⟩,⟨(R Z1436 u12 12),(R (R (R Z5083 u14 14) u78 78) u84 84),(R Z1436 u12 12),(R Z1436 u12 12)⟩,⟨(R u44 Z2198 44),Z5554,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z2991,Z6414,Z2991,Z2991⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R (R Z4298 u84 84) u120 120),(R (R Z7376 u64 64) u128 128),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u29 Z1569 29),(R (R (R Z5153 u14 14) u78 78) u120 120),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2385 45),Z5701,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R Z3235 u64 64),Z6612,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u93 Z1082 93),Z4732,(R (R Z7626 u64 64) u128 128),(R u93 Z1082 93)⟩,⟨(R Z1817 u103 103),Z5252,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2558 113),(R Z5870 u120 120),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3542,Z6858,Z3542,Z3542⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38521 ok38521)
