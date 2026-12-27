import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s30945 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178833) (lf 57349) (lf 57349)) (node (lf 10478164998020038606868) (lf 774704902646890524) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12953559221) (lf 1130493675550572552) (lf 12953559221) (lf 12953559221)) (node (lf 7449944167) (lf 6125057700878335901710) (lf 7449944167) (lf 7449944167))) (node (node (lf 40133852274697) (lf 963853888912646168) (lf 40133852274697) (lf 40133852274697)) (node (lf 22542605918217) (lf 100066161770526) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535120453701) (lf 11140382747) (lf 44535120453701) (lf 44535120453701)) (node (lf 62129856946281) (lf 127554489745446) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 11745222795) (lf 684626310882066448) (lf 11745222795) (lf 11745222795)) (node (lf 131403384938639) (lf 95669054717996) (lf 131403384938639) (lf 131403384938639)) (node (lf 14430150867) (lf 138004279394360) (lf 14430150867) (lf 14430150867)) (node (lf 17248985321) (lf 936845490657034278) (lf 17248985321) (lf 17248985321))) (node (node (lf 6641530511650192507012) (lf 6715326495137909162008) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 30239992635415) (lf 8855401024664405458996) (lf 30239992635415) (lf 30239992635415)) (node (lf 761941) (lf 8560027915313891016712) (lf 761941) (lf 761941)) (node (lf 3195173) (lf 1153051260267364422) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1335435) (lf 3539297) (lf 1335435) (lf 1335435)) (node (lf 10551960982613777399822) (lf 8855247889082935050268) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12953575583) (lf 1107970729612066824) (lf 12953575583) (lf 12953575583)) (node (lf 16040911015) (lf 11812372500) (lf 16040911015) (lf 16040911015))) (node (node (lf 2885804043) (lf 98966985670696) (lf 2885804043) (lf 2885804043)) (node (lf 90068884478223274941366282) (lf 8855401012569777553438) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7047094345) (lf 16846258284) (lf 7047094345) (lf 7047094345)) (node (lf 141303419347177) (lf 15838576696) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 97316511015049) (lf 86871082516496) (lf 97316511015049) (lf 97316511015049)) (node (lf 132504104607889) (lf 1080958476085690412) (lf 132504104607889) (lf 132504104607889)) (node (lf 990909030104334484) (lf 1130517868967493702) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 17248952513) (lf 1153055656166457382) (lf 17248952513) (lf 17248952513))) (node (node (lf 87421443301523) (lf 94568200896536) (lf 87421443301523) (lf 87421443301523)) (node (lf 35737953558581) (lf 116560447045686) (lf 35737953558581) (lf 35737953558581)) (node (lf 14967038111) (lf 1044909887320424456) (lf 14967038111) (lf 14967038111)) (lf 3309867))) (node (node (node (lf 11074084997) (lf 3162479) (lf 11074084997) (lf 11074084997)) (node (lf 1351717) (lf 8855392004271011168284) (lf 1351717) (lf 1351717)) (node (lf 140750441922748) (lf 85221681070094) (lf 140750441922748) (lf 140750441922748)) (node (lf 7315742795) (lf 6125057705276382412822) (lf 7315742795) (lf 7315742795))) (node (node (lf 10537246859) (lf 1008900885470511148) (lf 10537246859) (lf 10537246859)) (node (lf 97318390292645) (lf 954862082686615592) (lf 97318390292645) (lf 97318390292645)) (node (lf 129757137731724) (lf 1044925283906158628) (lf 129757137731724) (lf 129757137731724)) (node (lf 16577880275) (lf 17181769832) (lf 16577880275) (lf 16577880275))) (node (node (lf 3422740499) (lf 6715398548333900709904) (lf 3422740499) (lf 3422740499)) (node (lf 16308920467) (lf 8264961095818015064110) (lf 16308920467) (lf 16308920467)) (node (lf 1108007568553951382) (lf 1130537662861443182) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3547567) (lf 1044949474571255888) (lf 3547567) (lf 3547567))) (node (node (lf 6715326495144419672198) (lf 8265006119719660945432) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 499755) (lf 8855401031261475225664) (lf 499755) (lf 499755)) (node (lf 1876131) (lf 1153051256106614792) (lf 1876131) (lf 1876131)) (lf 3359031))) (node (node (node (lf 2617434119) (lf 3375485) (lf 2617434119) (lf 2617434119)) (node (lf 30239724216359) (lf 94568603549726) (lf 30239724216359) (lf 30239724216359)) (node (lf 15369674949) (lf 1130534358286712852) (lf 15369674949) (lf 15369674949)) (node (lf 132507057823917) (lf 1153051257046138902) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 25840603750411) (lf 117653516124227) (lf 25840603750411) (lf 25840603750411)) (node (lf 25841409253391) (lf 589864) (lf 25841409253391) (lf 25841409253391)) (node (lf 62127843385361) (lf 1130538757541249062) (lf 62127843385361) (lf 62127843385361)) (node (lf 134705544077493) (lf 7305793448880598712356) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 86321931657363) (lf 117657408552976) (lf 86321931657363) (lf 86321931657363)) (node (lf 93091568025198314593222676) (lf 123156980039726) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 761883) (lf 9002686722688942260232) (lf 761883) (lf 761883)) (node (lf 3211543) (lf 1062977062656868408) (lf 3211543) (lf 3211543))) (node (node (lf 84122774184073) (lf 7084261378811794538524) (lf 84122774184073) (lf 84122774184073)) (node (lf 2056371) (lf 8855401042256591503444) (lf 2056371) (lf 2056371)) (node (lf 7315693605) (lf 8560027917512914272268) (lf 7315693605) (lf 7315693605)) (lf 3506497)))) (node (node (node (node (lf 548875) (lf 3277145) (lf 548875) (lf 548875)) (node (lf 121506572181645) (lf 8855211860285916020764) (lf 121506572181645) (lf 121506572181645)) (node (lf 12685058205) (lf 85221278416904) (lf 12685058205) (lf 12685058205)) (node (lf 7986864231) (lf 7305649321597894688782) (lf 7986864231) (lf 7986864231))) (node (node (lf 79791760605864921497911300) (lf 774708756574732316) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 57727112241161) (lf 8265006123018195828766) (lf 57727112241161) (lf 57727112241161)) (node (lf 5436416071) (lf 1441947) (lf 5436416071) (lf 5436416071)) (node (lf 1657386792662171752) (lf 13154779204) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 11745353871) (lf 6715299469142098378768) (lf 11745353871) (lf 11745353871)) (node (lf 8781505959783715651726) (lf 8264952087519248678956) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14430134419) (lf 138005084799032) (lf 14430134419) (lf 14430134419)) (node (lf 17181884648) (lf 882796790993584166) (lf 17181884648) (lf 17181884648))) (node (node (lf 7822230220957683957892) (lf 86871619387416) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 93696104730989123407855654) (lf 131953475846196) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1843421) (lf 747672308692598792) (lf 1843421) (lf 1843421)) (node (lf 3326245) (lf 1153055660864077932) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1089541) (lf 3260771) (lf 1089541) (lf 1089541)) (node (lf 999886538786652302) (lf 8264961085922410414108) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 864796144030826654) (lf 10403020812) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1908841) (lf 140749300727828) (lf 1908841) (lf 1908841))) (node (node (lf 765696608578928779) (lf 13086818344) (lf 765696608578928779) (lf 765696608578928779)) (node (lf 11745452171) (lf 131951999451166) (lf 11745452171) (lf 11745452171)) (node (lf 1486246156182241290) (lf 2097179) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 141303419347121) (lf 114362363281476) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 114908697043081) (lf 954842291477217296) (lf 114908697043081) (lf 114908697043081)) (node (lf 8855301943827497320592) (lf 8855392013067104190508) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1098999269653250196) (lf 1130534361642156102) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3162371) (lf 127555160834104) (lf 3162371) (lf 3162371))) (node (node (lf 100615985504407) (lf 8264952076524132401176) (lf 100615985504407) (lf 100615985504407)) (node (lf 35737953558553) (lf 123157516910646) (lf 35737953558553) (lf 35737953558553)) (node (lf 1153045214564942032) (lf 7305793433487435923464) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3440941))) (node (node (node (lf 13221601413) (lf 3457393) (lf 13221601413) (lf 13221601413)) (node (lf 88255274378863047984037892) (lf 117658213859356) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 565315) (lf 1130485979774369812) (lf 565315) (lf 565315)) (node (lf 16040943787) (lf 8781388851895389683734) (lf 16040943787) (lf 16040943787))) (node (node (lf 9731940485) (lf 11677491246) (lf 9731940485) (lf 9731940485)) (node (lf 97318390243469) (lf 100060390408232) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027382927) (lf 1130538757407031332) (lf 14027382927) (lf 14027382927)) (node (lf 2007157) (lf 17181868148) (lf 2007157) (lf 2007157))) (node (node (lf 12013723795) (lf 8264952072126085890064) (lf 12013723795) (lf 12013723795)) (node (lf 31339638579221) (lf 105564793733166) (lf 31339638579221) (lf 31339638579221)) (node (lf 6510272597) (lf 5460866824533992112136) (lf 6510272597) (lf 6510272597)) (node (lf 3293449) (lf 1062977067220303976) (lf 3293449) (lf 3293449))) (node (node (lf 7896026205551489900678) (lf 963853888912949272) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 11584834534455200006170) (lf 131954281152576) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1892515) (lf 81373255860236) (lf 1892515) (lf 1892515)) (lf 3211577))) (node (node (node (lf 9597689991) (lf 3473789) (lf 9597689991) (lf 9597689991)) (node (lf 56628003266567) (lf 8264925058224903012382) (lf 56628003266567) (lf 56628003266567)) (node (lf 1026937276495052932) (lf 1130493676490096662) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1957999) (lf 107763145932836) (lf 1957999) (lf 1957999))) (node (node (lf 9961448981879698046982) (lf 1597512) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 11142328850567594852390) (lf 14227767336) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 12396716473473078722576) (lf 138001998282822) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 1684411689229664310) (lf 1153029267752779812) (lf 1684411689229664310) (lf 1684411689229664310))) (node (node (lf 117108525670547) (lf 5829873772398985314328) (lf 117108525670547) (lf 117108525670547)) (node (lf 846776247694688404) (lf 8264961099116549947444) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 2056413) (lf 11812274184) (lf 2056413) (lf 2056413)) (node (lf 3391773) (lf 140753863868472) (lf 3391773) (lf 3391773))) (node (node (lf 84122707067016) (lf 8264852999531353325596) (lf 84122707067016) (lf 84122707067016)) (node (lf 9224227824150015983770) (lf 131955623329876) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15906709733) (lf 1153029266142167052) (lf 15906709733) (lf 15906709733)) (lf 3195205)))) (node (node (node (node (lf 1204357) (lf 3490139) (lf 1204357) (lf 1204357)) (node (lf 990895282651873420) (lf 7895990175650529263644) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4362592311) (lf 891797947497889800) (lf 4362592311) (lf 4362592311)) (node (lf 7986798631) (lf 96766553161742) (lf 7986798631) (lf 7986798631))) (node (node (lf 684626317392527492) (lf 89620801191966) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 57728185999369) (lf 1008893184392626206) (lf 57728185999369) (lf 57728185999369)) (node (lf 4899528713) (lf 13154607172) (lf 4899528713) (lf 4899528713)) (node (lf 141303419363565) (lf 15839133804) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 44531361898509) (lf 8264825971336519286800) (lf 44531361898509) (lf 44531361898509)) (node (lf 97318524526737) (lf 8264961094718503436332) (lf 97318524526737) (lf 97318524526737)) (node (lf 7852433477) (lf 1130517868833275972) (lf 7852433477) (lf 7852433477)) (node (lf 7852630109) (lf 140748628885542) (lf 7852630109) (lf 7852630109))) (node (node (lf 47830433718291) (lf 1008889885857480728) (lf 47830433718291) (lf 47830433718291)) (node (lf 105015642742935) (lf 954863182198407222) (lf 105015642742935) (lf 105015642742935)) (node (lf 1810589) (lf 1153012773199069192) (lf 1810589) (lf 1810589)) (lf 3260711))) (node (node (node (lf 1409392645) (lf 3260777) (lf 1409392645) (lf 1409392645)) (node (lf 303139) (lf 8855301932278463594524) (lf 303139) (lf 303139)) (node (lf 1441187619047702584) (lf 1130512367516958732) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 108807456308923179341512744) (lf 90170020102166) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 15944059559941) (lf 131948911853603) (lf 15944059559941) (lf 15944059559941)) (node (lf 59926403964965) (lf 963864884028997672) (lf 59926403964965) (lf 59926403964965)) (node (lf 14832771213) (lf 1130494776941264932) (lf 14832771213) (lf 14832771213)) (node (lf 132506789224625) (lf 127556637229126) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 936828446616682632) (lf 6420241635954756255760) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 3691421747) (lf 117659287601196) (lf 3691421747) (lf 3691421747)) (node (lf 5839052823) (lf 1130538760359821392) (lf 5839052823) (lf 5839052823)) (node (lf 3227907) (lf 17181311032) (lf 3227907) (lf 3227907))) (node (node (lf 118209782161559) (lf 7822239225953552613400) (lf 118209782161559) (lf 118209782161559)) (node (lf 31339638497305) (lf 1008911876090298432) (lf 31339638497305) (lf 31339638497305)) (node (lf 140752589652176) (lf 7674737322161552801800) (lf 140752589652176) (lf 140752589652176)) (lf 3408175))) (node (node (node (lf 7231862348606289805445) (lf 3342709) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 125906229502117) (lf 819741997224230942) (lf 125906229502117) (lf 125906229502117)) (node (lf 1614019) (lf 138000521658388) (lf 1614019) (lf 1614019)) (node (lf 7315742765) (lf 96767090032662) (lf 7315742765) (lf 7315742765))) (node (node (lf 95118293049477) (lf 963870386754863158) (lf 95118293049477) (lf 95118293049477)) (node (lf 130303739076749) (lf 963875879145439272) (lf 130303739076749) (lf 130303739076749)) (node (lf 130856783577286) (lf 91269867438118) (lf 130856783577286) (lf 130856783577286)) (node (lf 7852433461) (lf 8560036937906308562980) (lf 7852433461) (lf 7852433461))) (node (node (lf 1220629) (lf 105562780467216) (lf 1220629) (lf 1220629)) (node (lf 64324987412501) (lf 7896161322331974303790) (lf 64324987412501) (lf 64324987412501)) (node (lf 6510272537) (lf 6051171642093026263048) (lf 6510272537) (lf 6510272537)) (node (lf 3244301) (lf 140753327489132) (lf 3244301) (lf 3244301))) (node (node (lf 1677910037) (lf 8855392002071987912728) (lf 1677910037) (lf 1677910037)) (node (lf 1548443) (lf 14227767368) (lf 1548443) (lf 1548443)) (node (lf 8929278100447367282850) (lf 90169349013516) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3473723))) (node (node (node (lf 10134610055) (lf 89619861667856) (lf 10134610055) (lf 10134610055)) (node (lf 100617059360903) (lf 7822230222052832739358) (lf 100617059360903) (lf 100617059360903)) (node (lf 12027736542807803314182) (lf 1130511268676403222) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 132507192090799) (lf 129753378816036) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 87420906365063) (lf 14362632278) (lf 87420906365063) (lf 87420906365063)) (node (lf 105015240155303) (lf 1080987063388209192) (lf 105015240155303) (lf 105015240155303)) (node (lf 16175079633) (lf 138005085290612) (lf 16175079633) (lf 16175079633)) (node (lf 16577781975) (lf 8781695104366632828964) (lf 16577781975) (lf 16577781975))) (node (node (lf 117108525703317) (lf 7084252369413516525592) (lf 117108525703317) (lf 117108525703317)) (node (lf 9002857884217955877012) (lf 954862082686779444) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1826971) (lf 114358336749576) (lf 1826971) (lf 1826971)) (node (lf 3522845) (lf 8560226106682844512324) (lf 3522845) (lf 3522845))) (node (node (lf 253979) (lf 864776894657396764) (lf 253979) (lf 253979)) (node (lf 4362575901) (lf 1130480481410842632) (lf 4362575901) (lf 4362575901)) (node (lf 16443613413) (lf 675618013189423118) (lf 16443613413) (lf 16443613413)) (lf 3162439)))) (node (node (node (node (lf 1204359) (lf 3408225) (lf 1204359) (lf 1204359)) (node (lf 52228882882575) (lf 810733699665920028) (lf 52228882882575) (lf 52228882882575)) (node (lf 4228309023) (lf 1130531058946473992) (lf 4228309023) (lf 4228309023)) (node (lf 15638257863) (lf 1153029266276384782) (lf 15638257863) (lf 15638257863))) (node (node (lf 83572548509830) (lf 10940039198) (lf 83572548509830) (lf 83572548509830)) (node (lf 10920940896786378424328) (lf 8265096195010743402526) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 44535120437257) (lf 16846028880) (lf 44535120437257) (lf 44535120437257)) (node (lf 132507192074417) (lf 2097328) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1225023080250851340) (lf 8264843985735028801552) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 132503030849681) (lf 105564659515436) (lf 132503030849681) (lf 132503030849681)) (node (lf 117112149942421) (lf 1130534361507938372) (lf 117112149942421) (lf 117112149942421)) (node (lf 208914994659388) (lf 1153035864956862502) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 47830836371475) (lf 774702703623634968) (lf 47830836371475) (lf 47830836371475)) (node (lf 1107989974220161174) (lf 12214403126) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 15101321431) (lf 936845488643768328) (lf 15101321431) (lf 15101321431)) (lf 3408169))) (node (node (node (lf 4630683653) (lf 3195245) (lf 4630683653) (lf 4630683653)) (node (lf 1351843) (lf 1080949679992668188) (lf 1351843) (lf 1351843)) (node (lf 141300197744817) (lf 1130485979371716622) (lf 141300197744817) (lf 141300197744817)) (node (lf 16175145191) (lf 108861718052886) (lf 16175145191) (lf 16175145191))) (node (node (lf 86321394720907) (lf 783720904101576748) (lf 86321394720907) (lf 86321394720907)) (node (lf 11068532865973856059428) (lf 1008901980485435432) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 15906611341) (lf 882795697320525860) (lf 15906611341) (lf 15906611341)) (node (lf 7986913395) (lf 129756331606096) (lf 7986913395) (lf 7986913395))) (node (node (lf 936845489248239752) (lf 7895981161854204739600) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 12148170899) (lf 8264952088618760306734) (lf 12148170899) (lf 12148170899)) (node (lf 135804653068487) (lf 1130534363923857512) (lf 135804653068487) (lf 135804653068487)) (node (lf 3350935) (lf 140750643134532) (lf 3350935) (lf 3350935))) (node (node (lf 100615985488007) (lf 100065759117336) (lf 100615985488007) (lf 100615985488007)) (node (lf 11511056563710617518104) (lf 8265096213702441074752) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 1892581) (lf 8560226073697495678984) (lf 1892581) (lf 1892581)) (lf 3277107))) (node (node (node (lf 4764803079) (lf 3342711) (lf 4764803079) (lf 4764803079)) (node (lf 1026915284114751620) (lf 10603528222) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 11953940565910847266882) (lf 1130512368053829652) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 16175177963) (lf 140747555143702) (lf 16175177963) (lf 16175177963))) (node (node (lf 6346382602072256233604) (lf 1008913531800387648) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8707709976289488486540) (lf 116553870278696) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130856783495310) (lf 1130517866820010022) (lf 130856783495310) (lf 130856783495310)) (node (lf 134706483601589) (lf 140749300858916) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 46732801155093) (lf 9664266256) (lf 46732801155093) (lf 46732801155093)) (node (lf 64324987297813) (lf 8265105211006091182126) (lf 64324987297813) (lf 64324987297813)) (node (lf 5704851481) (lf 9002677715489687502856) (lf 5704851481) (lf 5704851481)) (node (lf 3408145) (lf 140750642249784) (lf 3408145) (lf 3408145))) (node (node (lf 1677893641) (lf 117657945423896) (lf 1677893641) (lf 1677893641)) (node (lf 1564827) (lf 1080987063388209224) (lf 1564827) (lf 1564827)) (node (lf 7047258181) (lf 114358605185036) (lf 7047258181) (lf 7047258181)) (lf 3375425))) (node (node (node (lf 13355901063) (lf 10939924496) (lf 13355901063) (lf 13355901063)) (node (lf 1035923583015338118) (lf 98966650126366) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14430036103) (lf 1130534358420930582) (lf 14430036103) (lf 14430036103)) (node (lf 16040943791) (lf 17181212708) (lf 16040943791) (lf 16040943791))) (node (node (lf 10671497359) (lf 15033172035) (lf 10671497359) (lf 10671497359)) (node (lf 131404458762415) (lf 783720897994670124) (lf 131404458762415) (lf 131404458762415)) (node (lf 15101206673) (lf 138001863180344) (lf 15101206673) (lf 15101206673)) (node (lf 1112522164304265398) (lf 1153052357497307172) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 99516339626117) (lf 8264843990133075312664) (lf 99516339626117) (lf 99516339626117)) (node (lf 31339772796951) (lf 12080185396) (lf 31339772796951) (lf 31339772796951)) (node (lf 1810525) (lf 134149546344456) (lf 1810525) (lf 1810525)) (node (lf 3473695) (lf 1153052359644790852) (lf 3473695) (lf 3473695))) (node (node (lf 1269899) (lf 1080949679992406044) (lf 1269899) (lf 1269899)) (node (lf 499765) (lf 1130485978969063432) (lf 499765) (lf 499765)) (node (lf 16443547813) (lf 9529917454) (lf 16443547813) (lf 16443547813)) (lf 3293511))))) (node (node (node (node (node (lf 90117) (lf 3244369) (lf 90117) (lf 90117)) (node (lf 10478164998020038606860) (lf 7822194192156302082076) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12953559213) (lf 747682759421771784) (lf 12953559213) (lf 12953559213)) (node (lf 7986815079) (lf 792723703900438542) (lf 7986815079) (lf 7986815079))) (node (node (lf 40134926016521) (lf 10939990040) (lf 40134926016521) (lf 40134926016521)) (node (lf 57727112241189) (lf 864777994706092062) (lf 57727112241189) (lf 57727112241189)) (node (lf 4899528773) (lf 11141341222) (lf 4899528773) (lf 4899528773)) (node (lf 62129856946257) (lf 135251071254566) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 96217938911367) (lf 6346364587667236257808) (lf 96217938911367) (lf 96217938911367)) (node (lf 7010555477762724118670) (lf 7084360466799689891884) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 16309199059) (lf 138004547862584) (lf 16309199059) (lf 16309199059)) (node (lf 140753999134952) (lf 1044931881714122790) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 7822122132367603810436) (lf 7084261376612771282968) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 65424633258007) (lf 117659824472116) (lf 65424633258007) (lf 65424633258007)) (node (lf 6241820701) (lf 9002749773083725561864) (lf 6241820701) (lf 6241820701)) (node (lf 3227941) (lf 1153055658313941062) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1597579) (lf 3162467) (lf 1597579) (lf 1597579)) (node (lf 86441664369572064459407374) (lf 98966515908636) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12819292335) (lf 1130538755527983112) (lf 12819292335) (lf 12819292335)) (node (lf 16577781959) (lf 9932570644) (lf 16577781959) (lf 16577781959))) (node (node (lf 5033287691) (lf 100066497314856) (lf 5033287691) (lf 5033287691)) (node (lf 11745468587) (lf 117658348077086) (lf 11745468587) (lf 11745468587)) (node (lf 5436416009) (lf 16846274670) (lf 5436416009) (lf 5436416009)) (node (lf 132507057856721) (lf 15972810808) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 114908697059465) (lf 774698303698042896) (lf 114908697059465) (lf 114908697059465)) (node (lf 864788446912544912) (lf 11543314476) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1098999269653364884) (lf 1044943975603830854) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 17248821441) (lf 107763951239224) (lf 17248821441) (lf 17248821441))) (node (node (lf 100615582834835) (lf 8264925054926368129048) (lf 100615582834835) (lf 100615582834835)) (node (lf 31339772813353) (lf 8265105215404137693238) (lf 31339772813353) (lf 31339772813353)) (node (lf 1826975) (lf 1062924286098341896) (lf 1826975) (lf 1826975)) (lf 3326251))) (node (node (node (lf 13221568645) (lf 3211631) (lf 13221568645) (lf 13221568645)) (node (lf 29140078370853) (lf 116558702215196) (lf 29140078370853) (lf 29140078370853)) (node (lf 1153027620231151792) (lf 137998239203342) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7315742763) (lf 738672806019235862) (lf 7315742763) (lf 7315742763))) (node (node (lf 11610988683) (lf 11544059948) (lf 11610988683) (lf 11610988683)) (node (lf 97318390292621) (lf 963869282075574312) (lf 97318390292621) (lf 97318390292621)) (node (lf 129757137633420) (lf 1130533259848810532) (lf 129757137633420) (lf 129757137633420)) (node (lf 16577880243) (lf 135255768875116) (lf 16577880243) (lf 16577880243))) (node (node (lf 5570224147) (lf 8264925050528321617936) (lf 5570224147) (lf 5570224147)) (node (lf 8929043885775664726162) (lf 100067235512366) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1108003719927611542) (lf 1130538762373087342) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3358983) (lf 1062963873080770640) (lf 3358983) (lf 3358983))) (node (node (lf 7895918115861830975622) (lf 8855301930079440338968) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 516147) (lf 117660629778496) (lf 516147) (lf 516147)) (node (lf 1925351) (lf 1153052355618258952) (lf 1925351) (lf 1925351)) (lf 3424567))) (node (node (node (lf 4764917767) (lf 3391869) (lf 4764917767) (lf 4764917767)) (node (lf 25841275035655) (lf 783713201413275678) (lf 25841275035655) (lf 25841275035655)) (node (lf 14295801989) (lf 1130537656821645332) (lf 14295801989) (lf 14295801989)) (node (lf 16175177901) (lf 91270471270436) (lf 16175177901) (lf 16175177901))) (node (node (lf 25840603750407) (lf 589859) (lf 25840603750407) (lf 25840603750407)) (node (lf 61026049810471) (lf 963886874261880872) (lf 61026049810471) (lf 61026049810471)) (node (lf 62128917192721) (lf 11812429880) (lf 62128917192721) (lf 62128917192721)) (node (lf 1103514964915290292) (lf 8560172045895129923620) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 99516071190675) (lf 8855446040869469945872) (lf 99516071190675) (lf 99516071190675)) (node (lf 99517816152213) (lf 131953073193006) (lf 99517816152213) (lf 99517816152213)) (node (lf 12765570287955020955674) (lf 1153003977105915912) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3277079) (lf 140753058463800) (lf 3277079) (lf 3277079))) (node (node (lf 84122707067016) (lf 711654507863588892) (lf 84122707067016) (lf 84122707067016)) (node (lf 1400987) (lf 117661971955796) (lf 1400987) (lf 1400987)) (node (lf 7852564549) (lf 1153011673955860492) (lf 7852564549) (lf 7852564549)) (lf 3522881)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293529) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 846763051944411276) (lf 94568469331996) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12684992669) (lf 137997836550152) (lf 12684992669) (lf 12684992669)) (node (lf 7449927751) (lf 8560027918612425900046) (lf 7449927751) (lf 7449927751))) (node (node (lf 79791760605869319544422404) (lf 783715955829489692) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 31338833158153) (lf 105563719991326) (lf 31338833158153) (lf 31338833158153)) (node (lf 57729796874311) (lf 2056368) (lf 57729796874311) (lf 57729796874311)) (node (lf 1657386792662171728) (lf 13288996934) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 6420178585566483398790) (lf 7084234350616960499728) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8781505959783715618958) (lf 98967589650476) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16309182611) (lf 138005219033144) (lf 16309182611) (lf 16309182611)) (node (lf 17181868264) (lf 1044926379994841126) (lf 17181868264) (lf 17181868264))) (node (node (lf 7822230220957885309060) (lf 783709901133512728) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 93696104730989123407855638) (lf 8265006136212335362102) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101304989) (lf 8560036922513145774088) (lf 15101304989) (lf 15101304989)) (lf 3162407))) (node (node (node (lf 872488965) (lf 3342691) (lf 872488965) (lf 872488965)) (node (lf 999903581552459926) (lf 100066027552796) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1581121) (lf 138000521592844) (lf 1581121) (lf 1581121)) (node (lf 62129453998121) (lf 140747420925972) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1155085) (lf 116559171977256) (lf 1155085) (lf 1155085)) (node (lf 15772016811) (lf 810742494416699432) (lf 15772016811) (lf 15772016811)) (node (lf 14832771269) (lf 2097307) (lf 14832771269) (lf 14832771269)) (node (lf 132507057660081) (lf 127556503011396) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 114910844559501) (lf 963849490866176016) (lf 114910844559501) (lf 114910844559501)) (node (lf 1080969475564880016) (lf 116559775957036) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 1761367) (lf 1130537660177088582) (lf 1761367) (lf 1761367)) (node (lf 3187075) (lf 129754184122424) (lf 3187075) (lf 3187075))) (node (node (lf 118208171548823) (lf 8855247886883911794712) (lf 118208171548823) (lf 118208171548823)) (node (lf 31339772715033) (lf 131953610063926) (lf 31339772715033) (lf 31339772715033)) (node (lf 123709958095056) (lf 7674728314962298044424) (lf 123709958095056) (lf 123709958095056)) (lf 3457325))) (node (node (node (lf 11074183301) (lf 3482023) (lf 11074183301) (lf 11074183301)) (node (lf 88255274414891845003001860) (lf 8855446047466539712540) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 581699) (lf 16845537300) (lf 581699) (lf 581699)) (node (lf 1126030764565946538) (lf 9076536757075279380502) (lf 1126030764565946538) (lf 1126030764565946538))) (node (node (lf 95118293082253) (lf 819754099167117364) (lf 95118293082253) (lf 95118293082253)) (node (lf 130304007577765) (lf 1008906378532012072) (lf 130304007577765) (lf 130304007577765)) (node (lf 16040845521) (lf 140748495478820) (lf 16040845521) (lf 16040845521)) (node (lf 7852679253) (lf 17181884534) (lf 7852679253) (lf 7852679253))) (node (node (lf 14161207443) (lf 98965710602256) (lf 14161207443) (lf 14161207443)) (node (lf 64325255864371) (lf 954858784151896110) (lf 64325255864371) (lf 64325255864371)) (node (lf 5839167561) (lf 76974940848136) (lf 5839167561) (lf 5839167561)) (node (lf 3326217) (lf 1071984266475061352) (lf 3326217) (lf 3326217))) (node (node (lf 7896026205551422750854) (lf 1080947480969412632) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1564861) (lf 963886874261880904) (lf 1564861) (lf 1564861)) (node (lf 1990891) (lf 666609714423037964) (lf 1990891) (lf 1990891)) (lf 3277113))) (node (node (node (lf 10134560903) (lf 3506557) (lf 10134560903) (lf 10134560903)) (node (lf 88859811084653856798556166) (lf 8855220868584682405918) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1630279) (lf 1130494776001740822) (lf 1630279) (lf 1630279)) (node (lf 1648379043718709350) (lf 108862657576996) (lf 1648379043718709350) (lf 1648379043718709350))) (node (node (lf 87420906365067) (lf 1008922875703066708) (lf 87420906365067) (lf 87420906365067)) (node (lf 11142328850567594852366) (lf 1008923970718318632) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1843409) (lf 138002669371472) (lf 1843409) (lf 1843409)) (node (lf 13798700558169410289718) (lf 8560181053094384680996) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 117110136283283) (lf 6346382606463792283672) (lf 117110136283283) (lf 117110136283283)) (node (lf 1098981675319574692) (lf 864790089333997620) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1810587) (lf 9127264264) (lf 1810587) (lf 1810587)) (node (lf 3440925) (lf 7674737355146901635140) (lf 3440925) (lf 3440925))) (node (node (lf 10268885128) (lf 86871887822876) (lf 10268885128) (lf 10268885128)) (node (lf 1548349) (lf 123159664394326) (lf 1548349) (lf 1548349)) (node (lf 16443580645) (lf 1153030365653811212) (lf 16443580645) (lf 16443580645)) (lf 3260741)))) (node (node (node (node (lf 1335429) (lf 3539291) (lf 1335429) (lf 1335429)) (node (lf 8117414155484147122316) (lf 8264925057125391384604) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4362592303) (lf 1130512367248523272) (lf 4362592303) (lf 4362592303)) (node (lf 6912794663) (lf 1044931880103510030) (lf 6912794663) (lf 6912794663))) (node (node (lf 684626317392527492) (lf 774708756708950046) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 10920724715757726105608) (lf 1080950779504295966) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 57729259986953) (lf 16845930564) (lf 57729259986953) (lf 57729259986953)) (node (lf 132507192107185) (lf 15973351534) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 44531361898505) (lf 83572547584016) (lf 44531361898505) (lf 44531361898505)) (node (lf 132503030849709) (lf 100067101294636) (lf 132503030849709) (lf 132503030849709)) (node (lf 5704818709) (lf 1044942876092203076) (lf 5704818709) (lf 5704818709)) (node (lf 7852630077) (lf 1153029267886997542) (lf 7852630077) (lf 7852630077))) (node (node (lf 30238650343447) (lf 1080947480969150488) (lf 30238650343447) (lf 30238650343447)) (node (lf 135801968320663) (lf 963870381587365942) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510338135) (lf 96766150508552) (lf 6510338135) (lf 6510338135)) (lf 3309863))) (node (node (node (lf 2483134469) (lf 3309929) (lf 2483134469) (lf 2483134469)) (node (lf 319523) (lf 105563585773596) (lf 319523) (lf 319523)) (node (lf 175926223028284) (lf 1044920335097200652) (lf 175926223028284) (lf 175926223028284)) (node (lf 13282128667113555558440) (lf 91269531746326) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 24740152582149) (lf 131952334995496) (lf 24740152582149) (lf 24740152582149)) (node (lf 59926403964941) (lf 1008900880973791272) (lf 59926403964941) (lf 59926403964941)) (node (lf 15906513037) (lf 138000521789476) (lf 15906513037) (lf 15906513037)) (node (lf 141303419117745) (lf 135253218738246) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 7674638247921714299016) (lf 6641602564839673528336) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 7717953587) (lf 8855446056262632734764) (lf 7717953587) (lf 7717953587)) (node (lf 7986667543) (lf 140754334384208) (lf 7986667543) (lf 7986667543)) (node (lf 3260675) (lf 891820490170613828) (lf 3260675) (lf 3260675))) (node (node (lf 100615985488019) (lf 7896026202248525037592) (lf 100615985488019) (lf 100615985488019)) (node (lf 35737953443865) (lf 1080969471201968192) (lf 35737953443865) (lf 35737953443865)) (node (lf 843877) (lf 8560181037701221892104) (lf 843877) (lf 843877)) (lf 3457327))) (node (node (node (lf 1105927) (lf 3252619) (lf 1105927) (lf 1105927)) (node (lf 125906229436549) (lf 86866250760222) (lf 125906229436549) (lf 125906229436549)) (node (lf 1630403) (lf 85222083723284) (lf 1630403) (lf 1630403)) (node (lf 7584194605) (lf 891809493309505558) (lf 7584194605) (lf 7584194605))) (node (node (lf 10537246853) (lf 1008906378532012067) (lf 10537246853) (lf 10537246853)) (node (lf 6936768500368374268044) (lf 1008911876090232872) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 122059750949006) (lf 137999849816102) (lf 122059750949006) (lf 122059750949006)) (node (lf 13724904574675183108148) (lf 1153012775078117412) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 29139004465171) (lf 954842291477479440) (lf 29139004465171) (lf 29139004465171)) (node (lf 31339638464533) (lf 8265096203806836424750) (lf 31339638464533) (lf 31339638464533)) (node (lf 5839069209) (lf 792711608869699592) (lf 5839069209) (lf 5839069209)) (node (lf 3162383) (lf 140753864360052) (lf 3162383) (lf 3162383))) (node (node (lf 1677910025) (lf 116558433779736) (lf 1677910025) (lf 1677910025)) (node (lf 2056381) (lf 1008923970718318664) (lf 2056381) (lf 2056381)) (node (lf 1876069) (lf 91268860657676) (lf 1876069) (lf 1876069)) (lf 3506491))) (node (node (node (lf 11208351879) (lf 89619861930000) (lf 11208351879) (lf 11208351879)) (node (lf 127005875364007) (lf 7896017198347805163550) (lf 127005875364007) (lf 127005875364007)) (node (lf 98531217821732469624815622) (lf 1130512368188047382) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16175194343) (lf 130852890460196) (lf 16175194343) (lf 16175194343))) (node (node (lf 96216999387271) (lf 14362001475) (lf 96216999387271) (lf 96216999387271)) (node (lf 97318524477583) (lf 15033172008) (lf 97318524477583) (lf 97318524477583)) (node (lf 15101206673) (lf 17181311131) (lf 15101206673) (lf 15101206673)) (node (lf 16577781943) (lf 9076843009546522525732) (lf 16577781943) (lf 16577781943))) (node (node (lf 99516071190661) (lf 702645109585575960) (lf 99516071190661) (lf 99516071190661)) (node (lf 1098981675319459988) (lf 963869282075738164) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 2056403) (lf 127552476479496) (lf 2056403) (lf 2056403)) (node (lf 3359007) (lf 1153035866970128452) (lf 3359007) (lf 3359007))) (node (node (lf 1286299) (lf 85766739132444) (lf 1286299) (lf 1286299)) (node (lf 532541) (lf 698139315229851656) (lf 532541) (lf 532541)) (node (lf 15906676933) (lf 8559964868217642598414) (lf 15906676933) (lf 15906676933)) (lf 3211591)))) (node (node (node (node (lf 1335431) (lf 3473761) (lf 1335431) (lf 1335431)) (node (lf 10551816850382935736334) (lf 7822230220953321111580) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4228243487) (lf 1130533257969762312) (lf 4228243487) (lf 4228243487)) (node (lf 15638257831) (lf 1153049057485979662) (lf 15638257831) (lf 15638257831))) (node (node (lf 83572548509828) (lf 10603749406) (lf 83572548509828) (lf 83572548509828)) (node (lf 1400875) (lf 8855392005370522796062) (lf 1400875) (lf 1400875)) (node (lf 7047028805) (lf 15570526312) (lf 7047028805) (lf 7047028805)) (node (lf 141303419363537) (lf 13288128568) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1225023080250851336) (lf 85771570872336) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 106114751766673) (lf 954857684640268332) (lf 106114751766673) (lf 106114751766673)) (node (lf 121510330671253) (lf 1130537660042870852) (lf 121510330671253) (lf 121510330671253)) (node (lf 208914457788476) (lf 8707908129171172032550) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 47830836371463) (lf 7822194189957278826520) (lf 47830836371463) (lf 47830836371463)) (node (lf 1107986125593821334) (lf 7896161326730020814902) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1843423) (lf 1044931879700856840) (lf 1843423) (lf 1843423)) (lf 3424553))) (node (node (node (lf 4630814725) (lf 3244397) (lf 4630814725) (lf 4630814725)) (node (lf 1368227) (lf 10469572636) (lf 1368227) (lf 1368227)) (node (lf 141300197728433) (lf 10403037198) (lf 141300197728433) (lf 141300197728433)) (node (lf 16175145189) (lf 114359276273686) (lf 16175145189) (lf 16175145189))) (node (node (lf 95117487743115) (lf 819749701120606252) (lf 95117487743115) (lf 95117487743115)) (node (lf 11068532857727317475340) (lf 11677319208) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 129757137731780) (lf 1130511269615927332) (lf 129757137731780) (lf 129757137731780)) (node (lf 7852679219) (lf 130855843250256) (lf 7852679219) (lf 7852679219))) (node (node (lf 1204243) (lf 8264916043329066860560) (lf 1204243) (lf 1204243)) (node (lf 16308936883) (lf 98967723868206) (lf 16308936883) (lf 16308936883)) (node (lf 135804116066455) (lf 1130537662458789992) (lf 135804116066455) (lf 135804116066455)) (node (lf 3416479) (lf 1044943977013116998) (lf 3416479) (lf 3416479))) (node (node (lf 118208171532423) (lf 864774696171208728) (lf 118208171532423) (lf 118208171532423)) (node (lf 11511056563710483300376) (lf 8855392024062220468288) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 1925349) (lf 1153035862943596552) (lf 1925349) (lf 1925349)) (lf 3375413))) (node (node (node (lf 1543626759) (lf 3449251) (lf 1543626759) (lf 1543626759)) (node (lf 1026919682161262724) (lf 774706002158518302) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 11953940559313576148996) (lf 1130517865612050452) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 132507057873069) (lf 1153029266813255702) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1171471) (lf 12886237248) (lf 1171471) (lf 1171471)) (node (lf 8707709974640019669132) (lf 117653516124200) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1712209) (lf 1044926383417786406) (lf 1712209) (lf 1712209)) (node (lf 16443547861) (lf 882795691481956388) (lf 16443547861) (lf 16443547861))) (node (node (lf 29139004465157) (lf 8265096187314162008080) (lf 29139004465157) (lf 29139004465157)) (node (lf 93089501971846011145191444) (lf 8855401021365870575662) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 6510157849) (lf 1153002877594271752) (lf 6510157849) (lf 6510157849)) (node (lf 3457297) (lf 1098987168514752568) (lf 3457297) (lf 3457297))) (node (node (lf 3825410069) (lf 8855446045267516456984) (lf 3825410069) (lf 3825410069)) (node (lf 2056383) (lf 15033172040) (lf 2056383) (lf 2056383)) (node (lf 7047258149) (lf 17181016076) (lf 7047258149) (lf 7047258149)) (lf 3408193))) (node (node (node (lf 13356032135) (lf 89620398538776) (lf 13356032135) (lf 13356032135)) (node (lf 1035927981061849222) (lf 819741998432305182) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15503777927) (lf 1130537656955863062) (lf 15503777927) (lf 15503777927)) (node (lf 16040911023) (lf 11812519974) (lf 16040911023) (lf 16040911023))) (node (node (lf 11745239183) (lf 15033983072) (lf 11745239183) (lf 11745239183)) (node (lf 131403519221903) (lf 7822203208151649861676) (lf 131403519221903) (lf 131403519221903)) (node (lf 16174948497) (lf 138001997414456) (lf 16174948497) (lf 16174948497)) (node (lf 17249001717) (lf 1153055656032239652) (lf 17249001717) (lf 17249001717))) (node (node (lf 117108525670533) (lf 8855139800492854706200) (lf 117108525670533) (lf 117108525670533)) (node (lf 31339772698647) (lf 8265096207105371308084) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510321749) (lf 17180983304) (lf 6510321749) (lf 6510321749)) (node (lf 3490079) (lf 1153055658179723332) (lf 3490079) (lf 3490079))) (node (node (lf 1286173) (lf 10469310492) (lf 1286173) (lf 1286173)) (node (lf 4094009373) (lf 10402988040) (lf 4094009373) (lf 4094009373)) (node (lf 15369543845) (lf 114358739402766) (lf 15369543845) (lf 15369543845)) (lf 3342663))))) (node (node (node (node (node (lf 155655) (lf 3342673) (lf 155655) (lf 155655)) (node (lf 85837127663780156267462668) (lf 7895981168451274506268) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12953559197) (lf 1130494775062216712) (lf 12953559197) (lf 12953559197)) (node (lf 7047274567) (lf 738668407972724750) (lf 7047274567) (lf 7047274567))) (node (node (lf 40134926082057) (lf 10201096216) (lf 40134926082057) (lf 40134926082057)) (node (lf 31338833174537) (lf 7822284265248361283614) (lf 31338833174537) (lf 31338833174537)) (node (lf 57729259987013) (lf 16845684774) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129856913489) (lf 17181229094) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10671480967) (lf 6420151563962208682000) (lf 10671480967) (lf 10671480967)) (node (lf 8781505959783715651750) (lf 7822230229749414133804) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14295916691) (lf 130852286480440) (lf 14295916691) (lf 14295916691)) (node (lf 17181884660) (lf 1107982276497424422) (lf 17181884660) (lf 17181884660))) (node (node (lf 7822230220957885309074) (lf 8264852997332330070040) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 65424633159703) (lf 8855446060660679245876) (lf 65424633159703) (lf 65424633159703)) (node (lf 761885) (lf 1153011673687425032) (lf 761885) (lf 761885)) (node (lf 3260709) (lf 1153049061915164752) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1335443) (lf 3195235) (lf 1335443) (lf 1335443)) (node (lf 105014031999119) (lf 819740898920677404) (lf 105014031999119) (lf 105014031999119)) (node (lf 12819292319) (lf 140754333794312) (lf 12819292319) (lf 12819292319)) (node (lf 16577781927) (lf 129752305074196) (lf 16577781927) (lf 16577781927))) (node (node (lf 9597722763) (lf 105564055535656) (lf 9597722763) (lf 9597722763)) (node (lf 11611234443) (lf 8855446048566051340318) (lf 11611234443) (lf 11611234443)) (node (lf 57729796874249) (lf 16846323828) (lf 57729796874249) (lf 57729796874249)) (node (lf 132507057856689) (lf 2097208) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 114910844559503) (lf 819734300642836496) (lf 114910844559503) (lf 114910844559503)) (node (lf 1080969475564880044) (lf 7896161321232462676012) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1098995421161226388) (lf 1130531063107223622) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 141303419248833) (lf 108863462883384) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 118207768879251) (lf 95667712540696) (lf 118207768879251) (lf 118207768879251)) (node (lf 31339772813337) (lf 8855401025763917086774) (lf 31339772813337) (lf 31339772813337)) (node (lf 1843297) (lf 1098953083654176776) (lf 1843297) (lf 1843297)) (lf 3375405))) (node (node (node (lf 10000375941) (lf 3285391) (lf 10000375941) (lf 10000375941)) (node (lf 29139809902597) (lf 8265105201110486532124) (lf 29139809902597) (lf 29139809902597)) (node (lf 140750441922736) (lf 1130512367651176462) (lf 140750441922736) (lf 140750441922736)) (node (lf 16040960235) (lf 7231862349700968775702) (lf 16040960235) (lf 16040960235))) (node (node (lf 86321394720901) (lf 1008901984982138926) (lf 86321394720901) (lf 86321394720901)) (node (lf 130304007577771) (lf 1008905279020367912) (lf 130304007577771) (lf 130304007577771)) (node (lf 14966988999) (lf 1130534359360454692) (lf 14966988999) (lf 14966988999)) (node (lf 16309182643) (lf 17181802604) (lf 16309182643) (lf 16309182643))) (node (node (lf 10134659219) (lf 95667175669776) (lf 10134659219) (lf 10134659219)) (node (lf 1482805) (lf 7822284274044454305838) (lf 1482805) (lf 1482805)) (node (lf 1108007568553853078) (lf 1130538762775740532) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3178761) (lf 1071971072335528016) (lf 3178761) (lf 3178761))) (node (node (lf 7896026205551489900690) (lf 105563317338136) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 516139) (lf 8855446067257749012544) (lf 516139) (lf 516139)) (node (lf 1990887) (lf 1153055654153191432) (lf 1990887) (lf 1990887)) (lf 3473719))) (node (node (node (lf 4765048839) (lf 3416479) (lf 4765048839) (lf 4765048839)) (node (lf 56628003282983) (lf 7822203200455068467230) (lf 56628003282983) (lf 56628003282983)) (node (lf 15369543813) (lf 1130538756333289492) (lf 15369543813) (lf 15369543813)) (node (lf 15906676909) (lf 11812503588) (lf 15906676909) (lf 15906676909))) (node (node (lf 9961376916589078724614) (lf 1335368) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 61026049777679) (lf 1008922871206674472) (lf 61026049777679) (lf 61026049777679)) (node (lf 1513271052884049936) (lf 16845766712) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 2023543) (lf 8781532974780047196196) (lf 2023543) (lf 2023543))) (node (node (lf 117108257235091) (lf 123154966773776) (lf 117108257235091) (lf 117108257235091)) (node (lf 103915996881045) (lf 819754093060210740) (lf 103915996881045) (lf 103915996881045)) (node (lf 1827037) (lf 90169080578056) (lf 1827037) (lf 1827037)) (node (lf 3424537) (lf 140753326932024) (lf 3424537) (lf 3424537))) (node (node (lf 84122707067016) (lf 7822131141761518780444) (lf 84122707067016) (lf 84122707067016)) (node (lf 2056363) (lf 8855446078252865290324) (lf 2056363) (lf 2056363)) (node (lf 7852564517) (lf 140749300662284) (lf 7852564517) (lf 7852564517)) (lf 3547567)))) (node (node (node (node (lf 1106053) (lf 3359067) (lf 1106053) (lf 1106053)) (node (lf 990878240020267148) (lf 6641611578635998052380) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 864795044384964764) (lf 882790748243132424) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 7449927719) (lf 1153011674090078222) (lf 7449927719) (lf 7449927719))) (node (node (lf 84122371432583) (lf 10940022812) (lf 84122371432583) (lf 84122371432583)) (node (lf 57728185999397) (lf 954849988058873886) (lf 57728185999397) (lf 57728185999397)) (node (lf 44535120453641) (lf 1269816) (lf 44535120453641) (lf 44535120453641)) (node (lf 1657386792527921232) (lf 13960085584) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 1187857) (lf 684626313029550096) (lf 1187857) (lf 1187857)) (node (lf 8781505959233624260750) (lf 819749695013699628) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8929188018558074372242) (lf 17181925432) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2056435) (lf 1062940778772758566) (lf 2056435) (lf 2056435))) (node (node (lf 1237015) (lf 810731499300388888) (lf 1237015) (lf 1237015)) (node (lf 100617327796375) (lf 8855301946572114755638) (lf 100617327796375) (lf 100617327796375)) (node (lf 1810645) (lf 8707610875103090622472) (lf 1810645) (lf 1810645)) (lf 3211559))) (node (node (node (lf 2483101701) (lf 3178857) (lf 2483101701) (lf 2483101701)) (node (lf 999903581552459918) (lf 864776895194464284) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1441187619047702584) (lf 85221546852364) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 13282160193960349040712) (lf 9003056024455457079316) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 15944059559947) (lf 117658683621416) (lf 15944059559947) (lf 15944059559947)) (node (lf 1417261) (lf 94562832187432) (lf 1417261) (lf 1417261)) (node (lf 15906513093) (lf 2097403) (lf 15906513093) (lf 15906513093)) (node (lf 141303419314385) (lf 17181474884) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 114910844559497) (lf 1008885487810969616) (lf 114910844559497) (lf 114910844559497)) (node (lf 1080969475564863632) (lf 8265105209906579554348) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 5839151127) (lf 1130538759688732742) (lf 5839151127) (lf 5839151127)) (node (lf 3195139) (lf 130853695766584) (lf 3195139) (lf 3195139))) (node (node (lf 100615582834823) (lf 98966247473176) (lf 100615582834823) (lf 100615582834823)) (node (lf 35737953542185) (lf 954868679756546112) (lf 35737953542185) (lf 35737953542185)) (node (lf 140752589668572) (lf 8560172030501967134728) (lf 140752589668572) (lf 140752589668572)) (lf 3506477))) (node (node (node (lf 13221666949) (lf 3178869) (lf 13221666949) (lf 13221666949)) (node (lf 88255274414894044026257412) (lf 123155772080156) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 614467) (lf 1130493676355878932) (lf 614467) (lf 614467)) (node (lf 1941613) (lf 1153011674626949142) (lf 1941613) (lf 1941613))) (node (node (lf 10537279629) (lf 1008905283517022260) (lf 10537279629) (lf 10537279629)) (node (lf 103915728511117) (lf 1080963973643681832) (lf 103915728511117) (lf 103915728511117)) (node (lf 14966907023) (lf 140754334023716) (lf 14966907023) (lf 14966907023)) (node (lf 7852679221) (lf 747687701855387684) (lf 7852679221) (lf 7852679221))) (node (node (lf 14161436819) (lf 8264961079325340647440) (lf 14161436819) (lf 14161436819)) (node (lf 29140480991253) (lf 963865983540854830) (lf 29140480991253) (lf 29140480991253)) (node (lf 5839167513) (lf 5534662808028219293704) (lf 5839167513) (lf 5839167513)) (node (lf 3178765) (lf 140753059053672) (lf 3178765) (lf 3178765))) (node (node (lf 1253401) (lf 10201137176) (lf 1253401) (lf 1253401)) (node (lf 1548467) (lf 1008922871206674504) (lf 1548467) (lf 1548467)) (node (lf 1925283) (lf 8559955859918876213260) (lf 1925283) (lf 1925283)) (lf 3359035))) (node (node (node (lf 11208302727) (lf 3539325) (lf 11208302727) (lf 11208302727)) (node (lf 88859811120682653817520134) (lf 95668115193886) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 56630687883271) (lf 138000521674774) (lf 56630687883271) (lf 56630687883271)) (node (lf 13503521126143666995246) (lf 114360215797796) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 96216999387275) (lf 14227767331) (lf 96216999387275) (lf 96216999387275)) (node (lf 97318524510375) (lf 1080981565829988392) (lf 97318524510375) (lf 97318524510375)) (node (lf 1974481) (lf 138004279984232) (lf 1974481) (lf 1974481)) (node (lf 16577880279) (lf 9002902910864219226148) (lf 16577880279) (lf 16577880279))) (node (node (lf 86321931657349) (lf 6641530511643681980440) (lf 86321931657349) (lf 86321931657349)) (node (lf 1098981675319574676) (lf 8265006135112823734324) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1827027) (lf 107761266884616) (lf 1827027) (lf 1827027)) (node (lf 3473693) (lf 8560181070686570725444) (lf 3473693) (lf 3473693))) (node (node (lf 10268868744) (lf 774704900767809564) (lf 10268868744) (lf 10268868744)) (node (lf 4362575925) (lf 131955757547606) (lf 4362575925) (lf 4362575925)) (node (lf 15638241477) (lf 82472901722126) (lf 15638241477) (lf 15638241477)) (lf 3293509)))) (node (node (node (node (lf 1597573) (lf 3318163) (lf 1597573) (lf 1597573)) (node (lf 1302559) (lf 95667980976156) (lf 1302559) (lf 1302559)) (node (lf 4362592287) (lf 1130517864806744072) (lf 4362592287) (lf 4362592287)) (node (lf 16040927463) (lf 140749300678670) (lf 16040927463) (lf 16040927463))) (node (node (lf 79174032212100) (lf 86866250719262) (lf 79174032212100) (lf 79174032212100)) (node (lf 10920940896786378440740) (lf 10603790366) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 5436416069) (lf 16845946950) (lf 5436416069) (lf 5436416069)) (node (lf 141303419363561) (lf 16376004724) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 44531361882121) (lf 7084252365015470014480) (lf 44531361882121) (lf 44531361882121)) (node (lf 106114751783057) (lf 864785691287486508) (lf 106114751783057) (lf 106114751783057)) (node (lf 7852433429) (lf 1130531062973005892) (lf 7852433429) (lf 7852433429)) (node (lf 208914994790492) (lf 9002902911963730853926) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 47830836387863) (lf 10200875032) (lf 47830836387863) (lf 47830836387863)) (node (lf 855784546461073558) (lf 1008906378532159542) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 6510338079) (lf 882802293115224072) (lf 6510338079) (lf 6510338079)) (lf 3326247))) (node (node (node (lf 4630618117) (lf 3342697) (lf 4630618117) (lf 4630618117)) (node (lf 352291) (lf 954848888547246108) (lf 352291) (lf 352291)) (node (lf 175926223028280) (lf 1130531059214909452) (lf 175926223028280) (lf 175926223028280)) (node (lf 13282160193960348811304) (lf 11812388886) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 24740957921293) (lf 131948912074792) (lf 24740957921293) (lf 24740957921293)) (node (lf 59926403915789) (lf 11543085096) (lf 59926403915789) (lf 59926403915789)) (node (lf 14832672909) (lf 90170355810340) (lf 14832672909) (lf 14832672909)) (node (lf 8892402629997261095088) (lf 17181491270) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 936845489248256140) (lf 774698305577123856) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 92487031301390908245950482) (lf 123156845821996) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 135804116164807) (lf 1130533264412213352) (lf 135804116164807) (lf 135804116164807)) (node (lf 3285391) (lf 936856486444400708) (lf 3285391) (lf 3285391))) (node (node (lf 118208171532435) (lf 8264961083723387158552) (lf 118208171532435) (lf 118208171532435)) (node (lf 11511056563710617616408) (lf 12885491776) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 942181) (lf 9002902895471056437256) (lf 942181) (lf 942181)) (lf 3162419))) (node (node (node (lf 1006706695) (lf 3277175) (lf 1006706695) (lf 1006706695)) (node (lf 810742502000967812) (lf 1008893184392364062) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1728707) (lf 137998641856532) (lf 1728707) (lf 1728707)) (node (lf 7315693613) (lf 1107982275423682582) (lf 7315693613) (lf 7315693613))) (node (node (lf 11610988677) (lf 12215148598) (lf 11610988677) (lf 11610988677)) (node (lf 8707709976289488486564) (lf 1080969471201902632) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130855843971214) (lf 1130511269750145062) (lf 130855843971214) (lf 130855843971214)) (node (lf 16443662549) (lf 96768029556772) (lf 16443662549) (lf 16443662549))) (node (node (lf 29139004497941) (lf 963849490866438160) (lf 29139004497941) (lf 29139004497941)) (node (lf 64325255864357) (lf 8855392014166615818286) (lf 64325255864357) (lf 64325255864357)) (node (lf 6510256201) (lf 1152999579059339272) (lf 6510256201) (lf 6510256201)) (node (lf 3211535) (lf 891820483057057848) (lf 3211535) (lf 3211535))) (node (node (lf 3825410071) (lf 8265105198911463276568) (lf 3825410071) (lf 3825410071)) (node (lf 1564851) (lf 1080981565829988424) (lf 1564851) (lf 1564851)) (node (lf 7315726437) (lf 11812306956) (lf 7315726437) (lf 7315726437)) (lf 3522875))) (node (node (node (lf 13355835527) (lf 954852740864573456) (lf 13355835527) (lf 13355835527)) (node (lf 819750800901554310) (lf 8264952079822667284510) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12027736550504384708614) (lf 1130531059885998102) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 132507192058031) (lf 134151425392676) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 9731956871) (lf 15033172003) (lf 9731956871) (lf 9731956871)) (node (lf 131403519221927) (lf 16107044904) (lf 131403519221927) (lf 131403519221927)) (node (lf 16174948497) (lf 17181925552) (lf 16174948497) (lf 16174948497)) (node (lf 16577650871) (lf 1153049058962374692) (lf 16577650871) (lf 16577650871))) (node (node (lf 117108257235077) (lf 7822122132363240767512) (lf 117108257235077) (lf 117108257235077)) (node (lf 1499191) (lf 1008905279020531764) (lf 1499191) (lf 1499191)) (node (lf 1728667) (lf 129751499767816) (lf 1728667) (lf 1728667)) (node (lf 3408159) (lf 1153049061109858372) (lf 3408159) (lf 3408159))) (node (node (lf 1302683) (lf 963856087935942684) (lf 1302683) (lf 1302683)) (node (lf 4094074925) (lf 1130484879457419272) (lf 4094074925) (lf 4094074925)) (node (lf 15906676901) (lf 90169483231246) (lf 15906676901) (lf 15906676901)) (lf 3227975)))) (node (node (node (node (lf 1597575) (lf 3490145) (lf 1597575) (lf 1597575)) (node (lf 10551960965571011592206) (lf 7896017197248293535772) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12953575607) (lf 1130534357481406472) (lf 12953575607) (lf 12953575607)) (node (lf 16577847527) (lf 82473304375316) (lf 16577847527) (lf 16577847527))) (node (node (lf 1006739467) (lf 94568939094056) (lf 1006739467) (lf 1006739467)) (node (lf 3154485291) (lf 116558836432926) (lf 3154485291) (lf 3154485291)) (node (lf 4899512329) (lf 16846225512) (lf 4899512329) (lf 4899512329)) (node (lf 141303419363505) (lf 13959299128) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1225023080250834952) (lf 7822131135164449013776) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 132504104607917) (lf 963864884029227052) (lf 132504104607917) (lf 132504104607917)) (node (lf 134704470204565) (lf 1130538759554515012) (lf 134704470204565) (lf 134704470204565)) (node (lf 1711431637323710524) (lf 1153049059096592422) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 47832447049751) (lf 7895981166252251250712) (lf 47832447049751) (lf 47832447049751)) (node (lf 1107989974220062870) (lf 8265096208204882935862) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 15101321375) (lf 140749300629512) (lf 15101321375) (lf 15101321375)) (lf 3457321))) (node (node (node (lf 9463472261) (lf 3260781) (lf 9463472261) (lf 9463472261)) (node (lf 1400995) (lf 7896161312436369653788) (lf 1400995) (lf 1400995)) (node (lf 106115624304816) (lf 16845488142) (lf 106115624304816) (lf 106115624304816)) (node (lf 131957033582820) (lf 135249997512726) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 9731940491) (lf 94568939323436) (lf 9731940491) (lf 9731940491)) (node (lf 11068532865973856059404) (lf 819754091852234792) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 120960239304844) (lf 891802896575283236) (lf 120960239304844) (lf 120960239304844)) (node (lf 7986896947) (lf 17181573200) (lf 7986896947) (lf 7986896947))) (node (node (lf 1543675923) (lf 94567664025616) (lf 1543675923) (lf 1543675923)) (node (lf 12282388627) (lf 819750794525327406) (lf 12282388627) (lf 12282388627)) (node (lf 1108007568553951430) (lf 1130538761970434152) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3482023) (lf 1107994371796418630) (lf 3482023) (lf 3482023))) (node (node (lf 118209782210711) (lf 7822284261949826400280) (lf 118209782210711) (lf 118209782210711)) (node (lf 516157) (lf 116561118134336) (lf 516157) (lf 516157)) (node (lf 1990885) (lf 8707908112678497615880) (lf 1990885) (lf 1990885)) (lf 3391797))) (node (node (node (lf 2617368583) (lf 3187075) (lf 2617368583) (lf 2617368583)) (node (lf 8412526040113556504708) (lf 7895981169550786134046) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926681115941660810297348) (lf 1130531059751780372) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906726061) (lf 1153030366324899862) (lf 15906726061) (lf 15906726061))) (node (node (lf 25839664226315) (lf 12885450816) (lf 25839664226315) (lf 25839664226315)) (node (lf 8707709976289488437388) (lf 123151745351720) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 62128917192777) (lf 1130531060959739942) (lf 62128917192777) (lf 62128917192777)) (node (lf 16443547829) (lf 1044925280483213348) (lf 16443547829) (lf 16443547829))) (node (node (lf 46732801187861) (lf 8855391997673941401616) (lf 46732801187861) (lf 46732801187861)) (node (lf 93091568025198314593337364) (lf 117659421818926) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1549285556453179416) (lf 82472499068936) (lf 1549285556453179416) (lf 1549285556453179416)) (node (lf 3522833) (lf 140750776483896) (lf 3522833) (lf 3522833))) (node (node (lf 3825410057) (lf 123155503644696) (lf 3825410057) (lf 3825410057)) (node (lf 1466539) (lf 16107044936) (lf 1466539) (lf 1466539)) (node (lf 7852630117) (lf 738667308461096972) (lf 7852630117) (lf 7852630117)) (lf 3440961))) (node (node (node (lf 1122313) (lf 83567715835928) (lf 1122313) (lf 1122313)) (node (lf 8486322024707295297670) (lf 8264961087021922041886) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 127008023044231) (lf 11007123492) (lf 127008023044231) (lf 127008023044231)) (node (lf 1080995317913796782) (lf 11140530214) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 96217938911371) (lf 16107462768) (lf 96217938911371) (lf 96217938911371)) (node (lf 96218744414351) (lf 7895990184446622285868) (lf 96218744414351) (lf 96218744414351)) (node (lf 1728595) (lf 138002668585016) (lf 1728595) (lf 1728595)) (node (lf 16577896681) (lf 96768163774502) (lf 16577896681) (lf 16577896681))) (node (node (lf 117110136348821) (lf 85772107743256) (lf 117110136348821) (lf 117110136348821)) (node (lf 65424767508519) (lf 8855392017465150701620) (lf 65424767508519) (lf 65424767508519)) (node (lf 794717) (lf 6125057697579801018376) (lf 794717) (lf 794717)) (node (lf 3522847) (lf 8560226107782356140102) (lf 3522847) (lf 3522847))) (node (node (lf 10478020865789331144716) (lf 6641602571436743295004) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 499757) (lf 16845438984) (lf 499757) (lf 499757)) (node (lf 9003074085041038983332) (lf 135249460641806) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3162443))))) (node (node (node (node (node (lf 548871) (lf 3211609) (lf 548871) (lf 548871)) (node (lf 103914386137229) (lf 8264916049926136627228) (lf 103914386137229) (lf 103914386137229)) (node (lf 12685058221) (lf 138000521560072) (lf 12685058221) (lf 12685058221)) (node (lf 7047274535) (lf 7231862345302922264590) (lf 7047274535) (lf 7047274535))) (node (node (lf 79791760533807327459983364) (lf 89620666974236) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 57728185999399) (lf 7896071241543333707806) (lf 57728185999399) (lf 57728185999399)) (node (lf 40136939708425) (lf 1441819) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129722695761) (lf 1441848) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 11745222791) (lf 6641512492847125954576) (lf 11745222791) (lf 11745222791)) (node (lf 8781442908838841073806) (lf 7896017206044386557996) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16309215443) (lf 138004682096696) (lf 16309215443) (lf 16309215443)) (node (lf 16510779624) (lf 140749300875302) (lf 16510779624) (lf 16510779624))) (node (node (lf 7822230218758660702340) (lf 8855148807692109463576) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 93694038668630720082395158) (lf 123157382692916) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 15101305045) (lf 792724803009429512) (lf 15101305045) (lf 15101305045)) (node (lf 3309861) (lf 1153055658985029712) (lf 3309861) (lf 3309861)))) (node (node (node (lf 7158066364012550996100) (lf 3228003) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 855771350710796430) (lf 7896026204447548293148) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12819226783) (lf 1130484879725854732) (lf 12819226783) (lf 12819226783)) (node (lf 15503777959) (lf 17181081620) (lf 15503777959) (lf 15503777959))) (node (node (lf 11476787339) (lf 10939334696) (lf 11476787339) (lf 11476787339)) (node (lf 15772000427) (lf 123155906297886) (lf 15772000427) (lf 15772000427)) (node (lf 7047028745) (lf 16846340214) (lf 7047028745) (lf 7047028745)) (node (lf 141303419347153) (lf 108864805060676) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 97316510998665) (lf 79169669365776) (lf 97316510998665) (lf 97316510998665)) (node (lf 1080961229026328720) (lf 8265096202707324796972) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 9003002017000365523092) (lf 1130533262130511942) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 141303352131776) (lf 114361021104184) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 87421443301511) (lf 810731500642664472) (lf 87421443301511) (lf 87421443301511)) (node (lf 35737953558569) (lf 117659958689846) (lf 35737953558569) (lf 35737953558569)) (node (lf 1585320401457348688) (lf 140746615619592) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3391789))) (node (node (node (lf 11074117765) (lf 3408241) (lf 11074117765) (lf 11074117765)) (node (lf 88255274414894044227608610) (lf 8855401011470265925660) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 140750441906352) (lf 1044920335231418382) (lf 140750441906352) (lf 140750441906352)) (node (lf 15906726059) (lf 8560027923010472411158) (lf 15906726059) (lf 15906726059))) (node (node (lf 95117487743109) (lf 11678277678) (lf 95117487743109) (lf 95117487743109)) (node (lf 95119232770189) (lf 12080021544) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040730823) (lf 1130537657895387172) (lf 16040730823) (lf 16040730823)) (node (lf 9224480056519836713138) (lf 17181818990) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14161191059) (lf 810727102596153360) (lf 14161191059) (lf 14161191059)) (node (lf 31339638579237) (lf 8265006131814288850990) (lf 31339638579237) (lf 31339638579237)) (node (lf 9076798001593970114710) (lf 140754334679156) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3211529) (lf 140751448440912) (lf 3211529) (lf 3211529))) (node (node (lf 7896026202252887867526) (lf 954846689523990552) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 417835) (lf 123158187999296) (lf 417835) (lf 417835)) (node (lf 1892547) (lf 78074720927756) (lf 1892547) (lf 1892547)) (lf 3178809))) (node (node (node (lf 79187223900077411688054791) (lf 3441021) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 56628540153895) (lf 7895990176750040891422) (lf 56628540153895) (lf 56628540153895)) (node (lf 125908377182341) (lf 16845553686) (lf 125908377182341) (lf 125908377182341)) (node (lf 1080994218402152620) (lf 11006312484) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 9961448974183116652550) (lf 589891) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 11142112669538808283150) (lf 1080980466318344232) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1513271053890756624) (lf 138001864065092) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 65427854778423) (lf 9076680879959936892964) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 99516339626131) (lf 131951059927056) (lf 99516339626131) (lf 99516339626131)) (node (lf 134702322458773) (lf 7896026217641687826484) (lf 134702322458773) (lf 134702322458773)) (node (lf 1810643) (lf 91268592222216) (lf 1810643) (lf 1810643)) (node (lf 3375389) (lf 140753461166136) (lf 3375389) (lf 3375389))) (node (node (lf 10268885140) (lf 7895918118056491204636) (lf 10268885140) (lf 10268885140)) (node (lf 2056347) (lf 123159530176596) (lf 2056347) (lf 2056347)) (node (lf 6778560549) (lf 140746884055052) (lf 6778560549) (lf 6778560549)) (lf 3178821)))) (node (node (node (node (lf 1138821) (lf 3391835) (lf 1138821) (lf 1138821)) (node (lf 990895282651873428) (lf 7084333436405832597532) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1564735) (lf 1130511267736879112) (lf 1564735) (lf 1564735)) (node (lf 7986798663) (lf 1153012773601722382) (lf 7986798663) (lf 7986798663))) (node (node (lf 84122371432581) (lf 10469531676) (lf 84122371432581) (lf 84122371432581)) (node (lf 57727112224777) (lf 963857187447832606) (lf 57727112224777) (lf 57727112224777)) (node (lf 7047028807) (lf 2056248) (lf 7047028807) (lf 7047028807)) (node (lf 132507192107241) (lf 15570698344) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 9346855575561) (lf 7822104113566684741648) (lf 9346855575561) (lf 9346855575561)) (node (lf 106114751783085) (lf 7896026213243641315372) (lf 106114751783085) (lf 106114751783085)) (node (lf 1744981) (lf 1130512371275055172) (lf 1744981) (lf 1744981)) (node (lf 2056427) (lf 1107976775717552166) (lf 2056427) (lf 2056427))) (node (node (lf 17044108140563) (lf 83567715876888) (lf 17044108140563) (lf 17044108140563)) (node (lf 135801968418967) (lf 105565330604086) (lf 135801968418967) (lf 135801968418967)) (node (lf 14832803997) (lf 9002758780282980319240) (lf 14832803997) (lf 14832803997)) (lf 3227943))) (node (node (node (lf 4630585349) (lf 3211625) (lf 4630585349) (lf 4630585349)) (node (lf 8191210140077751713934) (lf 8265006121918684200988) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1441187619047702584) (lf 137998104985612) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 13282160193960349040680) (lf 1153051256911921172) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 24740957888523) (lf 123156241842216) (lf 24740957888523) (lf 24740957888523)) (node (lf 24741897609229) (lf 954857684640038952) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027366541) (lf 747687708499165220) (lf 14027366541) (lf 14027366541)) (node (lf 141303419314353) (lf 114362497499206) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 792713258540826760) (lf 9664004112) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 1466419) (lf 8855401020266358947884) (lf 1466419) (lf 1466419)) (node (lf 7986667591) (lf 1130533262801600592) (lf 7986667591) (lf 7986667591)) (node (lf 3219847) (lf 135251742343224) (lf 3219847) (lf 3219847))) (node (node (lf 118207768879239) (lf 7084369463003828371480) (lf 118207768879239) (lf 118207768879239)) (node (lf 35737953542169) (lf 963875879145504832) (lf 35737953542169) (lf 35737953542169)) (node (lf 140752589668560) (lf 1153029265873731592) (lf 140752589668560) (lf 140752589668560)) (lf 3359023))) (node (node (node (lf 13221798021) (lf 3228021) (lf 13221798021) (lf 13221798021)) (node (lf 99517413499013) (lf 131951865233436) (lf 99517413499013) (lf 99517413499013)) (node (lf 680003) (lf 1130494775867523092) (lf 680003) (lf 680003)) (node (lf 7584194667) (lf 792724803948953622) (lf 7584194667) (lf 7584194667))) (node (node (lf 11611021453) (lf 12080930868) (lf 11611021453) (lf 11611021453)) (node (lf 130304812916909) (lf 105557948629032) (lf 130304812916909) (lf 130304812916909)) (node (lf 16040648847) (lf 138000521805862) (lf 16040648847) (lf 16040648847)) (node (lf 7852564533) (lf 7231871364596804927524) (lf 7852564533) (lf 7852564533))) (node (node (lf 7748434236364146507923) (lf 100065222246416) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 64324987412517) (lf 11677532206) (lf 64324987412517) (lf 64324987412517)) (node (lf 6510272585) (lf 78074452492296) (lf 6510272585) (lf 6510272585)) (node (lf 3195149) (lf 1071986465498316908) (lf 3195149) (lf 3195149))) (node (node (lf 31337759301653) (lf 8265096191712208519192) (lf 31337759301653) (lf 31337759301653)) (node (lf 1548459) (lf 1080980466318344264) (lf 1548459) (lf 1548459)) (node (lf 1990819) (lf 6051207673089068548108) (lf 1990819) (lf 1990819)) (lf 3391803))) (node (node (node (lf 13355786375) (lf 3383707) (lf 13355786375) (lf 13355786375)) (node (lf 88859811120685952352403462) (lf 7084360459103108497438) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12027736550504451858498) (lf 137998776074262) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16175194347) (lf 127554355527716) (lf 16175194347) (lf 16175194347))) (node (node (lf 9731956875) (lf 14227767363) (lf 9731956875) (lf 9731956875)) (node (lf 97318524510351) (lf 14362001448) (lf 97318524510351) (lf 97318524510351)) (node (lf 1712273) (lf 138004548419692) (lf 1712273) (lf 1712273)) (node (lf 16577880247) (lf 1153030367264423972) (lf 16577880247) (lf 16577880247))) (node (node (lf 99516339658901) (lf 6715317487938654404632) (lf 99516339658901) (lf 99516339658901)) (node (lf 1098977826827436180) (lf 105565196386356) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 2056415) (lf 108860778528776) (lf 2056415) (lf 2056415)) (node (lf 3490077) (lf 1153030369411907652) (lf 3490077) (lf 3490077))) (node (node (lf 237595) (lf 810733698323644444) (lf 237595) (lf 237595)) (node (lf 4362575917) (lf 131956428636256) (lf 4362575917) (lf 4362575917)) (node (lf 15638241445) (lf 6051207674188580175886) (lf 15638241445) (lf 15638241445)) (lf 3342661)))) (node (node (node (node (lf 1138823) (lf 3375457) (lf 1138823) (lf 1138823)) (node (lf 34636696838159) (lf 7084360458003596869660) (lf 34636696838159) (lf 34636696838159)) (node (lf 4228309039) (lf 1044920334828765192) (lf 4228309039) (lf 4228309039)) (node (lf 16577798375) (lf 140747018272782) (lf 16577798375) (lf 16577798375))) (node (node (lf 83572078723204) (lf 86866250981406) (lf 83572078723204) (lf 83572078723204)) (node (lf 10920940896786378440712) (lf 7896161313535881281566) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 57729796874309) (lf 13959913552) (lf 57729796874309) (lf 57729796874309)) (node (lf 132507192074449) (lf 16510222454) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1224988445433233416) (lf 702640711539064848) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 132504104607919) (lf 8265006130714777223212) (lf 132504104607919) (lf 132504104607919)) (node (lf 64327135043605) (lf 1130533261996294212) (lf 64327135043605) (lf 64327135043605)) (node (lf 208914994790460) (lf 1153030367398641702) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 47832447000599) (lf 6641602569237720039448) (lf 47832447000599) (lf 47832447000599)) (node (lf 1107989974220161190) (lf 1080963973643829302) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 6376054815) (lf 891809492369981448) (lf 6376054815) (lf 6376054815)) (lf 3375401))) (node (node (node (lf 2483200005) (lf 3178861) (lf 2483200005) (lf 2483200005)) (node (lf 417827) (lf 963856087936204828) (lf 417827) (lf 417827)) (node (lf 175926223011896) (lf 1130537656284774412) (lf 175926223011896) (lf 175926223011896)) (node (lf 13282160193960214593576) (lf 10066788374) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 9887652990688889487364) (lf 1335336) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11068316684945203691532) (lf 819750793317302312) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 15906414733) (lf 137999715598372) (lf 15906414733) (lf 15906414733)) (node (lf 9445818464107209818288) (lf 127557308317776) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 936845489248256136) (lf 7822194185559232315408) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 12282405043) (lf 131952938975276) (lf 12282405043) (lf 12282405043)) (node (lf 135804116164759) (lf 1071984265065775208) (lf 135804116164759) (lf 135804116164759)) (node (lf 3326211) (lf 1044942877501489220) (lf 3326211) (lf 3326211))) (node (node (lf 118209782145171) (lf 8855256894083166552088) (lf 118209782145171) (lf 118209782145171)) (node (lf 11511025036863824265240) (lf 7896161332227578953792) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 106994141370981130044981282) (lf 1153030365385375752) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3195187))) (node (node (node (lf 2617319431) (lf 3309943) (lf 2617319431) (lf 2617319431)) (node (lf 1026919682631049378) (lf 1080950779504033822) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1613893) (lf 1130511268542185492) (lf 1613893) (lf 1613893)) (node (lf 13429734148749317144620) (lf 140749300744214) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 11611119757) (lf 1008911880586788928) (lf 11611119757) (lf 11611119757)) (node (lf 8707655931444491223180) (lf 12885426216) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130856783577230) (lf 1130512369261789222) (lf 130856783577230) (lf 130856783577230)) (node (lf 16443662517) (lf 1062946280089419812) (lf 16443662517) (lf 16443662517))) (node (node (lf 46731190542357) (lf 1008885487811231760) (lf 46731190542357) (lf 46731190542357)) (node (lf 64325255864341) (lf 116559910174766) (lf 64325255864341) (lf 64325255864341)) (node (lf 6510256153) (lf 81372987424776) (lf 6510256153) (lf 6510256153)) (node (lf 3244303) (lf 1098986069003108408) (lf 3244303) (lf 3244303))) (node (node (lf 31337759285257) (lf 8855401009271242670104) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564843) (lf 14362001480) (lf 1564843) (lf 1564843)) (node (lf 7852597349) (lf 9395699724) (lf 7852597349) (lf 7852597349)) (lf 3350935))) (node (node (node (lf 11208417415) (lf 1008895936393117712) (lf 11208417415) (lf 11208417415)) (node (lf 1035927981531652258) (lf 8855247890182446678046) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 15503909063) (lf 1130533258909286422) (lf 15503909063) (lf 15503909063)) (node (lf 16175194287) (lf 135250937036836) (lf 16175194287) (lf 16175194287))) (node (node (lf 96217938927759) (lf 15033720928) (lf 96217938927759) (lf 96217938927759)) (node (lf 105015240155279) (lf 6641611587432091074604) (lf 105015240155279) (lf 105015240155279)) (node (lf 16175079633) (lf 107762541953080) (lf 16175079633) (lf 16175079633)) (node (lf 135805995245751) (lf 1153051257985663012) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 117110136316053) (lf 7895909108658213191704) (lf 117110136316053) (lf 117110136316053)) (node (lf 31339772796967) (lf 1080962874132201524) (lf 31339772796967) (lf 31339772796967)) (node (lf 1126021967398977690) (lf 130851011411976) (lf 1126021967398977690) (lf 1126021967398977690)) (node (lf 3440927) (lf 1153051260133146692) (lf 3440927) (lf 3440927))) (node (node (lf 1269907) (lf 1008892084880736284) (lf 1269907) (lf 1269907)) (node (lf 4094074909) (lf 698140414741495816) (lf 4094074909) (lf 4094074909)) (node (lf 16443547845) (lf 11812323342) (lf 16443547845) (lf 16443547845)) (lf 3260743)))) (node (node (node (node (lf 1204363) (lf 3514795) (lf 1204363) (lf 1204363)) (node (lf 10551960982613777399830) (lf 8264952078723155656732) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953575599) (lf 1130537656016338952) (lf 12953575599) (lf 12953575599)) (node (lf 16040911047) (lf 90169885884436) (lf 16040911047) (lf 16040911047))) (node (node (lf 2885787659) (lf 95668450738216) (lf 2885787659) (lf 2885787659)) (node (lf 7181033515) (lf 8265105202209998159902) (lf 7181033515) (lf 7181033515)) (node (lf 57729259970569) (lf 15838961772) (lf 57729259970569) (lf 57729259970569)) (node (lf 132507191877809) (lf 15570108472) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 97316511015053) (lf 8264852992934283558928) (lf 97316511015053) (lf 97316511015053)) (node (lf 132503030833297) (lf 1008900880974020652) (lf 132503030833297) (lf 132503030833297)) (node (lf 1098999269653364932) (lf 140754334285892) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 17248952545) (lf 1153051258119880742) (lf 17248952545) (lf 17248952545))) (node (node (lf 84023517546404981246148614) (lf 8264916047727113371672) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9076653868811560468630) (lf 8855392018564662329398) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827031) (lf 882780298319167496) (lf 1827031) (lf 1827031)) (lf 3162411))) (node (node (node (lf 10000343173) (lf 3342701) (lf 10000343173) (lf 10000343173)) (node (lf 1466531) (lf 8265096193911231774748) (lf 1466531) (lf 1466531)) (node (lf 1153027620231151792) (lf 1130493675953225742) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7449976939) (lf 17181098006) (lf 7449976939) (lf 7449976939))) (node (node (lf 95118293049483) (lf 963864889196724268) (lf 95118293049483) (lf 95118293049483)) (node (lf 11068532865973856010252) (lf 98960878764072) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 129756332327052) (lf 1130512369127571492) (lf 129756332327052) (lf 129756332327052)) (node (lf 16577896691) (lf 129757942218856) (lf 16577896691) (lf 16577896691))) (node (node (lf 3422724115) (lf 6641611572038928285712) (lf 3422724115) (lf 3422724115)) (node (lf 16308953267) (lf 7822239238048180518958) (lf 16308953267) (lf 16308953267)) (node (lf 999917328870719638) (lf 1130537662727225452) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3514795) (lf 140750777352262) (lf 3514795) (lf 3514795))) (node (node (lf 118209782145159) (lf 7896071238244798824472) (lf 118209782145159) (lf 118209782145159)) (node (lf 499763) (lf 8265105220901695832128) (lf 499763) (lf 499763)) (node (lf 1876163) (lf 1153049057083326472) (lf 1876163) (lf 1876163)) (lf 3424565))) (node (node (node (lf 4764852231) (lf 3219847) (lf 4764852231) (lf 4764852231)) (node (lf 1368103) (lf 8264916051025648255006) (lf 1368103) (lf 1368103)) (node (lf 11953940565910645915652) (lf 1130533258775068692) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16175177957) (lf 1153035863883120662) (lf 16175177957) (lf 16175177957))) (node (node (lf 25840603766799) (lf 116553870278691) (lf 25840603766799) (lf 25840603766799)) (node (lf 1433647) (lf 131948912115752) (lf 1433647) (lf 1433647)) (node (lf 53331750363153) (lf 1130537658029604902) (lf 53331750363153) (lf 53331750363153)) (node (lf 16443416757) (lf 140748494667812) (lf 16443416757) (lf 16443416757))) (node (node (lf 83418980840614172431630340) (lf 116557896908816) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 93091568025196665124454420) (lf 8855446057362144362542) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 778333) (lf 792716006916276232) (lf 778333) (lf 778333)) (node (lf 3277077) (lf 140751447654456) (lf 3277077) (lf 3277077))) (node (node (lf 10330428896601853558792) (lf 131951596797976) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1466523) (lf 8265105231896812109908) (lf 1466523) (lf 1466523)) (node (lf 7315693637) (lf 7231862344203410636812) (lf 7315693637) (lf 7315693637)) (lf 3473729))) (node (node (node (lf 22541666230281) (lf 83567716098072) (lf 22541666230281) (lf 22541666230281)) (node (lf 31338833174565) (lf 8855256897381701435422) (lf 31338833174565) (lf 31338833174565)) (node (lf 1035945575395639430) (lf 16845668388) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1974385) (lf 114360350015526) (lf 1974385) (lf 1974385))) (node (node (lf 10671480971) (lf 5829855753602429288464) (lf 10671480971) (lf 10671480971)) (node (lf 131403384971431) (lf 8264925065921484406828) (lf 131403384971431) (lf 131403384971431)) (node (lf 5839151123) (lf 127553751547960) (lf 5839151123) (lf 5839151123)) (node (lf 17249001705) (lf 882802295128490022) (lf 17249001705) (lf 17249001705))) (node (node (lf 117110136283269) (lf 711652306692849688) (lf 117110136283269) (lf 117110136283269)) (node (lf 65424767508503) (lf 116560312827956) (lf 65424767508503) (lf 65424767508503)) (node (lf 6510321693) (lf 738665109437841416) (lf 6510321693) (lf 6510321693)) (node (lf 3178789) (lf 1153035867104346182) (lf 3178789) (lf 3178789))) (node (node (lf 10478164980977407000588) (lf 7084324429206577840156) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 499741) (lf 738675560167014408) (lf 499741) (lf 499741)) (node (lf 1892455) (lf 17181032462) (lf 1892455) (lf 1892455)) (lf 3293515))))))
set_option maxRecDepth 524288 in
private def p30945 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8cc83b50e18c7e195a86fc2f3204943762e390db8b92009a861d0c30ff1436629a8576a1af182c23850d580b2183a42cc7d710b1209642f88250b6d09ee11d827a8e8f1d1c04350d38fe641c2868c23300ae41de3089076a19f1da43ba50cd85560fa23a3c7470fd1081e1038188a19700bc2a250c98466184c13650c78fae1fec838460f8896183c2978472a18b0bd481247638f8e1d8a85fc60706f61d8c83290bea18720543c950c18b9619f285fc5d50c6542f631990bba09e20b22a2c4490bc6144422e446988a611a22a1c5430ada151285cc5010a8142de35f85f70ba142d6289845c9f6711447d950b383a6272629889c8a163426402c883301161d2640a8748a15f01ac04b439d8c4601bc23f439b87360f541ce503d846240f23b1c2330ec542b6119837d050e09b483286348eaf214c3ab50ab802200340e050a9801a070a3b1c60700c209b20e7c233027a073c1bd826d033e1e441b9c8450ec50dbe1b983cd06dd3fce03d8ff2a14f05c42c7852296070fcc1fe8b02839307740ec8e22838b072400c81c4a14b42948538e6f05163a7a853c28f0522399a852cd731ad60a346b250a38472011c12a50a1a142388c0ea8e1ca143076c0e88e36a13f05140c0509d857a426e43487ab90961eaa84cc6050c65425e14e82ea84bb17ec12e5095856a2c1228cc5190aed3e9e271857d1f4d424e05280d8a12303fc0134fa78ca63e9a847c423072942360a281c2a11716e42dd867c906b1f5c41a50898be63f82124c23100660ad41245087828a061a842c17d06d9420e052810a9e8b167c2bb4f439e863d143408f40a0b70f2482d88609fa707d47e98576a10308ec13ec62504f916c62b284d08b5f16c42b285ae8fab0f243f287d48f87216c3e1422d884e08b2108c1f3042141fe20f867ca0fb16742d5507b8a061b1a83cc23d054a009a83bc37d04d941d620f843ca0e7006c2e850718c2611c62258470a0df0be433e506d866e0fa2835c23b0c421742834c59b09a5419e310806d04f11d1e42f8746a0cb3ec44165063a09e20023f8c7f110ba1d12830cd0906a6318a82fc45108d3010c234505d8ba21c343608576a0b721bc3e6505984623fac1265057882610ba82ac3f10861414e1f987168e2b15f438a445b8892116a828c44b08dd413e42e87f0a09b399474782831cf5412e2b584bca0930df4564504784620922822c06b0125410e1fc8716a08311242ec849708b50b1616283e8a07f166c2d5503d86a6176c01b824aa077176424d8632a07308cc030837b04d61f1e1db878b8f1621743e350378546029c0855035828a060a819c1ab0b4208ba7dac4251f6940c60f884190326087a80dc4132035111e1f9857d0b2611162d38433103a207c3f0422b83ea08aa0c5c1ef0a2a08020c2c1850022062a04dc4470796111204cc09b001a0262397c509099214fa396c00b0e5e1cb2817c30f1fbd1d9642d8764a05b17bc31e502b847609e2814c23b0c4e09e2813c3990a820cdc2808188a04b08ec30d8278a01b029c17e810a800f001c000900ca047163426050218dbe1c1a80fc4530c3211fa80ec337072d406e1f9843290131e043e447358e6a20242ae47cb908a1f2a13ac23b04e940662288468a02f114411c804f004d40562808576a02716342bb5011a02218ca420c85d108140463c0882e8fdb20543f6478190be1e023c4c513138d1ce639c8788a01f009c054c1f901510bc617882ed07d140362ec86331fc61172805c845101140262c484eb09791dce26484c706111d063be85a70e8220820bdc17b0ee5401e312827aa00b05240e05003828a0702800c10906113ffe205820e82f721bc40b416982f605a40134ffd82ca05d4013420f8b1e083a7f7cfef0b4d3fee7468df709923a2a116c5a303ea04241164fed83e63fb27fcc23b0c4e09f27fbc40508851d4642987508ebf21143af483b90a620ea7fac85f0fd13fce313827a9fe31da440c47a790ca1e9a7f7cfa310313fb62c8840504213fae3f688150f0d3fa62018fd89fcf15747f2c7e910be201a7cbc5911f2d3f8e3f4885f105d3f86322866690cf1efc42d886690c71cfc4354847815619347ec473b90c6194c39d88470d1921260bf84630a511cf639e88489f970fec7e54fdf880610f27eec0d304213f6e11e823f07d13f6615182d89faf1e2c42e87e6871710441c54fd58fb61da643287688f3f3f04217472b8e561e7c1504fd3829608aa3dec8650f793f4606a824f05b53e967d2868c9f9f054436485229f9b194c15e4fcb8b0a3f26329871a9f8f0cdc7e2c2a3080e0fa27e1c1ef0b0a08027e0cfa30fb53efe204816f08693ef619582d89f77098473d438b86620e2a7dcc5850e313ede0bb81ec9f6b07d40d4822a9f6717dc2344fb190ba1e2a7d7c0df1bed1f8e3a087e290471cac41185b68f67212c3d947af90de1eba7d6c145004d3eae0fa822c9f5314042914fa78d161c6c7d2c8471f4721944314fa183e2105421982211f3f1f647cec86f0ee51dee40f877a9f3702ac16c4f99880210f27cbc1f301ae102c1084f9588263e4e1f881ef086602d43f082030e7f1cfc3b7411983de02d41018119086f1da44328758841f07cc0b8820e886b07cc10743bd886e0ef421a4f9183de15fc1f882009f1f07c42ca8415043d3e361d4841108693e2e32583e30aed) (ReplayFast.packedGroup 6 0x392c72085d900ba211231ac84b0bda39d47368eeb225a070c26a8813026a25522d9c6370b6618d242cc05d0466387c6e88e31027a00c404e872c909739b4775884b1cea216403691331f9b3f3409a5133838625564aa91319cd614c47184859909639d40e18e631cce21641bd8e3090b321641438e6e90b32164735512f8be6130228ec51d1f65212e021806f109544b6037901e9ceb39d403790b51cd939d673a8043026a025273ace75203e44ae2f691259026135273ace6d1cea01bc85b4e759cda39d485b4cbd997a32fc2bb4e758086212e0e1847f073a16e480c81e70a3a1c1a40ac5a30451070e0e1912500d6205480f884b007e00f40218e751cd944960358815203e212c021886f1cd9381e70484811c0d441e39487e6838701ac4258011038539d60478e751dd737d40888dd09ceb255488890bf20d214844ab854912a5205603588151ccd1e3e3c7826e9bc339d477584971dc1377e6f084971bbd43e67ce821ea1c7187c23f50c99c16122c70450639c16125c7034ecf9da2125c76744e9a0c613a2425c84b1ccd3b8e2508e6e9cef1c2c35f87089ceb122c2408ee2909701ac736809703c2205480f84d5222242d485f8615109618f434a8e789097387c2f685eb1cd214841b78e750a260d5c5b848159cda39bc42584d51cd620547c58e64902b181425091251cc611c414390e3209e39dc41688151cf21bec73a484b9cde128423f90f310a6187c6fa8e6f1cc639dc4258e72a17f15b426950b79cde122c73550b5891239aa432c865139542ce05c8026a1631c8c04d50ad8b3a3eaa83bc3750df13f762c5820c9f9b13547c5c2f513771884815486f892a122477048659376217e390809a90bb1d7c005484b80ba1a1442541c38386071c42dc4250b463eaa42ac7010135214e313847e831715fc0c5484b8c0e42b2424c493216104661fd8118908b181c83b47c780ae1f1a415c491216520a614390be904f1c3c7c5481f87fa3f3240ec03d220d205624790f890271854864480b86fa202a408c451216d203e2c68848840307bc100421b83e2086a110c1f1044120362c88fdc848f08c4123424d84620932125c2310495080e0f78202840b07bc10241fd83de07f20ffc1ef03fd1166224845888bf112422f438b87420e2a111c1f10445087e0f8821e843b07c410e426f846609ba239c44b08e509ae119826a88eb112c23a47e5893642d23bec7e50ef91dc63f287708ebb1f943ae47cf903e1f3a3ebc81f10391cce3eb87328e6f1f5c39b474b8fae1d2a3dbc8150f6d1fe640a87f88f3b212c3ce475b90961d6a3dfc85b0f7d1e6e42d879a8f7321943dc47a390ca1e8a3e8c86f0fa1019e43780668f8321bc3e04743908a1d0a401c84510a91ffe4298802866b217c19a474f90be1d3a254c85d09511e8642e87a08e53217439445b7905616da3fec8290b6d1f4e41385b68ac7204c2b147d1901a158a3e7c8110ac51ee6407856289531ff425447b78ffe12a21e4c7d307911ed63e883c88f471f3c1e443358f6e0cd23d0c7b506691d0e3dc833485431e8415047338f460a82033c74300cd002e399800a8e631cc400547298e52002a39bc737001544a62e58666a1d307cc87450d780be435a83ec58b20f90e76229839ca1ab124486a425d84720972833c23b20cd41ee386907a84931784124507180ca41c2819c1f5206540f6146903ca05f107c81751278c3640b2806c0732019053e0fb814e8d8f1c343634277847609da105c1f3041508360f9820c842707cc109425b8472096a12bc23904ad096611c82588c971c3c325447f88a611fa1a1c23f0685143622a850c84ab08e412a422983ea08a2117c1f5045d089e0fa82269f730ffc7dc500780ee401a879c62321e5437e03990de9ff301ec7fc512580be0194700512387ba0f5c1cb4279804e171c13c446f8c0a112c85e846ea24306840135107824e0242832c49b220d09b6303823320ca09b216ec06d04760bcc13c42d785ae0f3c16e511f8cee1ad288ec15103cd446e340862ca21b158c1e4910d1021446637a8540a16b00e485a51178302445600f80d8a22703ec09a51118aca134a7e3c4231f8d443e02180968edf1dbc1e4910d903e1f4a885c345030d1e563eb8794a1cf0a1c87340a782160c8c841832b014e1aa416d51098b3e134a883c03920763f8c85a5077850e41dc832d0650c65401e11d8393200d42ee85d8630a20b0b7c07351038b46134285ac4490bb242d287dcfd50859146e22590fa8a33146c28c445d88921172880c23304d9439e119860721cd09f603b823b072609f287fc60508e143f60808026a1f714c423950f98bae426241ac74b106a18c287bc13d03a2067a86cc53921b143d62668576a1e7114c03c853b08fd073e03081cea1e31634291480b850a015c40550ef8dea215a864c6990c7920e642f8838a18b431426a47c7850a0df43e390768ea721743a947cd90de1f341e450c78a2600e40af4ff3880e0dc23f4c44903b61fa242cc065218e432242bc23b1fe5202e30890770d721bac42c8794900f1bd41cd452983c2025a292c5250ace14a23f4c51300721574403880b10be20543f4885708ba16d437550e380ca438a863d0c70f2943b620182d2a1d71bd42a150e98b1e0832869c7e910be019486950e786f609b2872c2df0cd9438e30790c320ef)) (q (ReplayFast.packedGroup 6 0xcc41d1824306b6477415f51f79db23d448fac5f504ad47ce13082e6a3e310148b951ef8e4245ca8f6c4ef026947ae2028440a3d30a7443088690f5e1eac39e82e905720a0c34451e7819a3fb28f2c41f062e110a8f1c3151f31478614e82bca3bf162c8db51dd8f7e1ea28edc4f5026d476619891d78da20d728eac4f50cee03ec26b508f84e2423a32dc6610cb617428e9c6c91f7147461d69056a39f1c7c2d7c4f10b5d473620e843ca3930fe43688718a35b102c065820b02c205b4046802720f246b409080a8a23b063488e40c7818e47228e5c3ad085d472605d8026a38f03bc05451c5866e0db28e1c4bd238317cc80c51bf885e46f67e0871aa37705dc291435d87f20d7438c47778f861dda8dcc62104ed46de2cd84f10b5546c620591b0a36b13e42d551b38a0a053a079c27101e60c0a8d8c58b22f546b6065820b235a0b628d7d1ab05a546b6169816d235717d412d51a987fe16148d3c64d0e3546960b7836ca30f100c1879186a347140429f51a18d920db28cfc31d10bd46760bb836ca33701cc01347159f461c528ccc663019e0b628cbc6531f96426c15c50ad884e42b28cac15504010d76433835ca3270f7416a51918a02147a8c7c3d705a946360be8434a31716642d65189862a461e20f8442a30b107c184518385621e8a8c0c3310f9945fe0ae8204a15b03dc856517d8c3609da8bdc0cb042145e60258254a2ef17bc12b517584ae09542dc800d205545ce20e8440a2e31d6c3bc516f83c242327f3c1db0a2600e47f3845ca2db17bc8b5c04104b145a68a583551011459e01d914b1fd61512104c045031207cc10485769f5b01c47d651658c2609aa4ddc0731375458e3038632a2c31f343d282bca2bf1a5c31e515d808e09628adc7cd10c21c5a8acc5f904ad455e21c83e8a2ab17b431e48358bf620d2734c5e71cd1454e2d08faa840f01141035151809617e41b3825aa29f10747cc514385e6450a41ac04f203102260158601022a1a1441a80889dcf3b9c12544718c0211c228ec04d0a39452e1aa914aa29b21b438e514b8bca092a8a4c5e708b5451e30c863ca28b0cdc1cc5143824a0c9a404c809076d3b9e773815e8fe3015486b87f1010d4506394874d8e9a02da89fc06106f6440289ec5f904b544ee19b8423073144e62b28540a26f101c7ec5135819e12fa899c1a5029d44c60d19078a25717bc12c51258a023d12887c03b0bce443c1a987ef0e72092a887c51308b9442e36f8524a20f078404850e780d60252864c353207a20241dd50c58bf6096a85ec403087a42ee1eb82d8a16f1ac431e50698bf60962833c2c904b1418e0e887f780c614c439ac7350fed410602082549fcb167c26b4fcd80da0242779c06f01293bc62d1822a9dcf1d7c3c24ee580860252771c16f1d9f102473ac591086939ce3188e6b905e3fd422d4e6980761174125850f2215392633186b49c8b16c425e49bb860226ea4d9c4250731146e4d9905080c7018c28d4e41883a10fa3dac7ab0f6938c619b83689c3f18948154e0b85561742703c56d09ad380e417862c9bdf15c42694de19fc618b26efc4210885373e36f851e94f716444aa49c985be0c9a4d9d00b0fed23861e78210912f1754343862c912b018487348598b4a1c9a3fdc1990e5111c6238868521751fd60ea837f0a6626ca3cac60508e2176485e478f8bb218ca3abcfe508b118d62c484ba8387176413640e781ce01b431a8099012e00f44298fcc831f05ac0a740e79bea399473181c30c6a1e3c0c7912d1cd6017c04c8127021a184c83887f30fea1fec7fa87570f2a039c4e484d5102a185440986990b7621641ba826f05be19f242cc859151e064c5c94859832e065453d40e79b9e027407382e51c92204c2e985ed1c8a064601a845a831f37d43c7818f2082070c718418f8f1e18d40e18e6d00de438c04c8097021a00a4021803d007e2054718805b10b2063c54788970322225404e8dd0831f016c7378e63031e06546e88e690466238404e8dee90b3016c43f8e631ba239cc42c809d05ca1d54073478f8f1e39b431a8ddf225a381c2f691251c05377e8648e7520c51e3e31a878f00da214c6ef806d012e00f404c90c50269377e3c7806d10a618d4736910f1bc121be72080e68f1f377c3c78e651cda44ac4374ddf9c161e3e31a81c31cda01bc1ce901f21c611fc2ff8e1f00b6025c04c8043007a04347678ddf013a3b8c1728ee501ce0e143ab878e9dcb3bcc24b8ee69dc73bc424b8ee49c3f443c70f4e7580862f4e037809692ab101421a48458842089a31acdf50386211473a89551dc618d24aace6d09aa41a440a895520ce037c8988b4d17a619dc2718bd4a083399c731837b208142d62128226a0cf44c454750419cce39bc73182870c0e017488087930ff241c47354eeb8672053a73ac6351cea3b8e0938e649ceb01bc725c03d0129390e721830c9c8f01b404a4e4387ba0e52422ce6d108a42d2705d0b71cd9380619e814e908b39b4037901f1dc518de2c8820c8c6b39b431a81c31c8618dc4224defa20e4102422d111097918de037839d203e214c1cd86371bde381470588451c0118de1cd86371cce39bc4228e62912b039444a8e409c8721bc037901f1cd2125c7374e418eae1cc270fce47092e3912425c2f520cd21161bd8287159118de7238e431c8a) (ReplayFast.packedGroup 6 0x1b7c8424c118c023042604d26518114876284921ca34b10248d2519587ee46528ccc31f23314a4e2f690b68f4308dc3d04743846e1d0a19ac23706690a8611a82a08e6708d4399472b846a1caa3dbc44d0f6d12a622684a8a25f166c89745a98b3616a266dc3ff19b533462c48cd0a51f01bc9405149807645228b2c06522c947262c091c8a2ab18648aa527f893a432a8b7c06b22dd45ee205917aa31b163c8c650438f3e410a406c1f3101949e6202820ea20b168c882526588a649fa834c04f20d1214e03d885284bb013c12e51bb884248ca842c3372109468643687e32035466e1ff85850ed23e8c10091a11f71464e2c0815707fe08028b8c6ef0de6491a897c4eb09ad13c62c484f0a2370fbc21643c18b220f02882c427021208ba29ac6230a6a11fa874d12f097933fe19c8cfea187032c8fe50b5819a43a2839c1bd216916a62c484eb0b51411e1d383bca02b08848b8811a90bb0274018885c9cd3165c0ca821e9bc3168c69bc0f91f55348e2b2856d1a271b7c8dd4d05835210941ca4cff860a0c24052919a99ef101c8c9836a99b716141014cd189d61302660c20319731dc4436871a89e313c42d44c339866135a657c04d0a324702629c5910421311e1ff8202988313b42604c33a10601d426848498be2496222ec02f0bb2212430285d9213200bc417882d1fea413c22e854d24b530b601685db109130862ec8de12195305e7fa87811cd130462ea911a981b44b42cf85ed08d2163480a4c098bda01ec80c901f1807163489241c3850e070a5ffc063218644fa238c06508e109b61bd826c8fd3179c01d87e897ef137464b4bf38076179c82349b180ea49923f8c01d20e51fa622d8feb208d1e260ec87888e8f1a8c93746118bb2116a168cfef0e35015602a8c888433011c1684055993e015410c9291195e17a416586a5221a4a4a10cd291251e0f642b583df0aea300c3088bf70e8e2fcc0e88c0917fe0e540f4827f06f608643a28cb90a42144c4d84747a51e1d1a308d28f0c221d1e5ff804b04311846947861117fe1d1602782188c234a3c5f98c0d0e8a1d1c5ff8219001a1bf46048c0303ee0f641ef81f5072e30840e5837d0c2214ac3f44747a51e0f441ef8bff06da0b2c8bb4745a51e120c9458c1080ab015464f457180e64a5202ad28f00aa15c4660929c8ae3302494c8c1680ab4a3c65a82190596012c023800d0052013c7c585710d56450c5fd928f196a310462380550e8e33fc6198d13093a077404e810f010e1fc43a28d230ea64414814474780aa129c1488c53185a33dc0ec87e5021e1d1a2b8ccb5001a3e2c2b84cb5996a305c60182871811311e68282911a6d3106623829118812ffe6578bff180609fc60445718ae249e426b4c9b991a0a4464d4cb599b64a6a657ccb505160a146574cb599a20a0465a529d99fe0a3c65a4cc18522330294dccff0512334266dc291050a336a94cc28d05222ffa660cc170516330294bc1b103cd4a463529290a52b07e40fa82f302150b462fa82d104b14a4630d926ea51f4a449478c830c363224949c6a524dd4a3e646827f251d4a466468c9b051a4a3e63e8c89251b010410c528b8d4a17a48a3526d83ee07e4936528999060a0c64d510d8b86199a10cc2cb23f5085e10b821922193b9e2f283591dcd4a1e2f790b6a50b204c26c5283861a0c9a940c1291c9549fe0fb81f9047601ec013527d83e615ac0fc80d9009212ea93cc2f300e63e2c93c527b8baa0a2431852798ae240a4268527799121aa465552758b0a0ffc38d52739f3e10c2814c07b2051022625285db051e0222938c7ab0fbd217642e815ea4df17a431e41cf8c26073a936c5bf0b82009a935c45309a549a622984d0a4c706c49315267807e079a932c3e307b207e40fa810b099e0c12347c5e90c8a1a3c33352638dea0e62930c239004d497e3488666a4bb013484f525b80b211ca92cc64520d5495e301863281170164145808aa4ab0a14045c1dd011543760fb81f921b9494e351863ca4a30df455e524f8d0218ba926d05908b532e665c804f00862ffa65ccc0d008232e213cc23b04f1492e0fc81f509de042a924c41508611cd62df82588c1f14bc39a860ea48f196432f85d0a37f15f48df52458b421bd40de85408f871f0c3ee5243847a08ec181524187a6084291fc57f2329442e0bf910a837706d40dd8026a47b114425d523b884a16840de822aa473164c5e15237884a06a411352358b4206ac11452338b4206ac1155231884a06e4113522f8afe489a916c3c1097548ae2bf92271fe2169a3aec75d10410f062fb851d20320afe069821285770afc1e082baa45313b426b522787f602d41014f718b2a2a2a243cf711b72121c7be52258932125c6df4f759ee636bc2528f74a44701348e0522182de0dba433c3ef23c10d864338360a43f13bc25e430b8b3e11e426c430786160f5c183521d8b3e06942a050e982e243a28fec40923f9486e066820ca4331ebc173521786d21b748ae52158bf20962909c62504ed4846284814ea41f11e4269520d807e0252905c401088148260398274a40f0a7413082e8a40b215c26a520382c605cc0135201883e0c5421e51ff81560ada8fec16f041547ee2fa8258a34305448d051e3883e478a860c5c52181458614e91608d831b0428651f98f9a1e9415c51dd87ea))) (q (q (ReplayFast.packedGroup 6 0x4d240b99078a75701c481b53a980da09ea9d3c275241201dc11353a580da42029c4c42b27114e8e28a8718a74314447ac539f80fe09846ce92d11e0d400618982a320013f162138fc4a4f7198493d5001884e40029cec6f5037a0e62965c58f25954e568dc9394a737035c9ccc59109814e5e9098ff904ea01dc2a153959ff2482426a53939b0a0a0c6df5381866e4d747e3870d2701225e2ea810d112e18bc041938ca72300fc1b4538fa71e0ecc1d48acaa71f26d41d38990a71b02646b5538b867205141b45389813e04344ee8af3271202641d98d6aa71327740408bdaa70f0fcc38c5385813235ea800c67720014e0e1ea833921223eaa70acde5021e38529c0c3371f8e108c38792a8a6ff167c429537da0d20dba9bdc6df02ee0dba952c407254a0da29bcc1a121214dde33182d6a4e320d42614867a4e2219a9bac775265d4dce120836aa6e32d4c1308b9ca6df3bf48be8f28a5e7037c979532584c24c929b6cab901be29529b5c06900e20792399c1cb03d1027e04f8733021a0cb4399934f8e4e3a6295ed2bd17dd1cce9a7816f0812027c3998337242b46941b485f90b22457410947338e66027c9a788f711f619dc276921499ff0f541ee8cfea42b05bc20485910426034c90a83d507ba0ce487e84d510ae0c32084c5a30cee04229b4c83526cb159c261534582ee0ce49a2535584820dba9a7c09f0e660fcc9a793550ed21f6c2198415262e2a9a9acc7db08654d3e5798ba926aa3f548234109821248a2967c23f25e944160d59104a34f322c8ff409f880e1ccc04f934f17de2f6c27087270546101c5268585259e2ea4579862b0106469a967ccab195a3f1a8d3c3f3208e0e9c3ed87df259e3e8c8d352a390c6336a950c5650981027e9ac867f0e66293416f809f082a104455393171751027e1f9809ea3ff32247e34733821a1ccc39391ff25993ef67d18769080e16148cd8cdb0e360f747de51ff880e4d3c5b0901b0fb61da41f992a325411cce3999365066e47fa9b3c073205547fe1f98b61166a406c14e87db0ed21e9c9aa840902de47fa9b2d35916c24a8c399536387364d8681490eaa6bf1c3c15383e8a6bb101c12886dd06d54a8e2098407066e0fcc21992a30fb54bce0f88f9d0f5e4bcc3e6535b8b3e48a2399cee325c61ccc1f984330fb61da49aacb35255e2932399d3550e664d660b7840726994d56203934f26a94cf606f8aa6a243069c8904733a5c619fc1f98a13013f10cc2c28407055a1f6c99e87691f46336c7dc871b013e1774399535587e6406c3ed876925434a8480d87df0f3a1f6c7d183f325ee0dbc1209354a6af01a404a535597522f6c57983a704c2020c149535395fe4ab450953518ca60a7415c4aa5954a2d7a9a7c16f269b035c1054fbd815619347de534ba6323f0a9a4c40707d20da41279078a68f094436e836ea3ff0da42c8824123fe084a9a2c1a1236542460829090a68706742cb9341885a3e7c10f50e7a1ce079a99fc0ab204520fe2c2871a8e67190c399883f0cad4cf63ed87d903de466c19787cca677106c11053399f461c6a87ec10721f94cde2c283ff26520802081c6dd0e0d03f608180fca66b093c0b9836ea6673c6472f837b1ebd0afe0bc82bea6630eac1308e119c22482477e532f81be106c963532d9bf2482473e532b84c239f2994c8631f714c9e3d5876ca64b037c53e532385b61aa41695321880e198412882daa63f466c3ba531d8826406c14e92190fb14c6e0b38179004d4c667ea8432a62f06a488253159f3e10ca90ac409234a05bc109836901a64852989d0690a494c467cf8220a61f104c20a8a68954b037c552530d8156336a985c07720554c2603f8af0a60f09841d38efca60b3b1c76086811d894c0e1ee83cf07c6382a4eac9d5033a2612980c3dd079e0daa07ec0fd004d4bfe0b18026a5fb26d45d1819514f94bee19d86c6a5f30dac1b6804b04b14bde36486df0e323ee42c08a3ea5eb0ce401352f385ce0e0410d4cb987fa161465c92aea5e30c149738308a5df15ac93e84c0a5db3adc73682831cfd382e7ed8e0b07d14bae023912aa5d3011c84952e388264b8a973c07304f54b967ea83bca5c710445a052e1822a375296fc19d04354b7695283708f0720ec3c152db87d23f6c15385d0a5b3094416b5273a4e640c2335c63f105a210433552d78b223af42598210a5ab04546bd52d39ad239ec968c06d04e94b3e3ad879d023a0a64055824105b54b361948e989f9316047e452cb82fa084a964c4110f3d4b1e2cb8220a58b105411052c38816035c16c52c186563a6295fc0df0326086a95ed2ad14994aee0c681e6a5730a9c3255067808e419a8c6c40923194ade0ce92b58b2e087a959c1770a494ac60c6825f100e2faa957c585244d4ab67e5858510c6489a955c3b307794aa62e8929f04e60e5a953c6531d894a961ee82da8d971b2c41252a3a3362932950c1511f86293294cc6c90dbe4a6438c529f8dde1bcc2e8529d8cde19cc2e849b3866e26ca94dc6ed0de2491a94cc58117cd4a562048434a4f7101c189825105460b5233ac2ab0c9519c633886750ba1465e1ff9196a35b430c8d6445d890a1172610c4a718412ffe3098bfe88e3122c2384789893a1e22932c60724f546fe1f991bea4ab015c92a408b8922022a0e1c49b03851e562428794a10b) (ReplayFast.packedGroup 6 0x4afc3ba877907fa3e8c3d9871d05ce16049b853fd81be0a746c483fd057a1e943d58f9d10d208842af871ca57f4afc5d453f996be16449fc5217881205bc8fe920b07aa485a9fdc0ab1fd94fe636f840909da48b2796cf271e5a1a147944b5f96be29329fbc3231d314fd62fa8fe096bf16145af8b611f2a4f5a9f9c64d27e313b481153ef80e207029a9d353056d4fb60b5836ca7b30a7415b53d1a6e60ada9aac63b0e154d4e0a8935496bf2f1c1b193d927a24d4c5af53d988024f641b1872108820f541b592f90bde1c2a9f5cfc108654fa66eb8df927cf420c0069092a7cb0ca49a753e38b1a12ea9f0c6dd0dae4a729efc5a324514f762108f98a7b7491c23b84d0a7b34f5c364932914994f5e1b18b34a7ab105c5d453d38b463ed2979d2f317514f461b18b35149a0a7405a92af0eda1eac40f8beea79f194c38b5329a6524aba8a6c771229910de05a84369b170cdc86e8d550731362620d8aa69afb36246be828d1b154f362b985690a414f2e3b687ab05754f269e18d6b1cfa0a2474f47038c4a1c0a9d9c58327654dc69b88ae4a78f215c26c53c1834e20529dac58307e24ece0ab8200a75f0a0c73e52f784824bda9d3c67b04f60c0a9c9c1ad211d463e8c7843ea723108422053898c4219f265ac26126590d8e9c48363196a107c5e353498dbe40626a9c3ff1f8532d69c48bc706c610749a48cb508424b446a9538d89da1ada9c5c5070dda1b5c97d536d8cb64d9e32585d0a6930d8c20e8af3175232d404d8e871cf60df41438e970dfe3a3a65ac3630842107421c8af3269209dc90492d10c3632d29a4c363083a2ea41b18af308723a141308b60a67b0984742436386c64efa992ce8506fa3a92969c3130e4d44c62428db086c740bc1b150dd866e0e5281bc22b00e23eaa807c40702f203441054fbb8122353401f820a9c6742441134e1b8aca1362709cc0719ca0a446764d5384be09dc904861b16c22bcc99e8d531c220a447094dfda71601ac0e04ded99ca333c1428c06993740dc84182d891b309841d58efc86c74e241b18c9b080e10f45a388d9021a2b4c6458e87191237b419b83e91bfa0e64312902b00e648c46fb80df151137f67438ded066e01dc815861b1d1e0a341488e651ad2093c89893909bdb097c13b92d30c360a447474c9b880e10f464d8b469a9b00f40494c9b880e10f446c810d15a63eec6458e87191239ec5c58285066e0e546b4806b2722068c9a44aa5a726364240ec59f09a10d8e6a693bf103a0d8c579831d080e110419b840726ba2a941cc86250dde1bfc815806d0fe24d7c64d8bfa954b0cdc11d8407021a01dc8128f8b205637b46fe93b3214a093c16082cb21ba0fa470d8ca1193a328c3408aa49bfb171c19b81a31c6637f48524e33880e07841b48dfd849e0b24160900e9bdb01dc8128571201a042c1f4800f191e3274148809517f9353640e836315e6043419b8d4d2769355631293669a9b07d419b8407035206e49c89025214a0b041f48bfd191e0a4464e4cb596c24cf465a4363903a097c909920904ea01dc6aa8ded04ee186c9688407214a0b0496882770c36429413a80772412484c12f83631a9a268c5a0807f075635aa6a6cba9267a35346fe932c86c704340f1836316c24cf470dd3af187a0fa26f6d36d15964cb46f68dfd86fe37f26aad3a7103932d66aa8e1b0522385a40ed3bf103a38cc579840708820cdc1cb86f5072a101c37f86fb271a0db48b78cb49d0701a47418090a5ef05441b450ab80d20254741c00f021538ce40e8e3315e62ea40868e83134629a403f90458756064c71b8d6b21564112741d3c71cfa0eac4ee4e33903a38cc9df443799b610dc08b4e33a4162bcc97b81e716c2101c5d493c71cfa32146418e3306fe3a0c37f93c11d014bde5799325021a06bc97b8b61278f09845d452f7880e39f464192f7278e4f3297bd2f701294c965b08ba9264a09846415325880e4c945d482611cfa3214719837f1d061bfc74081e727830a349e08e62a64b101c9e493cb02c645bc0e58071264a4f369e282c107d22ff41428c84a797101c1b683690e020b041f48c85191e0a1c64e53c98672072c0358071278e4c9673e93251bf14f1e0f68363278b4f1414582851cc54f166b3827f1ac94f0e9e18287050a35ca9e1ce810522359a40ed3bf03ea20742038441271b101c19b935f072e4d7437d836b047223ec94f481da77e20745798ba916c2101c0fa8261190a3f6c90592f711f64de297bce7d1be3093c97b9334903b043440e89a315722d0403f83ab271920760fa8407103a2bcc6f889b500fe359c5fe8d6b04fe359416083e903b60d8c6ab4df19be227729e0c2c127630d8c1f44df180fe4ec240ec1f5277e101c0868df108823bc49c8806b07c20ce4048881d038e093c01f820b06de1b249e089b514523ee4435873f2326300c5ce53c184c239f497bce63051a37ce3808e809be3101c08689911de201ac048881d049e00fc105836f13ee0ffc36f92f715ca21ac39f91929a9b35346f882911be54efe9c48bc6a723101c035939101214ef60d493b51a094eee0a881e8a7733c446c8828b1da54de62d1822b26f23eaa9dbc28d1cc54ed61cc8625205601cc11353b3880e3f349c8c24f27214ec613083ab1b114ebe2b88c3aa75b4e2c8484fbd87fe3ef29a4c40707d2)) (q (ReplayFast.packedGroup 6 0x47dc5f74ddfa57a04346ef822d064d4f2e32993caa00b01dc802543f82aa50fa995c3a32655519e2d090b8a8cb47d4851825d0d7d518e1218e78a8c332b4601515b87ea0abc1aa834722b547de32991f6a8bf376c8518e78a8bb090c732545b8fb22d7aa2cc0d30419515e1f9871aa8ab141c2bb54538dda141c29e54518b1e44929e0d0912782009a82ec62320b9513e20c8ba8a89b0a741fa87a29bbf10146ef544b8cc64b0a38ec3f90e391c5e38b94498f4e1e8c1a782b8a86b3f8432294348f870ebc972919487130cc420894010f860e22a23cf9f2801503e7338fc3a81e3f0a47dc0210036042a173c3c7065e23ec17354458c9a0b5a8c0c4172301510e8ca841706621dbaa20c56509ad0d76368858102b20d72a15cfc31f720544a15543f82b228faa1ed40d10c64722a1dc3af21f64652a1cd4130fb550de210843ca86b16e433e5433867a0e62a18c411175150be15987cca22b165c5f547b58c3217421a4c35306921ed415b4207808a4454103542987ea50a2a16d3d516c10d361a682b6a673406c7d087db0abe4ce2a15c6c91f51097e20c87c11f3a0e1c10d825f01b60c0a88bc045222d504e1ff9412a7e702ac9f954298ece1db43e687ab284f0f1c1a382b68e6f054c0ad8736a84b1054219542385a650862fa9418a83f0e34181541d8bde096aa0dc6d520f55066020825aa82f136c26053638dea06c49b154158362167c85c54138ed23e8c7e183571f714e3633b938ca823186c973540f86b23ee236dc6db0e1550361fb858302ba08028ebc58502ba475a423c3ff0b0a1da47d18846a81700fc0c052b788324ada423ccdb108e1c6aa04c1a106854f5e30b86f8a79702d49e592aea7a31da410047bf809e43123b5c76b0f7e0d6a9e3d3c716d20eb45c553c787460e9c5b653bf875a3cc29d7c86b0e7e46529c7c01100320242984c6db0ba145362c283ff229a336a90ad3af1d3d115622a84510a3d41160898d689f770ad47484dfd87de0ae215ec3ef0579225e006818290830db4025836a878300f4723409f878208b404f46bf8b1a130a1b1d3d100820da204fd3bf112e100404f83c10846453c18b833706c621040f9918d219a1afc9eb89dd1bfa0e5c37a8be70a9a2faa6fec1f3021a09c41788fbb19422ff43299308912f100404f833706c621040b792149083027c1e093c7229d19b606d9406813f2a9c6fe809f06c6043490b8e87065a0d8c6fe809f242e3a1c82283c105be19fc90b8ea50d3a1acc35486af1d463a747508e9f0ca2180444b882d108219b290bd38f1716485c4e04dfd954e2ea41b1809f0782100420f843d208a0c5c57989dd17de064c1d5807f0ca638dc6b58ea1251a37f2822d04516214f1e18b836325794a669e3830ca08b04344cf8ab32532411204fcee3013e50241e083631f320c5c95e54098782107c04fc09f178d501e33b9228a80b0a1c6c846bfa7fa1afaa01c2a9018202a2a00c41108594c2698489daa57b4af459a53ff8c5613843464a9f832e064c54f5205a40a0c1a9fec5f10ccd094e0bc825306dd1c0e31c8702a7f30aa405453f7847a08ec18253dba1361c5a3bbc777070d4f461b492bf04b14e9e2fa8666a73b0cdc36e86d72551433638790cc8cf719e433d85d0a707011c84941b9837206cc0135373a5e601dc181531d8b1a3ea2023c045008e0dba979d3a7061135366a6803d002e036294cc99f00fe2aca433c86716bd0afe2c88409057d362e284857696bf0fbc21948fb84be0e521e0cb5f0782362c47d87270842102421e810d06c60c9a842c239047e0daa47dcb611b160f045af836327ae0ff49c18bc711ee23ec04f901b0fb63e8c94c908517b627742a98beaa56310949ce508d8dbe163c846515da57e45741b45085a716168427690850d224f6a842c4ed0b42164462084bb01a603040dd937d02ce42441144d8b87822d7c204836325621c9c59a8b611b120ff49798337083a42145538bef17ce194c2c0871b10c221a47ce87ab1b164d443649372a5e72d7c14e8d8908120ff45538bef25e6194c3d2886123c21c6c055858125962f9a958cb5f06c64fdc9878b3527f22d8414e833707de10cc3ed8fa30f4e1f647ce93d101be4cbc98e92b104354f468c68409153216042c8871904221b2405593d0a7f34c3c1f784330fb22d8414e92f3154d4fde5e393838e420f029b8c69d18654afe1b485f906d948662d19382a42f0eac56951a5a1361c721e0c363078204349fb508d82fa3ea26c5c3fd01be0a74110821b17de157c0c6865321ba1c7412f921910c10f0604d810d06c60f04193477b8baa11c21e4c77b07911afe1b585f525f10f065af83c10d7e27746c58b5f08124e441b1844114aa29a41ea841d25f229f42dc8261075609dc73e4d8b96be10242208b6116be10249c88d8927ae0a741e086bf13ba0f5420e836b257e09043ba83fd0f4e4fec15b46f3a0d212fa35fd1a507aa482a1e0d3f90c9a2d7c5b0840927224f5c14e86bf07fa164437988690f560af405584ed25960f0425e46f38d921c742c086df15311afe5af840927221b245b093f90c9a4f5c1b1921713ba4ff405592cb01be0a746c485f126e20cdc20e843f0d261aac6c587790f660b9c12f839721ba1afc37a86f30b22196410987f12119362e06f932f04362fac0c68d8b1fc94dc606f829d1b12) (q (ReplayFast.packedGroup 6 0x29c06d85a30dbe1bac43a845124d2136c35986ad1ff521d6203887506d60dbc11f817f243121d6203810501fe08e41279091259e4fb2375c4ed014e1b7c8c69383020a03fc2d181f524d2163425e90e909a2118c86d92cf07a64be236cc4092595063e282818e8daf0cec36c40a790ea1c8437586a90d660c4c36b887b03d601c491680a690f7003c43d86dd203212ec25f8565186521ee007801f273648b40c1836e8daf21d437583130d661abc2d192690dae3ed490480ff176e3a546be88b68daf1bac35985a324d2041407f88750d5e1aa43908407245a13442be887b1d3e1b2436b86dd25d20b0c06a936d1ae611dc20793eb13794ba625f851d25493a7e2038e9f259e0daa916c835059212fa74fc0d51d3e12fa486d47512191bae27688750dd648b472484070d5a1c04350933519ee07ac0f6823900e2058c64d90fd08a616c491e522d8dd621d427680ff1c92168c35687010d4249a474a8cf69d2f07744c74e958472093c89081ea9acf0fc41014929847a0b5243ace9510ea1aa435786b31ace24a40f681eb02e6424c25f8c410a3a16c48798706925310242c8922d244121d62768e9510ea1a8477181ed03d605cc8e090931c8a4b84879870706ce4294493c9270aaa24a243ac6b51ace18ec380922106de4e0c0b9948290e721cc2aa88749d2b1c8437586af06460bcc9e48d789acf20d46b392e9097d21fe41a84be90fb114c313885327161742375c4ed0dd6219243dc239214a21ea432ce8d1ad23a3c74384a50ffb0a4457046eb89da19fc304c6ff0e021a847468d691d263a5c74a8e871d22128c30485dd0d72077431f8865131e21fc4e3887d0ffa0e9c2a488030dd5243e2ad8555121d202e37f8701203e40a42958e971d2a3a1c6b4880b1cf53fee7438d691d123a3c7fd829108b94eb631c863b0e021a8497c823f07ba4d9a822c50920894bfe41a836ea5bb17ac2f7836aa5b71a8425d85ed203148565218ea38aae25f25dbd48503d926f675189bd0aa22eda751c5570a9226fa74fc04f25b935e64ca855715d121ee43d8557115535de4b08551122535ce2668453275a08aa6b3c59109751dee74f8ea11d4639f474e877b1d3511c66bb8d671ae635bc6bc85d708e108762ca8741043943d60648026831f0ce40c750db8b1a300c25e90f508fe118c28290daa26717d48b55045867244ca36cc6d920f53c2e90a8e669dbb41a429083670a3d003e007800d02153b4620392da9d9b06940f34dfb8346078a6ecc03f25fe025a028c17300a1353e6a78dfb1bb2043c6b84dfb8222044c6a54dc780de010404a417b82f6087a6a7cdfb1b8e04546a74df79bee41147464da180824d5a053c0a7080e0c8a6c0c06104d935f66c08ecd1b420a0c1478d7c9d9b360414882871af936866bf82891d9936066c08da104fe0a2c6be4da19e160a046d04d819dba3b441428d80a90b05cc0b19090a5bb101c024804d25b91fd674b8e350fea3a1aa41d019097d4b8674692e11ad13c0ea418efd1e060a446c35483a906366c1438d92a9070a241428f28a903058c0b990fca8ff09fc73252f59fb64bd41f4547d9f820ef2a3dc66309da4e6a9f5c3f327d64e1a629c0cd18a551e62ca841528ef169c0bd8220a8eb155c4a9547381f248d2a35c019001a0622170c41b03e20b82984c6d52611511606784ef204550b626b85770a0619ea8f8c4251bc1462620a8aa69fef106c734414983ea0524117471d970e1c74202829917de259469b8aa7231207c45b0841b23e23fdc5798b6117520cc459a824307ea0a74a354a91930a02145484ff781960c6c1058ff707ae0b4c16c804b23551c765c3809b0e3a511469b945f06360c54a168bef15e6293459a8b6117520fdc121829d066251ae32991f88e3b2e1ca228d3728be3a948b9809b07d6100c18a8bef149a2bcc59a8b6104860a742c286531b124d44a3587ab069621a438e5471a0d247d485184bea8df090c76c546d8486465e14e9196a88b0a644b2483f87fe1da47d18cdb107e02aca22546b87ee161432987cd23f221841aa871c9a6f168c2108d3685c33e743e087cd04360b841c353af8b0a4ebc7e5439b835a09c41cd52fda14645e410549d593aa4bf27d0c3f31f41008e47d80230ba14fbe1bd8e56829305241f44a9f803e4fba4eaca9f13a94f1e9e38acb158a0e84569438f81a205b41054149871e05226acc6d102ba3562361c0410121007e00f80190215008e3f88023021505260a486c3068545fe1fb917ea8d3090c569517f8b0645faa30c27525a201dc0f1545f83de07c44f4545984863612a14c59102da51629e5c3f3074247247e09056a3ef1b7c8ce515d835e01a40f54ddf87aa457265ac03d03c50d260f794290692081214ccddf154e32d45e3841515e6027c5c383ad07da10b43ec8f9d0fb63e8c0868299239229345f393cb02e247dc9a6c40b26994f2e6558aa7178e10544ee8e6928c22faa12fc19304bd32d69e58f9719694f2e04f8b8715e62cd4121945f27f632d65268ddf154e2fbc579809f170e4f2c59a840315e6027c5c3918722e62d845d480df074632d29e5c2432795377e6ef8f9715e651a45268299813e2e1c5e383ad07da2fbc1de87db0fbe1da47d1879d1f862f6c3158083053151a62108ddf257b100c2204ddf813e04346ef91f7865a2e1c5798b350486) (ReplayFast.packedGroup 6 0x95e12a8257001a16e413d487d8fc60ef2415c28f1859022e016808a8feb106496f43c1824e0f023bdc405272119e61fb923e8c9704049fc43718cf219d2168c02d1cd9085e0f88216830715f416840a788124c6c967837080f30fc47dd4047814e13d4023831f019e04e2023c0470d3a19dc34a8079014e13d43908139026e02ac4dd8f03030646346bc418395ae2aec4fd8cdb1faa406a023c047014e060c08f86af0d5201e427a8c41097e163483490a51af1060e05384f50262033405384f5008e0c6435786a9064201e426a90292792510425d8fe520d235e481493c90dbe0dbc4f681510c961dec29a882b0fb61da40c1477b959e153c5684659939a153c4ec464ba03a43cc86e4535882610445a141839f2227ea023c0a709ea04e406680a709ea04dc07a81390fea01e402386a10cb2197c25b84b9030621f47818d7883071b7c81085350a3d011e22986b50c761c0431c80470ef611fc644825925f24e2c980836f07a6192c60185d1004a060a3fac0a709ea04e42d887f50d4212dc268856d0b3e373c10c92e08feb029c27a813909aa03d407d80f900f21ad431d86ff0e024094023825913da0dbc80e9003103a1fd2571c36b10f714741b4487387fa1c6213cc3fb040501e603c869d0d22029c27a827901ea03bc43d887308a244d2439c407099a480c439487b80f21a5413c869d13763c0c3998ffa8e6b05dc36f8d2324d621ea399c1770dbe4c4c9bd44558b2a296213cc0790d3a415203cc0a709ea1ccc35486af06320c7c03c80f501de047c0f6817302c609e422a84bf08a222dc013445583da058c0b9873480f3029c399831f06321abc35484f509aa510470384532052344c62084bb1fca032405e906903da07ac6be816300f211540134733814e1ccc27a80cf0cc6229e25f82d7288a20d2399c0a709ea2b8c35086390c761bfc3808fb701f203ec07a902b114e2edc39948a78c72029c07d80f5205618ec35084f50b3e4e2c93493ad079e0f441e9864b18061744009901904723a1c9e28eff114d1cce80f87330b62411496d4fb7a882381c09984bb1a26032480c4ae3814e13d435a905501f603d407781391f6e07b4064857d02c609e4781908526c62b8a842c0a701f6193439084f5210a167c9c5926909a211dc923889d114a227c1fe91a10e35421605380f501f21ccc8fd937b15c541568ed80a6976f0cdc5db901c8e6700440b98732a08b348c26847359afa1cd40f68d7d02e649827ddd0fb04053e6e0b190449e0336641408f009dff35a474684991d1139266ca8eff050a3c8a495c5950b262a8a493c7692325243e20a8e68915b466c66d83dd1f3522ae20a90548c47214c26a460981be4cea22ac8ad0a9222aa053c60908aa0c4c34e80a70d661354814845328821abc35484072792130425d8fe505922b8c36f902108c242141b58623121d11560538e490d2a1a6c33b867308aa3edc0f58df726163c0c49344558c12392434a84070d22133434d80a71bee24ac888890d1aee1b7c9c58cf708aa094494e492b880e133433b845320524f847818cf7125609449c5929c9c9313b430480a71c92101c35686a12536381c26684530c3218ec37f87011f754b2e2b784d6a5371ab434a84d4a47b20642d351098b3e14fa439c407099a4f8443d460989da4a6c34e8691247a18240f58fb7014e37dc43992cb2222442425d883525c3429457152cb88a643cc9f08706a537029c26a923d0c1207b40f58fb721e61c1c1b390a526b62b8a91ec0a70d2a135430c860903d601e483d52198ada1362405c07908fd1fc600b800d01b105ee0bd85a68c4f189c2e8477b847e243a304c0a70c121a4434a869b0cde1a746fb87f10dbe46348108d770b3e163491e880f0976118497784d318821dec82e47f19bee2432304c4ed0c121fc4810918d0dbe029c26a94411c0e188c291817f1fca11fc6bb801701b2353a3f8c6090dbe029c35686af0c7218ec37f86a109aa51047038edd25f64c044f6864b06121fc4405460989da182286dc9a10ab62c8a304c0a709aa18247f2885327922b8a304c67f0d5e1822495c92b0aa2240283dcfe508fd243e1ee833b26cd2436487890ca0eb401c29e487b880e133467b836d04a221ea571cae315b2152456d4ae38aaa153c5714ffb95c215545744e9f8dba3a7a7ddd2fb1d2d3a7e12885fc9d2f1744153936c9d2b16e423f4e3b845a0c8a6b9cbb519ff15545de49ed87aa0f2c1b54929a37248c4815487b86764a72432cff920e6214a415c43316be0fc44f6477b80420362375c5670975133611c8928814f029c34e869b0d2a2192238cfbb1cc90b1e297846e814f13b4053887b058e198c93d82a306261b7c89b911f19ee035431c86ff0472163491e936d19fe41ea163c87b0cc61bac05386df10f60b1c357858d188230cc16490830b3e348c26690a500e201cc3bd8d7708e23abc6b8882b1c7511c626f8e9708e10b1e43d80a70dbe1bac47d84070d6a326c67b86390c761bfc00e80750b62310461982c70ada4bec9b6487b89da029c36f918d270621ec35493f090f7029c36f887b231a4e0c9708c890b1a12f426084510d423edc8108d772536300c1ed93f690fb08ec43e4bb787964be243dc7210646029c36f86eb231a4e0c970858d097a130422886a111f63edc810929b1aed21d620090748dd7))))) (q (q (q (ReplayFast.packedGroup 6 0x24e2596c6f50a962bb249ac6ff0c76021c49a8bbb153715542d48bc4926b1bfc37e863b0bda021c2f78935075a1254241849d126e24e637f86fd1ed124de6d38f5f1dbe3d741ac806f1c5600fc2778094926b24d45dd83ad1eb124d63688f570a960eb41d18bc10dea2e322ddc3cb079a43cc429839487772cb424e88571db60a0478443b59b3e14446d2420782a21492043c3bb0bda17a431d85ef0dfa1bfc0438937076a081c2dd86ff0c76021c49a89368b771bfc37e85ef0c7617a42f683bb010e24dc1da82070b7641ec3688b768b771bfc37e85ef0c760eec043893720f62ddc2d485bb0a922f547b486f507462e5a1dac3b51c96144449a89391df60a2c7b449399b0a369413f8d8f200e35840ea81eb139524d62aa8938876b49a428791e7126a2a6c5ec8b330ab20ed40f5907b21e62e1459694589537155451c907b287a2dda49bc087077617b42f4863b0bde1bf437f893715362fa4095809a9c974a646d74a9b97d22a6c5ee4e1b89b64f8a54dca9b03d643cc596904515592cb624e84911eaa0a2c7704aad955a361413f8da6955b4ee46d78853090636da54dd045155a2abc4eb854f15352ab64e58bd50aa22a6e82a85ba926f021c2f685e90c761bfc49b8207127316a42dd49378bda17a437f8937040f476c1034937810e0eec2f4863b0bde1bf437f907b126e107c8f5893916fa2a6c1878e60953729044ae8b290882090c05a8de2927302642f685e90dfa2a6c2018938926f01f431d86ff161a24dc5568a9a961b4e44556c09b08060c9a54dc0990bda16f437e86170dfe14940ba81e11de62ab48d185010aca147a49bcbcf16aa257454d84df0836037c2ca9014920746747c4471da8d648322ddc29912c511063f88e4a876b27444ed85551395081e25f81270135021e37f809b0dfe17bc2f483bb010e46446e08e1b1e3d021e22086ff0bde17a430b86fd0ba616f431d85ed0776240c329871d040e398418781cd08562c342dd926b076a3b7c6d3803b22920a043f780871e210ed649b87ed22920a2c90987eb1b8a0dd43e58355076924de6c28efb24fe00bc14287ef1da6021e3a5902b00a6021a2ddc6ff0c2e1bf42e985bd0bde18ec2f485ed0776240c329871d040e3984586844908820c3c201864f20f6386c49b87ed1da63bec28885bb08b2117c82180291de516ee11981cd08561f9c3f587cb165a1b341d185bb10452cb649f826107691fb601d827f23423c843c3c7870a221fb422f493788923b7c7b48f11046200ec288845f0fce1fbc39c824d0d9a208c13385bb84ca45cc4a044418dfe185c2de85bb0c761bf42e985ef0bd217b41dd89030ca61c741038e610b520c3c2018299126e13749359267165a11028d0c24d04fe0d547904ec9a0863c5c13f8f5c965b100c1eb841d05b619f437c80d5251e167c58dd35709b124de37f86170dfa174c2de85ef0c7617a42f683bb1206194c38e82071cc2073449b8b0d0eae144476447578eae1572586c3bb0bda17bc37f8ee91eb209fc1458f131c3636ba49bc2990a920a642c984e317a20a642be85a710321da4292927902a2354c51d42078ca6081c5918653161a153c2aa893724c22cac49cc58d0a4a49e40ba84c30fe2025249bc937208a24e2586c29912751c768d08935013641ec095871d01360c5458684dd24d6476c9334b0d961a2c6c2a48b1c825716349f1812b09852c3657c86f5272e4cf458649038ca6240c8d08935165a2c7c4cc85510aae2c748228b1a965b2cb44cf854f0aaa2674822899a9aef163428f4b2d8ab615642a98b27208a2cb249ac4f90c69240e32980991aee24d49308aaf1205498632980831b5e36146d38dc520b300ec288835524c124d604c86531332416449a4d778132194c730929b0b524b6c6bb9059139935de48690451aed4b6e14c8956a5370c3c04c926ba4d6127494ccee905163d6282cc07f1b5e36146d38dc50076144422c83b120b149ae6d78d851b4e120c13f8db720523642934c31b1cc1499e7368f731f0e48fc01d851124c3416422f523f9cda3e1c1aa8f5ea40701b48154f1f9eca3bdc13f8f1ea3b704b404d51919dee0a2c7b2518fa1de214a70dc61700da09ec37a912d0bda17a486f884b0782386c2614ff1a4ce391a1ddc6ff0b520eea44bc019112d081e31a84f90b1242c4193905520f6462c20f8aad23d6130c3f88207250207b2730c403231d2ac60e68099155f2abc0ee849d1eb12abe6d78da7090607546db90f31ac52ab68b986f887771bfc37e85ef0c7617a42f6842b1cc20eec32991db155a143c7fd4aad88560eec32991db155a15f455780ab01ae3fec2c685250a3e054428093e309b62bbc2a7859313e6169c1ff8ff104092abe261858d1ff52ab65568aaf0a9e16348c88ab0a3b70a64559892d2343033c18d82d69cc31bf431d85ed15be39845784feb9fd6117a730c5550a9e2b9c8228aec87773e247b28ef71eee0d5401d91670906452c7c0878521e61f2c73081d5077546762888f76a10b264c57385530b0e147c2808aeca0f727b490550558b0e147c2b685aca08b16348c850439dde120c77444c5879e0f2c26484c525320c3437a8852a03f0fb432990429f77354c867821e9f6f46548678e689dff0cdc8ce4dcf87e6194c8de8b5e985b51c41218e6c976f0fdc1004ad180e64092567d07b09a9) (ReplayFast.packedGroup 6 0x21c80c858d0c2e18f437f8f470d4a1302118c0870c2e13b431e4217859241a20a1c1d30a621572095c2c925d503a637f8ea4810f1bfc2f680a10286021c7ae84831eb1021e0a1812b005a03a405080870bda18ec2f785d30dfa185c37f9043046205f4096832b065a2ac416f82ad042e120c01d8bf30f0e3e0a10bcf6f1ef60d54123877f0f0a3ec43e59165076e085c7894231892a12247b7417d9ee6120c7bf4143805a03a4050817d0bda17a42f786fd0c2e1bfc879912d02861bd49d48231092a39b401d82452666397c7c381d522d1091605086ff0bd217b40be80e921e6050c016912d0dea185c9d48231092a3d7a118ce5b1e2608c41bd8f5884633dcc26e86351595085e1ba93a8828704ac01680870c7604b41958245065904ae07485ed0bd217bc37e86ff02861f243c082171eca3bdc7bb812b1f11085e01686ff0dfa174c2f785ed014203a40a187c90f0208c479c8495042d08c68218f39090600ec7ae914b1f05050e0a180e9014217b42f785d30dfa1bfc8218ead090600ec7ae8f830f0e452a10bced9007609241258de5251e48fa0a1c617005a44b437a93a921e603a42f786fd0dfe3c1c72b8f311db23d4c0ea837b06aa0eda095c03b229500b607480a102fa17b42f485ef0ba61bf437f802d1b8212747bb402d8256124424e8f5903ba3dbc7bd8ee921e600b472d916906ea0dec42b8f128257194c6c28dc51b5e14445f9803b1fd503a605085ed0bde185c37f80e90256392c24e8483155a361437a827f277236dc03d827a825703a40be85ed0bde174c37e86170dfe050c329812b1ef63ba45ec827f1e723c4c86f83c11096401c9d48e191bd23de472d86f500b600cc896824d1ede1dfc298860b209e11d2095c17d0286194c07480a10bda17bc2e986fd0c2e1bfc24a848324ce085c37a93a91d921fb476990f3251e1324263812b1bc6383472680611df200d41bd82e50c1a117c7eb826e842f120c2e9912d165a41647c14143814217b42f485ef0c2e1bfc7bb8f1f090601b413d8f810dea44b2074c0a10bda1bfc7ac849d1b4e028437f86fd0bd217b47ac8483092a11240be85ef0ba60eec7af8f5d1dbe3d947b484c921e644b494782310076193c32987130e22385c72c84c70dea379c22f805b013a3d9c42b87e70e523c443a984a90286050417280e90e56085a133ce671cfa0a046b54245854617a42f7928f098e131416d414980760932095cee90a223bea050c17d010e17b42f485ef0ba61bf437f83b5176a02840958abf12060e9c5b2412b81421bfc2f785e90bda021c0be8bb502562b241d08f591eca3b7c32987e8825702840be86ff0c2e1bf42f785e90bda021c5da85d3075a3cc47ac8f691eca3b7c22486cd0c9e08c48a487e7209e208c0a48f1104ce04ac295855282934b9c42b92131c2e3d7417a90d71ecd04ae14086131b4e44b47ae40a182fa1bfc37e85ef0c7617a42f68087076a2ed42e085bf0ba60284212824515c20eb47988f691eca343476f83bb0ca60d645e88b231c561634261812b0a3e011416182cd065615b40a380fd0291091655f890307664f4c4d340a182fa1bfc37e85ef0bd217b404383b516f20dd437f86fd0bde17b40438bb507e62b842a988e711c62a541d681f1082a165c1de8f591ed23b7c3ec87db048a0d3c7ce91490f46087c11087e70142066c3fd49938b021b449f543b5976a0d142e983b512062b841d989cc92073d647b28edf0ca600ec92643b586de0544910937b076a1044481893987e64d2a49ad3191f21240e4f98a35074e0eea1dac5a9076a2f442a4855397321bd45eb43b5972a2f3419b890326ba194c58f417d8c762f7437f85ed1d5a05f42f786fd126a4c041b786ff0bda17042df83b50aa6120c24e8511127236d46c18aad04fe1bd442b8d8e927324e4036806f1e2a09fc7764939807e02546ec8937817a471a2ddc7691aa5154e1da86ff0c7615542a58af115da16248c543b5926a17b431d85ef0dfa1254241849d076a2b9c9bd8936876b17bc31d8087126a05f41da83a70b762e7c9bd85528b771bfc37e85ef126a0dbc37a833706d616ec2f685ef1efe3b246db806d007e358479f4553959a0ecc4db43b595aa2eec9bd89c307562e3437a8553178105f649a86ff0bde18ec2f680871eb205f41da8a9b17764dec885893882fb1bfc37e85ed0c76021c5d9817d179e0eee9d08f68876b24d437e85ef06de1bfc31d85ed02fa0ed40b98f59092a120c24e8f5f1eba369c2778ef2876b264c1da89d11eb22abc01f8938876b152c2ac89d70dea0eec1da803f12723d624c9cae70ab2264a49bc993210a156c578417d8bda24d488586fd0bde0dbc0be937b0dfe18ec7ac83f306de054449c8a39126e50047ea8d52926f24dc5cb86f517a924e6241849d1eba2f4c6d3493797ba154c4ef49358c762e2431d8bdd0dfe1bf431d85e90bda021c49a8939126e2e145e24d61825a02525c2c6ff0bde17b45ec8b850dfe18ec04383a306aa2e3437a8b2c97b33d641aa8ee8978b2f641d18b8d0dea2f042a7905517892f667ab8483093a16349f18f5b1b4a4a3c261493792721bfc37e83ad1ed21bfc2f485ef0bda24e41d68f591c3624da5c2c495126f120c24e8936965b17b42f78ee9208612748968d84927318ec57a49358c76021c49a8ad515ce1b445968acd0742)) (q (ReplayFast.packedGroup 6 0x48c2428c930f6a41a209dc02b00d215bc00e80090e1e1c3411c8449045e34942f7813b0ba108be015806b001231cc0368cd700d2311404681cd068a15bc1ed83e10d4633ec117828706f60e544928a5101be40e2224c48f0247048c64e802b00d200242b785ef2509048e01580690ade00240918c9d0277185426c412380560074387870d047217442f78cec8057010400483e507a6025409184510b7e171c12c802b250204b416c86ef24a634942418d148247010404a83e502761f1c9408123015104ee0208097039a025400483e507a60f6c1f085730472009c09d87510f8e4a0409186d3068a37640a781a306c64bcc16c9461095a1f2466b8c31188a343c62c823300ba1124289885c8f93120c67347c78082025c00485690ae600ac3df8d1310691d462b48750805700ac24a84831a4100ae68784891a2100262b480090f92371c0158751a51a1d160968127098100ae00487c91b8e13bc01546d387ca0f4c12a825b0bea0b62015c8e3094233aa004c9010f16114c38783e70ade15a411c84a71a2a17ec3df862720ba337469e86d30e8a085c69a80090bba00ac69d46d38f1633b210bc5690e8a085c2604009894e1e2c4808d150d6e187c69c856f08a608e42b4870f07ce17ec82e8d3d0c4e33742ff9069055a20d43df84ad095e34d461a863f0056002469d402b868a454462e8d0103b21f1a004c02b0466143c1a286b90da6002468080810f8d0026426884f10461d4400480b69207345c3558ce68f9324043c58c19181e1efc41a87c90bae1b7c60f47c98f1630643f68901181e1adc30f8c1d047217ec3138c050bfe41a43c58c1907ca0f4c25684af136e0b6441c87c9105e240c31749b78d6e187c60e9069055a1e2c60c83e507a612b425782d918361f248704903850e302a480c49b11c732743c5c2390bde1e2a313c70f0e1a114c31348098a5e41423fdc70d0c4a0e4c37c47ed894230523dac4ad05b11e2e387870d08a61ed2355c6ab0f151fa638783e70ade15a468e8d0f08a641723c5c70f0f151f26387867f0d02306c3c5c2cb274d1e1e2ea924e8eff0e146374753891e33ea39ac49b09423442395c4a119311c4e378853c8e23123c64a46ef891e126c68746b78e1e1c3411c84510bf6174222cc51108b11a8e302860719ad1a5e68184ad19f919d62ec85d71a35193e39091e48c6b1014105460b8a22178c36945398c2a1a5431e45298d0618fc15a8656898b0f74a0f44438806110618e844285a3138c06f82d0877710542ca8444876b0ff4329818285a316542be9476859b16540c140a18142185c31e42c38fb609be3b48fa303163ee2126c27f17fd091629285010462147c2b291a2846301ac01f8528806708c41618db68053021c30b86ff0c7a00cc00a800d002600a40218245231e40ac13d826f253e1a8c34b8674848b1bfc07480330052013402186fd009e012430b817d059a4a4c1228d9d09223cfa122c0870c2e18f437f80e9048a43cc264824d03d213d470a8900859b09141b7826f21e607a44c6923f094637141aa8d8484df09bc24884a31efd09be6dd84891b6d09160ee81db1ab505f69dc828504fe3612014c0330026005404386170c7a1bfc014826f02fa44b43768539253a3a5c26b85d1048a0484352809906e2003c8dd8322848b3d1c24a8f3882fb05f47bf84951edd00a604386170c7a1bfc3588029231e0b42014c033048a021c30b863d0d62010401486ff059a0b4679f84831e710b3604386170c7a1ac407486fd0dfe43cc27a8099039a3d4c7838ed91cae0dec1664245810e185c31e86b10dfe0b42019c0870c2e18f437f8033048a09bc35882d1849a127479c42c3893a3dba126c0870c2e18f4358824c84df09bc6d784951b7509be251849d1ee5091637f861701d200cc122826f0946077416180870c2e18f437f84ed1e8d0b0e04390190b1a185c31e80e90dfa1bfc94986a51efe34cc7c384c121e6302410b93331e320b44736828522d109be04390190b1a185c31e80e90dfa1bfc6e28c251b6e30248798d911ac60754030837b049a4a4c94586990982370c10b860d1b0a0d5413f83b70f164402126c6ff1b3909161188489092236ec9498d9c8463120c2488dae80671bfc019823109063ab20bec46b091205f2118c033010e185c37f82311ede12540be90b71e7d08c677980870c2e18f427a80330dfe3ab424a8ebc8067021c30b863d0dfe40642c68231048a00cc27d84c10d4a0932019c0872032185c31e80e90dfa1bfc7798e471dca026478b8f831bd601ac0e68e5d06f60b0c8b6826f00660b3613f916885871bfc2c686170cc63cfc94984c0848b08c404390190c2e18f437f84af096e0914137916d283a085c06786b701324d5c39a42458462091425b80e90dfa1bfc16182ad019e3bcc7238ee501323c5c7c18f8100d607342ee83551cba091c1bd8808858708c4257808720321bf41618ef301324d5c22090bf214d0b0e12280e90dfe049c05e809b1d6a021c80c858d08a21bf4037912d012e1bd47d48ffd0e66228c45283a11141093679f8cf319ea3032122c4af010e114430b863d01d21bfc1268127019e09148b6826f04fe3c1a137cccd19963034777424d9de6391c78b827f1dde085c79f42318dfe08c424484af1d79091611d806d2752387c37791710ce21ada118c4890462) (ReplayFast.packedGroup 6 0x1444289933688bf145c22f44598c8a191c184444b958227bc0ab898c85bb10148f2425587fa194c2be871a8433086471c85331d650866298852f1c79085e10b8eb7091e3aba10bc4a109123ac20a1c5870b5504ae747828d1d0d01667a0828d1e4d00d624090d3229100262f68812800b00d464c80050f7e00242fd804f269100260028835000a1efc1e983e106da05dc35b906900120f9425684af05b2112402c812b028640840029069095a0f941e984af05b2112400487fd184a1acc00286b70c4a18740048c0504323074143868115bd050e1e983e106da05dc224812b1816340c810870b0c3a18943598d0719a61a041448ade80b300143df83d307c20db40bb9069095a0f9425782d90892143c35b85ff00121e2c30a86170c3601646058cfb1a06341c6858cd3089618fc86a82330fe634242ee86b9104901661f083db0c2e186c1cb814300b22b820a1c56f0ae614f46028c2318260df42978b9280b3186c30b8255050a016467081dd0c1d04ae1e983e106da05dc6808c1903ba263c427902082470ffc3cf927480d3333c1438ce4806b001426d82171915001600284db024500be17992ca800b001464c81430c9a00bc09580691a4a00d460c40698bde1e2c609916d027601a416e8d28825700bc64c800502563494002800904aa4a1c674425599f60f6c1f086170c3634b43e38cd682571e2c64e802f805e04ac64c422f80d6441a095c005192a131c651402f993218a40048485005e384c570402f99320954242860102861a0422c85451fea04ac0a185d5000a002411c85d9052218c44168fb1005e346c2fc86270fd208bc66a402f801200bc30845d999f234243f2915118a904ae64c814304aa1a04300848508b215147fa863f001204ac93f8cf88257175414886c90ae615a428f8ff502561acc45a86ca8a8b1804340863f0baa002441788430c624994148854519a511660a185d50012380c60781430baa00247fa819117e2419c2fc8459183d15168729028890b001401a8ce9025a0b7602086690ade2c6a01ac035191509560028c948287121464541298a8a3f8c81d4035825a371a015c3e507b61dcc814400780be43fa002c123001200143518605000e4544649903b20ca20b48278063189200ac632900720e2313a015c6051011001e3518605000a002438685690ae608e428f8675000e346c319882d1062413c3e5806318e200ac28a8c570252303c3e490d524b60d1468e852b0a9a33e442683b70b7241da015c5730ad2147c0048ad8800f1a8c002845d0ae615a428f86050012001c2888513183e318c094903b18f620b48278062800f1a8c00280090c0a001c3ca40058056002400280351a2a306402c814322a24f3462e878903b2144c0f4860f1a0234f4142900719b9050e01580351a2a001460c802f001234ec288927f0fce1fac3f7904f20161d2c86a81431a7a31d48038cdd24aa340201ac605000a002401a8c0f05123354673869f0d56346468b8c11105a413c86a80631a3a401c6384035806a181401580051c26302c35582890ea2334c12a8d09184219fc34087b51a0d09562b48254806b18140158005001215a414882871c263014355803504ab17e483384c2806b303c60f85110fee2fe48038706800b00ac004804104aa17e48a88259193a0b742ec800518aa0a1c6278c510d56212c1648c5f18c2309c60880351cd50b76004802b193a181467c8903050e3354673884b1a323044416904f00c631c480388091a390016004802b04aa327430287e50fce413c00282dd0df6343216ec8091a150016004802b0082095489e8345193a1f943f3904f0fd61d7c0ed90c7000a43fa12ac02b04aa3272094c06b00820f4c2b481e10d8640d4094821084ab0b7400486050c5a018c63d80411a120a1c66f8cf1200e1aac096884b1a7e3f3412a8d408c5b00243fc88331a120a1c66f8cf10d56212c69f8c111a810b7616e846b990a0a1c64742dd8ae615a428f867505ba00ac38342558cea010400483d307c2304434090d70c7e20bc41c846b03c20db412a82ad0cad11ae1ed83e1073230e417992d085bb18140048625200e11ac0318c6d10960b7463c90d7187111ae2b9846b0ade401c29f860500121fe4419862d1152238c48185111161238e302868111c6144468c884b19cd238e3fb8c8e9153401c4548c6d0d02212c63c48b18a622f8a454cc6d0d5631da3fbc1d50fed1b2e45886cb15cd1a7e34f87b4909f18941428cdc909b413c387870d11521744312907119a91f2656c86d1157d1f1e1cb828520911ed638782f52711086610c8c1a8f1f39ac3c747519a060a4460d46d38d023282351c02b193912163558ca0889304b404c422f850a4342095cd1f2196351a015c02b025601f4004822f224e37b4570422f8d5a33d2015c02b0d56322a10cc6ab180d00ae10c802b183508662f7846b0ade45b409d80691b421362034c3e507a601a2015cc0f0bbe00ac10c8c230dfe309210ccc1f181e11ac004856f0ad215cc372851f0a7a14442978bca8057303c004915117ea1bf46058c230a5e3f9a004c02b001232542488bfc827718548af412b824615a4355812b0985048e2b484bd043212ea015c009008200aca0e87bf08921bbc6924069825204b416c402b805601a42b7800909a600241f283d302760264094812d192a))) (q (q (ReplayFast.packedGroup 6 0x8c42b9856904d6148400283e107a60da438686e30be2093401e84c2849b0f4c2b4806b0ade0f6c126426b80d60f4c2b783db0ad2010c126c095087a46d439341c3801232b4126860b0bb61dfc0e182310df609ac6708cd3189e180c81e81db0f024324417842b0c661c9c275873884d7323c0e182310c161dfc62586070bb640f40ed835320ca1e143c087cb105e0edc8b1837d0942123c37d8d2d1a62347425684c71d861e1c6a141c3990a182c3bf8c8f18ce176c0ea837b00c222540e1826d0f1a1e4425087810f9640f41dc842b0e4e324c28e84eb18b5093600480050ade15a42b985d7049a32dc65882870c0e09ac5e6823118d20dec0308895038609b47d88cbb0942123c4168e6d197a18bc26384ad198a1a04661426b800a32dc658828704d631a40ea837b0ec509ae0028cc707c20f4c1b586290ade15a42b982310a46313428a8b71091e1c1c8798cbc849b0024314824d04622f3438390f30012093400283e107a60dac5bc800507c20f4c1b583e50ad215cc37784a1091e010c6908d2b215e12b40f08d270a463164257851518620b6c84a424d80120934647826b0efe175c34bcc851b02319a135c06f0efe15bc1ed873509b604b4263822b09362b0c6698d0719f231bc34b860700c21e1c417882d0f023ec4124826b185e0b7c172908318852b0e3bf8c8518ce181c0ea837b227e1e447d887cb105a0edc5f98355095a35043c38d3e8e6b01bc38785690e6a010c561861f0cfa2d9484484c1024e02525b2c31101292b0e39a80430c521c1c1ce8b8d1fc91f262508d2e849b0934004477f851a0a0c669424d8e2232546478c85049a319a004ccad193a1c0400485e58c162f6464742199a560d5467d4009993a322c65686af0bca1c0437f87c9000a0f841e9836b0ade15a42b98bff0bda010c8aa90190a7a148c118877f0012130410c81270b574d5c07340098086002400283e507a60f6c09684af26ae0b6c94142198ade0f6c2b9853d07c20e5c2b485ab04311dfe2b783db0ad21abc38085730bda010c80c852304621bfc8aa853d07c21f241cb800507a60dac3878b93095a16ac393831b26ae039c10ccb650efe08645614b6596d22d942a78b668eff3024669877f1a15302613f8ce106fe31aa5ffc3e1193a32b464586af0bca1bfc38087c9000a0f4c1b585690ae6147c5bf884f87c20f6c1cb800507a60dac4278c090a22342466f8bff1a8930261f083db072e33e466a8bff1a391f262b4861b07824a4431e85ed0985179664e8cad19161abc00283d30ad20f842b987c918163004016870118460dac60f8355180e186c948863d183617b428f8c0f0a221792603cc23000a300460583db07c230141cb8bff84fe49423e4cc9d191632b40028c7f0d5e1f242f691550c7a186c5ff8ae105160a046694bff892232523e4c7c90516323a3e4c701000a0f841e9836b0f9232941aa8ac697e733e41aa8d1a8f9315cc2b4851f1a121f2467c849d18152f661aa8ca4979b00145e68cb7198e0d5c6264bcda0c20d541ac8c54978b00146598c2b056a33ba5cbca3b16f250f45e84a8da87a2a325cac61b27512e4e350866690970014664835318c900be425802e971b04849ab4b85849212bc5f845d7800a176c2eb8cc68fdb129c3f64b7d80da16e4815402f805e40a2428cced19d6122c67447398942336235cc00507ca0f4c16984b70fdd1a4634894348c17001463f45e58d72179430588510c761ce45be865302912cb61ed83e10dca0e5c8244b1f828e3f4c1e58434963710541f8857f2632080a56cc3af0f3d2b562608caf09792b36271844495630f741e78368955f013c8349137218900b630b802d0c792ab612182ba9537005405e90f494a3005406290b2937b02e40c0454d937a15324f7c0150bea49624dbc011215115365dc8bbf0a9a27024c7cb2b0aae26824c6c3ed2395249607b923692070a8c188830892030fb41d7843088a7168422948e9883a4512221c4210885238e06582d2916b2a94140828f1e3922c604a93c482fb05f475248a981f60c1a431c4052399213e0028cbb0a22331a3f7c3e50fdd129624584a51b5121367808e6c9087048407348398e420b72418c4011c81114e07b8452904b1da413c4813882a2d7a404c41308651ff63b4930c8fdf001416a47eba44a3dd23f4c40524011f96202843c8f8f0e841f69447256d1e7e4878f9f24911e562bf83f107751e2e2be83f30775124e2498daa8f13106c7db47738dbe4aca3a8c2431da91d2e06686d88d9713bc09c46c38b22033410946b78b22486a356c3f90f3e4722355cfc12391144e75685131c4d099e9e282668d4720647d191c88ceb0eb41de44518b121142323c30f1fd118fe21091528c5b0f5c21e45ad8642217a2c5c58b0b59171e2b284348b7f27b480e417b8b2a10640bd4453884e3eaa228c4eb207d00762cd8576802b23a4229801d002a114431f85bf0b8e3a9c7548eab092635b404a812d1d11171e474848311d2114c31f8eaf0b7e3ac424f8d6f08a6007400a8095025a3a2a2dfc5c70b7e114c3238eaf0c5a3ad2323c4830b8e16fc2288ead0c5a3aa231fc8e908a6114424a84891d4d18c624f91308c5b1ab431e45458a8a354a308c235046e1e8a168c41b05a1183e200864e8bb30c548a745d5866e466a2a2c86324e9145e9519274890b) (ReplayFast.packedGroup 6 0x10ca35fc2a30d7d1b4e151890306221afe1818fd913de0b4a34fc7691f4650aa2ddc1510b751a5e291925d0a3d19ee7ce8f8e8ce30fb42c2943a8cb71da47d18d531f9e1c621bfc37f06f63c121bece5506fa393a322c29910ed0b3e16786668c671bd40d885428c4f029402280148c4b3eac2e1c3cb042104a62e183370b8a16e40944605a0d244cc25f460386de41a435f4335a5ca489a150c6450c3e00aa0cfc14106f20cd43b0819e814707c47ce87d10f9a088405186410f6e0a822ffc4bf04ba39b22fbc3f3284917ce6a9885d19b51796275907c8baf336c93a80ab0ba3193466845b3834606b454d4015802a3eb2053c015014d15ce00a8ed08abb005474b451b802a4b3a274c015290911be00a948088d7005497a445d802a376222dc01526350f8600a942c8783005498441b9802a06e21dcc01527810ede00a9120873b00549ce42c7802a19ea147c015253909f600a8e3284db00549bc426b802a43f2126c015212103f600a80fc8433005470541c3802a4c0a0ddc0152701064600a884882d3005432d4129802a4aa2063c0150ce1024e00a929e811700540dd4073802a3ff2036c015248d01a600a816880c70054063405f802a46b201dc01520f100be00a906a805700542e84027802a009a003c48b09d2001a004c06f08fe300c2344001800200bc0158069001218a4656803b0e0e463c1e9856f07b6017c4dd84d30d3e384c036806280bf15bc26c80731aaa0bcc07d8ee51c2500ee00a823b0c52001438783e50e1a0f4c2b783db07c217dc28e862720d617441b485ff0dc6143c01d807709b2134425684af05b6017c70980638086093404a405f8d66450a01dc0050ade15a42b9803b051a32f43fb8c68807733ec637906318a9000601780690476000431385f7000a0f841e9836b00562afc11d86270bee1792000c015005e00ac034823b001218a4002870f0e1a15bc2b48573000232f4302803b01160d1404986250ba220442e98bcd21320134416904f00c6496c2398c691802014c02f827d072605140f08c3f01fa400a049c573000a15bc2b48cbd007632dc38687070bee14743718c4d0a1e076c28d855c811701a40008573000a15bc2b48cbd00760024017802b0c520f4c1f0808b0dca14f45b9887b0e0d022e00a8069000215cc002856f0ad232f401d8009005608ec387870d199218942e885d308dd00ee002852b0a5e14c466487fb18d10006017802b000a0f4c1f080010a3a0da455f80150012176c034802b0e1a1c3c11d802f000217dc2e8851d0c4a00ec1638cfb06a6316201dc84b1a15000600a800900d200bc11d86290e1e1c3400085f30ba2189438340018012176c034802b0c5200ec6818d271a7e181484c8355105e20b43c0904f0e0e092c031800118ee11cc29587fa807700141f083d306d600242ed8069005e00ac01d8219179a181484c804d105e20b44198781209e1d241248063191e005411d8355011630dc63d8c1f00ee05140f08027137a024a01dc00507c20f4c1b5802b157d00be0158069001232b4017860b0bb600ec67c8d0f051a181484c882f105a20cc3c0904f0e9240f4031808b18ae31c41188c0e8077323c2ed828d22ce00ec0e1845d1a56064409441c38bb6304c84c882f03233fd48a4403b80763252094c82f24ae1bec696403b851a443c2ed8605213220bc4168ff5209e018c01d81290782314201dc03b18cd04a60c88c26807705140f0803f182d00be30580690476189c0158009195a00bc0e1812904d619fc3da8c93051a00ec8b385d304da17c46a086010f1d09b63698ca284d708ec31381c302520a342e985b3105e3fd4649803b08b504a62e98cf9181600ec147812904da1a74135426d807604a42e987b504d7341c3008e72825319fc3da8d070c021a040948d030be23422017cce5005600241468ae0805701a4004802b0dde129c24d8c0f0386339a015c00900d200ac00284a7091e12840178cbf1826348414684ad1a4e09ac69486010f0e20bc3c0824918620f04674426b8d3e33a2017c4a1094e09b413587ed005e33aa135c4c704d63072136c23b0c4e17cc253826d183609ac3e4426d8c021284253802b000a09b43f68c01051a1e1c4178781170909b60e1826b19d500ae3a9839d0942070c0158cfc84d7070c015424d89ea09aa0e1c853005e215c224812d03623fc2034c009000a0f941e983e108d601a40e187ed04da0e7412684a71802307c24d8c0f0a3a12b4257836917ea306c5f882db06a60ad4555439d894e302a136c4a71809093600283e107a61b241b5846b07b6129c6008355091e301c60990f3072a2fe41bd8abc838700240348c8f000a11ac5fe8c8518fe07744158b2d0bb6325465390f30d2d01a60348cad19161acc004872b195a002464580690d661aa42b4824d0462070c25d424d98ce321464788291941070e02185690982049c873809880d3002465681c300d209b4570804307b6093403483d30ade15a42b983b7073a14fc037809504d610f481f8726873b0e7438843b78c521c1c2b9856f0a82010c35c86290e1e15a41f0851d27fa053c1db8ab5178a12bc42843b780de11fc04a85c909de2a6c260426d8012070c0348ae10936339a135c43d09e61c9a126c00500d20f4c2b483e10ae608c41b4826b0a4209345e68abf15821bbc879884e849b)) (q (ReplayFast.packedGroup 6 0x1dc43ed886d086249d41a5852d01451e363df84be80b30164736402f86221e34387842312060a8c181870d0cca00ba369c423079a0cf419f80630da50646203819090071bd4a0a47f987e64c523f7c3f10fb21f6c7ce87691f1e0744100438987da0e223c9c3ed15b118c6200939088bf07d47e240398072117a24bc4970c6113161ea84c48c1b26ec3064225863e0892388c5a10e21179e20e901c8293179c0a441c387ae070a3c8c5ef28311e361e987ee8dd3197495c46e5800a3002363c00519991af61fa944887870ad48ad434987f60d22173c3c305cd0e261d083888d030fdc7e1439d88460e72322c41310cd183631089288abb0a3c2ae45b5859648b21dfc3bf284d11ce1fe935083870f940e1438589de300c6f781f903ee11e454d802708c6412a1bdc4ef1fc90b9619f86c685c7137c2718ade859f167ca0342478546512a112c0cf26ed072e06782d68113102c471405784763a1411c8e7905ca3a646ff831f0242047c0928d7b1bb63af414080570112227476082b50d4a3b120a0c41308560b7c33f81410396378411e8cad195608fc1f48e99047239e421585c90b82173c194857308161144467888d105e19120e5c67f195632b42e685c9047a08fc0a083e9039619f476341cb84763a142e685c10036008433f82e51d3237fc08581251d7a1a0c1678ec48283236c11d8e85170a01941728dff05c60b7c654840f07e62e3480d87d90fb63e743e68fa3028238fc10d8225113105061f98b8504763a1430682391cf201841c0814122021e343c887811006072c7658473068e1d0c2da86bb279e091a0e5c6bd0dd1019646d81cb17262e1411d8e850c1a08e473c82df08460e1476586e500ca38fc239837b11a911ce5c28669081e0f2c0748ec1260a1a1434092d702462232032c52b0a763ad403291650f261fe42398029091e3b02372c28304fe03a4760438584761b944de842311a9072e11d8e850b92006c01285cf1726109c21181cb0df238fc76583850a6623425c9c89f171b08e473c823b1d0a2e14207884b04fe3af474c8683064a048c7cb888c970b2e147638b85117a10e47494b85971a22f45c24b8d8b9a172483f4b859d3217342e4906e965b438c26948f187e210542ca879508660444988487b883e0c3c43d48bf87e224d245ec4510e4d220e11d823904cd20be1ff857d126a0d649f5482d847608f411f8c831d0a32148ab47c9917e153c45e47c3913a0ffc2be823d0472100c44f830f05a61334055864d198106f6446857f119e1f0c11d81bd1022220a0dec1bd111a233c22883f1105a220c3e48431075a22da3e4c899125620b42bf83f104721f643ed87e11f3a1da47d187d70f9208847c88fc30b4e063406d815109b620ba0decb2d037a220c2a888f096e70fc420a8b67858610ca596c23b047e3412561d47d1f9516ee2c283f1086616ec9f54ac1882a373a55ec76310e12aae11f82391fe516ee36487db0b760dba427c4f9109d1c7e0a893d0855f07bc3ec87db0f9a1da4157827889e31c7c27849ef87e64b2438c49bda64a3b2a415cf0727de3cc23dac7b51ba90d7641583c306b923ee198835c91ef165481848558afa4e1a3fbc3f121f64ed2392c5d70fb511c611d823d084e11c21bfc57d27d50d562e685c124bd07861aa8421083a1c941e5823f04720dac1b481e110aa08ec1be86fb013507860a886c9003600940e081e102de026c38093370fed0df647b837f06fa39421bfc38506fe3bf247bcf2f06fe39520f0c01b004a07840e0485586aa1c9420e88a3079608ec11f823906d6215482647258e4a026a458c5950c111c961aa84211132230c39288cf03e21c841aa841f083a103c1fe88d511fa231c1988255112b0a7482d472588a223da1aacc8b11860d5404d8721047208ec82685c90b8218f21aac3550136194c39088b286ab32241aa8fda88e303dc18143558efe1014200889d1142221c2e685c10472217c3338ea11ce211c41aa914c8b5f1c942d748898ca6230243dc23d047e100c43bcc8907d1217619582d690a308ec11c8d7c909f1624260484b8b92170411d82391cf23a141418ec1216e3a62414ce791d4a0d4e1a9882890931da47d19413281d20ce32988888baf1da47d185d6905f039c0f4482d882a22621cfc33123ad06f611d823f084a06f437a839e90571fb48e4482986aa4cda408c1b1100d1fee1fb943a8fef08ec11c8d7d110d1fb643687e312011f2e00980211cea03623e4c8991f1e23da3dbc7d90abe43e23c3c355265108be11788b6872b227c08688fb1f5e2242117c787021a08ec009823f047200843db80d903e616443bf87c9083a10144aa83951fb608bc9e28c8e8eff1dfc74347c9865a004c11d801b047222c411d82391e161abc75247b7847608e46e88dd304fe375a3c3c787116d1ed615a8e648f0f1e140868787118617342e0823b0472399c78582b51d421a94333478fa4ee4bba3c3c23b1cf608e4732801300360a0404a8d688f0b0434009801b047208ec458477f847608e4a3f8e7a8ec7227405a88868d7f108c151830903e6102c1f4833d067e1afc05f80d1004d1d7608d875d0b4d1d8604f89568ea70c249fb80fc83230cdc8ff870d000a1fbc0c8836a8e93105498a86088e7313bc260473581f22052395c42701ee089a388c509036a1502377c3f3237a) (q (ReplayFast.packedGroup 6 0x15e2048c52806b3dd43f58f85093e36ea00dc035067e0bf402b801b1149050606685910b4603e4312401b9166006c2e685c10282227c1888308867f00d417e8057003617342e0831b11660c2644e8667254d00d601a805711790c1627780cd273100d617e8057003617342e08315063610ec21c91e71166227444f8667006a221c32983fd053a1ce493a80ab21390bf602b801b0b9a170417e8883024e0c1418d843b0872199c01a8738860b015c45e82fd80ae17242e0863d047608e4140ce791d820a0c742405780360c644638281116e006c11d82391d0a39e402b82831d8e1a6476042818502006c27a869d0d5251043a286af10a222da140c281116d0bbe45a8aa51da60a2477a42818036048411d823902fa1abc6be42498b3213c206cc5a309ad02461f98fa680cb07cc2058fda806b15a42b58fda8047138c1da401b8046006c3908035116d008619887a28037008417780230476004c00d82391d0a39e4452817d10960a0c76086990d4a3bcc77285b109750086140857d05de008c11c83f31cf200841898f97111a019444f841327d620bc49a86c9119e0544555406585de00d611c8e7904763a14009801b02fa212c75e8ef31dca3ad401a8eac80430a041f9857d05de21e411783230042024420884330dde01943ed4091847239e411d80130036228c45d824302fa232c124809080cb193411d8e8507e608e4461806506ee3a92010c23b0026006c11c8021111a03646ed88f10ec602d4449817d0f92109c919809085030bbc140887905fa230404f88cd115e08e4a3142fd8502235c177802310f20c4c4628413013e23341f988af075a10b43ed8fa30ed208ec009801b047239e40be86ad0d0202444758fff11190bbe14080230476004c00d82390d5e0bbc45780951af90bde7ce88b085df008c35986a90d3a1abc33f823b04720bbc75b8eb91d7639fc73692ed0c0e176c335862e85df21e426f88e48503473c011c02311f901966548e7923063b12011c023117a0a04011887905de16a414c84e31d7a212c4528239195a32ac2e485c10b9e08fc446814100ca15cc41488ce85df3e5c140c32d0047008c20180130042101406c843b10f23a946ed87850ec5008e177802300023f6a011c02303ea2262011c2ef0b9a170401182df061e199c17b82811fb620b43058ca1191e194c13f889c850308e40f98c9f1066194c444882d18fa0a043e142f785de0bdc7ed872319550bde3918cac8047085417788790b9a17242e085cf00460bdc06f8c3b187a3f6a17bc23b047a08e417b88c50afa138c2ca85a7076a206440d88b91f461d6c44f826700fa047405582db0c9a49d47cb888a85ef17342e4867d225d0bbe2e785c10b9a10842e4841f0046107421c88790476235444c88c7116e037c1308e0e850309fc6464249881205bc3e591fc838315f4377404b8b3e012ca03417f8a0242e4877853e8097070418983190cee0bcc080810700960004009823902fe1ac435786a5012a300c63e8c8324fa2fec140824882ff004c11c8c0303e631f406c9289157a30a2025c24500961b540bf83c08097091402585cb02ff01b41b8404b8202041c43381c105ee0bbc1898317048a14042cf804b0dea42e40db8027263a01340bf851f081a15a42b583e9067e1c1c31d802a809707041168101020e0c4c122859f05fa42e4376802b060a17ec292804b0f6e45e2182d0b90a0243c40008087060a17f435483ea860b1464233926c85fb140417e90f084933b1c6ed8e791d8a092475e42fd80e6400a0e0c677048a167c1ec82fd01f6070217ec501060e0bf442b878323450bf637a842321720c2426283cf07c60f9418242458a02167c23b87128383041c08083d903820bf4039886f03ce07b429d8043048a1bec74c42fd838219dc280859f217214f4a0a878309920bf447143058556506c10c83c10c761c1a17ec3db07ca4bc20e0c001060a0bf42cf81c10dea42e41c685010a7a132423b842307b2236c42f85c30af221da2e1d41b10ee18ec015855d06e2103435085c28af3447c38390210be21b542ae840c860b14040e086f50b3e14f42118677060a26c41f28c02838319dc2cf88d103820f6c1f283048383167c468810701b60f642c3822d0a02240c26d84c90132514c38991a3031a07040fb85770af224a43a3863b06e200aa494cf0315e6087452c45878b0e46da481c6770b3e2344471c59f180626c426848db83e65142468c50110ae1c4c97343d98cee4fdc1ec83db180521be0398ecd004d219e2c780691f511ede0c7826a8f07215c83a439187220e341f446db827a016c39446d380b6027443745c78b8e08aa35fc33d2421051e01f8231004e051c2a045e18f2245b42f78239225a186431e938b0ab9170e36f87048a53140c80943eb810e1b6a014c70500521c2a181c229044e15942e141c7802200340e342498bc209243c1852883230ff4a3e871a814710545af87b71b9d00be01790ad20e648dc5798aef0aa22652017c4230622490c151830304e21b4c0178c8907d2100c56b8a5908460c4492182a3060609c401786bf13f6161420a84230622490c151830304e21b4c4818191158e1fec4ca926315de165c20a84230622490c151830304e21b4c0178c8907d20fac15682df0ff2028c88e821e8147165c2c28415266e3eec10087670ed2) (ReplayFast.packedGroup 6 0x1b6a369c20f0da517ce10785f28e6f083c39b4731841e1cc2005c20f00151ca610787288fa7083c3e945b7841e16da411c20f10451cb6107872c90670a940dc46d981562a5c36c8a72905f0fcc06f9338905b10542098a668bb7176c5e1472399a2470480443b78b36003400783b687c7100c1f146bd82ae3eea2edc5a90f8515861fe8fc8857b1c8c9c2424b9c0e14140de42478b0a46520c8cfa328ae414c2b086bc81670c4c12340918afa373c0c8809104aa194c1e283b3075e21a43d5873d057a37f434680b30bb6092c300855b202120961d98aee8fdb155c5f147eb88262d7228cc0010a3103f607e94028f972064410941310f91f2620987fa8f872fac3dcc7b513b11ede27184df17a9110620184210e4211023dac55b17ad1e8e1d492728f0b137c5eb47838ab62eba3bec3f30ef91dfe4788b1a8efb2d743a48bc2852f1e7414b476395462d741688bec8ec3482413a807710891d4ea01801a8e8f3f2c7e0911a806f403c7df91fd02de159c05f823f006e0f540a7824c8e8b071471a45a98e4616a205bc031016d1a66060823e8cd7016c07082038ed2080a2c5c7db2035080e10783ff0b0a354c101813d00624502233c31710bd113e187887487c70c743908e40841f162c233820f089e23741f8858b07c6232420984330fb61a64107844f11ba0fc433543e3845a0f8a335c58d0d3d0f8e1f1889a889f113c1f1889b237623cc335858a889f162c442855b11cd11360fa862687c7162c2ca820f0afe07bc227844d07fe158c3e783e30ee221ac40c82031f721c6c2d380ab0316193426d902311dd1c9637886ed004d1c5e05586fb8c9a1ce235bc5a301f213bc26b46b187e24d0a290c58d0a41083e228820f11f10dc621085a106e218fa357c7ed28ad083e107888e8d4b11e4350c0c101a6006a107c20f0d4222142ab88ee8d4322142a883e511e506463298190841f083c233c8ef0aaa239a107d27911ba05c42be820f0b2a105495d8466841f083c1e586992466226a34cc8f30cd7153c47343c18d6e03342c8942902c20f02318c405084220342d180151f5518be32681c0814b02940f2936b007a006a2c7c16f1f3647f419f81af011a07921edc5a10a02163c0f98fab07b615da00ac0ff0029189e0008c0286e30dc41154617835605bc0f3460b8a1206d40b38eea89d3300c1bb81f903ee324407a84e88c0f068c0d6833e8607173418143c184220f2c2e68227034e0f0411f45cd81e217322e7d2370b821736075801a8b9310840f045c3884e03f411345c181e248c22d9d0130a0a06ea2c5c45111f115e639382988abb03c42ae43eb853a0faa2b9c06f1d2a11a22b5c7210c6115a6391858a8abb03ac03186b68a43449428081f903ee14840d7847923451486036801b08c61482274c463003513361f884130e4a10ca1dbd12f21c60eda262c161049911c61d487f688df0cdc958446783e2113c22685630efa087a22fc06f00351176200906c88b70cdc95f808b228910a67b18dbf050a3c72206cbe7149a50f45c343eb882e47ca1f2c58f03e6000489243e3889a113c3dc43e187fe060a1ecc9ed21b90f0619f88e101510ee62ca8a9c802b168c2c881bb07720f6c1e9822b002a10d21dcc1f3163e15da1dbc4eb09a50e763b08b74872b0e8c8ec43858b3613ac2684159870a05644b9815d138d05660aa815914690e1650c89a702ae2dc20a3c617010e42da009c013028d0dde009838486e3004c3134355802616ca150c013054104a60098128867f004c528430980262a6a00ac0130029029e00980a6858f004c2ae42b1802613a2157c01308dd0a3e009845c84fb004c22d426d80260f82135c013078106e600981b8849b004c1dc423f80260eda11ec013073908ee00982c68473004c147422f802609f20f0c01304d906f6009826a8377004c12640fd802603f20b4c0130375031e00981688127004c063408b8026024a039c013011501b6009807280d3004c0364063802601a202fc01300c500ae009805e804f004c015401b804e004e00d877f00250196105820d079600de2b2822a804b13741da4013803608fc01b833f114a07844388c8b0026221c2288309115e104420988a3113e08bc22f81bc8027006c19f88a503c221c46458013081e104403282ae8027004c7cb889c80270cfc45283f308661f6400d82391cca3a646438037002608f401282ad04761f3414e82b1113e3a4421383550ea508ee0f08871045e228c00d823b1cf60ddc74341e1867e229401b801b047a08e423881e1113e104c1b888870112227414e8b5f190e1f6c7d18c53019a10243da871711410dc619f88a5006e006c238889f08260c2619f88a5003608e42c2845106e222bc44e8b5f1cca07043ed82b51049078600d823d04720fbc1f8889d0112221a01bc891003608f411c8451115e15f401b88a503c20c2420180ab05aa193428b8c8b110e21ec065839510e100de0f8801b047608e420a83f306e2227401b88871cca39ec37784330f6a0ac43ec87db0f463e740668f8f10e20e04157c22f114500de20a8371113a0fcc20a801b047239949f58433126a0abc16187ef006e04fc773437187e6006c11c86ef086619343ed84cd107e102c443433f803608f411c81e10612100c7cb82d50156221c32685168613006c11e823921da078217ec42908d5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd4260921d11161bb432e8ec5099e12c425a8ebd1d5a137c27185df0eae2ddca1e8a38899f376c2678dff0992007c25f8ebd106a045416b8b651af5133e0878e991af62d9419544c1831220549ab81e4806b056442c8101028e000423c8851039a167c295910505061c4444586f50dda420426084b1096a48d432e84cf0dd2009c04385110bf24d5c01a82ef065620ac56445118ba617f46d082c9006a3ce47a985110ead1306428847905061c44376865d220a130425f84c92469130641a885c850706ec40a414790a2035425586f50dda197426088871bb637fc75684bf021e131c74c8d7b1d8e051c01f804127523b047138e791d0a180414190648983197406a84c9099e12fc3748465004d12ae06a859f10e21504444850708ca197401384c1098e1ba2080c85902b206bc0d284ab01a2205408092c089573e5c42c80d51bb614ec75a8cad1956167c37185370aee12ac7568483172d1b8e42c853b0b3e514c3f886e3014114ee29d84770fe112ae255804325aa3af2445c1f71b15222643885410986141c32e4887808601340f24885974205ec54e4883953a3e3c5de487d952a05ec5cc439f87420e7a43dcb79147605745e841599f2e06142d287271c4e05642aa855b13a5205640a80c3003521e62ca947690ef06fc0db801a90e3159c89c486f84a24c04990465d8cca19740134815902a006a2ced1ab0b3913c62788428892700149d84487890e125c2498f6a90cf1c9c558932290a311dc3788542908b156c2ab8bd08dc716e437148258a0209ac392881f88c235da40ac03b01511fc638287090bd618f23f6c1b122751fae8e487b790da1f8c2fb472387da1112068c1af0e4502fe05f80d08f0b47242718fee818f031c163863b1d3d1df65f4855517b91a8e35185a68ef709841c347638a021634689474188f2150a391c1a500351c0e0d2816103cd1b6e1d288fa849b48cc1ea9235035603fc12684c524211b660f581e7007e4d5a34cc5950e8222c2322c557164918963f689d88ba3275c2ab8be0869b1e9c1f68413053a0d34a2640d181a2006a2e3c1a102c2171a22dc72123d504662de912881431c1401480a10e150126228804908560462221c17503cd01265f5811907e625842be8049125613dc3c28444809308b402443398b8615b40b08e0080932fac08c83f3009225842be8467067220b449584450efa137c547433992c20ce43f5801508b50ce67cb87eb1492110c19c8a48871f102c1c744678e4e4b0222dca490afa3e4c598444387e610cc3ed876919b602ac0e0864d27e22f8ca1e8b828673070432683f308661f6c49a815106fe1b24203876919b602ac9a3933523360ce419d8c41047206ec2769440887f1a847f64277817e159c126823f029d046608c8bc308ce09da21bc4030c9d09de5f5804912c209dc11684370f6e15f449585a710321da421f92af166110fe5238023140910de13b92791dc624ac3db857d0b4e20647d1843704aa2fb221bcb2523922c1a13bc57d083e100c18794370fca24ac524884710321edc2d34119823209dc5e142f78ed222b213bcbeb0092258421b8277087e24ac17b8afd2456137c5a642f78afa110c26f82f688872a3c45887750ed248bc58e42f78b4e48ac40b82f714b910fe2be87210806198c18e843f12560f5c16c80ab19b61d9c3b48f9d1032169c26f8a8f11622d3a13bc57d088609dc4f38a110b2a22c47ce88170b4e137c51b42778e4249e42028fed22e63b8c8518e7908b609dc2e285b90dc61c0a22dcea51d0a09fc57744439f2e292221bc96108421c849c883cd277a15ac3bd84431d4a116c2d184ed1f563af49ca80db09be3a1456d82850ba210dc57e45d184c20a1421b8b0e88b7289c50e83a313e900562d194290b22005440a86990c490e1620381f5066e06a4212923726be0ac422d4119978604641c289608b3b1efc26145878c121436867922e89e30a44a02411997d6012421089610b464f4c0f08fab2852292408c84f11619046621085a31f56036c2be943708062cc43db811889e30124193920909e22d6c5d28aed04c239f41d18df1170113c65ae8ba715de098473e83a317ae2e0c3158df326690ede210806303c10e163b18bea80c705b40688634809327644b085db0a1a0edc59884f716be1f6c3b492af14921f0c2ed80490a1a0edc598859b12c2018c2788bec80c713dc5af87df0e7a1f6c7d186531b9e414c2c086c917c6018c334868b09c22f5a031c4eb070a44bc03a810100c643c42928463049514363e185db1f2e29242eb87db104a0ef227bc41515450ede11680498bb61f0c42285d116ba012480d84cd0fb21ebc598829d0b36104c27b85890b0e0edc0008a490e4607cc0558c330aee1914334864d05d612ec06d901909a616f487180190a190126266859d082613dc2c485870bca28f42c086ef0c9a12ec26087f10092424c596912e8ba321142ed87c30db62d744168961099a174452486d9166117464b0901b0fb21ebc7ce84eb0b3620b45978aa1053a037c30482eb0abe19a43778c330ba11b6680d87db0f4e0a746e78653103e06442c0882f0db11b6e42289610f861b6c5ad8afd255a1794508484b8cae20ec3e9484596ba176c3e184cd0db61f0c2ed84eb12c22114326939b149121164178aa28db7176c3e184cd0f861794524420f841e) (ReplayFast.packedGroup 6 0xa8c20191af0c8d030e0e48d5703b635aa027c4db10f1007e01a902f000200d43908f97023a036c02791bb26c642ac9cb859f036a08bc0df84c90a4215f400f8f030dfe01c429e85430a120634256821d1c9215f406185df090a299200fc0012376167c29090ab001e007c20184390db245740f682672756492c2498188845f138c0ffc4df17b907761378774837f4d8c9cb8e9d1ae20a1473f41b585c60b6a027c11d006a100c04c804f036a136c264859f28a6077439788510a8614fc8d1865d0dfe35542848f0301aa06ec16d41b5809e026408e80350e42100c0df81dd036a138c26f89cb00fe364c0ea8d5e83bb10f48e68421153d06fe0278099006a1c8420182e30afa10f474e8d710842077411741b5836a4d849cb41b59e06213437f85ef228e150a027c099023a000401a8721080610e40ff81bf09920abc02781b50ae24e5c806839121d506d600793c904ce1bfca0e85430bce2a7a027c59f206e48ec11580ff272e06d400d93c904ce035437f82cb009e4d9429e42af800207fc16d81f5180635e20ffc09909c6137c17189cb00fe2fec6018557179d06fe04c8e9d192e35c460185b51af20a2c73641a5969e15545ab411d837e4d8c01a91bb00021c8408e86ff055e3f9426d859f0a42487426c830b0afa205430c82d70955047601a8f97037e46ec9b193970002069426d859f0a4215f416a807d05f60bd417c81e70156054408e87590eb61da440d81ff0dd90bee9cb84db05aa00042cf85210616025401f81e705af063406182d70aaa29940bd8b3e85af298c0bd8b3c81870b5c06142f9806a1c848dd9363272e136c000859f0a4215f416a908b2182131c17a81e710a2442401f865d0ace406426142f589b6063444282d78aaa21f216ac1eb2792063452c817b0d322ada0d2c0350e4206fc00081a50b3e14847f284d32116430403784690542144404a41a583d607b46a781af034a011440a41bf800200d43908403013206fc6fb859f05ea0abc26c830b0c3218f493785ef05ae0b5406a84b1111600ea17ac035013206fc6fb84db0806473431f939727920b6a0dfc099006a1c8431f81bf055e3f9426d82db0b3e13648148619250e099a157d08b0a7106fe01a863f01321c8415784db0b3e0b6c9e49397205243ac26c81bf1f150b6e2be8a590d322aea157cd4f05924294171857d045e3a740ee8d70837b1c1438485eb0379094623e806b0a8501c684180710e8108be4c5869912fd06f62cf87090a7a11dc31e4187803e003c0c3414985b217d416940c784e206fc40340c38772169c40b8f9d11622a7201ac03502b2030c6b9403590b2209401a88590292011c7cd938b018e010c41586b3035616e4117414990b21b8401a40c390ce119c42e8035271632b465584b50afa167c60182af10ba32b46558c030292119c01a938b054612d420382d505b20944061823b03790526433846710ba00d49c58cad195612d42be859f18060524157c6650cba08ec23b84d909a2243406d82af09b612b4a3c85131239052642e8cad1956300c2338035271612d40a48251059208ec32581bc829300d423382a310de21746568cab180612d420382ad1cf20b6c0618149037b2434151886f1f36006c0de830a8293167c6568cab068a14ac17d82f905ea11ac742805308f23ad4269861308ea12bc3f981491d5921be2038fd090cf08b4233485d88ce2164412c03524f64e2c3594781866e1bd421187ed228a0db4420903482931e040a4471189ba2562359c59f058e1a9e11c847706b1119e01a85a508ce1c4440f938b0d661a9a40fc6dd26a91c462d28035103e119c41287111057198c3b1859f09da031c41a90191f6621bc9b88cf6904b06ac36c9234903f00d425a8825000202640238cab103d209625a85a50e4e32ac656881f98062432389c41108262502359c6f1058d1a9e38287090dba18e416340c7a716101c2cf80c710a219cc23b8713035606bc26892190d4e1acc64d46e18132011a117d38b0dc2031c12886dd08ca27b41174711880e093c06a817310cd1b8642882c6828f051c4ac45d38dc2207a25ac5d3006a1b7c25a938b0a0235dc2308245058d12d625a85d28dc71c9c0ac45d39f2e1c442e986e28fe3104454045d38ba61dfc3abc55515291c4638890010e2200d42378535006a1b8c1f8866309da4c642bf8d671f2202ac0a884bf106a4a92388c22d0b4a119a376c5a70b2a177a371cf970cdb28ec2aa8a428bfb1f6c40445f98a0249122efc9e50aaa278a2e9ca430efe2a722a0d4670de2209229dc4630a23035425f4509a6d20b5a260d41310310d6627684d0806b00d42cf8f9706b21404122858d0cc613b49f1800108c61184290888b03020b1c36a90f086b300d47cb84c102020d6467f850886b3198c2cf84ed0afa2e5c26f8555153a0d64336947889833e5c08080351f2e1302284cbad145a133ea1e8b6a898313045de8b6f287a28ca260cb9709da198c800855506b32e5c26f857d16fe2d5c5218413117e4fac1ab835900f239b4055887e820304044af4035806a12d642c8159800232ac6014101923650f44a54035806a3e5c08081478aaa257a080c91712a650f44a34035820205642cf8f9710a200d4a29853f0cba14240a3818903cd051e06a888726c900d6080885110b205640e6859f1f2e14ac23c8001028e)) (q (ReplayFast.packedGroup 6 0x104c5b04191877a1f6c7d1876903220d2c3938a4d02461a043268e790f7e13bc89a434b855608b40c88324868f0a74329834b068e0f0c8b042aba3120aac1a783ed06221b643ed86ad1f2e033c7d18a4d06f62f9a155d18907da10cc3ed8fa323920aac8c483ed0bfd0aae8c483ed08661f6c7d191c903221c9c30081f3019a16441558a550dee2a6436390b5180613bc548875904ba3612155c191064a18042c880cd0c22108c27780fb060a12f487490890cce135c26a82ab26fe0c32308c191064a18042c880cd09de03ec18284bd21123f94359460197de46241f684330fb63e8c8e4876909de29343a3927519b62c9c326933e869f0fb41d6834f0b2245ea2ffc72f075a0d3c40d8ae486f7163437d9274852b16441bd4191970e2f1c0c881f5063213ec18f829515662bfc1d684130d5a2c9c2c680f90b460bec91486930472118425d429595e60fcc18c83ad04861b643ed87a71f464724412829d27b20ae4055864d27e22f9a0c8cbc7063213ec18f83f323120a545598a5503e206443978991069e03342c890b5285212f48749018869f27dca1c8432869747e41a587f283232ae414e86ad0db22b943ec87db0b1a1f343d38fa303221b84326834f060a3ee44fb4295863e2cd41d691890d5a0c6418f83f30db21f7c3ce87db0f4e1f643d784fb0cfe04341218825053a4f640c880ab0c9a194432a85ff04ca0a549f88a98852b07c4308944d0666139c3ff87d284cb099417486010529209618c8b60903742d44c847f3a7b60ae2144c1910fb5053e1e6814e850f0a243f98287052236323f9cf1b050a36f2144cf611b460a2478641d39c3a074c6ab47ef9b72123c6d8472f8fde1cbc56946f78dee297a3f8ca5f0dee29d23f7c3b107662db23e3d20925a204c20e3c1c7213d060600681808a7b017429e80e48a8f167c06885468e9b01dc0f545cda46a3e6c2e6420f841e1d321b1c36303c51dee18c867711511dbe19e816523651d6682088428e5f0ebc562472da1464104097472b958a0cc4565423b81f6167c11d471796c22ea41308af28e133ca48bb8ed486f7192c361423b86f615dc283823a850303e42d184ef09ae0a0426946f784862952376c4630979097612e91f509851b866fe8717056d1b6682b8b608d7f4e2c15046b397d62e1c358c7c7175107f63b4834d03f9192e2cf80cd03e613bc56a405f80be023c325469f84862b2a34bc0ef0c2903de18882a301ed198607a801a80bf378439a83d70342069c11f805f238d196e0d881ea8c971cd407c81a1034e017c09740f7924a03da323ca55074e29f231fc08d003518560b1817300350a960c693ba846f0a948e34235846a08dc3e646138e86002a2f9c3ff0cb50cfe204929502ce0cfc1084439874210e22f7c0ef003500861fc80208bd704f42f9417982f217322f1d09b15590eae19883aa8bbf098473143c7880e07d42128337238a21041b5935f26ba0d9404583c68757105c1d542c185822ac207bc42701ed0f1e41989b286b70fb41218dfd078e0d6a1d5c3ab0ef515c620291ee8a7b1cb43aa44ad880a12b207bc0f726e61caa29cc70907320e5c31c930a84a715f46e741b78dea108c0f9840902520cdc9c5913b018e433401381b7047a4afc129801b06d60aa41b245298fb63e8c12a452187de1e8a289c2430ca63b5a288c4e32455142634b90b889e3108c836414988160a8c065814881130a8c04444c98cee0c6407d84c883b70fc40ed838d24921d9c0ea867a83b73e441f8838d03b6492226cc81313f9132627a9204898f03ec33b9204898b105c90344b583de1dbc91344b1880612b618d91cc8957207c11c44938ab62d3a0dec5950ab606f2242c98908fb156c54a44758cc24b62235c55b0aae2d2a233c845139a15544e9445d93be155c5f442518de20942048c4e3012110e620c86b0885305b4262438d8afe1fba1aec3af06b90a06860828086cb0d942494303883a117217dc70d0a510be61c6900485ef10543f842f5806a0122094c423025100e62f18038803f043400f42e587fe2122171c3ff0d3d0b6e20a934085870ffc16142d78826105453642d582aa3eea114c2391fc9031620381be81730fbc82b40738b42182c16a80c501721734039822885ab16843058179060601cc2e682ae82f310240bc820a855f3eac1eb80a88503422c150417f87f22c0a01ac035205e05fa135c55b12b106fe7d181be82ff05fc8cf803482ff09ac0bf826f8b3e0004290426b803e051a117d363272d06fe8d482f682ff167c00f81bf048a05fc04c822f125d05fe985817e845f4f248168266837f007c48641bda0622e62035c06b00de468a0dac59f0a4101c62838070831306dc35f40718dee0b9200fc035003e461c03840a192f6155c5204071803e00d404d80710a0200d418e81bf003e06f437880870c7901c60c481bf006a0c7400f80a10bd61bf40da863d037a11dc30a861b0ace486403890ab02fa0b2c938421d9e16087414393b6843b39bc13f8e80837f007c38486f10e16167c0df821d04d61c3c290421d837e00d400f87090dea4e5c3788e7703120c7432e821d215608bc14081b4845f0b041648dc7106a01049b280a901a2442210ec31d036a072621484f11b4e0a2478841bf806a007c38486f5272e062418e8099279206d20c4c0350842007c95e411d861e) (ReplayFast.packedGroup 6 0x13ec0fa85a30a6a00da099c1f5069e13ec2b580f90b4600dc26986690a6a04cc5de853d0a92464c5e1876708de1ebc5c784c515ad0d3e0fa8d3701f2168c2778281006e134c845861f0cfa19241a7837b08d244d21a7c4ef006e2f2429e82550ca621ac28b873f0156464c1a78bbc8a7b34dc58c43c78dbe0f1a119c2330a79094e29a853b04a648a229ec44b009111c62a8870888971544175c54f1399094e00085b2846707d4313846681b3177442540098012094c59d403781f20362004c037034e002412980370282288a004c253006e00241198b7f0a922e0a119c5a301f213bc26984d70c3e0fc40fa837b05d500262d083f103f6104c1298037021a10ac10a81f50b4a03e427784d309ae11dc43280010cd2300c1198b0b019e08943938281211612fc00488bf089645540e44225819e198c43f822484a700dc0d3803704a611c402b8a1488e3094c238853c82d7063c0b5814b21e114f64d2855116b914d633982fb047201a423093e288e3094c0fa923b0a6a000460189a5168611c45ab447b814211ec6e7896a88f702842ab8dcf140511d62bf841308ea4fac45f85151336373c4e844758afe104c2ab85510ba2373c59242a787de4f62129c253006e033c0fa80f90b4613bc26b84d30c3e0dec0998281211619f425f82a708d321bc80c4133819e198c18f84bf08ea11a40994253806e069c12941e58b9a05cc2e681ab011e07920d3c0f90b4651cc39a81a709de134c87184d684a700dc02b803708f614f4505841304a6293a29ec0f927be282c334901b0fb21ebc4be8551149211bc51584c513f511ee1f982eb8b4603e4209810d042a07d427784d70cd20bac119c57f08260a7480d88bf0fb21f6c3d7847b0ed2425c6b3809d006208ca27fc00106ed0bae45f89a10aa2055c5958627166108ce17482eb046614f223dc1ef027e1f3203cc03d212500de03c803709fe11ec17a860b0a9e251a305cb3b09c6104c223447b80f200dc27f847b1266182c49f447b806e01e427f861715ee4ab423d4617882615f46e78b0a89ff13fc17a8035080e0e1430b471388221b662bf83f11599185e2c9867f085616943938535016215f41f98acd0df513fe33f842b01230ca42d2934e806f00dc03c8091167511ee00a8a0c8123024419dc2c705e902464a2809100920b1e2a78b4e812315f423786170a6a2c047c98a14806f024417a80371296104c223815f89be2de2058c6df23ee3bfc385870506764f5a01bc6d900f2024401b82f5080e0ab420981cd0d4a406c3ed87690afa104c2c983f30a924fac0e085dd0fc21f640f788bf2336359c19780b1015a1f3414f8657106e20f4254875f0f9e13fc0af428389da168c0fa817726f64d1436f858d101e148c17d9347000a0a0c2d990bf08f60b1a048c0911296024436cc96700f23b8c36c46fb8a92257a36cc413038219342be83f308661f6c3b484ed1236359c2dd80ab27e221fa048c0910db2005403c46d988562c0c40487db0ed2288c9178b0a812301e421585a527ca104c771809100921a942bf8f950a9e2c8a352c44705c7137c51d409187e620243ed876908261d8c2be866d1ace02ac0e085bb09da193443f40798122244c03c8091134a104c27182e3088e0bd2171c41305c5182e294901a85c7094c4d0409180f20244305893f05c60e9c49842e38afa16946e782e30e25182e2be84131b9e154417a893c812302441d3c55105e902461d3807901222c021d3c07909c6024433f842b03ea104c223804905ea0ca42d28727131e33d460142a18dbe4c72053c4ed03761a9491484d30cbe0a8203cc079014e26944898413135a169423786fa85c711bc2a887c2814f01e42d2855124761f0a03cc07913be01e45d5807916c6169421587270aa20bd41948967273e2bd203cc079137214d403c869305c60ecc55b85510b4a1f0c2be901b03821f6c3268769014d0b8e29a80790d260fcc2be85a5237e10c432687db0ed215443e180a78aa20bd458980a7129d01e63498079134a10442be85a507523e348df87db0c9a1da42a887c30aa20bd45808945014f1b6415f860b09da1a9203cc69305c601e41d3899480f310441f9857d280227bc3ed86c90ed21e9c8df864d0afa244c053897d245e01e44d080ab05ea4fc4384c54913a5029e053947b1341029e48983f30b4a0a7427682bf0b22310405580c1056e090405380190d4a1bee3e184470d67137c4e642e38aa20bd486d85a50afa3e342a887c30fb61da41d484110d661b6448d87f712be163417146d9a44e1b1e2ad8a3a8d6716942a887c3211a119a352c5910b4206ec62086a509a51a4e4d686818ab62de2335c4fb019e198c3c68224808b427c022803f025d0d1e1fa841b068d18a62c2945b024650bc03c461186aa1dbc184460189f651c22ffc7091daa18a482091751e050f0e8d282b881d703ac5c3425da1460972075c0eb06362cd41e180eb23ce29342ff946d15e517fe075831516c10f0e075832117dd0d868e486d102ba0d82075c0eb178d0deea2282fb0cb90d3e2c69023211212f21a5c19d0eee1fd2155c1a3286503ae0758b868323105480d87d90fb63e74110866b043d049620a80f18b0a373a075c2ab0696033c7cb8191075a0ebc9e38991246e3ed40d480eb01e20494090856503c601b49509223097906461a583110322))) (q (q (ReplayFast.packedGroup 6 0xe042a9422580d6119a0c5c01f1ae601ae276938b08ae189c122803500d500ee00f819d001200ec0248a8707e615f4209901b0dde4fac3ed864d0ed20c144f38d6701564fc40c58a9682df13ec112403b803e4e2c0b786df101e05ac01d84ed0c4e115c122806b80d24bba01dc40705ea198c8cc80cf063e00ec27d92a100d604e20b7c01f0012067454584ed02de0a9c80d4371844a0bd2153c57d0fb61da47d189eb1f22359c93a885502a202ac32682a682df0004276859f03e610242c8888b08ce05bc28b821321b21a849b584d28617137c54a42a78d924bfc25f42958afe15ec4f2401f833a007c02482951782104c1538a4706162cbc80d81c105861934a228be086170fcc209829d203616ec3ed82c304821e9c5f0858d0dc10a9e3a58ee30ba10a5600f8049033a0024551841b17860a541538a4907e222fc21981510fb23e7495d8f8e854f15f420d8595021a0a9c156830b03b622040c8430b92ee155c0e0828314790a9e20d83f308661f647ce8f8f0b2a08843ed8769054e143c18581db11021312185cdcf14090a9e23a847a852b106c050413b8f0626fa050c3710381007e004819d003e2f24554813b01421d8c80d8a4f05862fa2050c5a50dc6406c050838d0586274209dc33b0275073e05582a6827700d41948c8b0529007e0ce8009070613a42ca801f0ec604ec2be8493076e104c2aa83f308660b0c51d413b9f3600042cf85a503e610242c78591057e05bc28b8035065215dc10986f521b214dc35087271e7e395c0f4936b061638a479893a509a6422c09d8f0704b241340e7401f89d216542d286e309560bd400f833b0b9a0ede1db84dd0f15173680d82c31d4515ae2aa89728957104c27485950956000414a857d07e6124c1dd84dd076f0edc51a44ab8af6155c2aa8dcf13310a562d282950e4e12aa274c4e90a3f1d8c3ab8a9c8a2f3e6c2048591057e05bc10980c10d4203443a044e98b4a1c9c255833b08ae2a7480d87db1312249c4f544ab806a4b321c1c3830955115e36f85010b1a147c000845709d10e0e27785a50e4e3af426e8bb48677102419d86c286f30ffc20d859503e20a7412a8861054a3e743e692d1043e0de41c083831e1d0a562048294854b21844358f9d0e7e087c1528d52895700240ce8a8b0afa2544249c4e30d310ede46f812503210cee2c880010c95067659d817788d200240bb819d233e15f40ce840114da2d8c2ca8ee3142a0cec258831b019e2d0c0df84190eea206411085a701b6136c09a433b8b2a15f417a894509c6169c40b83b71f3a4adc5a1419d96020cec536819d0b2a16b44a2922b09be2d3a0cec19d14290cee536859516022d8c0128b4e834b13b49c584ab1fc90676200816f08b6377c31a418f89c606720bbc469001206942038b4905ae063c0bb8b43066e47dc5ab417788d200240d28b4905ae145c19d818f02ee1d8c5ab418f8ad6430c50a83f316cd05de20a85950ff23e3c11092b7031a036c5a8818f02ee1b7c407849303d115ae2a482f48a7b1fe495b41a588d21ccc0d24363866e10240b791fd0c0e0d8a28bc00914d9131602d85eb0401124e046881488e315442ed4469892626921dbc8190802175450a43718c9a0c120cec19d02f50a0e32694448267137453140098506069c004813305062cec5a489450ad62d8c1b8857f237601242c984e30b4e2064234840107c2466c32683dd10de17221b8cee314290a0e0048133050634dc5a4428385060dc409989a5128a18c41d381f50b4a15442ab87c3142a189c5aa92ad15f50dc609982830ad62cea141c13300122d22099c1331a6e13120afc12d03d904ce099894b0506057c0048133006a0dc45b784210092164c5118b89158e15fc27185a31f56036c3ae808316f10a0e141815f001204cc1db8b6e86e3057c0998009233e2dba0afc13302be252a1a1c6c50685057e14184c5237604cc02485930a2e0dc4238815f24562c2a1b8c32706e1145e14184c508421c849c883cd277a1d840998ea51d0a13b4a388ebd1cf2137c13f8abe898b04cc0048b6e88e327f40118a20850704cc14182f50a9e2de2141c13300122dbc14186310d02241c4d58997255a25b21c2d04d20823c0a1b8c4210fc90a0e004813316de1104004813316de1c841b88283158d0dc62d190290c1a0d62141c09902fa45dc0e4421d8afa138c1f085a70c9a20643fe9364826704cc0d3800902660dc414191bb0092087423485c9266a1b7c37d421da37601242c9857f08d2087427185a710323e8c2e491d32669087623483850ec21084905856b15ea172499a824f0e020872141c13300120a0c4a88bc909c60dc42bf92ad163200d491c85a71f7a2062141c009026611c417a8283069d11c61b8895116320fec14e922f016a1db43d582b704824dec5de89510a92012499486c906de27b4158903286e30dc421091bb00923e642b58ee3064e172499a86df08df152452144698ad610841938f9886e33b8c519434f8a92153c5d64133801204cc1a78d3700ae28ca1a7c13300120d3c4e2834f06e228ca053c5a1014d11362ad8bb486e30dc4846855717790d3e22684010b4a25f48c68471069d11361b884010422113490a43718aa201221a7c7c3042316444aa8371042108ce05581510c9a180a099c233001204cc69b89c4826708cc0048132806f) (ReplayFast.packedGroup 6 0x5a48d392d3195500ee02382f5011600ec8c687088077011c1a281bf089e022c1bc8989007625bc05189088077022c02380bd068a06fc1bc82f5089e262401d80a312f902f61a281bf008e113c17a859301160de47cb857d027602f40bd89af1216063c4e1417b8afa164c0bd877f054225ea0bdc53d121104ee4c3898311fe2604389896881471dfc4e2408b808e101c1a281bf0546022c8cc83a68117154402382f5068a06fc02383110b4a113c9a7404781161964112804681170d140df85510aae156c04580a3231a04ec2ca841507e61e8c5e581b7172104ee2ab83791539028e045855b0aae1544023849303b628d40cf8a368117113402383450c1e06fa043c9eb1242489c53040478276463422e804702764634043805704e5021e09d85a506f206f47678167231a011c15f840903e60d140df817b05b6028c5d58423066e433411e83df0552006c138908f203a45bc393808b010e072457a40a3808e06f42d2837902764634767817b05b6059c15f840903e60d140df837108460cdc866823d07be0aa400d8271211e40740c6916f0e4e022c04381c9156a028c56b43718aa2155c5cd42db8b4a11ec2a6417b827606f48c68047068a06fc0db817b175623dc7ce85570fb23e345dd417b868a06fc09d8047231a06dc02b817a85430fcc56641bd837a277c09d8047037a479c2ca89a10046244a139c59504e60ed44d041bd827606f409d91e7008e0d140df908d036e11740bdc57d02f62c4c2ca8023129d05ee0c9817b04e7138c486404785420de44c483790276011c8c6827306f20d140df81b714c2095443687e301da155c54241dd856a0a4a023c379131204ec02381bd8aa20772023c379211a011a09dc13b13be04ec0de82db06e20edc2a88a46876f076c2a88bc086e30de416d813b0aa22a8216dc13b037a0d140df82a10b2a0dc45048a3107fa11d437a913b031a27e41d982da86e3076c2ad8bb285430de4554413b827615f40de837913120a844b88ac112d50a864d08125138904ee0de82a1092604ec1b889ff140a10543fc890e8277076c2a8813a854306f424982a114160dc612a886d0fc6204c51942a183b62c642ab837904aa21844358f9d0e7e354c0a881d10542220a0dec1bd13be06f410cc55b17b906f60de89a106f226242ca8025139906f60de85510f7106f686d938b092616541a281bf083e10040de833702521bd425580270e1e433410c80230ca6015449741bd8b2a12cc150837102a20edc3b38f9d037912ce12a88611f3a23dc2ab8ba089571bd419b84010dba4b74810878089270de4242447b882a16543d183ef0aa2191223ac59503b610545d58521141109ce2ab8551152d03b617b8b5e817b105420c89ae81530aa407680bd0151086619b8315083e10042f382731912086222bc627009111167928d9705223cea1f0c2f304e21d4a1efc33709e200141b543b787f615fc100438d826e12cc0974379868a08b40df42a58b7a16e437c41bf8896007a050c58d01ea03bc18486ed003500ee20392b7122625f43ba831f037d007e00f803b001e16b4024403b8012007c0078aa301421ee45f6803b05ea0c6c2ca80cf217a193452483e109ba2f5a050c009033a007c0078aa301420a945ea85550e662f82152cb3103ba15f4200816b14910286004819d003e003c0508aa283bb479c02440a1814207744ce855b1639077620081dd13ae156c5ea41dd8afe05ae1fd829d083607c47e5886110d221ac3e687ab0e7e0cbc23992f7040102862ca804923ce291c5028025146d003e00f80a10b5a0284007801f00123b8c01a816a8143007c00780a1033a07743b18f9b054e0a943be42a789de0a9a152c4ef0b1e0e3411793630b2a3fec1528555004a2caa152c3ff083616545918b9904aa194c1bc8261054a47a43788e7b011a04843348ace871b16541b8ca0b004a28ea0eec19d0142003c7718763006a16540ee83710afa124c4af41dd8afa0e3452789670b2a0774304438d89260e0e2aa895886e3257452085871651003e050800f08ae119a007c01f033a003c1b8438189da167c1ac8c3308ee09660348c40801f00d40ce800909da1e3c313890d006a13b43c786270b2a18243bc87b30b3e00d41c087210cd2207c9ad8359001e3a0c814825902fa35e21c0c0df0836425c4c74371806a10041b885010b1a189c1ef86df1dba0daa1b8c57d121a124c22e40a18012147c05042e98e760952153c31b019e04e411b81a5811e18fa0b5c721103e1d8c9c5859f09da069411c800f27ce0d6480c847700d212fa050c009090901ae554892113d64ab453040478aae2a7201dd0c305e9007e00f819d007601ac5e1804909f6011c36f858d0e96203c0b580a11a46344c2ba853509a248a403a85ee814302840e7c2450b1502864bb855b146d011e27d83710b2a106c050862509f60a9c0e78047054a2154364802917ad073e1f984330b761f6c16182410c0a1e9c0e78b24854f28f42aa8a36848b1da47d18cdb27e649d20eec3ff03b9067e2cf938b0a02163412285d300d2009c11c88268317164418280cd238501ae00f819d0076062c2be83f3044a01ac2768371033e2c8c2aa8b2a833f073420d859503e20a7480d87d9088a4fac7ce87af0f9a1b241108f8f0d76036c071935b034a067c33486950d3a3ca417487070942)) (q (ReplayFast.packedGroup 6 0x105411083f1082a4c520d1d43d14c904ee0d1876e8227038c052809114c203ec2bf8091008e0b5c5af87db0ed2359c0558a7905421634317873881c708fc2ca80a501b610541108f9d0fb2011c26c83ed0865029609d8b19012204ec7b880e3014a48ac26f8bb4814b029409d895081c7024409d89e1008e029448a826d01c6283c1918fae81c713b44ff8a17122a19dc167944113e2097407182431bea039c0898d6484db024409d89e10b2a27fc0528915004628c209dc13b04da1dfc048804714c209ce3bf83f10afe02d49138f93066a1db41e287ab056e1e1c53c426d84da04ec0528273008e252c20a83f1117e10cc0ae87db048a257a139c0a5027609b44b387110f2909b605282558122248209dca0b0afa08fc09d83ef05c60eea09dc91b014b029409d81cf84de07f209dc13b014a095413681cf04de2d3c2a78b5c84db02941378a3b0a9e292212ac13b014a0c6427d8137026a023430884c6841f0384107413b827602942d2872702b207f65e1854f176907a62b6857504d906b60d681e88277029409d825509fe2fb209dc13b03fa09cc59184dd0f2909ce09d812503f909562a78bdc83fb0b6c505413b814a024409d80011526153c0da8aa08277029404885a5047e067c09d872702b22a542a784f6833f0244530413b8afe373a052c0a5177a02942aa8bb481c727fc1398a16814b095415482bf033e0afc09d943d07e210542ca81f1021a0d4c5ab901b0fb21f6c3ca88bf1f3a07f47c78221015e038c0a9815b0cfe23b439b800b100a0dcc27280a50a9e43da1a9c319008e18045748339875a1d42052c3f1014904ee15f804702762dfa15fca0b14860afc0238a22814b0cc405242a984aa0aa419c835317d209541548415008e1e5445f84dd10f50d4e20a815d117d0ce60238b7f082a011c2aa887b117d0aa61548a030aaa2802154c2550552290416dc52910250aa63f582a8857f1aac40942a9808e286c2aa8a1884ab024412a822485430b5c45f815d153909ce61689f084e329bca1e8a8484ab024411f943d153908fe04889ea844b011c53c417f8736108c155801a82ef06a4a0440918122069c0bb81f508ad028e2c681f50b4206ac280853f2172150438790d8812300540488177008e089411f82710146136c26f825502fe1c84139417f87ee2c5408482450bfa2be2051c2710122028c2bf85930b4e206442f8721062e3a94a098008814709c42bf8593044a169c40c8fa30ed2205c0f7823f02ee1634048867f008e05fc62380ad24ea1c642f985dd09fa028a138ca0b047f08940488593047e09c491584db008e217c3908317001209cea38882884e308fc048842110be1c8418b939100120f349de854f144a27cc1d18ea4847f0244112823f04aa137c51d8bb5245e1db43d580b50afe0fd47c98335078a0d4c15b42558212002211fc225008e08fc2c9922b1466164c915857d0b4e20843f1867513f508fe2c9922b144508960d381b6840309143ed41b78a9e2562048c0150122164c0d393d3036e2c4a048c22d001208042bf81770b1a164c0d380910b9205d423181ed007a010425e84db0b4e0b9440c420186ea05dc0d38047045a02442e481a1064e2c343b08701070a27ea0e4c5c302ca079a0d0c17508c614920b5c92502d502961d0862880cb00440b680a500c9053e7da81a9039215940b68cb5041903f6a14814f034203f411f414f884e170c11581610b8e15b40a74177802a05da0e4cfb503520ce20bbc177039215fc12a91bb045a08041128bbc84ab07240bb820117c62cac2c9922b047b137c5e8422596563e545ab420182ee069c4af41c9948605de0bb822d287a00220bbc177037a46ec51941bd8a9229220bbc22d0012264c2098a1482d710940d481eb277a023c19e85ce80d7152454e404780761ccc1a28047003e15240358009153901ae01d8ee30afa0d14023801f02ee01ac0b585490076073410083ff0e660d3c80d8fd5037905ae0358345008e007c0bb803b0a9205ac39985ad148607244af416b868a011c00f85490a9e01ac01d81770e661004521816b179d01ae1a280470076007c295873300d5080601d873314850726286932e837b15f420a859528b619ec7ce81f1044208d4262404780761ccc02341b79756253c2888a2a81db0fcc49e8acd166d011e0238ee3007501ae59585491661011e076804701da282c076806b033f2dcc595406b81da067c03580ed1279067e8f18b1882d30ffc3b48fa3274608020a3c255155103b6076822d153a08b43ab80ed81da290c0768555147503b607685950afa051c0b4841528b63e747c7822107f60d1401d81cd11da13143b4817b8fb62d7a0b4c60f1779051e2aa82c31026183c5da413b8586204a076c0ed02762fa40928bbc827715543be8125176903b603591e3028d028e3e886410cae12a441b406b80d615f40518a0b01da165459b84e30b4e20643b48fa31aa63ee428a8b2a81db1dfc3078b18817b008c52040a38cda01ac051860f0b2a48ac271877c8147165491584df0efe2ed2035c047021a08b4051860f00d5028e2be822d13d6043401d9227153a1da42a485550fb6012405180ed1505028e37a87ec808f08b4530403b8076011c2038345037e0a8c8cc8047068a06fc01d83110b4a4d3c0238345089e06fa01dc047068a06fc2d2844f0076) (q (ReplayFast.packedGroup 6 0x4cc535416f880e47da05ec0bd14f102c61f691d080c70cc41d1822e801f024c007802b8cc605bc06784fb2045003e007809308060c6c058802b0196082c031812f02c2092e05d86608163024c00784b1016228aa11ec0d103d502c6049800f047a0c6c12580b1096227ec1d1826109de4e5477e424b8162285211ec093001e12c451580b10496024c007831b080610f41eb83d50176033c27782a705b20b4c09c813500321934a1080db0c2a007c3fa836d0eea1b2438a40b18126003c2019200801f024c7cb823d149e003c058857d04ba0fb41dd40b1834e27aa007ca4f1446092c12a800f04aa007c04984070b4a1c9c058846e84db033c277823684ab024c18891a704ba15f412a425d89ba28ea12ac5950b4e20843f189fb208e28aa125c093017a27aa11ec0931f2e28ca11bc311222505a62c28168845f10641a5422589da14d2108c3f706c107a62c091d881c7168c07141bf8cd618020d0d0c306c5003e295800e833f1014108415f8b2a44520a4c311029102261888088829b067459c4087855a021a045c1cd0115051e1a281be803f0d1400f40f7829a0d0a05dc0bb046d038e0fa85b2817b03dc00440938126021c5914093817a051c0af809301c602f404385ad09de00040da819f1642153c597419f8b2a15fc0238b2309ba153c2d38e9d09822c1a0afc091010e02f40008a5b0a9e06d452e40e3812602f493c8a0b010f067c04380e30126057c9178cb90ece19347ce88b103421c8411e8b4e834316542888bdc82bf057c0cf895881c7067c04980bd01c6011c3909279143227cca329462833f067c0afc0930b5a021c0af8ae104962bd20afc047017a021c0af8b79012651945ee82431cce517418a81f1068e2d3a0afc0e3010e024c2ca80bd24f2011ca3281a10486399c1d1854f02be2eac0f48bec82bf090c1fd857f09ba51742d38e6d02be1c7c40c41a184962e22071c093017a49e451d89fb012602f493c8a4f09ba038a043c091152a021c0cfc0bd028f153c1378048810f08940cf8093017a49e40488a951552051c0438024828f1dc44368146810f157c043419f833e0244549804714ee024c05e8a570486295c53b9279037a153c7338aa1074607a453f419f812602f493c8091008e06f453c81a128ba0c540cf41a188aa0094529419f93d629b4a368a58817b02f459580bd033e06840498255080a011c390864f25fa3a9473c8549009208bc742827f156908962d68092833f02f459b81a1017a067c11285950af61e1449e41a1834202f412ac225287a282a0c5c18b240108960238b0a8343479c049419f817a067a076c1a11cc902f61128093008e02f420280ed0e424bf473c81a196fe090c57440ed81da024411283b900462fa2076c2250342257a05ec2250342024c0488047020203b42ca80bd148648bc915876709be3e744588721197219345a5823d862e4e3205ec595017a14445f440ed8afa29c44f2922f0ed220641dc85a709be03b2112c1a10126011c2aa8549047a1014024822508b61c8416e841d1d4a4bf49cb8e791d0a09fc5704225834202442aa8383152a1654011877c837b45e482081ec8343024c2d6809323ce08f40d081bd044a024c02381e904aa2e7c57382430746399c12b904122ee4f2212acbd104971654012418b879e062a11ec0470aaa2e5a0d0c091012606f414a822503d206820dec23d044a011c0de943d0b2a092c5e5802517c1092e2a78b96837b06f4521423d81222a742a48aa2844b02440238a79171216540128b9683d3196c0d886f5102218cc20e9297011e0aac9bf9026834327ac54e8a8114b205741ca418b81f64612076ca8d13c502961d6835a8127024c0768b188127011c04880a5031603b47b881e912a2024c5da857d09be169a049c8191f46205c7ce89511ee216445458b6f0c1215f48e4887316922ef436481710a4614940d0850308c2024c276824a83d303b45e481e9012203b47b8802283d303b40c5895081db08f412a80a5044a05c40f4859107e6067c2ca874901da16542be87b710aa169c36484db09be148c0d0826d15f103b60f4819f082a16540c580ec847b20843f181e9012217dc53042258122062c0f4825514c210541f993150b2a0fcc3a484150442036c21987db1f46089411e91c9165508f60238b05033a15241678048844b10542ca80ed8afa03b20f4c2250b2a105412a88130fb23e7411080db07de1d240c581e90092008c3c584df0b3e2f74a038b4e83d308942ca841504aa204c3ec8f9d0442036c1f78749014a164411e8171088e0dfc26d84df0d9214942918001169e11840f4423d844a09542a48415047a111a12ac18b014a07cc12a895f0c4e06dc02442558316011c4a58225082a1b441bf4225855202940f98091044a189c54e4225844a0954048892b06160972154c0910ead0896048822484ab062c12a426d8cee092a12ec57d0122169c41087e304b9062e0528113a85242d4277818a814b029408981cf04d909ce122877484db011c5de943d16dd028627780a0847f0674a068b448227029451940e38c560ba2052c26d01c608fc2ca80a501b610541108f9d0fb222ac3bf8113008e24cc1d6892284db08fc2ca80a501b610541108f9d28b508fe048823f14c1097633a8a58847f024408980e3008e09cc490411381c60294089859501b6) (ReplayFast.packedGroup 6 0x7d42768591006a005c012846a802f007c00b8025134902f601280bf1209002600f802503ea2d8c0888a150012084c5ae862701790026012801f022228542d1800903ea024c00182f5128a164c2a48b570002404c10e820308c617245a4411183ea005c4d285510aae2d743138b5681c713b42d181f5220611e406a40678976118c03340d586b21644000888b08ee15dc350850704b1021e276866304a5019e00080e2806b08949ef800101c6034c3764025810e019c086801f004a00d2043c845006900960fa802480cf019c00f80350aae021c21581cd03ea189c23840879a6e257a033c087003e002401a8067003e002401a857d0aae035400f80090b4603e435b84ef0142134c30f880b044e103c0078a490ff62f0a06acbbd0f92290a043c087006a007c0fa81410049021e00f80350aae05044af40678afa246c3e48950806b007c00481f5033a00d44be943d13a6019c01a82ea80cf189c4ec4035803e00241a28093006a100c03394370b1a100c21081f50b46172417d822b02ea0354231817709864f341624067810e000c00f80350126100c00482f50a92164c1fc857d033a0d145218ae9233e50dc5f484e30b4e060c40c864d05ca0b243df84c30aca3ed40338ba0810f007c01a800900064f4c497894f00cf1d8499540358006024c17a8593003e00241fc857d033a00d420981111012051c56687db09be019c51d824517b9019e209837f0d9e1b341fc88090fb61da4001809305ea164c2be86ef0fc61f6456681470a92021c47680671485044600181b6806b000c049803503f9019e0f788bf19b6056c0a98351015a045408887cd053e195c41b8729104612a4134846d0ac614b4033419d803e07d40ce81bb03b6003c2ae83db13b1076e31382eb0091067600f800902da274c2a491c913b221b40cf87e3203627120a3c4130e45007e0a3801f000626242ab8a9d014215445514147828e007c001846882b302844bb41478836007c001814703ee003c0ce81ff03b6003c001846703f22e0c5b7872102b107fe00189ad13b250f405089d283ef007c0018147033a07dc2a8841b0006119c34081f98b2a19e43b38f9d0ab6088406d800106ee2f5a0fbc003135a277ca1e84ef13a6112c4ec89cd17ee189a0cec41b003e000c0a3819d0aa207dc52485570142290a0fbc57d03e6479c182864d03f21abc0fb8627178507e62be86ef16dd07de2be85570d5e2ef20cec57d0836000c4be91e7060a271432686ee8143189c0fb83e701420dda085c6270f69007e00f848501260bd400f81fe804b154422b401f804a007c10c819d0426012417a862709da042c655869125dd0676126819d0432095400f410b8c4e13b49ad881d03f201d4085425591621dd42c6844b009214042be85f3040d093610c823f84d6244a10cc09305ea0b1c0db809305ea067400f80251162153c3ba8245147506de04981b705e906760f9801f08ae05a67cb80930895007e10c801f020302f450a401f820208642be88b10d321dd426f8bd11f4615242ab801f05ea024c0b491c912d9040610c819d020108be2cf800128aa0e0210cc16d08cd009610c82f5012600942424219804a07fe2a78a94833b1bec00f402583fe00942ca8b63033a2d5c10c82f516ba2c0428883e5142908660ff82c6842715444d2419d89c606742ca857b0d45083646d804883ff009410681ff0afe15ec5278be90376083e10c89de83ff07fc34c420d85a20092103c6c712f900962ca8967036e0bd449e802512b1080e2be84e30f96169a0f0c3af0afa0fb42ca841524921abc3f0864d0fae505c2d34017802e024a0ddcfff012505b67cb8092817f0bd4049401783760584214816d002e02fa0ddc38f03c20f54205820b04ee10d20b6c5a302da058421481bb055d019691a824d035601920e7d0a322f2084a0e0c29d096904f61fb834504821efc103813c8347428c8bc820c827b1dac5db413381f60b3a02fc4f50ef603ec33b8622809f000c4d2400f8896000e049800f00060c6c201843d07aa0f5c20780cf05a60b6402f8595009e508409984db026a036c98f82208267024c001831b09de3a32027c00f00be024c001831b080610f41eb80cf05b2103c2bf838d0272036c027405f8126000c18d8403286e2a5404980030636100c21e83d7019e0b6490082d3054e00448d5854f003d016e2c6831b080610f41ea816f07ae033c16982a700221672001c09304da024c015805b0006017c2ca800f0afe021c086813d0b4e0d3c099801f09ba133c5d6413d87fe16540f7881710323e743b4823f1aa6336c20d8031046a087c107822082672eec2aa8bb280b7073c001c05f082a003c1f885950afe07bc043810d0ff23e3c110805b117e10cc09e87d90fb608d43b481910406359c00186d2817b0674a1e8b5680bf069c02f8a8a80d70a0c38d405f801e069c049805f062202f4150806a817b017c0498311034e0b5c317944480d702f4035801e80bf024c136809300be003c09981a3150a09c42a4801e8347024c02f81331912189c541854f150d04ce277809300be04cc00780930346070480d87db0586031453841c18826024c0078345203607043ed864d107e1efc89a41a383460672099c00f0126322402f857f288a189c015864d0266164c41686ee826715fca2b886b10da1f5c3f185a72036))))) (q (q (q (ReplayFast.packedGroup 6 0xc509417180062d620b6c003168d05a60018a4a82b3000c5f2414f80062fba0a4c00312ad051e9a9820482770fcc1d9924882670f2c85d4115800629345d48b87073e2f9a088c00316c1041e6068e9a81fb033c365402f80c6000c2288b870006114407e81a701d600bc0808107021500be001867f0e4e293400191890b0a373c08880fb166a4efc0174111800646242c28dcf021a042c0af88f503222d82085c003154d041e0018beb08722ea2080c003149903f6001845117de000c0758b8715e600ac0df945d166903b677e88571e49035622880290092019400185910af213b401480490b3e07cc00f822f000202447a2888b0a0e08e431d90e90d4211e410b40d380062e1c8e48be6817f000c58b946916d902f600187f0813f16642b4409180062f6a014cee308a2000c5c380090052107c22d8003012200a493c809f016216447f689550156054404980b3074647740f4865317c902ce0018b9d1756472432985e28163000c59a409f801240bc0144091801200a4202841f24f214ac817886322e64bf40488093048616447f69429018225540bf81610dfe1b0421f83e1272635f400093570b560f7418684cb0411024e0018af28123000c8178b348053000c00480fd154e000c03186b1000600240a780630a5600a48c480b30126297c52a86f7075a1ab454c946506723b7c35480908127000c0a791890a56165c04988130fb23e7410f92c5031a036c211867709da13544298e428127000c0598b348053000c0318579000600244b18f971276024c36489570e4e00a2049c003029e247c20a901f075a24b2048c13b02e213b49f880d30d4216ac0d6400988a20022044c003013d002600480478006005404f8024802b000c5c34009802a011c8ef8003154e00248e7800301122d82004c45100060224004842b0af2250a044c0090122473c044800901223ffc215832902e23f7405583f9002e10540f88e2108661f6c1a6893c8123165c1fc8749004902262288003001202243f58b5281130024044859707f21d22044c451000600244ad80891285022e0f883f906620f243fa4089a39221b43f180b11259002600491df008d00260238063080a1c848b98008801f000c007406380062f1a023c45100062a9c0018b610006009402392790af1011e001802501be165c1fc8f970076013c8e488611f3a1fd45d4841d008d013e0018be6808f000c20d81f110c221b47ce87af0446063417387d5053a2cd201dc0030af100960018964802f165c3a4400f8d3e2c42004c00312ca2a9c5b0871715e62ea406f806280070024116804f0012011c2278407001e022418988470eea1f6c8d38003004a2a2a001c04f0076005c00180470012113c95b894f0efe2e3a044c00f009e011c01d8009089e169400180170b261c9c6558cad1f8e02244908aa915160bdc36c4089809e011c01d8009089e16940018727195632b47e3800f0afa005c04482f70efe14f44a74089809e00ec00b8003008e002422789511792063c5c7400f809e00ec00b80030012011c227800f123627ac51984150d49021e03480270c761ad2027c0870006013c4d6855716fe15440508b82810f021c0278692810f021c0048093086e022404380090126013c4a58b6f0efe400453c4089809e003c5114087810e013c007894b14462e244d692ad074e2c2a043c0170b26021c0048093061e100c2be804f001e252c5118b89108e138c91e4087801e013c004894b14462dbc3bf822d14f1013e02780870aa2156c04480a117ad02264228087809e021c05080030cb1021e043943d009e000c4e94087809e021c2ad85570aa2003c04480a1146d02260078a34810f013c0078003010e25cc2a78158810f000c007856b12e9013e0278009010e022422582f50092022c02584668117436c956820e8113013c11f4087801e081a027c04f0afe005c2a78593012600240db8087061e100c423864f1032169c2718bdc810f06dc02780170a9e164c0048093176a1dfc1018a9520022f72027c0170a9e003c51d40238352110c0e4400f801e022c34080090046003c027847c80470424007802308560ebc2d287271d49013e007804f019a008c2c881e0809f008c0078009009e1e4c00f8048809f003c02780230f2607cc085404f801e008c2ab87930856164402780cd03c1013e007859101160bd419681a301da2caa00fc1f30cee007a01ac3b11ccd008e00480231072013a011c04f23ce003c2ab81cd03e600d40b485db05ea067c3138be916560ee40114035a3ce003c0e681f3006a257a027c00f0aae2ef40e681f3006b05a431385da801f05b40078989045a0022007c16d001e00d44e286b30f1500d6007816d0b2a164401d89ad0012101401a89a10046277c18b8721132a073ca37403582da00ec4d683f9001e002415180b3061e4b0c4ef864d09c60b32012ca81208e2962007c0250006479c00489c5001e27642298989082a15f401a89a11b9e04cc4ef4035801216440f980890292001411d400f801e00960b68912803f167c9ad810701a9005e049800305e9002601a8009003e07d400b803708ad005e00b8025020100d601a81cd004a084a01ac0350012007c2d1802503ea26940438092806b00d4012801f009e043417a80911349013e012804f017900d6012854916ad005e004801f0b46) (ReplayFast.packedGroup 6 0x97205dc407017645ec105827d00de444207ac31100060ecc7cb92ab0fb21f6c7ce8fa31fee09643fb927505060a52028c149043d00b60a48311063600b422884ef019e3e5c10c823f059207fc0988585082603d4377864d226a511439c883500a2099a016c4510059030e20a893880a340a47c585b0805b05f4061814302920c7c188831b005900ce0e4819d000624e2016c727005a1b7436f83670a3a225c02890250c7a1864019402d8e0a00b4385417d80ae050a019c72702fa00cc0c14143829203ac8d8859b09e6050c0c280c282b3074c0ec81d11ab9052622880128233121c08c8499090236ca08ccdad091a3db2063c70113d902f620a9315258d02ce326884e80ab02c48e78b36806b4ea43a6827a800b044402a8093061e02c401a8317062a02240028b89044e194c95681b724f20464434873d27fe0c4a002c317029e00d400282431cce0e8c05992ad020102ce10f831724f202f49fd80b2817b0c540148591009225540b080c7087d00d61878315062e001414c843b029202241168253017a00d20a4c07f042a05645fd814882b3073404c4149839a2ff41338d6b05e2075417c8d5c82332e242b08224811f067431881e080ab044418a8024800b0c5c1878055214645dc8bc904102320a6421d92fd000a023c0c7820702d22e2405a814902ba51940ac418fa2b2023c820917922ee090432981bf0472519410182110da235640ae82911c5905266e68dcb05223522047c1910ca607a2002c317061e0154820917723ea063c0c8831702320a64187805523ea10ec8bc9041011e0524002418f9aea3a841488ebe800b47d464f904122f245dc00281e905a20a1c0f1825705da0e420a4d2fd208245dc8fa8149050e4ab40ce4149a3ea327c97e904122f2001412b82ed07224ab40f1821882330c3c18b83150232085c32982c48233015418a822f031e0c3c8ac904122f245dc8fa8005050e095c17681191eca38bc1ab8f888233327c21d808f0722078c0bb405584820c5c18a830f083e015404482c5042e194c1fe8c9f023206a48c6829f0b021c6c43487ab05760ae4055829b06ca18d208cc31501120c5c162830f042e063c02a90690482194c93a88690f561cf415d80ab097e136c346862b029101560448317061e03f42fa83150c9a4fd48fd800d226600140c7805502320bcc93793c88233107c08c80fd03860c34181827a82df015c07541659f4a49d20b1ce231ad604e69c7940a813f00a404f804881fb16e488640d1857e1b6c0a6403f807e00f431a408f9d4235d40eb8e24811b0f8c031405b86de02ac37940519d823a946bd8ead0522127c0c1402b87460842009c0bb019e03f4046808f034a016c2de85cb0682058c01580d124221c94009402b817603f40d2805b0a161c340678051191200ac09c81630aee02342e585c5022613bc23f85b1005e100c83f843c82c7069428585bd011e159490f901902ca1b54291405b80a2033c277805b0cba4a840b1405b81fa023c09c8051019e044c2dc816f243e1ae480c81b500b600ba0b7c0bb09de03f4047856702de033c02881390b72096c089802f080618b4169416f88ee151c30e881c81fb014407e4163991213bc1bd865d019e072c25f413980a2033c2778139017606947cd81630176033c02891ed01ea023c28d816e82c70974027854b0121014606784ef017603ac028817302c60694125813080a303ac02881a7049e101c18d8311019e13bc05d82c103da04c46f784d3011a023c2b782fc83db04840f6424f880e033c277833706d20b2c1278739222204846fd824a80a30144165834a80a303ac20380cf09de02ec147813105de03d4028861506990a3e046808f051e0d3628d836885df0c7c8aa8311063640a439382ef01250d2e1a584ef019e02eca2284bf2542134c0988135034a15cc7cd80ea86970d2c27780cf114d072e41a81ca869703d405d80eb0c2a13bca2280cf0b6a4a921a3c08d20550d0e2cb81950d7904ce1eb94230265000e001930e8673000ca1f433580061caa196c0030e2d03ae00180ea8653000c323432380061032189c0030739001e00180068617000c4ea429980060a62182c003278d0bee001918885ef000ca2f42f58006513a175c00328610ba6001921685cf000c6c442e380064f5216ec00325c50b6e0018ba285b3000c46942d780062612168c003133d0b3e001894c859b000c53442c98006268a163c00311e90b1600189628587000c5ef42bf80062d02157c00314510aa60018b68854f000c5c542a180062ea214fc00312b50a560018a9884ef000c4e7427180062e72137c003177109b60018b5284d7000c522426980062efa12ec00317d5096600189e884ab000c53e4253800629d2126c003151108fe00189c08477000c5d8423980062c22117c0031291089e00189a8844b000c5bd422380062db2110c0031369087e00189dc843b000c4ed4219800625e210bc0031275084e0018b10841f000c52f420980062c5a103c0031665080e0018b2683ff000c4c841fd80062baa0fcc003158907de0018ab883d3000c55941e1800629520edc003159507260018ad2837f000c50341bb800628ba0dbc003143d06b60018a3e8353000c48c419f80062b920cec00313ed06460018af0831f000c496418380062b720bfc00309cd05de001891082eb)) (q (ReplayFast.packedGroup 6 0x3a418c82e905ba10bc3ef879d0fb63e8c3b480b1065a040410f858524ea09e404281dc83670c84031417984de0a543cf82c2823f10942e0833f0aca08ac7d581b3023e05e20e1c26722fa42920dfcf41030a3cea0dbcf3703063cea0c7c18f1e65024624e8090836b18ac04841ab89360242041c083012106a62708090834f128c04841918a9602420c7c48f0121063624680908317122c0484185891202420c1c48301210606250809080cf1634033417d866e2b8a045c419011504662cf811880130b7c00440d5821a03520bbc5ed20bd01360268519203105d61fe83c2803300640c040118022502a0b4c9b7213d059e24a809082c7094c16b867104b105762c085850359052e1ff88951f95052619280030655051e298852f1ca9050e72985331e7902060408090808b3d0c0228f430d0a1a1c7a740118022006404b41398a0a117c85f413181220204156808903f6073408681550262355c88b8d4a8263353409c8dc8825f166c8ea412da0d22b8a042c0850121017607c805d047d040e15281028087010c048403380660242095c7a70ed2051a093c29327b21e9c3cc40799c0a01e46ee4121833a06dc121904105be4b440798ed28237001416f8449012a13b4193409188a2024208bc015009e057408040f981f20ecc1d8822281f307241d781f881ef03dc10c822702ba09da07bc33901f206da025c089002a03dc086879306ba0124025804e81ef03d4088810d075e0fb43cf80490b3e105448087df0eb61f647ce80df0c12157c3fd810103e602440408117023602ac26d86370b22490456a40f58112005204ac013004a048404980f5012a03dc002830f0542042c13080df024e4cb207bcf97012a03d40498121080604ac20f82a302160a8400a810102460e8c4238ce319ca1dd41f492b701ee3d1412e412b812a0a8408880930026009409080f5012a042c13080df1c22049e1d18014812b024c0098025012a049c6b580830121025600980f5205e042c04a8127215637e2093cf97020203d40858121002a100c8e68005205e004c01293630092504c9ba40f58242024c07a80148247163419140f58842168c115818d045a4f4c07a8013004a100c3909437029e001409183a30541048e091862b0121048e17182a1065a0244198838701060a5c3e241218026039207ac0f5020b004c01240f5a33e0a62079c2af04c205d2074c3f307fa0822073c0e704460fc40db40e787da0fdc0dd400f801e0aa2071c2b723021e9204ac02501be044203fc3b100fe058a039c331060a475a00ec315216240bc04983150bb201cc00e80e901c6025410f40e3837a04ac7334095862a176400e807301d20e141c9812b1cce45e4850407380e60c5481785d9002a06f4049945d016101ce18a809b205e107c3f285d90e4201a410f83b1002901167a486831e95007618a818b062a007404d403d844e0b44289821c803b0c54039809508461f942ec9201079a0f441e98403072e0e64180872d01520074071804501e600f407380f504722e243298e911cca1a3c09540f58762399c711824302aa282a073c22728ba0b4201ec72d0d361a5409b8135007a21dc09580e681e71c8403440e386aa0aac0d2812e803b13e409a83090296162400e40a79e563b5c1468f48812b108c079407385fe448a034c1e903fe06740fc93af0321019603184130221009e03984ed00ca16442d081f50002038c44585770cde19cc2838069004e0254053407380ca18c401d80f480cb48ec082807300ca07d411681210c4e034413893972656067a090d43d04321b6c15740d18592034413641198cbe1a9c034410580e6005207cc157044903d607a8141023203d469b806301f241cc0398065020a01ac09082190442087401b83a10662475c13b412180d619c40b482af0db600dc0d6411981ea34dc03180f920e60baa082c06b036e0aa41138b890752104401b87f7044903d6032817700e608bc0fa923b059e189c36d829e80e703940398d3700c603e4839806505d601ac080821f0542053c1d487f7006e013a072c0890049025623286ea80db02549ab920e80cb48d40d581eb03ce03fc158810500da0194a39871c817709840a640b785320092035c06b1a6e018a035c0bb082602dc078806b016102de0808057016d032e02b8174817708b408840b988260a7414480b8816f03ac69b822d00d619fc39382811ea2027632980b080d734dc33f872700063a6202ec227075a07fa028c0031fbd010e02184a3094212246d940438fde129c2488f7c806704642438497094900b680784070196082c0b3824b017604c2001c451005a0484093807d02920c7c188831b055a04340288003042a47c439a82e925a21c9c0c680331bb63a146ff83bd00ba02743ee80e50eca1d540ef874f016d00ce968816d03924cf41534003863600b40968127024203ac05d8051062200cc021816d02ea0ecc00185850dde1fdc326944504d900ce18d83110392067401980030b0a1bbc0ab864d288a067a021c31b005a010c126841b063604b4093812101d602ec0dd858507fe014407a82691fee0d0c3ba826f1f4601aa07ac31b00a2028413785590475010e0a4802d025a049c09080eb0176014418883b3000603d40a1806f02463f9404b8043097e199435f412384d6048c3fb864d288a0b0a0a1c4d30b3e) (ReplayFast.packedGroup 6 0x47c407240d9a3e20092033d1f1004a00ec276866310b6019c191405582020bec02a80d9004a004c2c2801f0ff6005206cc05501b20bec01d810107e210cc06187db048a045a06cc2fb02020fc41298163287a004c54e80250076035e122935880ab040407280cf09de08dc07280031912004c17d8055003e024c0bc83b30c4e1fdc02740c782aa03d205ec2df000a21d205ccd37004902ce0358441029d02ae201802500064732052c14f008e217a047c2430bfd022e035808b039a0c2c001808f04aa02941918a9d02ae15143268653041e033c89b81e1059a4e5c46c40a580d60734050830a811f064c150408b855e064c12c405786161d12026cfb924ea4abc06c401f88a2087a00bc08b138a005c4d0821f07e650943ed859b09d6175c4be81f327364d3406b8665009a402200bc08f13be007c4d2808b138a26541f7821f014a25f402b8913002e09244ec40a5803e269404589c5099a087a02bc08b138a087c0668057135a0eb405980b8811f007c4d2808b138a26543298125105e25f44898057135a0eb405c401f8116271420a821f011e244c00f89df0ca6373c5af855f0fbe3e8439e859b09d6036c26b866903521a2a00fc08b138a0fbc10f94250fb6166c2eb940712fa036c00f80bd13b1023e10f808b138a1054047897d024a04bc4ef40918b0a0fbc20a94250dde1f6c3268769188e02ac15a84bf155e3992047c08b138a2654156821f0b12033402b8637034626b40a882431cca0c644ef8653131a1f6c3d387bd0149022e2d4821e810b06dc0d5818e80f3026c0638f98805300a4024407580ea069c0b38d9480eb36640488f3480df16a40014055818a1dd2023c321008e16bc01240478b5e00260028009053a0c74058400980aa01d4023831d062e0c8403793d300120c74058804700aa0fe40028085020101be02a8075008e0d1418e8317064201e4004806f09da51c2037c31d000a011c03a805501160fe41a283170e42020c03781c3010a0482041d2d10e9a09d2037c5df04250026002800900920d142c8895502c210fc0d78405039e042c0f580df2156046c0378e6d030a382203cc08b062e18c43b0807903de03cc6404079863a02c4318808b00aa011c1fc8005062e01e407982af082e0cc41d19181289a1e5c3d287b105264f6408783ea80f318c400282e3063a011c1a283f9000a015405a82b70f4a46043d6873f22fe09c4a328585040a0b643d4879b0f5e022c19083490f9a0994199835102ea195432885b70106049c131873701ba01e46bf408b80aa01d402383f9000a0c740f4829d011608549e9808f03b607bc05a80e28117001418e81e9053a015403a804707f20d1418b832103c207c420d80df0e42022c202927922e6067c19a86d10f9a1e943dd82b706be02ac05a81510c6a0672045c1e9033a161405a834927d1015602a809280eb01d42c88955000a01d431880e905ae037c0ff8047063a0b44121829d080a0d142c881cf062e0c8404c805b0dca35440c3820d011615c411040e98e42016c190809900ea10140238da707620e948b981da80eb1c84023831d00ea06740f481ff019702d4098407580ea01560238243063a19fc02a4085816a4f6499392ae80eb011c1a2831d0642026402d8d6528ca45e407b8d5a80b7020c04081fe808f0c84023400380ea053c1908063000601d40a7832101d203ac042831900b6032c20984330fb61da40b78101276a087a065c1f702da0b241d980cb25ca4ed202dc075029e0c6408880eb00ea053c190800300b605440a48ee301d2104c21987db0ed2354c080405b80ea053c1908063000603ac042858100ea053c27d832101d23b8c094829d0632019402d8100829301d40d9814e80b71bbc21993eb0c9a1f6c364805b025504a600180b080eb000c04e8003016204a403582e7025205bc001814b010a160438d8861029201ac07582f7053a1f34197807510d61cfc08093b3043d01d620085810e3621a43d591e1015611cc120836906d613bc04991e902e6143c3348fb3097a3914a2080750d2d052616f867f029104a6001808502de00140d6806b059a093412c820f1f9621ac39f93b505ae21a439e81a10ca603ac0e2874706520cdc0949393036a059434484db0cd203ec56741c580d60bec12641ad800605bc0a580850b0203ac0d68415284a1bbc6e793eb0fb6193450586c90ed2030c6b38151015613bc9be84be835b001403141a183d207240f081250339052e1ff83fd14150216042811f8142013a042c14b010a053c03580eb0006047c399826f1dc6068208fc14b023e02140a7806b061607141748e36829700140758401010a053c035800305ce013c8c686df05ee06b4120836b065e02c40a58100823f02140a780eb0006047c002804f231a100419b86df06d609040d6c101232e02c208fc0eb010a053c0358003023e018c0a781a10e6604040e5841503c2083c16b83b31585068610181ad024a0a52042c0eb00060c8418c8085023e47c40d041cb87e610cc3ed87690dbe16143778d530466336a0ddc0310c25068603281a104de09a412681bb0e6608fc1398e6883430fcc0328433009e0804080417984ba042c0888ff7043d047e0758003231a068408f826f033e09dc07483b302f102160758085231a013a042c00301d60214399804e810b06cc04980030642))) (q (q (ReplayFast.packedGroup 6 0x14012801d00c5002e00480010216087c049813b0fb63e8c1f983b30f3e097401d800b002a034c338805a8017003c00280250676002a007c005004a000c00484f509924e541968e7a80131c9c00b4007800a0412000c001000a00941168007001e0194035814f09ea008c001809902020ffc004801b01264134781802700ce03143ed843100c5006e7fc92d1008500260008005004a01ac0a784f5004608b400180090f8e46e47fc92d1015e1ad2004c005004a001c00780230002000c17481e501264f0c826801300cd00060028025045a001c007802322fa000417481e5001206440028025000e003c116802322fa0ba4035814f0c72000c00b86ff0d2a018c00d826d04e24c1c0cf401b89ea000c39986d70dd2021a00bc005004a000c74c400180020014012806b029e13d474e4001830a069c0b38d6b000e00040fa8017020e1dcc8858bd31ea9005e0028025000605dc791400f80064f72004c023000a0094116800304d20b6c0b8930703f9001e0038005004a01ac335814e800f02640028025002e001c013802e800f0014012822d002e008c182806b029e13d40018f27001217fc06e800f01da4dbc0038e10801300240fc400f845a008c04c81010b0a02fc00782dd0ff602ec0fc4017800a02e2004c023013204042c283ff03de08b40f481db03ee07fc14e9442800b00140048063000a043400b8089007600a418283f3085a1f6c3b48fa301ea006c025801f01aa04042c28d531f721b241a8813d05c9006e07a8029000a19fc1f9803b01120c1421687db1f461da43ec87c1021a005c163810b05420264080803703de354c66d92af24ea3ee400f80a30042056c05685dd0d9a0124321801b0dce0132014c03f01aa040401d8028807f008c002801f0096042a01dc2fb00460baa014c3f3000a043406b801680371da46a981ef02a600841c4838b0c86018432b883b0e610016002801f0076015c00d803b05320014086810100fa00a403f81eb0e0600fc7f6843f08f2150c03686ff095e021200dc03b01ea0d14086801b020200ec02bc095029e4ab4058401b880a49e400d404781863992002c03b0102011c02b8005021602240e680911c42008c21081c71de100160028057008e03d4080810d0102012412387670f82042c01182a1032e0eac04940578112011c07a8091020204340408049039a08540ca8057000a16143c440579c6a05a47104047810207343188047011a015a040c0270216020437a81cd013e0244080859f01120c8c09193370a021b24284409f807602360238862810300ec044801505420cc41d2819305ea07c436d83f9009e020417087cd0222001414d841f04bd02063b3824700b70f940804047808e01f4086805b057901f6023810d013d011e7cb804680b7043402d80290102007a02dc07d0b52016a03ecfed01821014406807d047901fe2cf8029003d006e7f68a7b101a03040a29087003606bc014405380a618cc03f865a80a702340d884f300a640fa046c65b011a02949b1842324c5029605283dd067a24dc0d2408d811a107421e83cd24c5023632d800301190296012803b1006005a046c63300ff11e49069296808f000c0028047139101ce039816703563d02039cf3503023cda011c02300e618c40468095003e0f1c059802501ea024403f8092811b008c31881010162029403592ad004900de080867101e9008e05b8109011a00dc011802507e6019421987db01c21da495780b0806f02dc01b8072804702dc03980990046088c01b80e48047023405b8073004600dc0808209047e032c012408d816e01cc21286630b46216c276822b01fe14ec0dc4023804601cc0b585f9016e00a402a808c8047008c039816b01ca17e401480e70202009406880b50161034666d87690fb61db43d5858500ca00540318111016210b41df81c08047008c039c0d100e602de0a7806b0e4e02da068c073029e01ac0728631064501ce06c810d002e0026004885e802f009407a80df00e6034400b923b0a99037e06f804e81c3026408040df80e60d7410f40d1802e03940398063045a0a8406893cb009d01ce072801501ca009406a80df020203841378073054d038606f80e5004a035408a40df81d2039401280d50202037c2c180e3044605347ca80e081bf0404137826d02ba3e5406f40e3804a035407140e9a62e005e07280170645038ea1e8100802f018c01280d502160094025801681c3015411c40df80aa080a04cc141013103760ff822704860b42063c147028502667cb85e501ba18c404c802500b6031a06ec6310782035401240c79c7635a2061c0b10126090c00a40af896e00ca048c0c7020101c60018e90808b1ad4022814e80df3ce40c18f3e800711440014067a08245b4081916a80a715942b39118807301bc8a740318dea4072005c10100aa037400580e50b0a0bec1a283f106ea07bc16380b102160974a2d815f1f3a4b1495a819b033200c4088901b053a03849f580c30fb61f34364812b0d7606ea018c4f500060242005c0e50006022406e82fb068a04041f8803101e2516c0a7800b02f500c602a80b0801713d40f782350b0a0dd43b48fa31aa6336c7dc871b02a200c405782b505661b240c48e650f9a01c409f86bb0f421d0c3f38801001600e40bf80531e6a405c2fd80ef0451015602a806701bb) (ReplayFast.packedGroup 5 0x5408880b128da024a009c019003e040400280250026003c04a91e3004e003400280250006076c10982a9070a095ca2e4027800a0094001802728ca011a013c0c301260054015804e8027001401280130126003400280250006020c82680671e0500660068017029e00140128003001e007c04a8019004e4e5c049904d1e0644cc0da8f48804f00640028025002e003c04a800d0006478c0de8093070a029c07e80348033005c0078095013a053a006c02f004e186c0028025000600a4006841d003a40ac98587e50076006430d930b2406056400f403b90621bfc474400d8052009c0028025000645f4a08841f00761fa401e8f99001900f600b8005004a000c2f484590ccd0036013861b04f6003401d912b00ee2e540178017000a0094001801900d2056401e403b804e186c13d800d22fa00a40028025089e033c08e4037800a009400191a7001d00be0028025005e03ec0178ad1004d00be013861b000a0094001802f068e13bc09b402f805e00ce0028025003a005c01d402f804e186c01a4027805200140128003004e00dc3c8809b0dfe005c8a7802f012a17840208097205a42bc12880328077000c9a74037805200dc0178005015500de01b802f001e100c0138005004a000c02880cf026500de0078005004a000c03c4033800a0094001837d018e0b6a018c0170e4d00be013916d000a009400180291cca01e4061402d800a479c0124029802e0022013c093000a00940018e7b1d0e0a146b4401b800604da00bc017000a0094335801b001e0014012801b002e13d4016805500c5005e00d8017000a009427a8003004e003c0498029271600bc01890290066016401b92030c4204640224037888a062c0c68d9a806713d4001863915a2480c09b4031866e201c01883cb1c6204b41188074805f4d8c017880700663c0c02090ae8053001401284f5000600a48348073006741a48b68074805f41a4814802f006644ac0069024805f2df48b540298126005c002802509ea000c7328029051a00dc81481bf002e00dc0028025000613d40178ad1026d00de002802500063994014809304fe0a2c8268d87005f006c00b8027001e0cdc0008639225a480c01780370dfa14e401d83cb02f900ee0028025000601ba01bc36f22de0f62017c6ff0e0216fa014c005004a000c74340278036005c0028025001e009c00d805d005e00a400d8017000a00940018209011e088a017c01b001500a600d81c90016005c00d8005001e0094013d363022600ba011d1e702010086000810b002a057c16a401b800a16b40124017800a0094264801700a6001402f8024802f0014012801d0016)) (q (ReplayFast.packedGroup 3 0x4605e8037001b005c0a7809d000a0094277801901f6000c09a8005004a000c00c800d006621d4007400d800a009400b801f01fa13bc001801901f6001c006814f00220c1c79684d500f603e400e827a8023005c0028025019a0c8c064801f096e12e42778019015203ec00381cd1fc2006c2f881390022149a00dc005004a03ec00d401f800a01c40124019805200b408080b1002e053c00381cd000200140128fcb0ca621842a28f9d02ae047c0bc40138002042a003c01f000e00140898024800f004c00f80190062001c0068017029e00040028025000606840da8f4c8033040400b814f000a009400e80950072) (q (ReplayFast.packedGroup 2 0x340048005004a12b40808003000e091c00a40098026001c0e68001001e0c2c17a8003000e001401280210045000e00b8009000a009427791e7020200340678011000e005c0a780010006014409a914f07aa103c06d808b003600640f0401b801a101c98f821a8033001c0008005004a000c166933104a9) (ReplayFast.packedGroup 1 0x8a200a40018005004a479c1918005004a028400381cd000210ac005400180c6002400381cd00020014012801d001a1d9c7ce8178801b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30945 : (runProg 6 (evenMask 217) (s30945,get4 s30945 0) p30945).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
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
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4585 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6297 := (m.poolC false [15, 18] [12] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h24 h44 h62 h63 h64 h80 h84 h92 h100 h102 h103 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s30945 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3689,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z694 u16 16),(R Z5092 u100 100),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1527 93),Z5976,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2576 49),Z7082,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z159,Z4097,Z159,Z159⟩,⟨Z992,(R (R Z5257 u63 63) u127 127),Z992,Z992⟩,⟨Z1819,(R (R Z6297 u16 16) u80 80),Z1819,Z1819⟩,⟨Z2841,(R (R Z7417 u16 16) u80 80),Z2841,Z2841⟩⟩,⟨⟨(R u103 Z342 103),(R Z4735 u84 84),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1193,(R (R Z5430 u63 63) u127 127),Z1193,Z1193⟩,⟨(R u109 Z2110 109),(R Z6512 u92 92),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z3089 124),(R Z7570 u24 24),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z506,Z4925,Z506,Z506⟩,⟨Z1374,Z5639,Z1374,Z1374⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6800,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3489,(R Z7790 u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3764,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z748 u16 16),Z5123,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1582 93),Z6022,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2614 113),(R (R (R Z7190 u16 16) u24 24) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4262 u84 84),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1065,Z5299,Z1065,Z1065⟩,⟨(R u44 Z1835 44),(R (R Z6332 u16 16) u80 80),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2877,(R (R (R Z7439 u16 16) u80 80) u92 92),Z2877,Z2877⟩⟩,⟨⟨Z385,(R (R Z4783 u63 63) u127 127),Z385,Z385⟩,⟨Z1247,(R Z5469 u100 100),Z1247,Z1247⟩,⟨(R Z2184 u108 108),Z6572,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u124 Z3308 124),(R Z7631 u64 64),(R u124 Z3308 124),(R u124 Z3308 124)⟩⟩,⟨⟨Z539,(R (R Z4965 u63 63) u127 127),Z539,Z539⟩,⟨Z1414,(R (R Z5692 u63 63) u127 127),Z1414,Z1414⟩,⟨(R u109 Z2421 109),(R Z6833 u92 92),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3818,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z883,Z5174,Z883,Z883⟩,⟨(R (R Z1655 u80 80) u92 92),(R Z6126 u92 92),(R (R Z1655 u80 80) u92 92),(R (R Z1655 u80 80) u92 92)⟩,⟨(R u49 Z2687 49),Z7307,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u102 Z282 102),Z4350,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1122,(R Z5345 u84 84),Z1122,Z1122⟩,⟨(R u102 (R Z1974 u101 101) 102),Z6378,(R u102 (R Z1974 u101 101) 102),(R u102 (R Z1974 u101 101) 102)⟩,⟨(R u113 Z2933 113),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u1 Z420 1),Z4814,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u93 Z1299 93),Z5527,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2238 u108 108),Z6692,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3339,(R Z7661 u24 24),Z3339,Z3339⟩⟩,⟨⟨Z559,Z5007,Z559,Z559⟩,⟨(R u29 Z1470 29),Z5739,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u113 Z2510 113),(R Z6877 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3873,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z941,(R (R Z5221 u63 63) u127 127),Z941,Z941⟩,⟨(R u102 Z1755 102),Z6220,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2773,(R Z7391 u64 64),Z2773,Z2773⟩⟩,⟨⟨Z314,(R Z4567 u100 100),Z314,Z314⟩,⟨Z1160,(R (R (R (R Z5381 u63 63) u84 84) u100 100) u127 127),Z1160,Z1160⟩,⟨Z2049,Z6444,Z2049,Z2049⟩,⟨Z2992,Z7522,Z2992,Z2992⟩⟩,⟨⟨Z486,(R (R Z4893 u63 63) u127 127),Z486,Z486⟩,⟨Z1333,(R (R Z5580 u63 63) u127 127),Z1333,Z1333⟩,⟨(R u45 Z2301 45),Z6776,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3424,(R Z7718 u92 92),Z3424,Z3424⟩⟩,⟨⟨Z593,Z5062,Z593,Z593⟩,⟨(R u93 Z1495 93),Z5839,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2529 49),Z6953,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3729,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z715,Z5098,Z715,Z715⟩,⟨(R u93 Z1532 93),(R Z5986 u92 92),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2586 49),Z7086,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z164,Z4130,Z164,Z164⟩,⟨Z999,Z5263,Z999,Z999⟩,⟨(R u44 Z1823 44),(R (R (R Z6302 u16 16) u24 24) u80 80),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R (R Z2862 u24 24) u64 64),(R (R (R Z7424 u16 16) u24 24) u80 80),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R u103 Z346 103),Z4739,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1198,Z5438,Z1198,Z1198⟩,⟨(R u109 Z2122 109),(R Z6524 u92 92),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 (R (R Z3103 u92 92) u108 108) 124),(R Z7578 u92 92),(R u124 (R (R Z3103 u92 92) u108 108) 124),(R u124 (R (R Z3103 u92 92) u108 108) 124)⟩⟩,⟨⟨Z510,(R (R Z4936 u63 63) u127 127),Z510,Z510⟩,⟨Z1382,(R (R Z5649 u63 63) u127 127),Z1382,Z1382⟩,⟨(R u109 (R u102 Z2357 102) 109),(R Z6807 u92 92),(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨Z3496,(R Z7847 u64 64),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z35,Z3771,Z35,Z35⟩,⟨(R Z772 u80 80),Z5133,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1604 u127 127),(R (R Z6042 u16 16) u80 80),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2628,(R (R Z7237 u24 24) u64 64),Z2628,Z2628⟩⟩,⟨⟨(R Z244 u101 101),(R (R Z4276 u84 84) u100 100),(R Z244 u101 101),(R Z244 u101 101)⟩,⟨(R u93 Z1082 93),(R (R Z5309 u63 63) u127 127),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R Z1894 u38 38) u39 39),(R (R (R Z6345 u16 16) u64 64) u80 80),(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,⟨Z2881,(R (R Z7445 u16 16) u80 80),Z2881,Z2881⟩⟩,⟨⟨Z392,(R Z4792 u84 84),Z392,Z392⟩,⟨Z1251,Z5490,Z1251,Z1251⟩,⟨(R Z2188 u108 108),Z6588,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3317,(R (R Z7637 u24 24) u92 92),Z3317,Z3317⟩⟩,⟨⟨Z544,Z4986,Z544,Z544⟩,⟨Z1419,(R (R Z5701 u63 63) u127 127),Z1419,Z1419⟩,⟨(R Z2482 u108 108),Z6839,(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3530⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3829,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z906,(R (R Z5182 u63 63) u127 127),Z906,Z906⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6172,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2720 113),Z7316,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u102 Z286 102),(R (R Z4419 u63 63) u127 127),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1133,(R (R Z5353 u84 84) u100 100),Z1133,Z1133⟩,⟨(R u103 Z2010 103),Z6396,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2946,(R (R (R Z7487 u16 16) u64 64) u80 80),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z446 65),Z4833,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1310,(R (R Z5541 u63 63) u127 127),Z1310,Z1310⟩,⟨(R u44 Z2243 44),Z6714,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3357,(R Z7673 u24 24),Z3357,Z3357⟩⟩,⟨⟨Z563,(R Z5015 u100 100),Z563,Z563⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z5749 u63 63) u127 127),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u113 Z2514 113),(R (R Z6902 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3582⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3877,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z955,Z5230,Z955,Z955⟩,⟨(R Z1762 u100 100),Z6240,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2787,(R (R Z7401 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨(R Z326 u39 39),(R (R (R Z4588 u63 63) u100 100) u127 127),(R Z326 u39 39),(R Z326 u39 39)⟩,⟨(R Z1170 u24 24),(R (R (R Z5402 u63 63) u84 84) u127 127),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R Z2055 u39 39),(R Z6460 u24 24),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R (R Z3021 u60 60) u63 63),(R Z7530 u64 64),(R (R Z3021 u60 60) u63 63),(R (R Z3021 u60 60) u63 63)⟩⟩,⟨⟨Z492,Z4904,Z492,Z492⟩,⟨(R Z1354 u92 92),Z5593,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u109 Z2316 109),(R (R (R Z6781 u16 16) u24 24) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3452,(R (R Z7731 u64 64) u92 92),Z3452,Z3452⟩⟩,⟨⟨(R (R Z615 u92 92) u108 108),Z5068,(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨(R u93 Z1499 93),(R (R Z5849 u63 63) u127 127),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2549 113),(R Z7000 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3739,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z721 u80 80),Z5109,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1554 29),Z5994,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2590 49),(R (R Z7107 u24 24) u92 92),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z188 u84 84),(R Z4190 u84 84),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1009,(R Z5272 u100 100),Z1009,Z1009⟩,⟨(R u44 Z1827 44),(R (R Z6310 u16 16) u80 80),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2868,(R (R (R Z7429 u16 16) u24 24) u80 80),Z2868,Z2868⟩⟩,⟨⟨Z357,Z4746,Z357,Z357⟩,⟨Z1230,Z5449,Z1230,Z1230⟩,⟨(R u44 Z2150 44),Z6540,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u62 Z3175 62),(R (R Z7587 u64 64) u92 92),(R u62 Z3175 62),(R u62 Z3175 62)⟩⟩,⟨⟨Z516,(R Z4947 u84 84),Z516,Z516⟩,⟨Z1403,(R Z5665 u100 100),Z1403,Z1403⟩,⟨(R u109 (R u102 Z2364 102) 109),(R Z6817 u64 64),(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3797,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z5144,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1629 u16 16) u64 64),Z6068,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨Z2651,(R (R Z7293 u16 16) u80 80),Z2651,Z2651⟩⟩,⟨⟨Z258,(R Z4297 u84 84),Z258,Z258⟩,⟨Z1102,(R Z5321 u84 84),Z1102,Z1102⟩,⟨(R u102 Z1965 102),Z6352,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨Z2885,(R (R Z7455 u16 16) u80 80),Z2885,Z2885⟩⟩,⟨⟨(R Z401 u80 80),Z4799,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u29 Z1255 29),(R (R Z5498 u63 63) u127 127),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u44 Z2198 44),Z6624,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3321,(R (R (R Z7642 u24 24) u64 64) u92 92),Z3321,Z3321⟩⟩,⟨⟨Z548,Z4995,Z548,Z548⟩,⟨Z1427,(R Z5712 u100 100),Z1427,Z1427⟩,⟨(R (R Z2487 u80 80) u108 108),Z6848,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,Z3538⟩⟩,⟨⟨⟨Z87,Z3849,Z87,Z87⟩,⟨Z927,(R Z5196 u84 84),Z927,Z927⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6188 u24 24),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u62 Z2743 62),(R (R Z7332 u24 24) u92 92),(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨Z290,Z4490,Z290,Z290⟩,⟨Z1140,(R Z5367 u84 84),Z1140,Z1140⟩,⟨(R u103 (R Z2024 u101 101) 103),(R Z6406 u92 92),(R u103 (R Z2024 u101 101) 103),(R u103 (R Z2024 u101 101) 103)⟩,⟨(R u62 Z2965 62),Z7495,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z459,(R (R Z4858 u63 63) u127 127),Z459,Z459⟩,⟨Z1317,Z5566,Z1317,Z1317⟩,⟨(R u44 Z2249 44),Z6734,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3375,(R (R Z7681 u24 24) u64 64),Z3375,Z3375⟩⟩,⟨⟨(R u44 Z569 44),Z5038,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u93 Z1487 93),(R (R (R Z5773 u63 63) u100 100) u127 127),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2521 113),(R (R Z6932 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3986 u84 84),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z979,Z5240,Z979,Z979⟩,⟨(R Z1788 u39 39),Z6256,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2817,(R (R Z7406 u16 16) u80 80),Z2817,Z2817⟩⟩,⟨⟨Z331,(R (R Z4690 u63 63) u127 127),Z331,Z331⟩,⟨Z1179,(R Z5408 u84 84),Z1179,Z1179⟩,⟨(R u103 Z2064 103),(R Z6484 u24 24),(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u124 Z3033 124),Z7553,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z498,Z4910,Z498,Z498⟩,⟨Z1358,(R Z5610 u100 100),Z1358,Z1358⟩,⟨(R u109 Z2321 109),(R (R Z6785 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3458,Z7742,Z3458,Z3458⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5077 u84 84),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1503 29),Z5956,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2553 113),(R Z7057 u92 92),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3759,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z742,(R Z5117 u100 100),Z742,Z742⟩,⟨(R u29 Z1565 29),Z6008,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2604 113),(R Z7136 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),(R (R Z4250 u63 63) u127 127),(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨(R Z1015 u24 24),Z5293,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1831,(R (R Z6320 u16 16) u80 80),Z1831,Z1831⟩,⟨Z2873,(R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80),Z2873,Z2873⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4763,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1237,(R (R Z5463 u63 63) u127 127),Z1237,Z1237⟩,⟨Z2171,Z6556,Z2171,Z2171⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),(R Z7611 u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨Z525,(R Z4956 u100 100),Z525,Z525⟩,⟨(R Z1409 u92 92),(R (R (R Z5671 u63 63) u100 100) u127 127),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2409 109),(R Z6821 u24 24),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3509⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3811,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z5153 u100 100),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1641,Z6108,Z1641,Z1641⟩,⟨(R u124 Z2659 124),(R (R Z7298 u16 16) u80 80),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z275,Z4314,Z275,Z275⟩,⟨(R Z1117 u24 24),(R Z5335 u84 84),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u102 Z1970 102),Z6362,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u49 Z2895 49),(R (R Z7463 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z405 u80 80),Z4807,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u93 Z1286 93),Z5516,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2232,Z6660,Z2232,Z2232⟩,⟨Z3328,(R (R Z7651 u24 24) u64 64),Z3328,Z3328⟩⟩,⟨⟨Z555,(R (R Z5001 u63 63) u127 127),Z555,Z555⟩,⟨(R Z1438 u60 60),Z5733,(R Z1438 u60 60),(R Z1438 u60 60)⟩,⟨(R u113 Z2506 113),Z6857,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3559⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3857,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z932 u84 84),(R (R (R Z5207 u63 63) u84 84) u127 127),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R Z1733 u38 38),Z6200,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u102 Z2763 102),(R (R Z7352 u64 64) u92 92),(R u102 Z2763 102),(R u102 Z2763 102)⟩⟩,⟨⟨Z294,Z4536,Z294,Z294⟩,⟨Z1145,(R (R Z5375 u84 84) u100 100),Z1145,Z1145⟩,⟨(R u103 (R Z2029 u101 101) 103),Z6420,(R u103 (R Z2029 u101 101) 103),(R u103 (R Z2029 u101 101) 103)⟩,⟨Z2982,(R (R Z7511 u24 24) u64 64),Z2982,Z2982⟩⟩,⟨⟨Z475,(R (R (R Z4867 u63 63) u100 100) u127 127),Z475,Z475⟩,⟨Z1327,Z5572,Z1327,Z1327⟩,⟨(R u44 Z2257 44),Z6761,(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨Z3393,(R (R Z7696 u64 64) u92 92),Z3393,Z3393⟩⟩,⟨⟨(R u44 Z580 44),(R (R Z5046 u63 63) u127 127),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u93 Z1491 93),(R Z5779 u100 100),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2525 49),(R (R Z6938 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4046 u63 63) u127 127),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z985 u84 84),(R (R Z5246 u63 63) u127 127),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u103 Z1809 103),Z6280,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u103 Z2829 103),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u103 Z335 103),(R (R Z4707 u63 63) u127 127),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1183,(R Z5421 u100 100),Z1183,Z1183⟩,⟨(R u102 Z2071 102),(R Z6496 u92 92),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R Z3051 u127 127),(R Z7563 u64 64),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z502,Z4916,Z502,Z502⟩,⟨Z1363,(R (R (R Z5616 u63 63) u100 100) u127 127),Z1363,Z1363⟩,⟨Z2329,(R (R Z6790 u16 16) u80 80),Z2329,Z2329⟩,⟨Z3464,(R Z7765 u64 64),Z3464,Z3464⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5084 u84 84),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5968,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u113 Z2557 113),(R (R (R Z7071 u16 16) u80 80) u92 92),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3691,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z695 u16 16),Z5095,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1528 93),Z5978,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2577 49),(R Z7083 u24 24),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z160,(R (R Z4118 u63 63) u127 127),Z160,Z160⟩,⟨Z993,(R Z5258 u100 100),Z993,Z993⟩,⟨(R u44 Z1820 44),(R (R Z6298 u16 16) u80 80),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2843,(R (R Z7421 u16 16) u80 80),Z2843,Z2843⟩⟩,⟨⟨Z343,Z4736,Z343,Z343⟩,⟨Z1195,Z5432,Z1195,Z1195⟩,⟨(R u109 Z2115 109),(R Z6516 u92 92),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 (R Z3100 u92 92) 124),(R Z7572 u24 24),(R u124 (R Z3100 u92 92) 124),(R u124 (R Z3100 u92 92) 124)⟩⟩,⟨⟨Z507,Z4926,Z507,Z507⟩,⟨Z1376,(R (R Z5642 u63 63) u127 127),Z1376,Z1376⟩,⟨(R u45 Z2336 45),Z6803,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3491,(R Z7795 u64 64),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3765,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z750,(R (R Z5126 u63 63) u127 127),Z750,Z750⟩,⟨(R u93 Z1590 93),Z6024,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2615 113),(R (R (R Z7191 u16 16) u80 80) u92 92),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u1 Z207 1),(R Z4266 u84 84),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u93 Z1070 93),(R (R Z5302 u63 63) u127 127),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u44 Z1836 44),(R (R Z6336 u16 16) u80 80),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2878,(R (R (R Z7440 u16 16) u80 80) u92 92),Z2878,Z2878⟩⟩,⟨⟨Z386,(R Z4784 u84 84),Z386,Z386⟩,⟨(R Z1248 u84 84),(R (R (R Z5472 u63 63) u100 100) u127 127),(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨(R Z2185 u108 108),Z6578,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u124 Z3309 124),(R (R Z7633 u24 24) u92 92),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨Z541,Z4974,Z541,Z541⟩,⟨Z1415,Z5693,Z1415,Z1415⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z6834 u92 92),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3820,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z894,(R (R Z5177 u63 63) u127 127),Z894,Z894⟩,⟨(R Z1656 u80 80),(R Z6128 u92 92),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u49 Z2688 49),(R Z7309 u92 92),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u102 Z283 102),(R (R Z4366 u63 63) u127 127),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1124,(R Z5346 u84 84),Z1124,Z1124⟩,⟨(R u102 (R Z1975 u101 101) 102),Z6384,(R u102 (R Z1975 u101 101) 102),(R u102 (R Z1975 u101 101) 102)⟩,⟨(R u113 Z2934 113),(R (R Z7481 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u1 Z421 1),Z4821,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1304,(R (R Z5531 u63 63) u127 127),Z1304,Z1304⟩,⟨(R Z2239 u108 108),Z6696,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3340,(R Z7662 u24 24),Z3340,Z3340⟩⟩,⟨⟨Z560,Z5008,Z560,Z560⟩,⟨(R u29 Z1473 29),(R (R Z5742 u63 63) u127 127),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2511 113),(R Z6880 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3874,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z942,(R Z5225 u100 100),Z942,Z942⟩,⟨(R u102 Z1756 102),Z6224,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u102 Z2776 102),(R (R Z7398 u16 16) u80 80),(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨Z317,(R (R (R Z4585 u63 63) u100 100) u127 127),Z317,Z317⟩,⟨Z1161,(R Z5397 u84 84),Z1161,Z1161⟩,⟨Z2050,(R (R Z6450 u24 24) u92 92),Z2050,Z2050⟩,⟨(R Z2997 u126 126),Z7525,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z488,Z4894,Z488,Z488⟩,⟨Z1341,(R (R Z5583 u63 63) u127 127),Z1341,Z1341⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z6778 u64 64),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3427,(R (R Z7722 u64 64) u92 92),Z3427,Z3427⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R Z5063 u100 100),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R u93 Z1496 93),(R (R Z5842 u63 63) u127 127),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2530 49),(R Z6958 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3730,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z718 u80 80),(R (R Z5101 u63 63) u127 127),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1534 93),(R Z5988 u92 92),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2587 49),Z7089,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z165,Z4134,Z165,Z165⟩,⟨Z1003,(R (R Z5267 u63 63) u127 127),Z1003,Z1003⟩,⟨Z1824,(R (R (R Z6304 u16 16) u24 24) u80 80),Z1824,Z1824⟩,⟨(R (R Z2864 u24 24) u64 64),(R (R (R Z7425 u16 16) u24 24) u80 80),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z347,Z4740,Z347,Z347⟩,⟨Z1199,(R (R Z5442 u63 63) u127 127),Z1199,Z1199⟩,⟨(R u109 Z2128 109),(R Z6528 u92 92),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u124 (R (R Z3104 u92 92) u108 108) 124),(R Z7582 u92 92),(R u124 (R (R Z3104 u92 92) u108 108) 124),(R u124 (R (R Z3104 u92 92) u108 108) 124)⟩⟩,⟨⟨Z511,(R Z4938 u84 84),Z511,Z511⟩,⟨Z1383,Z5658,Z1383,Z1383⟩,⟨(R u109 Z2359 109),Z6812,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3774,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z773 u80 80),(R (R Z5137 u63 63) u127 127),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1606,(R Z6056 u24 24),Z1606,Z1606⟩,⟨Z2647,(R (R Z7247 u64 64) u92 92),Z2647,Z2647⟩⟩,⟨⟨Z247,(R Z4286 u84 84),Z247,Z247⟩,⟨(R u93 Z1083 93),(R Z5314 u84 84),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u102 Z1961 102),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨Z2882,(R (R Z7447 u16 16) u80 80),Z2882,Z2882⟩⟩,⟨⟨Z395,(R Z4793 u84 84),Z395,Z395⟩,⟨(R Z1252 u84 84),(R (R Z5493 u63 63) u127 127),(R Z1252 u84 84),(R Z1252 u84 84)⟩,⟨Z2189,Z6592,Z2189,Z2189⟩,⟨Z3318,(R (R Z7638 u24 24) u92 92),Z3318,Z3318⟩⟩,⟨⟨Z545,Z4987,Z545,Z545⟩,⟨Z1421,(R (R Z5704 u63 63) u127 127),Z1421,Z1421⟩,⟨(R (R Z2483 u80 80) u108 108),Z6840,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3830,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z907,Z5183,Z907,Z907⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6176 u16 16) u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2731 u101 101),Z7318,(R Z2731 u101 101),(R Z2731 u101 101)⟩⟩,⟨⟨Z287,Z4422,Z287,Z287⟩,⟨Z1134,(R Z5358 u84 84),Z1134,Z1134⟩,⟨(R u103 Z2011 103),(R Z6398 u64 64),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u62 Z2952 62),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4837 u63 63) u127 127),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1311,(R Z5544 u100 100),Z1311,Z1311⟩,⟨(R u44 Z2244 44),(R (R Z6716 u16 16) u80 80),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3359,(R Z7674 u24 24),Z3359,Z3359⟩⟩,⟨⟨Z564,(R Z5017 u100 100),Z564,Z564⟩,⟨(R u93 Z1484 93),(R Z5768 u100 100),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2515 113),(R Z6906 u92 92),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3878,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z959,Z5231,Z959,Z959⟩,⟨Z1765,Z6244,Z1765,Z1765⟩,⟨(R (R Z2808 u39 39) u63 63),(R (R Z7402 u16 16) u80 80),(R (R Z2808 u39 39) u63 63),(R (R Z2808 u39 39) u63 63)⟩⟩,⟨⟨Z328,Z4654,Z328,Z328⟩,⟨(R Z1172 u24 24),(R Z5403 u84 84),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u103 (R u102 Z2058 102) 103),(R Z6464 u24 24),(R u103 (R u102 Z2058 102) 103),(R u103 (R u102 Z2058 102) 103)⟩,⟨(R Z3023 u60 60),Z7533,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z495,Z4906,Z495,Z495⟩,⟨(R Z1355 u92 92),(R Z5598 u100 100),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 Z2317 109),(R (R (R Z6782 u16 16) u80 80) u92 92),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3454,Z7733,Z3454,Z3454⟩⟩,⟨⟨(R (R (R Z616 u80 80) u92 92) u108 108),(R (R Z5072 u63 63) u127 127),(R (R (R Z616 u80 80) u92 92) u108 108),(R (R (R Z616 u80 80) u92 92) u108 108)⟩,⟨Z1500,(R (R Z5856 u63 63) u127 127),Z1500,Z1500⟩,⟨(R u113 Z2550 113),(R Z7008 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3741,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z722,Z5110,Z722,Z722⟩,⟨(R u29 Z1555 29),Z5996,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2591 49),(R Z7112 u24 24),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z189 u100 100),Z4194,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R Z1010 u24 24),(R Z5273 u100 100),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1828,(R (R Z6312 u16 16) u80 80),Z1828,Z1828⟩,⟨Z2870,(R (R (R Z7430 u16 16) u24 24) u80 80),Z2870,Z2870⟩⟩,⟨⟨Z360,(R (R Z4750 u63 63) u127 127),Z360,Z360⟩,⟨Z1231,(R (R Z5453 u63 63) u127 127),Z1231,Z1231⟩,⟨(R u44 Z2151 44),Z6546,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u62 Z3176 62),(R Z7596 u64 64),(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩,⟨⟨Z518,(R Z4948 u84 84),Z518,Z518⟩,⟨Z1406,(R Z5666 u100 100),Z1406,Z1406⟩,⟨(R u45 Z2383 45),(R (R Z6818 u24 24) u92 92),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3799,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z5147 u63 63) u127 127),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z6078,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R Z2652 u60 60),(R (R Z7294 u16 16) u80 80),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z259,(R Z4298 u84 84),Z259,Z259⟩,⟨Z1105,(R Z5322 u84 84),Z1105,Z1105⟩,⟨(R u102 Z1966 102),(R Z6356 u24 24),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z2886,(R (R Z7459 u16 16) u80 80),Z2886,Z2886⟩⟩,⟨⟨Z402,Z4800,Z402,Z402⟩,⟨(R u29 Z1261 29),Z5499,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u44 Z2199 44),(R Z6628 u64 64),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z3323,(R Z7643 u24 24),Z3323,Z3323⟩⟩,⟨⟨Z550,Z4996,Z550,Z550⟩,⟨Z1430,(R Z5713 u100 100),Z1430,Z1430⟩,⟨(R u49 Z2490 49),Z6850,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3540⟩⟩,⟨⟨⟨Z88,Z3854,Z88,Z88⟩,⟨Z929,(R (R Z5198 u84 84) u100 100),Z929,Z929⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6190 u92 92),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u62 Z2749 62),(R Z7334 u24 24),(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨(R u102 Z291 102),Z4493,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1142,(R Z5368 u84 84),Z1142,Z1142⟩,⟨(R u103 (R Z2025 u101 101) 103),(R Z6408 u92 92),(R u103 (R Z2025 u101 101) 103),(R u103 (R Z2025 u101 101) 103)⟩,⟨(R Z2970 u60 60),(R Z7500 u64 64),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z465,(R Z4861 u100 100),Z465,Z465⟩,⟨Z1321,Z5567,Z1321,Z1321⟩,⟨(R u44 Z2251 44),(R Z6736 u24 24),(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3382,(R (R Z7686 u24 24) u64 64),Z3382,Z3382⟩⟩,⟨⟨(R u44 Z574 44),(R (R Z5041 u63 63) u127 127),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u93 Z1488 93),(R Z5774 u100 100),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2522,(R (R Z6933 u16 16) u80 80),Z2522,Z2522⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4010 u100 100),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z980,Z5241,Z980,Z980⟩,⟨Z1789,Z6260,Z1789,Z1789⟩,⟨(R u103 Z2819 103),(R (R Z7407 u16 16) u80 80),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z332,(R (R Z4691 u63 63) u127 127),Z332,Z332⟩,⟨Z1180,(R (R (R Z5411 u63 63) u84 84) u127 127),Z1180,Z1180⟩,⟨(R u103 Z2065 103),(R (R Z6490 u24 24) u64 64),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u124 Z3034 124),Z7555,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z499,(R Z4911 u100 100),Z499,Z499⟩,⟨(R Z1359 u92 92),(R Z5611 u100 100),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u109 Z2323 109),(R (R Z6787 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3460,(R Z7747 u64 64),Z3460,Z3460⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5078 u84 84) u100 100),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5962,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u113 Z2554 113),Z7062,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3761,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z745 u16 16),Z5120,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1567 29),Z6012,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2605 113),(R Z7162 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),(R (R Z4251 u63 63) u127 127),(R (R Z193 u84 84) u100 100),(R (R Z193 u84 84) u100 100)⟩,⟨Z1042,Z5294,Z1042,Z1042⟩,⟨(R u44 Z1832 44),(R (R Z6326 u16 16) u80 80),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2874,(R (R (R Z7435 u16 16) u80 80) u92 92),Z2874,Z2874⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (R Z4767 u63 63) u127 127),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1241,(R Z5466 u100 100),Z1241,Z1241⟩,⟨Z2180,Z6560,Z2180,Z2180⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),Z7618,(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨Z530,Z4959,Z530,Z530⟩,⟨(R Z1410 u92 92),Z5687,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6823 u24 24),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3510⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3813,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z5156 u63 63) u100 100) u127 127),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1647,(R (R Z6110 u16 16) u80 80),Z1647,Z1647⟩,⟨(R u124 Z2665 124),(R (R Z7299 u16 16) u80 80),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z276,Z4322,Z276,Z276⟩,⟨(R Z1118 u24 24),(R (R (R Z5339 u63 63) u84 84) u127 127),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u102 (R Z1971 u101 101) 102),Z6364,(R u102 (R Z1971 u101 101) 102),(R u102 (R Z1971 u101 101) 102)⟩,⟨(R u49 Z2902 49),(R (R Z7464 u16 16) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z406,Z4808,Z406,Z406⟩,⟨(R u93 Z1287 93),(R (R Z5520 u63 63) u127 127),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2235,Z6664,Z2235,Z2235⟩,⟨Z3331,(R Z7654 u24 24),Z3331,Z3331⟩⟩,⟨⟨Z556,(R Z5002 u100 100),Z556,Z556⟩,⟨(R Z1439 u60 60),Z5734,(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u113 Z2507 113),(R Z6862 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3563⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3861,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z933 u84 84),(R Z5212 u100 100),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R Z1735 u38 38),Z6204,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2764,(R Z7361 u64 64),Z2764,Z2764⟩⟩,⟨⟨Z300,(R (R Z4550 u63 63) u127 127),Z300,Z300⟩,⟨Z1146,(R (R Z5376 u84 84) u100 100),Z1146,Z1146⟩,⟨Z2030,Z6426,Z2030,Z2030⟩,⟨(R u124 Z2986 124),(R Z7512 u92 92),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z476,Z4884,Z476,Z476⟩,⟨Z1328,Z5573,Z1328,Z1328⟩,⟨(R u44 Z2260 44),(R Z6763 u64 64),(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3395,(R Z7702 u92 92),Z3395,Z3395⟩⟩,⟨⟨(R u44 Z581 44),Z5047,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u93 Z1492 93),(R (R (R Z5782 u63 63) u100 100) u127 127),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2526 49),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4058 u84 84),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z986 u84 84),(R Z5248 u100 100),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u103 Z1810 103),Z6284,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u103 Z2832 103),(R (R (R Z7411 u16 16) u24 24) u80 80),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u103 Z336 103),(R (R Z4708 u63 63) u127 127),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1184,Z5424,Z1184,Z1184⟩,⟨(R u102 Z2072 102),(R Z6500 u92 92),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u124 Z3079 124),(R Z7565 u64 64),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z503,Z4917,Z503,Z503⟩,⟨Z1368,Z5633,Z1368,Z1368⟩,⟨(R u45 Z2330 45),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3465,(R Z7767 u64 64),Z3465,Z3465⟩⟩,⟨⟨Z671,(R (R (R Z5087 u63 63) u84 84) u127 127),Z671,Z671⟩,⟨(R u29 Z1508 29),(R (R Z5970 u16 16) u80 80),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2558 113),(R (R Z7074 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3696,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z696,Z5096,Z696,Z696⟩,⟨(R u93 Z1529 93),Z5980,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2578 49),(R Z7084 u92 92),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z161,(R (R Z4119 u63 63) u127 127),Z161,Z161⟩,⟨Z997,Z5261,Z997,Z997⟩,⟨Z1821,(R (R Z6300 u16 16) u80 80),Z1821,Z1821⟩,⟨Z2846,(R (R (R Z7422 u16 16) u64 64) u80 80),Z2846,Z2846⟩⟩,⟨⟨(R u103 Z344 103),Z4737,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1196,Z5436,Z1196,Z1196⟩,⟨(R u109 Z2116 109),(R Z6518 u92 92),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 (R (R Z3101 u92 92) u108 108) 124),(R Z7576 u24 24),(R u124 (R (R Z3101 u92 92) u108 108) 124),(R u124 (R (R Z3101 u92 92) u108 108) 124)⟩⟩,⟨⟨Z508,Z4932,Z508,Z508⟩,⟨Z1380,Z5643,Z1380,Z1380⟩,⟨(R u62 (R u45 Z2339 45) 62),(R Z6805 u64 64),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3493,(R Z7807 u64 64),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3767,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z767,(R Z5128 u100 100),Z767,Z767⟩,⟨(R u93 Z1591 93),(R Z6028 u64 64),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2616 113),(R (R Z7197 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4270 u84 84),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1076 93),Z5303,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1837,(R (R Z6340 u16 16) u80 80),Z1837,Z1837⟩,⟨Z2879,(R (R (R (R Z7443 u16 16) u64 64) u80 80) u92 92),Z2879,Z2879⟩⟩,⟨⟨Z389,(R Z4787 u84 84),Z389,Z389⟩,⟨(R Z1249 u84 84),Z5488,(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨(R Z2186 u108 108),Z6580,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3310,(R (R Z7634 u24 24) u92 92),Z3310,Z3310⟩⟩,⟨⟨Z542,(R (R Z4978 u63 63) u127 127),Z542,Z542⟩,⟨Z1416,Z5694,Z1416,Z1416⟩,⟨Z2435,(R Z6836 u92 92),Z2435,Z2435⟩,Z3527⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3823,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z897,Z5178,Z897,Z897⟩,⟨(R (R Z1657 u80 80) u92 92),Z6136,(R (R Z1657 u80 80) u92 92),(R (R Z1657 u80 80) u92 92)⟩,⟨(R u113 Z2708 113),Z7310,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z284,Z4402,Z284,Z284⟩,⟨Z1125,(R Z5347 u84 84),Z1125,Z1125⟩,⟨(R u103 Z2008 103),Z6388,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u113 Z2939 113),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4825 u63 63) u127 127),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1307,Z5535,Z1307,Z1307⟩,⟨(R Z2240 u108 108),Z6704,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3351,(R Z7663 u24 24),Z3351,Z3351⟩⟩,⟨⟨Z561,(R (R Z5011 u63 63) u127 127),Z561,Z561⟩,⟨(R u29 Z1474 29),Z5743,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u113 Z2512 113),(R Z6882 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3577⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3875,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z943,Z5228,Z943,Z943⟩,⟨(R u102 Z1757 102),Z6228,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u102 Z2779 102),(R (R (R Z7399 u16 16) u24 24) u80 80),(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨(R Z322 u39 39),(R (R (R Z4586 u63 63) u100 100) u127 127),(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1167,(R Z5398 u84 84),Z1167,Z1167⟩,⟨(R (R Z2053 u38 38) u39 39),(R (R Z6452 u24 24) u92 92),(R (R Z2053 u38 38) u39 39),(R (R Z2053 u38 38) u39 39)⟩,⟨Z2999,Z7527,Z2999,Z2999⟩⟩,⟨⟨Z489,(R (R Z4897 u63 63) u127 127),Z489,Z489⟩,⟨Z1350,(R Z5588 u100 100),Z1350,Z1350⟩,⟨(R u109 Z2313 109),(R (R Z6779 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3434,(R (R Z7726 u64 64) u92 92),Z3434,Z3434⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z5066,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u93 Z1497 93),Z5843,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2531 49),(R (R Z6981 u24 24) u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3733,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z719 u80 80),Z5102,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R Z1552 u126 126),Z5990,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u49 Z2588 49),(R Z7094 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z172,(R (R Z4186 u63 63) u127 127),Z172,Z172⟩,⟨Z1004,(R Z5270 u100 100),Z1004,Z1004⟩,⟨Z1825,(R (R (R Z6306 u16 16) u80 80) u92 92),Z1825,Z1825⟩,⟨(R (R Z2866 u24 24) u64 64),(R (R (R Z7426 u16 16) u24 24) u80 80),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z353,(R Z4741 u100 100),Z353,Z353⟩,⟨Z1200,(R Z5444 u100 100),Z1200,Z1200⟩,⟨Z2133,(R (R Z6532 u64 64) u92 92),Z2133,Z2133⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7583 u92 92),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z512,(R Z4939 u84 84),Z512,Z512⟩,⟨Z1400,Z5659,Z1400,Z1400⟩,⟨(R u109 (R u102 Z2360 102) 109),Z6813,(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3793,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z774 u80 80),(R Z5138 u100 100),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z6058 u92 92),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R Z2649 u60 60),Z7280,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z249,(R Z4290 u84 84),Z249,Z249⟩,⟨Z1095,(R (R Z5317 u84 84) u100 100),Z1095,Z1095⟩,⟨(R u102 Z1962 102),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2883,(R (R (R Z7452 u16 16) u64 64) u80 80),Z2883,Z2883⟩⟩,⟨⟨Z398,(R Z4794 u84 84),Z398,Z398⟩,⟨(R Z1253 u84 84),Z5494,(R Z1253 u84 84),(R Z1253 u84 84)⟩,⟨(R u44 Z2193 44),Z6596,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨Z3319,(R (R Z7639 u24 24) u92 92),Z3319,Z3319⟩⟩,⟨⟨Z546,(R (R Z4990 u63 63) u127 127),Z546,Z546⟩,⟨Z1424,(R Z5710 u100 100),Z1424,Z1424⟩,⟨(R (R Z2484 u80 80) u108 108),Z6842,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,Z3533⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3842,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z908,(R (R Z5186 u63 63) u127 127),Z908,Z908⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6180,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2734,(R Z7319 u64 64),Z2734,Z2734⟩⟩,⟨⟨(R u102 Z288 102),Z4450,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1135,(R Z5359 u84 84),Z1135,Z1135⟩,⟨(R u103 Z2021 103),(R Z6400 u64 64),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u62 Z2953 62),(R Z7490 u92 92),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨(R u65 Z452 65),Z4844,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1315,(R Z5545 u100 100),Z1315,Z1315⟩,⟨(R u44 Z2246 44),Z6732,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3372,(R (R Z7677 u24 24) u64 64),Z3372,Z3372⟩⟩,⟨⟨Z565,(R (R (R Z5020 u63 63) u100 100) u127 127),Z565,Z565⟩,⟨(R u93 Z1485 93),(R Z5769 u100 100),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2517 113),Z6911,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3879,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z960,(R (R Z5234 u63 63) u127 127),Z960,Z960⟩,⟨Z1785,(R Z6248 u24 24),Z1785,Z1785⟩,⟨(R Z2810 u39 39),(R (R Z7403 u16 16) u80 80),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z329,(R (R Z4669 u63 63) u127 127),Z329,Z329⟩,⟨Z1175,(R Z5404 u84 84),Z1175,Z1175⟩,⟨(R u103 (R u102 Z2059 102) 103),(R Z6472 u24 24),(R u103 (R u102 Z2059 102) 103),(R u103 (R u102 Z2059 102) 103)⟩,⟨(R u124 Z3028 124),Z7536,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z496,Z4908,Z496,Z496⟩,⟨(R Z1356 u92 92),Z5603,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u109 Z2318 109),(R (R Z6783 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3455,Z7735,Z3455,Z3455⟩⟩,⟨⟨(R (R (R Z617 u80 80) u92 92) u108 108),(R Z5073 u84 84),(R (R (R Z617 u80 80) u92 92) u108 108),(R (R (R Z617 u80 80) u92 92) u108 108)⟩,⟨(R u29 Z1501 29),(R (R Z5859 u63 63) u127 127),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2551 113),(R (R Z7053 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3756,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z724,(R (R Z5114 u63 63) u127 127),Z724,Z724⟩,⟨(R u29 Z1556 29),Z6000,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2602 113),(R (R Z7117 u24 24) u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),(R Z4213 u100 100),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R Z1011 u24 24),(R (R (R Z5276 u63 63) u100 100) u127 127),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R u44 Z1829 44),(R (R Z6316 u16 16) u80 80),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2871,(R (R (R Z7431 u16 16) u24 24) u80 80),Z2871,Z2871⟩⟩,⟨⟨Z366,Z4757,Z366,Z366⟩,⟨Z1235,(R Z5454 u100 100),Z1235,Z1235⟩,⟨(R u44 Z2152 44),Z6548,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),Z7602,(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩,⟨⟨Z519,(R (R (R Z4951 u63 63) u84 84) u127 127),Z519,Z519⟩,⟨(R Z1407 u92 92),(R Z5667 u100 100),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u45 Z2386 45),(R Z6819 u24 24),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3800,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z5150 u100 100),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z6080,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R Z2653 u60 60),(R (R (R Z7295 u16 16) u24 24) u80 80),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z261,(R Z4299 u84 84),Z261,Z261⟩,⟨Z1114,(R (R (R Z5326 u63 63) u84 84) u127 127),Z1114,Z1114⟩,⟨(R u102 Z1968 102),(R Z6358 u92 92),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2889,(R (R (R Z7460 u16 16) u64 64) u80 80),Z2889,Z2889⟩⟩,⟨⟨(R Z403 u80 80),(R Z4803 u100 100),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1278,(R (R Z5502 u63 63) u127 127),Z1278,Z1278⟩,⟨Z2229,Z6656,Z2229,Z2229⟩,⟨Z3324,(R Z7644 u24 24),Z3324,Z3324⟩⟩,⟨⟨Z551,Z4997,Z551,Z551⟩,⟨(R Z1436 u60 60),(R (R (R Z5716 u63 63) u100 100) u127 127),(R Z1436 u60 60),(R Z1436 u60 60)⟩,⟨(R u49 Z2492 49),Z6853,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3553⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3855,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z930 u84 84),(R Z5203 u84 84),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6192 u92 92),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u62 Z2752 62),(R Z7341 u24 24),(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨(R u102 Z292 102),(R (R Z4510 u63 63) u127 127),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1143,(R Z5369 u84 84),Z1143,Z1143⟩,⟨(R u103 (R Z2026 u101 101) 103),Z6412,(R u103 (R Z2026 u101 101) 103),(R u103 (R Z2026 u101 101) 103)⟩,⟨(R u124 Z2975 124),(R (R Z7501 u24 24) u92 92),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z471,(R Z4862 u100 100),Z471,Z471⟩,⟨Z1322,Z5568,Z1322,Z1322⟩,⟨(R u44 Z2253 44),(R Z6747 u64 64),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3384,(R Z7688 u92 92),Z3384,Z3384⟩⟩,⟨⟨(R u44 Z575 44),Z5042,(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R u93 Z1489 93),(R Z5775 u100 100),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2523 49),(R (R (R Z6934 u16 16) u24 24) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4022,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z983 u84 84),Z5242,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R Z1791 u39 39),Z6272,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2820,(R (R Z7408 u16 16) u80 80),Z2820,Z2820⟩⟩,⟨⟨(R u103 Z333 103),(R (R Z4705 u63 63) u127 127),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1181,(R (R (R Z5414 u63 63) u84 84) u127 127),Z1181,Z1181⟩,⟨(R u103 Z2066 103),(R (R Z6492 u24 24) u64 64),(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u124 Z3035 124),(R Z7556 u64 64),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z500,Z4914,Z500,Z500⟩,⟨Z1360,(R Z5612 u100 100),Z1360,Z1360⟩,⟨(R u109 Z2324 109),(R (R Z6788 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3462,(R Z7758 u64 64),Z3462,Z3462⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5082 u84 84),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1505 29),Z5964,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2555 113),(R (R Z7068 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3762,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z746 u16 16),Z5121,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1580 93),Z6016,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2612 113),(R (R Z7173 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4254 u84 84),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u29 Z1044 29),(R (R Z5297 u63 63) u127 127),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u44 Z1833 44),(R (R Z6328 u16 16) u80 80),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2875,(R (R (R Z7436 u16 16) u80 80) u92 92),Z2875,Z2875⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4777,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1242,(R Z5467 u100 100),Z1242,Z1242⟩,⟨Z2182,Z6564,Z2182,Z2182⟩,⟨(R u62 (R Z3183 u61 61) 62),(R Z7622 u64 64),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨Z531,Z4960,Z531,Z531⟩,⟨(R Z1411 u92 92),Z5688,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2412 109),(R (R Z6828 u24 24) u64 64),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3814,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z5172,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1653 u80 80) u92 92),(R (R Z6112 u16 16) u80 80),(R (R Z1653 u80 80) u92 92),(R (R Z1653 u80 80) u92 92)⟩,⟨(R (R Z2677 u84 84) u100 100),(R (R Z7305 u16 16) u80 80),(R (R Z2677 u84 84) u100 100),(R (R Z2677 u84 84) u100 100)⟩⟩,⟨⟨(R u102 Z277 102),(R Z4330 u100 100),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R Z1119 u24 24),(R Z5340 u84 84),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u102 (R Z1972 u101 101) 102),Z6366,(R u102 (R Z1972 u101 101) 102),(R u102 (R Z1972 u101 101) 102)⟩,⟨(R u49 Z2908 49),(R (R (R Z7467 u16 16) u64 64) u80 80),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4812 u63 63) u127 127),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1292 93),(R Z5522 u100 100),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2236 u108 108),Z6668,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3335,(R Z7658 u24 24),Z3335,Z3335⟩⟩,⟨⟨Z557,Z5005,Z557,Z557⟩,⟨(R u29 Z1468 29),(R (R Z5737 u63 63) u127 127),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u113 Z2508 113),Z6869,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3866,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z934,Z5216,Z934,Z934⟩,⟨Z1736,Z6212,Z1736,Z1736⟩,⟨(R u102 Z2770 102),(R Z7369 u64 64),(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨Z303,(R (R Z4551 u63 63) u127 127),Z303,Z303⟩,⟨Z1147,(R (R Z5377 u84 84) u100 100),Z1147,Z1147⟩,⟨Z2047,Z6428,Z2047,Z2047⟩,⟨(R u124 Z2987 124),(R Z7516 u92 92),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z478,Z4885,Z478,Z478⟩,⟨Z1330,(R (R Z5576 u63 63) u127 127),Z1330,Z1330⟩,⟨(R (R u44 Z2266 44) u60 60),(R (R Z6764 u16 16) u80 80),(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩,⟨Z3399,(R (R Z7704 u64 64) u92 92),Z3399,Z3399⟩⟩,⟨⟨(R u44 Z585 44),(R (R Z5050 u63 63) u127 127),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u93 Z1493 93),(R (R (R Z5785 u63 63) u100 100) u127 127),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2527 49),(R Z6948 u92 92),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3616⟩⟩,⟨⟨⟨Z141,(R Z4081 u100 100),Z141,Z141⟩,⟨Z988,Z5253,Z988,Z988⟩,⟨Z1811,(R (R Z6294 u16 16) u80 80),Z1811,Z1811⟩,⟨(R Z2835 u127 127),(R (R (R Z7412 u16 16) u80 80) u92 92),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z340,(R (R Z4718 u63 63) u127 127),Z340,Z340⟩,⟨Z1186,Z5425,Z1186,Z1186⟩,⟨Z2083,(R Z6504 u92 92),Z2083,Z2083⟩,⟨(R u124 Z3080 124),(R (R Z7567 u24 24) u92 92),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z504,(R (R Z4920 u63 63) u127 127),Z504,Z504⟩,⟨Z1369,Z5634,Z1369,Z1369⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6793,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3467,Z7770,Z3467,Z3467⟩⟩,⟨⟨(R Z692 u16 16),Z5089,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u62 (R u29 Z1509 29) 62),(R (R Z5972 u16 16) u80 80),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨Z2574,(R (R Z7080 u16 16) u80 80),Z2574,Z2574⟩,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3726,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z714,Z5097,Z714,Z714⟩,⟨(R u93 Z1531 93),(R Z5984 u24 24),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2579 49),Z7085,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z163,(R Z4126 u84 84),Z163,Z163⟩,⟨Z998,Z5262,Z998,Z998⟩,⟨Z1822,(R (R (R Z6301 u16 16) u24 24) u80 80),Z1822,Z1822⟩,⟨Z2852,(R (R (R (R Z7423 u16 16) u24 24) u80 80) u92 92),Z2852,Z2852⟩⟩,⟨⟨(R u103 Z345 103),Z4738,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1197,Z5437,Z1197,Z1197⟩,⟨(R u109 Z2121 109),(R Z6520 u92 92),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 (R (R Z3102 u92 92) u108 108) 124),(R (R Z7577 u24 24) u64 64),(R u124 (R (R Z3102 u92 92) u108 108) 124),(R u124 (R (R Z3102 u92 92) u108 108) 124)⟩⟩,⟨⟨Z509,Z4933,Z509,Z509⟩,⟨Z1381,(R (R Z5646 u63 63) u127 127),Z1381,Z1381⟩,⟨(R u109 Z2356 109),(R Z6806 u24 24),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3495,(R Z7816 u64 64),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3769,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z771 u80 80),Z5132,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1593 93),Z6036,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2617 113),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4274 u84 84) u100 100),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1077 93),(R (R Z5306 u63 63) u127 127),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u44 Z1838 44),(R (R Z6344 u16 16) u80 80),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2880,(R (R Z7444 u16 16) u80 80),Z2880,Z2880⟩⟩,⟨⟨Z391,(R (R Z4789 u84 84) u100 100),Z391,Z391⟩,⟨(R Z1250 u84 84),Z5489,(R Z1250 u84 84),(R Z1250 u84 84)⟩,⟨Z2187,Z6584,Z2187,Z2187⟩,⟨(R (R Z3314 u126 126) u127 127),(R (R Z7635 u24 24) u92 92),(R (R Z3314 u126 126) u127 127),(R (R Z3314 u126 126) u127 127)⟩⟩,⟨⟨Z543,(R Z4981 u100 100),Z543,Z543⟩,⟨Z1418,(R (R Z5697 u63 63) u127 127),Z1418,Z1418⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6838 u64 64) u92 92),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3827,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z905,Z5179,Z905,Z905⟩,⟨(R (R Z1658 u80 80) u92 92),Z6146,(R (R Z1658 u80 80) u92 92),(R (R Z1658 u80 80) u92 92)⟩,⟨(R u113 Z2714 113),Z7314,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z285,(R (R Z4418 u63 63) u127 127),Z285,Z285⟩,⟨Z1127,(R (R (R Z5351 u63 63) u84 84) u127 127),Z1127,Z1127⟩,⟨(R u103 Z2009 103),Z6392,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2942,(R (R (R Z7485 u16 16) u64 64) u80 80),Z2942,Z2942⟩⟩,⟨⟨(R u65 Z441 65),(R Z4828 u100 100),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1309,Z5537,Z1309,Z1309⟩,⟨Z2241,(R Z6708 u64 64),Z2241,Z2241⟩,⟨Z3352,(R (R Z7666 u24 24) u64 64),Z3352,Z3352⟩⟩,⟨⟨Z562,(R Z5014 u100 100),Z562,Z562⟩,⟨(R u29 Z1477 29),(R (R Z5746 u63 63) u127 127),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2513 113),(R (R Z6886 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3581⟩⟩,⟨⟨⟨Z113,Z3876,Z113,Z113⟩,⟨Z945,Z5229,Z945,Z945⟩,⟨Z1758,(R (R Z6236 u16 16) u80 80),Z1758,Z1758⟩,⟨(R Z2782 u126 126),(R (R (R Z7400 u16 16) u80 80) u92 92),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R Z323 u39 39),(R (R (R Z4587 u63 63) u100 100) u127 127),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R Z1169 u24 24),(R Z5399 u84 84),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R (R Z2054 u38 38) u39 39),(R Z6456 u24 24),(R (R Z2054 u38 38) u39 39),(R (R Z2054 u38 38) u39 39)⟩,⟨Z3019,Z7529,Z3019,Z3019⟩⟩,⟨⟨Z491,(R (R Z4900 u63 63) u127 127),Z491,Z491⟩,⟨Z1353,Z5592,Z1353,Z1353⟩,⟨(R u109 Z2314 109),(R (R Z6780 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3451,(R (R Z7729 u64 64) u92 92),Z3451,Z3451⟩⟩,⟨⟨(R (R (R Z614 u80 80) u92 92) u108 108),Z5067,(R (R (R Z614 u80 80) u92 92) u108 108),(R (R (R Z614 u80 80) u92 92) u108 108)⟩,⟨(R u93 Z1498 93),(R (R Z5846 u63 63) u127 127),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2532 49),(R (R Z6991 u64 64) u92 92),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3735,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z720 u80 80),Z5104,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1553,Z5992,Z1553,Z1553⟩,⟨(R u49 Z2589 49),(R Z7106 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z178,(R (R Z4187 u63 63) u127 127),Z178,Z178⟩,⟨Z1005,(R Z5271 u100 100),Z1005,Z1005⟩,⟨(R u44 Z1826 44),(R (R (R Z6308 u16 16) u80 80) u92 92),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2867,(R (R (R Z7428 u16 16) u24 24) u80 80),Z2867,Z2867⟩⟩,⟨⟨Z354,Z4744,Z354,Z354⟩,⟨Z1229,Z5448,Z1229,Z1229⟩,⟨Z2136,Z6536,Z2136,Z2136⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7586 u92 92),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z513,(R (R Z4942 u84 84) u100 100),Z513,Z513⟩,⟨Z1402,(R (R Z5662 u63 63) u127 127),Z1402,Z1402⟩,⟨(R u109 Z2362 109),Z6815,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3794,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z776,Z5143,Z776,Z776⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z6060 u92 92),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R Z2650 u60 60),(R Z7286 u64 64),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z255,(R Z4294 u84 84),Z255,Z255⟩,⟨Z1101,(R Z5320 u84 84),Z1101,Z1101⟩,⟨(R u102 Z1963 102),Z6350,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2884,(R (R Z7453 u16 16) u80 80),Z2884,Z2884⟩⟩,⟨⟨(R Z400 u80 80),(R (R (R Z4798 u63 63) u84 84) u127 127),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1254,Z5495,Z1254,Z1254⟩,⟨(R u44 Z2197 44),Z6612,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3320,(R (R Z7641 u24 24) u92 92),Z3320,Z3320⟩⟩,⟨⟨Z547,Z4991,Z547,Z547⟩,⟨Z1425,(R Z5711 u100 100),Z1425,Z1425⟩,⟨(R (R Z2486 u80 80) u108 108),(R Z6847 u64 64),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3845,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z926,(R (R Z5189 u63 63) u127 127),Z926,Z926⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6184,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u62 Z2736 62),(R Z7320 u24 24),(R u62 Z2736 62),(R u62 Z2736 62)⟩⟩,⟨⟨(R u102 Z289 102),(R (R Z4466 u63 63) u127 127),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1136,(R (R Z5363 u84 84) u100 100),Z1136,Z1136⟩,⟨(R u103 Z2022 103),(R Z6404 u24 24),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u62 Z2964 62),Z7491,(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z455,(R (R Z4848 u63 63) u127 127),Z455,Z455⟩,⟨Z1316,(R (R (R Z5550 u63 63) u100 100) u127 127),Z1316,Z1316⟩,⟨(R u44 Z2247 44),(R (R Z6733 u16 16) u80 80),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3373,(R Z7678 u24 24),Z3373,Z3373⟩⟩,⟨⟨Z568,Z5037,Z568,Z568⟩,⟨(R u93 Z1486 93),(R Z5770 u100 100),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2519 113),Z6918,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3881,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z962,Z5236,Z962,Z962⟩,⟨(R Z1786 u39 39),(R Z6252 u92 92),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u103 Z2816 103),(R (R Z7405 u16 16) u80 80),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u103 Z330 103),(R (R Z4671 u63 63) u127 127),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1177,(R (R (R Z5407 u63 63) u84 84) u127 127),Z1177,Z1177⟩,⟨(R u103 (R u102 Z2060 102) 103),(R Z6476 u24 24),(R u103 (R u102 Z2060 102) 103),(R u103 (R u102 Z2060 102) 103)⟩,⟨(R u124 Z3029 124),(R Z7538 u64 64),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z497,Z4909,Z497,Z497⟩,⟨(R Z1357 u92 92),(R (R Z5607 u63 63) u127 127),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u109 Z2320 109),(R (R Z6784 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3456,(R Z7740 u64 64),Z3456,Z3456⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z5075 u84 84),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1502 29),(R (R Z5865 u63 63) u127 127),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2552 113),Z7054,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3758,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z741,Z5116,Z741,Z741⟩,⟨(R u29 Z1564 29),Z6006,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2603 113),(R (R Z7127 u64 64) u92 92),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),(R Z4215 u100 100),(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨(R Z1014 u24 24),Z5292,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1830,(R (R Z6318 u16 16) u80 80),Z1830,Z1830⟩,⟨Z2872,(R (R (R Z7432 u16 16) u24 24) u80 80),Z2872,Z2872⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z4758 u100 100),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1236,Z5459,Z1236,Z1236⟩,⟨Z2156,Z6552,Z2156,Z2156⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R Z7604 u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨Z522,Z4953,Z522,Z522⟩,⟨(R Z1408 u92 92),(R Z5668 u100 100),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 Z2395 45),(R Z6820 u24 24),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3508⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3810,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z5151 u100 100),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z6092,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R Z2654 u60 60),(R (R (R Z7296 u16 16) u80 80) u92 92),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R Z270 u38 38),(R (R (R Z4310 u63 63) u84 84) u127 127),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1116 u24 24),(R Z5328 u84 84),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u102 Z1969 102),(R Z6360 u92 92),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2890,(R (R Z7462 u16 16) u80 80),Z2890,Z2890⟩⟩,⟨⟨(R Z404 u80 80),Z4806,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u93 Z1281 93),(R (R Z5505 u63 63) u127 127),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2231,Z6658,Z2231,Z2231⟩,⟨Z3327,(R Z7646 u24 24),Z3327,Z3327⟩⟩,⟨⟨Z554,Z4998,Z554,Z554⟩,⟨(R Z1437 u60 60),Z5732,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u49 Z2505 49),(R Z6855 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3555⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3856,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z931 u84 84),(R Z5204 u84 84),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1712,Z6196,Z1712,Z1712⟩,⟨(R Z2757 u38 38),(R (R Z7342 u24 24) u64 64),(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨(R u102 Z293 102),Z4534,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1144,(R (R (R Z5372 u63 63) u84 84) u127 127),Z1144,Z1144⟩,⟨(R u103 (R Z2027 u101 101) 103),Z6416,(R u103 (R Z2027 u101 101) 103),(R u103 (R Z2027 u101 101) 103)⟩,⟨(R u124 Z2976 124),(R Z7507 u24 24),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z472,(R Z4863 u100 100),Z472,Z472⟩,⟨Z1323,(R (R Z5571 u63 63) u127 127),Z1323,Z1323⟩,⟨(R u44 Z2255 44),(R (R Z6749 u16 16) u80 80),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3385,(R Z7694 u92 92),Z3385,Z3385⟩⟩,⟨⟨Z579,Z5043,Z579,Z579⟩,⟨(R u93 Z1490 93),(R (R (R Z5778 u63 63) u100 100) u127 127),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2524 49),(R (R (R Z6935 u16 16) u80 80) u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4030,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z984 u84 84),Z5243,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u103 Z1808 103),Z6276,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u103 Z2823 103),(R (R Z7409 u16 16) u80 80),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z334,(R (R Z4706 u63 63) u127 127),Z334,Z334⟩,⟨Z1182,Z5418,Z1182,Z1182⟩,⟨(R u102 Z2070 102),(R Z6494 u92 92),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨Z3041,(R Z7560 u64 64),Z3041,Z3041⟩⟩,⟨⟨Z501,Z4915,Z501,Z501⟩,⟨Z1362,(R Z5613 u100 100),Z1362,Z1362⟩,⟨(R u109 (R Z2328 u101 101) 109),(R (R Z6789 u16 16) u80 80),(R u109 (R Z2328 u101 101) 109),(R u109 (R Z2328 u101 101) 109)⟩,⟨Z3463,(R Z7762 u64 64),Z3463,Z3463⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5083 u84 84),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1506 29),Z5966,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2556 113),(R (R (R Z7070 u16 16) u24 24) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3763,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z747 u16 16),Z5122,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1581 93),Z6020,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2613 113),(R (R Z7188 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4258 u84 84),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u29 Z1057 29),Z5298,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1834,(R (R Z6330 u16 16) u80 80),Z1834,Z1834⟩,⟨Z2876,(R (R (R Z7438 u16 16) u80 80) u92 92),Z2876,Z2876⟩⟩,⟨⟨Z382,Z4779,Z382,Z382⟩,⟨Z1243,(R Z5468 u100 100),Z1243,Z1243⟩,⟨(R Z2183 u108 108),(R Z6568 u64 64),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u124 Z3307 124),(R Z7626 u64 64),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩,⟨⟨Z536,Z4961,Z536,Z536⟩,⟨Z1412,Z5689,Z1412,Z1412⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6829 u92 92),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3817,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5173,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1654 u92 92),Z6116,(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R u49 Z2682 49),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z281,Z4346,Z281,Z281⟩,⟨(R Z1121 u24 24),(R (R Z5342 u84 84) u100 100),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u102 (R Z1973 u101 101) 102),Z6368,(R u102 (R Z1973 u101 101) 102),(R u102 (R Z1973 u101 101) 102)⟩,⟨(R u113 Z2921 113),(R (R Z7474 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u1 Z414 1),Z4813,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u93 Z1293 93),Z5525,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2237 u108 108),Z6680,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3337,(R (R Z7659 u24 24) u64 64),Z3337,Z3337⟩⟩,⟨⟨Z558,Z5006,Z558,Z558⟩,⟨(R u29 Z1469 29),Z5738,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u113 Z2509 113),(R Z6873 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3868,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z936,Z5217,Z936,Z936⟩,⟨(R Z1737 u38 38),Z6216,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u102 Z2772 102),(R Z7376 u64 64),(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨Z308,(R Z4561 u100 100),Z308,Z308⟩,⟨Z1148,(R (R Z5378 u84 84) u100 100),Z1148,Z1148⟩,⟨Z2048,Z6440,Z2048,Z2048⟩,⟨(R u124 Z2988 124),(R (R Z7521 u64 64) u92 92),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z483,(R (R Z4888 u63 63) u127 127),Z483,Z483⟩,⟨Z1332,Z5577,Z1332,Z1332⟩,⟨(R u45 Z2297 45),(R Z6767 u24 24),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3417,(R (R Z7711 u64 64) u92 92),Z3417,Z3417⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z5053 u63 63) u127 127),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u93 Z1494 93),Z5838,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2528 49),Z6949,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3617⟩⟩,⟨⟨⟨Z158,(R Z4083 u100 100),Z158,Z158⟩,⟨Z991,Z5254,Z991,Z991⟩,⟨(R Z1815 u100 100),(R (R Z6296 u16 16) u80 80),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2840,(R (R Z7415 u16 16) u80 80),Z2840,Z2840⟩⟩,⟨⟨(R u103 Z341 103),Z4734,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1187,Z5426,Z1187,Z1187⟩,⟨(R u45 Z2096 45),(R Z6510 u92 92),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u124 Z3083 124),(R Z7568 u24 24),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z505,(R Z4921 u84 84),Z505,Z505⟩,⟨Z1370,(R (R Z5637 u63 63) u127 127),Z1370,Z1370⟩,⟨(R u45 Z2333 45),(R Z6795 u92 92),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3488,(R Z7775 u64 64),Z3488,Z3488⟩⟩,⟨⟨(R Z693 u16 16),Z5091,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5974,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨Z2575,(R (R (R Z7081 u16 16) u64 64) u80 80),Z2575,Z2575⟩,Z3668⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30945 ok30945)
