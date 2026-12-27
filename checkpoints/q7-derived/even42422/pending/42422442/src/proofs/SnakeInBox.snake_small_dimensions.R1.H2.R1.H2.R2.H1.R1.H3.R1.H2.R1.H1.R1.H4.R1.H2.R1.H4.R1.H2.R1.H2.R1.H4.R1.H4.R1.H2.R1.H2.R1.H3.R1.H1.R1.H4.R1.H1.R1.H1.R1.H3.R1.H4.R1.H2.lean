import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s30018 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13086752803) (lf 57349) (lf 57349)) (node (lf 92487031301390908245950482) (lf 819749696624312364) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 135804250415303) (lf 1144024264971386952) (lf 135804250415303) (lf 135804250415303)) (node (lf 66528440279127) (lf 7305649321597894688782) (lf 66528440279127) (lf 66528440279127))) (node (node (lf 9597722763) (lf 131954483036212) (lf 9597722763) (lf 9597722763)) (node (lf 1564843) (lf 918829986595995694) (lf 1564843) (lf 1564843)) (node (lf 827459) (lf 138554572243040) (lf 827459) (lf 827459)) (node (lf 2056427) (lf 1044936279626416164) (lf 2056427) (lf 2056427))) (node (node (lf 5838921751) (lf 6443089987) (lf 5838921751) (lf 5838921751)) (node (lf 98531217785703672605851654) (lf 918833285667848244) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13282196222757367775272) (lf 1130534358420930582) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3359007) (lf 1153035866970128452) (lf 3359007) (lf 3359007))) (node (node (lf 126455515512966) (lf 9297978760649094119464) (lf 126455515512966) (lf 126455515512966)) (node (lf 130305886871749) (lf 1116992771199860790) (lf 130305886871749) (lf 130305886871749)) (node (lf 140203907735787) (lf 972859992011096072) (lf 140203907735787) (lf 140203907735787)) (lf 3424599))) (node (node (node (lf 873778601320824964) (lf 1135014319756378152) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 99517816152213) (lf 918828887218683948) (lf 99517816152213) (lf 99517816152213)) (node (lf 778333) (lf 1080981572004003916) (lf 778333) (lf 778333)) (node (lf 140204310421719) (lf 140751985033230) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1155205) (lf 1144021519950659638) (lf 1155205) (lf 1155205)) (node (lf 1548461) (lf 1080976072432517166) (lf 1548461) (lf 1548461)) (node (lf 1925315) (lf 1130531058946473992) (lf 1925315) (lf 1925315)) (node (lf 2089087) (lf 8560226089090658467876) (lf 2089087) (lf 2089087))) (node (node (lf 1810581) (lf 139646433132611) (lf 1810581) (lf 1810581)) (node (lf 57729259986953) (lf 1144013269855010868) (lf 57729259986953) (lf 57729259986953)) (node (lf 9150634525732254580904) (lf 138003206406212) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3375413) (lf 8781695123058330501190) (lf 3375413) (lf 3375413))) (node (node (lf 128105521160329) (lf 918826688598081576) (lf 128105521160329) (lf 128105521160329)) (node (lf 43435743043599) (lf 1117004865827602496) (lf 43435743043599) (lf 43435743043599)) (node (lf 132507192074449) (lf 972886380290555912) (lf 132507192074449) (lf 132507192074449)) (lf 3162467))) (node (node (node (lf 11074117765) (lf 1116999921515298860) (lf 11074117765) (lf 11074117765)) (node (lf 1396149973036711958) (lf 1116987273641623596) (lf 1396149973036711958) (lf 1396149973036711958)) (node (lf 1126021967398977738) (lf 1117010363385823310) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 206716307144808) (lf 1153035863748902932) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 11745222795) (lf 138546787123235) (lf 11745222795) (lf 11745222795)) (node (lf 17114325167) (lf 131953073061934) (lf 17114325167) (lf 17114325167)) (node (lf 15638241445) (lf 1130534357749841932) (lf 15638241445) (lf 15638241445)) (node (lf 141304358969585) (lf 891820490707484740) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 29140078338053) (lf 139646433230915) (lf 29140078338053) (lf 29140078338053)) (node (lf 128106595147913) (lf 100062001102902) (lf 128106595147913) (lf 128106595147913)) (node (lf 13429788191944845590604) (lf 140754334302278) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3506497) (lf 140753462034542) (lf 3506497) (lf 3506497))) (node (node (lf 7315234829) (lf 1144006672785244200) (lf 7315234829) (lf 7315234829)) (node (lf 14027432137) (lf 117654187327552) (lf 14027432137) (lf 14027432137)) (node (lf 16577880275) (lf 9076861008551869251592) (lf 16577880275) (lf 16577880275)) (lf 3309935))) (node (node (node (lf 10134610055) (lf 95663954616366) (lf 10134610055) (lf 10134610055)) (node (lf 136901614280873) (lf 810743595673223214) (lf 136901614280873) (lf 136901614280873)) (node (lf 6376054863) (lf 138546787385428) (lf 6376054863) (lf 6376054863)) (node (lf 141303956185305) (lf 1071957876451164182) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 10134659219) (lf 112163272900684) (lf 10134659219) (lf 10134659219)) (node (lf 97926681115943860034904130) (lf 819754094670823476) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16577798375) (lf 1130511268542185492) (lf 16577798375) (lf 16577798375)) (node (lf 3482023) (lf 130856380727406) (lf 3482023) (lf 3482023))) (node (node (lf 1026919682631073957) (lf 774711500119310376) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 5302231115) (lf 100062001217590) (lf 5302231115) (lf 5302231115)) (node (lf 139104127590573) (lf 1130537662458789992) (lf 139104127590573) (lf 139104127590573)) (lf 3391821)) (node (node (lf 11142328850567594852366) (lf 7895990184446622285868) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 64327135043605) (lf 918844280784126024) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104664576181) (lf 972885281047347212) (lf 139104664576181) (lf 139104664576181)) (lf 3219847)))) (node (node (node (node (lf 286727) (lf 107213658521640) (lf 286727) (lf 286727)) (node (lf 12282388627) (lf 9371765739143089799212) (lf 12282388627) (lf 12282388627)) (node (lf 8191327264458147414166) (lf 9372062992111659581512) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 113039213253971786519593014) (lf 8707601871202370748430) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 13624270987) (lf 900827140072210486) (lf 13624270987) (lf 13624270987)) (node (lf 2056363) (lf 95663954591790) (lf 2056363) (lf 2056363)) (node (lf 843811) (lf 1144052852273938528) (lf 843811) (lf 843811)) (node (lf 14020088513050675347516) (lf 7305793448880598712356) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 100065692762246) (lf 138546787237955) (lf 100065692762246) (lf 100065692762246)) (node (lf 127007083520135) (lf 9150503893848021368884) (lf 127007083520135) (lf 127007083520135)) (node (lf 136904835915977) (lf 138001864130628) (lf 136904835915977) (lf 136904835915977)) (node (lf 3490079) (lf 1153049061109858372) (lf 3490079) (lf 3490079))) (node (node (lf 2751766537) (lf 92365419708456) (lf 2751766537) (lf 2751766537)) (node (lf 130306960629957) (lf 1144046258962284598) (lf 130306960629957) (lf 130306960629957)) (node (lf 140203907735727) (lf 891813890416492552) (lf 140203907735727) (lf 140203907735727)) (lf 3391835))) (node (node (node (lf 2483101701) (lf 107213926957100) (lf 2483101701) (lf 2483101701)) (node (lf 101716973625493) (lf 1080976072298299436) (lf 101716973625493) (lf 101716973625493)) (node (lf 680011) (lf 1135019264605683788) (lf 680011) (lf 680011)) (node (lf 140204310323383) (lf 828752501322055700) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1679501) (lf 5235015715) (lf 1679501) (lf 1679501)) (node (lf 4362592311) (lf 131953072914478) (lf 4362592311) (lf 4362592311)) (node (lf 7315726437) (lf 1130538755527983112) (lf 7315726437) (lf 7315726437)) (node (lf 14093884496544902398014) (lf 9076734923155465437220) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 14832279693) (lf 131955757334595) (lf 14832279693) (lf 14832279693)) (node (lf 57729796874249) (lf 9371909858729212428340) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040960235) (lf 1130537660042870852) (lf 16040960235) (lf 16040960235)) (node (lf 3522869) (lf 1044953874765250640) (lf 3522869) (lf 3522869))) (node (node (lf 90068884478223274941366282) (lf 9298077839840896450600) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 100948774286038799349235726) (lf 117653516173376) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 141303419347153) (lf 8560226073697495678984) (lf 141303419347153) (lf 141303419347153)) (lf 3178857))) (node (node (node (lf 13221798021) (lf 878300895061114926) (lf 13221798021) (lf 13221798021)) (node (lf 12416639127) (lf 9150548925446248644652) (lf 12416639127) (lf 12416639127)) (node (lf 8389402717) (lf 136347495694414) (lf 8389402717) (lf 8389402717)) (node (lf 141303956300009) (lf 1153051256911921172) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1171597) (lf 139651063988288) (lf 1171597) (lf 1171597)) (node (lf 565315) (lf 1117024660661141550) (lf 565315) (lf 565315)) (node (lf 16443547845) (lf 1130485979371716622) (lf 16443547845) (lf 16443547845)) (node (lf 141304291885296) (lf 140750643200068) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 88255274414891845003001860) (lf 138554572242979) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 119310502109321) (lf 1144014369366474806) (lf 119310502109321) (lf 119310502109321)) (node (lf 132507057873101) (lf 1130534362313244752) (lf 132507057873101) (lf 132507057873101)) (node (lf 3195205) (lf 9076870070726705397868) (lf 3195205) (lf 3195205))) (node (node (lf 103915460010125) (lf 131952670408744) (lf 103915460010125) (lf 103915460010125)) (node (lf 1728595) (lf 1144031961552699456) (lf 1728595) (lf 1728595)) (node (lf 68727597867123) (lf 828744804203675660) (lf 68727597867123) (lf 68727597867123)) (lf 3309941))) (node (node (node (lf 13355901063) (lf 1116999921649516590) (lf 13355901063) (lf 13355901063)) (node (lf 136351858458792) (lf 1080962878292787246) (lf 136351858458792) (lf 136351858458792)) (node (lf 778319) (lf 139654083887188) (lf 778319) (lf 778319)) (node (lf 9445854497302812360920) (lf 972886381230080022) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 945853788350218387) (lf 963882483530252364) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 97926681115943859833552900) (lf 98961281515572) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040911047) (lf 1130531059751780372) (lf 16040911047) (lf 16040911047)) (node (lf 3227913) (lf 140753059119208) (lf 3227913) (lf 3227913))) (node (node (lf 12282355881) (lf 783718699776720936) (lf 12282355881) (lf 12282355881)) (node (lf 1679437) (lf 1144014369366589494) (lf 1679437) (lf 1679437)) (node (lf 9298240007368016167084) (lf 1130538762238869612) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3359055)) (node (node (lf 16040583343) (lf 810742495222071340) (lf 16040583343) (lf 16040583343)) (node (lf 12544308434414017740820) (lf 131954817744968) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 139104664461493) (lf 1153035863212032012) (lf 139104664461493) (lf 139104664461493)) (lf 3441021)))) (node (node (node (node (lf 1204357) (lf 107213658636328) (lf 1204357) (lf 1204357)) (node (lf 1482805) (lf 963864884029161516) (lf 1482805) (lf 1482805)) (node (lf 9076798001593970114710) (lf 1135019264605536332) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905775538391) (lf 118759604994062) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1206988890263601156) (lf 100062001127478) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 4362575917) (lf 1144009971319963694) (lf 4362575917) (lf 4362575917)) (node (lf 1892581) (lf 1130484879457419272) (lf 1892581) (lf 1892581)) (node (lf 141304224719085) (lf 8781532974780047196196) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 117659959222406) (lf 117660831105108) (lf 117659959222406) (lf 117659959222406)) (node (lf 8486466154191170060422) (lf 98962489589812) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 132506789388457) (lf 138004280049768) (lf 132506789388457) (lf 132506789388457)) (node (lf 3309861) (lf 972891882009526342) (lf 3309861) (lf 3309861))) (node (node (lf 11342749833) (lf 900812289685913640) (lf 11342749833) (lf 11342749833)) (node (lf 8707800064226900869260) (lf 109956397858880) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1080995317913796782) (lf 140749837500424) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 3318163))) (node (node (node (lf 4630618117) (lf 94563637682220) (lf 4630618117) (lf 4630618117)) (node (lf 134702322458773) (lf 963864884029276204) (lf 134702322458773) (lf 134702322458773)) (node (lf 1810635) (lf 9372081008709192351820) (lf 1810635) (lf 1810635)) (node (lf 9372063017957968363702) (lf 972867689397911572) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 112711552835717) (lf 117653516083264) (lf 112711552835717) (lf 112711552835717)) (node (lf 4228309039) (lf 95663954755630) (lf 4228309039) (lf 4228309039)) (node (lf 7852630117) (lf 1130485979237498892) (lf 7852630117) (lf 7852630117)) (node (lf 140204310388959) (lf 1071975469576732708) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 157236471513110) (lf 1135024766928781398) (lf 157236471513110) (lf 157236471513110)) (node (lf 119310502125765) (lf 1144013269855109172) (lf 119310502125765) (lf 119310502125765)) (node (lf 9224444023324234301610) (lf 936857582399258694) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3506487) (lf 1153049061915164752) (lf 3506487) (lf 3506487))) (node (node (lf 11745452171) (lf 131952670261288) (lf 11745452171) (lf 11745452171)) (node (lf 44535523156041) (lf 138546787237952) (lf 44535523156041) (lf 44535523156041)) (node (lf 1153054011731837136) (lf 1071975467697684488) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 3342697))) (node (node (node (lf 4764803079) (lf 107214061174830) (lf 4764803079) (lf 4764803079)) (node (lf 16577388723) (lf 1116987273641721900) (lf 16577388723) (lf 16577388723)) (node (lf 16980353229) (lf 139654083887182) (lf 16980353229) (lf 16980353229)) (node (lf 136905775456441) (lf 7674584207470803320854) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1712271) (lf 963880277192015907) (lf 1712271) (lf 1712271)) (node (lf 1614019) (lf 9372062977818008420398) (lf 1614019) (lf 1614019)) (node (lf 1892455) (lf 1130517865209397262) (lf 1892455) (lf 1892455)) (node (lf 3187075) (lf 1098987173078532166) (lf 3187075) (lf 3187075))) (node (node (lf 125905692598437) (lf 139654083887171) (lf 125905692598437) (lf 125905692598437)) (node (lf 128107668906121) (lf 7896125297933001785398) (lf 128107668906121) (lf 128107668906121)) (node (lf 130307900154029) (lf 138004280311912) (lf 130307900154029) (lf 130307900154029)) (lf 3162439)) (node (node (lf 1062952877763674276) (lf 1135039058768003112) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 102158438002440724053245970) (lf 139646433230912) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 68727597867061) (lf 7231862344203410636812) (lf 68727597867061) (lf 68727597867061)) (lf 3277175))) (node (node (node (lf 9740205152082650513412) (lf 1144021519413788718) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 516147) (lf 819750793988456494) (lf 516147) (lf 516147)) (node (lf 1585320401457348688) (lf 131955757416534) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 9445854497302006923448) (lf 140751985098774) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 12147925139) (lf 1117004870861127756) (lf 12147925139) (lf 12147925139)) (node (lf 918844288368394372) (lf 131953475452980) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1892551) (lf 140754333892628) (lf 1892551) (lf 1892551)) (node (lf 3195149) (lf 7674737355146901635140) (lf 3195149) (lf 3195149))) (node (node (lf 15503646889) (lf 7379508369780556333096) (lf 15503646889) (lf 15503646889)) (node (lf 44535388872717) (lf 1116992771199762486) (lf 44535388872717) (lf 44535388872717)) (node (lf 69826438324303) (lf 140754334629998) (lf 69826438324303) (lf 69826438324303)) (lf 3244369)) (node (node (lf 4362461229) (lf 1080962878158569516) (lf 4362461229) (lf 4362461229)) (node (lf 65427317907527) (lf 109957605916744) (lf 65427317907527) (lf 65427317907527)) (node (lf 1117027414004498612) (lf 1153055654421626892) (lf 1117027414004498612) (lf 1117027414004498612)) (lf 3359103)))) (node (node (node (node (lf 1597575) (lf 107213658783784) (lf 1597575) (lf 1597575)) (node (lf 11363716799950764670996) (lf 1135001672419377196) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 16644776150) (lf 131955086229580) (lf 16644776150) (lf 16644776150)) (node (lf 140204444672183) (lf 8560181040999756775438) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1155211) (lf 131954483052598) (lf 1155211) (lf 1155211)) (node (lf 8389107757) (lf 9298059828740921819182) (lf 8389107757) (lf 8389107757)) (node (lf 1925351) (lf 1130512367248523272) (lf 1925351) (lf 1925351)) (node (lf 9445872513900345131196) (lf 8560181053094384680996) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 18790662152) (lf 16107724884) (lf 18790662152) (lf 18790662152)) (node (lf 57729259987013) (lf 98962489638964) (lf 57729259987013) (lf 57729259987013)) (node (lf 136904835670185) (lf 138005219573878) (lf 136904835670185) (lf 136904835670185)) (node (lf 3244337) (lf 1071975471858434118) (lf 3244337) (lf 3244337))) (node (node (lf 15637749897) (lf 1080973873006575656) (lf 15637749897) (lf 15637749897)) (node (lf 61028331806791) (lf 112155823800384) (lf 61028331806791) (lf 61028331806791)) (node (lf 132507192107241) (lf 8560172030501967134728) (lf 132507192107241) (lf 132507192107241)) (lf 3473761))) (node (node (node (lf 10000343173) (lf 94564442988588) (lf 10000343173) (lf 10000343173)) (node (lf 9002839869819446395028) (lf 1144008871808450604) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 2056415) (lf 138546787287118) (lf 2056415) (lf 2056415)) (node (lf 2039929) (lf 1044936278552674324) (lf 2039929) (lf 2039929))) (node (node (lf 5301723147) (lf 16106651683) (lf 5301723147) (lf 5301723147)) (node (lf 8523341871) (lf 963865984212058158) (lf 8523341871) (lf 8523341871)) (node (lf 6778560549) (lf 1130517865075179532) (lf 6778560549) (lf 6778560549)) (node (lf 9445881521099197104318) (lf 8781695104366632828964) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 352291) (lf 136347495694403) (lf 352291) (lf 352291)) (node (lf 128107132035271) (lf 918834384642506806) (lf 128107132035271) (lf 128107132035271)) (node (lf 59930564993069) (lf 1130533262130511942) (lf 59930564993069) (lf 59930564993069)) (node (lf 3350935) (lf 1099005866923688040) (lf 3350935) (lf 3350935))) (node (node (lf 3020251173) (lf 92365419872296) (lf 3020251173) (lf 3020251173)) (node (lf 1513254010252525640) (lf 16106815552) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 7852679251) (lf 8707908112678497615880) (lf 7852679251) (lf 7852679251)) (lf 3162479))) (node (node (node (lf 9597689991) (lf 95663149309998) (lf 9597689991) (lf 9597689991)) (node (lf 9076653869361651925142) (lf 9372080991117006307372) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510338135) (lf 1135024762163740756) (lf 6510338135) (lf 6510338135)) (node (lf 141303956283577) (lf 891813891356016662) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1712265) (lf 131954818703432) (lf 1712265) (lf 1712265)) (node (lf 1613893) (lf 7527091336166825705524) (lf 1613893) (lf 1613893)) (node (lf 7986864231) (lf 1130537656418992142) (lf 7986864231) (lf 7986864231)) (node (lf 3293443) (lf 1098992670636671056) (lf 3293443) (lf 3293443))) (node (node (lf 125906229502117) (lf 1144052852273938499) (lf 125906229502117) (lf 125906229502117)) (node (lf 8560262138234951729288) (lf 9298077847537477845046) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 139104396091597) (lf 138005219836022) (lf 139104396091597) (lf 139104396091597)) (lf 3342663)) (node (node (lf 1062952877763625100) (lf 783720897457799212) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 64327135158341) (lf 1135043453861691456) (lf 64327135158341) (lf 64327135158341)) (node (lf 112434676557187077582389332) (lf 8560027917512914272268) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 3424633))) (node (node (node (lf 13490004101) (lf 98961684193332) (lf 13490004101) (lf 13490004101)) (node (lf 1548467) (lf 819750796135940142) (lf 1548467) (lf 1548467)) (node (lf 193520556818512) (lf 1144046261109768278) (lf 193520556818512) (lf 193520556818512)) (node (lf 1040507) (lf 882806693040783396) (lf 1040507) (lf 1040507))) (node (node (lf 188435) (lf 5637783619) (lf 188435) (lf 188435)) (node (lf 1630279) (lf 900818886755680308) (lf 1630279) (lf 1630279)) (node (lf 13282196222757368004680) (lf 1130517865746268182) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3244303) (lf 1153030369411907652) (lf 3244303) (lf 3244303))) (node (node (lf 15503581319) (lf 819747495453573160) (lf 15503581319) (lf 15503581319)) (node (lf 100344827939109294114947140) (lf 1080981570527608886) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 69826438094895) (lf 9002641686692668473352) (lf 69826438094895) (lf 69826438094895)) (lf 3473749)) (node (node (lf 167130062766120) (lf 7527091331768779194412) (lf 167130062766120) (lf 167130062766120)) (node (lf 119311441748167) (lf 1080981571735568456) (lf 119311441748167) (lf 119311441748167)) (node (lf 69827109511283) (lf 7674521152677973508110) (lf 69827109511283) (lf 69827109511283)) (lf 3473791))))) (node (node (node (node (node (lf 90117) (lf 13086916643) (lf 90117) (lf 90117)) (node (lf 12282405043) (lf 1080963977670213676) (lf 12282405043) (lf 12282405043)) (node (lf 119311441649815) (lf 1135039060915486792) (lf 119311441649815) (lf 119311441649815)) (node (lf 66528440148023) (lf 7674584203072756809742) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 11476770955) (lf 100059853537315) (lf 11476770955) (lf 11476770955)) (node (lf 2056383) (lf 95662746632238) (lf 2056383) (lf 2056383)) (node (lf 827427) (lf 139654083887200) (lf 827427) (lf 827427)) (node (lf 2072701) (lf 1062950678135930916) (lf 2072701) (lf 2072701))) (node (node (lf 5838921751) (lf 13087014990) (lf 5838921751) (lf 5838921751)) (node (lf 98531217821732469624815622) (lf 7896125296833490157620) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13282196222757233557544) (lf 1130537656955863062) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3408159) (lf 1044953873959944260) (lf 3408159) (lf 3408159))) (node (node (lf 126456052383878) (lf 900812289283194920) (lf 126456052383878) (lf 126456052383878)) (node (lf 121510062301381) (lf 1135007169977778230) (lf 121510062301381) (lf 121510062301381)) (node (lf 132507192090799) (lf 7674584199774221926408) (lf 132507192090799) (lf 132507192090799)) (lf 3490135))) (node (node (node (lf 1089541) (lf 1144021519011135528) (lf 1089541) (lf 1089541)) (node (lf 134702322573461) (lf 918828887621337132) (lf 134702322573461) (lf 134702322573461)) (node (lf 761939) (lf 9298122895628379537484) (lf 761939) (lf 761939)) (node (lf 140204310421687) (lf 9076861011850404134926) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 11610988677) (lf 109955995140131) (lf 11610988677) (lf 11610988677)) (node (lf 16980091053) (lf 9298077843139431333934) (lf 16980091053) (lf 16980091053)) (node (lf 1990851) (lf 1130533257969762312) (lf 1990851) (lf 1990851)) (node (lf 69826975227999) (lf 8707800041680603316260) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 1548429) (lf 139651063988308) (lf 1548429) (lf 1548429)) (node (lf 57729796874309) (lf 963869282746941492) (lf 57729796874309) (lf 57729796874309)) (node (lf 9150666052579047833768) (lf 1130531062973005892) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3391797) (lf 1153049061244076102) (lf 3391797) (lf 3391797))) (node (node (lf 1044936279962452104) (lf 918826689403387944) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 61028197556239) (lf 1135019264605519936) (lf 61028197556239) (lf 61028197556239)) (node (lf 141303419363537) (lf 8560181037701221892104) (lf 141303419363537) (lf 141303419363537)) (lf 3195235))) (node (node (node (lf 13221601413) (lf 1135014320024813612) (lf 13221601413) (lf 13221601413)) (node (lf 11437512784544503578646) (lf 1135001672419541036) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1810525) (lf 1135024762163740750) (lf 1810525) (lf 1810525)) (node (lf 141303956300021) (lf 1098997066267262996) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 11745222791) (lf 138546787147840) (lf 11745222791) (lf 11745222791)) (node (lf 139650796011694) (lf 1116988373153349678) (lf 139650796011694) (lf 139650796011694)) (node (lf 16443613413) (lf 1130537656284774412) (lf 16443613413) (lf 16443613413)) (node (lf 141304224751857) (lf 936856486981271620) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 55528894341157) (lf 139651063988320) (lf 55528894341157) (lf 55528894341157)) (node (lf 119311039013061) (lf 131953609670710) (lf 119311039013061) (lf 119311039013061)) (node (lf 13429788191944845590572) (lf 138003206504528) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3522881) (lf 140753864687732) (lf 3522881) (lf 3522881))) (node (node (lf 95119232770189) (lf 963862685677174824) (lf 95119232770189) (lf 95119232770189)) (node (lf 16174948557) (lf 131955757334592) (lf 16174948557) (lf 16174948557)) (node (lf 16577880243) (lf 6051171644292049518604) (lf 16577880243) (lf 16577880243)) (lf 3342703))) (node (node (node (lf 1171591) (lf 107214061436974) (lf 1171591) (lf 1171591)) (node (lf 101717040857256) (lf 810743596075876398) (lf 101717040857256) (lf 101717040857256)) (node (lf 8523604055) (lf 139646433230932) (lf 8523604055) (lf 8523604055)) (node (lf 141303956185273) (lf 1098979474215436310) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12013707411) (lf 112155823800387) (lf 12013707411) (lf 12013707411)) (node (lf 97926090784102505085681668) (lf 1080963978207084596) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15638257863) (lf 1130512368053829652) (lf 15638257863) (lf 15638257863)) (node (lf 3547567) (lf 134154915610740) (lf 3547567) (lf 3547567))) (node (node (lf 1026915284316102788) (lf 774711500521963560) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 15772262603) (lf 131953609785398) (lf 15772262603) (lf 15772262603)) (node (lf 130307497500845) (lf 140754334580840) (lf 130307497500845) (lf 130307497500845)) (lf 3440973)) (node (node (lf 11745452175) (lf 783720899605282860) (lf 11745452175) (lf 11745452175)) (node (lf 12544308438262509879364) (lf 1080976074177347656) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 139104933028069) (lf 8560181039900245147660) (lf 139104933028069) (lf 139104933028069)) (lf 3375485)))) (node (node (node (node (lf 77978150488493595035746308) (lf 900827139132686376) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 16308953267) (lf 918828887084367916) (lf 16308953267) (lf 16308953267)) (node (lf 9076798002144061571222) (lf 112155823816780) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 113038991888536552793096246) (lf 8781388847497343172622) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 909820592747806859) (lf 107214598209590) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 1126004373065187498) (lf 131953072799790) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 942187) (lf 1135043461646352504) (lf 942187) (lf 942187)) (node (lf 14020088513050675216444) (lf 7674728330355460833316) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 117657878806662) (lf 138551552344142) (lf 117657878806662) (lf 117657878806662)) (node (lf 1035945575462789314) (lf 9298077846437966217268) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 128108608430249) (lf 138001998348358) (lf 128108608430249) (lf 128108608430249)) (node (lf 3522847) (lf 9076861041537218084932) (lf 3522847) (lf 3522847))) (node (node (lf 7046766629) (lf 131952670146600) (lf 7046766629) (lf 7046766629)) (node (lf 130305886822541) (lf 9298276005921082507318) (lf 130305886822541) (lf 130305886822541)) (node (lf 140203773485231) (lf 118759604944904) (lf 140203773485231) (lf 140203773485231)) (lf 3440987))) (node (node (node (lf 4630585349) (lf 900827139401121836) (lf 4630585349) (lf 4630585349)) (node (lf 134702591025317) (lf 9150503889449974857772) (lf 134702591025317) (lf 134702591025317)) (node (lf 12765696389844770111562) (lf 1135039061183922252) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 140204310192311) (lf 7231862348601457147924) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 13758734477) (lf 13086867520) (lf 13758734477) (lf 13758734477)) (node (lf 4362592303) (lf 1135002771931119662) (lf 4362592303) (lf 4362592303)) (node (lf 7852597349) (lf 140754333794312) (lf 7852597349) (lf 7852597349)) (node (lf 14093884496544365527102) (lf 1153035864822644772) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 120958896734348) (lf 131955758227542) (lf 120958896734348) (lf 120958896734348)) (node (lf 12101532530700077023300) (lf 131953475715124) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 15906726059) (lf 1130538759554515012) (lf 15906726059) (lf 15906726059)) (node (lf 3359031) (lf 1062968273274765392) (lf 3359031) (lf 3359031))) (node (node (lf 11745468587) (lf 9371864816135868874792) (lf 11745468587) (lf 11745468587)) (node (lf 100949364644900102929465358) (lf 6443089984) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 141303419314385) (lf 8707800026287440527368) (lf 141303419314385) (lf 141303419314385)) (lf 3211625))) (node (node (node (lf 1105927) (lf 819750793317302307) (lf 1105927) (lf 1105927)) (node (lf 16577405111) (lf 9298122878036193493036) (lf 16577405111) (lf 16577405111)) (node (lf 6241820749) (lf 138546787385422) (lf 6241820749) (lf 6241820749)) (node (lf 141303956299993) (lf 828752501456273430) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 14026924173) (lf 918844288233209928) (lf 14026924173) (lf 14026924173)) (node (lf 581699) (lf 1135039059170656302) (lf 581699) (lf 581699)) (node (lf 16443547813) (lf 138001058480142) (lf 16443547813) (lf 16443547813)) (node (lf 141304291852528) (lf 936857586492899398) (lf 141304291852528) (lf 141304291852528))) (node (node (lf 88255274414894044026257412) (lf 138554572243011) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 128106595131529) (lf 900819987475267638) (lf 128106595131529) (lf 128106595131529)) (node (lf 132507057873069) (lf 1130537660848177232) (lf 132507057873069) (lf 132507057873069)) (node (lf 3227973) (lf 9076897092324469669996) (lf 3227973) (lf 3227973))) (node (node (lf 130304812884133) (lf 1134999473396383784) (lf 130304812884133) (lf 130304812884133)) (node (lf 5839167571) (lf 16106913856) (lf 5839167571) (lf 5839167571)) (node (lf 68727329415253) (lf 972859992279531532) (lf 68727329415253) (lf 68727329415253)) (lf 3162487))) (node (node (node (lf 1630343) (lf 1135002771930857507) (lf 1630343) (lf 1630343)) (node (lf 516157) (lf 9150395804158429397038) (lf 516157) (lf 516157)) (node (lf 1040479) (lf 1135043453861691476) (lf 1040479) (lf 1040479)) (node (lf 9445854497302812360888) (lf 9002947939163911618582) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1220629) (lf 112156629106755) (lf 1220629) (lf 1220629)) (node (lf 125907840344261) (lf 98961684168756) (lf 125907840344261) (lf 125907840344261)) (node (lf 1958119) (lf 1130533258775068692) (lf 1958119) (lf 1958119)) (node (lf 3293449) (lf 1108015263054217324) (lf 3293449) (lf 3293449))) (node (node (lf 11745435783) (lf 7895990182247599030312) (lf 11745435783) (lf 11745435783)) (node (lf 44535388921869) (lf 963870381587464246) (lf 44535388921869) (lf 44535388921869)) (node (lf 8855504637150434525356) (lf 140754334613612) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3457359)) (node (node (lf 16040452239) (lf 7527082324569524437036) (lf 16040452239) (lf 16040452239)) (node (lf 12544308438262509764628) (lf 1135017065582280776) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 1135043461982863588) (lf 1062968268711362572) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 3473789)))) (node (node (node (node (lf 1597573) (lf 107213658685480) (lf 1597573) (lf 1597573)) (node (lf 64324987297813) (lf 94564442964012) (lf 64324987297813) (lf 64324987297813)) (node (lf 136903762043081) (lf 1144026463994495052) (lf 136903762043081) (lf 136903762043081)) (node (lf 136905775538359) (lf 1098979473678565390) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1207006482449645572) (lf 107214598307894) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 8389140541) (lf 7527172397661583638574) (lf 8389140541) (lf 8389140541)) (node (lf 1925349) (lf 1130485978969063432) (lf 1925349) (lf 1925349)) (node (lf 141304224719069) (lf 9002893903664964468772) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1543675913) (lf 6443139139) (lf 1543675913) (lf 1543675913)) (node (lf 1035945575395639430) (lf 131953475567668) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 136905372803273) (lf 138004548485228) (lf 136905372803273) (lf 136905372803273)) (node (lf 3326251) (lf 8560226107782356140102) (lf 3326251) (lf 3326251))) (node (node (lf 15637749925) (lf 900812290088566824) (lf 15637749925) (lf 15637749925)) (node (lf 8707854109071898132620) (lf 109957605818432) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1144046262788374702) (lf 7305793433487435923464) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 3375457))) (node (node (node (lf 4630683653) (lf 107213927120940) (lf 4630683653) (lf 4630683653)) (node (lf 6936804533563976614036) (lf 94564443078700) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 2056413) (lf 117653516222542) (lf 2056413) (lf 2056413)) (node (lf 9372063017957968232630) (lf 891813891221798932) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 13758734477) (lf 117660831105088) (lf 13758734477) (lf 13758734477)) (node (lf 516151) (lf 131953072963630) (lf 516151) (lf 516151)) (node (lf 7315693637) (lf 138001058463756) (lf 7315693637) (lf 7315693637)) (node (lf 9445881521099734106334) (lf 1098997067341004836) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 157236471513102) (lf 1144031966183538774) (lf 157236471513102) (lf 157236471513102)) (node (lf 128106595147973) (lf 1135039059573309492) (lf 128106595147973) (lf 128106595147973)) (node (lf 1941613) (lf 1130517868967493702) (lf 1941613) (lf 1941613)) (node (lf 3359035) (lf 9076861048134287851600) (lf 3359035) (lf 3359035))) (node (node (lf 15772016811) (lf 1134999473396236328) (lf 15772016811) (lf 15772016811)) (node (lf 53331750412365) (lf 139646433083456) (lf 53331750412365) (lf 53331750412365)) (node (lf 1153054011731804368) (lf 1098997065461956616) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 3195245))) (node (node (node (lf 1543626759) (lf 900827139535339566) (lf 1543626759) (lf 1543626759)) (node (lf 12819292311) (lf 1135001672419639340) (lf 12819292311) (lf 12819292311)) (node (lf 1810637) (lf 1144052852273938510) (lf 1810637) (lf 1810637)) (node (lf 136905775325369) (lf 972867689532129302) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1155209) (lf 963880284506996808) (lf 1155209) (lf 1155209)) (node (lf 1630403) (lf 9372080992216517935150) (lf 1630403) (lf 1630403)) (node (lf 7449944167) (lf 1130531059349127182) (lf 7449944167) (lf 7449944167)) (node (lf 3195139) (lf 140750777417798) (lf 3195139) (lf 3195139))) (node (node (lf 99517145063557) (lf 139654084452478) (lf 99517145063557) (lf 99517145063557)) (node (lf 8560262142083443769540) (lf 918834385984782390) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 139104396091621) (lf 138004548747372) (lf 139104396091621) (lf 139104396091621)) (lf 3211591)) (node (node (lf 1062944631225090188) (lf 1144046258022760488) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16309215443) (lf 136355548954688) (lf 16309215443) (lf 16309215443)) (node (lf 66528305913909) (lf 7305649320498383061004) (lf 66528305913909) (lf 66528305913909)) (lf 3309943))) (node (node (node (lf 11342520455) (lf 107214463828020) (lf 11342520455) (lf 11342520455)) (node (lf 1007679) (lf 7527091332868290822190) (lf 1007679) (lf 1007679)) (node (lf 1585320401457348688) (lf 1117010363385905238) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 9445854496202495295672) (lf 1153049058022850582) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 12147925125) (lf 1135019269370642508) (lf 12147925125) (lf 12147925125)) (node (lf 8412634141899923931268) (lf 1116991671687970868) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1908841) (lf 138001058545686) (lf 1908841) (lf 1908841)) (node (lf 3244301) (lf 972886384317087812) (lf 3244301) (lf 3244301))) (node (node (lf 15503532167) (lf 7527082322370501181480) (lf 15503532167) (lf 15503532167)) (node (lf 59928820162573) (lf 1135007169977679926) (lf 59928820162573) (lf 59928820162573)) (node (lf 69826438324271) (lf 140754334679156) (lf 69826438324271) (lf 69826438324271)) (lf 3195219)) (node (node (lf 4362461225) (lf 9297969755648862617644) (lf 4362461225) (lf 4362461225)) (node (lf 65426780905495) (lf 131954817794120) (lf 65426780905495) (lf 65426780905495)) (node (lf 1135041812513980596) (lf 6051198666989325418510) (lf 1135041812513980596) (lf 1135041812513980596)) (lf 3383707)))) (node (node (node (node (lf 1204363) (lf 131952669949987) (lf 1204363) (lf 1204363)) (node (lf 101716973740197) (lf 1144008871808335916) (lf 101716973740197) (lf 101716973740197)) (node (lf 136354006221000) (lf 1117004865827668044) (lf 136354006221000) (lf 136354006221000)) (node (lf 136905775440087) (lf 972891878251429902) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 11610988683) (lf 1116992771199516707) (lf 11610988683) (lf 11610988683)) (node (lf 12685058221) (lf 918829986730311726) (lf 12685058221) (lf 12685058221)) (node (lf 1990887) (lf 1130517864806744072) (lf 1990887) (lf 1990887)) (node (lf 9445872513900345000124) (lf 9002902910864219226148) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 18790645768) (lf 136352529055828) (lf 18790645768) (lf 18790645768)) (node (lf 40136939708425) (lf 131953475616820) (lf 40136939708425) (lf 40136939708425)) (node (lf 9150666052579048063176) (lf 17181925560) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3309873) (lf 1098997069622706246) (lf 3309873) (lf 3309873))) (node (node (lf 101716168319113) (lf 9150485872852442087464) (lf 101716168319113) (lf 101716168319113)) (node (lf 44535523106831) (lf 963882476215304256) (lf 44535523106831) (lf 44535523106831)) (node (lf 141303419363565) (lf 8707745983091911983112) (lf 141303419363565) (lf 141303419363565)) (lf 3490145))) (node (node (node (lf 11074084997) (lf 107213927219244) (lf 11074084997) (lf 11074084997)) (node (lf 9002857884217955877012) (lf 963864884029325356) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1728715) (lf 139646433132622) (lf 1728715) (lf 1728715)) (node (lf 66528440393833) (lf 1098979474081218580) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 5301723143) (lf 16106676288) (lf 5301723143) (lf 5301723143)) (node (lf 1040447) (lf 1080981569990737966) (lf 1040447) (lf 1040447)) (node (lf 15906709733) (lf 138003205947404) (lf 15906709733) (lf 15906709733)) (node (lf 9408965512754617893054) (lf 9076843009546522525732) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 417827) (lf 136352529055840) (lf 417827) (lf 417827)) (node (lf 114912455614601) (lf 100060793143350) (lf 114912455614601) (lf 114912455614601)) (node (lf 68726792429645) (lf 1130534361642156102) (lf 68726792429645) (lf 68726792429645)) (node (lf 3375425) (lf 140753059381352) (lf 3375425) (lf 3375425))) (node (node (lf 7315234859) (lf 131952670310440) (lf 7315234859) (lf 7315234859)) (node (lf 1513262256791076936) (lf 136347495596096) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 7986896979) (lf 9003056017858387312648) (lf 7986896979) (lf 7986896979)) (lf 3244399))) (node (node (node (lf 10134560903) (lf 107214061338670) (lf 10134560903) (lf 10134560903)) (node (lf 101717107974313) (lf 810743594733699118) (lf 101717107974313) (lf 101717107974313)) (node (lf 6510338127) (lf 1144031961552699476) (lf 6510338127) (lf 6510338127)) (node (lf 136905641238745) (lf 936849887629803542) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 114358739894408) (lf 1135017070347386952) (lf 114358739894408) (lf 114358739894408)) (node (lf 46734412161093) (lf 819754093462863924) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449927751) (lf 1130538755930636302) (lf 7449927751) (lf 7449927751)) (node (lf 3318163) (lf 140751448506448) (lf 3318163) (lf 3318163))) (node (node (lf 125905692565637) (lf 1144052856904466556) (lf 125905692565637) (lf 125905692565637)) (node (lf 8560262142083443769480) (lf 9371864823832450269238) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 139104396091565) (lf 17181925592) (lf 139104396091565) (lf 139104396091565)) (lf 3424585)) (node (node (lf 1433647) (lf 7527055302971760164908) (lf 1433647) (lf 1433647)) (node (lf 46734814781461) (lf 1144050653250650176) (lf 46734814781461) (lf 46734814781461)) (node (lf 112434528969722038816768052) (lf 118759604977676) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 3449251))) (node (node (node (lf 13490266249) (lf 107214463991860) (lf 13490266249) (lf 13490266249)) (node (lf 1548459) (lf 1080963977804431406) (lf 1548459) (lf 1548459)) (node (lf 193520556802128) (lf 9298276023513268551766) (lf 193520556802128) (lf 193520556802128)) (node (lf 2072827) (lf 891813892295540772) (lf 2072827) (lf 2072827))) (node (node (lf 188423) (lf 13086916686) (lf 188423) (lf 188423)) (node (lf 47834058006599) (lf 900818887963639860) (lf 47834058006599) (lf 47834058006599)) (node (lf 13282196222757368004648) (lf 138003206029334) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3375385) (lf 972891881875308612) (lf 3375385) (lf 3375385))) (node (node (lf 15503646855) (lf 7379517376979811090472) (lf 15503646855) (lf 15503646855)) (node (lf 100344237589254090412032012) (lf 9298122883533751631926) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13503584176538450182222) (lf 7674485120582419595272) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 3490133)) (node (node (lf 167130062749736) (lf 819749695416352812) (lf 167130062749736) (lf 167130062749736)) (node (lf 119311441748119) (lf 131954817892424) (lf 119311441748119) (lf 119311441748119)) (node (lf 69827109511271) (lf 972859992413749262) (lf 69827109511271) (lf 69827109511271)) (lf 3506559))))) (node (node (node (node (node (lf 286725) (lf 117660831105059) (lf 286725) (lf 286725)) (node (lf 12148170899) (lf 9150404810258172526636) (lf 12148170899) (lf 12148170899)) (node (lf 135804653068487) (lf 1144046260170244168) (lf 135804653068487) (lf 135804653068487)) (node (lf 69826975260759) (lf 972867688995258382) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 13624254603) (lf 100060054945846) (lf 13624254603) (lf 13624254603)) (node (lf 1466539) (lf 95663149285422) (lf 1466539) (lf 1466539)) (node (lf 876647) (lf 1135043453861691488) (lf 876647) (lf 876647)) (node (lf 68727329366077) (lf 1098979475154960420) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 118209782145171) (lf 16107724878) (lf 118209782145171) (lf 118209782145171)) (node (lf 127008023060679) (lf 918833286473154612) (lf 127008023060679) (lf 127008023060679)) (node (lf 136905372803303) (lf 1130511269615927332) (lf 136905372803303) (lf 136905372803303)) (node (lf 3440927) (lf 1062968272469459012) (lf 3440927) (lf 3440927))) (node (node (lf 126456052433030) (lf 918826688061112360) (lf 126456052433030) (lf 126456052433030)) (node (lf 130306155323589) (lf 1144014369366736950) (lf 130306155323589) (lf 130306155323589)) (node (lf 140203907735783) (lf 1153011673687425032) (lf 140203907735783) (lf 140203907735783)) (lf 3539287))) (node (node (node (lf 872488965) (lf 783720896249823267) (lf 872488965) (lf 872488965)) (node (lf 103916265447589) (lf 7896125292435443646508) (lf 103916265447589) (lf 103916265447589)) (node (lf 761931) (lf 9371909871923351961676) (lf 761931) (lf 761931)) (node (lf 135805995245751) (lf 1153055654555844622) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 13758472325) (lf 109964249595968) (lf 13758472325) (lf 13758472325)) (node (lf 2072765) (lf 9371864819434403758126) (lf 2072765) (lf 2072765)) (node (lf 1089999768121016514) (lf 1130534357481406472) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 69826975227967) (lf 8781587017975575740452) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 1810573) (lf 117654187327555) (lf 1810573) (lf 1810573)) (node (lf 44535120437257) (lf 1080981570393391156) (lf 44535120437257) (lf 44535120437257)) (node (lf 9150666052578913616040) (lf 1130533261996294212) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3424565) (lf 9076861042636729712710) (lf 3424565) (lf 3424565))) (node (node (lf 1400875) (lf 1080976072029863976) (lf 1400875) (lf 1400875)) (node (lf 61028197523471) (lf 1144026463994478656) (lf 61028197523471) (lf 61028197523471)) (node (lf 141303419347177) (lf 1153030365385375752) (lf 141303419347177) (lf 141303419347177)) (lf 3260771))) (node (node (node (lf 11074183301) (lf 1144021519279570988) (lf 11074183301) (lf 11074183301)) (node (lf 12416639155) (lf 963864884700430380) (lf 12416639155) (lf 12416639155)) (node (lf 6510321749) (lf 1144031961552699470) (lf 6510321749) (lf 6510321749)) (node (lf 136905775554793) (lf 9003074038853966594068) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 95667109314694) (lf 138551552344128) (lf 95667109314694) (lf 95667109314694)) (node (lf 175926223028284) (lf 1135002771931267118) (lf 175926223028284) (lf 175926223028284)) (node (lf 15906676933) (lf 1130538755796418572) (lf 15906676933) (lf 15906676933)) (node (lf 1157564759124410608) (lf 118760410644548) (lf 1157564759124410608) (lf 1157564759124410608))) (node (node (lf 88253503491431971867082756) (lf 136355548954659) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 128107132035269) (lf 1116992771199598646) (lf 128107132035269) (lf 128107132035269)) (node (lf 13429720636300764741676) (lf 1130531063778312272) (lf 13429720636300764741676) (lf 13429720636300764741676)) (node (lf 3547567) (lf 140753998905462) (lf 3547567) (lf 3547567))) (node (node (lf 130303739125925) (lf 9298122875837170237480) (lf 130303739125925) (lf 130303739125925)) (node (lf 16174948553) (lf 1117010363385823296) (lf 16174948553) (lf 16174948553)) (node (lf 9224480056519836713138) (lf 9002677717688710758412) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3482023))) (node (node (node (lf 13355835527) (lf 131953072652323) (lf 13355835527) (lf 13355835527)) (node (lf 136351858475188) (lf 7896017207143898185774) (lf 136351858475188) (lf 136351858475188)) (node (lf 778327) (lf 136355548954708) (lf 778327) (lf 778327)) (node (lf 141303956054201) (lf 140749837615126) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 14161191059) (lf 112163272949836) (lf 14161191059) (lf 14161191059)) (node (lf 97926681079912863791333380) (lf 9297978767246163886132) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1908967) (lf 1130517865612050452) (lf 1908967) (lf 1908967)) (node (lf 3178761) (lf 17181638840) (lf 3178761) (lf 3178761))) (node (node (lf 1026919682362613892) (lf 774711501327269928) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 13758980235) (lf 1116992771199713334) (lf 13758980235) (lf 13758980235)) (node (lf 139104127393965) (lf 1130534364192292972) (lf 139104127393965) (lf 139104127393965)) (lf 3457357)) (node (node (lf 16040452267) (lf 9297942734051098345516) (lf 16040452267) (lf 16040452267)) (node (lf 12544200348022960848916) (lf 9371864833728054919240) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 139104933028021) (lf 972891878117212172) (lf 139104933028021) (lf 139104933028021)) (lf 3391869)))) (node (node (node (node (lf 1106053) (lf 918841537642201128) (lf 1106053) (lf 1106053)) (node (lf 16308920467) (lf 94563235004460) (lf 16308920467) (lf 16308920467)) (node (lf 9076770979996205891734) (lf 112156629123148) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 113039213249465437307715638) (lf 9002749776382260445198) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 1155085) (lf 963877534855512118) (lf 1155085) (lf 1155085)) (node (lf 1548349) (lf 1116988373153087534) (lf 1548349) (lf 1548349)) (node (lf 876579) (lf 1130480481410842632) (lf 876579) (lf 876579)) (node (lf 14020088513050138345532) (lf 972885282657959972) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 117659959222418) (lf 139651063988302) (lf 117659959222418) (lf 117659959222418)) (node (lf 963880284776317062) (lf 9371864822732938641460) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 136905372803301) (lf 138002669437008) (lf 136905372803301) (lf 136905372803301)) (node (lf 3195173) (lf 1153051260133146692) (lf 3195173) (lf 3195173))) (node (node (lf 7046766601) (lf 1134999473396121640) (lf 7046766601) (lf 7046766601)) (node (lf 8707854109071898132676) (lf 9372080996614564446262) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 140203773452463) (lf 1044936277747367944) (lf 140203773452463) (lf 140203773452463)) (lf 3490139))) (node (node (node (lf 1409392645) (lf 918841537910636588) (lf 1409392645) (lf 1409392645)) (node (lf 134702591025301) (lf 9298077842039919706156) (lf 134702591025301) (lf 134702591025301)) (node (lf 1827037) (lf 1144046260438679628) (lf 1827037) (lf 1827037)) (node (lf 135805189939383) (lf 7305649324896429572116) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 11610988677) (lf 5637693504) (lf 11610988677) (lf 11610988677)) (node (lf 532543) (lf 1144009971320078382) (lf 532543) (lf 532543)) (node (lf 7047258181) (lf 1130481581190922252) (lf 7047258181) (lf 7047258181)) (node (lf 141304358953199) (lf 1044953871812460580) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 157234323701774) (lf 1117010368419266646) (lf 157234323701774) (lf 157234323701774)) (node (lf 12101532530700077006856) (lf 1116991671688233012) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 16040943819) (lf 140750642700356) (lf 16040943819) (lf 16040943819)) (node (lf 3408183) (lf 1098997070293794896) (lf 3408183) (lf 3408183))) (node (node (lf 11611234443) (lf 92364614516776) (lf 11611234443) (lf 11611234443)) (node (lf 100949364644899552838074382) (lf 16106766400) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1153054011731837160) (lf 9002947931467330224136) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3228009))) (node (node (node (lf 1006706695) (lf 878301994572759086) (lf 1006706695) (lf 1006706695)) (node (lf 135802102669463) (lf 9371909854331165917228) (lf 135802102669463) (lf 135802102669463)) (node (lf 8389369941) (lf 139646433230926) (lf 8389369941) (lf 8389369941)) (node (lf 141303956299961) (lf 7231862349700968775702) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 1171593) (lf 109964249645128) (lf 1171593) (lf 1171593)) (node (lf 614467) (lf 1144046258425413678) (lf 614467) (lf 614467)) (node (lf 15369543845) (lf 1130511268139532302) (lf 15369543845) (lf 15369543845)) (node (lf 141304157634800) (lf 118760544862278) (lf 141304157634800) (lf 141304157634800))) (node (node (lf 99517413531813) (lf 138554572824700) (lf 99517413531813) (lf 99517413531813)) (node (lf 128107668971721) (lf 918834384776822838) (lf 128107668971721) (lf 128107668971721)) (node (lf 139104127639757) (lf 1130538760359821392) (lf 139104127639757) (lf 139104127639757)) (node (lf 3293509) (lf 1153055660864077932) (lf 3293509) (lf 3293509))) (node (node (lf 130303739076749) (lf 1144006672785342504) (lf 130303739076749) (lf 130303739076749)) (node (lf 7718215763) (lf 136347495694400) (lf 7718215763) (lf 7718215763)) (node (lf 68727329415221) (lf 9002686724887965515788) (lf 68727329415221) (lf 68727329415221)) (lf 3211639))) (node (node (node (lf 1122313) (lf 1135002771931029550) (lf 1122313) (lf 1122313)) (node (lf 499763) (lf 9297969756748374245422) (lf 499763) (lf 499763)) (node (lf 17114587351) (lf 1144050653250650196) (lf 17114587351) (lf 17114587351)) (node (lf 9445854497302812229816) (lf 1071975468637208598) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 3556941843) (lf 112163273048140) (lf 3556941843) (lf 3556941843)) (node (lf 112713432342661) (lf 963869282075672628) (lf 112713432342661) (lf 112713432342661)) (node (lf 16577781959) (lf 1130534358286712852) (lf 16577781959) (lf 16577781959)) (node (lf 3326217) (lf 1099009163311087726) (lf 3326217) (lf 3326217))) (node (node (lf 15503581353) (lf 783718700582027304) (lf 15503581353) (lf 15503581353)) (node (lf 59928551710789) (lf 100062001266742) (lf 59928551710789) (lf 59928551710789)) (node (lf 9298226494919463764140) (lf 1130537662861443182) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3178833)) (node (node (lf 1071961176664260750) (lf 7896017206044386557996) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1761367) (lf 1144024264971239496) (lf 1761367) (lf 1761367)) (node (lf 9298276040563618513076) (lf 140751985016844) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 3506557)))) (node (node (node (node (lf 1138823) (lf 92365419511843) (lf 1138823) (lf 1138823)) (node (lf 11363464594523139899412) (lf 131952938582060) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 136354006221000) (lf 963882476215369804) (lf 136354006221000) (lf 136354006221000)) (node (lf 140204444672231) (lf 140749837549582) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 9887797121270128132100) (lf 131953609588771) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 4094074925) (lf 900815588220796974) (lf 4094074925) (lf 4094074925)) (node (lf 1990885) (lf 138001058430984) (lf 1990885) (lf 1990885)) (node (lf 141304224653533) (lf 7674737337554715590692) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 153933104447496) (lf 13087014996) (lf 153933104447496) (lf 153933104447496)) (node (lf 1646665) (lf 1135006070466002996) (lf 1646665) (lf 1646665)) (node (lf 136905372803241) (lf 138004682702958) (lf 136905372803241) (lf 136905372803241)) (node (lf 3457327) (lf 1153035867104346182) (lf 3457327) (lf 3457327))) (node (node (lf 12416524425) (lf 7896107275837910876200) (lf 12416524425) (lf 12416524425)) (node (lf 8707854107422429315212) (lf 131954817695808) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1144046262788341934) (lf 7674728314962298044424) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 3408225))) (node (node (node (lf 4630814725) (lf 963864884028997667) (lf 4630814725) (lf 4630814725)) (node (lf 9002857885867424759972) (lf 131952938696748) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1827027) (lf 6443139150) (lf 1827027) (lf 1827027)) (node (lf 9150697582724241866934) (lf 936849887495585812) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1171471) (lf 6442999872) (lf 1171471) (lf 1171471)) (node (lf 8523341879) (lf 1135002771931168814) (lf 8523341879) (lf 8523341879)) (node (lf 7852564549) (lf 1130511268005314572) (lf 7852564549) (lf 7852564549)) (node (lf 9445881521099734106302) (lf 1108004266595762212) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1288081174635397134) (lf 16106913859) (lf 1288081174635397134) (lf 1288081174635397134)) (node (lf 110514274869385) (lf 9372080995515052818484) (lf 110514274869385) (lf 110514274869385)) (node (lf 68726792478797) (lf 138003206422598) (lf 68726792478797) (lf 68726792478797)) (node (lf 3391803) (lf 1153051260938453072) (lf 3391803) (lf 3391803))) (node (node (lf 1053937981860438154) (lf 1144006672785195048) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 53331750412361) (lf 117653516222528) (lf 53331750412361) (lf 53331750412361)) (node (lf 1153054011597586640) (lf 1108004264716713992) (lf 1153054011597586640) (lf 1153054011597586640)) (lf 3244397))) (node (node (node (lf 4764852231) (lf 918829986595848227) (lf 4764852231) (lf 4764852231)) (node (lf 16577454263) (lf 1144008871808598060) (lf 16577454263) (lf 16577454263)) (node (lf 2072797) (lf 117654187327572) (lf 2072797) (lf 2072797)) (node (lf 141303956283625) (lf 8560027923010472411158) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14026907785) (lf 109964249792584) (lf 14026907785) (lf 14026907785)) (node (lf 1663171) (lf 819754092523339828) (lf 1663171) (lf 1663171)) (node (lf 7986815079) (lf 1130533258372415502) (lf 7986815079) (lf 7986815079)) (node (lf 3219847) (lf 118761215950928) (lf 3219847) (lf 3219847))) (node (node (lf 125906229469349) (lf 1135043458626453624) (lf 125906229469349) (lf 125906229469349)) (node (lf 7969930299079227113608) (lf 1080976072969388086) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 132507057823949) (lf 138004682965102) (lf 132507057823949) (lf 132507057823949)) (lf 3227975)) (node (node (lf 1062952877763674252) (lf 6641611587432091074604) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 14430134419) (lf 138554572243008) (lf 14430134419) (lf 14430134419)) (node (lf 68727329300565) (lf 7674584201973245181964) (lf 68727329300565) (lf 68727329300565)) (lf 3342711))) (node (node (node (lf 13490004103) (lf 900827139937992756) (lf 13490004103) (lf 13490004103)) (node (lf 11585104751533025017898) (lf 819750795330633774) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 193520556818524) (lf 1135024762163822678) (lf 193520556818524) (lf 193520556818524)) (node (lf 2056315) (lf 9003074039953478221846) (lf 2056315) (lf 2056315))) (node (node (lf 98966046916740) (lf 1144026463994478659) (lf 98966046916740) (lf 98966046916740)) (node (lf 1026930679425286276) (lf 1135006070465888308) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 66527500738633) (lf 1130511268676403222) (lf 66527500738633) (lf 66527500738633)) (node (lf 3162383) (lf 8560181070686570725444) (lf 3162383) (lf 3162383))) (node (node (lf 12282355847) (lf 810740298346299432) (lf 12282355847) (lf 12282355847)) (node (lf 59929625468997) (lf 1144014369366638646) (lf 59929625468997) (lf 59929625468997)) (node (lf 69826438291535) (lf 140754334695542) (lf 69826438291535) (lf 69826438291535)) (lf 3391829)) (node (node (lf 4362444841) (lf 9371756731943835041836) (lf 4362444841) (lf 4362444841)) (node (lf 12617996332616565440534) (lf 1135017065582329928) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 1135043461982748852) (lf 828743704826249230) (lf 1135043461982748852) (lf 1135043461982748852)) (lf 3408255)))) (node (node (node (node (lf 1597579) (lf 131954482937896) (lf 1597579) (lf 1597579)) (node (lf 101716973740181) (lf 7527172396562072010796) (lf 101716973740181) (lf 101716973740181)) (node (lf 136354006221000) (lf 1135019264605585484) (lf 136354006221000) (lf 136354006221000)) (node (lf 136905775440055) (lf 1071975468100337678) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 13758472331) (lf 1135007169977434147) (lf 13758472331) (lf 13758472331)) (node (lf 1548469) (lf 918829987132964910) (lf 1548469) (lf 1548469)) (node (lf 1892547) (lf 118756383612936) (lf 1892547) (lf 1892547)) (node (lf 9445872513899808129212) (lf 1153030367264423972) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1220749) (lf 138546787287107) (lf 1220749) (lf 1220749)) (node (lf 57729796874311) (lf 1116991671688134708) (lf 57729796874311) (lf 57729796874311)) (node (lf 9150666052579048063144) (lf 1130512371275055172) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3195187) (lf 140751985492038) (lf 3195187) (lf 3195187))) (node (node (lf 128105521160357) (lf 9298059825442386935848) (lf 128105521160357) (lf 128105521160357)) (node (lf 61028331806735) (lf 112156629106752) (lf 61028331806735) (lf 61028331806735)) (node (lf 132507192107217) (lf 1153029265873731592) (lf 132507192107217) (lf 132507192107217)) (lf 3514795))) (node (node (node (lf 13221568645) (lf 131952938418211) (lf 13221568645) (lf 13221568645)) (node (lf 9002857885867424645268) (lf 94564443127852) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 2056403) (lf 117654187327566) (lf 2056403) (lf 2056403)) (node (lf 206716307161204) (lf 7674737328758622568468) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 5301985295) (lf 16107724864) (lf 5301985295) (lf 5301985295)) (node (lf 12819292335) (lf 9298122879135705120814) (lf 12819292335) (lf 12819292335)) (node (lf 16443580645) (lf 1130531059214909452) (lf 16443580645) (lf 16443580645)) (node (lf 141304359002361) (lf 1153049058962374692) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 1351717) (lf 138546787385411) (lf 1351717) (lf 1351717)) (node (lf 128107668906183) (lf 100061195796534) (lf 128107668906183) (lf 128107668906183)) (node (lf 59930162339885) (lf 1130537660177088582) (lf 59930162339885) (lf 59930162339885)) (node (lf 3408193) (lf 1108015265201700972) (lf 3408193) (lf 3408193))) (node (node (lf 3020201997) (lf 1116985074618368040) (lf 3020201997) (lf 3020201997)) (node (lf 1513262256791060552) (lf 138546787287104) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 16577896691) (lf 1153049057083326472) (lf 16577896691) (lf 16577896691)) (lf 3260783))) (node (node (node (lf 1122439) (lf 963877534318641198) (lf 1122439) (lf 1122439)) (node (lf 136901614297269) (lf 7379508373079091216430) (lf 136901614297269) (lf 136901614297269)) (node (lf 8523620447) (lf 16106913876) (lf 8523620447) (lf 8523620447)) (node (lf 136905641238713) (lf 118759605059606) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1543675923) (lf 1144024264971190339) (lf 1543675923) (lf 1543675923)) (node (lf 55531042086981) (lf 819754093865517108) (lf 55531042086981) (lf 55531042086981)) (node (lf 7986798663) (lf 140754333843470) (lf 7986798663) (lf 7986798663)) (node (lf 3416479) (lf 127557845844072) (lf 3416479) (lf 3416479))) (node (node (lf 125906229436549) (lf 7379472340983537303592) (lf 125906229436549) (lf 125906229436549)) (node (lf 8560262142083443753096) (lf 100061195911222) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 132507057627309) (lf 1130533264412213352) (lf 132507057627309) (lf 132507057627309)) (lf 3457353)) (node (node (lf 3154468879) (lf 783720898397323308) (lf 3154468879) (lf 3154468879)) (node (lf 64327135158293) (lf 1144052852273938496) (lf 64327135158293) (lf 64327135158293)) (node (lf 139104933028083) (lf 1062950676525318156) (lf 139104933028083) (lf 139104933028083)) (lf 3539321))) (node (node (node (lf 900812293645844612) (lf 98962489499700) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 2056381) (lf 9297978763947629002798) (lf 2056381) (lf 2056381)) (node (lf 843877) (lf 9372081014206750490710) (lf 843877) (lf 843877)) (node (lf 2089211) (lf 936849888569327652) (lf 2089211) (lf 2089211))) (node (node (lf 450583) (lf 117653516173379) (lf 450583) (lf 450583)) (node (lf 98531217821735768226848834) (lf 1080973873811882036) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 13282128667113555558440) (lf 1130531059885998102) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3424537) (lf 8560226106682844512324) (lf 3424537) (lf 3424537))) (node (node (lf 100067236446342) (lf 819747496795750440) (lf 100067236446342) (lf 100067236446342)) (node (lf 100344827939109294114947084) (lf 9371909859828724056118) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13503584176538450182190) (lf 8559928836122088685576) (lf 13503584176538450182190) (lf 13503584176538450182190)) (lf 3539285)) (node (node (lf 1466419) (lf 819749695819005996) (lf 1466419) (lf 1466419)) (node (lf 122610110881991) (lf 1117002666804510792) (lf 122610110881991) (lf 122610110881991)) (node (lf 69827109511255) (lf 828752500919402510) (lf 69827109511255) (lf 69827109511255)) (lf 3539327))))) (node (node (node (node (node (lf 90119) (lf 16107724835) (lf 90119) (lf 90119)) (node (lf 16308936883) (lf 9297978762848117375020) (lf 16308936883) (lf 16308936883)) (node (lf 9076798002144061571270) (lf 9298276015816687157320) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 69826975031351) (lf 8560027918612425900046) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 11476787339) (lf 107214598045750) (lf 11476787339) (lf 11476787339)) (node (lf 2056371) (lf 963865983540789294) (lf 2056371) (lf 2056371)) (node (lf 942183) (lf 1144050653250650208) (lf 942183) (lf 942183)) (node (lf 14020088513050675347548) (lf 140749837729828) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 118209782145159) (lf 136352529055822) (lf 118209782145159) (lf 118209782145159)) (node (lf 118210990497927) (lf 1080976072835170356) (lf 118210990497927) (lf 118210990497927)) (node (lf 132506789404873) (lf 1130517866685792292) (lf 132506789404873) (lf 132506789404873)) (node (lf 3473695) (lf 140751985475652) (lf 3473695) (lf 3473695))) (node (node (lf 1384489) (lf 92364211748904) (lf 1384489) (lf 1384489)) (node (lf 114912724033677) (lf 1135039059707527222) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507192058031) (lf 882806691161735176) (lf 132507192058031) (lf 132507192058031)) (lf 3359067))) (node (node (node (lf 1409359877) (lf 819749693805658147) (lf 1409359877) (lf 1409359877)) (node (lf 134702859493557) (lf 918828888426643500) (lf 134702859493557) (lf 134702859493557)) (node (lf 778323) (lf 1117004865827766348) (lf 778323) (lf 778323)) (node (lf 140204310323415) (lf 7674521155976508391444) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1417357) (lf 112163272884288) (lf 1417357) (lf 1417357)) (node (lf 1564735) (lf 95663954706478) (lf 1564735) (lf 1564735)) (node (lf 1876069) (lf 1130537656016338952) (lf 1876069) (lf 1876069)) (node (lf 14093884496544902529118) (lf 9002947946860493013028) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1810621) (lf 117660831187030) (lf 1810621) (lf 1810621)) (node (lf 57729259970569) (lf 9298122882434240004148) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449976939) (lf 1130534361507938372) (lf 7449976939) (lf 7449976939)) (node (lf 3506485) (lf 1153055658313941062) (lf 3506485) (lf 3506485))) (node (node (lf 3154485291) (lf 9150503887250951602216) (lf 3154485291) (lf 3154485291)) (node (lf 100949364644900102929465414) (lf 5637783616) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132507057856721) (lf 972891877848776712) (lf 132507057856721) (lf 132507057856721)) (lf 3309923))) (node (node (node (lf 13221666949) (lf 810743593928343587) (lf 13221666949) (lf 13221666949)) (node (lf 12819308727) (lf 1080981569856520236) (lf 12819308727) (lf 12819308727)) (node (lf 6510321741) (lf 16106913870) (lf 6510321741) (lf 6510321741)) (node (lf 136905775554777) (lf 9076861015148939018260) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 9597722761) (lf 139646432993344) (lf 9597722761) (lf 9597722761)) (node (lf 1597507) (lf 1144009971320225838) (lf 1597507) (lf 1597507)) (node (lf 15906676901) (lf 140754333827084) (lf 15906676901) (lf 15906676901)) (node (lf 141304291885304) (lf 1044942878038360132) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 88255274378863047984037892) (lf 136355549569144) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 128107668906181) (lf 1135007169977516086) (lf 128107668906181) (lf 128107668906181)) (node (lf 139104396091627) (lf 1130533262801600592) (lf 139104396091627) (lf 139104396091627)) (node (lf 3178821) (lf 9076861061328427384936) (lf 3178821) (lf 3178821))) (node (node (lf 130303739125901) (lf 9371909852132142661672) (lf 130303739125901) (lf 130303739125901)) (node (lf 131955422757064) (lf 1135024762163740736) (lf 131955422757064) (lf 131955422757064)) (node (lf 2007157) (lf 6051207673089068548108) (lf 2007157) (lf 2007157)) (lf 3195253))) (node (node (node (lf 1237127) (lf 131954482987054) (lf 1237127) (lf 1237127)) (node (lf 136351858475176) (lf 810743596881182766) (lf 136351858475176) (lf 136351858475176)) (node (lf 8523604047) (lf 138554572243028) (lf 8523604047) (lf 8523604047)) (node (lf 136904835801273) (lf 7674737329858134196246) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 12013723795) (lf 963882476215304259) (lf 12013723795) (lf 12013723795)) (node (lf 97926681115941660810297348) (lf 918833285130879028) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577847527) (lf 138003206012948) (lf 16577847527) (lf 16577847527)) (node (lf 3211529) (lf 1099005864776204392) (lf 3211529) (lf 3211529))) (node (node (lf 1026919682631049348) (lf 1080958479843557416) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1053954476615417994) (lf 1135007169977630774) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 9298240007368016167116) (lf 1130537662727225452) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3490125)) (node (node (lf 131403384971407) (lf 9371729710346070769708) (lf 131403384971407) (lf 131403384971407)) (node (lf 12544308438262509879316) (lf 109957605867592) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 136905641205941) (lf 8707800028486463782924) (lf 136905641205941) (lf 136905641205941)) (lf 3416479)))) (node (node (node (node (lf 1138821) (lf 92364211552291) (lf 1138821) (lf 1138821)) (node (lf 1089971177462849682) (lf 94563637657644) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 9076798002144061472918) (lf 131955086180428) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 140204444672243) (lf 9076536752677232869390) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 42334217674757) (lf 100062001020963) (lf 42334217674757) (lf 42334217674757)) (node (lf 4362575925) (lf 1135002771931004974) (lf 4362575925) (lf 4362575925)) (node (lf 106994141370981130044981282) (lf 1130481580922486792) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 114852565098911132447113276) (lf 8560172045895129923620) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 963870385950048390) (lf 117653516222531) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1035937878814244998) (lf 963869282075787316) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 132506789388489) (lf 16846094520) (lf 132506789388489) (lf 132506789388489)) (node (lf 3227941) (lf 1153055658179723332) (lf 3227941) (lf 3227941))) (node (node (lf 12416524453) (lf 7527172394363048755240) (lf 12416524453) (lf 12416524453)) (node (lf 8117504253868195217548) (lf 918844280247222336) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1144046262788374758) (lf 1098979473275912200) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 3539291))) (node (node (node (lf 2483134469) (lf 107213927071788) (lf 2483134469) (lf 2483134469)) (node (lf 103915996881045) (lf 9371864818334892130348) (lf 103915996881045) (lf 103915996881045)) (node (lf 1810643) (lf 9298276018015710412876) (lf 1810643) (lf 1810643)) (node (lf 9372063017957968363734) (lf 7674584206371291693076) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 13758472325) (lf 13086916672) (lf 13758472325) (lf 13758472325)) (node (lf 8523358271) (lf 963865983540953134) (lf 8523358271) (lf 8523358271)) (node (lf 7047258149) (lf 1130484879725854732) (lf 7047258149) (lf 7047258149)) (node (lf 141304358887647) (lf 1062968270321975332) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 157236471185422) (lf 1135024762163740739) (lf 157236471185422) (lf 157236471185422)) (node (lf 114912455614661) (lf 1135006070466150452) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040943787) (lf 140754334285892) (lf 16040943787) (lf 16040943787)) (node (lf 3424567) (lf 140751985573968) (lf 3424567) (lf 3424567))) (node (node (lf 15772000427) (lf 92365419823144) (lf 15772000427) (lf 15772000427)) (node (lf 1712209) (lf 136347495546944) (lf 1712209) (lf 1712209)) (node (lf 1085498367919587536) (lf 1044953869933412360) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 3309929))) (node (node (node (lf 1543577607) (lf 95661806960675) (lf 1543577607) (lf 1543577607)) (node (lf 12282388631) (lf 131952938844204) (lf 12282388631) (lf 12282388631)) (node (lf 8389369933) (lf 138554572243022) (lf 8389369933) (lf 8389369933)) (node (lf 136905775456473) (lf 7305649325995941199894) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 14026924169) (lf 109964249694280) (lf 14026924169) (lf 14026924169)) (node (lf 680003) (lf 9298276001523035996206) (lf 680003) (lf 680003)) (node (lf 9003074085041038983332) (lf 1130512367651176462) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3162371) (lf 1044943977549987910) (lf 3162371) (lf 3162371))) (node (node (lf 95119098552453) (lf 139654083887139) (lf 95119098552453) (lf 95119098552453)) (node (lf 119311039013001) (lf 918834385179476022) (lf 119311039013001) (lf 119311039013001)) (node (lf 139104127639725) (lf 140754334384208) (lf 139104127639725) (lf 139104127639725)) (node (lf 3342661) (lf 1153056760375722092) (lf 3342661) (lf 3342661))) (node (node (lf 846771849111306380) (lf 1117024660258488360) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 7718232147) (lf 138546787385408) (lf 7718232147) (lf 7718232147)) (node (lf 68727597867093) (lf 828752500785184780) (lf 68727597867093) (lf 68727597867093)) (lf 3252619))) (node (node (node (lf 4899282953) (lf 1135014320159031342) (lf 4899282953) (lf 4899282953)) (node (lf 1007677) (lf 9371756733043346669614) (lf 1007677) (lf 1007677)) (node (lf 17047478486) (lf 1144052852273938516) (lf 17047478486) (lf 17047478486)) (node (lf 9187586568371679461560) (lf 1098997066401480726) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 5704687637) (lf 131955087138892) (lf 5704687637) (lf 5704687637)) (node (lf 1026932878649893058) (lf 98962489475124) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 2023655) (lf 1130537656821645332) (lf 2023655) (lf 2023655)) (node (lf 3178765) (lf 140753998643318) (lf 3178765) (lf 3178765))) (node (node (lf 12282306695) (lf 9297942731852075089960) (lf 12282306695) (lf 12282306695)) (node (lf 59928820162629) (lf 131953609834550) (lf 59928820162629) (lf 59928820162629)) (node (lf 1957999) (lf 1130538762373087342) (lf 1957999) (lf 1957999)) (lf 3211601)) (node (node (lf 3154485289) (lf 810742497369554988) (lf 3154485289) (lf 3154485289)) (node (lf 65426781003847) (lf 963880277192114248) (lf 65426781003847) (lf 65426781003847)) (node (lf 1135043461982863540) (lf 9076861010750892507148) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 3539325)))) (node (node (node (node (lf 1204359) (lf 92365419733032) (lf 1204359) (lf 1204359)) (node (lf 11363716799950764785684) (lf 1116987273641459756) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 14564376776) (lf 112156629172300) (lf 14564376776) (lf 14564376776)) (node (lf 140204444672215) (lf 972886380693209102) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1207006484530044932) (lf 131953609695286) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 8389107765) (lf 900815589428756526) (lf 8389107765) (lf 8389107765)) (node (lf 1876163) (lf 1130511267736879112) (lf 1876163) (lf 1876163)) (node (lf 9445872513900345131228) (lf 972886382169604132) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 18790662164) (lf 16106815555) (lf 18790662164) (lf 18790662164)) (node (lf 44535120453701) (lf 1144013269854961716) (lf 44535120453701) (lf 44535120453701)) (node (lf 132506789159081) (lf 138005085356148) (lf 132506789159081) (lf 132506789159081)) (node (lf 3211569) (lf 1044953874094161990) (lf 3211569) (lf 3211569))) (node (node (lf 15637881001) (lf 900812290893873192) (lf 15637881001) (lf 15637881001)) (node (lf 8707854109071898083468) (lf 112155421147200) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1144045712696983726) (lf 972885280778911752) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3440993))) (node (node (node (lf 9463472261) (lf 963877534184423468) (lf 9463472261) (lf 9463472261)) (node (lf 9002857885867424759956) (lf 1135001672419491884) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1827019) (lf 16106815566) (lf 1827019) (lf 1827019)) (node (lf 9372063017957162926262) (lf 118759605043220) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 3154239499) (lf 13087014976) (lf 3154239499) (lf 3154239499)) (node (lf 516143) (lf 1144009971320127534) (lf 516143) (lf 516143)) (node (lf 7852564517) (lf 1130512367516958732) (lf 7852564517) (lf 7852564517)) (node (lf 9445881521099733975230) (lf 140751985213476) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 303139) (lf 16107724896) (lf 303139) (lf 303139)) (node (lf 119311039013063) (lf 900819985864589366) (lf 119311039013063) (lf 119311039013063)) (node (lf 68726792478765) (lf 1130531063107223622) (lf 68726792478765) (lf 68726792478765)) (node (lf 3506491) (lf 1153052360450097232) (lf 3506491) (lf 3506491))) (node (node (lf 1417261) (lf 963862685006069800) (lf 1417261) (lf 1417261)) (node (lf 53331750395977) (lf 6443139136) (lf 53331750395977) (lf 53331750395977)) (node (lf 7986913395) (lf 140751984984072) (lf 7986913395) (lf 7986913395)) (lf 3309933))) (node (node (node (lf 4764917767) (lf 107214061289518) (lf 4764917767) (lf 4764917767)) (node (lf 16577388695) (lf 1135039059036438572) (lf 16577388695) (lf 16577388695)) (node (lf 1826911) (lf 131955757334612) (lf 1826911) (lf 1826911)) (node (lf 141303956283609) (lf 882806692101259286) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1712269) (lf 131954817695779) (lf 1712269) (lf 1712269)) (node (lf 1728707) (lf 7379517383576880857140) (lf 1728707) (lf 1728707)) (node (lf 7047274567) (lf 1130534357884059662) (lf 7047274567) (lf 7047274567)) (node (lf 3227907) (lf 1044949475108126800) (lf 3227907) (lf 3227907))) (node (node (lf 99517413499013) (lf 1144050657881211000) (lf 99517413499013) (lf 99517413499013)) (node (lf 8560226109437932765320) (lf 9150503894947532996662) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 132507057823917) (lf 138005085618292) (lf 132507057823917) (lf 132507057823917)) (lf 3293511)) (node (node (lf 8707709974640019669132) (lf 6715398563727063498796) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16309182611) (lf 139654083887168) (lf 16309182611) (lf 16309182611)) (node (lf 68727329169461) (lf 972867688861040652) (lf 68727329169461) (lf 68727329169461)) (lf 3375481))) (node (node (node (lf 11342520453) (lf 918841538447507508) (lf 11342520453) (lf 11342520453)) (node (lf 1564861) (lf 7896026214343152943150) (lf 1564861) (lf 1564861)) (node (lf 1585320401457348688) (lf 1135039061855010902) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 1024123) (lf 9076861016248450646038) (lf 1024123) (lf 1024123))) (node (node (lf 1237015) (lf 1144026468625399884) (lf 1237015) (lf 1237015)) (node (lf 1026932878448541828) (lf 1144013269854847028) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 66527500509225) (lf 1130512368188047382) (lf 66527500509225) (lf 66527500509225)) (node (lf 3211535) (lf 8707755023276515573828) (lf 3211535) (lf 3211535))) (node (node (lf 15503646895) (lf 1080962877890134056) (lf 15503646895) (lf 15503646895)) (node (lf 59928551661581) (lf 963870382258569270) (lf 59928551661581) (lf 59928551661581)) (node (lf 69826438291503) (lf 8707493781512778776584) (lf 69826438291503) (lf 69826438291503)) (lf 3424597)) (node (node (lf 167128854790184) (lf 819749694476828716) (lf 167128854790184) (lf 167128854790184)) (node (lf 12618104422856248672278) (lf 963880277863219272) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2023543) (lf 6051207674188580175886) (lf 2023543) (lf 2023543)) (lf 3441023)))) (node (node (node (node (lf 1597587) (lf 1116999921246863400) (lf 1597587) (lf 1597587)) (node (lf 134702591025331) (lf 900814488709169196) (lf 134702591025331) (lf 134702591025331)) (node (lf 16644776136) (lf 1144026463994544204) (lf 16644776136) (lf 16644776136)) (node (lf 136905775308983) (lf 1098997065864609806) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 13758472331) (lf 1135014320695902262) (lf 13758472331) (lf 13758472331)) (node (lf 16980091061) (lf 918829987938271278) (lf 16980091061) (lf 16980091061)) (node (lf 1990891) (lf 138003205914632) (lf 1990891) (lf 1990891)) (node (lf 9335178535360133824700) (lf 972891879727824932) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1548437) (lf 138551552344148) (lf 1548437) (lf 1548437)) (node (lf 44535120453641) (lf 1135006070466052148) (lf 44535120453641) (lf 44535120453641)) (node (lf 8855486620552901755048) (lf 1130517868833275972) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3277107) (lf 8707908146763358076998) (lf 3277107) (lf 3277107))) (node (node (lf 128104447385737) (lf 9371846801737359360040) (lf 128104447385737) (lf 128104447385737)) (node (lf 61028197556295) (lf 131955086164032) (lf 61028197556295) (lf 61028197556295)) (node (lf 141303419363561) (lf 7674737322161552801800) (lf 141303419363561) (lf 141303419363561)) (lf 3539297))) (node (node (node (lf 10000375941) (lf 131954482970668) (lf 10000375941) (lf 10000375941)) (node (lf 1499191) (lf 131952938745900) (lf 1499191) (lf 1499191)) (node (lf 2056395) (lf 131955757334606) (lf 2056395) (lf 2056395)) (node (lf 206716307161192) (lf 9002947938064399990804) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 9961593105863866925062) (lf 136352529055808) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 17114325175) (lf 9371909855430677545006) (lf 17114325175) (lf 17114325175)) (node (lf 15638241477) (lf 1130533258238197772) (lf 15638241477) (lf 15638241477)) (node (lf 141304359002353) (lf 9076861023945032040484) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 29140078370853) (lf 138551552344160) (lf 29140078370853) (lf 29140078370853)) (node (lf 119310502125705) (lf 963870381587300406) (lf 119310502125705) (lf 119310502125705)) (node (lf 68726792233005) (lf 1130538759688732742) (lf 68726792233005) (lf 68726792233005)) (node (lf 3440961) (lf 140753327816812) (lf 3440961) (lf 3440961))) (node (node (lf 7315234853) (lf 1134999473396285480) (lf 7315234853) (lf 7315234853)) (node (lf 132505178579145) (lf 139646433132608) (lf 132505178579145) (lf 132505178579145)) (node (lf 16443662515) (lf 9003074032256896827400) (lf 16443662515) (lf 16443662515)) (lf 3285391))) (node (node (node (lf 13355786375) (lf 95663954444323) (lf 13355786375) (lf 13355786375)) (node (lf 136901614297257) (lf 7527082325669036064814) (lf 136901614297257) (lf 136901614297257)) (node (lf 794719) (lf 136347495694420) (lf 794719) (lf 794719)) (node (lf 136905641107641) (lf 1044936278686892054) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 5570224147) (lf 1144024269602144328) (lf 5570224147) (lf 5570224147)) (node (lf 46734412128261) (lf 7896026217641687826484) (lf 46734412128261) (lf 46734412128261)) (node (lf 16040927463) (lf 138001058529300) (lf 16040927463) (lf 16040927463)) (node (lf 3449251) (lf 129756869099628) (lf 3449251) (lf 3449251))) (node (node (lf 810742502202318980) (lf 7527046293573482151976) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1663051) (lf 963870381587415094) (lf 1663051) (lf 1663051)) (node (lf 139104127590605) (lf 1130534363923857512) (lf 139104127590605) (lf 139104127590605)) (lf 3375437)) (node (node (lf 7449468943) (lf 783720898799976492) (lf 7449468943) (lf 7449468943)) (node (lf 64327672045637) (lf 918844280381472840) (lf 64327672045637) (lf 64327672045637)) (node (lf 136905641320629) (lf 140749837533196) (lf 136905641320629) (lf 136905641320629)) (lf 3187075))) (node (node (node (lf 1006739467) (lf 107214464090164) (lf 1006739467) (lf 1006739467)) (node (lf 1564851) (lf 9371765740242601426990) (lf 1564851) (lf 1564851)) (node (lf 876645) (lf 136355548954720) (lf 876645) (lf 876645)) (node (lf 2056435) (lf 118759605174308) (lf 2056435) (lf 2056435))) (node (node (lf 712727) (lf 117660831105102) (lf 712727) (lf 712727)) (node (lf 98530627489893313900199942) (lf 918833285265195060) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108807751456828358694338600) (lf 1130533258909286422) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3490073) (lf 8707800059272789360708) (lf 3490073) (lf 3490073))) (node (node (lf 126456052433064) (lf 819747497601056808) (lf 126456052433064) (lf 126456052433064)) (node (lf 114912724082885) (lf 131953609932854) (lf 114912724082885) (lf 114912724082885)) (node (lf 13503516619794991923246) (lf 828744803935240200) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3359063)) (node (node (lf 3691421747) (lf 7896026213243641315372) (lf 3691421747) (lf 3691421747)) (node (lf 122610110881943) (lf 1135017065582428232) (lf 122610110881943) (lf 122610110881943)) (node (lf 69827109511223) (lf 7231862345302922264590) (lf 69827109511223) (lf 69827109511223)) (lf 107213658325027))))))
set_option maxRecDepth 524288 in
private def p30018 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe94180425584aa360c750848105a6138c1a0830e89033a8482584808e9b187c20644819d2a09546c18ea11cfa12047b88e50890312041a88e9e8c673a9c11682688903015c0d082cb00fa008c01e80391d1638bc27281830a42408412584a71d4e3aa41f0904120510bd616882f4868f02fc37c8754849b0934133433d8a4e1512172c4e305a60cf480e42559d420b948258255030e129c272851d0a420d1c74584b3209a3a8a1a3c3471d3d095682582548837183c252425588361204271905084a3094412a828a8903139474a905b1d3e3aa40288481208a01c437687390eb240a43e18e5088373a8c2598e8b05a2106c271904688373a5475184b31d16120423e8e9f00a241141a380710dda1ce43ac830307da106a172cea10c66412c17284e50e991e8e3f087a3091d183626e82cb20520fcc3ab860d0f221f4a3a6c4bb030e413a36dc6db0e991d263ef87ca85cb3a7c8218e951d46061c73e8051059613947db81831ca2092c75490290ea61f843a48e9f059641140898e2f05ca3a2c804c4bf20110b961728377023a375282dce7d032e41661258182a0af0b2401582e6a0ab14a42c850538b32137c2c846339d4218cc825d04b1cf918ce75084e50c66414625d90511cf940261689008a0a3065c827c51d209b169475546339d4218cc8218e9ea097198c755504983660a2a823c333061d410e27182d3067a0c3a319cea31d423a543198e9ea013011c8214f7189ca3eda319c051208a01c437687390eb20b2c3198ea92052394427287c39f6e39f2319c051208a01c437687390f861d643278633049639f2319c4e5030a076c75590090c66136c75286ad0b3e3dc2319c2cb06060fb431986a10d5a3a942bec5270af94116011802b1d160b4425f9043868e0bd2804c2cb0c6a40241f68ea509b60c0a820c2e7207f3df43a9503d801a005c11680f4a077199475550358eae40d427c5039893e165a1fdc3ff07f6110281bd03309fd40d63c887aea0673f8c3d44fed893e17aa207c2d3066a3fb2206c40d086a103a7cac06b1f2940c62de84c9094940be2648fee8b2b0b442ca502d862a0cc427f84ad1d1540ae01480251ba940a626e83f30605409e3c886eaa04b016c03e5023897a196c2905021897a1974290501f80a601fc00546f98f9e1be280ec4030621406e006810a86170b4c185423d80ca0c3a11cc23d04f208e280ccf5102611dfe035877e93e727cc57a829913d127ce149828f052227ca088c433085a0afc35b410d8222005c08650178c323ed2304c4d5095616dc27c87a90fbe1f2c30445f58082057a2f7c5f5092a17ba80ac5d10ba62ef2809c4d709fd40462668166a01f0384085500d8e721ec2805c0e101e918de33e867b0d8d18ce319849b0c6d1cbe3ed872ea013139c356863084af18c4317825708111f1e3f087c6a00f06b40104ff780a23fda180c2cb06014016101828aa00713ac2525001832a3ffe2758ffd80ba06027fdc7ad0e331f3c38c4ff99fc61db27fbc2cb060201c43a887df0dc93fd6194831d19313fce1f18ff18fd21dde3ed87769fdf0b441a48fed807a0bd22e0c4a50cfe170422047e589be147236ec7e50dba1e5423a47d985560b1236fc6df0fb13fae14986889fd311243434fe785920b927f2c2cb05f93f8e3ef8750828f04dc0a346898cee1a227f0c677052e1a227efc2c9095a0c8c1724fdd86c2111c1bd4fdb8cfa11b431586b69fb30acc07e81309faf0adc05e81329fab0a6429f868c9fa71e6c3ce87409fa311142384fcf87ee3f363c087048d3b114434e4fcb8cf61a6c34e85bd098612927e4c03b099608ac0cd81649f8f011c17846d580161b543694fc58a5a0d9a7e1c67d0c1e1adc21a85c49f8311dc3558fbf8fe21e4a37ec7db0df93ef616086ba9f7712fc1774fb98982064c28f4fb78492065c0c14fa385a63e8a7dac2bf0d693ece105828a9f63011c07a431388060c4a35dc67d0d753ea61698fa89f5f0ccc7d247c98356073a3dcc7df0f711b6e36d87c89f5b133402482f29f571e443a6470d8fc21c327d4c403066e0c327d3c3391f4b138c7ce4fa388060cdc1884fa181c60a2a7bcc045046203d2380cf790e013e7e169830c9f3b0b4c1874f9585a63e527cdc45f08d228ca7c8cf910e013e662b781ec9f2f1b8438346878cee1a1a7cac4f1061d039e07381089f2703840844f918fe61e4a7c7c1ab03d93e3616983129f173dec23b4f8985a613c41894f8789e206127c2c1ab0ab607527c1c6bf179d3e063a586f38f9e1bca3b4c7f30ed11ed63e787b48e5316f42f546e38dc61ca27bfc67b0d393df63f087488eff13c40c1476b8fe61dfa370c6e10ed53dee7ac87949ef31fcc3f147838f3a1e0a3c0c6df0f013dde22883948d6b19f435a4f758e921f843d54f738ba20a5c34545258e4a1f6c3f445238a4612442924f718936127c2c74f6f8922124c2c74f6d811a14cc7b44f6b8fe21f8a7b4c1ab03a93d9e33d82a30aca1a7a7b2c7a105893d8e0a6829b039d3d8639e87238fce1c8a7afc2d505ae11027aec2031eb706ac14d828a8f433d6439e459589920bd22c9c593093216523a1c6e30e851b4636887a1091d1c563e287149eb31f9c3f24f578e763d563f987009ea704cc7a8c7fb0e131e7438447f18fe61fc223dc29b03a111e622f82ad0261108623d842108f1) (q (ReplayFast.packedGroup 6 0x1cec1624e098fc212b401987ab1efa0b9a3f9c05b1f3e1f7e0ec81950fbd1f9e26b83008fc312b427e431189d20c423efce81063a39ea27dc63b09f50eee26b83011ff20eea3edc41d0cc23a723e8c3711fbd1f3e18e83171d1d1f1626b85010f521eb47f1877106020ee402a83691b860dc41b98dff1c12131417947bf813200823d3c39b0732382a3d2ce97063a3ab23cec4eb03011e6e74b83171d191e46271831084af13bc12b46098c761822113c2d1044d1e3e16890308f1b0b2c814478b8cee3f523c4c3b31fb91a3e33b868e829704dc0a54145826e05120a4c13702910b8616482e085c70b2417142e985920ba2181c2cb06051aa633c86a88d4f19e435347458cee3dca345c6770d150bfe16582fe8d1b19dc34646ab8cf21aaa385c7450e151c763ce871c8ef71e743cd47678f3a1dea39cc79d0ecd1bfe3ce86fe83531ce40d446ed8e721bb236cc7910db11d5e3c887568ecb1f143b2475d8f8a1d723adc7db0eb51c963ed87248e271f9c38942758fce09d23b0c7e70ec11c7e3f9871e8e571fcc39546d78f7e1b5a3c3c7bf0fa11dc63e7877087a31f841e842018fc20802378c7e10de11b3e3ef86ce891f1e9c24747738f4a123a215c78f08551cd63c5842a8e3f1e1c215471d8f1a10aa389c78908550f463b983d084eb1cd413a42018e3a080236bc71f040106a638981a880171b5c00546cf8d9e002a36cc6d90015120602a8480847b0b4c11e4e9585aa3f1234ec67b0d393a2e2348fd69cfb0b447e3406980d23ea2728c2d11f7538be0348fa29c0713947dc45c58cfe1712359c67d0d651ade33e86b68d7319f435c436785aa0d9a178c2d105e10bde16882f68a631a04298469b8cf61a6a34cc67b0d311a5e33d869686230b4c188469f8cf61a7a179c2d105e50bbe16882ee9bab019c7b84d07857e3f6a3e1c06b1f0d1cde1688fac849b11447b34227870e0bca0ecc24d1d2a089c02a81d885fb135c165903705f90c3637a8746849b0934186833f1d3d0c36169824d0e6e016c18684031d3d076682c8e0283a7074c13d81d88e6f093402e8e9f0f861cdc11347c3849a3a7c02e8e5100ae3a5439bc4f1067e3e72369c42b04ea1cdc3c6411f823e416a319c05f1f3909562748f9c844f089c3e18e7d049a18e40ca9050844f1f0c12a8e95049a39f474f822706323a2c8178ea70c76417c754448da07e0c02113ce510c6638bc74f8e7d01ba1f0c31c82551d2a135c165824d1a0e418482f81950ea61d5c75487e10f2218ec36987c11d4e40bc1348e8b044e00cc82d8ea5019a034c7018dd5203e0e940ef848d0afd18ce3e18e7d0c7209340ca905f0c663aa27aec2bd1eb91f0e12a8e95049a01743e1831506323a2c01e807d032a39f239bc79d0e6d416e0ca805d200213ac0f281e920b51f0e12a8e9509ae39f483087570f221ebc74f82550f8613e2830c24d20be3aa412a8e9509ae0b2c181902907da413c728505f80ba0654826505d81c20084054845306ca0e4a82dc183048a0a2a3e1c24d04aa129c25687c2a0b303341265047807a0d24812503d88da3ef281dd03309f940b61ae8f9c9f83092c32982669b07092c3e9c4ef02fd1f2e332841c8f6301ac7ce477587c61bae3ca83138fce1dd2173c2c905cd093674f824d207639f2126ce9f0fa61bac74f8d83205a38bc12684030f9509366c18e9f06261bac8168e2f1cfa40f40138255031a044c728841d049a3aa403886ed0e721ec47e0502d8dd63a7c1898d8304aa063473e90590802100c7548e5109aa013c319899b208e40b2319c2550c7618ca82cd0410dd53f0612a818d1f81411e82383311d15412e1988f9ca07b013c728902b84921dfa3a8c4ad09a613f2375ce9f1b0609540c68e95064240f473e86530cbe3aa475390590f5e1e44375902b00a20b2c3298ea904aa0c840c6865f1d4e41643d487df0ea240a472887af0f221bac07090471d16011c07a825d20954166255863b202540f61898e7d207a3944828c24904cd413627790588627095427981a320760c4a825c25509aa0b2c1908051060640a41f68e5100ce043c070902ba09a38ba189d04b1ca2019c81582d309e20c4a815c25509e6068c8258e5100ce360c0c68d071d2a0b2c26b832100a2107c1ab82d1209e0fb418187510fbe1b948268e2f01c2011c0108071205604a404283faa09f0924086504d80a20954190818d004e01c2825c2551b060634027903d00d613c47ce831506623a2c256904108023aa426a84fd208f00ac12a9045831a410e3d787910dd601c2820c06b1f1140f66c181131c5e013c12a818d1d2a0b2c26b832108320fb418187510fbe1b94038811d205540760c68070a01b3dd48094fc184aa0cc474584ad062a135427e4fb78dda403427e471b8dd607dc3c8871a85cb01a4172430f85a60c5418747bd8fa21efc3de4ea188ba3f023d9c7e10f650956750904b04a93aae0cc807c8bb712d41f085da84ab095474f46f58fbe1bd23ddc7cf0f753a8e0e084b306ee0cf212ac2550fa70c5420f47cb82263942399c03900f918363f9873304e9095612a806b04aa017430647c39fde3a2a306cea10c1a09523acc5bd0c5d18366c18e9f00ce394473e81971d2a012c33381131c5e40f41338ea70cce341c11f824b1d5216dc30686a10242047c75586cb0d8e169434f448189b6) (ReplayFast.packedGroup 6 0x16c6e0804d1b861b9403883151e7a199c20f4eb19e16402479e4ead80b637040118029004e3afc723819d833a1304754c22902c93a9e25e86550a3508f6271823c9d4b12e47544e9f89b600947484e9d86c614c274dc20304b11d3e17386ed8e9e1bb40384e99897e0bd2172c2e51c8d3a5e26d8e9187323fda6e1cdc31d223d1c02d8dc103123bac75f8dd5008a0ce60e48e76847b0ce411e42e580b637040898e7705ca3cf2749c05b1b82044c77582291c8d3a4602d818d1b81371e27881809b87016c6e08dc303123afa6e1ceeb030e016c6e0818d1e8e13046ea81651cee08a40e4c1131c8d065611281c880b7034c0ca8dc71e7a016c01e834912bf017403e405b9bde016c73b8f0b059200c41b8895f019a388c03f805300ba016c73b8def0e6601f4723803b01ba3afc09b81bd0d9e1bbc04a495f9e7a0c5419f8f2500ae374c1cc839b00ba3d241748e2280b737bc7758f3d00b606548238f0b12be0c5419f834f06a23c947998f4706e21f443a5877107720e641cd82491e9207ac711495f9bde3cf40ca90471e16409401d8ebf03a6370c0de8dc7075e0dc41c8895e832b06547754e8fa0760c02746cfe71eea13f20a3c02f037a051a744c7770e693a1626581649cab080c15e82589c1f07dc7fd85009c0f10b42054e0589223e72700c03b00f937fe14d8f689bfb02ac1c84df7833e00ec02e87f29be713040b14dd98e1a1eac27e43bb87360eea6e3c0d91e65370e0c58f471a0b375477541c98392057a3f9c4e509821f160c1818102ca3d740b147a7899a05923cdc28103a9002e04886f300151be62668162872f006c07a4391872210c41cb44838aba16ba1a3c4ad201a1f420f5c1eb061b13ac0c242e983d61e72171ce9f0fa106662ee84a4805b00b470281d905c600b46f98e01033237dc02b831506a20d247038dff1bfa417c70783f31caa371a0ccc02d061a37cc70081d905c6381402e831506a20d247038dff03321e9c2758183049237f20e3c79308e906660698dc306e21fca016c02d0332017406984e50302076c171834b06a20c540ec82e9073601547468dd700fe0dc401887c4805b0b8c18a81d905d20e6c02a834720be034c0168ebb1bb2137403f83010eaa1be405f81db2002077c75c402d83b20ba41cd805505c60c5426b83011fc61ea43aa87bb0ea60d1c06982f9209e071c1a4879b005a13e408fc639083100b626b80d3073611fc24184ad1c1a3414016811f1d21071e0ec839b00aa0c5426b83010eaa1be40698dd700fe0d0405f8eb103b64002041c1c70a56020a1a3c1d905c60c541748e7f06920d1c747805507363a040698dd89d0300c41b88dd29c9f11d4725c7130f29374e1dc876f0eda3df47f18ea4868f01541cd84d706021d543b883b901a63a721a0c0550902077c1a342e985c60764725833f05d20d040698dd300fe1f4401883710e961bcc0494e4b9be63a5a718c1b3094938b63d584f89c5740d41804e0d83be15fa6f9c05d1f111f6e2978083810606d21a0c3410fb63a621a0c33f06823ab26e8cf7509f1371e0698dc297df03e436a48d186d20bda3f9c3b90f221f423edc3511d2d1f2e259807f0062070404a8f811fcd00b67be8055059638ac6e880dd00fe00b436a433586de3f7a174c335067e0ba219ace97066a3a3237bc2bf051500b63e8802d1c55140e2549034891b12a427c430d80f60b8a174c3491d110b8e0ec87f30a0601747cf82e31bee380402b830d00fa008c01e8037007237fc6e18df306e2123470384e511a2408c6fe8e0d20be12d41f08e0f05d240fc3c6448d80ae39541f98e0f209a37f2186c1951bf90b8e02e8f9f03b21234171839b0fb50b8e0ec87f30a0601747cf848d033201f4011803d006e13940c081db0f9600e437b88d120463e8c02981db03b239e46e78e9d1c523a1403f83e1017e0c3417148d189ca06647468e7f20be40847188eb51d660fcc1f08bee8def014c7448dd31c5a39ec03f8f87204202fc74d86f707c212d47be82e88f97393c7268dc70736015403f83710f8b3a9c05f448d80ba3e7c28187f303b2392c02987c500fa008c01e8037007223441cd848d1d021f2c7498ebc9ee73fe41dc4e9389ae0c047f187a9083a18e432f84f9095612b47494e819d1a3ab426b83010ea63df43e88dd6891b3a046e7848d1cf123460298e991d12374c71682c90fa201fc06e87470d9e03fc46847c583b2140c02e8f9f030e065473d839b00ee034c73f8e810f4a1f123e8c0310fa1392e02e8f9f1c9601f401e80370f35392e0ca8e4a8fbf12d417347db8fb63a5a3e7c0ff1329140e28181d900ba3e7c3e7819900fa00f47d18f728f9f01747cf81d90f9e00f43ef807c9f47199c20e4f8786d20dc4744803d097e0bca3d2c6390839140e0ec8503007a01747cf807d03321e927b9ce7b062e39e272ac03109ae1f4481f8302891b00c43e884d709191e6e6e38e551c9e393426b839b00aa00c424687d08f231dc43a545038f36017c3c88e8d06463ab2280c50308fa14027b8c7a909f13d9e02f8f9e9d570d940454ea986e23f9a753c6f70df23df43aa8ea59fce11f418047f380b61fcc008810a9d3f3dd43f04e9d9cf20dc46e747cf8f9e3a641918e888fe7016c755805b00fa016c7cf81d9030e1fcc06981951bfa3a0473d839b0f8a18e420e8e7e9c17))) (q (q (ReplayFast.packedGroup 6 0x21403484eb007e0376033818304923baa01fc0dd010a016c6e08e23009a39dc01f8149032a008c014802b1d7e1e9c785419580b63704711804d01ba063403886e70e1a065475f824703d304746f7419581ba016c6e08e23009a021473b803f029201a4275804502be03d41508017030204747b441499e9612ac02d8dc1031a084410d86e70e1a07a40a4819483d3016c0f48dc08437016c6e0807103d300a40cace931d7d037603484eb00b60cbc6e0403f807e08b4775403f9c4602140948ebf007e037407a403f80b637040c6803f008e37bc7858247064e1c448138e0c82530114265823102c90376042806909d6005c0718181030607a412c822d04d219647a7408580d213ac06e8f2500d602147ce83371e79021602d8dc1032a3c2c015806909d60374792806b061e12b4711804d031a01c43738f7d1fce0da42798d691e660dc46f78f8d1f3a02141ae8333080639dc08981291c8d065603484eb01ba1254792411f80860bc206ec05b1b823cf406e8f0b0912135c02d8dc1064206347118ff707363ccc1a1811f094e12bc1fe8ebe823f016c6e0832109ae388c026818d00e21b947f1830307da3fdc1cd8f330686409c3d787a52025037679e84d700b63704190818d1c46013401584ad00e21b948138fe30f5e0c0c80983ed023d005602d8dc11c46013400a818701ba065479281c3043506560ca806909d612560358770891300a410d4247895e051a112c4cd00920bda0cac18700d2016c6e08f0b064e00ac25680710dce409c7be870d0f5e0b9c7f385010fc20da426b8f251e9e168c79981950fa237ba0cacf4f1e1612b4279819504371fcc75f419580d2168c035863900b63704785802b030e13ac6b481490422174c7a585ef0d2606541ae8f8d066602160428e94832b01ac12a806881bb037403440159c4601a400a80dd9e8e167c7a7401580b637040c6806909d601346b48eeb002a05fc3bf818303d207947928017001a070c75f8dd90516086c107849502c90056775805b1b82063403484eb009a35a41248247048a39dc00a81db03ca05d414581950046089475f8041009201146f78f0b1c8e01fc1648327095a037403886e7204e1b543d7848909f90896011805b1b82063425781c31e4a3e7418a8224832b3bac02d8dc1031a01346ec8f251f3a0c540ca8ebf005212bc112c0710dce409c38687af02921404108863904d1065602d8dc1032a08946f7815f1c1a06dc38d4dd980b6370402681c31d7e06541128def02be06dc74741c389ae0c846ec4015848a091c03484eb00b637040268181002a00340358f250642135c0e18ebf1bb300a42578382838735a46ec81b71d1e37bc0ca81c29d1f135c02d8dc10642009403f8e0d1fee1b9c813839b0de21ebc79980950fc213f41b48f3d1e16129c1a182f29bb3057c0b1822509261ec60da828a86ff14bc0da432f862a0c843d88f24847b127c24985f080d33d246e1823d1e8e0cbc6f7806906fe3afc25784d31bb2051a706c025009a01c2468c0e1045203d21bfc37f204e1ebc0348f49047a3d1c2698dc30fc213f478584a7095601247a58e0d1dd50fe60c7902a86ff0dfc73b8069065e37bc7a4823d1e8e134c6e1805b1b820fe4025804d00a2388c79280d11e660b8c7858f3d08060cc47cf43f980d2016c6e0832f1bde00946e1807086ff01a402d8dc1065e37bc0128dc3009e01c4775837f1d7e08f47a386e71efa0cbc6f788d11e661f44785804900b637047a48dc300d2013c1fc84ab1e96129c70648d191a23cf2706c22b031e0592468d0270f5e0dfc75f80691e9208f47a384d31b8613f43f084a71e160d0c1fec04905e90fe601284d307073edc038437f847a3d1c257805b1b82013c034832f1bde00946e1834580e21b9c386814680d301a41a28e7680d308f47a3805b1b820ca479983211e4a01a479e4345862a08f47a3805b1b820ca479983211e4a3cf41938f0b1ad2044c7238e7d082e0dfc1c1833387fa0fe4220432f847a3d1c02d8dc1065e0c5419483271e663c2c021838705e10cbe1a28dc300b637040648e23009a01c40648e2306663c947a4823d1e8e134c6e186e5204e1ee43d787e109fa3c2c23f84a71c1a0cbc1ce8f328fe7063c77541c383860a2a3b8d04b1e790cbe1978226868b016c6e08027023a391a199cf49047a3d1c2698dc300b63704028834506023fdc3aa8023005200ac3b88ebf1e160ccc2668f3311a20ee21a2c3a50732388c0658f328667016c6e0802900563afc78584cd070e0bda172c4d307323a3a11eceb300b6370411e8f2506660c7c172433386663c2c7a4823d1e4a136c02d8dc11d66370c6b480630fe63afc1a280291d223cca3f9c0490fe50d1625f8345044e37bc75f81d3037a2574752c1971dd534160238594844f010c11343339e9208f479284db00b637047598dc300563fdc1cc82e581a23cca11ec05b1b8208f40278d051ced08f61728eb3047a3ccc032805b1b823a94199802b1f5e3c2a752c05b1b820c9475843339d6608f479980651b86016c6e080710dce3df41998eb91bdd0cce1998045008e3afc7528f0a866735a47d283331e163a9475f87f383261fca75cc0c91d673d2402d8dc11c4601340ef8eb30dea3ae405f807f1bde0474775805b1b82375419c4eb9873a0e947998f2500d63e9a759ceeb1d5a) (ReplayFast.packedGroup 6 0x160c2c384a4a027114c809434583120d12740c3171d013a8633c8ea0a07f0a4c81f42e5863a0b921a3c31d068d0b8e19182e2a013132480450ad89a6123227fc4ab09fd421e02890869fe30a5c7f8437d87660df2823c465208d370614d8dc087a30b3c1e846d782761b5a100c13b040106a609c81a89e8f11ac85646d3856a1b4a3fbc29f0fed3d0e22a8f4282c3132c0b04eb1889a3ac2174c03305d11e3614c8f4680af015c3c65093874a136c0ef85270afd0e26263838881bb088c06e4fdf8992424a37cc0490df107ae22a8fde833f067c0f550b580d63e7a808c0492021110633d82a50d3e157c2a6844107a61292859c2bb1eaa1fc423590ad026217dc07b840aa16311ac3f18f550fe204cc857c1df1f4542b615d86a88da7118c369461d8c2618742aa500985de114c80450ab88ba11d2854c45f02060fdc23c84231fed429e14d80a71eba10cc09550958a2a4252852c0fd08f1428e65d84409f9f3f3c09850a188ca03fc098509f88ea3efe7df86a8a13b0d84225842a8fef179434c408183da02043fb470d85361c3411a509b85261b9284cc5650d39425e16085890d69106e30a841aa12b029c150814d04c23d8c0d1828500e601dc11980f1200d0e2602081cd02cd0e061c083890881037607180dca127011c17b44ff89aa18ec27f5091882619c2847c6050f45423600c84a487171314021838b05ed422e1b49089895a3f9a7c5c62b08211ba67c5868c8db7010437445db8db6176a374c4c7039a058a049c0930de61ba2843c31b0601421603680daa10711ac09947918f223f9a840c063018941fe27c8f750fa141f6745907b9eae0b126e3c06b1b8d41e6826840a87770c741dd469388d61a4c7a88fd8a0c700948314e9f863e3a7a83bc737070b0e140ea50758c2e101a04ac37101293fc60778ff0a0a714a482950738d7a1a6a003c0070121025618b803107723a043b780070de20252838c5dd0b8940d60229034868301fc1d28340a0df0144181506d8a52400a835c157039d0bce2628343070a0bca832d0650cc21a6a834c33704a9419e03f8094a0cb12f432d851aa0c70144254818d0642135c1c14fab86ee0c9c7f346ed8dda3f9a3e5c3770f951ede3db8fab1fcd418622f8ff8a0b7077c0fb505989ca0602828c07b0a2e0d5a825c2ad0589411e07f812e82c308ac0b045558a921554252503f889240ee7b2868c9e871b0c7a150378d860a9422a8fdf1efe1774817503584623f5a818c1b103d90df6223837ca05f154c2a384a4a05717842f484a4a053117428f8fbf08e9408e22c845d1791408624d84910be1147e15a851ea03f3e442105013825634141c8500d8a0e0c161828352a013132468282f5015f02bc0954ffb887610dc2054ff982663fde7c884749b533bf46d4831b1e253fc622685d70d1e3fc47ee4fdf854a1a6a7eec3cb07cd3f6e22a8f42893f127c2f94fd78996059a7eac2c11f8f185c23686b68f17111c7c5878a9f8b15641c64fbb87961c7a7dcc5891f6d1b5635486d51ad13ede16086b89f5f090439587209f5b11243a24fa987aa03a27d3c06302f93c2e78587e89f470aec23586aa9f330a5409f82189f13131c0b14f87816a3e627c0c4c702c13d3e30c86b68e5b09d439682409e97132c263869e9e93085c30687208a3f117428f4f478a7e113c3474f43854a3dfa79ec44f0f153cce3608589202d0df61b0837c9e4b179434d4f0b8eee0f9a775c2df05ba3afe36c848e9d7717bc7a14eb98aae152c2524dd988c63762759c2af0d513ac614b85d70d15125624a83f68137028c04d4ead83560b040f6409b81360082752c203046d3a5621b83929d271ddc1af83e305b20e3a748c5ef1dc53a3e26282f48e3b1c743f6469388d61a4a257c44d0c7a12bc345448989120de273bc36106f1149614b85250d15391e39787049c4713ac0bf4def8b120b0403181ec8efb1fc435546e38efa1b8c10c47dd8e861f726ecc5fd0d51370e23480bd026937060a682349ad3174c31e47f780c600823f9c55b1efd1f963bd84708fbf15743d2c0ab03a91e0e11685ee87573e5c1d5430b89da0c2a3b8c53303a91ce62bc86aa8a4b149410b471b9eb21d12388c0bd07551c3614281d08dcb11342e7868a8dab1b7c3fb43dd87ba1a3a369c6070d511a4e15a851f8bfe1aa2257c6df0fd112563c187fa89131ce43f643fd8fd21b7c320433986ce1102187c04502bd091e07b85f704b107ae260803b02c5005619c8ea50029070e1e586d280b700ac038402986fe0a2a00ac0151d7e1fcc19c401580b6370400a8f2500a2070c7a34015802a00a40648dee80d3013c03840299e8e01a4274801500ca0c3c02d8dc1005204f419c8dc3048e068c38881eb204e0924038804f1ced0ce603481c90029070e6e181c28667019412a432f8b42147a174c3e10fbd086e1f08e0883d313341a182268393018c174419d8082058a0cac4cd07f900fe2018f8c802b016c6e0803f1e8e3bac6ea8e77039200fc7a38eeb00b637040a38ebf031200520a3c0450339005601f8f471dd6065c756801500b63704711804d028e1c448138071062a148c3338f3c828f01a400a803f1e8e3bac0ca8f4b096e051c0f44195897a065c32e87e481bb16fc107408583023d740c1403f810a01a427580dd00b6370401f83388293019c1248182807f)) (q (ReplayFast.packedGroup 6 0x173c7f4521b8b9e3cb290cc2250475485e1db878aa42b11242238ba2a4273d547ec5211853a483e87b828aa41b126c24885eaa417426c904c2931ec9481e7ac8f3ca40b117c156920388ee3e440995201a0f604ca8ffc2b720c147f62248447088a30728fdc12b004210bc0744ff988be0ab47fc5113846e16f48c09112a3f31dec21051f793b20a645474e478fe23d540d582bd1c8d1cae15b872aa3eb128c24b85f0a3e71be47c085f50721479e07f918b21411cae39582409ed73dac346510181fa4402897c455225d1cbe159872e8bdb132c2f651c9a3ce472459751e78ba2479a8f8c4cb0be500a600d8209005147be23686b8a3db15842f1869882070acc08150ef854243ba8f5c12b0252073a8f4c2bd2189479e2e78b18a3cb0a3c10b51e3808a073a8f0ceb11869477e149868c8b8313b42e051dd81de3f728a4cf710bfe1cbe382872f2291476e15982bb170947660d3829504e9475e2ae90caa29307fc8a451d5852e1a3a8bcc491098e061281cc49b2071376615d91791bb10e5e0078396a3a72cc4596869315c142661519098a3a30a8c2ee869aa39f0a8c14551cd82ca074a8e5c15103a50d9e2638566811302241b351c98ba631828e3c13d0a66074a2dfc5bf0bd9468615d91a0a38b16740e947fd855e1ff21ebc3d70b89470e17a8394a3833d543f88e468a4b175c22680ef0a4946fe14791baa2a3454464140b1829e02c40e95151a2a22b028dec20904b146be8d7873aa3770abc16251b985520abc5c251b781fe045a8a1c4510abe1a762f1869689c70afc8a1419988a21a7434d854d0abe06621bfc4e30949079e0f3837e8dff046c37f8726a36b01b408d51b3839e46b626391aca36313040b251af9eaa420a8d6c03b02c943167aa87f122520a147234f878e7a451a723c2bb1f0d1e9e15990c4848701243d34103820611941218e47026146ae0ea81d11d0b010474250d58b1643528d4c5170345469e275858ea2df1fc48b786a8a34b0a7c8bf869ea30704748c151a388d60aec09850838576420a8d0c2c51eae3dc28cfc5cf07f946760d8809f813e3aaa079c0f302ba08e28cdcfb70d6a11b431ac4ef0c691ff63fe86aaa333391c1204f539f460aec2358f52a32f08cc8c08162a32b280452a869314a115a62638568a327179c2ef90c0a0931a0482450e58cfe43928c8c1ed09d6060a839c29f0bca41ca1bfc08706fd463e2f286bd03d546362e486d0815f114c14e80aea25b0a74079912ca3171c1437e8116a31303ac7ee518791da00828c2cf5f08a623b28c1d181033a08ca894c46b05763d543f891289e9f0afc7a751818466132c11b517f846a131c87e442985b60f8c2148378830b068c02e8184a2fb43ac145517b88a2156434f51798ff61c24850517780c204228bac61904b1045637e811487ef180c1e5810307ed45ce28a85b4a2e3161435a45498b0215228b7c4671755138626f84e0a2db180c8b5c3cb1f9f11947e751698536074c118812aa2cf17fc31e5165853608c40e6812aa2c70bdc1128043039d458624e84a10b1d00de14d8157006d457e272851ca1db43b4382515d94f21a4c561515b87a618442ef90fea0330aec23590191f4536166de818b1b09456618c8d9ea2af1c0434344e189c21aea8aac285039d454e23282bb0da6040c80c51518af2311a8a7c2210515453614d815701e608ca01bc037039d452e0d1830d80ba0c32879c2c121e5452607e82429ee311ac7ec47d38da23dc20bec7d30f8605f4033840ca273080c88f8f5d0cfe44e28a3c2a905894516149868aa28718ac35d51418bca44fe36181eaa27b06ac14f855b0d3e08ac0e8513b8ab61b0c3fb51399eba1a0486045498a923a7289bc14d03a544d62c68fbca1e716342c590f2a2671af430c81110d3544c62ae81d2a25f3d7c7e5512d82a608ca895c5590d391ce623387388ffb43443fe51299e8e091c0985127885e10ec1ca51258a2a16b2891c1ab0582162484b84ef21d13e1e7d18f8721053a562168e94a2431a040d7828aa23f0a6c0ac85e70469447613f8277046d43be05990eea237044409551198d82405a102c2051eb512be2e784ae815f03cc05743bf877e120a88bc5b70c76176a88ac0670301444e2f58236a22303c40798020a21f0afc10185130d823f0c80b861921ea341c2c0858504b24234801801f02154436216812aa21711a47ec5109855a41ec85051078a520742882c29b050a08840e74e31850a09ec7185103850a09ec11a510181fe2dda87fc2070b89176e2ed82e8a1fb08d411b804502c543ee41d84a4a1f324dc2524fc3840e177c7e14343872a0d0c1c9503d8c2e40f287bc205004143d62f3866aa1e73d6c10384a4a1e33d5409950ef88a604aa876c6fd0231434e31490d2a1d343a40f650eb86c60d940da4e319c620a2a873c2ab21cd018e031904ca1d3018c0c150e7855229e2872c2070515438e16882d306a54386081812c83af075c11d50df851606bc25250dd82b2074a86dd07b1fb1436604381b4a1af0a6c22980b3025608a40e950d58b1a1292869c623094943463a182c4a19f162428b85aea19b0ab409950cb85421e92864c58b1d39431e2c485aca13b1c2c84e50c58206119409850c382aa068a860c177094942fe1018dc083af0a140eb50bd8442075a85dc5cb0f4542e60a681a2a16f) (ReplayFast.packedGroup 6 0x19fc33d85ea9c0b034406b803f09820cbc141828903da09f470281d51be6003482c4e058b4e380a23ec5090949012618a804908fa38147fa8737251e410c8348e2f252541de340867b0b4e159a834d069063e0c6c68f506999360c5c64b504388fa0c547fa8737009238149478c991a3a0c946998e2f1a810cbe26f832e9feb381423e8049062a0654947838d252a38be33d867d1c5d0e3601f843f08660e3c36d838c9c5f19842d586c49c0b38bc23e8049250e328469b831f252e38146a24e2f809211f47fa8315007e0a2413e8e2f251e1be439b80ab20ed3fd67fa8c9b064234ca717c04908fa3fd471783210632325c7028c9a9c5f012423e8ff5193234cc1938e051a3911f602e847c9c0b00fc94d86f888fb0c5423e4e01807e0a2413e815f02ca131c0ea4d6d899a1402376c6390c76342494e8d288a8335bc31d8d6c88fb00fc700437f80d638120f4c03f00f9063e260837e80930c547ca403f807e0c547ca92ac807f01240c7803f1a15064e2d18d4083230f14452403f89e2064401f920d031e061c23e8d0d0a82064c0f4454180d633cc02790430ea234548348d0e88fb34347178d0e832306440c78d08832301240c7925c807f01240c7803f0996150201fd20d031e064c0c8818708fa430c95684f10a024a2c253803f0dda13f43d58f7d25563422376cd2319fa00ac1b7804f0dd940b627e87ab1efa4aac670811319e900fe03584f1007e40b2957cd111a12345c10d8cdea05b0ebc278806b20594ab6024818f1a154aae0158334a4bb13342a050c3831e430c2638d12a18701240c785419a161406340867f05a6497223ed20d0092063c0c981910d0219fc268928b08fa140469b8d5d05a6131c25245018326063c024920d09a24a2c0c8847d075e1a0433f84d31a26131c25282d306ae34ec46c859b1a8111f621f83af086614cc1c684d1030e1a0433f8d0906de11f486184a505a60d5c465447d887e0ebc2198533071a11f4242802b06de3f9c3a58f7d0f6a1eac2a08d110a02345c2e785d1160148360c781911929418e3d990bb0a8101260c78191009232520e6c6810cf615a42b381cd06d23234018908885e714d400287a28093064c02481e9831e3442024d2ab251613bc340867f099a0b4480180490642135c028818f030e345468c920d0a021ea47f183010732343c68681e905e632cc8318d12a5570c8426b8051031e061c68490430fc14aa633f867d09de18ba953c04511a14a8e33f867d0ca64a8a952c31905d14a7633f867b25394a8e27684010c5d4a86256832720ad4a7e69e863b1a7d13ee27d832909f913ee340843f087210cc6998d4b0b8213ec6a6529b80920a2413e929a8bdb19fc33d822b0cbe17b2821c02b208547c633f867b045647c22f9c22b0be54a7611585eca53707a417981d4a53319946b1437f8d0219fc169837e804f00940138caea41b19ec31c863b241a345a7d5c02509523eaa94bcd510642327a94acd41252734bc18d8caaa52319ec33e86c4a51f327c69a831b1a414a360668ccea5171a0433f82d1099a1292944cd650ea23492943cd371a460c6c6504791895a12ac69443bd86de12cc3c883bc9baf06fc6eb4001862e0dbc259830100023f9a942c2af089249da941c44521554a061e1855d0b6143ce33e90f2a4ff03f48c58fd89d0b08ac742527d85363d6c8908590a4f749ec78e4405880a0c2a93dcdb706363c1a751c0a907211ede1bb80310f6e3a8a0a5c03502951f9622e87e51d651946324864f0ca23b927dfc45d1f7d42ce8598792a4f303f4159921ea4ef0a4c93ad0ab21a343443cf52738b9e113c33b83cb08b23f443c9879506263d641f1868706da1c7a929c5e524a547e616291f90e8149c616086b49fa73f4c8dd526f8a9a3a72936c28f058949ae05e83aaa4d3116423a4f0b9d62175c78551ed8f9a182a1fbc46507ed443e12e910e877701541dd50e1854647b2864c2b321c11ce60d990c887af0ae439c420d841a0f5a220c4550881374e18b8dd2a4cf018480750a98c0642a2374c4490dd11b5615786d4a1ef0a7488890f70475485e45388c5242e20a2932c61f080d42c615590b08efb11743be8474a427484c3c95263846a3414119526185321a2a92fc2ad2141444e8898258a443488423b525d89e2129292dd1290fc5496615d8ea0a4af111c22289a09d9f361c18c8d88899f3b1c18d8ece85e3179c26741d783ae0bc2267c159099d495692292479b2e491c6d75253853e1a7a3f2c7e50ff53efe7df84768efb1df43c9525188aa1a7a927c2af1d4110260848408a49b32540c68d10a497195c11b5245a48a3c0c18d8f16a49349146cb924786323682922c321064e3bca921c447088a2e62920c447088a2a7291fc449088a247a91ec4c70ad948ee0ca8390a3f70a7488890f723f5087e14f867b08aa0a2c10f869e9bcf06fc0de8de6a4731cdc1778e7d099208e291bcd8b031a3b727f6c4c31fda15b291ac4bd098208d2919c449088a2ef2918c7670e81075e02481d6a45f111c22288e4a45b0a7c815869ea13f117484f522b853a43dc8888236814b02940104ff788be3fdc09750df8536437a3d3cb450f4e2f12914c2b71501489e7888f290642369a912c4c505dd488e14982c4a4433e44098521f88be3fdc09846f78cfa080c37b41d78536010c02381d6a43b)))) (q (q (q (ReplayFast.packedGroup 6 0xfc36d8d128c0b00fc46b8229098e0c3c0538cbe81171764022805b071a00fc4d0808b013308a418780a71c01022e2ec805b071a00fc406867b135201244c78129008a0be4340867f0c0a173c2eb89a712e6022c1ab84c108f9022e4068289087e01d49158099019a022a302c5d9007e04a468b45ed87963a247ee45d980b60e3401f8ce50b72337c4d08ce7007e19ec4d485ed19de173c4d3866519e116e601f836f06e233ac36d8cae8a13144c871434f899638ba12bc18d1945016e12b805b1a1d01862b8881b217626ea02dc061069e17643e382570a12012425584d7249a13f43d790271a12016c64a40618f8e176412b8061075e012433a867b0cfa1f4c3028d190c962ff46048c070956135c165844908ba11c43c987950fe23d6475986a90d4e09ac15c868d0a4e42b43d487b90afe0e7c38f85b911461b42302c67d0cf600fc02483af00c21f1c3e9881504ae142431c86c50c0a342240ac99d133e265c224845d08e21e4c3f88eb313051f4e12b8d1a8f8f142412b8d108c9b13bc25245d980c217646ac8d57099638bc3218d5a8bb3095c68b84cb04ae018433f867b1a32191c2f5425784ae01842ec8d750c63199431b45d984ae194c1f7c4ef0cfe19f4125863084af01846ac83ef05f219fc21e867d0872095a1f7c64d1ab505764ce89930bae25c2030c50905f201840ae83ef1aa220f41ac43ef82ba018426e8509009217b41a783ef0bb2328465384ad0c7613e43d587a91efa3f8c952805719224a9c64945d980c205741f784dd0a12012401f85d911ae129c26387c7129e1eac3d48f7d1fc6015c9538cff1f56047465847c7807e235c26384a7005601246ae92a719fa015c3a98f7d1fce0ddc08e8cbc8bb301840ae83ef0bda137428480490bb2358467482e90e8e3f8c83783ed253210622ecc02b00a2137402484ad208a253a1f7c0490bda1424691879109ba1bb427c87a91fc60d3c64b906f07da10643328d2e82bb018426e8509009200fc1f785ed0bb2348c376879109f21ea47f1805719ea05744a28c968bb317b426e8049007e1f4c0ae8815095a176495387c7194e253c3d48fe31291253e024818d09f9252626e89448f8f12b426e863b07c213e43d48fe3128a32422ecc815095a1f4c01f815d0bda137402485d911ae1f1c6538c910c76374417447c79292415a2ecc03f09220522179c4ad0b6e18ec27c87ab1efa1f1c95082e705c217641798ca2902b14243e9803f02ba17b426e80491ac2328440a89498e8e3f8c4a2d06f07da105a40ac04905d24a9c67447d3887217dc21e82f90822105a1f7c0610bee142417c8049007e10e421e8d51080e20f464f83ef19f60fcc0c6899487df14246a88061107a327c024803f031a10e417c85f7087a101c33e899f132a181c124897a80c3343c03085091a21018668480610a120fbc68d8605895a01242d485a31a26493468a87b701aa32ca1f7c4ad09ba0ebc1658049007e19d433e87e10f561ea47be8fe300ae33cc0ae8c95005641bc84392a121120fc41f7844b06c21c7c3c98473139a181468d85a90b46344c68a88150a4e1e8a02dc05100b501863e9806091a31994948483d8076348425684dd00923f246ab863b09f21eac3d48f7d1fc64a9402b8ce711a233ea403ccd51a4a01542568e2a82bb00ec1a7902480c30184340867d234e35c2030c061092205743e98d5b100e13742848049007e20f43c884f90f56346c7be88d71ae634bc9528cf091af011475448078bda346a3e9c67b0cfa1b220aec5091aa2358c2be929080c31a0433f880700c212943e985ed007e1424024815d069e23623e9c03f0cfe1a04252801302ca423428487d3128a235c0ae49458092142441e88d9128e0d3c3328caa8fa7142441e803f0fa6251c12e81828fa700fc28487d291af0d3c03e47d380da0576926881c80c31424265883d098e129c26e804900c2357427c87a91fc612040688cd480c3142440384cb107a129c26e82cb009200fc29380611a4634a427c85b70f561ea43d18fe311ae206c02b834f19ea052492640618a4e142440384cb107a129c26e85f7075e0be41658049007e10e433d867d087a018420887d3252219942098c05180626645f98bfb0d46113423887951eb23ac457e815d204a49323e9c5f70fa6052433547d38cf625146458c651ac635cc2e587d2907b18e49488d630c7635ca030c4cb098e129c4038509009200fc33d867d00c2358c362857d8cca3442030c52709ba0b2c13e867b0cfa13e43d48fe30f72015c240883d0da216dc6818cd900c22524302857d03b606024a4cbf920de0d3c653483d89ba13e43d48fe30f563df400280091292253c84487e70a7e15e441e88651c0b029c7b4480789ba17dc28482f90596012401f8439087a35446908407095a201c26384cb1aa6355c29385b70c7613e43d587a90f463f8c4a280570cde052467d4807895a012401f8681087e19fc21c84330cf619f421e84a5100e354c36d856721460da40188fe712a624ac7be85fd1c59201e293880712a624ac2fe86050fa514261d784c11c0a0d341e283c1208614248618d59231a355c32a8d5aa31b19f4340858f1aaa348433f84a50cea19ec4a68953123243e44778905089a1a8c1ec847106c2392a861c6491ab5410e702834d078a19f433d86c51ab53fd68c687469c5f) (ReplayFast.packedGroup 6 0xfcc610403380b60e341cc8033181e016c1c6805905f202641cc803300920b8c17f8be906ae0dc465f834f092200fc144828300ba060406381ec869f01641b8805b071a0bfc65f803f1a26235c74285b91ace0f8461b42ff8d0219ec1b3403380b60e3402c82f901320e64024803f0d0219fc33d82ff0db6131c2b680331d722334470835706e232cc46b8fc90b72330c1f088fa806701641cc803f0db6016c1c686810cf6131c2b681b7069e022c024803306e206346598c8d11ae3f2401d84ef0b72330c0b28cc50603084488b403380b20e6401f86db00b60e34340867b098e15b40db834f095a01240198fe71efa0c021a7c095197900ce263803f0db600cc0188caf11ae32ca180c39900921dbc1dc42ff80b60e3402c85af01330e6426d8049007e1a04144867f050619f426084e5094a4234466890d11c20dbc1b889050a260264483818103b607b417f8fe507da17f4954801485ff241c1b7867f0cf61d4c3aa8f7d0f7615fc23f82ff0bd6359a17fc36f06e232fc33d890b0092173c82b80c719450b8e1b78c0e813300fc36d87d280b3016c1c686810cf6016469184c1013234942b385a51a5d026602d8d1f069e349c1cc834f1a4e136c02d809900b2348c2608d1f071a0124340867f04360b8c1b987c1196a1d5c180805105fd0d3e04c8347807e072217fc0c7192d0b8e02c8d230982016c1c68049007e1a0433f821b09ca1a0433f867b094a423448589050a6a34bc2cf8d2709b615fc0ed90588437303c5ef88e10a0e129204cc0591a46130402d8d1f009233341cd821b01321d5210dc0550d0219fc33e830105fe120426884dd07da349c8018d2b0b1e2334289862e81331a0433e87bb2126349c26f858f0b3e34ba02cc05b1a3e022c02484d700b2333417e87570f5e012401f818d1a12325c7e4805d209a1e4469586ed09f1016604c84d70116012401f818d1a12325c02c8fc9209a1e4469586ed09f21ea47f18fe500ae0fb48278cf48133016c68f803f07320e6c69381c91999022e02d8049007e022c68f821b19c204a404c8d2309ae1e441718cb509fa1ea47f182fd0192333217ec05507361f9a171c08d0116086c67080451c0208a4684421b80b6022c1c682f9009200fc340867b05fa349436d84c70ace32d4171821b06ae0d1c6938341019a3332171c2e3068f166c69742e385c6347a17ec05b01160e34024803f0d0219fc33d853301320bf4405899d131e266429f895d0b5e400c024803f0cf6132c0ac815d1a510bf604580991a46135c024805b01d60be41ab82fd09960d1c69580eb20be4aba1a3c08b0996124404c8d230952135c02484fd0f523f8c075803f00ae33d40a492ae85fb026402d82f906ae00ec1a9808b1a4612a426b804909fa1ea47f18533007e1a0433f827d050e05941a38d2b0dda015c67a82fd200613ac40e881f0292492c2da42fd8952135c68f84fd0f521ee43d582cb1a4e0e64293857b05fa203c84743478d0219fc32682f900b602641a9808b1a4612a426b804909fa1ea4299838d059600fc33f867b10421ffc406881d0a6a1b442da864b103e17242f58d288133022c02d8049007e130404c8d1f0d0219fc40584a509be0b8e693839913210266260803f0d0219fc04c803f00b6022c260821b0c72457a10dcd1f0d0219fc2838d2f094a167c69383991021026604c881d08fa273a04cc5130a0e207c252408b80b60e34024803f0d0219fc171821b0982022c1b7898f101a129428389a48117086c260808b00b6012401f80990cfe19ec2f5865d1a190266340867f1a9602641f08813094a141c4dd421b85c6022c019805b071a012401f834709960d3c26b83510436352a1a8c3351eea20521a7cd451ac20dbc1f089a0868f0b8c02d838d007e0d3c1a383511a890d1e1a782e300b60e3401f834706a30dbc4d2434789ae0d3c045805b05f2012401f867f0cf62664704835307c20d1a1a7c2e3096614cc045803300b6012433f867b069e135c27e8e090f560f847be85b5066a350c6a586570bd50d3e17184b3011600cc02d838d05f2012401f86810cfe35141b7898f101a3f9c1ab874b00761ed40b181b7067a400c6af42e38116016c1c680490d0219fc33d82e31a8e131c2b386051a8a135c70483e11a860d1e6a585eb0cae353a171c05b071a012401f82e306a2132c1a78639068e1a0433f867b1aa635442b385050a26202c2524347807e10fc21c8433087a0d1c6a986db21450d4604582e300b60be4024803f06a213cc1a9899307c2355a1a8c08b05c6016c1c682f9009200fc41e874f07c2264c409835506a6228c1a842e38116016c1c68049007e206c171883d0e9e12d41f089931026228c6ae83510d4d228e01f86810cfe19ec36d84c7197a12942838566907b03ac13e8433011a04aa171c4d705c6022c40d84d70092086c3a7481b8cfe19ec26585eb0c72195c32d8d63068e35ac01f86db198d205626b87e08e9f00fc6b386db19851a9e024803f0d4e1b6c651805100561d3a2ecc6810cf618142b340998cf6264c4ce85cf1a86266c3308d4e8117022c2ec8045007e026402d8d0c8c0b16946a7408b8bb2181404547d38b4a331a1a8c4c1009200fc340867f06a21f1e27284a486a3202c1a88d528d4f130402486810cf6323465f802b0ace166474b8cc08c0b0dc41b786051966)) (q (ReplayFast.packedGroup 6 0x13946a085ab0cc61472011c18f000e344402d8002800f001c0018001004634ec0318d35032623446a040638002342a011c00300460cdc7ca4023800e000c340867d1aaa13a42c785a31ab5001e0018023000e00ec02f833b03d1001e0018023000e342402dc03f087210f4278877f00d60fe41258f9d1f1a0cdc20540078006008c26980070952012401f87b700c6016c6468e85194e02fc7be87ab09f218e431d83ef195102fe024803f05d2324446b8c9f066e0dfa02dc04909521edc2b78533007e06343a887ab1efa016c024803f051209f40ea816119860ba4657809984520c3a031c003000e012425487b700c632ca045c1db1b8d018e00180230ade00fc02dc2890506032c019c1ed1b8d008e00384a90002012468e87b7196e008c3a887ab1efa342c024803f1d0a34f4174811d19c5008e0008007009212a468e87b7196e063406a8c98800f0004024803f0066347469c84c700b634dc0038c99007605941088d0b20be3f241148d3f1a7a445c671400780b634dc02486810cfa063400387511a7616748d34007807e1b6c65b803100921eac3d78f7d0de2409c0118071036e001a02dc4c720ee169c1e08e028067063c01980091ab900ce16986810cfe19f401984e9094a163c26385a31ad500ce0198501098e3e5419d82568067016c01986810cf6018c6b2856907860162031c0490ea21eac7be8023009200fc031816302be132c6b382e919d608a4689406384fa10cc02280410255008e024803f1f120164011908a80b700246924033809200cc004928880671eac7be84ad009200fc0198999066e0cec6a984c705fe07341b4802b1fcd00ce1698049007e1a0421f867f087210cc33d803309da170475c84cb02b2359c6a9833702b900ce169803f051219fc13e8439050610f46e384f10efe01ac2808eb902b63e547c681d501020cdc082840a8007000469980031a8e00262638500800734340008d33031e35140198d4b000600240db8d1f095a012401f86750efe01ac1fc823f049633e46a685b709aa016c6a481c919a2014c27c87a90f5e1d24813860b07da0c446a1833f193600ac80e405b89aa16dc25682c90a4e42b430487ab0f521a9435187b31efa1e8c3a4833d0a8604e4002813b0c160db41ba868503860b9a019c67f0cf6132c2f98d0c80130004699818f1a8a0e340048cb900b2351c01980631a9500ce0198d0c80b31a0433d923c8067000c68f83771a9e00cc3328d42806707045154009800234cc0c78d451a3e012401f80410bea058c10884cb1a96000c686822919ca12b417485db1efa121c71640038c76353468692a31a85000602d808b00b200040018d450066352c0048049007e1b6c263818d1936343401d905f11ae38046a6830119c90026000805b1a8e000c6a280991a92149c04580590066352c25684d7059601240c68c9b1a1a417c6a685b70c7642b43d587a91efa1e8c7f182e900120c0c02b848119ca0fb467c926719a10266000805b011601640018d450066352c25684d7009200fc0c68c9b1a1a417c2758d4d029218ec67c84f92066015a031c03f02c23432019c18d19363f24686400380b600041c684c10bb21304340867f0f8e00fc0098df30002016c6a380031a92149c26d805909660b2c024828904fa19ec0ea8d4f1a1a051c3318e8519ca352c1f082e9123e200c7fa891a8007000402d80030b3e353a001c68109be19f42c7400180b2022c02d838d009200fc340867d0066000c26084df00c6163c2cf809906de00040e48cdc8133167c6b540638d0219ec2cc85668007016401f800306de0dc40318d5d0db632f2031c03300b2000c1b88063007e026436d859b198d0266019805900060d1c26b836f0116012412b82fd0736344c403905f1f92005431d8d668007000c01980638d0219f48d340038066012401f806300061b6c65e8099068e32b2001c03300b2022c024803f069e35741718001896601541cd83b91ba61dbc3b680030f663df47f186f5000202fc24281ef0a890d3e019808b00920d1c04c82fd89ae012401f8cd509d606346478ccb20be3f240a48cdb19b2332431d850300ad02661cd8f7305f9018e031805900b60e3402485b5013218e431b42e38392334a04cc08d051209f40ea82f9013235740e08a2b143a15f41a940638066166c031409989ae12b483f406380b60e342638033007e018a04ac05507363a02031c67f039241b4470839b19b900ce02c808b00b60e34024803f0d0219ec019809905c6359436d84c70ada33040db8371012a0e6c66b8063194a0d3c6af84d7095a1f447be8d150f563f2482f854109f10d3e2d28d7080c70be433f8439087a06346af8d151baa139403184111a023ae46b783f311d10b8e019805b00b20e3402484b306de0b8c652802b1fce1d1c7be8fe30f560d3c68a81471baa33b40898d00869f329417c867d1abe0d5c26b848d17ca41bc68a86390bfa0fbc6b742e380b20dbc29980990066016c1c685af00921a04144867f04fa13040cf821b07360b8c66b40998066016c02c838d0d0219fc17f8d6506de02646af84c111de1f1a04cc0590066016c1c682ff1aca0dbc17c8049007e13cc6078be307360d5c66b803b013212440b1828904fa0b8e06381d4813313cc02d82f900920e345f18357007e10e421e8d150292417c2088d011ade) (ReplayFast.packedGroup 6 0x9c0b085ab02bd058616882d324f5057e16982d1248d009e18a849d05a60b44013924902c236ba08ac4a1093a125c25190f8804f0b4c6d08027022a0bec47d411585a20b4c93d8db302be0f8418a8497093a0b4416992491b5e146c0138da105f6056c1d786491b6a0fcc1f889031fa204543cb402792561274169815b075e36cc6d08c9d02be128416b8027080e115c236858f1b6224dc48c83d907be24141cf8e4b1fa1009e16882d3249236bc18a8497093a009a0c7c91f05b623ca0b0cea724f5057e1688d9680cb11b4032415d8462074a0adc2d305a2056c6cb8da1062e369a0adc2d305a2056c18f83251de5056e16982d11df60c6c788414988be0acc910414785a60b5c932413b8b123a2c43740d5814e20ba065cf1703423b3205fc32722b10266250849d092e128c87d913710fd022e00f8019002600741d883b5230d01c609c813b04e901ae7aa8e8a80cb0b4c16b907480c70f041c8406185a60b44828405f80f6147202dc905076623ba02ccfd91111014606c80d31bca06f40ec40498b4e074a01fc5290a5607b2019c491093215aa013c6510a3500261c58fdf0255000e1db83b5181d000600180091a1a00fc00084cd0df2235c8778224801300fc00086f9044a0e1c144827d0709001669c83991ac9000e00284f3000600fc00086f9099a0b44340867f081e06541128fef20060efc00480271361002600084cd00063fbc34082d10cfe400c6aa8001099a000c207800907320e7494640279aaa0e6469a4009800a00042668003081e3fbc112928b09de1a04168867f200610e421e8407007e1be40ca84f3077e30fc33e8c51001205dc5b186071ab1002655481f3175900160018001000a0d2c1a48d508007000400180091ada000494584e51a6d0026013803f0002133400488d7048608ac00183af2516134437c81b705a21a0433f80331a7a338c255818d09f61eb480187191a7607dc82d811303b6333c67b82491f4d00ce6b68000804f000400184cd0a023262004c00324ba0002001c2f9075e000494584e500060d6c0ca400380120004945868105a219fc266900309ca01449268d1500060ebc0008049007e0e640198e97136204a4013838b0b5d000e001803f1aba357c36d8e9f19790146004868100020b4433f84cd20064a2c272803f048608ac3188d63031a35c4019c05100063a7c17284ab0e9d002617c83af0d020004168867f099a400c94584e5000600fc37c8049194632941cc800913622fa4926835b0c6232aa004c55d0449001e1cd839919ad00160ca800080070004299803f0df20a2413e81d5007e000437c80ab04490006000803f0efe01ac278818f000a01b400183af05060a1c0038f951f1a0d74201840119fa09640898ce9008a08a408e8e00800f000401f8dc703b6001c0028003075e0e34024867b0cfa0024955874b0e320dbc015818d03f226ac4d49285077900266848003000a063400380010a02129c01f8dc703b61dfc02483f9049634ac37684d51c1e40b40db8098800f002433f868100020b4c0198d6509d212942658d67000a3494015818f1aba012401f81c9000e33540268071204e1ebc27f8d53002a3f04689403380123494000818f1aba12b41648003075e012401f867b0cfa15bc26985010996359c00385af0fc2274c4e887ab00c226c2004c0090001001e000818f05a6001400183af071a19fc0c68d5d05fe01642788eb8800300140368003075e0e340008049007e34740038d3706ae016c69c86db196e0dc4019405b800234740038d3700060ebc002806d06ae0e34024803f06de00ce0c6898e800f00140008d1d0056000c1d7838d009213040038d3909660dbc7f3874b0f6a016c0db833d006634ea02dc4c1007e1a0433f8df300261f1a002c003075e0e3400080490d020a2433f827d000a13040c78d1d1932067c0038d3903aa0dbc0198d3b0436031c01140338d0219fc26f84a511de167c6a040078002063c00183af071a0bfc2d28d40800b000400280071931008e1ce8cce800f000401f80491a3a34dc0038d390046034c65b4023895a1edc3e58d3b0392333a003c0011a3a12b400183af071a012401f86db00b232dc0db803106e21f443a58f7d0de61eac8338ccf039234ec26984f91a1647c482f929e800b001400380091945001e00380091aa5001e02f803b007e001a002c005007600fc011805f09e23e34687803f087210f41fc90788047017c003c33f00f90016003853305a6000c1d7838d009200fc340867f1942329464b84a909d20b241b784a50996329c0118033091a1eac3d48f7d0e920cd41708005193e418c24584e90efe01ac11f8f8d07da10043058ca88067328426a8ca900d64134926898f134a269c1ae864b0b69008e31d8ca9193e4a8c64a40078006001c64b836f0592328426984a90ade14cc16983af071a012401f8289050619ec143843d01161edc2d78aa1191a269461580330082493403283f9209a02048f880e91952329c11482f30bae2c1a003c0030ade14cc1d7838d009200fc00384a90b5e008c1b787b717c60cfc01980c7197500ce2b78289050600ca011c56f05120a0c01180c70065008e299828904fa075465a8373038228a2003c0030a66348c1b7856f00060ebc1c680490b5e2f8c19f8d508007001c0018001007e008c69b84c100c6))) (q (q (ReplayFast.packedGroup 6 0x9e04c830103d60a9422a802705a60f7411c812b0192034c1c283df0cbe196c71a8e331bea0eec71c43df85a60b44065835511a90e1604c8455054a04ac0648239070a0c04009801f003a006449b8115230e009c169890307be09a41a388d5076239021efce351c660e6c6fa43dd870a004c00f80f4870b22dc1808385013224dc7ed855b10760ef6148904a870b24dc04c91410026007c00e8019022a461c1808915089624ec0f585c7004e0b4c168873d0e7e0c4c37e86df07d6046c16d806d11aa0f141ab837f89e61902180c0990676115c22a89370d861afc45b893b12860c041de873b0fe20dfc75985ff1126096c481881900d6218c89e8384877b026419d8301126e22dc35f8943055e0a9422a84a1093a125c25182c5052243ec053855b22d21a7a1bfc4570fe23acc2ff88930406240c894806b057a218a180c937013222dc35f8943055e1b0c22b887f051e46ec481873b00d63d54431813101fa224c0b482bd04d243120fcc3c308a207e204cc301103224fc45b8293013224ec156837f126e009c16982d106da23541e28513236a0d5a1b6c06f0235026648a8099127d0c0649b8301068e23541aec41f01950c06180887f126e098428a835d11aa0db403688b7055a24fc1498027070f046c1bfc6fd0e7e0b121b6c2d305a20d261a484cf1b190d7616982d100f60d721b3c2d3003e006416b86c11a0e11b430b810908210d3692f80ff2315045616a82d108a60452180c93f116e0a4c825873d1eb23ac448a41158786039e054838e80c316240f64027804e115449f891500c224ec04cc8b70526426c045c7a12095018645b8027122a115449f8677086610b48c2806109e60b4c168808b120604541e283530826043c493408b804e115449f82931206009c219842d230a0d8422988d50116245416d80ef10fe115449f844300c2127400c812508d2039c0db83010a6602646ff8180860319dc1bc875f0eca1c7c3f583dc81cf128424b82d305a20c042b68ef71dfe0c8406c8d9a804f018427980eb0942127424b82d309460b4448a80ef10fe0a741c6812b01ae23b405380d306ae235401382db083e43e4481914101160c042b68efe80c3004c00c806101ce01f4075891501de21fc14e838d11da034c09588b7085a1154481893f0cee043c493814706ce24ea0a3c2d3003e006416b8413028e1022087c4690796427492f40e786da018403d88d5019603ac168829d071a23b448a841f05b60364481808b1dfa19847804061870e03ac48a80ef10fe0a741c680e7021e20640308455024a0dfc2508497069a44dc1a38566869b23b4250849705a20c042b68d771b72366c1b8834d1b550186075891501de21fc14e810f1032128424e8497094604ac06b837f00c243e21bfc0eb122a03bc43f829d071a23b420f88d505b60dfa1c6c453015204aa1bfc91501de21fc087881904c2039c1688d8681cf039c48a4237851e4422073c10f10320e1c16982d101ce0e340878819070e039c250849d092e128c28b90f881cf0dfc077887f053a03ac16982d1083e235413084cf046e198410180e71d910dfe077887f022603ac16982d106fe107c46a865b04c2133a1bfc29d0942125c251837f083217ac22a833b047204ac23680610152029c365856b1fb50dfe00f801908261464130837e870f0b4c1688386821f0b4c168810f070f032c46a835501960e1c46a43b988aa035c1cfc2a502550e361ab8387878a045211cc45501ae04aa087c10f047247d414e80eb092e128c2f584550256029c45b838583ea20ea1bac293221108e611c836d90fe03bc48a4239830e03ac24b80130472080c14e823b116e058c85381f310c508e624e81870032060a073c113003224541f080e71cc5043e0c380eb092e007c00c801305a20dd432d866706da044c03788d508260d3448a80ef10fe0a7411c823702c6080c87780a7021e23b46e48e5706e2396a1b6c6670cb60b446c7836d1b0d0dd616883751b32363432f836d1b750dd600f8019022601bc46a8413122a03bc43f837506ff042c72f4375803e0064332825d021e39ca1b6c3e112290d9e8cf909a86bb0f141ab435188a241ca1a7c29f046d0d2e10182bf22e90d267678321064e3b021a3c3c500c1040e0ff860302050cf616a82d10aca02ac7bb433b8cf611547af43359e1a0f840908e488623173c2e8887a861f3c041bb8de886070a4c8a34301927e14fc41d42ff87661e2a17ec5130b690bce29f8f0c85d311d422d88e085cf3f4c85542e5855e427a171c14d02d206d2170c40d050f03dc23c428388663f64745888b1eba216a12bc8bd045722dc06588a508aa114c45383c50456092e1d988aa8457231445780cb114a125c16984a305a20d4c28988bf0bd6486a10dc49709463dfc34b829f0be107e616a82d11f8907a61eb886e83430a44884419391ee3cf4422416191de14fc41f415b8502073a065c2d10196064c0b0802702b6068476283171da9073645382db115d032e16982d11de6058401381931e220c8c065419381b2009a0b0c027062a0064009807c82bf06f46f5415b82b63bec18c8f2882b70c7418b8f02804f0b441698027248a056c0af81610325070e37583e482c3125c16882d3004e491424e831502c1064e01382d305a23b3418d8ec482c3146c331927a82bf16ac93d402782b6) (ReplayFast.packedGroup 6 0x11fe23e802b0b46167420183af0ade4962201cfdb080511f608a802a883b36742438da487e312b401a818b1d190cd60c581d882c302d47a940e79ed63e8a02ac2d505a2039a015c02b22c201541f8841d05aa0b440b0845301520e520b0cfdb004e007433e816108fe3f6c00e849709460b442f58f4d066a246202ac05522c10fc68b083f1003a009a1f8d161083a128424b856b0cfa00ac23e83f0890f0c646de416182c2253220ed161004e007433e802b094212742c882c1083a11fe23e8f5e883b0a84250849708a611542b3841c88fb11b420c443d814e04aa20ec1ab0516127424b801f0032004c25181d10f8a05a40a6820e87e700040e843d985a60b447808f1506323cc21c7c29f1e49017e1ec87128057128424e802b0b1d015e462924f12b500ae0158055804e0074357833b0d9900ae02f80d101b2035c33e80cb0942125c16982d11c423c747838db71bda015403f87cb1e7e00ac1f8833b0acd00ae1688f0700560b4c78e80cb058e007c00c846d0d62042c7a28e7100ae0fcc3a9880517dd017e013849d092e0b4c1689161003a017c06588d885c7127424b82d305a2017e1aa805f06a5039e22980e680cb222418188da803b019400e805108be2264440838f24fd019600e8051057e01947e382e2871f03bc48c42e3917a220411b892a80cb007402886bd00ca25341718293052e21ca171c45f05c6016c21e42e385aa0b440548453072a0e3c29983af0dd1019635e8619057e0074028867d08da019420986bb0cc20fc420184a1093a0064009845f0b22016c1e384750f2a3d64171812502d201f2171c87511b63ac4467401d853a014400f801908fa1af420e867d0942127424b801f0032004c00e825d0696080c08580650cae08d43e282e30ded10760848487083911f623f825d0032007c23e447f803e006423f82bf08fb042423e848785a60b5c2368617082112162249278890303f407f888c88ff007c00c8fc702160d2c23ec051231e107622f847d1eae107223ec8bd11320c0c4a6441d9fb210741568886887b22f4495894d08920c4220ecfd921422232207c203232d0fe61508e0486cf3ac4439412585a60b440928da906320ba61908d94850711147fc412585a60b4477880bf1e25025646988cf088a0c42028c115012a0d9c09282a508060142092c1150cfa04947af833b08860146028845f055a0ba4141921e824b0454028812511c20a0c22382ad243d00b609f802c824b115c08a80950d82014409285c703d60ba6201805105d20ecc02880950d820c44498920508ee02d405e87930f2a21747aa8f590b123ab48528f3d202e27fa188c3f924bd0ba6156840311d204ee07f921e824b045409288e924be1c0c1898f590276450443b88e501de11147ee413b88064514479412588ae10b422383b308ee111c00f80130f261e547aa87611eb2451409291411fb603d4299812b011a0df2092d25f12610256028801f0032025435f833b08da042c15281eb08aa3f6c2ad853322560cec22b812502560234156813b088e487c23a82830f2a1d841be428381fe23fa09dc8e9034220b2092c11d206a10646f68eb71ce206f407f8836812b04540288403012a23c447988e521361fb43bd82e8812b100c028867d012a3d7c2368125121623fc156843d24d1049633e80951ebe11b422b805107660d8423b81250f26103c20e8f55027504964aa891b125a19dc1e58e4e812b0c44216845f003200747dc80c5092e128c2f5805105a60b4409282831216241c47d88570b9e0aac7878f271be210f4712809508ed0d7618a835c86230c44028845f055a242c238c475087b0a4c868406185820182188c0510cfa0a0c7af86af0622107633e8f5f08da0ecc22d805108ee1e4c7aa876b081e24c49028e8b215202d4437889f1d5a05a442181f51041103e1d9829308b6102e204847686230ecc22d8955240a11dc05a80bd0f2a21a47ac831085070ecc22d8051050625549028477016a02f43ca88691eb21624188cf3d1d5a2102141c42d0766116c02884770f261e547aa8f59081e426c8a2840b05060c42207c2d305ae0ab492f90a5026224c444f80f71f15102e84d8f3d1065102615690d087df0ecc23b4051881601441e283ef0cfa22ac20788a50196102411588c50d7e10f4236841488130fbc02883c50816103c455845b08122294065841d1a0e11cc9098886881701441e2819101960d9c20b405180a22314207840b11560fbc33e822b881e116c23887931eaa0454453878b105249e474588871eba2142028c40f08160fbc35f829f00a210f4216846d20e61062028c2d305a2032c11588a51efe0d541a9855b033e0144414440f8892111c46281f9114d102e1f7840f0816032c452834704d23b52205c3ef0816103c2048873092e004c21e842d08da10741a3880902ca076409f8099105110f6455845b07de3ee442883f91d15103e1b388b3115e21cc00f80190026042c07a80ef01fe389a205c8ab07de2314439845b08e21e547ac8eb1115d102643988ab08b60fbc36086bf117e23142e88449052e1a2c3f6877b1fa222ba203c71b0f29100e224844711e51006077927e87f33e4423943f188a63d7a1f7c1150497092c45343e18f2610821efce6d1cd237ec1a08dca87bb156c7a143858ab23d0a180c2a30ab61a6204cc2a30fe5)) (q (ReplayFast.packedGroup 6 0xd74015c007000a007400f8013054a450407a82388033009c91783af03220734453835d06c20de42998f42800f009c00e80050786035c22d8019000e04540c884330806485a003c0570032009c00e805108b600141e1922f075e0f14239879f0e861e547ac87930fe2035c0688293000e1a342018533024e00ac0ea84dd00b60164142828106063ac41eb841f109a212412e912880af0064013801d00a2116c00283c3245e0ebc1e284730f261fc47aa82d305ae23144ad88db1d66032c2fb8147082d0066013801d00a2116c00283c3245e0ebc1e284730f261fc416982d10872045400c891f12b623cc0f488db00ae0b6c065835d1ff249e41d2889f1df20af433290c48033009c00e845b000a0f0c91783af08e61e5421c8115085a3d6400c80d7093a007c0098293228a1a342e38533000e074c150812b01ea08841148dc1010900ae01580659ed2015613b8f8e800f009c028922f08b611cc3ca8f5905261e7c3a191bb0325001602a801d000a10e40138065022a116c91f805108ea1e547ac87930fe20b4c168846f024a016c92c83d71d6617dc00381e91ff249e406983a5113e1b1c7788e47061e063c2544007803a009c028846f247e00ac149868d0a6616c42d786c7000e0c3c0658109091a391c4294115804e116c91f84750f2a3d6408a819a80cb009c00e845b00a20b4c16382d103f248bc0328801115e2324453824b0cf20d8421087931eaa49642b885750576420c90f80fb01f202e438f83a50455034e01582d31e2a0e9479b406580ca03ac00e8027000a10b40fc845b245e11d402882a508de049402d92590256032406981211c3635ec1ff81131bf1048616983a51e22367c1ff81131ccd019600e802703f2116c91784750f261fc4028812111ee0abc355812500c90486013801d03f248bc22d83b308ee016c090924e84570f347758ef082430ecc032c45b08ee1e5c37e82d3023601b47fc80b5074a036c08e8e3c80b71e7c3a187931eaa0074013805100563fe47459279016a21c445082bd03da06ac2434005800a110c219802708b6007402882d305ae0cec08a805b08ea1e4c3ca879f1eaa3d643a1819b024a048420f841700ca051e143841080cb187c325864f07b20192090c01d004e0014219833b022a016c028845b088611d43ca8f59033604840a3419b915e2314125822b06cd051e013845b08ea1e547ac87930fe200ac09281471f463cdc27f80070335086e1579222828f009c22d82d305a23fe41d283a31c7a3c546988ef11c9e1b1c1ed814706222442092c3b3055a3fe447b8095873a1df202dc02700a2110c01582d304ae016428486c71e5e3c741cc8f4080b3032c22d82d711be0cd404a90b308ed001e33086c6800b007401584a1092e0b4c168833b022a3d7c00380cd0192100c23f856d000a16c42d783550cc218da003c02b000d007648c8059004e016c45e801d088a25344a3909b08be1b7202dc02700b200741ae8919088a00ac169801f00320cec22b846d08ea042c20c87931eaa016c45288b3208e0b8c07f80b501ae0f7a02dc059004e007419d805b08da115c1ae81250129016e1d7805a824b009c02c801d067611b420c801f0032042c152835d0056127424b82d300260b4417180d101b2035c11c835907be03d428e848104b63b346ed8ee10682384202cc8bd004e049402c8952824b111448c4059855e13f419d802708be42ac3c9879f1eaa1fc43a18eb30bee135c237886709da086c02c833d107e0a44162405988aa107c33d82d507f6009c1a983c7054a115425184a1092e007c00c801309b6199432b869f0ad6029c0d5812b039e03d40a68e5500fa049402c44db87b2236210dc455054a128424b84db08261b2c10d81eb0ad647d48b280a70f9113f627e88bc89ff255c491909b12b513f6013923f08be253427dc29309f3102423a44f19ff2077c3be41e983d2242a276c2d31d6617dc17044dd92460f5c42d44db87820152002c4a1092e15b401582d3119a12340028d4688ff0b4c168847e80b7015402d44d787ae2412269c0a7039d129e1e284a689a303f40a444cf8b8e190225ac5cf24c112ce15d90a089571124930410985a6007c00c8109081a11ba254c82b11963cf446d44a78a2616ca251c49d092e419428d448d919620ac29f88da89171b7434643f385120fca011c31d0652364a003c023000e35241d28cd0804700ac1698d3b004634ca23fd0691a6632641928d1c88fb11341e580ef1e1500ae015802688073d7c13e82890002073a0e6c1cd11490d4e19a88e1076e233219ac3b3076a232a015c02b08fa15bc15d922f0ef90c3e20985088337117c16982d106a6104c1888932805700ac02888c90056014423e88f708060b4c168830f0b3e166c23f88df066a0edc092842101a61e7c3a1848703a6066c76b8ec306323b2a243c3bd108911fe0158051061e166c1a3882303e607d44388845014e125c0098dff23990cd600c801311be0edc03e8124861f00ac028847d11ee0c3c1d9890c861f00ac0288403093a125c00c80131a9e0c3c79883d911be0d1c41187c506690c3e015805108fa23dc22f844708ee100c3ca8f5905a2166479a848b014e0c3a201c45f0056014423e847f1192168c2ce8403075e15bc243879f0e860ab44648fdb2446015a245c1931fb6256a243c3af08ed) (ReplayFast.packedGroup 6 0x22d23a4c31307d11d1e7d1839d210512262448f3c8e5348c41f4471b8ba60fa2380c2c9059e3ac42eb8ff28df3119436e8fcd24bd1bd607783868ddb1cec2b446e985920b3c2e7844d1fe6426a36ec2cf059603fc1fa43e987d2108c1f54247822e091c31e46db823a478c07a451182a214440d1419d84063a9411d825b03391b463688f0906363c8a368c32706423be22e4cf550fe217221a7c203069d1ae60d5819b224a46aa213c55b0d7e3f6a052ceb1014a1fb4213877b06a91ace8e48b2d18be175c642433181520a9422a855922f6195c74a8393202610ec7fd833108211ac67da844102191abe2e2842f08760e4c11246a788be0d52352c0f5073d1a8e14891a08d3f0a6c37b42538b6614a42da424f84a6093c145468584123ea2336c61304160962215c44f06c210aa328c66d0ca219ca33ac2a524a1091625e84bb0d2d03a6124824501d109f6121839080b305d402c82bd0cfe19f47c78681024209f42ab8f6e8cc711b430b86bd05821ada304d257088a182433a86630ab226ea33ac3c31375198e2228443015226b430482a51efe19844b18291071a03ac15689bb0c3a1b0c4e089bd0d26009c4be8969070e412c15e806d0e7647040f180da8cc302cc877865d8aca093432dc12903a5195e2ac853187863a8a0e2c0010389014615985308007014400140bf864602fa218c6bf0861128616084a088df0044237434b84ba0d2a0a5c4b902950a26140828887e700046fb427d84fa0fca327c67b225d193615091ea8c970a748c146498582466a0ebd22503ad18fe1599148868b12ec8bc42c784ba0b1a168c02f06890a2614482d08c7711b47de848b081518de236840b0d6d18c610585c48c5f47a439d461d8d7e44aa304c449088a26fa302c1ab23ad01ae03587928beb0a8c2b287a48be702ac89845db8cf6473a2ecc2c10515134e15084d28b9342bc84145c188d2125a2dcc7012345163e0ff91e48afb08b4132457b889204ea2b4c29320951496149808b0e89136e7bd926884e3136c13885248aab111c23a454588be3f622a0c449228914c607e916c8a473d647d6451d88be146622484748a13111493c4503a28e1cec7aa90a48a03117435544ffa1da468a1cfc455073d13f616287dd0c7d13b61918e8c89d33a0c0de8ddc89cf07fc29244dd855e136e75887ef0e8649b226bc6cb1efd12a622f846b08d23132218c54708621ae421684371efe09ec298443184ee0a047bf84310a6112961438fb48947189c2204059857a06ac0f682a105160824105809b00b112862c486ba893b08e40f64497a0f604c2246c677089a1c4a245c1b324dd002e5b78b4316fe2d8c22d835500162e1c149840880172d0c5bf8b6308b60d543cf87430f263d5424582a51d1629ec825829114063da42b2800b16a9122e2458b7f088e02a45aa448b96fe117c0538a0301522d54245847707662d8a245cb4305221022214c44b0851121e7ab8e8a890312f4394447f88b20d52239c5d307cd11be00d80170009102e313862102110ffe37583e6801714cc5bf844716c6116c1d9836108ee1e4c3ca8f550ec20df41bc803107fe0a44501800b1d1629ea1ffc44708b60ecc205400b8a66116c23b87951eb2477c5c387931eaa225c44a81b70ac20ffc23782c1171219e4841847901761c7c03f80df001511be7c780b524090ffe0d582a508b611dc3cf87430ade493c5c482c107fe0b5202cc1ab1ed201640e7444188da1aca21cc2ad0867462c098441b85f639a2201d26b1d150ffe8728ae307bf0a3c82543db81fe45aa0e5c7770e0907160e281cb0515024e03f80931c1907a624c849b092207a21ecc2a323a243847bf839b8a9e04221b3c4e71efe14a408a435d8a5213a40844359872240440ec4355888a11d21a9c3cb08b20fd21a3c45f24410d0633185ab0a45010e021838b05ee132434f4005800a48aa19ec00521ed0cee00290de866b00149164311800a47ea187c005241d0b8e002921085c300148884199800a066216bc00523250b5600290d485a7001487942d1800a38c2163c00522710a1e00290d2810300140404257800a106a125c0050c3908e6002906c8457001484a41f9800a3ae20f4c0052181073600284408337001485b4193800a40da0c8c005205d063e0028554828f0014815409b800a026a09bc00520b904960029006824300148014115800a3f2a084c00509490086002802081ab11b430b86b281a7034c70e839b1e31034e1cc839d1c2d032e224845d091502962268f0a8143481c39e409d850a09ec1194085800a0274052405b800a02843df4059800a131c83640578022406a001c00317c501461db83b317d100ae01580511bca0dbc6f0405186e60ddc77d402b9e5637ac1b88f04804f0f5c7a88e8a803f04dc25c80351d7d007684c865704990066361912a802711242384007a1a211d2002c027003a01440038005247e117c23a879f0e8622ac486821b1215001e00e8027003e004c0fc82a5000e0c54065835d0d8645041a981eb01ea196c11c83d8800f00144558027003a014422f81f9245e11d43c987f1054a00140038347121a20447d18ff903ea077c41780d51f0a215a003c8cd000b0074013805105a6116c00283af078a0f0c91784730f261e547aa87f10ec2001c00c805711be3acc19d85f7005611bc20f82e080af))))) (q (q (q (q (ReplayFast.packedGroup 6 0x153c2b082d308163ef22a4c4630dba051a177c1af0a91075e17784c903ad158e2b190dc902f304c9418c0a902b0abc1558aac90272ad410d8ab69023114419a463b85aa18ea407c46d0d7a3d3a1f2c46d07c920360ca81d28ddb3d54376480b835e07522ecc67d03561762404c0bd1ff1201e0ea81d3008a0492402c45f2405200e2a7823d0ce902061698080811314b404448018b46341a3ffc107020a00823f9c14d08f518463088af317b2175c5dd4611a02a2bd42e78aea87b30e7423b420f88aa186c30883d88307083c24d81828fcf10bc70347e184b63a6a3eec2852179158e2b1855102111f4e2f2824c8fa3173c1f347cba23e0cea3e3c001229d0ba66d480bf05d23bc2368caf717b63eb45ee46118c22190c3e340a581de029220ec6d108391f1e1cd86748b8b0f4c2e243d580360f5419c46a5801e1a9228fcbaf0a3e2cea3e2d26d16291ef622287bc8f8307ac33a855b0d951efe5ec91fd20522d1a2bfc4d923be150418185350b9615fa3dec447183d1eee2c4903c8f7305347b181d30d22440a3dbc287212d1ed600b800d01e9176e0d586db01c6176a3d8c01b01c61ec21c4cfd7071219d235cc26922510c0636182a30ab60c0487085dd0d711a7607786e8886316242188fb9085a425c30a860f0f5a064434e47afa1c2095a3d6c25724e1050e2228447182905060a08143091d1b6635e90e107b2474416a861524e118d60778116873715841cd45c384be179485f45c182da162416085150d82431c35a860f03f1094612885c30c6915fe2e0857e891f1b6424747ab949217fc4ff47a9889a477a3d2c4670ff91e8e33f8fb28f4316dc0e1c60b0f0e1dca00fc1c3003d1e460e190628d9f070c367448f8386123a3c2c1c30f451dce0e187728db3070c36c47799d1630fa3b7c44d0bae47521f4c2d907d11db68528b7a8ebf11a461e44078892101c28e475788ba0ecc1d5c3611d1602f42bc83aa8e5f1cbc7ec447381de11ca3aac5790ff91d463728f7b06a91d3e39d839d21e11d2e14091288e8b12f408447358c323d3c21a87350222405c2c2858103221a740844735841641c2394c2570d6d1c0630d861102111be615f86230d7512f61e990fe88c7160421843e58c5612821d4c6cd0d6d0e2e0b4826886cf118c3fe435d854210f2167c19b0b5d0b36152874520120d741cf42c98d5a0d9a137c4bd097619d20e1c26f0716070c33c84490ea9070e137838b0386117433c891d088a1cd20e1c26f0716117437c80eb0e021ca416481c311f2009c48b88590ab20fe441882910ffa412c1ce91ae85970f0c19842c9884203ac3ca831305920abc3cf874324da21e422e87930fe21aac2b7845511f20b2c1eb891710b21564245817906690b2616482cf088a0f92165c79f0e861e4c3b487f1055e117416582cd11f249b41d483d710f202d442c919d05c11d160238d051d1e19d2394c0eb08ba1ca40e188e28e53111c3a847018df209bc1c5845d01d6070c45646f984de0e2c37c845d0cf20b3c16687451c9d070e16482cf088a070c1aa438b871609ba2e0c7bd0c15131629983f8875b035c2d786910b650e2e45a8913071624f433d82bb08d60eb4825926d052221f441c80a7073e03ac21c80fd11223d7443081f3126a205c2ad9136875b22d4489838b127a0a94235867905920b3c166873b0e7a1c7c189874f01520e7c07583e90b8e45ec49a438b88d60b3c1668569091a1cf21aec38b0ce909be262835d075a09bc49e89250b822502374c28f0ba61ca416245c1926a22d423684270d7e3ee441c81f110c109be1ae83ad04de11142e082a512421d1430e8916839b11b427182bf0c560a9437b8e9b045a13ac0f2824d21d6073236ec58509451706222891c84df0d741d685c1118609bc22d89088b83170436e88c724f2221445d86bf1a0d1b7622f826e8b831314458845f04de111448743ad8e021ba4489435d898a0d743a583ad11861c0445a43ad8b8224bc4a5846d127a0b2c16686c11f720354484886d055a15bc22d80bd075a3e5c09945c18e02170407b80fd1122244c1a586dc8b830ab414985c112011d2e262835d0e9625623aac2cf059a117c727474b8e0225021aec74b06ba1af447a82a51242250422f82c9059e11141aa879506260f941c0c0eb07190d763a58fdb06ba23d42ac895086bb0a943a5835d11ce1874494435d83d63f6c1528455071e19ec1ae846d00860e2c1c0839f07aa3ec23a5c7550e961af44a8474b8eaa0da415284551fb607ac004874f12a20d74492845f0e950d762ee84c305920b2c06a835d1de6197c760475586d20b2416782cd1e8644fc0c986c30a66010c3a785c70eae0f8c3bc876506f21d54492875312811d5e487875312411d561d783b7076623f43a988dd082640323a9c58501a91d4622e826e8e03117c38046dd8dba21f23a7c7451226112c4754745888a111c4714701859a0b3c33b84490e261e5428c46dd889a1c02137c2cf059a11d436e879304de1c7a26dc44909b61d123a5c2c9059e0b346968e4e8dbb0b3c166800704e6393a262c6dd09891be6152838c898b1be44564043854a1154021839f008e3f7c17b84c50ce9197e32f86650d350d3e12e834e8e6b0b3c1668e4e8dd322d437489388e3703bc38d46dd859e0b3437c846501fe1b743c287810e1604c41398735088a) (ReplayFast.packedGroup 6 0x11548a092530a662b3492787e515522a8426c86790ec20d8405c8e770ae2219455987130b760b720adc21f2482056c02f82ad08be1a0c10f818308ee481492787970f3e02d437e86df0e8649b40e18a6b23f20a444ea80a70f820e7c2e38fdf01d6190408d806d031a29a406d81f70ab60f1438b8a6114ba107c3d9857109ea0c9c2a18f048387017c156821f0306070c0ae8247106e276a123c21f00be056c0c181c302ba091c15691f906ff0a444ee42478fca117c23b87950cf20d8438985bb055a1e4c7aa813101f2481402983130ec2493c26c91f90522277c41283e08387017c156845f08ee1e4c7aa813101f2481402987950ec2056c3f2924f043e060c3658fdb0a662aa455084d9017215c473b8ac9156621942fc82dc82bb029c3e0855b02b9056e152805f055a087c0c18ad1154a47e4223842124f20a44147879714fe279c53786fd0dbe080c05387c1073e171c075822d0462056c123405f843e060c1f68a9108be2a0442782bb088e3a847df84770ade13643c987950f2e3d547ac86df1fb229c41f38a8f06fe18e402f8a5b052e1a3434585350385017e540878b13b20a8405382bb088e11dc3c98f55026203dc3ca8f590ec23efc2fb867904ba2a1474d828103aa2a0c29983611cee017c7f4437f951e2a343638a850b9e3fa42998a8b06fe16b21f3c21f03062a4415d845f1502111c23b87931eaa04c407c80fb0f2a0c4c3b08fbf1d421364402884f15160fac5429141227e296c2e38a8301de0f9c1e683e089c70b6c38d43eb843e060c5408a910576111c7df8a8d0bf2117c23b87950ec20c4c3c98f55026203e407d8ea109b220144278a8515060f8622380b90ae20b7473b87890a66023433a839f0b8e03ac1f541c38a7617340e1421f8306087c3de85c907c1087e10f845d08ee128e2e48792843f128c0c1821f08be481423b80bd0f3e314c3a18568843f207427182ab23f207cc0f89279243e0a3c4da8a3916d203dc10f8b1689c7481405e8c508947060c2518447174a009c5cb44a38306117c23b87931eaa3a2c2e48bb285bb0b7c16e848e82bb05741cf42f9852a174c077871b0c7a190410c811b1f3200d416e82db09aa0e0a10fc55b04061fcc0a6825b050206bc38682590c5a051a0c1c2f908be0ab40c1821f1046481423b80b50f261e7c7aa8743026203dc852926d094615a453e834b14d9128e156926d0ad20ab42368a7d14da341c271862b057e47e436685a31d364004148884513c9087e0c191fd05f20ab422f84770f263d5409880f70f3e1d0c90280bd030607cc10f862b057e110414984770f3e1d0c3ec44418f8a1f844d9421f88be11dc3c98f55214a1e7c3a19205017a15a45b34183843e060c17c82ad23f21084148828f0f26276c52f8f55084e429441f8a728307087c17c81830d7e341c21382ad068e15bc220883713f1110622f8fd901fa07c4383814914421b8421287108307087c17c818303e228a20c1c2f9043e1104156846d05462d5427181f323f226941478183160d110622f901f1fb1087e17c82ad08be111c23b87931eaa4294220821f0d7e109c683883713ad087e22082f908be111c23b87931eaa42942368a7b09c618ac15f82ad08be111c23b879f0e8649b43c98f55026203dc5348e9b09d6164482a852f043d110622f844708ee1e4c7aa82f9214a481405e81f108821afc2138d0713f5110617c845f088e11dc3cf874303e607c4156926d0f263d54852813101ee1104501862b057e27c43f0896688830be42239205017a0ab422f84770f3e1d0c93687931eaa42945b183a7907e2c4a1a3c4630d7e11b422084a323dd0be6236883d242a20ec5408a8f0cee117c23b87931eaa1da47ec8a711a0e138c315856f15161b045418a8d06c21c7c1d383c905f2104407b834704d61d44542485188be485423b87931eaa21243ca8f591fb221365a38f3d13ed21267ec8b388ddf1bbc048483b907a4854236845f08ee1e4c3ca8f551eb220ec68384e30c560afc15b8e8b100a04c45d88b97016a03dc79e8a0d175a1b042d18baf1f5a2ba474d9001108b029c06d483b907a485422f883a907b20f4540845f088e11dc3c98f551fb229c468386bf1515128e25182770c9d210e35e80d4907b20f468386bf10862e7a41ec83d167203f492181489087117c22384770f263d54420ce8b175920fe15f846d09c619f410184eb24f9060e0a681710305207e2ee881e907b117c223883b88ee1e4c7aa8fd910733a2c59d481d856e207241bc29123f120ce181800a90530a448dd452388b60fbc3c58795142e148c4f44695853e17a434c42fd878a0bf228dca8313b22a0422d878a89c3456c2f3810884df0b841cf416782ce0114020839e807713841374037807600e404e8036881b371c6c182490819060e0c1859084df09bc28d4189831a062475e40b3a1de02cc414417f82fe388c27285ac830706bc883414f8022053c0c143398d2a153c19c4831888e111460d480ba0aa202a417c46d09c5202e40585908c4b0f4c312482d905a307a342c1050d0918963128630905b2c340528c30905705348818f629053073c46b84c783aa131c0e748238892111c551482186c2111c3c48f6d06f1207e3a984630211207605e8804903716a480681f8903311b47dc42f18b6616c428281f883af075c17846dd88da)) (q (ReplayFast.packedGroup 6 0xcdc5a288830bf20cfc59e83e10a3d10be05384ac867f1c5c42643378fe23d1c2fb8fa30ade3d548d180f7210602d415e91e902ea05a48e0903104d209ec170868500b604ac217842d0fce104420f833f066e036a38bc45f088e000c1fc853324f211d43c987951c8e3d643df8b3d243a2d12389c25d1ca91b7614990da88f70b0410282c103561b746ff847b014602060ac80808e231afc40c43e187660f82386c45f08011bb693c8ae48dc3117c2aa469985321d42327d27916cd191693c89fa8c37155c86e453589d64452276c45b012510ae618840d88be004a1f7c291052628b2059c2a10165053e006814e871319dc2154093888e0fba012c025012505f6206817c845f08bc3e3404180820e22265c6bd0f5d12c614d87dc895b0a8c7c24301a2760c02218c6bd0861125e360875289031afc39a43b78c8a12021bfc4b10f210c1625684ec843f0ab424b41398f7a04e20e1c0a7073d04e60038291051e28bc0ae8b0c80bf004c6084003843e0dfc09c81c315360aac02f800308be004c6088305084e07c4510437f843e017c09c83b508b62a4c7458f550f260d545f0421f843e070c02f83b702720ecc54a82ab088e000c22f84750f3e1d0c93681f103e62be450f822b1321087e0e1805f076e04e41d98a950556111c10f8beb0526117c003421f80be0edc09c83b3152a111c1bf845f17da128c23a4139843e04e40e184cb18220e9e22483a689f71bb474544cb838604e410f845b055a132c41184711545132e156845b1d163d543c9835523fa11c460e444188b60d1e61582f7855a004a10fc13903860bdc54d82ab08be0d1c2098c0f0a261b0c10f8c0b15fe11141f5434782720bdc54d8315181e0d1c182cc130946205a17bc13900be0ebc17b8413060a116c5508e8b1eaa1e4c1aa8c1885ef017c09c831503860ebc17b83470996110492080270f791106156845b0882009c29d89da88832a941f8c0bd20c10d1e23684630d7e0d1c2138d070b0a110413282a51fb6010c32785530b323b2477781671dd23a1c26a83f088831afc231853485ef0ab455080bd0306418209cc05f03860ecc2238139055a110427d829315560bdc6294441855a117c22384fb05262aac23a921f24f21e7c07b8b670e860afc31581f3088113ee22384f988be13e21d3c45f09f504e61d3841300be0ecc0e183af02720c1440a844718a213c455441398826111c1d98617101e1af409c8549a4f22d8a1d3c44700be0ecc0e183af06fe20541d38aa908be001c14884cb13b90e9e0e1805f07660dfc40a8447075e0e9c26582f70a91173622380068a9328e42a1c45f0a770a4400344cb8ab6029c3e0815d073e074c09484cb0a2e16bc81c85f0874f111c1d982f718a10dfe223805f0766070c1d38aa908be0ab4213837f000d0e9e02f83b303860aac22a83a7068e109c23186bf0b0a341c0f58fdb048e130c2cc826502ce06140f981f112c10e9e22383b308be49e40038b6305220a3c1d38a348a6b0a7c1238147085e1a642a98191081643fa1f5c28f000d070e02f81c307d62e5c1da8b8e87d70edc1d98b9087cf49e45a341c38386017c22f83e707d62a045cb8e8b0a4f3d5427ac79306aa2e621f5c18d08be0ecc5d88413242a2e9c54182b7014a0d5493c921f15d21e5459d80f71eb21d3479e8dc7045628321f3d21507ce2a045d18b9700d614721f3c3af07662ec45418baf0a3a0adc830921f0f2a02d407b8f591f5a3cf45748a0d053a029c06d8ba700f201d42e783111fd206b43b841c383860f9c5cb8ba5004e2a021f3c05f0766070c1f38a82860b144c0c9804306090f9e5d9832b8576111c17bc77d03be4182123c29f028e1a6a10fc5e522b61fdc334861b0321070e02f81c30d7e341c22f821f07662ce45cc824724fd087e22f86bf1a0e2cec5d3821f24fd091e35f80ef03ee2b9a10fc6bf01de2ba40fbc54903d5070e02f818d973e0ecc5d64183888e056e2228c188273144c33485e3103d017e1f68183043e017c0ad882308be0ab423b87930f2a1e7c7aa8f590e863f64936818d249e1f9426c81c30c7204e4536884714be477c8a285350a761e8209cc63910461f9492784d908be11dc3c98f551fb21e547ac83ed02722a8c42a8a9d23be451429385d50b6e1e448f641398c72208c3f2924f09b219e4156845f08ee1e4c7aa813101f21e7c3a1926d1fb21e547ac83ed03ee0a4c8ef91450a6a14ec2db860b0f9a08043c281390c1907de31c88230fca493c156845f08ee1e4c7aa813101f248140298fd90f2a0fb453e886b156a080c12e81f713ca2aac10dc4d90cf21d841b080b90ae21c4c2dd860b05ba1f3473b853d0f0907de55a886b09b219e422f8823223e453417b8aab06c202e42b883a515961c4c11585bb1b8e0b7476041c38306087c02f815b1046063422f84770f3e1d0c0e1821b1545070e156920508be11dc3ca87990eba1e7c3a187931eaa04c40e186c70fca493c26c80f900a61d844098569159e17e4555856f017215c41d2886b05ba39dc29985ad0b6213cc1e2832b1531070e10d8aca831b208c22f84770f3e1d0c2b48ad282b7017c10f818302b64904156845f08ee1e543cf876106261d0c936818d14de297c927856f14d21b0c89f8f4314c6171c2998429094e29720c6c2ad08be11dc3c98f55026203e490280530f2a) (ReplayFast.packedGroup 6 0x3d54841839d1699056e51582910881017e0d484f502720ab4001815b085613f422f805e89fb11b415684a10b1217dc31086270a3e0fbc22082c523f213f439d83af09e63d542d78533207e42945ac44418a062d5a19bc2ad21b5056e22e82af002630bc3498b58827313d40d4800308820cd409c8a290522117c156815b000d04e6001844109ea06a41f2833708be0ab409c4337800613d419b82910a4d0cde0018441066a13d40d483370e7606748df89ea888313d40d4874d0d9a341c215845d055e017e220805e8e9b13d40d4800308f60f941f7842b0a4f46ec19b873a89eb000c0d484f508be1d3429388488e9b2e7c30f87bb098a2e945d1921505762e64052921f0e9a2b9a27ac1a9173e06a427a8b39248649e227ac00308be06a41f28ba5066e13d23a9d21524f22ce23a6c0f70e251cd615687178522436a377c7931eaa3f645aa442b974a0ab4215409585760254830415382a6068a370c07b01b51b3e02d826e8c9f162c2b343d387a641c2322c2bd2009182e2d885b3097615b22bfd0850235159e15080a71ed2159c2a4c2a10356029c263453b8356134a267c169234913160bb819288f70af415081ab014e3da43d1817703f1071e06080c3004106a6223845f0352071c23d80930a9111ee0e381a908be1e4c7aa84779fb2002a214c44701720df473b80310d9e1bba1f0c4cf0ce90f461e880c101860c421e8d03102d60c4219fc2c108f6176a17fc45f0f263d547ec8b450f2a3d645a38fe90b9e2cf20e3c1a908be071c049821b86aa30da0e3c1c7055a06a422f80030f261e7c7aa874308f204cc93680f7016a016410d861f02d21c4c4f881f512ed086e001845f038e0ab43c98f55026602d402c82bd0352086c33d82a507a2000c0d48793038e117c1568f55026602d402c879f0e8649b4223853b13e1086e22f82ad0f263d5409980b500b2111c3668d07066e1b820e3c1a908be0bfc00181c7066a06a419f880f07da06345eb87950f261fc47aa8639047e117c22391a321063e8c7a380fb01f22eb445c8bb90436285219fc45f0aaa000c152867b057a0cd419f83d18406412414580330d960794417403388aa3f6c0198246867f000c19a82f98f2e1b7c37e879506261c8c5e98bb9142a0be45784335854a19ec15e80a71eba176c1cf41c78352117c00182ff0f2a3d640c68bd508be111c0e382bd054206ac05387a31ed2131c299849d0d1a02d4135880485ff024c5d64201831a2f540e3c78b142906a622f84470006071c17f82ad035245040c98f430d86161c2828533094e16cc1d784770f261e543cf8f550ec21d0c7ec926d02ee2b6c56b8add05b639da0d4c33508be06a41aa8093055a2d7436e8c3883531eec22f84470f261e547aa8f591fb206a45c68f3d23be131450441a98f263d5423c80f901f60ab43cf874324da117c0998fd90f2a3d643b087f10c72111c0ed83ed0cf23e8c7a384d9067e0d841d980b90ae21c7c2dd860b0f9a1f541e8820103522274572821b05ba0a744108a0683533d641498f3d035209d219fc44716ba15fc5b3433588be111c30f8475055a117c3c9879f1eaa1d0c23c813324da03dc05a871300b227cc82542ff88be111c17f8193227e3d0c36185870a0a171c29984a70b660ebc93c84750f2a1d841898177167a10a459b42ff88be0bfc0498355174d0bfe3dd863908be0fb43c987951eaa1fc47ac8fd905fe2d244268883168e3e8c7a383f909b214cc7f485b70c161e1c59e85d5167615c43b942ff8f2a3d643c987bb05fe0b1c12e91e917ba3cf450d42ff8f2a3d643dd844705fe2f7457b8f3d052e286c262868c85ff1e4c31c845f07da391c19a8ae915ea0bfc4f443358f261fc47d18f4709b23d548d180f901f6420c33c845f1fb21e54223833506c20ecc38f85bb0c161f341e880a51432230410d4335976202945d341c780060cfc0e38711085e117c223833508ea0ab422f84470f261e547aa8fd907c214ec50443e19eaa11e407c80fb08be0ab40998fd906261d843f8844707da3e8c7a384d90c9e17e40038291104e27f41f086448c9f117c2238b6507661c5a19ac45f088e11d421787930f3e0cdc3a1864f033b19ec15282bd04060a2c0d8904908aa05dc0ba8335028e09bc17085530339193e156926d08be14ec4fa41c7867e117c2238003038e0f9423a8589055a117c22387931eaa3f6409980b51d5a001c0098734838f0cfc156845f0006071c32785550f263d547ec80131719193e001833f08be111c23a81c70d8e0ab422f84470f263d547ec864f250a001c39ac291140d1c5e5b8889b04362812327c2ad0f3e1d0c93687931eaa1fc47d190830f2a3d640d580a707f214cc8ef86ed1ec6099c3bf864f074a3b4a0e3c2ad08be111c0e385550f263d5409980b500b21b8600380130d0b0a4452c41c788be111c19b81c6867f117c001833f08da206425083e50d7e188431386e10f261e547aa8f591fb2213428fc1f907f10cfe001845f088e0cfc2aa8bdb0f2a1e5c93c872306263d6437e86df16920af428f867b054a10bc50d8bbf05f22bdc101828b03621a14368c17505c11a161cf868502ea016a17cc0ef05f203ec08b451f857a2f743688f3d143612b60d590a7045e134a19fc00308be1b843c987951eaa1fc43b083131eb23f6484191a31f463d1c07d80f909b2))) (q (q (ReplayFast.packedGroup 6 0x111c0ac823324f22d0a119c1ab08b211d43c98f550dae01820acc44702b218f20e2c05f14e1056633884270b6e11f43734157907229c20a4c447029100ae22f8600800b00cc33e842b1eba10ac22380030656116423a87950f2e1bf405385cd088e029c373809d00660afc33e829b04060a2c0d685b7000a00ac0ab825d069608cc88a817b05c1055e1e58459000610643668ded091a0d841b59273175d00ae04e80a7057e19f414d8203051606b48908159050e00ac74d911502f613ac170910d0d7500ae12e82290d9a446a002c4470b6e029c7ac8033000600141be81d2800b0afc14d82032242029c30d8287013a19f414581ad02ae0714112802b1d3644540bd84eb0936001488c85ea80570afc12e8229083204ac015842d0222168c35d46e780be2a122dbc05f151d10ae223842b0b6e116423a87931eaa016436bc0b5208d16de0018aed066a2f1c0528bb4885700cc001832b0542029c21585b70c7919c602f8a5a8c7b111c02f8a8a8b6f1864223845908ea1e5c37e86c1022216dc095442b814e111c22c84750f2e1bf421585cd873e16de07591b68857017c52d842b15190cae5438447035347fc026c0bd175100ce019804d00060cac0d444f585220a3c4fa41a9888e0ab409d81a88657000c0268033088e11dc1958a4d092b0ab422f82910b990cae223832b08ef116419fc4750f263d5492f432b88be0ab41958b29013a271c0f98abf08f631e204ec0a704b605347b1809d035a05bc170432ba4da1d043bd8093188900ce22383d900650c0e36b8772806713d423b804d08ba000c01983030c7a20a45234303888e1254223882913fe0c0c52591410f560b92019c477009a000c1958477009a000c101829d0b6e2aec15e9049067e115401981690d96179412e91a486570cac223833f033a278414882e6867f111c85587951eb20cfc0b486711e7a07d44e24671855e11742388a4a867f0cfc4f045b783e2291a27ac477088e000c27a85b707b2111c0ae8663a4f22de231ec7410ef618060498c3e8b6f13d423b804d088e000c1ec815d014e0cd431e87930b6e180231ec4472155180610185c912d6096c3a58f628b6f07cc55d415da2760572293c67b1eb913d602684f5088e000c1ec84470a4e31da27ac04d0006111c1ec845d088e13d42db87410ef6024c1aa8c328b6f0abc162829324f22dea29ccc7b0456271227ac45d065613d43a0877b06aa11ec55744f5855e0b14149847b157912563a0877b215511de0268003092a11dc27a8b25088e0b9c85582910f2627b421785c914c91256026844700060f6424a4527855e49da281c01318ed1256157845d092a13d622384d1851e0b9a24ac013164d110680591bd01e910ae26d8a8e869f17941a743cf8c0e1252026c04d079e2f5a1f3c4d1167d0f3e0268003088e0f645e1433f9e7a2af2180cf3d148d084e5188f3d188501362238003009a0cfc811821308ea1e547ac8447060211dc50d92791e7a2d242628bdc860311ec18083f907ce0df6299868d04d604ea109d023088e084c508837d24f22cfa1bec4c5178e046608c878a8427111c23d8149967e03f40a4811987662ea2076cbb11e7a2832046c07501b501362238003067e408c23a87951eb210ac220847717b6286c93c8f3d16922f740ce844708ea1e547ac8a1b1e7a2f743c98f55208e04ec13980ff0f2e1b7c37e876115ee046408b804d01d603b41dc839f011a01045d9836107660df43c480b90e3e076429c83cf0426007c300863c88ef111c1ec444188f610bc1fc853305fd10ae223902308ea1e547ac879317922f142159029036e3cf459f8169178e47a40ce8268867f111c001833f07b22a1c3ab8ba888572f1450890291c8e2cfa1ecc2bb02750cfe548805f17910c5633882590a2a141488a41a9a4f22df202fc2b70275000e02f84f50352000c19f831508be198c15691fd07de001a18ac33f0006017c27a81a9062a0f642158a2f0522140a215c003035213d402f833f062a0f6422e842b05221bbc1aa8a22885706a427a8003067e0c5402f844107b30ab40798c2d08ba01a40c18006862b06a427a82ad067e017c1ec8315228201a4281845d08ee1114003431587b206a427a82ad067e0fbc18a842b0a070ab45ad84fd88be436a215c44903520cfc27a83ef24e910262db837f86fe47b21ecc00300be13141ec80f38c3e0af414e825d03d2080c8ad871302ea4124084810505ae46040798021046a06c411743d983520cfc27a83ef105a117420491bf0ffa1cec3a08f550ef60d5484191fd07b2302a204c45d08120d54580433f8006017c27a81a9067e10ac19a800b030649e223bd1a1169d11068d0800a88570cfc0d580a70542075429982ad207e30aa19fc1ab014e0a840ea853308f60c04156903f16b2117c7ec8f550f260d5460e431596b2468461841399a0e0f94366406985220a3c4f5405f89ea06a4001813900be10ac0348315052227e493c844514450c5615682c50e763d5422f847680d30a9433d81ab014e14ec1cf833f014e0e7c0db84550d961f042be864d1fbe377c7648ee5030e00c47bc841f012e038418a807b0de239946c886e700d110ae02f81a909ea04e41568003085e10ac3888a2f0522117c00390db088a2d3a215c1a909ea056c156845d035213d434989f905221ff48dd91f90e76) (ReplayFast.packedGroup 6 0x3f422f821f1735010622491de806b00d403480050006057422a818d0cfa30840208f5d0306111492181a11445060e07f845f08ea04ec7fb879304e60ab43b58b9907960d4c72783a1172d01060208f550f26060c934418d8d7e118c123818b89220b4a0aec45f02ba00141a38b9e82bb001401a806908be000c030815d23fa04ec13582ad17462e843a88b9882bb308c17b8b9a806b00d42228003000a062c5cc82371601010692f9229214100d60018005031649a43c98f550466000c002815d006a062c3c98f5524be2b9c3cb86fd236e03ac1cf80a701ae0104505818d03b204fc0b4898483172e6c58182ad08be084c936403588aa0a94034800500061afc23184270902055c7ed81eb09860a1c25281670b3a414c02184191e763c1c7a28f2f1d6e13540c5803506090576002800302ba30841228003000a057461092690f263d54002925f173d0576034800500060bfc0ae82458892485411b8b0a82bb49a43c98f5502ba1864360909704650576122815d09b6497c57342ff98462e6c581827118290b9e311828703221a52169c585094901863608060848b497c5d14233a4be017c540415da4be2e82034c069000a000c6128ba5055a1ef409d406980d205740028003048a3082080c45d056a181c0808423213d0576034815d05a608cc0028b9f05ce0d3c17cc0eb06990b9e0028237160d08ce169823307b1084e3a0877b04250b4e001800500d23082122c00507b211148a98b4e82bb00140348245089230aa034c15d0f7a01a2128c2b30c063f3a0aec15d00d21114221800500060944361838f1602050c2598f550e7646fc921425180d2000c0a182339bb220c2110c4f30b4a0f820aed1fd00d104063698101079d01a6001800500d2309493487931eaa497c5d2406987b208cc0348221000a000c173829102ba2892034c221000a000c12883dd00d20b9a128c25124d20b943cf85fd0e8646fc584425189a22c0a119c005000608cc1228477184909161198003000a0f64157845d08e2308a119c005174a0886002800307b22e6a109c355182908063868b3e838b015c8054159a02e14d41a5414f85c204aa08cc4a50b0a00a40c887a30fb61a940da406184060afc30c910f04ba425c20b83148067118c2c48fb90f6e10b42a982450b5900ae2eb91dc800b000c019800500c204640e2814f000600cc00280610232111c23b81c5088e00ac3ca8f59060231dc0ac86bd03d617742f182d5202e198a0e2c447038a1cec39e87411eaa3d643bd84ed24d2084c8528481086208ca0e2c44708ee15a40ac84310b12292c88c8291228e2dea0acc2ad24da05248c789ed03e229920a4ca4b03e22af208cc061000a00cc22380030292046422a918f0db211dc0a7802b055a1e4c9368f5514ca3a2c587414f8e821dec01584590aa904662238477014e0a84223845f0c021e4c3ca8f551eb2053c55d85671ed2162c29991df0eda19f415f861900b2030c08c414f88be18043c98f550ef1052603080050066000c22381490e821dec22f8474829302b42138447029211dc2b48abc8293111c02f82ab24da07cc2138639244614e4593406180c200140198447000611dc223845f029211d43cf8743077a053a0abc4630d7e1edc2a98f7e829f111c22f84750f2a1d84518883507660ab47fc921f017603e421485331fb61afc523414988be0a9421380a70c020e7c3c9879f1eaa1d0c0a483350bb20ab4882926d214a2b7a0a4c45f0c021e4c7aa877915750186002849500c20014001844708ee0e9c525406180c20014223847682333ef421681ab0542029c29d80c1025601147d0802080c300140198003088e117c150867d00c21b3408c81490356159c2ec858b04a249c2030c45f054219f408c8149035614ec2a4847b013617646f78061029e05942df825102da0304010820d0a3d052617b8abc82330aac22f80131012310a076c585021102b636085890b8244648914093801e0034056826e800b111c0198119000a463c22a809301da111c22c84750f2604ec1398459088e2ee41e5871f06c22eb2076c4630d7e091c24d84910b0a129432481c4800b00140018149088e116423a87951eb203b41b0813b04e6393c1e58a0f1e7a2ef20a4ca11178e117c79e87ed0ef6155208cc4470066001404981190292055c00186bd03d63f6c2f1856b0a52405c086813b01fe0a9c73886470d69055e223845905f211d20a4c1190126001422c82008233024c01984470232116423a87970dfa1e4c7aa8159090210c40ab867102921b9a0acc6bf054a115434d8f7f0aa6118c0ac8589212e1edc2de864882b3171c22c84750f2a0c4c33891dd0dcd04660498005088e116423a87951eb200cc07683b310a2017c08c91190b12146c2db411986c211641d98447027609cc72783cb0a462ef2049c0050066000c5088119178e2f0c22a82a50d7e118c0f58f7f09862ea422f84470766024c1f387930f6e3d547458a868233117c08c4149820218d2002c00502b2000c053803302922f0c110918f05fe06ac16085490ace3d8c169849921d10bfe22381c48443111c22c8475014e19f40e282c10a763d6c6ff82210a660e7c17f4149888e052404d81c5a4f2071204dc67d058208140d5829b00c237bc060809b20d60c3a119c44714ee2d7c1d9881c82b3001401980030292)) (q (ReplayFast.packedGroup 6 0xb1408e873b0e7a1fc43b08f550cf20a44349908323463d1c7d1807116a6014c07c85fb0bf22db45b0844b06c20e7405c808e82570a4422a82ad00120b7c0c9812b03d617a42f0819b0c922e1407e84a9086603ac1dc819082570b7c156812a83272b0c5638a79031a2ae40288ab08283076c14891a1028104ae35f83bc823307c406e82ad05220b1439e87610e761fc47aa867900120b7c235821f21063e8c7a3807101f603e40ce84d915862a7c5588aa7016e17e42258361073a023e2b882dd1cee0dec29e808e81bb0b7c0048111033a2b1a019c4510d86156434b85dd225609dc8a1846304ae45c4084401f818240c2004c03305be007c1c28193227e171c0048a1313de28045138a3d051e07fc077844b042e1c843938f550ece477452284971ee22952004c2df01ba007c0c985050d86161c2d983b901d610c4019800915de2b8415680fd095210ca004c03305be037400f81930a0a1b0c2c385b307721ed47c980eb094e10c489f85c7054a0e1422a8f430012059c14a811916822e745e88bb7172607fc15980fd0cf20b6c7a481b91c99046616f80dd003e064c28286c30b0e16cc253913f054a0e1422a8f43001200cc06c816d1f2a098c1a481f5132d037608c801f05be064c2828f430a8e44fc1528455006619ec0de82c301ba04ac1d684eb0325037606e87b1051606d407a41bda27e171c0c985051e86151c26186c304ae125c2c286b122021ad415384a70b66105c1dc80eb0f6a3e7c0de8bab1782106c5c941bd828207fc7d7858e803f007c0198a0113de3e6c2008a3c828307c453c401f8066059c15282df003e0b9c0a091d2830b2cb43498b3082830a941328140803f007c1d5848e803f00cc15282df003e0b9c0c28b3115de1a8c570418585be00cc152816704ca007c0a0c2e7052a06f40c28295037a0a5431f91db08d62d0444787fd043e0b1407d80f90e762d847aa87f10ae215d48418f4701720e941ce85f90282076473d8371878a3e520dec3cf17a106165e6811da3422e0200fc01f02332bbc0f88a66803f0b7c0b3803304ca007c0f58fdb2042061428b8599083e39fc77081bd1bb604740648e371c2203bc0ef8ab0803f0b7c35f8119179a007c643411985be1afc08c8033003e1a4c5a0411988e22b1a019c49514262bbc08c8989027e0b7c240803317a20af433d84c5054a059c1348bcd176e0dc42e980ef0cae0e347cc8fb10e420bfc7d04371973a2edc02180ef1cf238a473f811d083e373c1e2837103b1125616f84810066125452a8119098a0abc4f7828f04d207da24ac29105be12040198119098a09a415681f503ee2732240c48114260464247ca8903de2622240c1190756278c0f98964875707c40fa896c86fb0df4533411982d204620b8c46b0755046616f811902e2064a08cc11909022a24243c0271755120608c801f88d60abc24089e314ce2ac45618291237e174c077873b0e7a10cc36a86e90ffa3d5439180fb01f217ec2fc8aa7210608642b880b7003d120601381f1146511de808839082330b7c08c8ac714aa11c60f88bd082331afc08c42df85be2f2a232cbd10d262f321c4c0ff20310b7e527829105be0e22223c469066d10f61e086e088570a7c92984d6885317a42f082d5091605dc0a343f788ca1d7a05bc0b9016e2a9a1f3c0fd08710b26160846d05920f9c35d42558782095420843ef83ca0a2a1f3c58d0b1620440a3855f097a18ea164c2a508aa188431382c90c76122c1f0c55f10210f4e10185e504ba133a1e7d1b9077b2e1425490da876729e41a38b6087130ab4162873b1eaa002c8858c4685bf0b7c527816903ea27220b3c2a508aa3d2c0b34383868e311a16fcac103e2293a027c2ad051e0b1439e87230ba61a74077804f09720862027c2ad051e0b1439f86df0dfa1cf418985d30d3a03bc2718d6905be046c08b864109aa07cc027838286fb2cc40138b1086d70fdc7e690c8869f0a3c1a3c48720950cae13f8315850a081c24e430f80a228f2173c6bf022b425c2778463212e3ee4216811483ef18bc162408f811e123a0c6c6bf03ed044623186bf031a044431482e6860b1a448bf43019582009c62342ff850a1d2a0e8c6bd05fd020615181ab03a23da4160867d040a020217fc2c10db210b47db86b70b16132a169c40b097909ce1e587d084a311847dd42478b12425c30a90e8848b1b047a741b5801e06d2119c50d0aae16d2109c70b0711064614f869b1efe17a42f0819b032213942d940338d7e00ca0e1cf610431068613f83d2830709a4322826682bb0034062415b9d92377c1b88eda82af0a842ec41199fb6154c213845508c60a9433e82bf031a055c08c41438a1a042201ac0690206057401a80050006050c22c918f01fe060c0e18213014e06840ad4213873e03ac21c41c383422e820c1cb3922120d3414880eb038627e20a1cb51028649e20aec103006a0014001829d02ba11643a982ad030649e486d834d08860fbc075843c830715ec5ac415d98462d445cd82ad052613f2081c15d006a01a40028003021a0a9422a81030d7a060c07f8e710cbe3992081c005006a000c0c180ff02062b6458481a184a2108c93c4103846e2ce40818ba083072d445818b9b01fa117c147821e82bb00d4001800502ba060c11b875283072b642428b0a82bb308c5a88b03052e) (ReplayFast.packedGroup 6 0xe3407582ad08be004c55a844506aa3fe43cb80b50dfa15fa099c08f008a0a7c30e917b0ab211441e180a9071a0e4c111836506c604a4137881102f60b0a002c08f000a0504547851d0f2a0c4c54783c3151a0a741c680eb150a04cc2e7855d07d237f20a0c45f000a0a7c8bd85c7150a0d541c686570f2a03ac16c8748811f023c09eca8b08be0ab40098aca8267117c09e408f811e00d2021c0ab0aca010a047c451028210ac2a6829f0d961a6c0a3838d045a2a2c156845f01e202bc054808f06aa2aca047c45f0f263d543f8847924be151409980f714f602d404785f70c5a3d1c55f408f9d360a040bd808e82830a7c1c68a8b15661114156845f06aa04ec55d87931eaa151423c8a7b01ee073209eca8d150a2a3c8fb8750800b0014540412d87420d4a094c43f22f90496055855d247617ca08ec55d07864a043ef85b5035e137c2cb411988a215942154111835a3aaa070c56302110376149868481630d7c1a140998d8611441c7409781fa466409681dd0e59024e1e1855d22e502461e180ab0aba09f42f9407f856e370a039c6c10b1216ca027c3c323e500ee15d846b0cee1aac07387f5037609d2018c1d91f020d62007c00f02b9007603c807500410046261849f0ad9002600482a3006202ac2b28f6908a24264126804500761b2c215859322a2007432c8643009e1ed440390cb0cc2006c00880e105020314220843d0b2a3ddc7fd91011cc1013e004803108a20d7201dc0090062426435e803a808b1984228835d0be605342b283c31bfa0a8c3ef81ad01563da412687b51a0a031421e403b801200c405585650076010e89b8660807700240188661001200c484c86bf0546159422880ab049a02c42fa81d3050205440558f69204217c440585bd0d7610dc74a839507820bd2018c03b006200242178045014e0e7c0d5853b045e0a9c1cf910502ae03ac5bf80fd190611ac219403b808600ec004807f0089012e14081af0c6d010e021803b0012115404c8052808700ec00480a7073e010c36587c10ab6196a021c03b0d7e014a01dc045001200ec2f28261014e20aa01dc009008a00ec0a680a7073e024c7ed81eb01e2134c2a7814702e6049201dc0450012029c89b814d09a606bc3dc8031073e15f43e0809101e2024c09280730ac2156c14080eb0086045c37d8f550096013c01d84571fb22dfa027c0090f82011405391370ac2156c1cf814d09a606bc075850b02120b4c027404b80961f0c033817302120b4c20c8e531b02372c92a8e6f096e0b42048c0090ab600c407e8b7e8063002402285270062002402285c300ff44ec029cbcb158207cc4e4403180a603740228211001206dc053839f013a1f04021822d02523b246ef8e870062052c38786f3012e02440ad807f01a2385206ec009008a014c365855b014e0e7c04e865b0f81014e02281110012029c1cf80eb107e013e638834d23ce0adc5444045809e0114004842f17950116004804f085e013c0298009014e0e7c0d584d3008a15240b2833505463da406e8b2b0012029c0d584d3027a0e7c075828f03fe08543918f8681bb074415681ab15c22e1414782c5046e05b439d8b770736470410781a080a7002402781ab09a604f419a82ad014e0e7c07580dd02321f042e380530309046600480a7073e0a8c16085da81bb0a8c570828f058a014c39e85c70e461f0410a81fd0bb1013e02780dd1682046400483dd084e119208ccbcb01bb013c06e8ae1165600241ee842703090376004804f014e0e7c075828f21ce49b439f86fd076603f408b404f809e00241ee804f01ba2a24004842700e1037602780dd0d420ab4004855b014e0e7c3e081d301d6171c09e805306f9037602782ad0012156c053839f084e1f040e980eb1662171c09e8053851e070c162404f8602013c00482a300a62f445448aef173a203c89982b7176e2f041fb8bab0b8e112c07f80bd23ba072c09a405399060024053839f01d6203c1a68c70809f2f2c63f8009014e0e7c029804f181a2c141a78a9e80a72cc4563828f0705013e40180eb069a31c422a82ad0cf611b4683882f07aa164407a9021001e19d419c83c9009e299c558926d089648c4239404f96560a3c02783471869002616f8009053e014c22885590c3a494c06e8a5514664654013810513c5037616f8009053e014c8bd85c708a2156492980dd023204745e68b41056a17fc8b3916f0fad047606e82af05220b7c004829f00a644ac228855924a60464162873f0dbe04748bd85e10bd20f0c0a0819122b9050606e81190281064611082ce825717dc19841198012014c22882df0ab20a7c1e1838d015202bc078839306ca0d8c010817b1021037616f8009053e014c228855924a618745e880dd03e204aa06ec2df00a6002414f861d17a207c406e41158576069c2bc8107817a0782082c29f22f617842f48559033605dc2458810810b3d5417f908302de02d4042808f9d560082029c00905be450402982df0012023c8ca805305be00240478a551466009c0ce89e2811f2944088818d14020c3c522405385be014c8a0800880a7014c0478b41179a04143498bd0820b002414f82df0d7e06345e08bb706d62eac05e81151511023e029800905be023c0ce8a888173041c08286ce811f0b7c004811100e3121c5e84053823207c409582ad0522)))) (q (q (q (ReplayFast.packedGroup 6 0x2a0b9c0b101e202bc14e8173004a06d4108800303730af4101825d20920b5c0d381b102ea00820dac45f17aa2e1c39a8a568353117c222923314861cd45b94173806a1144012821100060f4c05880eb08be05cc1f3800a82e7002c2848bb8804b00d41088003013e009414e86d1071900961088003013e0a741c682e102d60844001809f053a0e3417080c301520094133808d0183107c772408d8782023204fc1b10182027a0b1c0c30629052693c8a06804b0844001802502d21b34012821100061b2c948829f03520524057838d0c8a058c11681b102ea0cf2012c21100061b2c0da810d004a1b34160829f035202bc05483d105aa43940d8816b04dd009610880030d9606d436682c108324a440d48267015e457c01280c10186078c17140258efe02a4057810d06d205cc02e923701b60f0416692550f9e00920dac21100061b2c16486cc83130b043568621031106a6248849307c1069e1018645000208d20d0c1e90bce177c16b8289031e066c74e4193863e3c5a0c4c28921d1054e0c48d8480ef01dc0a9418da46a43f2012cd811bf600946e54173a3220a140d8864b0621056e1e08b948293114410184292349051e1e1829f0ab245ec2f485e10336122c2d784e5028d04ae0d5829b20d50456109807e81630a741c6406b88a60f2c1f680610d82043407f8e71091a105c05480b08007000c002811500d6047401a82f921dd0476919805e822b000c002806b056e42847aa879300be11fc224818d246501ae001829f000a00d41c680eb056e116407f8432809b16c42d9801d8a0a063a001c03500060014035801d009a045422482b720c2487c27880bd01ee31141a5927916bd045604c8c4301320f0c0138c7d0d8205242ae80ab02ca186c1778e950e51013604c8bc7089206a200ec06b00060014026801d056e117c07c906108ea02f43ca8f591866310484d8c4281f311242228c58803b0a7c8bd84510ab20f0c1c680a9083203c41c9901306ca0d8c00e826f10220c24283835a809b01ac00282b7176a1114026906081730f5c3fc8715022901ae001806b02b603e404c80050172047422484450282009c637411d88be3fe423a80bd0f2607c42e48a388173026415b845f0d82057405c80d5082615bc0098173084a11140a08403076a2fd207cc00300d6001408e817b013248cc0ad82b708be418423a921f017a1e4c3ca88a9176628345d887f11eb219e4280927901f2069c14c92610aee15cc30685d50b960c0a08ec09924660a748ad82b708be1b0424b815d031e104c830847507860e3405e879722e603ac5c886fd06da261a035c12b0006001403581a10d8e0a7408e819283430014001812b00d602e40c9c173089211140c6c1f1148505ce15b845f1ff202f40f88013146d04ae001800502e604ac0c64191817a2ec20c6c17b24661b1c15b845f06aa41843c980bd0fe205b45d98fa30ade4a02095c2b708be05ec222835520c2487c3c980bd01ee0f0c3f88bb302563d1a0c2c02717b505ee5d38027177d05ce0018005031a02e491982b708be0fc40b6cbaf17622e9c34c8a0c82cb0a0413b87de82bb456c3608617092e03542c084e102121434334415b81520a741c683c30aba1f7c30d812503a606bc86b84130a2608c4380866e82a31604084850d0b6904a614f861c817311b433e829d071a02a41e182ef0aba1f7c2f98dfd0c3612c4205828104621abc19d85850d7501ae14f917b031a11442ac83c30cae0114054838d1a0a3a541c9822308760d941b1812904de204416183070c5a02e42084043889211146334003800a117c15b806b000600d402185031785000e001815b056e117c0ae8e8b1eaa1e4c0a841418892111461c4003853a000c1c680a7028105760098c4e82b70adc9199061017a2eb2035c06b03e228d451f80bd050501ae22f8bad00d604ca0a8c3550a32319a0a0c565226e1972099c355177104462999172820716042704005800a296c0998111000a040c1c283a714d904f623682448267001452d8103055a117c535801314da0a94088861d0ab245ec5378dd914ca0f0c054838d0cae404c17684c90be2402c2de8330822300145344085810a1f8a002c005026600d414e8141027a02640478ff9016a054405390ef02220f0c0788125003a036a0a8c45f006a026404784750f2a3d6414e8141027a3fe405a8453015e0da431c8151040609740ad80410a8214cc2e3846f046a02a41e185310726036c26682f506ca00720adc793015e0a7456989e503ea0e344b780f10109054622f808f08ea1e547ac9279055a04ec53f815114fa212c4eb82e50efa01042a084d9029714dc204413d8132023c22f83690c72213c5478a91027a2a1433b82bb07b208fc12e8355213e1df483087930f2a136417f8f5915060e8c2b887df1c9e27648fb83cd09560dfc0654141806a026436080610296050409e4151855a29d436e8ab4829715741e182fd02490506156845f028211244f2871714f90506156845f24f2004c53e413d951e121453840618d82341c0304133806a0014099813d053a0e340788453015e0e3c9298ab3088a117c3e9927908ea1e4c53d820304ba0c140428acc826700d40028351011e117c23a87931eaa04cc1a580f708f22a2a099d27914f5023e22484451569001601a8005011e04cc1e1829d0152) (ReplayFast.packedGroup 6 0x49b43a0877b08be06f61aa833716e5001e156926d0e763d541478007028213e2003c45b000e3a2c04741bb8322117c1478237055a03e40034191813211b422f8191151e0b0409c81bb0bee12841d44191856e48cc0c84099978e02645ea4159857e44640ac8fc30b02145487a812083771cbc5a34129871a03ac0944111837606f40e18677039a3a2c38181ef1eb247640ff8b3d12f204443b741cd94e21c3454241c3968e1c345de41bd93ee1c3450741bb96761c345d34151831e05442d841438b02050a0dcc2a5071a03ac22c81291fb607ac26185dd0472405a094d27f0015047630a917080bf02ac2b282a31ed1011622c803501ba009402281b10252112423a87951eb2047409d805f04d60014345804d0c21047622c811d025301140d880dd004a00d457a9109069a0a341c0404581ba009422c8045089211d43c98f55025212cc57b412988b20476224833e808b03740128035008a2bdc57a8dd9070a2bca022c0dd004a00d422c8045070a2cd407f925f07b240643828f5508461e043c983f508420e6458a4045806a0374012811d166a442402284f4823b037401283d9088a376458e40dd806a0f0c22c83ed042202642248297023a02a423a87951eb21a342998e9501ba1b048b9824504c6043407f8e6481bb00d40548099052e112422c84750f2a3d6434685330f263d5426d811d06d208dc02f80dd1519047604c847d0376026422483d88203379c1ac4099806a02640d88101009a08dc08e8a8e820302640d8823717b206e45de4099806a02641c281bd006a04a43028099070a08441e18459020208dc5a38a1902d203fc15d813b0966013c4c6901908461c1409f878103b20fd41cc8bb08253026401a8385037a026401a8385046e04a454741b988b20d5422285d30dd6477204cc099037206f611b8bdc837308dc6ec8bd8813300d42ac86570cea0b642e38099037206ee11b8bbe837308dc6ec8bba836b0f0c2ae9173012106c60ab8034834306845d641a9857a2dca0d0c3b5172906160c28bae83230644830419d88be0ab490040818cfa0b0405182050102071c2b0832b1eb504ae2348402824b0f0c092404f8122013a015c44d0055028e051812a8317117c1fb41898932062a0c1c00514cd000e108800282f30a848778225039d05ce15584f082db379c0ec41638bfa3ad20afc15f0382375a0afc15f1d5d055e152861c809b1b041e18589212e183c026414b9eaa1fc43a3414990822a2a0a3c58900e61b0407084bb0f5900c609f8030825b18a40c74129804e2ec208cc6c11f710416156854281c3162436085b081bb16245d083c30e723a542d78391094212fc143840b0f4d030623684a11032162486785af0a1e0622059c6c71dc90266222847f07961dd2046c2bd095901ae33e82c1040a0232012c02500d619f410880030582081401a808d82ae0a6c0d580ab013e04ac0ea84c702c60082035c035004a0a6c108800303561f7c01280350422000c14d81ab015607542a88f63013e02343e986c908a643bc059864d00d60b84328841722b605e4070408d806a009414d8211000606ac3ef82110006009401a81190d8a0a6c0d580ab039e00047b1818300d60302012c025006901ae04f80b101520b84061808c804b117c03582ad002601ac06e80250422000c09680b1020a1114094809918de01840d4412998da04a46354105855a49e47fc813b016a46741708105013205d45c687bb16f504160ba8104825b01ac06e80250422000c0968445028e02640d48a4301e60a448848c58828f1114520829123422dc40b481f50c1104b61088003004a037403580b124f23fe405a919d05c205d40828099029207d40b58980820b051c5c5406b81ba117c01282110006041433b8683089249e423a87930f2a3d543b5814b016205cc0358f3307ca2eec0b68bc501fe411c096825080d716247ac89f7168a2cf414c903d0d1a2cfc299806a82e70a745ed8b4904ba06840ce81a68297117c082844908ea1e547ac87931eaa49e406e83690422000c15d83d90efa427c84184d9016a02c48ce82e102ea27dc4418b3d053212ac0a580ca820b0374012810502e604a45ec8061168e48cc93c417397ba02645ed410581ba00940828445246645045dd4105a4f205ca06ec45f01ba0bdc06e851d0f2a3d64189844924f206d40128211000602c407581050362173c139926113ee0f9450841b1853a2cf437b819d83621b42082ca1b096a2efa06ec1b508be00941088003033a0a7405880eb069a10e407e80dd088a04140d480f907ca31ba082c61d020a2dd206ec45f087203f41a682ad000e0a440a380dd140e0f94525419d836a00941088003053a02c40ce8445246618745df419d81d6117c93c84750f2e1bf40ce8b4717ba0f948db8bc6833b0a7430e819d169106d6108800305761a4c0da84490a3a4a148308795016a3d6405780b1233a03c4010817513ee2cf42e784aa836b1a4c0128211000606d405880f1037211140dd81690c1207d40828a4283771a4c15d845f13fa0a4482587fd23f21d3c5ae41b988be02bc34982bb20c2001c05a8291233a00840ba8147140d06d60128211000605cc2229233033a2cf20b9c0b101e202bc15d82110006418405a919d004205d40a38b46804b00d405880f1015e0a740128211000605cc22492790372)) (q (ReplayFast.packedGroup 6 0x322207dc001158d03e60008a5481c7000460040dd80022f9a065c00117f902960008afa812b000454b408f80022caa038c46b055a03f48d08fd904da4662034c2612171017e2ab91ca809f189c89a404780022f3a022c19b051207b2021c67f0d020422020c2770f3500d627481bf0382373a019c00114f207c45004031800227bc5298eb1147900b60008c4b23c22c42012c4a9219900662338754802b00040388a88800f184c318400580023132001c18f021214342d74001800a009401680350002009400289f309f20062000c025000a00b401a800700d202a422980030002005415382bd0a6600cc0184035888a112458f40338032001401290ab0f2a3d6402086ec806300640028025000e103459a402d800e01a40548005004a000c02f8167005a01142ac8385008e10640af89ec805b0014012802d0066041400c402d800e01a4001805f000a00944f84019800a009400c8af50892001c57b80690152000c01689e913e6032c578853307862ba404a8100805b001c034845300020af406e4019800a009400c844515d500660128005000e01a457b83d915da011c57840058006001c03480190c0a117c002828f20961d043bd8355055a480405a8337046e009405483c301b600d4016804700620e9c0d4402d87862dac51d8169009e00b44db4035800e01a400c845f000a0a3c82587410ef60d5411b802518b6011c1d38c6e8033117c002828f066e002c00c8003057a00c6002845f051e001c03482ad240202d4054904b0e761d043bd873f0dfa000c8e0827b071a03ac210813302350066003800508be0a3c82587410ef60d546344005800a0a5c01880cb0a66117422484750f26000c0038069003218140528025141e02a41e1853120222e9c0a5816c8033045c002401585423da2002c043002a070c001800700d218140188025054a15648bd838502ce00140038069008e023a00ac03108ba00d45de83550f261fc47aa8003000e01a40218605143200c401280a90786420c7d1816917620e7400c898c800b009481085c7000e0fb400287590832283c5dd81630bfa06fc00a4035808600c4022800700d20e142ac82a5004a14c4023838d1f622ed410480348087010c5a1870d1771023e1008bb480872f540018025000e01a422982bd00022ee4003806901520e7c075803108ba0094001844506aa1e5c0b486fd142a2eb44c5809506da056c00c403580060af422e802506aa1e4c0b486b88063001c01880a5177d00c6012800700d200c40228bdd008e2f22018c00717ad00660c38030800314ec0008198800b03bc08840038086000c00280a5074e2a12001c0e300860aec001803501f20064222808f02522aba00cc2bb01f2117c001803501f6006455a8129808e2aca00cc45f01f203ec0028003006a0d541f5879300323d54023814881f700141f58a8681f3001409d8237088a2a12071c043000e001422f8a9107be1d043bd8355156d010e02180e30006112401380f902e62ba207cc007014a0e9c0bd40e38086009c15b845f000600d407180f901f6011c0a083eb1629011e1e180a90ab2195c1528385073e45ec3da8047204208f409b878f059503ee022800318662c3c222813881f3009c01a845f000e05ec5d883550cae0e143ca82d9030a0c4c38d8ae881c7009c22f84a30435010e15b8003000e038c0218b21088a418405e8b1681c70adc0038bbf088a0fc45d94043856e117c003828f07be1d04900877b017a0d5461d4019800a2a3c0528a84800f009400340138d8218640ac40078032011407c8043006a038c22f82ad0026117c00c8007164e18141f289f3066e2b92071c019000e2bd4576844907ca0372021c007000a117c07d82ab01f2001c07184491012010a071c45f01f60aac07c8007008602f40718ff881f703e40038af508920adc0039061017a2ba207cc1b10031037693c8ad4803300940038b1308b6037400c82f71665038e2228b1e803300d400c80071626116c06e805f13e20a44884821f066e2c9407b80e281bb001c57840bb81f602ec097404380262c5200cc0190006001c0028b13017a3fe4019c44516350066003800315e1001e0948007006a010c01980dd00320ab493687410ef60a3c00380f9032204f422d81bc82530e9c00c404380320a3c0948157008613e20ccc2a106ba06ac7d086da83231a9c61c40f981f204e20abc035000e1af4152819902ae111462b84eb1085055e00c8139851e13e2094c23700310446222847f07960ffa04cc2bf0cd9006600c8035000e084404c83c30f7600cc360813d1f8e06d415381108133026408bc0a5177102665ea8007003200d4152880f08be04a200cc007003248cc22f84750f2a3d6404c8eb1176a01145dc4019806a1af4152801903722f0a003c117051e00d400380a9054a0e3407582ad033a47e41c380b502670ebc8424117800e0a9401a838d01d6055c108845f02661e5c37e811701ee49fc0c88bc30342038e005882f0c5611b4152838d0f6a02a409c80e304163ec431d855f1d46449c12a41a1806a001c0ab8bb902923e441aa41918422001c1528035071a1ed4075815701520fb48db80ff0832403c37d86fd1cba3d543cb8269208e108405a843d034104e6160867d07de20ba003c139000e02941d38bba8273101c003c1bb03220a3c0038139055a) (ReplayFast.packedGroup 6 0xac404b40c187ca030201dc299007504661608246805b00b43dd800a80a705ec13881a8805b0024016804700a6073c15682a702da0024023828f20f900b608c80530136046414982ad0012014c2b4907d0e7a3d64016411980a6074411c82f51d61035675882388137026c0c1405388da456c02982610016125c360811902ba03547e386670826160413b82810212054c0cac103033204e40f781b882a71f7c0fc81d682070b3415581f30339014e00580530d8203547e381032239014e02984130329014e02986c10015014e8ad861701aa3f547e3827f04ee071c0a9805309be414c084852d0b420f1c19780d708a644b48e1405381aa185c7ea8d070cd608c4081914b00a5071e91a90f482a73f1c13b827f01aa019c8ad8617038e19ac68281528207125c08141c789be48d40848581001506560ae800a806b06dc23b803483270f2c0a0401b8b5e002a00bc01b002e03120a9cedb1d920c8c774414f855a0e1a09ec067083a1cdc0a940458bce177c022406f80de019a08bc35b0326019a011c3570046019a07bd25500cd038e16d806681bb07fc156828f012d032e3f480ef0e4a3e62052c29d029d019e03381fc812b152c2c085b080cf002408b829301ee093406e809501c6002408b8271014a032c09e825d00cd032e156920b019503761398009022e0a4c19b846901b9025600481170526025407bd109042d02560ca8009022e0374013809505264684139861f08d61a8410f80f70e260bf20cac009022e0abc065920b0499059e0ca926281430abc050415187961f8c3f48e9304a1050633b83610e3a1e32051c3c50dc1026e138822e810304e4156920b045d01ae04d80a30cfa0b0410281c7010201ac3278f8e826707a42578238820b0a4c14c81b8811f3f0c0a8404b820a002c004804704ae03f4047804b0282059c13081eb054e08ac09941eb801216243dd8119212e05b42538209021a101408b82fb1cb1059e004819103e607d415380ad037d050600482570282011a025c00904ae0a7c02586930201012e00480470602002414f804704ae0a9c0f881bf014e186c11180510412012c7b1815583e60642047c009008e073c12b81ff01fa0aa4005815524da023c39d872b054d05560048047039e0a3c12b91a1020104160058009008e095c082829f0d8205060388100820b0414005413383e206fa082c009008e095c31c86c7011e0a9c1548105025f41f40b641058012095c04782a701fa0aa413681050e621c2416a41058482095a047c009011e0a3c14881cf01360b8a047c009066e11a40b6400b83d6023c005873a811f0b9c04788328017023c0058f55061e3f62047c08f03d6055409782e705260414884820e820b00240998067020a03cc0a0802702cd0556004830480cf0a7410182bf0dee341c315882f0d9a096427581e50a5e019c0c084e102aa08d2047c2e7011e0c240f5413385ce04cc141812e826707ac18382e7020a097404784dd02650c1e0f582e705260c1c07b821f061f11a40b34307860e023c173830984e204ca183c2e7052600241a586cd2212341c107430585460a0e0f582ad241604ca0c9d22703260a0c6d0430383c23cf40ee420d852e3f8434685d1089e0a2a085c5c5041a042a180c2ad1032425c10485f707b6088a17fc1d1008e08e4273826e85730ab409c82b90221010e282850d00850bf605281fd049a038c26e811685f3107c77142ef8d8e0b2c75d42e98cf219dc08040a18522028416241cd839a1e940944283863a36ba0c9c329032508ee09c813b054e0a0c1498446817f08ec101826680470bbc17480bf00450bde37282f58fc63d5416842ef85d20bbc19283171b450bbe6cc831f1de90bb615682b702710b9e00482a285cb489440642e3801206fa16fc0ef069905560aa874484f309e48aa42d59d1605b2109d20b04250b4e30785df1f86081c33582770a2a0632168c1391d16056a055c0ab0aba0f0c1c840b781d617b2000c001016d0b3e000915080a7000402942cd80020eaa004c00100110b2e00086b2859300041dd42c38002440215ac00123b50ace0008f82855700044f142a780022b12152c00110bd0a8e0008c80853f00046424295800230a2146c00118190a2e0008c268513000462a4283800229e213ec00115c109d60008b5284e700045a5426f80022d02135c0011701095e0008b8284ab00045c2424d80022fc211fc001182d08f60008b6c847300045db422f80022ac2116c00118bd088e0008c6084430004631421b8002291210bc00117ed08560008bc084270004639420f800231c2104c00118e908060008b9c83fb00045c941eb80022f2a0f4c0011799078600089ee83bb000458241db80022c620ecc001164507460008aee839f000459741cd80022cc20e1c001140106fe0008a52837b000451941bb8002289a0dcc001142506d60008a3c836300044e141a9800225d20d0c00112d906760008964833700044bf4199800226220c8c0011395061600089cc82f700044dc41738002268a0b6c0011895059e0008c4682c7000461a415f80022d820adc0011755056600089ae82af000454f414980022ae20a0c001158104ee0008aa682730004544413780022b0a099c00118b904be0008c7e82530004588411b8002312208bc00117fd04460008bd0820b000464141018002))) (q (q (ReplayFast.packedGroup 6 0x5e299801700fe014601180290316003c08282c3043e08e410a81e900a209ba03fc00f00520414008802304b6013411c82150372056c0f4818b089a0f2c2e781410d1e0804054812c809b04740b2401780220a74011802905da003c0828017026900ce14e86f68023003c0148023002200cc799804d00fe06d40f8822e80ff0a0416f808103e2086a026c239042a07440ad813901fe11342eb91dd039601fa019c683059617bc20c8033047208540e880ff01de39bc0e28e42806700cc1ba828880670ab41ba8212802300a434180230516008c08682c3001e00a434186c10022098c01781030b12013408c84a7032606cc037814701b235fa017c239042a07440dc813f033100460078029004600440448033005e060a044c23903a209bc0c58400805f00cc13f40118d82145400780290d06008c2c48093009a129c0088417005e19ca019c677010203740194081846e0522017c6c10a2a1624049804d212e01cc25392250ca60c2c044400f804600a433b802f015a023c03e800f0586020404581f30471022e0f980948103008c0148677005e02b4047807d001e0bb4161808b010101f603e81388117022c04ac215041e0802045c677031610cc077808b045606c40ac810f02e5022e33b809703b2043c0ee4081805e02b400780290cee08e4117823d02f6037411581da80fb05241178157021e04ea017c023001e0b0c20c810d1cba0994133814d1ca6061c1088029036e029c6e5802f028a1c3c38c81fb0526062c10f406b812a03b4178400f801e01f403581b70052008c150847b071a08e410a815b027204a41e58114801f008c03e841900d600a4341847b001e07a411c815b027202f42e78e1f0f06384203ec06b005219dc01180ad048a004c047815b085a115c11c821503a208041b0835d089a175c05b406b88f6029c040818900d60914009842d06ba1ed41cb80c500fa028c0c0407d810211ec0358013048a10b41ae87b5072e0314011900f03123e3488c8581011e029c08f8417011608cc06d8109007201f412f809881171684044c0d901ed0206360806b88f602240144017810201aa007c47b002e003c07a869f035a4202014c023009600a4004808b0446082423d800905be073c04e8154805300a4045c009008d00a600482e3009607c40fa82a702d20642011c0230096341c41783e50d7e0acc2cd82a7005207c41714029854e0ab40538155025e44dc14781ce804700b4014802301130ab40358293010341f4031406b845e482c09b406382c6482c08d404f855a4822011c029005a008c14e846d047207a409c844d0b9e0adc02780a70c360b4438391570e2a14cc0ea8041034a06bc20586bb0ade041c0ad404f820a00a411c802d05ee07a2014c02d004611b403584a1020a17dc099802300d604141f2802d055a0b1439d8f55005208f4885816280530ab4082920b04d60cdc234811a80471a0c01682cb0bde008c1f2826505fe0be414983c5009e14cc045868880471a0c01682cb0bde00a413282f9078a018c709808103be3bb41868e230f86036c13685170152008a031c00f002e03d48bb8e3b1cc6044c0668d8e8047089401140299a0e20bc2c2859f04820afc341802d059617bc33e8063011200a420f8e1f1e5a3ce416481c71e3618cc6d94029814605bc091805b014e00a2044c02d0bde0b2c1348ee71db2384c1648dc71da1018e0168683059617bc120882f1a0e167c2cd85850c4a1604084867d001e005c06680f50112018c0e44089883e0ccc08b40638192017c04482eb00c502260f380cd0192022414f81c102260a541248ee3049e049c1fd41c19c7e39140e08dc4853f35e46d681c11b7d0a566e68e6b1cea07060e0837303750a2e132841905963a42141c11f01ed0a060c1827f83e2078213bc0ef0bae1bfc7cc41a9835205ec26e8190832706a40b9815902f606440ce81b108c2112c2eb819284e70a3c14b804683ef361c76081f71d8d09b603d91a8817f02fc13442579afa07ac70c4251853a402473e9218849b04ec117815703f2038c761424782b2061401381a084873d540124241900220ba11ac1eb1b2102ce20f80b2845b08e4071820083df06e40f78198841b026c153415582aa0a9a0a8c15703e204a2096c7e90eee162433b85cf079605441f1842d05b2128437c812d072105961ba81b0823b07d417183750435023e0b2808e8027097400940938b121b04892408f815617cc360811d0786024c047824282530804106828a812f19dc0af812903fe0a5c04b4207840e177c0c6405580aa1f22040c081026d086611680e30515083611a820d04ea0aa4905823e841b08d40dd820d011a02740ab81f302e5083615681dd0ba2029c149863924da149439e84430e463d641ae820d01d6471c10c423580120a52118c28f0de904fe14c813f01de175c371802a822b03fc08a4057821a015c807840e842f08bc1eb8162841f0f2c08a815a826b07a40dc81390472056c10a85cf089a0adc0c580bd01fe0f2c09a81410e06080418991890719081614091b30081019e196806683fb0c9c03341f98762019a0fbc32100cd07ae18d806683af0c6403341c78652019a060c4f700cd013e02780c082331b0408c415d8d820b4a08ac4690229047e08f82e4817711a405d411d8d820472027c46d009d054e15d81f6812f) (ReplayFast.packedGroup 6 0x6e200cc04100860a4c022804d08ce00ac00c8062805700240fa81f300ce00a61fc823a8033011402684670082010c14980090052019c1fc8019047500a60218293006a00ac0144035801207c411d804d0082002c0068043052601140548065006a1e94132856f0a2a006a010c09f01620984078802080830114026846700be010c1498009009e019c02081f104750106026804300ca010413e84dd04790106020804280cf0cdc0e14065813e114c054800b001a010c14980b1014a03ac06180db00da053a027c533009d017e299800b0aba013e02182930052113c027868c808b01140ad40578456074202ac6ab0ade006c299868d00a7113411c404d808604440208254809703f4137404580860a4c022404380960024023810102da010c01382a7011a05a402682e280a3187c8484043809600240b68101008600240e782730202011c028838b02a5014600481cf008e09cc0b680510546064423d81f505c5014612f8009004e054c1064043804e0a9a010c077004101061498050804305ac010402b9e7a00ac13780a104a900ae3f787430fc63d548a38f71022100a60288274801b0044006802b0052012c0828041037201440e14041802200ac014800d0096041402283c3078a0ebc020805100860802028c4a9066d010611e804104e90116002815b2342057a015c01100120f0c00683c5075e0114015844f00a214fc79e87e30fd61fc43b2802301c639dc09d81f102b5014607c81bd004e0aaa022c1bf008e07c4153402b82ae06ec0f882008053004400483c3078a00ac02286c7083e02cc79d82ef04b6080c1288f0704320304014404587860024008800d078a011402881b5037e03e408284dd03c209740a94051878a0f0c004800d00220144022404181c60102028c0090522014415681f5058a1cf47ac8f3d02d205ca028c2ad0202088c0b4819100de08c40a9825d039d01360fa8190808b0ebc0dc815b0402011c021c22d0083113c29f8361091100ae1e18011001a00241e283af09e6169c2d58e5100561454021806f008206e40ad8201008e08b4227853f06c20de43b1875b00cd010e0b9819100520bcc0ce4041801a002402081f5036a06fc13881e080830f141e18e510b560af412e81751f4a015c28285a1001a033c0cf81ed008a440a015c41f01663c1c1778f3f045a096c015802903ea06ea006c011001900ce0c88159033206c40d082930af20d9a006c3c3078a035c02881d30e6e03640688f950066002400685a30b561b1c03280f70cca091c0378d891b1a075c0fb400d81ae01440e980d100660f0c1e283af009a010c2d084e509820194290817f030200348d8825d0081010e1e183c501b2010a026c009032206640298dff0099014606c80d101ae0f1401983c30b3a169c2d4801100aa01447c78737057a017c037806383320614038819a80bf010c0148d9c80ab0f0c1e280331f2a03642d385a900220ebc09e804d82e605640d08361009901468e28054809b06142bc812a80873e5409e40418406169c27280430082445433687ca8067004406b80330b3a0a840ea81af07f2017c81c8120809307340e8403381b20044026851500d20dc41e183c505060f0c026851500120ebc028803304be199402582ad0b5a0a4c29982c50e761cf47aa8f590d1a113c146910b04e900ce026851506e20f0c1e2804903ee00cc6c481d71b19014617f816900a1012628883c50e6e089c02481a280b704440ad85790271013600480110d8e0dc41e183c5023e036420f8f0701ee01346db40579da608d47644051827204440ad8171040101361e28f950b560f140f581971da500ce1e281eb03fa013403683c3006616a47ca8f211e3e035c06880651bc6095c1bb81df02ad01361e285a30b4200ce7ca8f228057038c111853f036900a60bd80e302e5008e10b8220802f00440e88239022212cc3818009062600ac02340118022003c1e280170d82008c0308417058604347384017801e036400783c30046005c1e28415002200a4028820304b60944019806f216a03dc1a08db6806705940cc40178022003c1e283c32472008c20a8ec51dca16ac76e81d703fa3b347b38d8a801f0044007801700660134360815d0b6216d42c28142806700cc00b805701c2014202bc011009a0984040404d80a200ce00b8011001e00a43418023053a0184019825b009a16242d78175053a080c15f90490b12007c12d806105c2015c2508435085a0294074805a80af0a1c1db84c1017d00ce011801100c20a7410182bf001e00a43418033009a162400f817500ae0b84889404d820604d2019c01100c2008c20c8ed5053a080c00b800f005205a409a803302ce01ec28b9041022d00ce76f85311d8a0dbc0a840178022003c0148023002e01cc019827b0a56018420c8ed5009a05a409a82ad010643640518ee5216a166c0698062809b008c01480730022003c030803304f6080c15f80170d0645fc0268fed026a02a42298589003e05d40524073802e008c161810d00e6106472e4073802e0044007815d01121b0428a80730b66094c1a280ec8113020403fc1190a56051a00bc011002e098414e807f01020b0482481468103003c040810302710206007810303dd01fe008829d001e00a400b825d00460b0c1308677050a087408c838d00fa040c11c808b0331)) (q (ReplayFast.packedGroup 6 0x10c15c80050526382c00180b50485001600080148007000c010800d1089000e0028021001a002400182f10ade004c000801f0029000e001800100323ffc00c800700020074002861f001a008400480130122004402e9059003646b415080a709a6081413c81ad04b21ffc01e8079004a0932008c01900020014332817c8013000400c849b1ff9000e0038003002e0852001c019000e00040088009000608340f981a8803b003401440138d8208cc0354007801a00a40118075000a144c00380010026008400c879d077e000400482e9003201f400e800303e600ca00ec00100b60072012c001003200540f9824680470084002825d006e00644af40078042001412e80370032257c002915b0002008412e8203223e004c14d851300a20004006800700ea0014209802100020314063808703aa1f7c8b1881a8043000400c819480030014006802301c2009400080f30041000600280270a26003401180e100420064021800103320744037823904ee11ec0dc4001800a003401180e100860ab41498000804f0014006802301c2010c010801b0ade11ec0828049003e010c0888fa30fea3d6406a4025800a003401180e10042009c0128005001a008c163820304ba006414e81a7031a079400d4025805611ec002800d004603841568043020a0006162873b1eaa000405a802480570014006802301c2010c23d8019005d009e0118005001a03840138021004600b42c1856f000a003407082d7008607441498048804f009c15e847b005500b6002800d0b62195400d402b800a003401180e104220024139802b055a000c162873b0002078c8e0402b80320014006802301c200bc0214027800a003401180e10041008e0028023001a006403f802080470014799804300460a4c1568533004e40ec0028f330086113423d81b4804f0014799804300460a4c156802702ea05dc15e85331eca477c7f58f3d089a171c11f824b031e082c085866c8047009c0028f3300860af42998019022211ec0dc8239089a06dc14c80230d1a080c92d4027800a097479980430a6611ec08280190012008c15682c50e7a3d648ef8031089a07d40bd4023833206e40e882390ede175c0654019803205a4013801100860a4c00182ad004614cc162873b0e7a3d648ef844d0b9208ba00cc027001a003c00c4027801a009c014c00f0041009e0b48009008e00140138239089a08ac08280610222008c29980e7000a009c030805a804f002402380230a66074401382151fe208e2013c169000a00b400a4023800a1454006917300361b042b78043004604447d187f51eb2009c06a81d0804f001400691730d820084011811102d204e4115815b017206e2011c005001a45cc3608515003615bc00fc00302c2000200ec11107120852003c015000300040014005801a003c0108007000a002402381e9020a00743f186e50471007600280110222002436381e9008e00343f88fa30ade16c42d9853309e6007c00e81d0803f001400881111eaa420c05a800d00121b1c3f88fa30ade16c42d984bb000e005415e801f02ea00fc17080b10ad900762e883fd1fc1001e006800f000a11ec00a4005801a00140078002800b1a840218293055e003400082c5016a090c39d4003800a000c07d804305260ab401082c50e763d5401280b500b2001c0c281f501f1001e0108005000605a407d400389f6010a000c00b0952010c14987fd000e000c0218293004215bc000801d0906006c299802304ba02c405780f10052009c117844d0d1a02140ca40298276058c85887a880470024106802703e206f200ec0090a2a091c00e81f3041900762898515053a097405781251d32081c00e8530800315bc011844f000204ec85881f123be06f429980a703a6006c1f980da8003008c227856f09520a4c156800905d215d42b88361004e0a9404d825d045e00a400d85330d1a1f8c3f58f550fe2052c38f8765004a04c405d8f471cee16ec06f800105b900a62898e510499008e0ab80270519001e254800300860a4c15680090d8e0b143fe873b0e7a15bc16787f11eb216c429991df089a008a001c04305260ab40108009057a01642548153058a1ff439d856f02d205d48e0801f0366000c363826905c202c4305800a80070af41568293058a1cec8e0873d1eb212a4005829302a6097413d817502ee05a43fe856f00b2001c054838d0006036c3998659094d001e149815304ba0c0c138823f04e202840da4003836609ec054838d0006036c01c80f501ca001a010c01904de044401091530429008600c8111009600d4010806300de13fa010c0290042002a014c019022209bc34981e880430064088804b0b7200d400c8111008a010c004802b004208040fc8f3d008205c40dc85330051008628a800d01560082015c515001a00d400c8111008a010c01581250043014c1378009020a06e434680b90a6608ec00d80210ade07440ff803a8057080408f802a8083113c79e868d03720a5c02b40358032044402280350016003402d856f08ce09bc15a80430d263dc40f487030e12104c28984a71eb21fec00d86a90a6617dc0208201089e3cf4346868703720a5c2e380a70a7606ac0e8866f045205e48ad881a808309bc7b887090ff61c0c7ac869303d2144c006855d020a015201ac01900964064088402b9e7a) (ReplayFast.packedGroup 0 0x2c006800f0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30018 : (runProg 6 (evenMask 217) (s30018,get4 s30018 0) p30018).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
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
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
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
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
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
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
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
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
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
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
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
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 39] [60] 0 0 (by decide))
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
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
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
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h14 h15 h24 h28 h44 h56 h64 h72 h76 h78 h80 h83 h88 h103 h106
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u79 := (R u15 Z724 15)
  have u16 := (R u80 Z777 80)
  have u96 := (R u80 (R u78 (R u72 Z817 72) 78) 80)
  have u112 := (R u80 (R u78 (R u72 Z818 72) 78) 80)
  have u19 := (R u83 Z936 83)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have good : Claims4 f s30018 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3930 u96 96),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1278,(R Z5449 u112 112),Z1278,Z1278⟩,⟨Z2223,(R Z5782 u112 112),Z2223,Z2223⟩,⟨Z3007,Z7086,Z3007,Z3007⟩⟩,⟨⟨(R u65 Z221 65),(R Z4456 u56 56),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1490 93),(R Z5533 u96 96),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2493 49),(R (R Z5864 u56 56) u112 112),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7516 u28 28),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u12 Z522 12),(R (R Z4631 u103 103) u112 112),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1788,(R Z5618 u106 106),Z1788,Z1788⟩,⟨(R Z2653 u56 56),Z6280,(R Z2653 u56 56),(R Z2653 u56 56)⟩,⟨Z3460,(R Z7747 u64 64),Z3460,Z3460⟩⟩,⟨⟨(R u83 (R Z985 u81 81) 83),Z5361,(R u83 (R Z985 u81 81) 83),(R u83 (R Z985 u81 81) 83)⟩,⟨Z1956,(R Z5699 u112 112),Z1956,Z1956⟩,⟨Z2815,(R Z6772 u44 44),Z2815,Z2815⟩,Z3719⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z4308,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z1341,(R Z5473 u103 103),Z1341,Z1341⟩,⟨(R u45 Z2297 45),(R Z5803 u56 56),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3037,(R (R Z7157 u44 44) u64 64),Z3037,Z3037⟩⟩,⟨⟨(R u78 (R u72 Z284 72) 78),Z4512,(R u78 (R u72 Z284 72) 78),(R u78 (R u72 Z284 72) 78)⟩,⟨(R u93 (R u78 Z1534 78) 93),(R Z5555 u56 56),(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u113 Z2516 113),Z6008,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3211,Z7540,Z3211,Z3211⟩⟩,⟨⟨(R u80 (R u78 Z710 78) 80),(R Z4671 u106 106),(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨Z1828,(R Z5637 u106 106),Z1828,Z1828⟩,⟨Z2678,(R Z6544 u44 44),Z2678,Z2678⟩,⟨Z3563,Z7783,Z3563,Z3563⟩⟩,⟨⟨Z1035,(R Z5383 u106 106),Z1035,Z1035⟩,⟨Z1990,(R Z5722 u96 96),Z1990,Z1990⟩,⟨Z2872,(R Z6849 u44 44),Z2872,Z2872⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4360,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1381 u19 19) u28 28),(R Z5491 u106 106),(R (R Z1381 u19 19) u28 28),(R (R Z1381 u19 19) u28 28)⟩,⟨(R u109 (R Z2328 u77 77) 109),(R Z5825 u103 103),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨(R (R (R Z3078 u28 28) u44 44) u64 64),(R Z7271 u64 64),(R (R (R Z3078 u28 28) u44 44) u64 64),(R (R (R Z3078 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u72 Z329 72),(R Z4545 u96 96),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u93 Z1594 93),(R (R Z5577 u56 56) u112 112),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2552 113),Z6088,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3295,(R Z7688 u28 28),Z3295,Z3295⟩⟩,⟨⟨Z900,(R Z4707 u112 112),Z900,Z900⟩,⟨Z1854,(R (R Z5658 u96 96) u112 112),Z1854,Z1854⟩,⟨(R Z2755 u56 56),(R Z6600 u64 64),(R Z2755 u56 56),(R Z2755 u56 56)⟩,⟨Z3618,(R (R Z7829 u44 44) u64 64),Z3618,Z3618⟩⟩,⟨⟨(R u24 Z1111 24),(R Z5402 u106 106),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u72 Z2069 72),(R (R Z5738 u96 96) u112 112),(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R u113 Z2933 113),Z6876,(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4403 u112 112),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1454,(R Z5513 u103 103),Z1454,Z1454⟩,⟨(R u45 Z2393 45),(R (R Z5845 u106 106) u112 112),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3095,(R Z7349 u28 28),Z3095,Z3095⟩⟩,⟨⟨(R u65 Z434 65),(R Z4592 u103 103),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1733,(R Z5593 u112 112),Z1733,Z1733⟩,⟨(R u113 Z2603 113),Z6196,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3335,(R (R Z7714 u28 28) u44 44),Z3335,Z3335⟩⟩,⟨⟨(R Z931 u81 81),(R Z5319 u103 103),(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u45 Z1873 45),(R (R Z5682 u103 103) u112 112),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2778,Z6664,Z2778,Z2778⟩,Z3672⟩,⟨⟨(R Z1174 u19 19),Z5425,(R Z1174 u19 19),(R Z1174 u19 19)⟩,⟨Z2156,(R Z5754 u106 106),Z2156,Z2156⟩,⟨Z2979,(R Z6994 u44 44),Z2979,Z2979⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4272 u96 96),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u93 Z1292 93),Z5453,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2237,Z5787,Z2237,Z2237⟩,⟨Z3021,Z7090,Z3021,Z3021⟩⟩,⟨⟨(R u65 Z233 65),Z4476,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1497 93),(R (R Z5537 u96 96) u112 112),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2498 49),(R Z5868 u112 112),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨(R Z3180 u64 64),Z7522,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),(R Z4643 u103 103),(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨Z1801,Z5622,Z1801,Z1801⟩,⟨Z2662,(R Z6496 u28 28),Z2662,Z2662⟩,⟨Z3465,(R Z7758 u64 64),Z3465,Z3465⟩⟩,⟨⟨(R u24 Z1001 24),(R (R Z5368 u96 96) u112 112),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1967,(R Z5704 u56 56),Z1967,Z1967⟩,⟨Z2822,(R Z6830 u28 28),Z2822,Z2822⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4328 u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1347,(R Z5477 u56 56),Z1347,Z1347⟩,⟨(R u45 Z2306 45),(R Z5809 u112 112),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3043,(R Z7204 u28 28),Z3043,Z3043⟩⟩,⟨⟨(R u78 (R u72 Z288 72) 78),(R (R Z4521 u96 96) u103 103),(R u78 (R u72 Z288 72) 78),(R u78 (R u72 Z288 72) 78)⟩,⟨(R u29 Z1554 29),(R (R Z5562 u56 56) u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2523 49),Z6024,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R Z3234 u64 64),Z7544,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u78 Z715 78),(R Z4679 u56 56),(R u78 Z715 78),(R u78 Z715 78)⟩,⟨Z1837,Z5642,Z1837,Z1837⟩,⟨(R u113 Z2708 113),Z6560,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3570,(R Z7797 u44 44),Z3570,Z3570⟩⟩,⟨⟨Z1065,Z5388,Z1065,Z1065⟩,⟨Z1999,(R (R Z5726 u96 96) u103 103),Z1999,Z1999⟩,⟨Z2880,Z6857,Z2880,Z2880⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4372,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u83 Z1394 83),Z5496,(R u83 Z1394 83),(R u83 Z1394 83)⟩,⟨(R u45 Z2332 45),(R (R Z5829 u103 103) u112 112),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3083,(R Z7286 u64 64),Z3083,Z3083⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R Z4552 u96 96),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5581 u56 56),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2556 113),Z6108,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨(R (R Z3314 u96 96) u112 112),(R (R Z7696 u28 28) u64 64),(R (R Z3314 u96 96) u112 112),(R (R Z3314 u96 96) u112 112)⟩⟩,⟨⟨Z907,(R Z4713 u56 56),Z907,Z907⟩,⟨Z1859,(R Z5662 u96 96),Z1859,Z1859⟩,⟨Z2763,Z6616,Z2763,Z2763⟩,⟨Z3633,Z7844,Z3633,Z3633⟩⟩,⟨⟨Z1138,(R (R Z5408 u56 56) u112 112),Z1138,Z1138⟩,⟨Z2083,(R Z5742 u96 96),Z2083,Z2083⟩,⟨Z2947,(R Z6921 u28 28),Z2947,Z2947⟩,Z3848⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4412,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1465 u76 76) u96 96),(R Z5517 u56 56),(R (R Z1465 u76 76) u96 96),(R (R Z1465 u76 76) u96 96)⟩,⟨(R u45 (R u15 Z2397 15) 45),(R (R Z5849 u56 56) u106 106),(R u45 (R u15 Z2397 15) 45),(R u45 (R u15 Z2397 15) 45)⟩,⟨Z3099,(R Z7363 u44 44),Z3099,Z3099⟩⟩,⟨⟨(R Z455 u77 77),Z4600,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1737,(R (R Z5600 u96 96) u103 103),Z1737,Z1737⟩,⟨(R u113 Z2613 113),Z6212,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3353,(R (R Z7722 u28 28) u64 64),Z3353,Z3353⟩⟩,⟨⟨(R u83 Z967 83),(R Z5333 u106 106),(R u83 Z967 83),(R u83 Z967 83)⟩,⟨Z1924,(R Z5686 u103 103),Z1924,Z1924⟩,⟨Z2782,Z6684,Z2782,Z2782⟩,Z3680⟩,⟨⟨(R u83 Z1192 83),(R Z5432 u96 96),(R u83 Z1192 83),(R u83 Z1192 83)⟩,⟨(R Z2160 u44 44),(R (R Z5764 u56 56) u103 103),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨Z2990,(R Z7015 u64 64),Z2990,Z2990⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4284 u103 103),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1307,(R Z5458 u96 96),Z1307,Z1307⟩,⟨Z2241,(R Z5794 u103 103),Z2241,Z2241⟩,⟨Z3028,(R (R Z7121 u28 28) u44 44),Z3028,Z3028⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),(R Z4495 u112 112),(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨(R u29 Z1502 29),(R Z5541 u96 96),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2506 113),Z5964,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3195,Z7527,Z3195,Z3195⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),(R Z4652 u106 106),(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨Z1815,(R (R Z5627 u103 103) u112 112),Z1815,Z1815⟩,⟨Z2667,(R Z6512 u28 28),Z2667,Z2667⟩,⟨Z3495,(R Z7769 u44 44),Z3495,Z3495⟩⟩,⟨⟨(R u83 Z1018 83),(R Z5374 u103 103),(R u83 Z1018 83),(R u83 Z1018 83)⟩,⟨Z1973,(R (R Z5709 u96 96) u103 103),Z1973,Z1973⟩,⟨(R Z2836 u103 103),(R (R Z6838 u28 28) u64 64),(R Z2836 u103 103),(R Z2836 u103 103)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4343 u106 106),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1353,(R Z5482 u103 103),Z1353,Z1353⟩,⟨(R u109 Z2315 109),Z5816,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3047,(R Z7208 u44 44),Z3047,Z3047⟩⟩,⟨⟨Z292,(R Z4531 u96 96),Z292,Z292⟩,⟨(R u29 Z1564 29),(R (R Z5567 u106 106) u112 112),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2527 49),Z6040,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3254,(R Z7548 u44 44),Z3254,Z3254⟩⟩,⟨⟨(R (R u15 (R Z747 u13 13) 15) u16 16),Z4688,(R (R u15 (R Z747 u13 13) 15) u16 16),(R (R u15 (R Z747 u13 13) 15) u16 16)⟩,⟨Z1846,(R Z5646 u112 112),Z1846,Z1846⟩,⟨Z2731,Z6571,Z2731,Z2731⟩,⟨Z3578,(R Z7807 u64 64),Z3578,Z3578⟩⟩,⟨⟨(R u93 Z1082 93),(R (R Z5393 u56 56) u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2031,(R (R Z5730 u96 96) u103 103),Z2031,Z2031⟩,⟨(R Z2890 u88 88),(R Z6865 u44 44),(R Z2890 u88 88),(R Z2890 u88 88)⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4380 u96 96),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u83 Z1401 83),(R Z5500 u112 112),(R u83 Z1401 83),(R u83 Z1401 83)⟩,⟨(R u109 Z2363 109),(R (R Z5834 u56 56) u103 103),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3087,Z7312,Z3087,Z3087⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z4565,(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5585,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2575,Z6140,Z2575,Z2575⟩,⟨Z3318,(R Z7702 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z922,(R Z4719 u56 56),Z922,Z922⟩,⟨Z1864,Z5674,Z1864,Z1864⟩,⟨Z2770,(R Z6632 u44 44),Z2770,Z2770⟩,Z3642⟩,⟨⟨(R Z1143 u88 88),(R Z5413 u56 56),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2107,(R (R Z5746 u96 96) u112 112),Z2107,Z2107⟩,⟨Z2959,Z6949,Z2959,Z2959⟩,Z3855⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4420,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u29 Z1473 29),(R Z5521 u96 96),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R Z2456 u44 44) u64 64),(R (R Z5853 u56 56) u112 112),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3103,(R (R Z7382 u44 44) u64 64),Z3103,Z3103⟩⟩,⟨⟨(R u78 Z491 78),Z4612,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R Z1760 u106 106),(R (R Z5604 u56 56) u96 96),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 (R u83 Z2617 83) 113),(R Z6232 u64 64),(R u113 (R u83 Z2617 83) 113),(R u113 (R u83 Z2617 83) 113)⟩,⟨Z3373,Z7733,Z3373,Z3373⟩⟩,⟨⟨(R u83 Z971 83),Z5342,(R u83 Z971 83),(R u83 Z971 83)⟩,⟨Z1937,(R Z5690 u106 106),Z1937,Z1937⟩,⟨Z2801,(R Z6700 u64 64),Z2801,Z2801⟩,Z3691⟩,⟨⟨(R u24 Z1203 24),(R Z5439 u56 56),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2206,(R (R Z5769 u106 106) u112 112),Z2206,Z2206⟩,⟨(R Z2996 u106 106),(R Z7035 u64 64),(R Z2996 u106 106),(R Z2996 u106 106)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4296 u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1333 u28 28),(R Z5462 u96 96),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R Z5798 u56 56) u106 106),(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨Z3032,Z7139,Z3032,Z3032⟩⟩,⟨⟨(R u78 (R u72 Z275 72) 78),(R Z4500 u56 56),(R u78 (R u72 Z275 72) 78),(R u78 (R u72 Z275 72) 78)⟩,⟨(R u29 Z1509 29),Z5549,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2511 113),Z5996,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3206,Z7533,Z3206,Z3206⟩⟩,⟨⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R (R Z4660 u56 56) u106 106),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44)⟩,⟨Z1821,(R (R Z5633 u106 106) u112 112),Z1821,Z1821⟩,⟨Z2674,(R Z6528 u28 28),Z2674,Z2674⟩,⟨Z3547,(R Z7778 u44 44),Z3547,Z3547⟩⟩,⟨⟨(R u83 Z1025 83),(R Z5378 u56 56),(R u83 Z1025 83),(R u83 Z1025 83)⟩,⟨Z1983,(R (R Z5718 u96 96) u106 106),Z1983,Z1983⟩,⟨Z2867,Z6842,Z2867,Z2867⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4351 u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1357,(R Z5487 u103 103),Z1357,Z1357⟩,⟨(R u109 Z2320 109),(R (R Z5821 u103 103) u106 106),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3052,(R Z7242 u28 28),Z3052,Z3052⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z4537 u56 56) u96 96),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u29 Z1568 29),(R Z5572 u112 112),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2532 49),Z6072,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3261,Z7553,Z3261,Z3261⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4699 u112 112),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1850,(R Z5654 u96 96),Z1850,Z1850⟩,⟨Z2744,Z6584,Z2744,Z2744⟩,⟨Z3613,(R Z7820 u44 44),Z3613,Z3613⟩⟩,⟨⟨(R u24 Z1096 24),(R (R Z5398 u106 106) u112 112),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R (R Z2053 u8 8) u56 56),(R (R (R Z5734 u56 56) u96 96) u106 106),(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨(R u49 Z2901 49),Z6869,(R u49 Z2901 49),(R u49 Z2901 49)⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4395 u106 106),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1409,Z5508,Z1409,Z1409⟩,⟨(R u45 Z2383 45),(R Z5841 u106 106),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3091,(R Z7344 u28 28),Z3091,Z3091⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),(R Z4576 u56 56),(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨Z1712,Z5589,Z1712,Z1712⟩,⟨(R u49 Z2586 49),Z6160,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3325,(R Z7709 u28 28),Z3325,Z3325⟩⟩,⟨⟨Z927,Z4731,Z927,Z927⟩,⟨Z1868,Z5678,Z1868,Z1868⟩,⟨Z2774,(R Z6648 u44 44),Z2774,Z2774⟩,Z3651⟩,⟨⟨(R Z1147 u88 88),(R Z5420 u96 96),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2144,(R Z5750 u96 96),Z2144,Z2144⟩,⟨Z2967,Z6953,Z2967,Z2967⟩,Z3860⟩⟩,⟨⟨⟨(R u72 Z180 72),(R Z4443 u106 106),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R u93 Z1485 93),(R Z5527 u112 112),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R Z5859 u56 56),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7512 u28 28),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u15 (R u12 Z513 12) 15),(R (R Z4623 u103 103) u106 106),(R u15 (R u12 Z513 12) 15),(R u15 (R u12 Z513 12) 15)⟩,⟨Z1765,(R Z5609 u103 103),Z1765,Z1765⟩,⟨(R Z2649 u56 56),Z6264,(R Z2649 u56 56),(R Z2649 u56 56)⟩,⟨Z3385,(R Z7740 u64 64),Z3385,Z3385⟩⟩,⟨⟨(R u83 Z981 83),(R Z5352 u96 96),(R u83 Z981 83),(R u83 Z981 83)⟩,⟨Z1945,(R Z5694 u56 56),Z1945,Z1945⟩,⟨Z2807,Z6728,Z2807,Z2807⟩,Z3712⟩,⟨⟨(R (R u24 (R Z1226 u8 8) 24) u56 56),Z5445,(R (R u24 (R Z1226 u8 8) 24) u56 56),(R (R u24 (R Z1226 u8 8) 24) u56 56)⟩,⟨Z2217,(R Z5775 u56 56),Z2217,Z2217⟩,⟨Z3000,Z7060,Z3000,Z3000⟩,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3946 u106 106),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u93 Z1281 93),(R Z5450 u56 56),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2224,(R Z5784 u56 56),Z2224,Z2224⟩,⟨Z3009,Z7087,Z3009,Z3009⟩⟩,⟨⟨(R u65 Z226 65),(R Z4469 u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1492 93),(R (R Z5534 u96 96) u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2494 49),(R (R Z5865 u56 56) u112 112),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3158,(R Z7517 u28 28),Z3158,Z3158⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4632 u103 103) u112 112),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1789,Z5619,Z1789,Z1789⟩,⟨(R Z2654 u56 56),Z6284,(R Z2654 u56 56),(R Z2654 u56 56)⟩,⟨Z3462,(R Z7748 u44 44),Z3462,Z3462⟩⟩,⟨⟨(R u83 (R Z986 u81 81) 83),(R Z5363 u96 96),(R u83 (R Z986 u81 81) 83),(R u83 (R Z986 u81 81) 83)⟩,⟨Z1961,(R Z5700 u112 112),Z1961,Z1961⟩,⟨Z2817,Z6798,Z2817,Z2817⟩,Z3722⟩⟩,⟨⟨⟨Z35,Z4312,Z35,Z35⟩,⟨Z1343,(R Z5474 u106 106),Z1343,Z1343⟩,⟨(R u45 Z2298 45),Z5805,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3038,Z7165,Z3038,Z3038⟩⟩,⟨⟨(R u72 Z285 72),(R Z4513 u96 96),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u93 Z1535 93),Z5557,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2518 113),Z6012,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3228,Z7541,Z3228,Z3228⟩⟩,⟨⟨(R u80 (R u78 Z711 78) 80),(R Z4672 u106 106),(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨Z1830,(R Z5638 u112 112),Z1830,Z1830⟩,⟨Z2679,Z6548,Z2679,Z2679⟩,⟨Z3564,(R Z7786 u64 64),Z3564,Z3564⟩⟩,⟨⟨(R Z1041 u88 88),(R Z5385 u112 112),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1993,(R Z5723 u96 96),Z1993,Z1993⟩,⟨Z2874,Z6850,Z2874,Z2874⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4364,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1383 u28 28),(R Z5492 u106 106),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2329,(R Z5826 u103 103),Z2329,Z2329⟩,⟨Z3079,(R Z7275 u44 44),Z3079,Z3079⟩⟩,⟨⟨(R u72 Z332 72),(R Z4547 u96 96),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R (R Z1604 u79 79) u96 96),(R Z5578 u112 112),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R u113 Z2553 113),Z6092,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3301,(R Z7689 u28 28),Z3301,Z3301⟩⟩,⟨⟨Z901,(R Z4708 u112 112),Z901,Z901⟩,⟨Z1855,(R (R Z5659 u56 56) u96 96),Z1855,Z1855⟩,⟨(R Z2756 u56 56),(R Z6604 u44 44),(R Z2756 u56 56),(R Z2756 u56 56)⟩,⟨Z3619,(R (R Z7831 u44 44) u64 64),Z3619,Z3619⟩⟩,⟨⟨Z1127,(R Z5403 u112 112),Z1127,Z1127⟩,⟨(R u72 Z2072 72),(R (R Z5739 u56 56) u96 96),(R u72 Z2072 72),(R u72 Z2072 72)⟩,⟨(R u113 Z2934 113),Z6887,(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z3825⟩⟩,⟨⟨⟨(R u83 (R u65 Z126 65) 83),(R Z4404 u112 112),(R u83 (R u65 Z126 65) 83),(R u83 (R u65 Z126 65) 83)⟩,⟨(R (R Z1460 u76 76) u96 96),(R Z5514 u106 106),(R (R Z1460 u76 76) u96 96),(R (R Z1460 u76 76) u96 96)⟩,⟨(R u45 Z2394 45),(R (R Z5846 u106 106) u112 112),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3096,(R Z7350 u28 28),Z3096,Z3096⟩⟩,⟨⟨(R u65 Z440 65),(R Z4595 u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1734,(R Z5594 u56 56),Z1734,Z1734⟩,⟨(R u113 Z2604 113),Z6200,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3339,(R (R Z7715 u28 28) u44 44),Z3339,Z3339⟩⟩,⟨⟨(R Z932 u81 81),(R Z5320 u106 106),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u109 Z1905 109),(R (R Z5683 u56 56) u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2779,(R Z6672 u64 64),Z2779,Z2779⟩,Z3674⟩,⟨⟨(R u83 Z1186 83),(R Z5426 u112 112),(R u83 Z1186 83),(R u83 Z1186 83)⟩,⟨(R Z2157 u44 44),(R Z5757 u56 56),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2983,Z7003,Z2983,Z2983⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4276,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u93 Z1293 93),(R Z5455 u96 96),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2238,(R (R Z5789 u103 103) u106 106),Z2238,Z2238⟩,⟨Z3023,Z7091,Z3023,Z3023⟩⟩,⟨⟨(R Z244 u77 77),(R Z4488 u106 106),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R (R Z5538 u56 56) u96 96),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u49 Z2499 49),(R Z5869 u56 56),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R Z3181 u64 64),Z7523,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),(R Z4644 u103 103),(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨(R Z1812 u103 103),Z5623,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2664,(R Z6500 u28 28),Z2664,Z2664⟩,⟨Z3467,Z7761,Z3467,Z3467⟩⟩,⟨⟨(R u24 Z1002 24),(R (R Z5369 u56 56) u96 96),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1969,Z5705,Z1969,Z1969⟩,⟨Z2828,(R (R Z6832 u28 28) u44 44),Z2828,Z2828⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4332,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1348,Z5478,Z1348,Z1348⟩,⟨(R u45 (R Z2312 u13 13) 45),(R Z5812 u56 56),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z3044,Z7205,Z3044,Z3044⟩⟩,⟨⟨(R u72 Z289 72),(R (R Z4524 u96 96) u103 103),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u29 Z1555 29),(R Z5564 u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2524 49),(R Z6028 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3235 u64 64),(R Z7545 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u78 (R Z722 u77 77) 78),(R Z4680 u56 56),(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨(R Z1839 u44 44),(R (R Z5643 u56 56) u112 112),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u113 Z2714 113),Z6564,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3572,(R Z7798 u44 44),Z3572,Z3572⟩⟩,⟨⟨(R u93 Z1070 93),Z5389,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2001,(R (R (R Z5727 u96 96) u103 103) u112 112),Z2001,Z2001⟩,⟨Z2883,Z6858,Z2883,Z2883⟩,Z3794⟩⟩,⟨⟨⟨Z88,Z4373,Z88,Z88⟩,⟨(R u83 Z1395 83),Z5497,(R u83 Z1395 83),(R u83 Z1395 83)⟩,⟨(R u45 Z2334 45),(R (R Z5830 u103 103) u112 112),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3084,(R Z7309 u28 28),Z3084,Z3084⟩⟩,⟨⟨(R u72 Z383 72),Z4556,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5582 u56 56),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2557 113),(R Z6128 u28 28),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨(R (R Z3315 u96 96) u112 112),(R Z7697 u28 28),(R (R Z3315 u96 96) u112 112),(R (R Z3315 u96 96) u112 112)⟩⟩,⟨⟨Z908,(R Z4715 u56 56),Z908,Z908⟩,⟨Z1860,(R Z5667 u112 112),Z1860,Z1860⟩,⟨Z2764,Z6620,Z2764,Z2764⟩,⟨Z3635,Z7846,Z3635,Z3635⟩⟩,⟨⟨Z1139,(R Z5410 u112 112),Z1139,Z1139⟩,⟨(R u45 Z2084 45),(R (R (R Z5743 u56 56) u96 96) u112 112),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2952,(R Z6925 u44 44),Z2952,Z2952⟩,Z3850⟩⟩,⟨⟨⟨(R u83 (R u65 Z130 65) 83),Z4413,(R u83 (R u65 Z130 65) 83),(R u83 (R u65 Z130 65) 83)⟩,⟨(R u29 Z1468 29),Z5518,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 (R u15 Z2398 15) 45),(R Z5850 u106 106),(R u45 (R u15 Z2398 15) 45),(R u45 (R u15 Z2398 15) 45)⟩,⟨Z3100,Z7374,Z3100,Z3100⟩⟩,⟨⟨Z459,(R Z4603 u112 112),Z459,Z459⟩,⟨Z1750,(R (R Z5601 u96 96) u106 106),Z1750,Z1750⟩,⟨(R u113 (R u83 Z2614 83) 113),Z6216,(R u113 (R u83 Z2614 83) 113),(R u113 (R u83 Z2614 83) 113)⟩,⟨Z3357,(R Z7725 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u83 Z968 83),Z5334,(R u83 Z968 83),(R u83 Z968 83)⟩,⟨Z1928,(R Z5687 u106 106),Z1928,Z1928⟩,⟨Z2783,(R Z6688 u64 64),Z2783,Z2783⟩,Z3684⟩,⟨⟨(R u83 Z1193 83),Z5434,(R u83 Z1193 83),(R u83 Z1193 83)⟩,⟨(R Z2162 u44 44),(R Z5766 u103 103),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R Z2993 u106 106),(R Z7017 u44 44),(R Z2993 u106 106),(R Z2993 u106 106)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4288 u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1327,(R (R Z5459 u96 96) u112 112),Z1327,Z1327⟩,⟨Z2276,(R Z5795 u103 103),Z2276,Z2276⟩,⟨Z3029,(R Z7125 u28 28),Z3029,Z3029⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),(R Z4496 u112 112),(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨(R u29 Z1504 29),Z5542,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2507 113),Z5968,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3196,Z7528,Z3196,Z3196⟩⟩,⟨⟨(R u12 Z567 12),(R (R Z4655 u106 106) u112 112),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R Z1817 u103 103),(R (R Z5628 u56 56) u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2671,(R Z6516 u28 28),Z2671,Z2671⟩,⟨Z3525,Z7770,Z3525,Z3525⟩⟩,⟨⟨(R u83 Z1019 83),(R Z5375 u106 106),(R u83 Z1019 83),(R u83 Z1019 83)⟩,⟨Z1974,(R (R Z5712 u96 96) u112 112),Z1974,Z1974⟩,⟨(R Z2837 u103 103),Z6839,(R Z2837 u103 103),(R Z2837 u103 103)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4344 u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1354,(R (R Z5483 u103 103) u112 112),Z1354,Z1354⟩,⟨(R u109 Z2316 109),(R (R Z5817 u103 103) u106 106),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3048,(R Z7239 u28 28),Z3048,Z3048⟩⟩,⟨⟨(R u78 Z293 78),(R Z4532 u96 96),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u29 (R u15 Z1565 15) 29),(R (R Z5568 u56 56) u106 106),(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u49 Z2528 49),(R Z6060 u28 28),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3258,(R Z7549 u44 44),Z3258,Z3258⟩⟩,⟨⟨(R (R u15 (R Z748 u13 13) 15) u16 16),Z4692,(R (R u15 (R Z748 u13 13) 15) u16 16),(R (R u15 (R Z748 u13 13) 15) u16 16)⟩,⟨Z1847,(R Z5648 u56 56),Z1847,Z1847⟩,⟨Z2734,Z6572,Z2734,Z2734⟩,⟨Z3589,Z7810,Z3589,Z3589⟩⟩,⟨⟨(R u93 Z1083 93),(R Z5395 u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2032,(R (R Z5731 u96 96) u103 103),Z2032,Z2032⟩,⟨(R Z2891 u88 88),(R Z6866 u44 44),(R Z2891 u88 88),(R Z2891 u88 88)⟩,Z3811⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4384,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u83 Z1403 83),(R Z5501 u112 112),(R u83 Z1403 83),(R u83 Z1403 83)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z5837 u103 103),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3088,(R Z7313 u44 44),Z3088,Z3088⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4568,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5586,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2576 49),Z6148,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3319,(R (R Z7704 u28 28) u64 64),Z3319,Z3319⟩⟩,⟨⟨Z923,(R Z4720 u56 56),Z923,Z923⟩,⟨Z1865,(R Z5675 u112 112),Z1865,Z1865⟩,⟨Z2771,(R Z6636 u44 44),Z2771,Z2771⟩,Z3644⟩,⟨⟨(R Z1144 u88 88),(R Z5414 u56 56),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u109 Z2121 109),(R (R Z5747 u56 56) u96 96),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2962,Z6950,Z2962,Z2962⟩,Z3856⟩⟩,⟨⟨⟨(R u72 Z173 72),(R Z4428 u96 96),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R u29 Z1476 29),Z5523,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R (R Z2457 u16 16) u44 44),(R Z5854 u112 112),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3104,(R Z7387 u64 64),Z3104,Z3104⟩⟩,⟨⟨(R u78 Z502 78),Z4616,(R u78 Z502 78),(R u78 Z502 78)⟩,⟨Z1761,(R Z5605 u96 96),Z1761,Z1761⟩,⟨Z2628,(R Z6252 u28 28),Z2628,Z2628⟩,⟨Z3375,(R Z7734 u44 44),Z3375,Z3375⟩⟩,⟨⟨(R u83 Z972 83),Z5343,(R u83 Z972 83),(R u83 Z972 83)⟩,⟨Z1940,(R Z5691 u106 106),Z1940,Z1940⟩,⟨Z2802,(R Z6708 u64 64),Z2802,Z2802⟩,Z3699⟩,⟨⟨(R u24 Z1206 24),Z5441,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2209,(R (R Z5770 u56 56) u106 106),Z2209,Z2209⟩,⟨(R Z2997 u106 106),Z7039,(R Z2997 u106 106),(R Z2997 u106 106)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4297 u56 56),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1335,(R Z5463 u96 96),Z1335,Z1335⟩,⟨(R (R Z2292 u76 76) u106 106),(R Z5799 u106 106),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z3033,(R Z7145 u44 44),Z3033,Z3033⟩⟩,⟨⟨(R u72 Z276 72),Z4501,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u93 Z1531 93),(R Z5551 u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2512 113),Z6000,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3207,Z7536,Z3207,Z3207⟩⟩,⟨⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R Z4664 u106 106),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44)⟩,⟨Z1822,(R (R Z5634 u56 56) u106 106),Z1822,Z1822⟩,⟨Z2675,(R (R Z6532 u28 28) u64 64),Z2675,Z2675⟩,⟨Z3550,(R Z7779 u44 44),Z3550,Z3550⟩⟩,⟨⟨Z1029,Z5379,Z1029,Z1029⟩,⟨Z1984,(R Z5719 u96 96),Z1984,Z1984⟩,⟨Z2868,Z6843,Z2868,Z2868⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4352 u112 112),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1358,(R Z5488 u106 106),Z1358,Z1358⟩,⟨(R u109 Z2322 109),(R (R Z5822 u103 103) u106 106),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3054,(R Z7245 u28 28),Z3054,Z3054⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z4539 u56 56) u96 96),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u29 (R u15 Z1569 15) 29),(R Z5573 u56 56),(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u113 Z2549 113),(R Z6076 u44 44),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3263,Z7555,Z3263,Z3263⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4700 u112 112),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1851,(R (R Z5655 u96 96) u103 103),Z1851,Z1851⟩,⟨Z2751,Z6588,Z2751,Z2751⟩,⟨Z3614,(R (R Z7822 u44 44) u64 64),Z3614,Z3614⟩⟩,⟨⟨(R u24 Z1099 24),(R (R Z5399 u56 56) u106 106),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R (R Z2055 u8 8) u56 56),(R (R Z5735 u96 96) u106 106),(R (R Z2055 u8 8) u56 56),(R (R Z2055 u8 8) u56 56)⟩,⟨(R u49 Z2907 49),Z6871,(R u49 Z2907 49),(R u49 Z2907 49)⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4396 u106 106),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1441,(R Z5510 u96 96),Z1441,Z1441⟩,⟨(R u45 Z2384 45),(R Z5842 u106 106),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3092,(R Z7345 u28 28),Z3092,Z3092⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z4584,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨Z1723,(R Z5590 u103 103),Z1723,Z1723⟩,⟨(R u49 Z2587 49),Z6164,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3326,(R (R Z7711 u28 28) u64 64),Z3326,Z3326⟩⟩,⟨⟨Z928,Z4732,Z928,Z928⟩,⟨Z1869,Z5679,Z1869,Z1869⟩,⟨Z2775,(R (R Z6652 u44 44) u64 64),Z2775,Z2775⟩,Z3654⟩,⟨⟨Z1148,Z5422,Z1148,Z1148⟩,⟨Z2145,(R Z5751 u96 96),Z2145,Z2145⟩,⟨Z2970,(R (R Z6985 u28 28) u44 44),Z2970,Z2970⟩,Z3861⟩⟩,⟨⟨⟨(R u72 Z186 72),(R Z4444 u106 106),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u93 Z1486 93),(R Z5528 u56 56),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),Z5860,(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7513 u28 28),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u15 (R u12 Z517 12) 15),(R (R Z4624 u103 103) u106 106),(R u15 (R u12 Z517 12) 15),(R u15 (R u12 Z517 12) 15)⟩,⟨Z1770,(R Z5612 u112 112),Z1770,Z1770⟩,⟨(R Z2650 u56 56),(R Z6268 u44 44),(R Z2650 u56 56),(R Z2650 u56 56)⟩,⟨Z3432,(R Z7741 u44 44),Z3432,Z3432⟩⟩,⟨⟨(R u83 Z982 83),Z5353,(R u83 Z982 83),(R u83 Z982 83)⟩,⟨Z1946,Z5696,Z1946,Z1946⟩,⟨(R Z2808 u56 56),Z6740,(R Z2808 u56 56),(R Z2808 u56 56)⟩,Z3713⟩,⟨⟨(R (R u24 (R Z1227 u8 8) 24) u56 56),(R Z5446 u103 103),(R (R u24 (R Z1227 u8 8) 24) u56 56),(R (R u24 (R Z1227 u8 8) 24) u56 56)⟩,⟨Z2219,(R (R Z5779 u56 56) u112 112),Z2219,Z2219⟩,⟨Z3004,(R Z7061 u44 44),Z3004,Z3004⟩,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3950,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u93 Z1286 93),Z5451,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2232,(R Z5785 u56 56),Z2232,Z2232⟩,⟨Z3011,(R Z7088 u44 44),Z3011,Z3011⟩⟩,⟨⟨(R u65 Z227 65),(R Z4471 u96 96),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1493 93),(R (R Z5535 u96 96) u106 106),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2495 49),(R Z5866 u112 112),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3176,(R Z7519 u28 28),Z3176,Z3176⟩⟩,⟨⟨Z554,(R (R Z4636 u56 56) u103 103),Z554,Z554⟩,⟨Z1799,(R Z5620 u112 112),Z1799,Z1799⟩,⟨Z2659,Z6364,Z2659,Z2659⟩,⟨Z3463,(R Z7749 u44 44),Z3463,Z3463⟩⟩,⟨⟨(R u83 (R Z988 u81 81) 83),(R Z5364 u96 96),(R u83 (R Z988 u81 81) 83),(R u83 (R Z988 u81 81) 83)⟩,⟨Z1962,(R Z5701 u112 112),Z1962,Z1962⟩,⟨Z2818,(R Z6805 u64 64),Z2818,Z2818⟩,Z3724⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4313,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1344,Z5475,Z1344,Z1344⟩,⟨(R u45 Z2299 45),Z5806,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3041,(R Z7171 u64 64),Z3041,Z3041⟩⟩,⟨⟨(R u72 Z286 72),(R Z4516 u96 96),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u93 (R u78 Z1536 78) 93),Z5558,(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u113 (R Z2521 u81 81) 113),Z6016,(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩,⟨Z3229,Z7542,Z3229,Z3229⟩⟩,⟨⟨(R u80 (R u78 Z712 78) 80),(R Z4675 u112 112),(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨Z1831,(R Z5639 u56 56),Z1831,Z1831⟩,⟨Z2680,Z6552,Z2680,Z2680⟩,⟨Z3566,Z7789,Z3566,Z3566⟩⟩,⟨⟨Z1042,(R Z5386 u56 56),Z1042,Z1042⟩,⟨Z1996,(R Z5724 u96 96),Z1996,Z1996⟩,⟨Z2877,(R Z6855 u64 64),Z2877,Z2877⟩,Z3771⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4368,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u83 Z1388 83),(R Z5494 u112 112),(R u83 Z1388 83),(R u83 Z1388 83)⟩,⟨(R u45 Z2330 45),(R Z5827 u103 103),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3080,Z7284,Z3080,Z3080⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R Z4548 u96 96),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z5579 u112 112),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2554 113),Z6096,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨(R Z3311 u112 112),(R (R Z7690 u28 28) u44 44),(R Z3311 u112 112),(R Z3311 u112 112)⟩⟩,⟨⟨Z904,(R Z4709 u56 56),Z904,Z904⟩,⟨Z1856,(R Z5660 u96 96),Z1856,Z1856⟩,⟨(R Z2757 u56 56),Z6608,(R Z2757 u56 56),(R Z2757 u56 56)⟩,⟨Z3620,(R (R Z7832 u44 44) u64 64),Z3620,Z3620⟩⟩,⟨⟨Z1128,Z5406,Z1128,Z1128⟩,⟨(R u72 Z2075 72),(R Z5740 u96 96),(R u72 Z2075 72),(R u72 Z2075 72)⟩,⟨Z2942,Z6914,Z2942,Z2942⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4405 u56 56),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1462 u76 76) u96 96),Z5515,(R (R Z1462 u76 76) u96 96),(R (R Z1462 u76 76) u96 96)⟩,⟨(R u45 (R u15 Z2395 15) 45),(R (R Z5847 u56 56) u106 106),(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩,⟨Z3097,(R (R Z7352 u28 28) u64 64),Z3097,Z3097⟩⟩,⟨⟨(R u65 Z441 65),(R Z4596 u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1735,Z5596,Z1735,Z1735⟩,⟨(R u113 (R u83 Z2605 83) 113),Z6204,(R u113 (R u83 Z2605 83) 113),(R u113 (R u83 Z2605 83) 113)⟩,⟨Z3351,(R (R (R Z7717 u28 28) u44 44) u64 64),Z3351,Z3351⟩⟩,⟨⟨(R Z933 u81 81),(R Z5322 u112 112),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u109 Z1906 109),(R Z5684 u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2780,Z6676,Z2780,Z2780⟩,Z3675⟩,⟨⟨(R u83 Z1187 83),Z5429,(R u83 Z1187 83),(R u83 Z1187 83)⟩,⟨(R Z2158 u44 44),Z5760,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2985,(R Z7009 u44 44),Z2985,Z2985⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4280,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 Z1299 93),(R (R Z5456 u96 96) u103 103),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2239,(R (R Z5791 u103 103) u112 112),Z2239,Z2239⟩,⟨Z3025,Z7092,Z3025,Z3025⟩⟩,⟨⟨Z247,Z4492,Z247,Z247⟩,⟨Z1500,(R Z5539 u96 96),Z1500,Z1500⟩,⟨(R u49 Z2501 49),Z5956,(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨(R Z3182 u64 64),(R Z7524 u44 44),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),(R Z4648 u103 103),(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨(R Z1813 u103 103),Z5624,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2665,(R Z6504 u28 28),Z2665,Z2665⟩,⟨Z3489,(R Z7762 u64 64),Z3489,Z3489⟩⟩,⟨⟨(R u24 Z1008 24),(R Z5371 u96 96),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1971,Z5707,Z1971,Z1971⟩,⟨Z2831,(R Z6833 u28 28),Z2831,Z2831⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4336,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1349,Z5479,Z1349,Z1349⟩,⟨(R u109 Z2313 109),(R Z5813 u56 56),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3045,Z7206,Z3045,Z3045⟩⟩,⟨⟨(R u78 Z290 78),(R (R Z4527 u96 96) u106 106),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u29 (R u15 Z1556 15) 29),(R Z5565 u103 103),(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u49 Z2525 49),Z6032,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3242,(R Z7546 u44 44),Z3242,Z3242⟩⟩,⟨⟨(R (R u15 (R Z745 u13 13) 15) u16 16),Z4684,(R (R u15 (R Z745 u13 13) 15) u16 16),(R (R u15 (R Z745 u13 13) 15) u16 16)⟩,⟨(R Z1844 u44 44),(R Z5644 u112 112),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u113 Z2719 113),(R Z6567 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3574,(R Z7800 u44 44),Z3574,Z3574⟩⟩,⟨⟨(R u93 Z1076 93),(R (R Z5390 u103 103) u106 106),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2003,(R (R (R Z5728 u56 56) u96 96) u103 103),Z2003,Z2003⟩,⟨(R Z2888 u88 88),Z6860,(R Z2888 u88 88),(R Z2888 u88 88)⟩,Z3795⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4376,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1396,Z5498,Z1396,Z1396⟩,⟨(R u45 Z2335 45),(R (R Z5831 u103 103) u112 112),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3085,Z7310,Z3085,Z3085⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R Z4560 u103 103),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5583 u56 56),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2558 113),Z6132,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨(R (R Z3316 u96 96) u112 112),(R (R Z7698 u28 28) u44 44),(R (R Z3316 u96 96) u112 112),(R (R Z3316 u96 96) u112 112)⟩⟩,⟨⟨Z920,(R Z4716 u56 56),Z920,Z920⟩,⟨Z1861,(R Z5672 u103 103),Z1861,Z1861⟩,⟨Z2768,Z6624,Z2768,Z2768⟩,⟨Z3639,(R Z7847 u64 64),Z3639,Z3639⟩⟩,⟨⟨Z1140,(R Z5411 u112 112),Z1140,Z1140⟩,⟨(R u45 Z2089 45),(R (R Z5744 u96 96) u112 112),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2953,Z6929,Z2953,Z2953⟩,Z3852⟩⟩,⟨⟨⟨Z141,Z4415,Z141,Z141⟩,⟨(R u29 Z1469 29),Z5519,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2420 109),(R Z5851 u106 106),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3101,(R Z7379 u44 44),Z3101,Z3101⟩⟩,⟨⟨(R u12 Z462 12),(R Z4604 u112 112),(R u12 Z462 12),(R u12 Z462 12)⟩,⟨Z1751,(R Z5602 u96 96),Z1751,Z1751⟩,⟨(R u113 Z2615 113),Z6220,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3359,(R Z7727 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u83 Z969 83),(R Z5335 u112 112),(R u83 Z969 83),(R u83 Z969 83)⟩,⟨Z1930,(R (R Z5688 u106 106) u112 112),Z1930,Z1930⟩,⟨Z2785,Z6692,Z2785,Z2785⟩,Z3689⟩,⟨⟨(R Z1198 u88 88),Z5437,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2189,(R Z5767 u103 103),Z2189,Z2189⟩,⟨Z2994,(R (R Z7021 u44 44) u64 64),Z2994,Z2994⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4293 u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1328 u28 28),(R (R Z5460 u56 56) u96 96),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R (R Z2289 u106 106) u112 112),(R Z5796 u106 106),(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨Z3030,(R (R Z7127 u28 28) u64 64),Z3030,Z3030⟩⟩,⟨⟨(R Z270 u8 8),(R Z4497 u56 56),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u29 Z1505 29),(R Z5543 u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2508 113),(R Z5988 u28 28),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3198,Z7531,Z3198,Z3198⟩⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),(R (R Z4656 u106 106) u112 112),(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨Z1818,(R Z5630 u103 103),Z1818,Z1818⟩,⟨Z2672,(R Z6520 u28 28),Z2672,Z2672⟩,⟨Z3540,(R Z7775 u64 64),Z3540,Z3540⟩⟩,⟨⟨(R u83 Z1023 83),Z5376,(R u83 Z1023 83),(R u83 Z1023 83)⟩,⟨Z1975,(R (R Z5713 u56 56) u96 96),Z1975,Z1975⟩,⟨(R Z2838 u103 103),Z6840,(R Z2838 u103 103),(R Z2838 u103 103)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4345,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1355,(R (R Z5484 u56 56) u103 103),Z1355,Z1355⟩,⟨(R u109 Z2318 109),(R (R (R Z5818 u103 103) u106 106) u112 112),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3049,(R Z7240 u28 28),Z3049,Z3049⟩⟩,⟨⟨Z300,(R (R Z4535 u96 96) u112 112),Z300,Z300⟩,⟨(R u29 Z1566 29),(R Z5570 u106 106),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2530 49),Z6064,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3259,(R Z7550 u44 44),Z3259,Z3259⟩⟩,⟨⟨(R u15 (R Z750 u13 13) 15),(R (R Z4695 u56 56) u112 112),(R u15 (R Z750 u13 13) 15),(R u15 (R Z750 u13 13) 15)⟩,⟨Z1848,Z5652,Z1848,Z1848⟩,⟨Z2742,(R Z6576 u44 44),Z2742,Z2742⟩,⟨Z3591,(R Z7811 u64 64),Z3591,Z3591⟩⟩,⟨⟨(R Z1091 u81 81),(R Z5396 u103 103),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z2035,(R (R Z5732 u96 96) u106 106),Z2035,Z2035⟩,⟨(R Z2892 u88 88),(R Z6867 u44 44),(R Z2892 u88 88),(R Z2892 u88 88)⟩,Z3813⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4385,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u83 Z1404 83),(R Z5502 u112 112),(R u83 Z1404 83),(R u83 Z1404 83)⟩,⟨(R u109 (R u78 Z2365 78) 109),(R (R Z5838 u106 106) u112 112),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨Z3089,Z7314,Z3089,Z3089⟩⟩,⟨⟨(R u72 Z392 72),(R Z4572 u112 112),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5587 u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2577 49),Z6152,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3320,(R (R Z7705 u28 28) u44 44),Z3320,Z3320⟩⟩,⟨⟨Z924,Z4724,Z924,Z924⟩,⟨Z1866,(R Z5676 u56 56),Z1866,Z1866⟩,⟨Z2772,(R Z6640 u44 44),Z2772,Z2772⟩,Z3645⟩,⟨⟨(R Z1145 u88 88),Z5418,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 Z2122 109),(R (R Z5748 u56 56) u96 96),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2963,Z6951,Z2963,Z2963⟩,Z3857⟩⟩,⟨⟨⟨(R u72 Z174 72),Z4432,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R Z5525 u106 106),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R Z5855 u112 112),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨Z3105,Z7389,Z3105,Z3105⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4619,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R Z1762 u106 106),(R Z5606 u96 96),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2642,Z6256,Z2642,Z2642⟩,⟨Z3382,Z7735,Z3382,Z3382⟩⟩,⟨⟨(R u83 Z979 83),(R Z5347 u112 112),(R u83 Z979 83),(R u83 Z979 83)⟩,⟨Z1941,(R Z5692 u106 106),Z1941,Z1941⟩,⟨Z2804,(R Z6712 u64 64),Z2804,Z2804⟩,Z3708⟩,⟨⟨(R u24 Z1212 24),Z5442,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R Z2211 u44 44),(R Z5772 u106 106),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R Z2998 u106 106),(R Z7042 u28 28),(R Z2998 u106 106),(R Z2998 u106 106)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4300 u56 56),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1336,Z5464,Z1336,Z1336⟩,⟨(R (R Z2293 u76 76) u112 112),(R Z5800 u106 106),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z3034,(R Z7154 u44 44),Z3034,Z3034⟩⟩,⟨⟨(R u72 Z277 72),Z4505,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u93 (R u78 Z1532 78) 93),(R Z5552 u106 106),(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u113 Z2513 113),(R Z6003 u44 44),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3208,(R Z7538 u64 64),Z3208,Z3208⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),(R Z4667 u106 106),(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨Z1824,(R Z5635 u106 106),Z1824,Z1824⟩,⟨Z2676,Z6536,Z2676,Z2676⟩,⟨Z3555,(R (R Z7781 u44 44) u64 64),Z3555,Z3555⟩⟩,⟨⟨Z1030,Z5380,Z1030,Z1030⟩,⟨Z1987,(R (R Z5720 u96 96) u112 112),Z1987,Z1987⟩,⟨Z2869,(R Z6847 u64 64),Z2869,Z2869⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4353 u56 56),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1359,(R (R Z5489 u106 106) u112 112),Z1359,Z1359⟩,⟨(R u109 Z2323 109),(R (R Z5823 u103 103) u112 112),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R (R Z3075 u28 28) u44 44) u64 64),Z7257,(R (R (R Z3075 u28 28) u44 44) u64 64),(R (R (R Z3075 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4540 u56 56) u96 96),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u93 Z1590 93),Z5575,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2550 113),Z6080,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3291,(R Z7556 u64 64),Z3291,Z3291⟩⟩,⟨⟨Z883,(R Z4703 u112 112),Z883,Z883⟩,⟨Z1852,(R (R Z5656 u96 96) u106 106),Z1852,Z1852⟩,⟨Z2753,Z6592,Z2753,Z2753⟩,⟨Z3615,(R Z7825 u44 44),Z3615,Z3615⟩⟩,⟨⟨(R u24 Z1107 24),(R Z5400 u106 106),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R (R Z2056 u8 8) u56 56),(R (R Z5736 u96 96) u106 106),(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨(R u113 Z2921 113),(R Z6873 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3822⟩⟩,⟨⟨⟨(R u83 (R u65 Z117 65) 83),Z4400,(R u83 (R u65 Z117 65) 83),(R u83 (R u65 Z117 65) 83)⟩,⟨Z1443,Z5511,Z1443,Z1443⟩,⟨(R u45 Z2385 45),(R (R (R Z5843 u56 56) u106 106) u112 112),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3093,(R (R Z7346 u28 28) u44 44),Z3093,Z3093⟩⟩,⟨⟨(R u1 Z408 1),Z4587,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1729,(R Z5591 u106 106),Z1729,Z1729⟩,⟨(R u49 Z2589 49),(R Z6168 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3331,(R (R Z7712 u28 28) u44 44),Z3331,Z3331⟩⟩,⟨⟨Z929,Z5317,Z929,Z929⟩,⟨Z1870,(R (R Z5680 u103 103) u106 106),Z1870,Z1870⟩,⟨Z2776,Z6656,Z2776,Z2776⟩,Z3656⟩,⟨⟨(R u24 Z1151 24),(R Z5423 u103 103),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z2146,(R Z5752 u96 96),Z2146,Z2146⟩,⟨Z2973,(R Z6987 u28 28),Z2973,Z2973⟩,Z3864⟩⟩,⟨⟨⟨(R Z191 u76 76),(R Z4451 u112 112),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u93 Z1488 93),Z5530,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2490 49),Z5862,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7514 u28 28),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),(R Z4627 u103 103),(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨Z1786,(R Z5613 u56 56),Z1786,Z1786⟩,⟨(R Z2651 u56 56),Z6272,(R Z2651 u56 56),(R Z2651 u56 56)⟩,⟨Z3434,Z7742,Z3434,Z3434⟩⟩,⟨⟨(R u83 (R Z983 u81 81) 83),(R Z5356 u106 106),(R u83 (R Z983 u81 81) 83),(R u83 (R Z983 u81 81) 83)⟩,⟨Z1948,Z5697,Z1948,Z1948⟩,⟨(R Z2809 u56 56),Z6742,(R Z2809 u56 56),(R Z2809 u56 56)⟩,Z3715⟩,⟨⟨Z1254,(R Z5447 u106 106),Z1254,Z1254⟩,⟨Z2220,(R Z5780 u112 112),Z2220,Z2220⟩,⟨Z3005,(R Z7084 u28 28),Z3005,Z3005⟩,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3958 u56 56),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u93 Z1287 93),Z5452,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2236,Z5786,Z2236,Z2236⟩,⟨Z3018,Z7089,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z232 65),(R Z4472 u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1495 93),(R Z5536 u96 96),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2496 49),(R Z5867 u112 112),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R Z3179 u64 64),(R (R Z7521 u28 28) u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z558,(R Z4640 u103 103),Z558,Z558⟩,⟨Z1800,(R Z5621 u56 56),Z1800,Z1800⟩,⟨Z2660,Z6372,Z2660,Z2660⟩,⟨Z3464,(R (R Z7753 u44 44) u64 64),Z3464,Z3464⟩⟩,⟨⟨Z989,(R (R Z5365 u96 96) u103 103),Z989,Z989⟩,⟨Z1963,(R Z5703 u56 56),Z1963,Z1963⟩,⟨Z2820,(R Z6829 u28 28),Z2820,Z2820⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4321,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1346,(R Z5476 u112 112),Z1346,Z1346⟩,⟨(R u45 Z2302 45),(R Z5808 u112 112),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3042,Z7180,Z3042,Z3042⟩⟩,⟨⟨(R u78 (R u72 Z287 72) 78),(R Z4520 u96 96),(R u78 (R u72 Z287 72) 78),(R u78 (R u72 Z287 72) 78)⟩,⟨Z1553,(R (R Z5561 u103 103) u112 112),Z1553,Z1553⟩,⟨Z2522,Z6020,Z2522,Z2522⟩,⟨(R Z3232 u64 64),Z7543,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u80 (R u78 Z713 78) 80),(R Z4676 u112 112),(R u80 (R u78 Z713 78) 80),(R u80 (R u78 Z713 78) 80)⟩,⟨Z1834,Z5641,Z1834,Z1834⟩,⟨(R u49 Z2682 49),Z6556,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3569,(R Z7795 u64 64),Z3569,Z3569⟩⟩,⟨⟨(R u29 Z1044 29),Z5387,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1998,(R (R (R Z5725 u96 96) u103 103) u106 106),Z1998,Z1998⟩,⟨Z2878,(R Z6856 u44 44),Z2878,Z2878⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4369,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u83 Z1391 83),(R Z5495 u56 56),(R u83 Z1391 83),(R u83 Z1391 83)⟩,⟨(R u45 Z2331 45),(R (R (R Z5828 u56 56) u103 103) u112 112),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3081,Z7285,Z3081,Z3081⟩⟩,⟨⟨(R u72 Z380 72),(R Z4551 u96 96),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1659,(R Z5580 u112 112),Z1659,Z1659⟩,⟨(R u113 Z2555 113),(R Z6100 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨(R (R Z3313 u96 96) u112 112),(R Z7691 u28 28),(R (R Z3313 u96 96) u112 112),(R (R Z3313 u96 96) u112 112)⟩⟩,⟨⟨Z906,(R Z4712 u56 56),Z906,Z906⟩,⟨Z1858,(R Z5661 u96 96),Z1858,Z1858⟩,⟨Z2762,Z6612,Z2762,Z2762⟩,⟨Z3632,Z7835,Z3632,Z3632⟩⟩,⟨⟨Z1131,Z5407,Z1131,Z1131⟩,⟨(R (R Z2077 u103 103) u112 112),(R Z5741 u96 96),(R (R Z2077 u103 103) u112 112),(R (R Z2077 u103 103) u112 112)⟩,⟨Z2946,Z6918,Z2946,Z2946⟩,Z3843⟩⟩,⟨⟨⟨(R u83 (R u65 Z128 65) 83),(R Z4408 u56 56),(R u83 (R u65 Z128 65) 83),(R u83 (R u65 Z128 65) 83)⟩,⟨(R (R Z1464 u76 76) u96 96),(R Z5516 u112 112),(R (R Z1464 u76 76) u96 96),(R (R Z1464 u76 76) u96 96)⟩,⟨(R u45 Z2396 45),(R (R Z5848 u56 56) u106 106),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3098,Z7362,Z3098,Z3098⟩⟩,⟨⟨(R u65 Z446 65),Z4599,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1736,(R Z5599 u96 96),Z1736,Z1736⟩,⟨(R u113 Z2612 113),(R Z6208 u44 44),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3352,(R Z7720 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R Z934 u81 81),(R Z5323 u56 56),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R Z1920 u103 103),(R Z5685 u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2781,Z6680,Z2781,Z2781⟩,Z3677⟩,⟨⟨Z1190,Z5430,Z1190,Z1190⟩,⟨(R Z2159 u44 44),(R (R Z5763 u103 103) u112 112),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2987,Z7011,Z2987,Z2987⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4281 u103 103),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1304 u81 81),(R (R Z5457 u96 96) u106 106),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2240,(R (R Z5792 u56 56) u103 103),Z2240,Z2240⟩,⟨Z3026,Z7093,Z3026,Z3026⟩⟩,⟨⟨Z266,(R Z4493 u112 112),Z266,Z266⟩,⟨(R u29 Z1501 29),(R Z5540 u96 96),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2505 49),Z5960,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3183,Z7525,Z3183,Z3183⟩⟩,⟨⟨(R Z562 u76 76),(R Z4651 u106 106),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1814 u103 103),(R Z5626 u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2666,(R (R Z6508 u28 28) u44 44),Z2666,Z2666⟩,⟨Z3491,(R Z7767 u64 64),Z3491,Z3491⟩⟩,⟨⟨(R u83 Z1017 83),Z5373,(R u83 Z1017 83),(R u83 Z1017 83)⟩,⟨Z1972,(R Z5708 u96 96),Z1972,Z1972⟩,⟨(R Z2834 u103 103),(R Z6836 u28 28),(R Z2834 u103 103),(R Z2834 u103 103)⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4340 u103 103),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1350,Z5480,Z1350,Z1350⟩,⟨(R u109 Z2314 109),Z5814,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3046,Z7207,Z3046,Z3046⟩⟩,⟨⟨(R u78 Z291 78),(R (R Z4528 u96 96) u106 106),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u29 Z1557 29),(R Z5566 u106 106),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2526 49),Z6036,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3245,(R Z7547 u44 44),Z3245,Z3245⟩⟩,⟨⟨(R (R u15 (R Z746 u13 13) 15) u16 16),Z4687,(R (R u15 (R Z746 u13 13) 15) u16 16),(R (R u15 (R Z746 u13 13) 15) u16 16)⟩,⟨Z1845,(R Z5645 u112 112),Z1845,Z1845⟩,⟨(R u113 Z2720 113),(R Z6568 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3575,(R (R Z7802 u44 44) u64 64),Z3575,Z3575⟩⟩,⟨⟨(R u93 Z1077 93),(R (R Z5392 u103 103) u112 112),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2030,(R (R Z5729 u96 96) u103 103),Z2030,Z2030⟩,⟨(R Z2889 u88 88),(R Z6863 u44 44),(R Z2889 u88 88),(R Z2889 u88 88)⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4377 u96 96),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u83 Z1400 83),(R (R Z5499 u56 56) u112 112),(R u83 Z1400 83),(R u83 Z1400 83)⟩,⟨(R u45 Z2337 45),(R (R Z5833 u56 56) u103 103),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3086,Z7311,Z3086,Z3086⟩⟩,⟨⟨(R u72 Z386 72),(R Z4564 u106 106),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5584,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2574,Z6136,Z2574,Z2574⟩,⟨Z3317,(R Z7699 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z921,(R Z4717 u56 56),Z921,Z921⟩,⟨Z1862,(R Z5673 u106 106),Z1862,Z1862⟩,⟨Z2769,(R Z6628 u64 64),Z2769,Z2769⟩,⟨Z3641,(R Z7848 u64 64),Z3641,Z3641⟩⟩,⟨⟨(R Z1142 u88 88),(R Z5412 u56 56),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u45 Z2095 45),(R (R Z5745 u96 96) u112 112),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2958,(R Z6948 u28 28),Z2958,Z2958⟩,Z3854⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4416,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u29 Z1472 29),Z5520,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R (R (R Z2433 u79 79) u103 103) u112 112),(R Z5852 u106 106),(R (R (R Z2433 u79 79) u103 103) u112 112),(R (R (R Z2433 u79 79) u103 103) u112 112)⟩,⟨Z3102,(R Z7380 u44 44),Z3102,Z3102⟩⟩,⟨⟨(R u12 Z475 12),(R Z4608 u56 56),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R Z1759 u106 106),(R (R Z5603 u96 96) u112 112),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 (R u83 Z2616 83) 113),Z6224,(R u113 (R u83 Z2616 83) 113),(R u113 (R u83 Z2616 83) 113)⟩,⟨Z3372,(R (R Z7732 u28 28) u64 64),Z3372,Z3372⟩⟩,⟨⟨(R u83 Z970 83),Z5338,(R u83 Z970 83),(R u83 Z970 83)⟩,⟨Z1936,(R (R Z5689 u56 56) u106 106),Z1936,Z1936⟩,⟨Z2787,Z6696,Z2787,Z2787⟩,Z3690⟩,⟨⟨(R u24 Z1202 24),(R Z5438 u112 112),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2203,(R Z5768 u106 106),Z2203,Z2203⟩,⟨(R Z2995 u106 106),Z7029,(R Z2995 u106 106),(R Z2995 u106 106)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4295 u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1330 u28 28),(R Z5461 u96 96),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R Z5797 u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨Z3031,(R Z7138 u44 44),Z3031,Z3031⟩⟩,⟨⟨(R (R Z273 u8 8) u14 14),(R Z4499 u56 56),(R (R Z273 u8 8) u14 14),(R (R Z273 u8 8) u14 14)⟩,⟨(R u29 Z1507 29),(R Z5546 u112 112),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2509 113),Z5992,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3205,(R Z7532 u44 44),Z3205,Z3205⟩⟩,⟨⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R (R Z4659 u56 56) u106 106),(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44)⟩,⟨Z1819,(R Z5631 u103 103),Z1819,Z1819⟩,⟨Z2673,(R Z6524 u28 28),Z2673,Z2673⟩,⟨Z3546,(R Z7776 u44 44),Z3546,Z3546⟩⟩,⟨⟨(R u83 Z1024 83),(R Z5377 u112 112),(R u83 Z1024 83),(R u83 Z1024 83)⟩,⟨Z1976,(R (R Z5717 u96 96) u103 103),Z1976,Z1976⟩,⟨(R Z2839 u103 103),(R Z6841 u44 44),(R Z2839 u103 103),(R Z2839 u103 103)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4348,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1356,(R Z5486 u103 103),Z1356,Z1356⟩,⟨(R u109 Z2319 109),(R (R (R Z5819 u56 56) u103 103) u106 106),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3050,(R (R Z7241 u28 28) u44 44),Z3050,Z3050⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z4536 u96 96) u112 112),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u29 (R u15 Z1567 15) 29),(R Z5571 u106 106),(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u49 Z2531 49),Z6068,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3260,(R (R Z7551 u44 44) u64 64),Z3260,Z3260⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4696 u56 56) u112 112),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1849,(R Z5653 u96 96),Z1849,Z1849⟩,⟨Z2743,Z6580,Z2743,Z2743⟩,⟨Z3595,(R Z7814 u64 64),Z3595,Z3595⟩⟩,⟨⟨Z1095,(R Z5397 u106 106),Z1095,Z1095⟩,⟨Z2041,(R (R (R Z5733 u96 96) u106 106) u112 112),Z2041,Z2041⟩,⟨(R u49 Z2895 49),(R (R Z6868 u44 44) u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z3816⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4392 u103 103),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u83 Z1406 83),(R Z5504 u56 56),(R u83 Z1406 83),(R u83 Z1406 83)⟩,⟨Z2382,(R (R Z5839 u56 56) u106 106),Z2382,Z2382⟩,⟨Z3090,(R Z7343 u28 28),Z3090,Z3090⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),(R Z4573 u56 56),(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5588,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2578 49),Z6156,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3321,(R Z7706 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z926,Z4728,Z926,Z926⟩,⟨Z1867,Z5677,Z1867,Z1867⟩,⟨Z2773,(R Z6644 u44 44),Z2773,Z2773⟩,Z3649⟩,⟨⟨Z1146,Z5419,Z1146,Z1146⟩,⟨(R u109 Z2128 109),(R (R Z5749 u56 56) u96 96),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2965,(R Z6952 u44 44),Z2965,Z2965⟩,Z3858⟩⟩,⟨⟨⟨(R u72 Z179 72),Z4436,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R u93 Z1484 93),Z5526,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z5858 u56 56),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7390,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z512,Z4620,Z512,Z512⟩,⟨(R Z1763 u106 106),(R Z5607 u96 96),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2648,Z6260,Z2648,Z2648⟩,⟨Z3384,Z7736,Z3384,Z3384⟩⟩,⟨⟨(R u83 Z980 83),(R Z5348 u56 56),(R u83 Z980 83),(R u83 Z980 83)⟩,⟨Z1943,(R Z5693 u112 112),Z1943,Z1943⟩,⟨Z2805,Z6726,Z2805,Z2805⟩,Z3710⟩,⟨⟨(R (R u24 (R Z1224 u8 8) 24) u56 56),(R Z5443 u96 96),(R (R u24 (R Z1224 u8 8) 24) u56 56),(R (R u24 (R Z1224 u8 8) 24) u56 56)⟩,⟨(R Z2212 u44 44),(R Z5774 u112 112),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2999,Z7054,Z2999,Z2999⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4304,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1337,(R Z5465 u103 103),Z1337,Z1337⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),(R Z5801 u106 106),(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,⟨Z3035,(R Z7155 u44 44),Z3035,Z3035⟩⟩,⟨⟨(R u78 Z282 78),Z4508,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R u93 Z1533 93),(R Z5554 u112 112),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2515 113),(R Z6004 u44 44),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3209,(R Z7539 u44 44),Z3209,Z3209⟩⟩,⟨⟨(R u80 (R u78 Z709 78) 80),(R Z4668 u106 106),(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨Z1825,(R Z5636 u106 106),Z1825,Z1825⟩,⟨Z2677,Z6540,Z2677,Z2677⟩,⟨Z3559,Z7782,Z3559,Z3559⟩⟩,⟨⟨Z1031,Z5381,Z1031,Z1031⟩,⟨Z1989,(R (R Z5721 u56 56) u96 96),Z1989,Z1989⟩,⟨Z2871,Z6848,Z2871,Z2871⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4356 u56 56),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1360,(R (R Z5490 u56 56) u106 106),Z1360,Z1360⟩,⟨(R u109 Z2325 109),(R (R Z5824 u56 56) u103 103),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R (R Z3077 u28 28) u44 44) u64 64),Z7269,(R (R (R Z3077 u28 28) u44 44) u64 64),(R (R (R Z3077 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R Z323 u8 8),(R Z4544 u96 96),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u93 Z1592 93),Z5576,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2551 113),Z6084,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3292,Z7559,Z3292,Z3292⟩⟩,⟨⟨Z894,(R Z4704 u112 112),Z894,Z894⟩,⟨Z1853,(R Z5657 u96 96),Z1853,Z1853⟩,⟨Z2754,Z6596,Z2754,Z2754⟩,⟨Z3616,(R (R Z7826 u44 44) u64 64),Z3616,Z3616⟩⟩,⟨⟨(R u24 Z1108 24),(R Z5401 u106 106),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z2068,(R (R Z5737 u96 96) u106 106),Z2068,Z2068⟩,⟨(R u113 Z2928 113),Z6875,(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4401 u112 112),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1448,Z5512,Z1448,Z1448⟩,⟨(R u45 (R u15 Z2386 15) 45),(R (R Z5844 u106 106) u112 112),(R u45 (R u15 Z2386 15) 45),(R u45 (R u15 Z2386 15) 45)⟩,⟨Z3094,(R Z7347 u28 28),Z3094,Z3094⟩⟩,⟨⟨(R u1 Z421 1),Z4588,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1730,Z5592,Z1730,Z1730⟩,⟨(R u113 Z2602 113),(R Z6192 u28 28),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3333,(R (R Z7713 u28 28) u44 44),Z3333,Z3333⟩⟩,⟨⟨(R Z930 u81 81),Z5318,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1871,(R Z5681 u103 103),Z1871,Z1871⟩,⟨Z2777,Z6660,Z2777,Z2777⟩,Z3671⟩,⟨⟨(R u24 Z1158 24),(R Z5424 u106 106),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2153,(R Z5753 u103 103),Z2153,Z2153⟩,⟨Z2976,(R (R Z6991 u28 28) u64 64),Z2976,Z2976⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4452 u112 112),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1489 93),Z5531,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2491 49),(R (R Z5863 u56 56) u112 112),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7515 u28 28) u44 44),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),(R Z4628 u103 103),(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨Z1787,(R Z5617 u103 103),Z1787,Z1787⟩,⟨Z2652,Z6276,Z2652,Z2652⟩,⟨Z3437,Z7743,Z3437,Z3437⟩⟩,⟨⟨(R u83 (R Z984 u81 81) 83),(R Z5358 u112 112),(R u83 (R Z984 u81 81) 83),(R u83 (R Z984 u81 81) 83)⟩,⟨Z1951,(R (R Z5698 u56 56) u112 112),Z1951,Z1951⟩,⟨(R Z2810 u56 56),(R Z6768 u28 28),(R Z2810 u56 56),(R Z2810 u56 56)⟩,Z3716⟩,⟨⟨(R u29 Z1255 29),Z5448,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2222,(R Z5781 u112 112),Z2222,Z2222⟩,⟨Z3006,Z7085,Z3006,Z3006⟩,Z3910⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30018 ok30018)
