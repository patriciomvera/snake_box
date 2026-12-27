import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s40583 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473729) (lf 140750643200068) (lf 57349)) (node (lf 1044936279962468516) (lf 117653516083264) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 128106595131529) (lf 7379481350381815316524) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906726059) (lf 17181925592) (lf 15906726059) (lf 15906726059))) (node (node (lf 40134926016521) (lf 3359091) (lf 40134926016521) (lf 40134926016521)) (node (lf 12282405043) (lf 1144037459110920259) (lf 12282405043) (lf 12282405043)) (node (lf 5839151123) (lf 8855446057362144362542) (lf 5839151123) (lf 5839151123)) (node (lf 1657386792527921232) (lf 9076734907762302648328) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 3422724115) (lf 138546786885648) (lf 3422724115) (lf 3422724115)) (node (lf 9076653868811560468630) (lf 1080963973643681808) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778267) (lf 1135024762163740736) (lf 778267) (lf 778267)) (node (lf 9372058511608756486326) (lf 1044953870336065550) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1368227) (lf 963864889196724268) (lf 1368227) (lf 1368227)) (node (lf 175926223028284) (lf 8855256896282189807644) (lf 175926223028284) (lf 175926223028284)) (node (lf 7047258181) (lf 138003206012948) (lf 7047258181) (lf 7047258181)) (node (lf 3383707) (lf 12349390886) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1597587) (lf 3490121) (lf 1108013064030961768) (lf 1597587)) (node (lf 8633859947400709554314) (lf 139646432993344) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535388921925) (lf 94563100786732) (lf 44535388921925) (lf 44535388921925)) (node (lf 110016382146554406048989228) (lf 9076428662987640897544) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 13624270987) (lf 3416479) (lf 13624270987) (lf 13624270987)) (node (lf 101716973740197) (lf 963856087935844368) (lf 101716973740197) (lf 101716973740197)) (node (lf 16443449541) (lf 900818886621462580) (lf 16443449541) (lf 16443449541)) (node (lf 1153054011597586640) (lf 7231790286609372577804) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 99516339626117) (lf 89620667170844) (lf 99516339626117) (lf 99516339626117)) (node (lf 417835) (lf 117653516156944) (lf 417835) (lf 417835)) (node (lf 8389369933) (lf 8855446071655795523656) (lf 8389369933) (lf 8389369933)) (node (lf 14020088513050675347516) (lf 1153030366190682132) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 125906229469349) (lf 95662612439086) (lf 125906229469349) (lf 125906229469349)) (node (lf 11953940559313576148996) (lf 1008892084881031196) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15369543845) (lf 2056376) (lf 15369543845) (lf 15369543845)) (node (lf 3293461) (lf 13960151120) (lf 3293461) (lf 3293461)))) (node (node (node (lf 10000375941) (lf 3359067) (lf 140751985475652) (lf 10000375941)) (node (lf 846771849111306380) (lf 117660831105100) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 16040730823) (lf 8855446056262632734764) (lf 16040730823) (lf 16040730823)) (node (lf 62129856929839) (lf 1153011673687425032) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 42333143932933) (lf 92369915805712) (lf 42333143932933) (lf 42333143932933)) (node (lf 9002857885867424759956) (lf 819749693805658128) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12618104422856248672326) (lf 1080963973643763766) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 13724936101522781798452) (lf 936849886958714892) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 14429642887) (lf 1080949679992627228) (lf 14429642887) (lf 14429642887)) (node (lf 4362575917) (lf 756690503600504860) (lf 4362575917) (lf 4362575917)) (node (lf 1585320401457348688) (lf 9371954913417183887446) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 141304358953199) (lf 118759605059606) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 88859811120682653817520134) (lf 963869287243235380) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15503909063) (lf 6715398561528040243240) (lf 15503909063) (lf 15503909063)) (node (lf 15638257831) (lf 138002669437008) (lf 15638257831) (lf 15638257831)) (node (lf 3326245) (lf 127556637229126) (lf 3326245) (lf 3326245)))) (node (node (node (lf 9597689991) (lf 3342691) (lf 1071975472529522768) (lf 9597689991)) (node (lf 96218744414351) (lf 1008923970718318627) (lf 96218744414351) (lf 96218744414351)) (node (lf 62128917192781) (lf 1008901980485582894) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175194287) (lf 1044936277747367944) (lf 16175194287) (lf 16175194287))) (node (node (lf 11745222795) (lf 109955995164688) (lf 11745222795) (lf 11745222795)) (node (lf 105015777091751) (lf 1080959575597105168) (lf 105015777091751) (lf 105015777091751)) (node (lf 1108004270019068054) (lf 9298167919530025418806) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 7986667575) (lf 1071975467966119948) (lf 7986667575) (lf 7986667575))) (node (node (lf 10537312397) (lf 1008913530189774888) (lf 10537312397) (lf 10537312397)) (node (lf 1564735) (lf 783712101364776988) (lf 1564735) (lf 1564735)) (node (lf 1990885) (lf 666609718919331852) (lf 1990885) (lf 1990885)) (node (lf 141304157569248) (lf 107763145932836) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 22542605918217) (lf 100060658950198) (lf 22542605918217) (lf 22542605918217)) (node (lf 12101532530700077006856) (lf 1134999473396121640) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 132506789404873) (lf 1130517868967493702) (lf 132506789404873) (lf 132506789404873)) (node (lf 3391797) (lf 130857453863016) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1138821) (lf 3178821) (lf 140750777417798) (lf 1138821)) (node (lf 1044936279962452104) (lf 123151745310784) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 128107668906121) (lf 810742496027377708) (lf 128107668906121) (lf 128107668906121)) (node (lf 9224444023324234301610) (lf 1130538761970434152) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 110512261111941) (lf 3309941) (lf 110512261111941) (lf 110512261111941)) (node (lf 16308953267) (lf 1144046257687216240) (lf 16308953267) (lf 16308953267)) (node (lf 1728659) (lf 819754092523339828) (lf 1728659) (lf 1728659)) (node (lf 141303419363561) (lf 1071975467697684488) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 12013723795) (lf 139646432993296) (lf 12013723795) (lf 12013723795)) (node (lf 101717040857256) (lf 5100797968) (lf 101717040857256) (lf 101717040857256)) (node (lf 104576584825608356753915930) (lf 1144037459110920256) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 25233899624) (lf 107762072190996) (lf 25233899624) (lf 25233899624))) (node (node (lf 29140078370853) (lf 1008913530458210348) (lf 29140078370853) (lf 29140078370853)) (node (lf 565315) (lf 963856087936139292) (lf 565315) (lf 565315)) (node (lf 7852564549) (lf 16845668388) (lf 7852564549) (lf 7852564549)) (node (lf 3326217) (lf 134151559610406) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2483101701) (lf 3457357) (lf 140753864425588) (lf 2483101701)) (node (lf 59926403915789) (lf 963880284506996808) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535388872717) (lf 1135001672419377196) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104396091621) (lf 972855593964519432) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 15944059559947) (lf 3539325) (lf 15944059559947) (lf 15944059559947)) (node (lf 134702322573477) (lf 1144000075715018768) (lf 134702322573477) (lf 134702322573477)) (node (lf 14832672917) (lf 1080962874132234292) (lf 14832672917) (lf 14832672917)) (node (lf 16577896691) (lf 90169349013516) (lf 16577896691) (lf 16577896691))) (node (node (lf 810733704834072708) (lf 900805692213452828) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1548467) (lf 139646433067024) (lf 1548467) (lf 1548467)) (node (lf 16980386013) (lf 1008923970718318668) (lf 16980386013) (lf 16980386013)) (node (lf 141304224719037) (lf 8781587009179482718228) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 125905692565637) (lf 1008901984982138926) (lf 125905692565637) (lf 125905692565637)) (node (lf 125907571875973) (lf 8265105201110486532124) (lf 125907571875973) (lf 125907571875973)) (node (lf 7986815079) (lf 2056408) (lf 7986815079) (lf 7986815079)) (node (lf 3424537) (lf 15973417070) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13221666949) (lf 3375457) (lf 8560226107782356140102) (lf 13221666949)) (node (lf 8707709974640019669132) (lf 123158389325900) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13624729743) (lf 810743594733699118) (lf 13624729743) (lf 13624729743)) (node (lf 69826438324271) (lf 1153012773199069192) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 95118293049477) (lf 95668450738192) (lf 95118293049477) (lf 95118293049477)) (node (lf 1499191) (lf 963864884028997648) (lf 1499191) (lf 1499191)) (node (lf 12618104422856248573974) (lf 7896107283534492270646) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16980549861) (lf 140749837533196) (lf 16980549861) (lf 16980549861))) (node (node (lf 153933104447496) (lf 1144003926019784732) (lf 153933104447496) (lf 153933104447496)) (node (lf 4094074909) (lf 9297915703657241051164) (lf 4094074909) (lf 4094074909)) (node (lf 15101305049) (lf 9372081019704308629600) (lf 15101305049) (lf 15101305049)) (node (lf 1153061709118619838) (lf 972891878788300822) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 127005338443943) (lf 1008905279020490804) (lf 127005338443943) (lf 127005338443943)) (node (lf 1646665) (lf 9297942731852075089960) (lf 1646665) (lf 1646665)) (node (lf 16577781959) (lf 138004682702958) (lf 16577781959) (lf 16577781959)) (node (lf 3260711) (lf 129756331606096) (lf 3260711) (lf 3260711)))) (node (node (node (lf 10134610055) (lf 3359083) (lf 9003056057440805912656) (lf 10134610055)) (node (lf 855780147877691534) (lf 1135024764781297750) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 53331750363153) (lf 8265042160611307880494) (lf 53331750363153) (lf 53331750363153)) (node (lf 17114718439) (lf 972885280778911752) (lf 17114718439) (lf 17114718439))) (node (node (lf 1171591) (lf 5100822544) (lf 1171591) (lf 1171591)) (node (lf 135802102669463) (lf 900818886352863248) (lf 135802102669463) (lf 135802102669463)) (node (lf 14564384969) (lf 963880277192015936) (lf 14564384969) (lf 14564384969)) (node (lf 140204310421719) (lf 9076870017950147264524) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 14832345229) (lf 783720904101576748) (lf 14832345229) (lf 14832345229)) (node (lf 4228309039) (lf 810733699129049116) (lf 4228309039) (lf 4228309039)) (node (lf 1990887) (lf 101164465217548) (lf 1990887) (lf 1990887)) (node (lf 3219847) (lf 127554355527716) (lf 3219847) (lf 3219847))) (node (node (lf 1333122667058085896) (lf 1080963973643788342) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 110514274869385) (lf 8855337967672552390696) (lf 110514274869385) (lf 110514274869385)) (node (lf 132506789388457) (lf 1130537660177088582) (lf 132506789388457) (lf 132506789388457)) (node (lf 3424567) (lf 135255768875116) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1138823) (lf 3342661) (lf 140751448506448) (lf 1138823)) (node (lf 3154468875) (lf 131948912074816) (lf 3154468875) (lf 3154468875)) (node (lf 8560262138234951729288) (lf 9371756731943835041836) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 68726792478797) (lf 1130537662861443182) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 109962438189190) (lf 3424633) (lf 109962438189190) (lf 109962438189190)) (node (lf 64324987412517) (lf 1144052856904466556) (lf 64324987412517) (lf 64324987412517)) (node (lf 14564352197) (lf 9371765743541136310324) (lf 14564352197) (lf 14564352197)) (node (lf 132507057856721) (lf 1153049057083326472) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1946329107) (lf 774704902311346204) (lf 1946329107) (lf 1946329107)) (node (lf 499763) (lf 138546787123216) (lf 499763) (lf 499763)) (node (lf 1728715) (lf 963880277192048712) (lf 1728715) (lf 1728715)) (node (lf 1007731) (lf 127553281785876) (lf 1007731) (lf 1007731))) (node (node (lf 88255274414894044227608610) (lf 1135001675037114412) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1614019) (lf 1144000075715313692) (lf 1614019) (lf 1614019)) (node (lf 16443580645) (lf 1130531060959739942) (lf 16443580645) (lf 16443580645)) (node (lf 3244303) (lf 1107986674543935526) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4630618117) (lf 3211601) (lf 8560181070686570725444) (lf 4630618117)) (node (lf 11068532865973856059404) (lf 1080973869248479299) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 100344237589254090412032012) (lf 963864884029259820) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1135039063399416036) (lf 8559955857719852957704) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 42333143932939) (lf 3441023) (lf 42333143932939) (lf 42333143932939)) (node (lf 134702859493557) (lf 92363272028176) (lf 134702859493557) (lf 134702859493557)) (node (lf 1098999269854691476) (lf 8855446060660679245876) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 16577880243) (lf 972868788372684812) (lf 16577880243) (lf 16577880243))) (node (node (lf 3691175943) (lf 107212853313564) (lf 3691175943) (lf 3691175943)) (node (lf 1564843) (lf 1144031961552699408) (lf 1564843) (lf 1564843)) (node (lf 16980353181) (lf 1080987063388209228) (lf 16980353181) (lf 16980353181)) (node (lf 9445872513899808129212) (lf 90170020102166) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 8412526037914533249156) (lf 1144009971319988270) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12027664485213765386246) (lf 8855446047466539712540) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7449927751) (lf 16375513115) (lf 7449927751) (lf 7449927751)) (node (lf 3440925) (lf 108864805060676) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1006706695) (lf 3490145) (lf 1044953874094161990) (lf 1006706695)) (node (lf 61026049810471) (lf 138546787221539) (lf 61026049810471) (lf 61026049810471)) (node (lf 114362766901390) (lf 9371756733043346669614) (lf 114362766901390) (lf 114362766901390)) (node (lf 140203907735787) (lf 114358336749576) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 94568470126730) (lf 98960543219728) (lf 94568470126730) (lf 94568470126730)) (node (lf 11437260579116744491030) (lf 1144008871808172048) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 119311441649815) (lf 9371846809433940754486) (lf 119311441649815) (lf 119311441649815)) (node (lf 1135041812513980596) (lf 972886380558991372) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 237595) (lf 92369916002344) (lf 237595) (lf 237595)) (node (lf 8389107741) (lf 774704902110019612) (lf 8389107741) (lf 8389107741)) (node (lf 15101272273) (lf 1130512367248523272) (lf 15101272273) (lf 15101272273)) (node (lf 141304359002337) (lf 140751985098774) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 127005875364007) (lf 1135006070465912884) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729796874311) (lf 819747495453573160) (lf 57729796874311) (lf 57729796874311)) (node (lf 1908841) (lf 1130512371275055172) (lf 1908841) (lf 1908841)) (node (lf 3375405) (lf 17181573200) (lf 3375405) (lf 3375405)))) (node (node (node (lf 13355901063) (lf 3285391) (lf 1099005866923688040) (lf 13355901063)) (node (lf 1071961176664227982) (lf 1080987063388209219) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12396716473473078722576) (lf 963865983540887598) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 9372026984762366017710) (lf 972886380290555912) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 44531361898505) (lf 117653516083216) (lf 44531361898505) (lf 44531361898505)) (node (lf 105015642742935) (lf 1080962874132037648) (lf 105015642742935) (lf 105015642742935)) (node (lf 778333) (lf 1144024264971190336) (lf 778333) (lf 778333)) (node (lf 140204310323383) (lf 14496677902) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1564815) (lf 819749694678155308) (lf 1564815) (lf 1564815)) (node (lf 1564855) (lf 8264952078723155656732) (lf 1564855) (lf 1564855)) (node (lf 1925315) (lf 1130517865075179532) (lf 1925315) (lf 1925315)) (node (lf 3318163) (lf 135250937036836) (lf 3318163) (lf 3318163))) (node (node (lf 101716168335497) (lf 1144014369366499382) (lf 101716168335497) (lf 101716168335497)) (node (lf 128107668906183) (lf 1134999473396219944) (lf 128107668906183) (lf 128107668906183)) (node (lf 1080992019110461608) (lf 1130531063778312272) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3359035) (lf 17181818990) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1204363) (lf 3293511) (lf 134154915610740) (lf 1204363)) (node (lf 15772000427) (lf 138546787147840) (lf 15772000427) (lf 15772000427)) (node (lf 7181279307) (lf 7896026213243641315372) (lf 7181279307) (lf 7181279307)) (node (lf 68727060930605) (lf 76974940848136) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 9597722763) (lf 3187075) (lf 9597722763) (lf 9597722763)) (node (lf 11363464594523139899412) (lf 810733698323546128) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 14161584277) (lf 1008905279020466228) (lf 14161584277) (lf 14161584277)) (node (lf 1153054011731837160) (lf 828740406157099020) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10182836931262867980292) (lf 810737553593761820) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 516147) (lf 1008916274136809488) (lf 516147) (lf 516147)) (node (lf 1810525) (lf 1144024264971223112) (lf 1810525) (lf 1810525)) (node (lf 2056435) (lf 118759605043220) (lf 2056435) (lf 2056435))) (node (node (lf 99517413531813) (lf 95668450885678) (lf 99517413531813) (lf 99517413531813)) (node (lf 1613893) (lf 8855337961075482624028) (lf 1613893) (lf 1613893)) (node (lf 15906676933) (lf 1130538757541249062) (lf 15906676933) (lf 15906676933)) (node (lf 3522833) (lf 140751985229862) (lf 3522833) (lf 3522833)))) (node (node (node (lf 9463472261) (lf 3408215) (lf 1153035866970128452) (lf 9463472261)) (node (lf 130303739125901) (lf 1144024264971190339) (lf 130303739125901) (lf 130303739125901)) (node (lf 100344827939109294114897932) (lf 1144008871808434220) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1135037413930598572) (lf 9076473698983914684424) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 24740957921293) (lf 13086851107) (lf 24740957921293) (lf 24740957921293)) (node (lf 103915996881045) (lf 1008898681950502928) (lf 103915996881045) (lf 103915996881045)) (node (lf 1761367) (lf 900819985864589366) (lf 1761367) (lf 1761367)) (node (lf 7852679221) (lf 127552744914956) (lf 7852679221) (lf 7852679221))) (node (node (lf 12282159251) (lf 1008895937198424092) (lf 12282159251) (lf 12282159251)) (node (lf 2056363) (lf 1135039055815114768) (lf 2056363) (lf 2056363)) (node (lf 1843297) (lf 1144046255204073548) (lf 1843297) (lf 1843297)) (node (lf 14093884496544902529086) (lf 17181098006) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 30239724199943) (lf 107214463828020) (lf 30239724199943) (lf 30239724199943)) (node (lf 15503794375) (lf 9372080982320913285148) (lf 15503794375) (lf 15503794375)) (node (lf 6912794663) (lf 2097275) (lf 6912794663) (lf 6912794663)) (node (lf 3178789) (lf 129755526299716) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2617368583) (lf 3195235) (lf 1153049061244076102) (lf 2617368583)) (node (lf 11142328850567594852390) (lf 139646433067043) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1712209) (lf 9371765740242601426990) (lf 1712209) (lf 1712209)) (node (lf 16175194343) (lf 882806691161735176) (lf 16175194343) (lf 16175194343))) (node (node (lf 25839664226311) (lf 4295254032) (lf 25839664226311) (lf 25839664226311)) (node (lf 11437512784544503480342) (lf 900815587817930768) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 135804116164759) (lf 1135007169977614390) (lf 135804116164759) (lf 135804116164759)) (node (lf 8523800679) (lf 9076734909961325903884) (lf 8523800679) (lf 8523800679))) (node (node (lf 10478020865789331144716) (lf 92369916100648) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12684992669) (lf 8264916049926136627228) (lf 12684992669) (lf 12684992669)) (node (lf 843877) (lf 1130534357481406472) (lf 843877) (lf 843877)) (node (lf 141304291885296) (lf 828753601907441700) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 8486285992611741450374) (lf 100066497396790) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 44535120437257) (lf 92364077531176) (lf 44535120437257) (lf 44535120437257)) (node (lf 7584161833) (lf 1130534361507938372) (lf 7584161833) (lf 7584161833)) (node (lf 3506477) (lf 16376332404) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1140924423) (lf 3457393) (lf 140753864687732) (lf 1140924423)) (node (lf 3557187603) (lf 1135030259721961539) (lf 3557187603) (lf 3557187603)) (node (lf 16175079633) (lf 1144009971320061998) (lf 16175079633) (lf 16175079633)) (node (lf 62129856913489) (lf 1153030365385375752) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1225023080250851340) (lf 123158389325840) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 9076653869361651925158) (lf 900819985864507408) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 761883) (lf 138546787221568) (lf 761883) (lf 761883)) (node (lf 1144050111280365750) (lf 140749837549582) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 303139) (lf 107213926957100) (lf 303139) (lf 303139)) (node (lf 2089151) (lf 819740898383806492) (lf 2089151) (lf 2089151)) (node (lf 8929278100447367282850) (lf 1130531059349127182) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3449251) (lf 972885282657959972) (lf 3449251) (lf 3449251))) (node (node (lf 128105521160357) (lf 10939367488) (lf 128105521160357) (lf 128105521160357)) (node (lf 128107132035269) (lf 8855446054063609479208) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449976939) (lf 140754334384208) (lf 7449976939) (lf 7449976939)) (node (lf 3350935) (lf 936856486981271620) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 90117) (lf 3506497) (lf 936857586492899398) (lf 90117)) (node (lf 1044928033423917192) (lf 117660831105088) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 128107668971721) (lf 7895990184446622285868) (lf 128107668971721) (lf 128107668971721)) (node (lf 16040943819) (lf 1130533264412213352) (lf 16040943819) (lf 16040943819))) (node (node (lf 4899282953) (lf 3391859) (lf 4899282953) (lf 4899282953)) (node (lf 12148170899) (lf 1144037463741677664) (lf 12148170899) (lf 12148170899)) (node (lf 12470512451469747699730) (lf 9298167915131978907694) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 132507192107241) (lf 1153035862943596552) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 82814444134824463330082835) (lf 138549404860432) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 101717107974313) (lf 1135007169977434128) (lf 101717107974313) (lf 101717107974313)) (node (lf 680011) (lf 1144031961552699456) (lf 680011) (lf 680011)) (node (lf 7986913385) (lf 1108004265119367182) (lf 7986913385) (lf 7986913385))) (node (node (lf 1400995) (lf 963864884029186092) (lf 1400995) (lf 1400995)) (node (lf 21475369022) (lf 9371765730346996776988) (lf 21475369022) (lf 21475369022)) (node (lf 7047258149) (lf 1130533258775068692) (lf 7047258149) (lf 7047258149)) (node (lf 3178761) (lf 114360350015526) (lf 3178761) (lf 3178761)))) (node (node (node (lf 7158066364012550996100) (lf 3375437) (lf 140753059119208) (lf 7158066364012550996100)) (node (lf 1417261) (lf 139651063988288) (lf 1417261) (lf 1417261)) (node (lf 59928820162635) (lf 963864884029161516) (lf 59928820162635) (lf 59928820162635)) (node (lf 139104396091627) (lf 1152998479547695112) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 13624500363) (lf 3441021) (lf 13624500363) (lf 13624500363)) (node (lf 101716973740181) (lf 1008892084880637968) (lf 101716973740181) (lf 101716973740181)) (node (lf 14564237461) (lf 8265042163909842763828) (lf 14564237461) (lf 14564237461)) (node (lf 7986913395) (lf 7305577262904345001996) (lf 7986913395) (lf 7986913395))) (node (node (lf 10537312389) (lf 85766403784732) (lf 10537312389) (lf 10537312389)) (node (lf 417819) (lf 123151745384464) (lf 417819) (lf 417819)) (node (lf 6241755165) (lf 9298167929425630068808) (lf 6241755165) (lf 6241755165)) (node (lf 14020088513050675216444) (lf 972891878654083092) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 125905424130181) (lf 107214061273134) (lf 125905424130181) (lf 125905424130181)) (node (lf 11953940561512599404548) (lf 1080949679992700956) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 9003074085041038983332) (lf 16845930564) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3277079) (lf 1769656) (lf 3277079) (lf 3277079)))) (node (node (node (lf 11074117765) (lf 3391835) (lf 1153049061109858372) (lf 11074117765)) (node (lf 1062952877763674276) (lf 123151745384483) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 14027382927) (lf 9298167914032467279916) (lf 14027382927) (lf 14027382927)) (node (lf 69826572574823) (lf 91268592222216) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 42334217674757) (lf 94568939094032) (lf 42334217674757) (lf 42334217674757)) (node (lf 9002839869819446395028) (lf 94562295316496) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12617996332616565440534) (lf 1135007169977516086) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16980549875) (lf 118759604977676) (lf 16980549875) (lf 16980549875))) (node (node (lf 14429905047) (lf 1134996726765027356) (lf 14429905047) (lf 14429905047)) (node (lf 4362575901) (lf 756690504405811228) (lf 4362575901) (lf 4362575901)) (node (lf 193520556818512) (lf 9372026971011221946454) (lf 193520556818512) (lf 193520556818512)) (node (lf 140204310388927) (lf 140749837615126) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 88859811120685952352403462) (lf 963869282075697204) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14430036103) (lf 783718698434543656) (lf 14430036103) (lf 14430036103)) (node (lf 16577847527) (lf 16846094520) (lf 16577847527) (lf 16577847527)) (node (lf 3162407) (lf 17181491270) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10134560903) (lf 3178857) (lf 1098997070293794896) (lf 10134560903)) (node (lf 131403384971431) (lf 1008923970718318659) (lf 131403384971431) (lf 131403384971431)) (node (lf 53331750395921) (lf 1080959575597252654) (lf 53331750395921) (lf 53331750395921)) (node (lf 17114718443) (lf 140749837500424) (lf 17114718443) (lf 17114718443))) (node (node (lf 1171595) (lf 109964249595920) (lf 1171595) (lf 1171595)) (node (lf 135802505339063) (lf 1135002771930857488) (lf 135802505339063) (lf 135802505339063)) (node (lf 1108004270018969750) (lf 9371954895824997842998) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 69826975260727) (lf 1108004264985149452) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 12684861589) (lf 1134999476013858856) (lf 12684861589) (lf 12684861589)) (node (lf 4362592311) (lf 7379481341585722294300) (lf 4362592311) (lf 4362592311)) (node (lf 1876163) (lf 1130484879725854732) (lf 1876163) (lf 1876163)) (node (lf 3162371) (lf 108862657576996) (lf 3162371) (lf 3162371))) (node (node (lf 57727112241189) (lf 1008906378532012067) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912455614661) (lf 1144006672785080360) (lf 114912455614661) (lf 114912455614661)) (node (lf 132506789404841) (lf 138003206422598) (lf 132506789404841) (lf 132506789404841)) (node (lf 3424565) (lf 17181769832) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1204357) (lf 3195205) (lf 118761215950928) (lf 1204357)) (node (lf 1400875) (lf 123158389325888) (lf 1400875) (lf 1400875)) (node (lf 8560262142083443769540) (lf 7896017206044386557996) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1941613) (lf 140754334580840) (lf 1941613) (lf 1941613))) (node (node (lf 92368171745412) (lf 3252619) (lf 92368171745412) (lf 92368171745412)) (node (lf 8929043885775664726162) (lf 1144046259834699888) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16309215443) (lf 7379517383576880857140) (lf 16309215443) (lf 16309215443)) (node (lf 132507192074449) (lf 1108004264716713992) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14161207443) (lf 139651063988240) (lf 14161207443) (lf 14161207443)) (node (lf 12416630952) (lf 117653516058640) (lf 12416630952) (lf 12416630952)) (node (lf 1810643) (lf 1135039055815114816) (lf 1810643) (lf 1810643)) (node (lf 25233883240) (lf 108861583835156) (lf 25233883240) (lf 25233883240))) (node (node (lf 29140078338053) (lf 1080958479508570156) (lf 29140078338053) (lf 29140078338053)) (node (lf 581699) (lf 1008892084880932892) (lf 581699) (lf 581699)) (node (lf 7852564517) (lf 16845684774) (lf 7852564517) (lf 7852564517)) (node (lf 3358987) (lf 17181229094) (lf 3358987) (lf 3358987)))) (node (node (node (lf 4630585349) (lf 3490125) (lf 140753998643318) (lf 4630585349)) (node (lf 11068316684945203691532) (lf 1008916274136809507) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 59928820162573) (lf 1144008871808335916) (lf 59928820162573) (lf 59928820162573)) (node (lf 132507057823917) (lf 9076437670186895654920) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 24740152582155) (lf 3359103) (lf 24740152582155) (lf 24740152582155)) (node (lf 134702322573461) (lf 774711497837576208) (lf 134702322573461) (lf 134702322573461)) (node (lf 16443285653) (lf 1135006070465986612) (lf 16443285653) (lf 16443285653)) (node (lf 16443662547) (lf 972867688861040652) (lf 16443662547) (lf 16443662547))) (node (node (lf 1237015) (lf 900827138327379996) (lf 1237015) (lf 1237015)) (node (lf 1548459) (lf 1008923970718318608) (lf 1548459) (lf 1548459)) (node (lf 15101304989) (lf 1080981565829988428) (lf 15101304989) (lf 15101304989)) (node (lf 141304224653501) (lf 1153035863748902932) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 125906229436549) (lf 1008901980485607470) (lf 125906229436549) (lf 125906229436549)) (node (lf 15369543813) (lf 8855401011470265925660) (lf 15369543813) (lf 15369543813)) (node (lf 7047274567) (lf 16846225512) (lf 7047274567) (lf 7047274567)) (node (lf 3490073) (lf 16376070260) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13221798021) (lf 3408225) (lf 9002947965552190685254) (lf 13221798021)) (node (lf 1062952877763625100) (lf 131952334995532) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 16040681615) (lf 7379508373079091216430) (lf 16040681615) (lf 16040681615)) (node (lf 69826438291503) (lf 12349145096) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 774704907278172292) (lf 95662008287248) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 30239992635415) (lf 1008900880973791248) (lf 30239992635415) (lf 30239992635415)) (node (lf 119311441748167) (lf 8265042165009354391606) (lf 119311441748167) (lf 119311441748167)) (node (lf 139104664461493) (lf 972885281047347212) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 18790662164) (lf 1144000075715338268) (lf 18790662164) (lf 18790662164)) (node (lf 8389107765) (lf 9371702679952213475356) (lf 8389107765) (lf 8389107765)) (node (lf 15101305041) (lf 16845438984) (lf 15101305041) (lf 15101305041)) (node (lf 1153061709118554302) (lf 8560226081394077073430) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 100616656707719) (lf 1008913530995081268) (lf 100616656707719) (lf 100616656707719)) (node (lf 44535120453701) (lf 9371729708147047514152) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577781927) (lf 138005085356148) (lf 16577781927) (lf 16577781927)) (node (lf 3309863) (lf 130855843250256) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11208351879) (lf 3539307) (lf 1153049061915164752) (lf 11208351879)) (node (lf 1071961176664260774) (lf 1135024762163740739) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 62127843385361) (lf 8855337970971087274030) (lf 62127843385361) (lf 62127843385361)) (node (lf 140203773452463) (lf 8560172030501967134728) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1433743) (lf 13086851088) (lf 1433743) (lf 1433743)) (node (lf 100617327796375) (lf 98961147199504) (lf 100617327796375) (lf 100617327796375)) (node (lf 123709622509769) (lf 1008916274136809536) (lf 123709622509769) (lf 123709622509769)) (node (lf 140204310421687) (lf 90169483231246) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 990895282651824268) (lf 810742501865848876) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 8523341879) (lf 7379508363183486566428) (lf 8523341879) (lf 8523341879)) (node (lf 1892547) (lf 101164466003980) (lf 1892547) (lf 1892547)) (node (lf 3227907) (lf 129753378816036) (lf 3227907) (lf 3227907))) (node (node (lf 1333122667058069512) (lf 1135007172595253302) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 119311039013063) (lf 963862685006004264) (lf 119311039013063) (lf 119311039013063)) (node (lf 128108474212521) (lf 1130538759688732742) (lf 128108474212521) (lf 128108474212521)) (node (lf 3473719) (lf 17181802604) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 1204359) (lf 3162439) (lf 127557845844072) (lf 1204359)) (node (lf 7181033515) (lf 131954482479168) (lf 7181033515) (lf 7181033515)) (node (lf 8560262142083443769480) (lf 819749694476828716) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 59930564993069) (lf 1130538762373087342) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 109962438189188) (lf 3449251) (lf 109962438189188) (lf 109962438189188)) (node (lf 64324987412501) (lf 756690501989793808) (lf 64324987412501) (lf 64324987412501)) (node (lf 16443449555) (lf 900818886352961588) (lf 16443449555) (lf 16443449555)) (node (lf 141303419347153) (lf 1153055654153191432) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 3556941843) (lf 878296495806578716) (lf 3556941843) (lf 3556941843)) (node (lf 499755) (lf 139646432968720) (lf 499755) (lf 499755)) (node (lf 2056403) (lf 1008916274136842312) (lf 2056403) (lf 2056403)) (node (lf 1007723) (lf 134150351650836) (lf 1007723) (lf 1007723))) (node (node (lf 88255274378863047984037892) (lf 1144008874291871788) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1630403) (lf 900805692481929244) (lf 1630403) (lf 1630403)) (node (lf 15638241477) (lf 1130533259983028262) (lf 15638241477) (lf 15638241477)) (node (lf 3408145) (lf 140749837746214) (lf 3408145) (lf 3408145)))) (node (node (node (lf 2483200005) (lf 3244369) (lf 1153030369411907652) (lf 2483200005)) (node (lf 11068532865973856010252) (lf 1080973874818842696) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 100344827885064449117683724) (lf 1008900880974053420) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 9298240007368016167084) (lf 7305586267904576503816) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 42334217674763) (lf 3473791) (lf 42334217674763) (lf 42334217674763)) (node (lf 101716973625493) (lf 900812289282998288) (lf 101716973625493) (lf 101716973625493)) (node (lf 1098997070428668052) (lf 9298167918430513791028) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 9224480056519836713138) (lf 12349177868) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5838659591) (lf 963856087935901724) (lf 5838659591) (lf 5838659591)) (node (lf 2056383) (lf 1080987063388209168) (lf 2056383) (lf 2056383)) (node (lf 6510338135) (lf 1135030259721961548) (lf 6510338135) (lf 6510338135)) (node (lf 9335178535360133824700) (lf 114359276273686) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 8412526040113556504708) (lf 819754092724666420) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12027736542807803314182) (lf 9371954881531346681884) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7449927719) (lf 16846323828) (lf 7449927719) (lf 7449927719)) (node (lf 3473693) (lf 114362363281476) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2617319431) (lf 3514795) (lf 1062968272603676742) (lf 2617319431)) (node (lf 61027123585063) (lf 138549404860492) (lf 61027123585063) (lf 61027123585063)) (node (lf 130855844003982) (lf 819750793988456494) (lf 130855844003982) (lf 130855844003982)) (node (lf 16175194347) (lf 14496628744) (lf 16175194347) (lf 16175194347))) (node (node (lf 94568470126724) (lf 107214463729680) (lf 94568470126724) (lf 94568470126724)) (node (lf 11437512784544503578662) (lf 810743593928343568) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 135804250415255) (lf 963870381587398710) (lf 135804250415255) (lf 135804250415255)) (node (lf 2023543) (lf 972891878117212172) (lf 2023543) (lf 2023543))) (node (node (lf 221203) (lf 107213658521640) (lf 221203) (lf 221203)) (node (lf 12685058221) (lf 7379472334386467536924) (lf 12685058221) (lf 12685058221)) (node (lf 17248821465) (lf 1130517864806744072) (lf 17248821465) (lf 17248821465)) (node (lf 141304358904033) (lf 1153049058022850582) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 127005875298439) (lf 1144013272338382900) (lf 127005875298439) (lf 127005875298439)) (node (lf 44535120453641) (lf 7896026211044618059816) (lf 44535120453641) (lf 44535120453641)) (node (lf 7584161895) (lf 1130517868833275972) (lf 7584161895) (lf 7584161895)) (node (lf 3391789) (lf 15571026024) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13356032135) (lf 3342703) (lf 140753059381352) (lf 13356032135)) (node (lf 8781505959233624260750) (lf 1080987068958376032) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 101553901350691461164236816) (lf 1008901980485681198) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1974385) (lf 8560181037701221892104) (lf 1974385) (lf 1974385))) (node (node (lf 44531361882121) (lf 117660831105040) (lf 44531361882121) (lf 44531361882121)) (node (lf 135802505322663) (lf 1135006070465789968) (lf 135802505322663) (lf 135802505322663)) (node (lf 761939) (lf 117653516156992) (lf 761939) (lf 761939)) (node (lf 140204310192311) (lf 135249460641806) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 12751913102) (lf 94562295316515) (lf 12751913102) (lf 12751913102)) (node (lf 17114325175) (lf 8855247889082935050268) (lf 17114325175) (lf 17114325175)) (node (lf 1925283) (lf 1130531059214909452) (lf 1925283) (lf 1925283)) (node (lf 3326211) (lf 17181212708) (lf 3326211) (lf 3326211))) (node (node (lf 128105521160359) (lf 109955995164736) (lf 128105521160359) (lf 128105521160359)) (node (lf 119310502125705) (lf 1144006672785178664) (lf 119310502125705) (lf 119310502125705)) (node (lf 1049465172316979368) (lf 1130533262801600592) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3391803) (lf 17181868148) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1335435) (lf 3342663) (lf 135254427238518) (lf 1335435)) (node (lf 11745452171) (lf 138551552344128) (lf 11745452171) (lf 11745452171)) (node (lf 1925323) (lf 8264961094718503436332) (lf 1925323) (lf 1925323)) (node (lf 62129722466349) (lf 828739306377019400) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 11476770955) (lf 3219847) (lf 11476770955) (lf 11476770955)) (node (lf 11363716799950764785700) (lf 85766202163216) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 14832836805) (lf 1080962874132135988) (lf 14832836805) (lf 14832836805)) (node (lf 1085498367919587536) (lf 972855594232954892) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 99516339626131) (lf 810733699330375708) (lf 99516339626131) (lf 99516339626131)) (node (lf 516139) (lf 1080973869248479248) (lf 516139) (lf 516139)) (node (lf 6510321741) (lf 8265105225299742343240) (lf 6510321741) (lf 6510321741)) (node (lf 2056427) (lf 140749837598740) (lf 2056427) (lf 2056427))) (node (node (lf 95119098552453) (lf 107214061174830) (lf 95119098552453) (lf 95119098552453)) (node (lf 11953940561512800755778) (lf 9298059818845317169180) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 15906676901) (lf 140754334040102) (lf 15906676901) (lf 15906676901)) (node (lf 3391763) (lf 1153049059096592422) (lf 3391763) (lf 3391763)))) (node (node (node (lf 10000343173) (lf 3424599) (lf 1044953873959944260) (lf 10000343173)) (node (lf 130304812884133) (lf 1144024269602144328) (lf 130304812884133) (lf 130304812884133)) (node (lf 14027415751) (lf 8265105209906579554348) (lf 14027415751) (lf 14027415751)) (node (lf 1135039063399366828) (lf 90169080578056) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 42333143965709) (lf 89620666875920) (lf 42333143965709) (lf 42333143965709)) (node (lf 134702322458773) (lf 1134999473395925008) (lf 134702322458773) (lf 134702322458773)) (node (lf 47834326425623) (lf 100060658925622) (lf 47834326425623) (lf 47834326425623)) (node (lf 8389566565) (lf 134149814779916) (lf 8389566565) (lf 8389566565))) (node (node (lf 14429642899) (lf 1008892084880957468) (lf 14429642899) (lf 14429642899)) (node (lf 1126004373065187498) (lf 1144046255204073488) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1585320401457348688) (lf 1144052852273938508) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 14093884496544902398014) (lf 882806692101259286) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 56628540203047) (lf 98966985867316) (lf 56628540203047) (lf 56628540203047)) (node (lf 13490512007) (lf 774711499179786280) (lf 13490512007) (lf 13490512007)) (node (lf 16040927463) (lf 2097403) (lf 16040927463) (lf 16040927463)) (node (lf 3195173) (lf 17181474884) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4764852231) (lf 3228003) (lf 1153056757825585222) (lf 4764852231)) (node (lf 11142328842320922066958) (lf 139648916504652) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 53331750395977) (lf 900815587818078254) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507192058031) (lf 891813890416492552) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1215980696489771014) (lf 10939269136) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 101717107957927) (lf 95662612267024) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804116066455) (lf 1144014369366573110) (lf 135804116066455) (lf 135804116066455)) (node (lf 8523800663) (lf 1153035863212032012) (lf 8523800663) (lf 8523800663))) (node (node (lf 10478164980977407000588) (lf 107213658619944) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 16980091053) (lf 8855211860285916020764) (lf 16980091053) (lf 16980091053)) (node (lf 106994141370981130044981282) (lf 1130537656016338952) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141304291885280) (lf 972868789983297572) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 8486322021408760414342) (lf 100060054945846) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 57729259970569) (lf 963862685005905960) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129453998121) (lf 1130537660042870852) (lf 62129453998121) (lf 62129453998121)) (node (lf 3359023) (lf 16510550134) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1140924421) (lf 3482023) (lf 140753998905462) (lf 1140924421)) (node (lf 7717953587) (lf 1135030264486920288) (lf 7717953587) (lf 7717953587)) (node (lf 132506252353737) (lf 8265105211006091182126) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129722695761) (lf 972891877848776712) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1225023080250851336) (lf 131952334995472) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 9076653869361651925142) (lf 100060658843664) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778323) (lf 139646433067072) (lf 778323) (lf 778323)) (node (lf 1144050111280234678) (lf 972886380693209102) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 319523) (lf 94568939356204) (lf 319523) (lf 319523)) (node (lf 175926223028284) (lf 7379517370382741323804) (lf 175926223028284) (lf 175926223028284)) (node (lf 1876069) (lf 9933119508) (lf 1876069) (lf 1876069)) (node (lf 3482023) (lf 1044953871812460580) (lf 3482023) (lf 3482023))) (node (node (lf 128104447385737) (lf 5100822592) (lf 128104447385737) (lf 128104447385737)) (node (lf 114912455598217) (lf 9298167911833444024360) (lf 114912455598217) (lf 114912455598217)) (node (lf 109412288176133265261412394) (lf 138004280311912) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3375425) (lf 118760410644548) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3522881) (lf 118760544862278) (lf 77978150488493595035746308)) (node (lf 8560118005452542083208) (lf 123151745286179) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 119311039013001) (lf 8264925065921484406828) (lf 119311039013001) (lf 119311039013001)) (node (lf 16040943787) (lf 1130534363923857512) (lf 16040943787) (lf 16040943787))) (node (node (lf 79791760605864921497911300) (lf 3178869) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 16308936883) (lf 1135039058432458864) (lf 16308936883) (lf 16308936883)) (node (lf 1761491) (lf 9371954891426951331886) (lf 1761491) (lf 1761491)) (node (lf 141303419363565) (lf 1044953869933412360) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10134659219) (lf 138546787147792) (lf 10134659219) (lf 10134659219)) (node (lf 101717040857256) (lf 1144014369366392848) (lf 101717040857256) (lf 101717040857256)) (node (lf 1007699) (lf 1080987063388209216) (lf 1007699) (lf 1007699)) (node (lf 206716105818216) (lf 90169885884436) (lf 206716105818216) (lf 206716105818216))) (node (node (lf 1466531) (lf 1008900885470511148) (lf 1466531) (lf 1466531)) (node (lf 21475369020) (lf 900805692213428252) (lf 21475369020) (lf 21475369020)) (node (lf 7315693637) (lf 16845553686) (lf 7315693637) (lf 7315693637)) (node (lf 3211529) (lf 14496874534) (lf 3211529) (lf 3211529)))) (node (node (node (lf 872488965) (lf 3391821) (lf 140753327554668) (lf 872488965)) (node (lf 24741897609229) (lf 109956263641155) (lf 24741897609229) (lf 24741897609229)) (node (lf 59928551710733) (lf 1008900880973955116) (lf 59928551710733) (lf 59928551710733)) (node (lf 132507057873069) (lf 78074452492296) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 909820592747806859) (lf 3473789) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 134702591025331) (lf 1080949679992307728) (lf 134702591025331) (lf 134702591025331)) (node (lf 16443449493) (lf 963869282075770932) (lf 16443449493) (lf 16443449493)) (node (lf 7852679219) (lf 7674512144379207122956) (lf 7852679219) (lf 7852679219))) (node (node (lf 12147990677) (lf 107212853215260) (lf 12147990677) (lf 12147990677)) (node (lf 94905178124558540946620442) (lf 131948912148496) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 8389369885) (lf 9371954905720602493000) (lf 8389369885) (lf 8389369885)) (node (lf 14020088513050138345532) (lf 8560226080294565445652) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 99517413499013) (lf 963865983540813870) (lf 99517413499013) (lf 99517413499013)) (node (lf 15369576645) (lf 1134992876326453276) (lf 15369576645) (lf 15369576645)) (node (lf 1892455) (lf 16845946950) (lf 1892455) (lf 1892455)) (node (lf 3375385) (lf 15570763880) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13221601413) (lf 3539291) (lf 1153055658179723332) (lf 13221601413)) (node (lf 1062944631225090188) (lf 123156241842252) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16040730767) (lf 9371954890327439704108) (lf 16040730767) (lf 16040730767)) (node (lf 62129856897071) (lf 828753600028393480) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 42334217805837) (lf 94562496643088) (lf 42334217805837) (lf 42334217805837)) (node (lf 9002857884217955877012) (lf 900814488306286608) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12618104422856248672278) (lf 1144014369366474806) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 139104664576181) (lf 1062950676525318156) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 963870385950048390) (lf 1134992876326379548) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8389140541) (lf 7895963154052764991516) (lf 8389140541) (lf 8389140541)) (node (lf 193520556802128) (lf 9298240000213807661152) (lf 193520556802128) (lf 193520556802128)) (node (lf 1153061709118619886) (lf 7674737329858134196246) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 100617059377319) (lf 1008905279020367907) (lf 100617059377319) (lf 100617059377319)) (node (lf 15503777927) (lf 783718699239850024) (lf 15503777927) (lf 15503777927)) (node (lf 16040911047) (lf 138004280049768) (lf 16040911047) (lf 16040911047)) (node (lf 3211559) (lf 14497218640) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11208302727) (lf 3211625) (lf 1108004269548552272) (lf 11208302727)) (node (lf 131403384971407) (lf 1080981565829988419) (lf 131403384971407) (lf 131403384971407)) (node (lf 62127843418129) (lf 1135002771931004974) (lf 62127843418129) (lf 62127843418129)) (node (lf 140203773485231) (lf 7305793433487435923464) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 11745222795) (lf 5100560400) (lf 11745222795) (lf 11745222795)) (node (lf 101717107859607) (lf 1144009971319816208) (lf 101717107859607) (lf 101717107859607)) (node (lf 1108003719927611542) (lf 9372080996614564446262) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 65428660084791) (lf 140751985016844) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 14832345237) (lf 1144006675268616232) (lf 14832345237) (lf 14832345237)) (node (lf 4362592303) (lf 7895990175650529263644) (lf 4362592303) (lf 4362592303)) (node (lf 1876131) (lf 1130494775330652172) (lf 1876131) (lf 1876131)) (node (lf 3187075) (lf 114360215797796) (lf 3187075) (lf 3187075))) (node (node (lf 57727112241161) (lf 1008906383028650038) (lf 57727112241161) (lf 57727112241161)) (node (lf 119310502125765) (lf 900812289551695912) (lf 119310502125765) (lf 119310502125765)) (node (lf 128108608430249) (lf 1130531063107223622) (lf 128108608430249) (lf 128108608430249)) (node (lf 3359031) (lf 130857722298476) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1335429) (lf 3227973) (lf 1044949475108126800) (lf 1335429)) (node (lf 3154485291) (lf 131948912050211) (lf 3154485291) (lf 3154485291)) (node (lf 7969930299079227113608) (lf 8264952087519248678956) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 68727060930667) (lf 1130537662727225452) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 109960357789828) (lf 3375481) (lf 109960357789828) (lf 109960357789828)) (node (lf 1482805) (lf 1144052854756982908) (lf 1482805) (lf 1482805)) (node (lf 14430134419) (lf 819754093328646196) (lf 14430134419) (lf 14430134419)) (node (lf 141303419363537) (lf 140751984984072) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 945853788350218387) (lf 756694358065217564) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 12416614568) (lf 123151745286160) (lf 12416614568) (lf 12416614568)) (node (lf 1810635) (lf 1144046255204073536) (lf 1810635) (lf 1810635)) (node (lf 1024123) (lf 114359142055956) (lf 1024123) (lf 1024123))) (node (node (lf 55528894341157) (lf 1080958476085649452) (lf 55528894341157) (lf 55528894341157)) (node (lf 614467) (lf 1080949679992602652) (lf 614467) (lf 614467)) (node (lf 6778560549) (lf 1130512369261789222) (lf 6778560549) (lf 6778560549)) (node (lf 3522827) (lf 118759605190694) (lf 3522827) (lf 3522827)))) (node (node (node (lf 1409392645) (lf 3539277) (lf 7674737355146901635140) (lf 1409392645)) (node (lf 11068532865973856059428) (lf 1008916274136809539) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 59928551661581) (lf 900814488574951468) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104396091565) (lf 7305577260705321746440) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 42332338626571) (lf 3383707) (lf 42332338626571) (lf 42332338626571)) (node (lf 103916265447589) (lf 783718697226534928) (lf 103916265447589) (lf 103916265447589)) (node (lf 1098999269854691524) (lf 1144013269854945332) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 16443662515) (lf 91268860657676) (lf 16443662515) (lf 16443662515))) (node (node (lf 3691175955) (lf 89620667269148) (lf 3691175955) (lf 3691175955)) (node (lf 2056381) (lf 1080981565829988368) (lf 2056381) (lf 2056381)) (node (lf 2072797) (lf 1135024762163740748) (lf 2072797) (lf 2072797)) (node (lf 9445872513900345131228) (lf 140751985082388) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 6641602578041397330052) (lf 1080959575597277230) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1026930679425286276) (lf 9298122869240100470812) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7047274535) (lf 16846258284) (lf 7047274535) (lf 7047274535)) (node (lf 3375389) (lf 16510287990) (lf 3375389) (lf 3375389)))) (node (node (node (lf 7231862348606289805445) (lf 3440993) (lf 9076734941847163109446) (lf 7231862348606289805445)) (node (lf 1433647) (lf 131948912148547) (lf 1433647) (lf 1433647)) (node (lf 16040648847) (lf 810743595539005486) (lf 16040648847) (lf 16040648847)) (node (lf 13503521126143666995246) (lf 107761266884616) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 85771370446980) (lf 107214061027344) (lf 85771370446980) (lf 85771370446980)) (node (lf 65424633258023) (lf 1080958476085461008) (lf 65424633258023) (lf 65424633258023)) (node (lf 135804250415315) (lf 8855337975369133785142) (lf 135804250415315) (lf 135804250415315)) (node (lf 16980549813) (lf 1153029266142167052) (lf 16980549813) (lf 16980549813))) (node (node (lf 18790662152) (lf 774711505823563816) (lf 18790662152) (lf 18790662152)) (node (lf 4094009373) (lf 6641602571436743295004) (lf 4094009373) (lf 4094009373)) (node (lf 17248821469) (lf 138001058430984) (lf 17248821469) (lf 17248821469)) (node (lf 1148555360443678910) (lf 1153035863883120662) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 127005875314855) (lf 1080962877555081268) (lf 127005875314855) (lf 127005875314855)) (node (lf 57729259987013) (lf 810740296198815784) (lf 57729259987013) (lf 57729259987013)) (node (lf 15503777959) (lf 17181376539) (lf 15503777959) (lf 15503777959)) (node (lf 3326247) (lf 134154378182736) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13355835527) (lf 3244397) (lf 1153056758496673872) (lf 13355835527)) (node (lf 1071952929991475342) (lf 1144031961552699459) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 62128917192721) (lf 9298059828740921819182) (lf 62128917192721) (lf 62128917192721)) (node (lf 16040911023) (lf 1153029265873731592) (lf 16040911023) (lf 16040911023))) (node (node (lf 9346855575561) (lf 117653515821072) (lf 9346855575561) (lf 9346855575561)) (node (lf 135801968418983) (lf 963869282075574288) (lf 135801968418983) (lf 135801968418983)) (node (lf 15101272265) (lf 1080973869248479296) (lf 15101272265) (lf 15101272265)) (node (lf 135805995245751) (lf 12349194254) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1237135) (lf 810742495423397932) (lf 1237135) (lf 1237135)) (node (lf 8523341871) (lf 810733699934355484) (lf 8523341871) (lf 8523341871)) (node (lf 1892515) (lf 138001058463756) (lf 1892515) (lf 1892515)) (node (lf 3260675) (lf 130852890460196) (lf 3260675) (lf 3260675))) (node (node (lf 101716168335525) (lf 1135007169977540662) (lf 101716168335525) (lf 101716168335525)) (node (lf 128107132035271) (lf 1008898681950797864) (lf 128107132035271) (lf 128107132035271)) (node (lf 132506789159081) (lf 140754334302278) (lf 132506789159081) (lf 132506789159081)) (node (lf 3506487) (lf 134156391448686) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1335431) (lf 3211591) (lf 129756869099628) (lf 1335431)) (node (lf 11745468587) (lf 138546787123235) (lf 11745468587) (lf 11745468587)) (node (lf 8560262142083443753096) (lf 7379517379178834346028) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 62129722662989) (lf 140754334629998) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 1006739467) (lf 3506553) (lf 1006739467) (lf 1006739467)) (node (lf 64325524299797) (lf 774704900767711248) (lf 64325524299797) (lf 64325524299797)) (node (lf 14564352149) (lf 98961147297844) (lf 14564352149) (lf 14564352149)) (node (lf 141303419314385) (lf 1153056753664835592) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1946329093) (lf 783715955829489692) (lf 1946329093) (lf 1946329093)) (node (lf 499739) (lf 109956263641104) (lf 499739) (lf 499739)) (node (lf 2056395) (lf 1080973869248512072) (lf 2056395) (lf 2056395)) (node (lf 2072827) (lf 17181081620) (lf 2072827) (lf 2072827))) (node (node (lf 88255274414891845003001860) (lf 1144008871808360492) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1663171) (lf 7896107269240841109532) (lf 1663171) (lf 1663171)) (node (lf 15638241445) (lf 1130534359494672422) (lf 15638241445) (lf 15638241445)) (node (lf 3457297) (lf 972891879862042662) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4630683653) (lf 3277139) (lf 972891881875308612) (lf 4630683653)) (node (lf 95119232770189) (lf 1135017068199903304) (lf 95119232770189) (lf 95119232770189)) (node (lf 100344827939109294114947084) (lf 1080958476085723180) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1080994218402152620) (lf 7674521149379438624776) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 15944059559941) (lf 3506559) (lf 15944059559941) (lf 15944059559941)) (node (lf 134702591025317) (lf 92364077334544) (lf 134702591025317) (lf 134702591025317)) (node (lf 1098999269451923604) (lf 9371954894725486215220) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 2007157) (lf 114358605185036) (lf 2007157) (lf 2007157))) (node (node (lf 5838921751) (lf 963859940924637212) (lf 5838921751) (lf 5838921751)) (node (lf 1466539) (lf 1135030259721961488) (lf 1466539) (lf 1466539)) (node (lf 8523620447) (lf 1144037459110920268) (lf 8523620447) (lf 8523620447)) (node (lf 2089087) (lf 14496743446) (lf 2089087) (lf 2089087))) (node (node (lf 1368103) (lf 98966985769012) (lf 1368103) (lf 1368103)) (node (lf 98531217821732469624815622) (lf 9298239962830412316700) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7986798663) (lf 16846340214) (lf 7986798663) (lf 7986798663)) (node (lf 3490077) (lf 14497120324) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4764803079) (lf 3539297) (lf 140751985492038) (lf 4764803079)) (node (lf 61026049777679) (lf 138546787221571) (lf 61026049777679) (lf 61026049777679)) (node (lf 130855843971214) (lf 819750794793762862) (lf 130855843971214) (lf 130855843971214)) (node (lf 132507192090799) (lf 127552476479496) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1171471) (lf 100066497314832) (lf 1171471) (lf 1171471)) (node (lf 11437512784544503578646) (lf 819750793317302288) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 135804116164807) (lf 1008906378532192310) (lf 135804116164807) (lf 135804116164807)) (node (lf 8523800691) (lf 8560226075896518934540) (lf 8523800691) (lf 8523800691))) (node (node (lf 221195) (lf 900827139132686376) (lf 221195) (lf 221195)) (node (lf 12685058205) (lf 774704902915325980) (lf 12685058205) (lf 12685058205)) (node (lf 17248821457) (lf 138003205914632) (lf 17248821457) (lf 17248821457)) (node (lf 141304224686305) (lf 1153056754604359702) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 6715398561535624495238) (lf 1144013269854871604) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 57729259986953) (lf 8264961092519480180776) (lf 57729259986953) (lf 57729259986953)) (node (lf 7584161893) (lf 138003206406212) (lf 7584161893) (lf 7584161893)) (node (lf 3440941) (lf 15839461484) (lf 3440941) (lf 3440941)))) (node (node (node (lf 7305658333200028598407) (lf 3375473) (lf 140753327816812) (lf 7305658333200028598407)) (node (lf 1466419) (lf 1135030259721961507) (lf 1466419) (lf 1466419)) (node (lf 15101206729) (lf 1080959575597350958) (lf 15101206729) (lf 15101206729)) (node (lf 62129856946281) (lf 9002902895471056437256) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1224988445433233416) (lf 123156241842192) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 135801968320663) (lf 1144013269854748688) (lf 135801968320663) (lf 135801968320663)) (node (lf 761931) (lf 123151745384512) (lf 761931) (lf 761931)) (node (lf 135805189939383) (lf 17181032462) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1843357) (lf 94568939257900) (lf 1843357) (lf 1843357)) (node (lf 1564847) (lf 9297969746852769595420) (lf 1564847) (lf 1564847)) (node (lf 1990851) (lf 1130533258238197772) (lf 1990851) (lf 1990851)) (node (lf 3350935) (lf 118759605174308) (lf 3350935) (lf 3350935))) (node (node (lf 128104447402121) (lf 109964249595968) (lf 128104447402121) (lf 128104447402121)) (node (lf 128106595147913) (lf 8265105207707556298792) (lf 128106595147913) (lf 128106595147913)) (node (lf 1080992019110232232) (lf 1130537660848177232) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3440955) (lf 17181884534) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1597579) (lf 3424585) (lf 17181638840) (lf 1597579)) (node (lf 15772016811) (lf 139646432968739) (lf 15772016811) (lf 15772016811)) (node (lf 1663115) (lf 9371765739143089799212) (lf 1663115) (lf 1663115)) (node (lf 59930162339885) (lf 7674476113383164837896) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 13624254603) (lf 3375485) (lf 13624254603) (lf 13624254603)) (node (lf 11363716799950764785684) (lf 900805692213133328) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 16443482329) (lf 1135006070465888308) (lf 16443482329) (lf 16443482329)) (node (lf 1153054011731837136) (lf 9076437672385918910476) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 10537312403) (lf 819744752848519196) (lf 10537312403) (lf 10537312403)) (node (lf 516123) (lf 1135017065582231568) (lf 516123) (lf 516123)) (node (lf 8389402717) (lf 8855401035659521736776) (lf 8389402717) (lf 8389402717)) (node (lf 2072701) (lf 7674737328758622568468) (lf 2072701) (lf 2072701))) (node (node (lf 125905692598437) (lf 900827139535339566) (lf 125905692598437) (lf 125905692598437)) (node (lf 11953832472922519257092) (lf 9371846795140289593372) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16443547845) (lf 1507355) (lf 16443547845) (lf 16443547845)) (node (lf 3178773) (lf 13154844740) (lf 3178773) (lf 3178773)))) (node (node (node (lf 11074084997) (lf 3490135) (lf 1062968272469459012) (lf 11074084997)) (node (lf 130303739076749) (lf 117658683621452) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040730827) (lf 8855401020266358947884) (lf 16040730827) (lf 16040730827)) (node (lf 1957999) (lf 828752500516749320) (lf 1957999) (lf 1957999))) (node (node (lf 42334217707533) (lf 85766403489808) (lf 42334217707533) (lf 42334217707533)) (node (lf 6936804533563976614036) (lf 1144006672784883728) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 52232641372183) (lf 963870381587300406) (lf 52232641372183) (lf 52232641372183)) (node (lf 8389566517) (lf 135249326424076) (lf 8389566517) (lf 8389566517))) (node (node (lf 118209782145171) (lf 1008913529384468508) (lf 118209782145171) (lf 118209782145171)) (node (lf 1548349) (lf 1144052852273938448) (lf 1548349) (lf 1548349)) (node (lf 1585320401457348688) (lf 8855446079352376918102) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 14093884496544365527102) (lf 891813891356016662) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 88859811120685952419553314) (lf 98961147322420) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 127008023060679) (lf 774711499985092648) (lf 127008023060679) (lf 127008023060679)) (node (lf 16577798375) (lf 138001864130628) (lf 16577798375) (lf 16577798375)) (node (lf 3260709) (lf 114362497499206) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2617434119) (lf 3260771) (lf 1044953874765250640) (lf 2617434119)) (node (lf 11142328850567594852366) (lf 139646433067075) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 62127843418185) (lf 95662612414510) (lf 62127843418185) (lf 62127843418185)) (node (lf 17114734831) (lf 936849886690279432) (lf 17114734831) (lf 17114734831))) (node (node (lf 9961448974183116652550) (lf 4496818192) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 101717107957911) (lf 963865983540641808) (lf 101717107957911) (lf 101717107957911)) (node (lf 1108004270019068102) (lf 8265105215404137693238) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 8523800631) (lf 1044953870201847820) (lf 8523800631) (lf 8523800631))) (node (node (lf 10478164998020038606868) (lf 963877533915988008) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 16980091037) (lf 9297933718055750565916) (lf 16980091037) (lf 16980091037)) (node (lf 1892581) (lf 1130538755527983112) (lf 1892581) (lf 1892581)) (node (lf 1157564759124345056) (lf 1153012775078117412) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 8486322024707295297670) (lf 107214598045750) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729796874249) (lf 1008898681950699560) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047028777) (lf 1130538759554515012) (lf 7047028777) (lf 7047028777)) (node (lf 3457327) (lf 2097368) (lf 3457327) (lf 3457327)))) (node (node (node (lf 2751602697) (lf 3506545) (lf 1153056760107286632) (lf 2751602697)) (node (lf 3691405331) (lf 1144037459110920227) (lf 3691405331) (lf 3691405331)) (node (lf 131956429430984) (lf 8855401021365870575662) (lf 131956429430984) (lf 131956429430984)) (node (lf 1657386792662171728) (lf 8560226073697495678984) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1225023080250834952) (lf 131948912074768) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 9076626847213796245654) (lf 963870381587218448) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 778315) (lf 1008923970718318656) (lf 778315) (lf 778315)) (node (lf 1112522164304265398) (lf 972891878251429902) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 417827) (lf 94563100811308) (lf 417827) (lf 417827)) (node (lf 175926223028284) (lf 819740899189112860) (lf 175926223028284) (lf 175926223028284)) (node (lf 7315726437) (lf 16845537300) (lf 7315726437) (lf 7315726437)) (node (lf 3514795) (lf 140751985213476) (lf 3514795) (lf 3514795))) (node (node (lf 128105521160329) (lf 13086851136) (lf 128105521160329) (lf 128105521160329)) (node (lf 128107668906181) (lf 9371954888128416448552) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040960235) (lf 138005085618292) (lf 16040960235) (lf 16040960235)) (node (lf 3408193) (lf 1044942878038360132) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 1106053) (lf 3547567) (lf 1044943977549987910) (lf 1106053)) (node (lf 1044936279962468488) (lf 123156241842240) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 128107132035209) (lf 810742495222071340) (lf 128107132035209) (lf 128107132035209)) (node (lf 15772246187) (lf 1130537662458789992) (lf 15772246187) (lf 15772246187))) (node (node (lf 110512261111943) (lf 3277173) (lf 110512261111943) (lf 110512261111943)) (node (lf 12282388627) (lf 1135039055815114819) (lf 12282388627) (lf 12282388627)) (node (lf 1990867) (lf 9372080992216517935150) (lf 1990867) (lf 1990867)) (node (lf 132507192107217) (lf 1062968268442927112) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 12013707411) (lf 139648916504592) (lf 12013707411) (lf 12013707411)) (node (lf 12416630964) (lf 109955995140112) (lf 12416630964) (lf 12416630964)) (node (lf 679963) (lf 1135030259721961536) (lf 679963) (lf 679963)) (node (lf 25233899636) (lf 12349243412) (lf 25233899636) (lf 25233899636))) (node (node (lf 1351717) (lf 1008900880973979692) (lf 1351717) (lf 1351717)) (node (lf 1597507) (lf 85767007764508) (lf 1597507) (lf 1597507)) (node (lf 7315693605) (lf 1130531059885998102) (lf 7315693605) (lf 7315693605)) (node (lf 3293449) (lf 127554489745446) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1409359877) (lf 3440973) (lf 140753461772398) (lf 1409359877)) (node (lf 59927477723173) (lf 109964249628744) (lf 59927477723173) (lf 59927477723173)) (node (lf 59928820162629) (lf 1080958476085624876) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104127639725) (lf 828740405888663560) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1155085) (lf 3506557) (lf 1155085) (lf 1155085)) (node (lf 99517816152213) (lf 1134992876326060048) (lf 99517816152213) (lf 99517816152213)) (node (lf 16443482309) (lf 1008905279020564532) (lf 16443482309) (lf 16443482309)) (node (lf 111830139851395719213236274) (lf 972858892767887372) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 12147925125) (lf 900809546141335580) (lf 12147925125) (lf 12147925125)) (node (lf 1564861) (lf 138546787221520) (lf 1564861) (lf 1564861)) (node (lf 1843421) (lf 9298239987019668127816) (lf 1843421) (lf 1843421)) (node (lf 141304224719085) (lf 8707800032884510294036) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 125906229502117) (lf 1008901980485435427) (lf 125906229502117) (lf 125906229502117)) (node (lf 13490495621) (lf 1144000075715411996) (lf 13490495621) (lf 13490495621)) (node (lf 7449944167) (lf 16846028880) (lf 7449944167) (lf 7449944167)) (node (lf 3408153) (lf 15839199340) (lf 3408153) (lf 3408153)))) (node (node (node (lf 11074183301) (lf 3318163) (lf 972891882009526342) (lf 11074183301)) (node (lf 1062952877763674252) (lf 123151745384515) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 16040681671) (lf 9372080991117006307372) (lf 16040681671) (lf 16040681671)) (node (lf 69826572574767) (lf 972868788104249352) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 95118293049483) (lf 107213926793232) (lf 95118293049483) (lf 95118293049483)) (node (lf 9002857885867424645268) (lf 94563100622864) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12618104419007622332438) (lf 900819986133090358) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16443662517) (lf 1107986672799105036) (lf 16443662517) (lf 16443662517))) (node (node (lf 1543675913) (lf 1135014318951071772) (lf 1543675913) (lf 1543675913)) (node (lf 4094074925) (lf 8855193845887406506012) (lf 4094074925) (lf 4094074925)) (node (lf 141302345474265) (lf 9372026976508780085344) (lf 141302345474265) (lf 141302345474265)) (node (lf 9445881521099734106302) (lf 8560181045397803286550) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 96218610196615) (lf 1008905283517022260) (lf 96218610196615) (lf 96218610196615)) (node (lf 8486466154191170060422) (lf 8264925063722461151272) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040911015) (lf 138004548485228) (lf 16040911015) (lf 16040911015)) (node (lf 3227943) (lf 127557308317776) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13355786375) (lf 3309929) (lf 140751985573968) (lf 13355786375)) (node (lf 131403384938639) (lf 1080981571400237142) (lf 131403384938639) (lf 131403384938639)) (node (lf 62128917192777) (lf 1144009971319963694) (lf 62128917192777) (lf 62128917192777)) (node (lf 16040943791) (lf 7674728314962298044424) (lf 16040943791) (lf 16040943791))) (node (node (lf 11745222791) (lf 10939367440) (lf 11745222791) (lf 11745222791)) (node (lf 135802102669479) (lf 98960341893136) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101272279) (lf 109956263641152) (lf 15101272279) (lf 15101272279)) (node (lf 69826975031351) (lf 1153051256375050252) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 12684861581) (lf 1144021519011135528) (lf 12684861581) (lf 12684861581)) (node (lf 8523358271) (lf 9371729701549977747484) (lf 8523358271) (lf 8523358271)) (node (lf 1925351) (lf 16845471756) (lf 1925351) (lf 1925351)) (node (lf 3195139) (lf 14496858148) (lf 3195139) (lf 3195139))) (node (node (lf 57727112224777) (lf 1008906378532118582) (lf 57727112224777) (lf 57727112224777)) (node (lf 128106595147973) (lf 8265042157312772997160) (lf 128106595147973) (lf 128106595147973)) (node (lf 132506789388489) (lf 1130534361642156102) (lf 132506789388489) (lf 132506789388489)) (node (lf 3408183) (lf 134156257230956) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1597573) (lf 3293509) (lf 1107999869891428432) (lf 1597573)) (node (lf 3020251147) (lf 131952334995520) (lf 3020251147) (lf 3020251147)) (node (lf 8560226109437932765320) (lf 9297969755648862617644) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 62129722712141) (lf 140754334613612) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 900812293645844612) (lf 3408249) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 29140480991253) (lf 1144052852273938499) (lf 29140480991253) (lf 29140480991253)) (node (lf 16309182611) (lf 8264961099116549947444) (lf 16309182611) (lf 16309182611)) (node (lf 141303419347177) (lf 9003056017858387312648) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1220629) (lf 774708756574732316) (lf 1220629) (lf 1220629)) (node (lf 516157) (lf 131948912050192) (lf 516157) (lf 516157)) (node (lf 2056413) (lf 1144052852273938496) (lf 2056413) (lf 2056413)) (node (lf 1040507) (lf 14496727060) (lf 1040507) (lf 1040507))) (node (node (lf 88253503491431971867082756) (lf 1080971124496269356) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 680003) (lf 1134992876326354972) (lf 680003) (lf 680003)) (node (lf 15906709733) (lf 138003206160422) (lf 15906709733) (lf 15906709733)) (node (lf 3211535) (lf 1044936279760633894) (lf 3211535) (lf 3211535)))) (node (node (node (lf 2483134469) (lf 3178833) (lf 972886384317087812) (lf 2483134469)) (node (lf 11068532857727317475340) (lf 1008916280780783688) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 100344827939109294114947140) (lf 8265042159511796252716) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139104127590573) (lf 7674512142180183867400) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 24740957888523) (lf 3408255) (lf 24740957888523) (lf 24740957888523)) (node (lf 103916265447573) (lf 810740295393411088) (lf 103916265447573) (lf 103916265447573)) (node (lf 990910679371776148) (lf 8265105214304626065460) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 16577880275) (lf 828753600296828940) (lf 16577880275) (lf 16577880275))) (node (node (lf 5838659603) (lf 85767007789084) (lf 5838659603) (lf 5838659603)) (node (lf 1564851) (lf 1135024762163740688) (lf 1564851) (lf 1564851)) (node (lf 1810589) (lf 1144031961552699468) (lf 1810589) (lf 1810589)) (node (lf 9445872513900345000124) (lf 1153049057888632852) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 8412490009117514285188) (lf 1135002774548742190) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1630279) (lf 9371909845535072895004) (lf 1630279) (lf 1630279)) (node (lf 7986864231) (lf 16846274670) (lf 7986864231) (lf 7986864231)) (node (lf 3391773) (lf 2097336) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1105927) (lf 3473761) (lf 1153035867104346182) (lf 1105927)) (node (lf 25841409253391) (lf 131954482479180) (lf 25841409253391) (lf 25841409253391)) (node (lf 130855844004038) (lf 8264952088618760306734) (lf 130855844004038) (lf 130855844004038)) (node (lf 13503584176538450182190) (lf 108860778528776) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 94567463469188) (lf 98966985670672) (lf 94567463469188) (lf 94567463469188)) (node (lf 65424633159703) (lf 1135001672419213328) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804250415303) (lf 9298059833138968330294) (lf 135804250415303) (lf 135804250415303)) (node (lf 16443547829) (lf 7674737324360576057356) (lf 16443547829) (lf 16443547829))) (node (node (lf 18790645768) (lf 783718705078321192) (lf 18790645768) (lf 18790645768)) (node (lf 8389107757) (lf 6715389547731715719196) (lf 8389107757) (lf 8389107757)) (node (lf 141302345441489) (lf 1130511267736879112) (lf 141302345441489) (lf 141302345441489)) (node (lf 141304359002353) (lf 1108004265656238102) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 100617059360903) (lf 1135006073083625524) (lf 100617059360903) (lf 100617059360903)) (node (lf 40136939708425) (lf 8264952085320225423400) (lf 40136939708425) (lf 40136939708425)) (node (lf 9076870068535266164902) (lf 17181925560) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3457321) (lf 135253889826896) (lf 3457321) (lf 3457321)))) (node (node (node (lf 11208417415) (lf 3244399) (lf 1062977069904658536) (lf 11208417415)) (node (lf 1071961176664260750) (lf 1144031966183538774) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12396716473473078755400) (lf 9371846805035894243374) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 17114718383) (lf 7674737322161552801800) (lf 17114718383) (lf 17114718383))) (node (node (lf 44531361898509) (lf 117658683621392) (lf 44531361898509) (lf 44531361898509)) (node (lf 135801968418967) (lf 1008905279020367888) (lf 135801968418967) (lf 135801968418967)) (node (lf 123159866687688) (lf 1135017065582231616) (lf 123159866687688) (lf 123159866687688)) (node (lf 140204310323415) (lf 114358739402766) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1564823) (lf 819749701120606252) (lf 1564823) (lf 1564823)) (node (lf 12819292335) (lf 7896017197248293535772) (lf 12819292335) (lf 12819292335)) (node (lf 1990891) (lf 1130511268005314572) (lf 1990891) (lf 1990891)) (node (lf 3293443) (lf 134151425392676) (lf 3293443) (lf 3293443))) (node (node (lf 128104447402149) (lf 1144014371850010678) (lf 128104447402149) (lf 128104447402149)) (node (lf 114912455614601) (lf 1080956277062467624) (lf 114912455614601) (lf 114912455614601)) (node (lf 1080992019110461640) (lf 138003206504528) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3522871) (lf 135255903092846) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1597575) (lf 3227975) (lf 130856380727406) (lf 1597575)) (node (lf 11611234443) (lf 138549404860480) (lf 11611234443) (lf 11611234443)) (node (lf 1663051) (lf 819749695282135084) (lf 1663051) (lf 1663051)) (node (lf 68727060930637) (lf 140754334695542) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 80396297311661228071944203) (lf 3539321) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 64324987297813) (lf 783712100156669968) (lf 64324987297813) (lf 64324987297813)) (node (lf 16443400389) (lf 963869282075672628) (lf 16443400389) (lf 16443400389)) (node (lf 9445818464107210014928) (lf 78074720927756) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 3557007381) (lf 783712101566103580) (lf 3557007381) (lf 3557007381)) (node (lf 1007677) (lf 963880277192015888) (lf 1007677) (lf 1007677)) (node (lf 137453719142602) (lf 1135017065582264392) (lf 137453719142602) (lf 137453719142602)) (node (lf 2089211) (lf 936849887495585812) (lf 2089211) (lf 2089211))) (node (node (lf 88255274414894044026257412) (lf 819750800632234030) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1728707) (lf 8265042150715703230492) (lf 1728707) (lf 1728707)) (node (lf 16443613413) (lf 1130537658029604902) (lf 16443613413) (lf 16443613413)) (node (lf 3490065) (lf 1044953871946678310) (lf 3490065) (lf 3490065)))) (node (node (node (lf 4630814725) (lf 3359063) (lf 8560226106682844512324) (lf 4630814725)) (node (lf 130303739125925) (lf 1135017065582231619) (lf 130303739125925) (lf 130303739125925)) (node (lf 100344827939107644646129676) (lf 1135001672419475500) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1135039063399415980) (lf 8559964864919107715080) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 24740152582149) (lf 3539327) (lf 24740152582149) (lf 24740152582149)) (node (lf 134702591025301) (lf 963862685005709328) (lf 134702591025301) (lf 134702591025301)) (node (lf 1098999269854576788) (lf 9372080995515052818484) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 8389566579) (lf 14496661516) (lf 8389566579) (lf 8389566579))) (node (node (lf 10256777044238822162438) (lf 963856087936163868) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 2056371) (lf 1144037459110920208) (lf 2056371) (lf 2056371)) (node (lf 8523604055) (lf 1135039055815114828) (lf 8523604055) (lf 8523604055)) (node (lf 14093884496544902529118) (lf 135249997512726) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 30239724216359) (lf 98960543318068) (lf 30239724216359) (lf 30239724216359)) (node (lf 14430052551) (lf 9372026939125384740892) (lf 14430052551) (lf 14430052551)) (node (lf 7986798631) (lf 2097179) (lf 7986798631) (lf 7986798631)) (node (lf 3522845) (lf 127556503011396) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1543626759) (lf 3162467) (lf 9003056051943247773766) (lf 1543626759)) (node (lf 11142112669538808283150) (lf 138551552344140) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 130855441318030) (lf 8264961095818015064110) (lf 130855441318030) (lf 130855441318030)) (node (lf 140203907735783) (lf 17180983304) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 25839664226315) (lf 100060054863888) (lf 25839664226315) (lf 25839664226315)) (node (lf 11437512780695877238806) (lf 95661806960656) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 118211661586583) (lf 1080963973643862070) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986896983) (lf 8707800028486463782924) (lf 7986896983) (lf 7986896983))) (node (node (lf 1286173) (lf 92364077334563) (lf 1286173) (lf 1286173)) (node (lf 16980091061) (lf 7895981168451274506268) (lf 16980091061) (lf 16980091061)) (node (lf 1153045214430691536) (lf 1130531058946473992) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 1157564759124345056) (lf 91270471270436) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 8486322024707362447522) (lf 100059853537315) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 57729796874309) (lf 9371765736944066543656) (lf 57729796874309) (lf 57729796874309)) (node (lf 7584161865) (lf 1130531062973005892) (lf 7584161865) (lf 7584161865)) (node (lf 3457325) (lf 15973679214) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1122313) (lf 3408241) (lf 140753462034542) (lf 1122313)) (node (lf 3691421747) (lf 1135030262339436640) (lf 3691421747) (lf 3691421747)) (node (lf 16174948553) (lf 1135002771931103278) (lf 16174948553) (lf 16174948553)) (node (lf 62129856946257) (lf 9076689871766028861448) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10035389073414974177288) (lf 123151745310736) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 7010591510958326464662) (lf 100059853537296) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1007709) (lf 131948912148544) (lf 1007709) (lf 1007709)) (node (lf 1144050111280365782) (lf 936849887092932622) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 1835164) (lf 94562496806956) (lf 1835164) (lf 1835164)) (node (lf 17114325167) (lf 9371756723147742019612) (lf 17114325167) (lf 17114325167)) (node (lf 1990819) (lf 16845488142) (lf 1990819) (lf 1990819)) (node (lf 3416479) (lf 1044936279626416164) (lf 3416479) (lf 3416479))) (node (node (lf 101716168319113) (lf 5100797987) (lf 101716168319113) (lf 101716168319113)) (node (lf 119311039013061) (lf 9371909852132142661672) (lf 119311039013061) (lf 119311039013061)) (node (lf 1080992018976014504) (lf 1130538760359821392) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3473723) (lf 891820490707484740) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1335443) (lf 3457353) (lf 1099005864776204392) (lf 1335443)) (node (lf 15771984011) (lf 139648916504640) (lf 15771984011) (lf 15771984011)) (node (lf 15772246155) (lf 900814488306450476) (lf 15772246155) (lf 15772246155)) (node (lf 68726792233005) (lf 972854494452875272) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 11476787339) (lf 3391869) (lf 11476787339) (lf 11476787339)) (node (lf 11363716799950764670996) (lf 85767007469584) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 14832836757) (lf 1144013269854847028) (lf 14832836757) (lf 14832836757)) (node (lf 1153054011731804368) (lf 81373255860236) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 12147925139) (lf 819740898585133084) (lf 12147925139) (lf 12147925139)) (node (lf 1007679) (lf 1144024264971190288) (lf 1007679) (lf 1007679)) (node (lf 6510321693) (lf 9371909869724328706120) (lf 6510321693) (lf 6510321693)) (node (lf 14020088513050675347548) (lf 8560181044298291658772) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 99517145063557) (lf 95668450983982) (lf 99517145063557) (lf 99517145063557)) (node (lf 97926681079912863791333380) (lf 963856087936237596) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443547813) (lf 1507451) (lf 16443547813) (lf 16443547813)) (node (lf 3277077) (lf 13289062470) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13221568645) (lf 3539287) (lf 1098997069488488516) (lf 13221568645)) (node (lf 130304812884109) (lf 117653516156995) (lf 130304812884109) (lf 130304812884109)) (node (lf 14027415695) (lf 9371909854331165917228) (lf 14027415695) (lf 14027415695)) (node (lf 69826572574827) (lf 972867688592605192) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 24740957888517) (lf 107212852920336) (lf 24740957888517) (lf 24740957888517)) (node (lf 9002857885867424759972) (lf 810742494416699408) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 65426780905495) (lf 1008906378532094006) (lf 65426780905495) (lf 65426780905495)) (node (lf 7852564533) (lf 17181016076) (lf 7852564533) (lf 7852564533))) (node (node (lf 12282159239) (lf 1080953531236483100) (lf 12282159239) (lf 12282159239)) (node (lf 4362575925) (lf 6346436651858344083484) (lf 4362575925) (lf 4362575925)) (node (lf 193520556818524) (lf 9298167937122211463254) (lf 193520556818524) (lf 193520556818524)) (node (lf 115457101795695841518534718) (lf 936849887629803542) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 88859811084653856798556166) (lf 107214463926324) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 118210990497927) (lf 8264916056523206393896) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638257863) (lf 138001998348358) (lf 15638257863) (lf 15638257863)) (node (lf 3309861) (lf 14497136710) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4765048839) (lf 3309923) (lf 1062968273274765392) (lf 4765048839)) (node (lf 11142328850567594819598) (lf 139651063988300) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 44535388905489) (lf 963865983540789294) (lf 44535388905489) (lf 44535388905489)) (node (lf 140203907735727) (lf 118759604944904) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1215997189164187654) (lf 13086752784) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 135802102669491) (lf 1008901980485435408) (lf 135802102669491) (lf 135802102669491)) (node (lf 972895731106496662) (lf 8855446061760190873654) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 7986798679) (lf 1062968268711362572) (lf 7986798679) (lf 7986798679))) (node (node (lf 10478164998020038606860) (lf 1008898686447255592) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1135011022027194524) (lf 9371720694350722990108) (lf 1135011022027194524) (lf 1135011022027194524)) (node (lf 1925349) (lf 140754333794312) (lf 1925349) (lf 1925349)) (node (lf 141304291786976) (lf 12349374500) (lf 141304291786976) (lf 141304291786976))) (node (node (lf 1384489) (lf 100066497495094) (lf 1384489) (lf 1384489)) (node (lf 12101424440460528091144) (lf 1080956277062369320) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 108807456308923179341512744) (lf 140754334285892) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3375413) (lf 129757942218856) (lf 3375413) (lf 3375413)))) (node (node (node (lf 4899086345) (lf 3539313) (lf 4899086345) (lf 4899086345)) (node (lf 7717969971) (lf 1144037461594194016) (lf 7717969971) (lf 7717969971)) (node (lf 1728595) (lf 9371909855430677545006) (lf 1728595) (lf 1728595)) (node (lf 1657386792662138960) (lf 9002947931467330224136) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 1543675923) (lf 131954482479120) (lf 1543675923) (lf 1543675923)) (node (lf 9076653869361651826838) (lf 1008906378532012048) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1007711) (lf 1080981565829988416) (lf 1007711) (lf 1007711)) (node (lf 1144050110474928310) (lf 9076734911060837531662) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 1351843) (lf 107213927055404) (lf 1351843) (lf 1351843)) (node (lf 175926223028284) (lf 7896026204447548293148) (lf 175926223028284) (lf 175926223028284)) (node (lf 7852597349) (lf 1130512368053829652) (lf 7852597349) (lf 7852597349)) (node (lf 3547567) (lf 1153049058962374692) (lf 3547567) (lf 3547567))) (node (node (lf 828755251310133384) (lf 117658683621440) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 119310502109321) (lf 783720897457799212) (lf 119310502109321) (lf 119310502109321)) (node (lf 15906726091) (lf 138005219836022) (lf 15906726091) (lf 15906726091)) (node (lf 3440961) (lf 1107993272821661764) (lf 3440961) (lf 3440961)))))))
set_option maxRecDepth 524288 in
private def p40583 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x46da8fbc4890a2d47061c582cf2382478c8ecd1d9103147ae2c991eaa3eb0e241d051f38b620eca8e5c16100820332179d1cb0f990bb617682f30675216644d88590ab5076e0c081daa3e316fc1f391ef8b2617ca8f6c81522e147ae1f385eea3d30b9c0ed51e7871200ac1d051e5843a0cea8f1c17b0b7207023e0c5c10f81478640c91d9037d477e24284e4a3bb154c27751db82c203328ecc8470f95475e0c98808a3ab01840318172a30b170c3a0918523a715bc33851d1a2aa218a8e7c16f067547361c485890741472e3fc881b07650ec61c583b0a393121427051c78d5216742bc51c5808205848bd51c3859e1e8a8e0c5b5097e0ed23c3c8470f0d46fe031808e85ff172403383c685fb0bf419782fea37b00e48c751bb8b2217ca3d1c17b0f4546e601e8067011d1e464458790a36f13441e347a38b5a01740e042c790e21e8a161c2c706520b0a8dac3b709b943d603990f4a36719743a2510786ee441a8d8c3f90b2617ba607c345067e0d0460751af8072022c00880ce8c77041409446378c76157c31b51ad865a0c9c3a8874aa3571c3429080bd2282187c11888a50faf21ec3eb51a98b4206ca8d3c2f505d208028d2c4990a2d468e2fe8670a3431aa4368519f8d521674368519d827204241628306a3370b8c16f833aa333186c23280bd1dad07761b8837503b9465e1b782f6a32b15742af8670a0c31e6421988071059204e830905d0cea417a0c9c89910260eca017c179005e08a40c951938d5246128c8c1250581463e04c80ce8dff1c5c38a875a8df71bec2b486fea31b3f247e586751f8d462e0c091898b9607728c3c2d511621fa644987e8a30b170c3a086f8891f123c8c1c52f023a12c28c0c2430496085c066517f8df21bdc17a84dea2fb0ba426f517b813203328bcc4870d653f3e7e78fc6a2ef060c10b8022a2eb1d04338516780aa459a8b9c0150af145c62dc83b387160eca8b7c38b00be0ed2443c871110d45b60c085c70af145ae3e18782a2d34554417516787160ecc042881311321e0a8b2c7031b69458e3818df69f9f3f343818fcea2c315e438c86af0a2d457e2dd85f0a2bb00143dc88990ec5456e19287fb115a1fc244fc36506f91dde44f8777109614fa8acc8a311231c1c3bcc7791121455e1a28720873f0e241cf51559132204a8a9c17903251c863868720a2a3018c046471f8e1a1c7a8a7c70d06961c82355c7190d5545361c4858107ae0e7a355c6ab0a2d452e366872e81a70de43a540d181a200240695149a12e14fa8a3c7170de61d22895c3652255451636486c30af1450e38786db0e6d45061a7861f0e4944fe2a09097870210e64288853100510ce21984f508711da62908617212d1cc638a872f0e621aa42cb8578812705fc01e859f056a07dc0d840918126001c0484767800a1da43b3513d803202740a2913b89b2145a89cc5410e7a44de84888488f53224c3d4513586ee1d323e0c18105ca07cc0ed47a187261f023a3c3730e8d1dc63b887a0894f125c2538516a2670bd489051318b2217c224dc49b0a2d44be144833aa25b0a0417c512b868a0e02894c10502891d3638b874ca24f121428b51258876135c28b51238b42012c1d6480f908e203a3ddc89b0f75448635486fc8f8313441f583c68eeb1dd43e0511fa1d60e8288ec443088209ba88dc71703ba171c2e5874ca233172c0ed51178302077288ac66f222703ac137511182460474011510f8ade1b42886c0eb221708541375109a1e21502883c7170cde1d2a882c1810b9a0772881c74f1a0d440624284b4a1ff33d43a98cf6a1fb43f43a887531a6d43f6698874f1a651e7e438879e90db222c43650fb8a520d5c87cc7150e6143de44d880aa1eb17340ed4837915a20da879c7af10951f4e45087d2a1e3424c425483d90a620f241dc779107543be40788470f7d43b63f188930f611d1e38b8746a1d7202c44d8864a1d30d9c1b68c5aa1cf1af41a58722a1cb17640c48f68a1c717f431948ab915619f2870c7e31126228a86fc21504d543762de85ee8bef157437c45f58bea15742fb50db84820cec0c38275053543663da88a6a1af170c37c48ab915622b443a48798cfa1dee3bd8878a1670d3485950d5a1222272866c3492199434e0c181850675434610a8246a19f0354139509f8e1a427a3c0c7810fca0b52866c70d0a4a1af439150cb86c64282864c0d50ef61e5407c50c78ffa1ebe45087aea18b42941be50c381aa4306401879781f21df63be8796a17f06641a98240a17b1ff43f0c8a10fc142ee1ca83970a2d42e615090aca16f043c35a84b0a16b186411850b38a4a186439250b1850242b2857c34506862e6a856c21506a60cea855c1510a4a0572854c10f0295429e38686bd06fa1c84852d0930ff9428e3c088370989428613b82d4a13f149439148578f721f0e44c87c2900b0df43bfc77f10091d963b288570ab51f7643d87dc8fb722b43ed509d820a008a84dc485096142660cf8204a12f19f4392909590ee424e450889ea12322b4455508f814e091a846c3530485422e2ad88631132215a844c381210f22ac45687faa10b0c6c1185083868605441c080b91006057c3dac77d0f691e4e0a880b902be03e41c2c7af11421e4a1c1c385061e0e0a2a2c1510a3e0d0c0ae45438a8a13c42a1508186c60e0a83fc41b089d) (ReplayFast.packedGroup 6 0x7d403292090b8207641269261080210241e48f6524e6016c7bc8eab012a10a401880dca4e7475c93083f51ec5475e7b2927300b649841e48f5f00ae01940f892091ece0ffc8eb529b84724a663008558a52f14fc3cd884aa52b19e47b6529382c20b0a948c28922f14a3e10e8578a51b144422951db883a476a945c5670c614a2630285598136088202bcf5724c2015c2048f6680af49841e4927322e23da402b8f5f102a43dc7b383ff1ec216047b985530ab20c340bb81251e0949ce93092731ec54a1e2dd858f0d0617c2942c58f0be14a0e033808aa503109c8a6527f86e60cea93ed0b1061549ee031808aa4f314a43965277915a155a93ac15702ed48fe16e814480af49ac02b8f6890bf149c25743a18a4e145a02bceeb24c20e849398f5724c2077c02b83c91ec6217c441914b1ee23db4164923f1ee50e8693092731e623d5c1e4808703be49d416491291ec63d9c782917107fe20547b090f7074149d61e4914b1ec549ce1f98f66a3a30ecc33c91d08ab300d48fa40dd8ab203728ebcf691ec2475c754527183e23d7a937c11f021945060189140a4db1aa4916526b83fa3d7a934c37102e5499e01f92658b260eb2931c66108a949867b391dd1ee5497e01f80670119473601a91cca4bb114c92dc09d01994966141810ca4af1a242f752558b7a484a91ec2870219475e01891410b56475a90dc8331019478603390b28f1f1dbc3e545598f1e1e4487b88170ab20e7a8ecc0ef1d5143ae875919c81b71e4406d51c7a33a160401a8865238343dc8fa51ab883a114a8cec5810bbd45fe2e283c6a29745c48a1d1d923c54506214914ca207440c8b8513d8b320eb288dc51108a1440e40d87cd037d439e2e381d8a16b17341e350b38b7e0f1a456c50d08a12286082919c9133004489e48938722486a445c5cb22fd1da638687688f270d343c948838b624782440c34f235521ee0c0911a90e31c6c28b486b869e42d2434c06f247921861c891c690bf017c8e0485d8e06404a42dc70d2281214e38a914a90a314dc8a148478ea6440a0aec15102b906460bc8190832f05e40cb418f82f2063a0cac1790329057e0a8815e82b305440ac415b82a2056a1cdc38907350e761c4839c87470e241d141c382f6070a1dac38b076906fe0bd81be837b05ec0de47398e1e1ce239fc70f0e7d1cee387873a8e6f1c3c39b48458e1a42ca403c70d21cd1c8e38687228e4b1c34392473d8e1e1cf23b6c8070ed91fbe40387ee8f6f201c3db4799900e1e62415c85310a12086429882a8ff3214c41047ab90a61eaa3b9c7f90ee51e263fc87888edf211c3b74819908e2062414c87b1051207e43d881e8f9f21ec3e7479590f61e5240ec89310391f8e44987e290872284421479b91421e6a3c5c8a10f15040e4508102904b228441246a7915a1a9a420c8ad10811fce45687f2812f22b404b47e5915a1f92241c871090520ce44588328ec722643b146a791021a9a421c8830d4d17ee43585fa908321a42fd455b90c2156a41ac85f0ab51fde42e855a8feb216c2ad4509908a14223f9c8410a111e6e4218508890720d424143258fea0c923c6c7f706491e2e3f9832482071e6c08140978f16025a3b6c78d012d00163b680048ed71dac00247638ec600123b7c76f00091dce3b98004a4a7018c90451e380be478a17fc39305fd07760c081dca35305fc8d451798e3245e2017c587005d46ce38b91b2a2e3017c8b847a180e21e82359c7190d6508860c182208e8b1c5c3a247498e2e1d223a5c7170e9507660c081d883af06040eb41b382fe06ca0d8c17f036106be0bf81ae83ab06040ea46098e361822397c7150e5d1cb638a872c878f0e4c1e3428b830a0a2a0d6c17f03591cce38a8732a13f0d4484f43ad87220eb288cc06f223148762e4921c8f8301bc3e0514786e6451a069c71701a544160399104a2470e448915251890a1372927c1f121e9092e26d85c905d24482122c2450656092a926c50d08a5492e330869a847f08fc19d5249812a03721d0c0350741491e1f98393099e0bfa922c599240142c61b790b0a47b041491e5243807e022a920c06503e247a23e6c7f90f9948fe3a086faa47b0bd40a242db85b60cea91dc061011948b62e1922ca47317f483f42f38b560bca91bc1450016022a88cc18105ea44628e8d1d10bbd48d628884e4a467060417385cb03ad47a60c091e887430e242c083a0a463431c1bd51a58b960b9c89044a989524692917c17b04aa06fa8f9c35502ed07060bd81c0a3c305ec8f9825523c148b63a086f6a45703b4042518980de060417a9188a45316ac1d9522782c204a287ac18121e948960728022a1eb0b9487a51e98b9647a2911c5ff0a2d488611c833aa23f0e24015911ea43f19bc89a51b780e246da24ac4950a2d48761c9807109b60f1a90dc049075944e629a913890df222c43752198792023290bc03b011d485610d82688fe322b43f88324a3d716fc8f552138d521bda908c1df0121483e2c785fd0d0618d22acc559076548360c090f4896f00ec04644b38966142c25b520b83fa02428f6c03b0115226e2de85f09017202c44d805f23d9482601c808aa40f00e4046520582da1144901c51109b948061c88045075947fe174830aa3fb0abc151833aa3f7149c2ab46218bf218828fcc4b90df546de2df839307e2)) (q (ReplayFast.packedGroup 6 0x1edc4548724a8a711e42ab545189ce155aa27c06b2315513605d815ea8970af4a24c11b22ed511e1bc8172a88b010c11e81b2a88707b48f442d98b2e501a16bc2d906320b5a083c10725ad51061fa9266a87f018c894543d899e1beaa1dc54f0ead50e614b8194a86f43dca19543580c21142881c05f2205220e02f8882a2e7005c8b951038b72440aa19c581073d0f8e1f1913ca8630f8c8915109a2121c92a14c0432851504e2c79412a85f0fb4229542d808a103aa15c6f3060150a62cd823d035d50660309418a84f0f248fa51c187924702a12c0551012455495e5423a81e2ef405c8b42a437486c1cf54218afa07942ef541f8a4a0d4439252b580e64ad2a0ec7d71001506e180830aa833019c22852bb87a64aeaa0bc599007e0fec1d654158726113aa09c68f0be1504658a8a9d018a2b12a07ca93156a0314555540d8b8217c2887d10f0c654f5e02393d6a81715bc31c54098d0a18ca31dc0490c750ed602a83b4a80f17f48b654058b320fdc1d65403929a243405c88c0a803159c31c53ff8b3e12d29fecac516a602ec61653fb807e00ec25753f98b8207629fbc80f07454fd61c9845683270f240c9516ba2d602129f9c3e907ce080a463c0bb118d214e296835710a54aa62e6807325514fc6062815ea7df0e5c1c984dea7db16642cb84aca7d714749a7526388ee0edc0759262a7d30d8c16893e786fe4f963f487fea7c71c6c301c6030a2d4f860c1818104d14f7e28f9310a7bb04ec0a08022a7b7121427484aea7b3073410153d785764ed29eac21b04dd4f4e31486230af14f4636286cb0af14f3e29a9301226e14fa9e6c07d01f9422e30e861321154f2e29985351a054c061b59300a793147c9e090f30a7d4f1e28f93c121e615029e2c54301f24f0e3cc885484671444270422f84660c4c1175235a46a115a9e0c34d0172057a824c3790ebd40de81b8e7d079e41229dfc1c504d94ef62ae8567277718e434d508ba116177a9dcc35d0e5d4dde2989376a76f0d049bc53b58b3e06ca138c66f04db09c4198826ca767174410453b180da0f1a42dc51b2212216a9d7c753275b197c1bb874aa7571b7465c53a9a10e1cea9d3c18704554e962e581d6a747147440353a1841a22029cfc48d02194e7613a833aa73701ac0ea5399a41a11529cbc5d91fc54e567d387271f554e4e20e80a4a64f043c99351d38ad2474a9c8c5210e494e3e10692dca71b456484f538b8e0e4c2c39d538986220b429c3c0bd08694e16190829aa707191c39c5381838a09aa9bfd21d08a94df62cf859b0e654dee3059378a60314d49805379841a08c29bbc35d21f14dd6290885aa6e70c6414e43c5878a11529b8c32105394dbe31e873ca6db04ac262536b839e465a9b4c76f10694d9e37586f126cb18ac3128578a66b14dc99a536386ce1cea9b0c5fd0b2e18c29afc4650cf94d7697c84c4a62b4c5c33e84fd262a21da9adc82b11294d06294835b0ea20dcc87c87490e96189c9a0533786b64cda9acc19905794d5e323873ca6ab0a041605353a18a1c8a9a8c1cb05ed4d3e1be934da14a1c929a5c5290e5d2086410842ea693176438450e18696438439153378a524cda9a3c1d7220a19a422a53458b8e075a9a1c65f06ee09ac035826ea683170c398533fa1221cf299ec287267712240864f8783c23e1a99cc77f112d4cde3aa9318a66b1b6c39d53338bb21a02998c3510a4a182c392532f83320afa996c77b0cfd4cae24284dea6530f042bc53278d6a0b02992c1b705a5332636e8cc8a6470cbc1605321821e0b0a98fc06b00454c763239316a5cf1584973531b88ca1da298cc62d21f14c5e455873ca62b209421a5313a1221cea988c11702b94386870829ca61f0b1419a8242976b187c5da530d8e0e4c2e3bc88b0a613124c28b53078dce1cea982c13505a94c0e1b593018dba1cea97fc2910fe14bee97d8430a5fb17040eb52fb90521eca97cc83d1169208641088a6a5ef22944148434a5eb1ebc3d352f38b324bc612082190c614bbe25892ed895a4bae024913ca5d3165c36892e78ade18c2972c1c504d14b8e2ee8e90a3c3165401e81aea13b0fd48f0406980d24272970c5b9037d4b36966833aa26701ac899480b88ca202a96fc5a107ee4802875c06b21d54b763f887d104614b6e02181aea58716548af480b90160e7a930c047258507be2c69260836307bc0d852d986764b5e356828aa553168402592a8a5ab076485881daa5a701bc17281daa5a3011c2cf82bb036147068e08784a59f088419d52cd8c0a0882915c02500a248aa965c1ed21e94b2621d92c78996145a8ebc25523ad47462d391d0a56f164c95b52c58892145a961c1f90b2a4b0615981b0a57f16341cf52bd879e0eca95dc5b1004a03cc8b352b987924aaa95bc3e707594ad62e681d8a567154427752b186a6434294ec589006a4a72957c8110eea065292bc5bb24ad4ab601e808ca55716348a990ef23e94aa60ed81d9036242c40d752a78b4206c2952c331048d4a8e2028090a54316840d741ad807a06b294fc7bb03294a7640591f4a4e700f40455261806e47d28ecc2e501d644128ebc5ad03ca06fa899c2670b8e445a875c26721cd3de609c80229d5743ac8a0449586e20bea06ec49f0929015e02b8eea812b172c899405780ae01947b291d703ea48248ec805723ae) (q (ReplayFast.packedGroup 6 0x182c1a2835307061ff484987250a3214842928ba1024a0c2c0b582812441540e1b18c56aa030a1435491e9824a0b1285cc35321a618ac31290b921be039c8f4947302ee05a485d54ff86ee442aa7ec8a1028953ee142833aa9f30e9436785a2a9eb15842ae86fca9e3529c16254c98cba53c4a6485e70bda178434a941529e953de19d90d3043215e2a7ac3530e2e0de486994f3a9c21d3410c85790dd60c2aa0ac395282953861a994e0a9e311dc34e5449a17645da44dc0190289161e2c394490ec234148838c610c1633d4232889b060632fc1b4837928c6034c369863d0ed219f4189831110ea1f6c3f294ef84ba0b5406a9287825605ca44dcd0517ba17647f1858f250e226c3a254ed80c2511aa24c5870ec25122a75c1b71f1551266828cf50c2e3faa522c06503a9161e2c387610c6e182c1a283830ffa424c39087250d6a14642909449060606640bb8353148953a60778ebe948b29145248125058a518c06982850b8617f437e85790b324f6aa24c3530e2e0c2c0bb828106e6518c19d90bb23fe08dc0b982c501d20484a2450b9842a0d4c85c82408b0f0d143b0858707061ff48498feb29ca52c4a73c6191865539662094bd1a61538e8838717061605dc140837306aa518c069833b23fe18140b994d9813e08822c3c34507920e0c3fe9093220e161ca6c47bf89d24caa2c3c19903be0d4c111931f1fd609141218f7302ee05840c182190b0e518c06982c50322170c35a88610f7e1c8c7dd880f0a420e6aa6cc3c929b20c2c164837328c6034c8ff8173089a03a47e1914b00fa395c904808b034a0912a70c24329bf0a8419d54dd86f21d32a6dc12502d553667c5923328c5535e0b082c4a9ab19ac2bc54cf854209220d8ccb3193206c430594cea96b52e439254ad8dd615e20d8ccb3176652d4a568ca719320d140d88c4f22561ff484988010f9e1e54290872528be53542e885ed0d2a1a247d08fa9179e10ac03e80f504aa07a2a6ac65d2991534e095814ca99311dc34d41b1a992197c1bb834507061ff43d79093194e085486f89c713961484a26872316e21ad41ac852f21a2090c064809902c206c4244869b096a0fdc25854ad99661d8464c8cb1068a441c62794ad2255534624384aca93f187ca4f54b599662ecca5a860b1932533e1a283830ffa424c3928521194d53361b190c4a96b32cc64c8345296a32c4a568382a997427c08786b5096552d664c94b529933034a5e8ca6a98f197ca62c5ed0d3552d66538c99068a52d4627912b0ffa424c3d789c713961c5c290944d0e462dc435a8359061a0c1ca6285ed0de21bac16f82e3067608642bc819d074a168aa62c30706e6530632e874ca96b197c10a837704d64d0ca5a91e9226952d610a81c503da323c121836306b2329c1bf8b710ffa1ebca2654ad8ffa424ca588ca6976734246a48cb5068a52b45d994b4a97b0d149ba888111520c6c4024bb38f5e34d4a26852f176552be1b8833aa95b3524684875b295e52b4a5ac7fd070552b63058d09068a424ca568724a95f3ebca5a8d09068a0e0c3fe88010f5e424c3e794c1176652f42e885ed295e0d540928bfd061601f414081eb2987061c16254bd9a120d14a5a83830ffa1ebc84994c1176652f462293751a695306a268d34a97b0d4c684834507061ff484988010f2a049469a816b0a421c8c35a94bd297f0d4c0cc931f058952f60538bfd00fa03f422c86a0a977427ca5cc8a9296f1dfc1c154b59a8e34241a283830ffa424ca59cd352963185c9c854af8d6a1c8ca56c5211a6952ae29293c0a953211429290d92781529e19a8248a94b18647f554a380fa0532a50c1350299527e05e8230a93b09743ed87faa937058415e54998ca619642bc5497a92e05aa24ac2810929525e05380f4a92b11dc34f549383320822a1cc353034e508610a8242a7d702f49e646558caa196c2bc531d86da4c72405c46b101544e63879138a6af16b4a10532f868a4faa8e8c3d123a13aae1eb8eaaa6230db49ab458b8b1650e295ec05525794aae1a49310a47f0d4c99751db8082476a8ebc05323ad210601b92aa8e23042491f46a78e221a9a389c7131081120e1c784828bf71c4c2fd48438e22210a081c1530205025e0aa80968edb05543b65491869a4fc2983c36b260d51761a8945ca57f00dc95f52e180be4b8204ac4d3012906c62ca81b0a14f0d14853548fa18a453aa46d01b0e064062a22c59b2889041e1558106a543012c95053b98a624ee28f0c1fb23c1499e2009266a16b01cc85a51a9809646a2a45c3770cd6072486f54898a3611842a05385a70a08aa9f8c52327e1521e28f83490a7e43cc9ef5485a246491412054838aaa11f2a40c12302d54c9e1a885250f5e424c0ae9327213d465e0e29196a60f14dc983547f8a6e0d9c36d93a9070551f61b98748a8f70d041bd508b8c36422aa26c523289951e61ba80eb02e551de2e484d5078d51d629a853ea8e751cc2bc8719050a42b2a39c1c90cb6437aa38c761220d51be299851f0a7d51b60a19268859b424439e87390a020b343f8546b88f251a6229850d0aad519e29f9465a26e1cea972c36f25c9518e1bc8748a8c313cc27883670db64d7439d545f8cba034a98fc33506520664121409984d609bc04c931ea8bb14940af545b970a02ec673545988ca03e2a2bc15f28ab) (ReplayFast.packedGroup 6 0x56a6316931eab4f1194323867cab4b4d1c39c55a388b203f2ad0c1c904d55566aac822aab3f0664122513599c255dc5228f928cd719ac89a559d8c3634caacdc0bd1a6556663058230878b19b401188990789565e2328d2890e7174c32781950eea21caacad51b09bd564e20d86630c115076a3d941d276d56461db840cab1f0ceca2386058c0a5362ac6d23128994db6369936cab1742ec3985519a43e54642e5826aab13067c15e558786ae3e9c39993d10cd63ea4a6e86750b7a3e92ac2c187057d560e1bb866b04d6172ca6e5545814e092243dc87b2a8a5372ac0c379268a21eca6e557f86620922abec7170e2a3522abdc65d0e9555e61a1944caaef2fec0db8c82aaeb01142575573876e1152a86c0eb2a1a51e2ab8c18526592fe65fc94b117d9348622f8d20aadf029ca2b556da1261ebc292945d0e4a029c30592b0aa6319bca98556788b203eaab2c71b04320cea166c2cd04b155763ad8faeaa47548c07d554786a60664aa3555b8256511caa4c0e92a91551e15e82c3263e1ad43058720aa5714943925347864209441695225850642b285cc52506a2554c0ae489981ce48920d8d391013206c45d990b91132556c9a14899a7222ecc0d8809921721c5c1bc93430cbe44d423b8898a68754ac61242cb85961e2a85cd3431416197485c94dca6874d0c65f8c612a8e2f740db8477268e3e02aa3c3790bda551aaacc18705794d1e9cd9346aaa7436484f55418fae1ecaa7cc0d5288d4e46aae8bb303620264aa994f902ee1974a6e847706f21c5c1aa93912a820cecaab85c9076e559437e5557a0fe536422a554186f2540c1a2837f0ff61f9432e94dd10f61b4c23b870d04ea555c1db8455089e05b428884e909bd4e46a81834506fe1ff484987fb06f21974a6e887b08ee505438695672ab217841a2869b2a8e55043059390aab31c5c1aa833b21a65562ab5c1250579556610c865d08ee55949b295590af1559e1aa9566aad30324011556784ea0de438b90d30fca1974a6e887b0da6540cab386ef2aaf555cab15567850a0cd423b94150dfa4d941db824320fe069c2bc55658d524642ab1cc7b260a315aab0c6b50e45555e7d48d9d1f0209443f855558a5e42eaa4dc353046a526aa7cc65d050253743698477282a42e40bb95552aad42e61b982810e2e0d4c869833b21720864a5685e78bce069ca7c5557980a44ac99c9556aabf046c0908022aabb554c0d88bb30e2e0ddc32f955d243e11dc8868899a4c603aca3c845308aa05dc28683bb06aa04940a2816b00162262a7fc6b50e0d4d0e32f94dd06ee1c5c1a98215215a53fc86f90d326860a142e592d50bda066485f931f04124d9404490bb02d245eaaaed553176602640d8955b88ee197ca0a921f05020ddc075947908a60bd409f813902ee107413983552a2e060c011812103560af2aacc5e70d355556a5e83830ffa1ffc3d7877929561c1caaa8ba0aaaf1c1caaac6b523230d548c855538132553aaa8c353066a0a9c120554f8ec23ebaaa6c6cf0af1552e0928176aa93038c011487ba31221ec0359446aa8f06641008209010e21eaaa2d13310f6550e0378172aa833354639953d17d954fe09a814aaa7b06dc7c0553b866a0cac9475539866a0cac15f53f5872a4fd2359c2850d6554de15f82c1008e06baa9ac985131215e2a99c7ab100554c61bb910caa5f0d4c092852f02d608f4161552d88361822996c28300451c4699688008b0f0d4c85690d3050a15e204cc1b11766161c0eb8099184a1c44a95cc612a434e8467a545581aa03d2434c34f0a4a5154a554711984a0d3c67a847726ea229c3da93f117160d5432f94dd01d6498ca3c845504da01c4125871123fe21a40f682c481332ecc0d8858703ae548404c860b068a0e0c3fe87d321261c9428c85210a4a31cc6198ba1024a4edc1aa9529814e05aaa93d4290589549635a82c4aa031ea40a654ad8de252b2a16c1c701ce09b204cc1770cbe54941bb871706aa026418185ed024a14bc0b59135113202240cf950081330ddc38b835521a6197c04c868f220d02661aa860b068a0e0c3fe87d321261c9439085190a421ad45248c33024a05ac053942904620b141058281050609ac1378099241a46f4a1655258cbe1a4c06955238efa200aa90cbb30362161c32e84770d360e0c3ff87792a3a547e36994dcaa3b1744384551b8a22113aa8cc26b29e609baa8bc3550502544aa80c0452a02545a44cc0cf231e22640b95517a7b6103c2e486fcaa2b086c139551386ee1c5c37886eb251d54460228414a51f434c947833aaa070d94a81550f81aa511ca86c26d2a1304ac0da82d6a9e701ac0ed54c9a18e0e0a9b3cbbf297a2fb20ebd4c903ae53ca85cc65d06e64d9c3a641d783ae1a3c32e8477140e282c1a983790e9a42e49b3830b033205dca75944708aa0edc1dd824b0e2244a416254eb81c603a40b6918b2a1142e632e83790e9a1c5c85c94fe83af197423b91070e961a7c63083730bda178465f81d729d62f72a85c20b049153cea648a07141611dc32e869b0bce17b42f0871706f253caa82c30b29fb066410154c9a992197423b941506a61c5c1bc945f0e9a1a3ca82817308aa0ba48ff83b70776092c0cc94fcaa0b0d4c86980e301d203ac0b69505060606648c581772a13080c04480232a0f0a0c08d933aaa0b)))) (q (q (ReplayFast.packedGroup 6 0x3bbab10c50d08ad587e34a868908a9550e0359542ac3b389470c80ef1ca1584e0329612aadf06641a983512ade48fc15e86b5021e427c86c90aaaadf14941a88335263e42fc305956eac37457c2f896198b7a1d32b0bc07d1c9558561db844eac270d4c8f692090116069415e95d3866a0902724c19906a600ec01c95d29c833904724539185024e4418054ef86d2191c9c186dd115e22c445990930fd21f74b088313062253bab08d4b119e9583e19d8515014958362e5806b03b1582e8759446ac1318f422a5607880e17d2b02c46b0bae19fab01d45d070a03d2b00c36d266957fe03e8d5eabfb0a9c19d55fb843254b2afcc06b02e557de09f95f3827257cc0bb55f583aa4e6caa155f386a657c48bb80230676031c28a816d014957c61a981a502420af2af7c1b71c89556e064955aabdb01fc67555eb80c60512af4c5c323a61be2af3c18f1a0d576e3f482d6aba308540758268ab9b1e6443f523780c648daae1c00b028955ae0e8826aaad31c642c3555b86a60584063932d0579551e85f80c72ad12fe675b8e5301da3bc2127c011019907a6104820100ca462a0c7cbf9049e063c6a281e907061fec848830319c20d8caa38d490dba4e0c39c8c830c7a444e10a83752225551e1278761220e063caa38077049e07a45fc876101a618f46a2838310021dec18181992b6e34cc10184650ba219faaa3c24f031e35141c188010f2a05dc1a98d3308ca57a29a8c13f26a1202e53d8a77021e048408d955b029107a6127818f17f601f46a2838310021f3c3b08e570bb202447f181e903d610041fa84071f763f0c7e8858d006e202aa42c6d30c7a1ce29a3c2d524fb1f943d24bf9849e553a0c7c18f042a0d141a9934706ce2fe41bf87fb0ffa4244849927d03320c0c121860b2bb549f69a3873524fa063a5fcd34706ce0d140bb8bf9218a0494aa35391a4a6536a5fcc345268e0d9c12783810ffa424c39a875d031e05dc5fc939100fa398a9c8c35329b6494ca3c4bf9868a2fe29a3c18f042a05dc1a9828d272257440cc8243290a57320c7c345049e05dc1a9818f06ce0e043fd87fd2122424cab595c303320c0c9a394b12bce31caaf4d57701f9579ea58938319a94d1e3f2909106ce0d143868c8119be4c0c36e812509e2140439c8723268e1ad43f882750589570eae1818eabcb14dc988556b849e063c39a87bd8eba3eba0c7c17706a657440cc818f05020c0cab5418faa06093c1a2837b0ffa57440cc81df051a4e44386817702ae0d4c11187611b6e3dcc09294db1e2a0324019818f0f7a1e7c08c81010f16082cae6913d048557866a385d71a49574614693910122093c0bb83830ffa424caf087612ba2578e03f8e56abc3093c185954eabbf0dd485654398c5650e293ec75b1b7649f47d755db8e4a13c4290873b0dba3352ae6c3530486182c1a283830ffa424c390852f024a1ad425a84b3090a13ba127c24f2b8b0854ad7c3752b5d44d606482408597050c17d424f849e320c1b2867302ee088c14683830ff620043ff90910f2a1ea416581df033244d439a875b1f5e0c0c67086dd0e72559c03f958103e6576aab3c63d1cae07c40fe8f8b0d3e0954ab35135833229ec53b83532afa352489a828106060dcc19d8faf057a526c10b81210236567c011868f0396080289ac19906f221ec89a958180ee01fc10185ed1a4544d61bc819914f629dc0a6812b288e34cc06a80f501f6029c22f865d2af6567c691874d0d1e53aa165c24f070620043ca817706a62fec03e82cb0e6a51fc3ad8d3f226a51b406a80f52aef029ca6d5135861644d473142cb849e2fec03e83830ffe1de43d483532afa3524165828106e60cec10c8373050229ec53b8353029e043c32e874d0da652b438381a72a490b2e6a49577061656047c0424f85961cd43ad83672b9a06640ef83450ce605dc111828d2b8a093c1bf83c90bda1fec84895db9ee63f8c2c181910f7621942ef85a90b4e1ce2ae9d0bf066a0af2165d5cd02ee0b2cae2c30306a60664140956a85970a349c8824f82ee5734a81834506fe1ff484987ff0f5220043ca870d06a60494a6d9547014e0324ae9852118e6344c03f80f501fa0354aed8e571b6e07c40468f8b00c6093cae282cb1e71576e3ad94d3288d574e39287230c161ad4a5f55cdaba6570e39a95cd2b8605dc3ad95daabbb01f472b55db80fa576c72b54db8a5e536aaedc37106a614bcaecc12502d6494c90495d780c205caae9c28d27220244ae695c300fa574caea875b1cad57561b986f32981574e2778e52aba30a041a283531a4a1c5c1b9833b0a5e04940b58d13046a1484ab082c4ab9f0dccabd55cdab8605dc5e383652b9a257c4b0828106a651fc297812517ea05ac0a1946d090a03240869548ab9b05dc1a9828d27222ff45f3807f068a0decae5c8010ffe1e543d4814d0a5e0494a2ac12b02d6511c0539454ab870c2cae155bfa68a56faae4c52108561c92ae2cccb08be3352ae1d5c52b85571e88d84deab8b1cd4aae55c3851a4e4418580911c96570603e807f17cd56fe882939b08a9390672081e31d2156f61b1837eab7742ac84f95b9821e5492adbc37910f555deabb8ce0ab6b0cd41624bb3976601fc69255b3868a1c8aad8c5010e75526ea4d833aab5f198488955ad9d7e03b477a55aba46205629c1c6dd2705) (q (ReplayFast.packedGroup 6 0xb0416183370506010caa4955b019e027428b84d722361a3422b5645857a167c1605061a0c203f2b21c6d309c9590622a844f02e20282b1dc41d08ad5616323963b232a3fc26b4c7d306aa56141158d692527061c949563f910233d2b1ec07102895566a6d8355014e0584aac533baa920a0c99d563b8c32191c7f590e31fe158e635a8c2518860d1489587fd21261c8c2908c32a6a30dc49a854af850252baac2c7d32b0a1e2ab1bc2bf067658d60c3820b045958ce3d48148ac6301f45fd562f86aa55dab16cfa11f5219e47d2562b8c3631cab14d54104610b361b687db0599589e1b38380ac4b540c1bf5623837606e49b45619a96230cab09c07d029d56961b490910fca56943f8558584ea5614115561180c2022ab05d0a5213d0b2e14082caabf311ac07e55e78bae1a02ac5d15d032955a60a18172aaa70da41b68ce2a937554ca5540a18a2a028420d92cea917165c2c886969c4f144c28784ae854f03cc713418f86a6063c38a949b02ee14c4ab493b90e6618bc3168627054e1d7c1bb948b2176161a153c18f06a605dc29895690e66189c316862f2772526c0cc8715054e0c0c3af95b7209242ec86991e903320d4c1428283054615e40b595470192031c10194ed004555a6366818eaa8f16ecb0c5181ab3e01048c0531588ca0db4323931485b3198c16c52f5870a03f27c3d2f5029d093e9048039049d390e7218f691f0e3952721ce4303ca079c7ab5449827e04e4a2454f3876e137aa4dc2a7031e1c541a9830b02ee0a041b8833b293608e4a6d549b831e05dc29883532ad921fe3cc887f0d010aa623b8e38854f063caa38177054e1c5429882a90e4e3eba154c35329e6526c19a82a9048553ce1a98245057605aa153c5310e2a0d4c399958b066a0a9cab482c2854f0d4c15394f2ab170d4c19d8237057d55be38a946301a6170cac5487990f22002aa3d5472ade4122aebc0ed1c9555be0c781770a620d4c316956d8d9a1ccaaa3c331065e063c1a981770a624ee49bb95472ad20af2aa3c353057653ce11e816aa7070da49c152218e2a0d4c29893b926ee0adc152922102d5538615b816aa9af49ecaeb808aa85f395c7c581e11ee539261a982a11c91390e71d81e31c854e6e0959478a68b0d4c0d29134a4673e0412a8fa8a21b1d2c3a4866329590b6633493d082b702ec0ad4191a85e115a0c7c19106ea063a0eac0c70149072e1a8944c831f06441bc819106620cbcaf3818f1a12072c88682e1197e07540cc86dd06a6090c305824102ee058416c4b8b8ef253fa0ead105197e34245ee9233268a4e6c0ea8a4500de01f45c552d59a121d6c91ac6dd1fe944360c88331065e0d4c8868199057a05dc0b090be97172e2c91a8cfca21b063c0e58bdd2c26585a855c351215538e61dc84548397063c684819106620cbcaf3835306e232fc0e58199217e05dc12181610c161b7416cc2c519ea1ad429091590e3d072e6308bdd036e1d6c7c541c7a6ca54b42bc4191838e072c0c78a071416064410a83531c72171ca7094f328f215840d392d300de05dc12182412a8e0b64a6b4e39a21a06425c5c6e7026a38e20e3c18f2bce06440e5956d0e2e281c50592d5215a071caa3956f171555b60c8956d21621bfc6e7556d83220854ad7818f1a1232fc1b581cb036a064410a95e71a0a55b4137863d0dba1ce445788b121261fa4b08831105a557d688c94dcabc71d8406954e18e3617f4a7055d18db63372ab4c161048153ceab4916ca5ab085438b958321624b54a79806f288d55b60758190a9df0f347375457889a138a9c8c3512ad90bde14082f6839757440c8c18f039606441a99391060632fcadb8d090eb61b74a2b95f923163fd2a2bd1891fe94e4695a92332bea0b949c88d092c1653729c8cbdd00fa1cd43ad8ff51cae05dc36d806519fa47b490484e50a1605aa0ebc07f029906460c78c61039606440eb81df06a63e2c0db8cbf02ee01f472b939105d2575ca2b817683af063c0e5819103be579c3ad876103ae33ac04085dd0616024472a8e530d12477498fc6f329b906460c78c610396579c1468bdd060632fc98f819129de02646848ceb29da578aa77c19929de34148ea96248323063c5ee931f03963184af3828d02ee064404c8ceb00fe588c72b419197ba0c0c65f819929de34140c89625840617b4afbd5e319d506465ee8303197e05dc0cc81fd06a6088c1468f8b1fc63dcc0dd858303221eec43285df079257da98fc19906a61d6c3b0962502ee53b410185e30bd21a2434794dd263e0914ab2816122e61aa416254ed80c653b2b12c18f03961d6caf3876103ae06645038a0b06a605dcaa395652c46080c2f185e90d121a3c2bc94dd048a1aa40b094beac470d4cafbc08d0072536aaa3c3350506551aaddc3512b7557ce72b95439e2a051c79c545786a64824a6d544b86a21494a2b4e97aaa65172724c23706750766ad68e568397063c1a98a0b140e57dc0ec81991c920a040e582bd02ee0484a254e49831e57dc0ec81991c923a5a0ecd5f52a860a045038a0b03b2172caf982faabef063cb118cbf05020bdc5038a0b2bed588eb11819903fe3926724818f140e282c0bb91d5289706641a9944aac47063c630953d17b9556eaa481728f7f1efc37e544baab642fc19a944a9d2f08242e09543222d38967128e9701e6) (ReplayFast.packedGroup 6 0x1a3ca0e822d01e603b40c38fcf1dde513c10149a9861614c41ab8a0b140e32fc68495ed0dba17b423b86cd0e661a144d48cfd0df604d47e78f3701e205b477942a9934e04c44c49553037205dc298818f06ae1c540b493772772182c2cb86c5056e0a940b580a72532507419d8a0b140e57b40b893d329320aa24d3c9890262554c0dc81770a620d5c4d38bc70e66182cabb941c978f1b340dc49a78a620d5c65f8d090d9a1ccc4d394db024a593a4d3ccfd260e04d4a8088b0931305a418581312aa606e40bb8531031e0d5c4c48985188a309460d838328fe1b743fd8801187642443ca873927061b3431e8c4127721ccc349868f1866269c03f8c2f13530edcb0a964108aa1444150816d29d613924d3c18f2aee03f407a845f01aa55cc6174131837205dc1ab81691352318409888470e9e32044d3838305020c0c4008bc70f9e01f42ec81eb0d9a0494a6149a7837204c41ab81771352211c3a78c81031e301463083410a6205a462b95032c4a56dc3fd87fd10021f943e9877b0616269c8ae86cd29b60494399962b2c9e08c463d83210dc2558a8aec0770a620d5c05380f302d60accb1582030ba21a024d3c18f180a31841a096250ffe1ea462b81b902ee14c41ab86cd29b60494399964f294231ea423c53126ee55bc2fe80d28263063c6028c61068205a4642836706f620043ca813106060dc45e3807d28fe31ecab480d501ea02f46394131831e30146308341190a0d9c1bd87fd104a1f4c3fd87e5212226ac4d381b902ee14c41ab828d18ae211c0ef86dd0d9a1cec39984fd09e2182c63980bd046208bc21b8321041e00dc2c682d5032a04c4096915c908f0c2c0b441b982d2063c0bb81b906060dc44238c431906341c5fd8365068201f41bd88010ffe1e543d4962f26cf03d406a8a75a9a605ca423c18f02d206e4181828d108e1cd4a7180990ec20244ae095d523ba394a423c18f02ee05a40dc830306e20a041aa875b1b760cec105884714ea395c991c07d26cd29d6297837106060d54aec4847ac7e30920dcc18f02ee4c8c4238c431a0e0d04a81837b10021ffc3ca87a90372348c03f962f1017053407a812b29f106e60b4818f1886320c1068d070682540c1bd87fd0fa629d467087fb061656dc1aa880b03715156a23845511420edcb1e480b9886341c1a08c83041a202cac0876094eb061cacd822a90171f6c1bc871701a636dc6dc863d0fe2097413a80d506764a24ad641b9831e341c621834106f61fec3ff87a910021e543fe87d3190606e43b085ed2c5e03f49db84590c16197434d41b98fb6320c0c78c43041a29e453a81df02d20a340698e571b6e3e2c6dc863d03ee07f43f881b904ba202c7b98fe304fa035c78a85830066562a423c16902ee4c8c39a818f051a026442395cb041a0d3ca90950306f614bc3fe87d3293e515403f8d12a8ab572c1a7837b0ffe1ea4400879506aa053c0a6810f28a9559e1aa93b3024200e40b5552182ee063c991873502d20a3404c88472a42572a9d9d4ed01194c8e0c7816906161d6c99195532766310c6a48d0719c20834387834106f61fec4009091059a1e549c18d450c7a559c03f8d232c6f17b4a4a53b382ee4c8c9d9820d110234d40bb93b3264608344408cd502ee4c8c9d9820d11020d3c38695530eb605a4185818f1b6e33d41c187fb0ffa424416687f1212618f4323827529ca0d5498184f10e461c9435a860b0d3207e48f453b3a646554c3ad818f06aa3114612963918361b741c1852f28fe1fec3ff8c3b29b6049484887792c9e4e0c39c8c410c7a1c242e88698a647063c6418847980a3184a5e8c728f0347b4904816a82d3211c0bb964d02ee0d54423871502d20de40c78faf0e9e14c4b2893230e66182c3c083412a0651ec3fe88011b3a367c3e987950ef658dc13a878b041a32049d98c728f030d5429887330c16318465f836929b604948c880a70586593c13a818719fa08bc37081350f021f42b28c53106aa30146128c1b06ca0e0c3fd87e50d9a1ccca6d8125232209d4b278c3b260b1b84982564f890a12d425884e9248905a60bb88472c9a05a2ac4c0bd1d6d4be697c84c0a5270dc486995690142552424685169ad30d54090958882d34a4c0bb83551f5e211c298964f041a1d7caa98169068251ec3fe87ff0f524c8c3998d690d26029c7d0816b01e6043c0a753238d9a211a0b4c3550a62593c3af818f1416281c6848cbf0dba1b3467a8fad017a1bec759816902c24c8ab27c75f031e3114612947f18761b34399869318663e8422f8c2f09d23e8a949c177031e211c6028c8518c20d9ca3d87fd0fa61b3429883550e66182c63980bd1d664a4c117564d850246463669190a76702f430d8465045e4f3407e8681030e2f1c03b93b2a1ff1ea40a54847aa9e55747d7964d21fe211c1b2818f18860d041c087ff0ef21ff41068177108e0d0432e94dd1ad6566c6b44d6b8da653fa6b4c7d30456061c6b482c302c235aa87fd64d1f5e557439a8177051a06c4ae5820d110219cc32e94dd0da60d3c106870d06aa43fc89583650ffa1ffc3bc870729b61ad40538d68ab970d540c78c25185e572c895564daaba1cd40bb8355051a320c63081b118d20e0cae5c07f2b95592e96e92992739592605e9458a653114c22a841b2651591eb2292db057905a61aa816902c2))) (q (ReplayFast.packedGroup 6 0x5dc2988357013e063c07594790cc2538c399869304da3bcc1728164aab3115c1db847caa3342ecaa7515d868208c2333c53106ae457433394fb0e65199e1428335065e1b2c3af86672a31554e305822eaa9f0dd4ad79197039254eaa9bc0b91d7d548677e8ed301da39eaa87c2c1008e0afaa86d0bb113153ee0b0942905854f5e0b593d71f4d538e3668002a94b004400380cea8ab1bec815539990a6000a9b5c3570d9a4c8e2968732a64311dc2f083b9081d4afe1e492bea5ab1b6c74a5253984a3114a3f8c3a9ad7082c31e826e976718f4af1488189e613120d8c3bd082504c6067816a81331ad49904095841609ca001c18f0362000c18180952c624c8c0984095831e06c40018303013e0254a7187610cbe53741739196812b06c4001818f0606027c1b7875b1cae51e49b594d724a600f401f86371d7e3dcc7dd8feb045210b461940038362027c0c78177000602546218ce11a0e0d8c03f947b1a461ffc3bc8099220e1d8432f94dd06160d540758d6b232e11dc0f694548133063c6218d0706c651ec3fd87e52122027c1468bb30dba1ce431e950c812b06c41858177051a22043b0875b0e6a026404f865f29ba0dd41aa818f01d651e4ad7919727aa487419a81ed0a5e536c09280cf08ae0b140228511012a12ba440c09f220e06c40bb8003031e22041c187fd21260d1404f8355061603acad6816125aa4e64a5e8637294a34c29ccd61918814b56ad78661232e0cd410e81f303da1a6416285970c71220665f95ed25aa1bec0cac4e91fb9000e0bb809f00061d843ad865f29ba1b4c0ca8ce11a0e42043fd88010fca1e54b17950f01e90656001875b013e1d8439a81770362063c1468099032a0e0c4008795013e197ca6e835501d651e490e94db08aa029cad14195984a56bc67a820b1101000e0d8830b03be027c1468e5703e207dc0fe8f8b1ee63f8c2d68583049a03ac77a8059037e1f143e387bb0f22065400180dea32f03ac8cb536bab5e03aca3c8661043a09b43e092d30d32157431c51978cc209b2779d39904d921f62b785670df906c604f818f02ee0d540d8828106de557438b833b1f5e3bcc43e4165a9f60a049b5836f06aa0b04090811b02ca0584a8085632a6e465c0b692e5067242eaa80c0231132086cb07487d90fa4792a7dc36f03024f840b682f6a9c31d6c6dd536b827e4daa0d8d54f03620cd4ad7809ea9a71fbc44b41b1a9a605dc1aa818f0362310c6708d0706c60d046d0947b06761ff410587d32ab106c6a69817706aa027caae87170cbe434c19d821b03620b04090811b02ca42ec44c8023288e01bc13641b1813e197ca6e83550e2e0cec10d90d3051a1cd40d8818f0d5253842b1855d2c8a1bf4090811b27ba22640b954e18d521c5c1aa852f23ca559c85d94e12a8e172c10354eba1121cf2a70cda1251d534e1ba809e9de71d0477954c384364e4aa50c1c504014d1e0c1818104d54a6620d91269f4f3e9c7af82291d6547961aa94db22bb0494b23513b86aa0aa413581c90af13de60e4826c9e6f1c6c8f24ef384c60be2333c6670cda15e2712c61f1a61301609f8f7883730cd4075947903722f1e037826890fb465c0b693be901703aca3c93d527b91e5e36e8ec685531c64a7d42a38082010c16141b984de09a40b4c5c703b504c603e8bdc813f06e41ab817729b606e438a82a906f20d5c0bb809f05020cec0c78531253255b204fc1b905520d5c0bb871506f2434c423874f026214c40c781690f2e0d941c187fb10021f6c3bd880b02d6043c15b82a30e660cec305820b0c020884008809f0146511c28b812b225213643a6863d04ba21f407680f1283a19f4620487d870658cc3ff480b82d206e41ab817705521c541bc90d3108e063c3cb838310021dec0988365061656dc3a78531014e202c03b887d0e66182c94c941d0676310415082030ba21a042328c3290fb202c03b80a702d206e41ab817705521c541bc90d3108e063c3cb838310021e5418595b70e9e14c485d82b50d8a1b2c152887d04060ceca2395470bde4a2406a93d10e9a03e430386fd08b25852405c0a705521e5c1c187ff0f5220043ca880a90fb0d5c38a86c5054a0cec04d928904421d342b3860722761bf23cbc169037205dc154830b2b6e063c1ab871506f2434c423874f0a621b343998bc700ee57b43cb816b05660a8c101833b0bd6180431a4797978e57b403b81b906ae05dc298818f02d20aa41bc871521a6211c3a795b70d9a1ccc3058d05061642ec053929906760a1415082030ba217acaa385790bfa17fc3a6851719ea1bf426c8465288e1a0406a879710f92f1e0dc835702ee536c0dc835702ee14c40c782a906f21c5486988470e9e04c465f83690d9a1ccc68280a702c24a6419d8275178e1d34369964f19fa04d49a3814c978f182c31e8bc708ca33d25e3c0fd2b9a19f24c4c3790e9a511c26d8454855306e40bb8531031e0d5c38a816905520a041818371067626243af8bc70e661a4c94c860102d60884008809f23da26a6b0e8e2501da03c475a49a781aa55a24c4c53106ae4ddc9dc929929c10aa60dc81770a62063c1ab871502d2269c154875f26ee4ee415b82a502d64a6419d816f2a850aa64d380770262262410681690616554c0dc81770a62063c1ab82a913520d04a3d87fd0fa62f1c399860b0d26) (q (ReplayFast.packedGroup 6 0x458665f8d090dba326468386bd060e45829a1d0912ca214049815161a05640a4b1886a92ac51df629791268d5b17248b0469982ee1f7cae88a071416000c64c8c610d324ee49bb860b0c5a188c3148cf5184a02f41a3820d04621f643be86c3228a52642f1869f08b211dcaf680fc8d331ab46848d070d3217b40fe95f68d330dc40018c990d7a281c50593430d32182c315914f11461de4b3581432ad2592c34f9499089a122c37684e4ac97110cb0ad1df1b9f1b4c383469986e21a64350966708ee5974a3684ef05d233f436d907a8d5b3184aa08d090e1e000c64c86ad0e2a0d749bb860b0c5a33d461280bd068e08341b88d9d2c963aca356cd0900060dc46e785e90bda326468386bd2bda40a4731901d0da21ab40fa84ef0dda0be26e7cc991a0e1af42978dcf06e233d4290880711461de4b359569224e596c21f869eab97117c07e55a183924512ac2c20d068e1e2aaacc34b26e31af439050cf8bfa0874867531ba24e22ae20d863490eb556422947df82ee1f7c9bb860b2772000c6848d05263633d42328875197e1b744558375042a5684183902a91573414630864711564e0a43ac1770fbe4c6c67a8a0714164ddc30593b90d6a0d74298871506e221d410a833b25ca0a1c07080e71132444498bc0c902d521d61b88d0508ca000c64c8d0902ee3184aa08647262e19f4278853710ea21dc98a8cfd0fb61f84053956902d60354087825d06264dc298dc1770fbe000c68493772772165c98d8cbf060e1b74815963129cf159c31a531b984a34249bb860b27721ad41ae85310e2a4c6c0018c99068e51e4095814319fa59ac446888f112a42443e987ab266a052c18d810f2a5208c298dc3711a0a342463086471fe217f4338965b0b8633f436d8ff48fbf1f7c0bb50e38d7a3fca116c7d30f160a441164dcda1c617f4b2b47df8006342468394e72636326435e8375042a0d641a5870f01d64b9465f830706d609dc6e695cb0fbd4c6e6838c99069634146848c610c8e4c6c67a54e79a0e000c64c834b1a0a3424612861929ce1af4390889d114622a43f287790efe51e4095966b028632fc1b586dd2c29539e6128d071a0a3424ac28c609c4b389430b94e69c4b38946205691a9924aaab47d5bd27ca0b5ab46c35b06755a2e2cd8630aa17061ca85568986e65a0c331874c8c8b19142e9867ead0f189c31794aca8430de438b90d32d0e43e23efc34b0fbe227414d9421229d5a1e313956ead0b182c12246ad8d5a1b42876d0ed25555a0e2bc94ad0cd21d32ab6c3512ad95a0627784b2acff1014103567d838a0dbc86f54eb86ce53aa9f4c27727d159ee72b8ebf01e63f42b3ccdbb21a550863058187284159de29690f8aceb0854b39c0eb25c959c619f9626aca309dcb28566f89e2201ab36c3b7082559ae67e96698db61c1aac6c3432b19599e35084450d31599686290cca17b09dc85e5663869652c2b30d2312555597e0bf8181040159762228172abd332d464786dd189e32c432395e8acb755a4b2cc44b224d595e2ae8670ab8704d4ae15655864209e412e825901b203bc3b3867f0f8a16b40e056539a8a579469f56518e1e1b74ad255e99fe257a47fa564d8dc2432a3c7c38b0f1d59061b1836719c51c162eb8704a18343041c150c3a1860e0aad0c6a90df2435cad0563fa18e05629dac201276a081ab1ccd0528fe34f2b19c8af266958c635486f8aa1351e4a849196aa6f0344a9b562b8d721afc2ad56258b7e15e2b0ec4f1262158663a7945eac2b0dec8508cbeac1f4244988554186ca0db468453f1a6f255049f849a78c8e42443ed95e504ba269c657560b8a5a1cbaaf1c28f04551e3e02f878f25c143fe87f87b0abb31224243828aabaf0d8ca3d460584ca1812ae8c1c5232d4ed601e93b4ab9b06d412c55cb8fca1fc4105947901d604ac13481b505a1570e1b586e7230e4c1a887c597221d570608b829cab5b0a1c19d425f8c7a214212dc25f0636096aad1c595048906b60d68f5eaa031494a8090cca7cf4f9c865559b8a4a4aaaac5d4792232465aac3c20b2b5d560601d8128aaef182c121556d83964364a5855638aba1b42aaec10905154a9e02592a6a17b0dec85e829aaa3316443685517868a5436b05837aaa03229c3da92aaa9c7002c009808aa7af006c00680cc9def1d3c9d64ec18556574467142ab8dba1b846a0418f9d8239740768ef6813f0d04116400380060d5c0bb809f29b5059675995d71dd9027e001817729c6063c15581652732027c3af93d7066a44561ba9114a7af1c541ab837527ad535633294d4a2775294ae180ce855705949cc817700060d5c38a809f06ea434c298818f05561ccc31486230d0a50b489d93d702d6048408d95010aea54629ebc1610ccd44ee1ba8335050609bc89d800f2a19199e19d82c50436067c06742ab8006027c0b281770e2a14c436286cb2a3106e6848936282cb4e640bb800306ae1c5404f837521a614c40b281b905021d7c85d82ab0e6655740b5812102365434a80813f288d0aae38a853121760d5c1ba82811e6e434c36593d12a2e19aa0dcc0032732027c0bb8357031e0594a6d83570a620aac399837503725572155c3570e2a0dd486985310e4e1d7c18590bb0cce05ac9eb82ab18823cdcac346678e2a14c485d835706ea434c333555d82c2549a0b2d3990006) (ReplayFast.packedGroup 6 0xc2c137821b232e50b4a2192531016008c8d288a0a4a7197415080eb061653748cb942d28860de4137833528f21b4c1aa800b0242051416284db0d6a115422c887b90f61c1a150c65d29ba0d5438b837921a61d3c8b09253288e536c8c782a10dde1ba4985931b86aa536c29782a3224e1b3c20d8578a6170de438b92f582420d54a6d852f090a011489384b5054a028243dd35b0a850a8692994470e9e0de432e94dd06aa53d443e94d90c720aa437e9547054214e434d847709de3e8a150c65d29ba0d541bc9253288e21f4a6c82a90dfa551c38b833b10f60c2c150820306aa46f4a6d52538e9e45841bc865d29ba0d5438b90d302da494c96ed293259b226c06794daa527136cb1d93dc9137004444d52538e9e45841bc83550e2e434c32e94dd0012002c0038121028a1bbc37484db09a6115c22a850d08361a4c34a816b044215e402280430676168c1528fa2a2c3286c4cd897913fa4e8446f513588ba579a887d491218e51ea86dc367219f422499a47d18fa24de2712c0c50c364fc2440c881100d160e2c181729b9b14b48a2872e9ad70744336826c8fa3583c3e84d4786a21ebc849945d2a56029cb424d458a464aaa607c59f0da12a0e1b9874a8f7b166c0d945838faa0cea132c019050e4b3202ed399058e4e640aa858303be01720cdc19b22690176164817706b2017442380d30c7a0de4a3187171f5e099417382e905be3e2ca23833b01aa082c222844d15061e8e7e88c0f1f85160e0bb939900ba034c1bc94631f5e0c1c3de82e70592451c174816702c63e2c75f8f15005a160c7f181fd1cae03ccb2e8fd08b073ce40ef87a30f8a43dcaa18e571fba07dc2778f7307920ffc2c191f51f75211e1bc871706ba434c4234a839a0a3514640912b06ca527253fc3c9229529ce17483068fab0bbc3ea4a0586c64f9a4d3c03922f51f7e226844508151f5608487d48f7b09943de47d58d620a2a132c71705be0ba419d8265288d1ef638b82df05d2563a390d0a5113d16de985870880bb017400182c7861a3eba107c52f06b20324a4041bd81764bd4a2641378b2e4c6a02ec05d0006055202ec177026e1f7c001805d1a8e0e0c3ff877910021dec3fe9093037a35249dc93771a6a1ad4305862708ca1a0433e85d12bc218f410781cd0772373c2e7420f94fe2a0c8a241bd996a0cfca59413782ee1f7c001805d196a351c19f83830ffa424c62281bd1a924ee49bb813702aa0e0c1ba859710021e540e28c451a8e34d431a90cf2c9106f630c9370826f017462281df0fbe000c65a8d47070620043bd87fd0fa61fec3ed833f14fe2a0c53e8a8102ee321410695411b7636dc6dc878b04ea09dc67183710faa35241ae93b926ee0cec2cb860b0d86180404f813726f215e4a6c818b2caa073477a80df84aa3e2a02ec1df0006017406f967502ab0c1c7d740df8e4201740bb937727720d74298871502aa000c7d7830702ee000c305838310021dec06f87fb21220d9c1b89679217606f499a820f2ad203a4163816b019208e4ad69548858f0cfc1c187fd0fc21ad40bb816121b6085c888420f98f6569c69441bd82ee0dc4b3c838310021e54b1c81432ad2035407180e9037a550ca4b41bda22205da06fcc4f1962569c65340b7867e0a7202ec1551f5e0d9c0bb872126ee01741c187fd0fa61fec84893b906ba14c438a8003060e02dc0e281bd181a0d0406f41bd82aa3ebc0018177060e1c8438a853106ba4ee49bb805d016e07141b383830ffa1f4c3fd9091067e037a05bcfaf00060c1c1648db707061fec848860b0b2e0d9c99a931b24a632bc1c188010ef61ff43e987fb0fb60cfc09b83670e1e31ec5308a630c8e5614a0e80b72ca9037e1648375049a182c2cb947901d6050c929813701be0b7479b863481bf3e4c77c85b7037a016406f4137841e02ac118405d82aa0e0c3fe87e10ff642440bb872126ee4ee435a835d0a621c541b3800319620cfc99a8d3d0f7a09347d78307059207140a18f8b1e7216dc0de805d0f920b1c09b827901fe0a723decdb706ce0e0c3fd9091266a34f40018cb1067e310453987fd0c161c3c6409585283a594413a80a719be5204949472182aa05dc0018721070653843de87fb0ffa42443ed9093134e08541ac837506760c1c16e9478934f269c001830705920dc45028c830c8e594c7f89569088a113406a8fd11f86096c607c46b229528161a294b1194e0d1450249a7800632c46a2833f2c4e1ff484989a6940b52c4639961d100d269e40385211a611c860aa800307061fec3fe90910f7a35ac4d3830706ce303c390933528f2050c65749a786ce000c5028c4f2bd230341068371134d28166e68a051fd537368878dcd1fe63fc435e8647190535aea728d448fab1864853472186de0d9c849870f0faa1c8439f92528fab4cd43ea4a059c4a567462140df8f8e1e4406f47218c3203ac392872109e213e41168d6b0e791f5669f873f828651e22dbc5b30b6e1ce2353d0910e1e56c4ad2469982820f0c03a4649867e0e02169c3450e4905560bb80030fbe1a640aa916127724ddc3119197140e282cad04155997e342436e8c9904ee0dac3878a09140a31848b093b926ee1ad4305862d19ea30941a380bd041a4b7411885010a0e054c0aa87d10faa1a9c84887e50fc61cfc169829b053a1924019818d2c45))))) (q (q (q (ReplayFast.packedGroup 6 0x12bc3679200a7eb446426e421f843e18229f0ce59079a396a7e0cfb7079e3f02990cffd079e401a0e3c5790432071a039c073014214e4b0752ed8a6a44fa405ce692bc23a12039c0a10a724c8403941319caa39341e68e4e80e7202c9768131014214e437f875b26d61a3c349845500e61d6c9b584ef09a20f041e1817303ba081ca7d407388a6107422a936b0c4614b43668072a5db202c09892ed0142594a976d36b0d9a14b4349868508a61444976819e8263202c05085390261067e288850d096104c623b875b26d61b34296868508a61154288954b09620f9425a4073a8860d5c9fa81312b5e09b4a3c837527c20cd496580732abe0b12098d681044252bc18582030566067c098569786ae1ccaa32d4650a814cfe99f8848ad2b14d49b153a5a23249a49d25693883a1142b42c13f02e55a06882946d216959e629a966b86ce44fab33c4390705596e00c800b019d4c863429320abd305fcaf456578a621ccab2ad481091d594e29c875a9017202c34280a10a724c82b28ce43055a36ac6a581e51b15592e1b39138ac931454227563b86a230a2a6dc35529b553ee3ad817706ae1b34a7d94daac735364a57526f891249bab0ec51f0a362a7a8bcc28522f156b61dc85ceaad355a4ad68f5aaad32c7c9e78af8a3bb0f6c81a480b814214e4ab4941523ba202c0bb560f8eb657de316936a90170d4c0b88125041e202c37f90d2aad31a4c990d36b0eb54776050853923ba05da949c51f0f254776a0a817101d64a4cafb835529b614bc092875b0dfe4dac36690d32c9e55a49e991dd008a4c82afbc75b06aa536c092936b0d9a55a402284b2abdb0d0c0af55b1ab6240ec1e790509e4739ec7a481471e4557a60c18242abcf56c473495e1879a39c2ad8c3d507b640baa8dc3452c4d3d6e594845b163d2acea8d84e4891f3d6c2478ab2ab5b116c9e78afaab4f2e4467d80bb162556961b3931aab4343c4391559d826a1b847a755078096541aac7c6dd16fd562e1ab93d10e65519e29a9466aaeb3d9c7c281e11ca5502e2b0940aaad314c4316918f02d5559e3ad86ff0a62145aaabc4af09621b3c1d6554fa3121372a6fc17f29bd55361d6800d0af149be141926ea8031574a0042bba2460aeaaa1c6cf057d550628e851f0a362e928bcc6c722f154ae28e851b164d508e093808a857712bc15d84aca6134fb431c449d893a4c2259fd423017602f459f552388c6339aa7bc35329ed537e0c081fea61f1ebca48527fa08e41741ea8e7a9f2f0d4c9874f8fa406113a7bdc32f064e0b127bbc03b05890ab615694de9eb31c5c140927e9c8b05b40864e3d9eee38f40f181e71c8938f671e81e51eb13dde7bb8f8f03c239827adc46908b62ad271fcf7b1c7e078c0f38e469c7f38fc0f28f5a9ef73dec74281e11f2d541e1a98045009253c2a72c5a70bbd52ce32e95d506e60f1c378874ca92f0cd419582c4a9033e0472581e51f49135626a92c481430284a21c53902ed4fc605d8b50a7cf1474ad95399890a449c21d84dea6e3147428d8cf8a6b711a468b535386aa4cb6869932d06754cee12a8fd6a64b1434227531b868a4d4a985d09326e94b3675b82291ecd4a4e1aa856f29b20aa28d2cf8d2026078c0f28f75007a397a247c46317c90a861b4932481430d5432e87170a720de4a6e90d305420284092852f2176202ca23929329ea469424783ad243a12bc2888456891f11dc71c84550dfa58f4363848ea34b13bc23b8e3908a6115437e851107ca1b1c25a480b82da4cea050c0a106aa1c5c1bc90d30cba537414086eb0de20cecab2880aa2c33cd472981471e1d202e1aa812529b614bc11a90bb2a9a0b12333c82b0a850a8610780a186aa1c5c1bc90d30cba537405080eb28f24fd4150929322c24b32150c65d014203ac9fa947929ba0de41aa87170016001c09082a1028a469437484db23fe115caa7826f0a1a0cd40b586cf0ccd0a8614082e91015028605083550e2e0de486982a105020cec985931b22c31974a6e93f522c14c6e07194d90ae255246029506a6170d54140865d29ba1b4c09094db00860b1496ec6b505470e0c44887fe85430de432e94dd06aa1c5c86982a127ea511c96e94470cba53741aa800b000e04840a284db09b2134c22b850d2aea05aa150c3550542463ca6d42a186f21974a6e83550e2e434c3a7800f05420a8c37786e926354bd61a08345159d0a8e36983550cba53d443e863929b20aa437e95470d361164a6d82a30d6a21ea150c3790e2e4bd4150525380fe11a41ef42a186f2048432e94dd06aa1c5c43e94d905520cec37e82a50542536a8f2d52307050a8629c91bd008a4c84b4040a186aa1c5c1bc90d30cba5374150828106760284075947904364fd4174880b180945868f2944681431974a6e82a105020d5438b837921a61d3c8b080a1288e0ba440591e5980a107422b845308ee4872405cd6923c9028615095d50e9e0d5438b837905020cec32e94dd0da6028409294db0a5e463c0218517058a11fc35a870710f622344478459106e424caab83af10163404611937519e5202e29984c08543197415080eb27ea51e41aa871706f2434ca6e880b25ba4696a3c80eb0cba53741aa800b000e04840a2926309b6115c22a850d0d2a05acab3958b00860822405c65d054203ac9fa947906aa1c5c1bc90d329ba) (q (ReplayFast.packedGroup 6 0x36f66d091c3110e36f46d54dcb8a1e144c25a4dc58016001c17281449b7b1c0c6d94d878e2a1c5c2aa875c9af3011c9604d538e2a1c5ca1d4887910e100c5e0cbc11a9f144c28784ac97830bcc9688e26910f0bcc2fa86951b75070e1e481c3178235e489188871b7a353c6c397029a9f353c1e983cf1ba5353e6a983cb1a9d36f65e083c92246070c6bc88871aa237441ec8de11bda361e2a787150e2e1a543ab4d799af22f040e183c922465bda6bcc1c3178235e4b828d51079a353a5e0c3c905e602423c7c17b0f1d1ab66ea8de3079637ba0e1c3c903862f046c341c383861e441e486ad2246375a6bbc7911b551ab60e183dd05e635dc95086ad0e06372c8e18df5048e37f2356c39302fe143c38d85150b421ab417992a11bfe091c6fb4d778e321c5c6ea8dbd1aee37726dec7031b7a470c6ed4d878386353c6bcc3c9224535ce3818d5a8387070c1ed83c91a962f0617991b88f430bcc04741c385e61e440e18d57079246e23c8c17f0b2a58920e1c3d907920bcc6f88dfb1b8a070c3c88d871b3238249068d91059e0ce41998441088638141398d7904aa020c5e047919b320bcc1998337060251e495a41c39b3238248e18e070d4616241c4839905e601c43d084d1259645fc2d284431b2238146bc817b00a6095496f82c903861f143e388590f2217e470194291ae603b492452df8a1e144c89484b48e031c6438b85c90e014a063468deca43700ac94051d78e361c641c9960e9b5f19e46d742f385e607b46d051638e321c5c88fc5cb0ded0bce1798d8a9b331c6438b8d769b2f0e440bf85a10a1e1c6c28a86ad1b32470c3818d9685e75bfc1798d4a9aef172426786f685e74b7c6bb911f07aa014c179511f9aee1f0c43187cb0f0e1f1487b92df0b5a36840ef87190e2a447c8eb921b280a5be42d0839102fe458c2bf8dfca437475c8e1921b2865475e8eb91c324365c2c6ea51d7a862378a88fd2df1b4205fc8e1911f072216848eb56fd8e063fa2a1ec57f1b65458e8b183dd2dfa177a8b1c71b0a2a143c6f08df50d5a458a88fcda1238635dc3e188630f961e1c3e290f725be077c90d911f286750cc1ee83db1ba550ce6d185ad0bbe014c0159433010a11946d3511f9b42470c6bb87c521ee4b7c90d970b0e2a1c5c6ef854f0eb535de96f8da11aee0f741ed83d51b52470c88f81a11b460e440bf91d6a3f31c0c70951d78e3614542878da51b661ab48b2511f9b46369c8d4824780960ce419682469aef077c6d092df1aee36162d6805303820b2438c87171b46470c6d9911f0e0636d46d486f9287a36146d2511f8b02447a8e1c7190e2a50126bbd2df1b42077c38d85150e32143c38a817f072216841da86ad1b6a1c0ca028db2876b0ed4b7c85ad00a636946c28d771b65361638a87170afe1c0c2ef8db51b5219cc2e18dbb1b5e1d5c8e8854f1b4d35de2508da8876b5be4029886322aa0ed46d785c5245236921dad1d71aee218c8aa85a1072216b402981c10e361454287817f02da36148e181351b6a0ed43568da4a2df1e0c8aa91f922dd501615a8c0ea5bf36840fc8daa848f4b7ca028246add343dcb7451438e321c5c37b86f909720b248a1570f8aaa37ba8a1d14322dd589638d871907265892b86c5812e170f6c8f3570987261ab26b1c025004e358a6e5c7031b96370ab83c42d073d5c062e296f92e0135662208d588e03133c380570587aa0f6c6e857039bbe0f3c6af48879aaa378c1e78dd48f93221c3e457018882374ab7fc1f71b415bf633c8da52df717146d756f98e361c640bf83910b4215e26e5c4a11b955bde6f28dd7079e355a90dc5810afe376a239c4270b0a486c23956f583ee0242884c4610c2e4422b79d6f31672187c59256f38c36186459356f18b76171c10156ef887256f2b66c3670a3a5b32189c38106260972b76c64722715bae1a7861922115ba6015858523e95b8eb719054adcf00ec8a856e58592478ab70d6e120a95b8e74683cf20815b8682083cb20cd5b7e16487c323c545be2dc916e832f00dc0cb53a986ce14dc9d4951aadbb431c85556db8f5e42aab6cd08926c55b5e29384acadab06247af56d38a22143425656d1825212ca68acd151636116c5924d1588d2118c68a54658a6a5192233c46708da2c52a47c33f0c32523a295c52b02d5426e29384e7213553c61a9819929e1533e1a98335299d488e9f686310e36488ab67c2772b855b361a29097a12e51d2b65d1592b654d361a28619269a51eab64c67d0ef6213ab63c37f2d8b199c40156c38a8610e4b1356c1a26e150ab5fc659089d5af654d96bb867e436ab5cc5330a7d4fe603593f8ac1b1b6c26453a5ac1a4e92b5bc36d28cd3f067e083db07aa3ec2b1dc4b509620f94922415b8a46056a2c5c3432c7500ce019858aa7bf0d249ef54c381ca530a014c0291ec94e161a39384a2131474884557186aa557cab882c4ad6b0e9c9378022ad670dac62956a386865a8ab58c36706da2f0a99fc535267e14fab57c4d12d3131661b3836506c63162b56ce6907ae3a1299dcef126763e12b55c34f0e455aa61a6815ead4f4dd45a8563b869a58eab52d49118255a8e918815ead434244b00569f909242449805327a1b24dd2847d32728ba0cd4847569da6ea2b0ab4dd0b508a95a6603883c6ac1f17342bc55e1965e1b6c59e54fb8962) (ReplayFast.packedGroup 6 0x475c6d08d9700625be42e28daf05e64a9c1da817f0b42475c2e886210eae368415a83090b4a070c029859f010a1e1c433943d0bbd0ed61798031254e368415a80251aa2356c3c883ef1aad00961d784590e3600c41c887190b42363c012439f8aa61bfa012c031004a36ac6d483fd224500961cf8d4b0ba20ebc01896f90b9e0c2417992a703861c5c02a8621076a18343ab8085004a366a3abc30905e603cc6cd460d8f065b7c8b743b586120bcc6c98d9528524aec6b2439f873e362c1798031254e17443108055075e0c240e1859f1b5a50a46b380f322d60ed22cfc0310b420bcc013859f2852360c6bc8dc68b3f00c42d082f3004a358c6bc8d6c873f00c4b7c85c305e64a9c6ae8d4d056a35ca184c3091a9611641cf803105e6012c28a961108a10c26306807708b200c4b7c87571aee0c24209859e861316ec18447578c1a01dc22c80312df217442cf83b908251c066bc84b08c1b00c4b7c860d0b8e167c1f283fd0b4a0bcc95381c30e0219ec2be86210bbe218c8aa8da522e2362a380c0310b3e0ff46d5462180ee0ce419996511b411836018859f07ca0c222cfd12300610c2622c9648806321b43c88dab02fe21b401891d70b3e0bcc9068db31b420b9c8b240319b460c2430681c3006221b43c88dab0cf6486c87b8865110d18366d6860d06120bcca148da30852359a306cda310da1e446d58031005601dc4368791061211643d0841503860bcc38b8581229a202487b87c310ca18345f987010c421d5c33994e48e0318344368031101a364c2d6805303820b2436e87011fd12036436817f23ae167c6cc96fd1c191e860e182f317ca18364368791006205fc6d58dad03ca166c8eb8d8a806300c4179860d1aa200f4045830908b21454a1a460d9a9618345e0475787261c6c38c817f0b365bec2bc460d80ce00f417983f3011d0fbe3818d5d1b3235521cfc2f3007a4a0a184c39f0612183401881c305e60fbc6e88de5071216142ca895524c2470c6bf8de9239a20243ab8ded0d2a17c23abc5a50b7616f42e08de71bd636342fc86a302f61d921f7c7911b560e7e018839f07de3744b808dd887df0e7c18487a100621d5c1f78dbe8eaf1d5c1f7c3ef1ab11d5e01887571aa11e861cf830900621e846f38955238620346a74955806236fa406d2811aa637b23d0c39f061218340e182f30f42470c2208e11101a19cc6c38e14901b25546ca880d26ad255690682e723f11e861cf8309088237221cfc3091b4221b43d0860d0cea255443187c30386352c1cf8d8b03ca36124aac60d0386352c1cf8887a6ae362a436c0311b491e8601883ef0eae36fa1f7c03d00ce0fbc3d0480dadd221923abc2f30a1e144c04992a3095918366d686210d2636ea1cfc2f306720ccc88e92b4861300c46f087911be220346fa87031bee36646f7403186120ebc38d85150e2e183401885bb073e19c4371c0eb08a10e7e3448dba806336ac3068309075e145422882f321d6362c01882f303ca0e7c6a546218e361c54b45460d875e0c24b24439f80c249ca018cda30716070c179871b0e321c5438b817f006200d43ab85850c421654371842717ca2fc44ad895717e60e7c2bc88090b4a16ec2de85e117de19dc3068e130daa1d92371c03106121b8c406d1c31b811b8e0878dca8c4300c4087850f0a264ffc3ab8585006200d4184838b03860bcc38d87190e2a1c5c0bf8621101a37c42138bf112b6255c5f9839f17de18342bc88090cee16943e18e050eca45b42e18d911c121b8c8f1480d8c421d5c1798d81084e19ec5f746218062070c33989550ce61d5c2c28031006a0c241d781c305e61c640bf8df1084e2f944ad839f081e203401e886d035e088c31094991c091d5e018830903861c6c38a87571be6166c3188673110e37c44aac5ab238d1d5e018810f1c4e00c408783090386143c28984b50b3e1d5c0bf87190a2a1c6c17981c3075e167c4ae84e909ce25545f28be70af21184b5f8be892bb470c2cf83af05e61c6c28a871906661c5c19b8d7d0da6259c4ae8bf70dba2f4c17c916d089d259e369871b0e320ccc38b83370db61b844b38bd705f2363e8b696489afb36d438b92551b551d5e38d87150b56471c33986311b5900c60e182f30a1e1c5c2898d7d25a212b46c08757006210a45f2895b17e60e7427484ed101243dc5f58bed0f86219436d8d8f1baa36f42d58eab08da2ad26eac71b0e321c540bf85950af216f42f086311fd1363e0e18ddb1b1e36f638b8e0922c61becb728d908eaf36041798d7d25a2144c28784ad0612070c38c87150e2e36f46ea8dd70c16109c5f28bf3073613a427690f717d6219436d8ddb1c1638243ab922d0d35376e2d5867b2339375e1798dd71af2166c6d64dd785e6371ca148d6c9bab16042c48e069b7b363c1798d9b9ace50a46d64d8f8b2a070c179871b0e321c5438b817f084e2f944ad8bf309d213b42bc8beb0b7a178436d87571c2d36061848da6911700c4b8348878d1e37e2184cda1111636f418488871c2d0c26184888a9abf1c6438b85cb05ce1be2184c309110f153c37f4309a386143c28984b5110e070c1798d790566157418482e7254636ac6af8d9b03ca450a445cdbd075e070c17987190e2e144c6ea8dff238637f44458d811af2157437b917d0df1222e1d787190a261c5c445929d1b1d))) (q (ReplayFast.packedGroup 6 0x292218cc6bd068a201c87088a906322012123c24711e624f2123c24714f61c541ca83970a5a145a010c10f004214bc08785630aea0e441cb88f9000612d447986d092ff4ce43854021927a045c01089ca92c30d740b5402192c200824b3d3e107aa0f6c7fb496187220e5c366852d0969256e3af805c925706dc7c848f38e2a14c485d48e3a18e0572436c3452b79076e0f881da90c70d9ca33481188c6150207bc12b028e05cc06a80f68d5b44dc29d454b8cc244e41b6899a870f149c1c343a3a1620c321c3c387074611ec1c3854b282a1a242ab4387870e11d435691fa8f2711943c946ad870e11d4a0a8393072a11442b8856b0d5a03ac3384387870e152a406c5290e2a42ea405c5290ea2155a356c71710c5152e1c98391074611d420543a3874627d435685551c02152a356c17507460e4c1ca84511256238c1a1816d28f22674356944d144d1ab61b292308b0b1614527861f131d161630b861912fd0b861708fbe8043008453d450f8a52155a1d1c00f0792005c046850f07220e4c2c295b10d5a0e8a333c667114d0e8e1c883930b0a0e8cad846ad8d2a5b8a2c2c50f0b0a202c34a86ac90170e441c996e28d5b0e4c1c8880a8b3f008449845858ac615ac1e483910726579c2f78e848a970e541cb854a8a1f0e4c1c8850f1cd239c41e58e7a8a1f0e4c1c8850f07a60f64817450f87260e4481a83cf208d023e1a296ef0a850086010808f0a1e0e4c1ca83970b0a18842a98549079637b428b45858b0a0e4c1c886ad08b2167a2c2c393072a0e441cb88632dc2152e2a585168a1f0e4c1ca8391072e161422c850f2dc2153435685168a1f0e442a985490a1d0e8e1e483878ad6158c2f7408f80420e4c4ad808f07b20f2c4b38e4e811f256c436808f070e0e8c053945d0f6e22a4406477587b653ba1d1c86d011e00842b8856b0ac60e4c2ba8a4907461edc454941f26ea182c21695351d9e0f3c1e682451c3a07ec76a43a394920d44479438783be150c42587af21260e1c855945d213e507c0168589074620443ba802f1eca566c4df819912fe52ac475495b90da0e447d9839307223ec401083d312ce0e44726408f80420f2400b800f011e21b4010895b079215ac2b18393072225847338e6f079a28ca4b0c3c90ad6158c1c9896107960f5c2f98e7292c30f242b5856307260e4473283d10be639aa4adc86d00420f242b5856307260e444b0895b1096150c1ec83d307ba17cc818495b80422904041895a92c300840418960948300841e4856b0ac60e4c1c88757070e40b41ea8a338be640da436c86d048d28be1a981992b6a42fa3c8c791215528a6140835326b1259e1e488d291734c9ca48486d801e055c00e80cd00420f2423e84590a4a15ac2b1886d1452259c47594ab12fe150c4259093283e201c469860b117201ccacf85f312b602049714967870e259a514c4590f5e259e425854290db00841e4886d11a7005c007808c90db21b401048b991a6072c4df486d87260e447dd869502611e862928821283d18862a885530a9237e485d459fae1e3802010c59f004213b431040218042091ea80888a8043091c436802110960e1e3d7909328ba10b4a0f40218042150a123c0210a8621b42cf8391109621343d790930f5242aca2e941f006a091c3d0880909d2290447590ab0222517445c838701521d8c03c81330299257627e854092af02ec97d486d804249d42c2c86d0aaa152c2c2486d872240e46e988628b4b154c81c40218b3e21b42d28a49004216941a884ed101a229c3da88f3a89a23e2406c525100e222a2d2c0210a4a16943ab880c8b4b008429285a5101b212c40645a5804211642928393101a212427485a5212229044ab93250c7a23ca4abca4f12ab11b447548f390a2197452f480d89d22032436c4ed00412036436853e804320341c881570e3a158c010800f0aea188447c80030da25b42445c8f90006272a431c54d217520361c8888b101a218a445c86d08b20e4c9f78395110f05b4228486d8a6a14cc22c8393072a29bc227865d14ce11b447948638a4a14fa3abc3510f5e424cae4945c8b3f1d5c51788e30b3e118c513459f8eae28bc2a1859f0722203642587a18f5e424ca6590aa8f234364a0f47878cba113a3abc59f0c430e441cb85270c4212bc380c6b5021e42e2310c391072e5b5a2cfc35102ae003c00e8a270b3e238c06680bb289a1ebc3db884b115251bca0f8a2f0aa60e4476684270aa23b6a306c717217516961c883970f5e424c855909f021e1ad425a459f944e167c1a885251452139c51785a50a7d167e5138393072a167c3108a2909ce28bc29a860c8c430e4c1ca85370c1b28ec227865d146655b4471459f944e167c22c83510a86169642587af289a238a2cfc551145d16161c8850f9bbe42ea1f7c0392a210b867ed84bf1e690b6e17082da876b17f4300826e86131574a73405180a203c41ee808482633f0409842f3869e186428e8724848f16144454053804a4aa2018c003157100961798053004a00c495382b51b85014e1798031004a014c2d08d790a1e070e28984b080a7370c012c031004a0bcc95082471b4d009601882f30096145422c802500a60ffca0c808e81270d44862941e80a7370c01280310b420bcc287851301261c02012c02500a635dc6d24053804a36940bf80310b42) (q (ReplayFast.packedGroup 6 0x9bc9a388989b7b004400380cc9b6b43fc8554daf86ca443a6d6c6cd2a5e4daa6d2cb0102ea337c6d28cc102ea337c6d5d6670a8536a62a988529b4b118c66b4da38dde1ba42bc4da186ce366e99a908710193666af5800b22a1365e1a2934e81cb085406380e527253656305936a91c70d0c471880c9b27043cb6d463b896218ec2564d9186ce363e19f96649b1b11d42ab4d8b8f5e424c85590b70e45361e3a88d8586ae1cba6c1c5290e921cc43a54d818d7a5b2a6bfc6690cc615e211dc23704760cea6bec5bd0d6215e26bbd11b236935d61e8846f22d248a26b9c6cd2c9e4daa6b8d4c927811cc62e190f90bfa1cc26b7c117299205621c2c5fd0b8a15e20afc0f5070a057a6b6d0a510d9359e20d866308a501a637e8f590ded003e00780689acb003caa64d63801e5ad26aec00f2ae1356e00794f6838f003c0e34d59801e562a6aac00f2659354e00793529a9f003c6e64d4d801e557a6a5c00f2d0d30160078c049a2b003cb414bf7801e5a225f4c00f29a90b6600782d897cb003c9944bd7801e52625e9c00f2ab52f06007910c9523003caa443c5801e0f1244cc00f1131161e00785869517003c9474a6f801e54ea52fc00f2959295e00795129477003ca394a33801e501a511c00f26c9195600786549437003c9ee4a13801e4f4a501c00f27a127f6007911093eb003c9a049dd801e45da4e5c00f22d926e600791448e63003c3984579801e15e2011c00f0045268e01f83e90759267607891669337147429a94670a7e0c3cad0456b8a3a14d42b54979a40e05aa4a9c105244d251e8cf84ae92631c6c38a858f0c61249601d816a9227456c1be4563a6161ff2196c02506720cb412092450ac5242e6dd839f873e36a247fc0251b1636240f08d4a91e7485c8dd84b491bf00e48a848bf8aba1bda333c1750ec1188624284e709590e5e0b584af096201142ce83ac872b0cd419582bc872733d469a8ca72d7634a21c8c39107263b4c2138eca872710ac21690348723417c76f84292079091e19f96c2804305e42c6803726d100761a195bc802f1b6c9b1400f801e091c010400f91fe0e4c1cb800f0cce288c00b8a1b0a3a0e549e7884d13ba1de400e86b50e0e1b4c36d86211405007647f88bf124a005c50d851d072a212c849880713720e441cb852f1339005e45f88ff11e62492007c9f511fe237c509846d0a86212c8498849212222fc4928539003a005c0078a230ebe14d49889301133627744798a1b0a3a0bcc4038979137259f4858808b2bfe254a47fd667072923ae1c1846d2d89234e43684632d89233642995f70ebd0e5600e8393072a150c22c844e918f147ca3a84398872203245fc53924e920462368542901b0d0cb1347778a6a4c42371c46d06da5bb206fcef501be3fc2345c5351021183635693008b3f4f0c29e4585821e05720f3ce4103c2079c7cd457184523f22130c26105b515ae3bb87248ac70ce4537438787a20f747324247803a091ca0a4131a1aa4dd200ec131004205d42b5801d0b3e295a123c551070d0076306856b026200841c385710ac6003c00e8549019a161431c90bb048e031446342478722091c6ba84271add18362b5813100420e1c007801d0a92033445f8585128e15c42b186391226187c05e8d752175161685d832d06720094120456b82622034010454b81760c4e1b396a2848f0e1c2a883871ae21612098c1310a360c4c4fe41318262091c29a854b0a810c4e09882470c7a14d41b396c10e7904c631e8247026215ac4758661119a0db428d933e8263091c29a81310ad618f41c9839508c619844d1836d0e7a22cc45b87dd0efe114406a831313f9091e2b5813113ea297c12386890d0a27d41c983910d1628ec207860d00ee0e447e48fb30a8610b4427879501fa242a345c3930722116c7e38fb3079a3ef2306c4631215091e4fa8a5f0262242c2318fd0826315ac4fa839307221a2c1238477026228ea2a5c56b0c7a2124848860c848f15ac3468687048e116431e964b0a9518860a184e4848f24c49bb82468263234c098460d8e7a0d9c1b68661133515ae306802111fe15aa2c2c549217515ae2b589cb0b0a18840bb460d8ad616142a4860c8ad715c42b5867114661b8a53dd6c90a8529be0128242946716142a88a32949f0c3ca584a338042116431e85431092213c42a90910ef61dfc51988f302ed28ce0108a3308b2293c53785350e7a546c1878a13221227f2537ca8b14be299e30b867c946728cc38a89308b0b0e1c2c2817692ab0d347124585aaaa0e1c0108955139623cc31e85711262158c3188459065a0ce4012875d1c1e293c1218584949f286cb258a909493009419c832d048525561c3817711e625543b090668dc70e4c1ca86e292ab0e1c01088ff91fe11844aa4a41868a52c247cc51f11f128ce28c90ba91ff293c23188fe88cf34542308466944f0f547334a0b8a7a20a442749f5a886272e38b9554937f1af436996ca933b049425a498f814255ea4b3d30f109524f63a795ce8f0f0d6c31696768ccf27f428d878728be1d3c0508a1b1372199c40349318a3a146c52b48f98a7a43cc9ef478788b21e1a445c11702951e1e1c983950f0d091e28f851b126100861238020900b0d6c98c40218042222a2bac14f0f521ffc1bf431992ce4c847304021941629ec01083190a42) (ReplayFast.packedGroup 6 0x1dfc6d8886d123935ee1a982489aa70d14a6687229193250c1a295bd0ffa426c8499560918743c4b5c489d8dc21c1a1afce8d1ea2051c79642cd8372381446d88c306be0c0c46a82cd1b6e22ea166c1b91c0a0d7c18188d51186236c16686b5113a240c43687fd21265aac28e8d52913b0d7c36682cc8e534c04483435f859a38142b2857706be1b4418383711bc10d7e0dc82cd1c0a22ec00688cf0aca060c00f8577030a04a408b86d1060e1c541b8833b0e523c52166c1b9001a060c00f801b113a0d7c6a98db9059a032c45d88cf022e04a46bd836706ca241c88a88c89af70544461817f06f63a7c7828d7b1e261fec11292fe9b7306e41af8d53113a381418188c3117623546dbc363221e239a6a9c17511e90d7e6a98db706ae0d7ca214db79c0a0c1c6a985391b670dc47084db186e206040c281432855354e44e81b91c0a06040c2944312061474b6689070c660de41aa8307119e201c6c088a70da620ac18096b9028623ba53bc76101421d6a503c51d0a7d27fe855896b821e426a44ec1b911b50d7e0c2817f23d10b3619f834112d5094e387820d0c8e0b320dcce050386094c1af81b91139262e3a893b88373552c157810f0ada00342bb801b0c6605d437c80cb03720d044c5891d070602e4b1f498b868205d41578633021e575c3fe87af131625244e3c0b902b1262e0ba86dd1d7a261605c8de6837325bc487899306c60d0c36e837f11c61fec27881b8913b094c0c2817f113a0d5c36682c492d34ce41c1489d838615b40068577003622744c889eb12d205dc065894301723adc27386fd14d21b8475e496986be070c44e89eb1322575c3ff877904a606140bf8355058a1ad438386dd0c662a3244ec35f04a6070c0c2817f113a25bc1c187fd0f5e424ca558969123922761af83452b7a1ff48498253030a05fc44e896986aa0b1435a95b30a3a05d4001489d86be0d14ade87fd21261ebc1b1889d26ea52ac496489d921e56344bd47a38eaa514a333c40d03fa102a295c3550a5518ce38b837921a50d7e7028253038627643338a0712ea00340c1801b06be05d40658921017218cc3d1435f93b2199c5038975001a006c0ba80cb124202e43d1871706bd1e8e4ec856d0aee1be450f86dd1d790d7e2b68183002a007c2bb818506f20cec158909b0dfa05143a4855306bd199e0068183002a06140bf801b0a7205dc1aa8667058a1b3450b851d279e287c38b83791aa5199e29c954a8c671c5c1bc91fc86bf27642b685770dfa56744ff425383860c1c70241c39c0a15940c081830aee0c0c0e18975136a0d7c33383711bc2285c36886bd04a626641358633030606140bf8db31c0e262a319c5730aca5022129c70d1bc20d1c2b985650302060c0c2817f041a3e247b78db11b660cec0b381631be6262c789914f0c661a14147889d1fda094c3f8466786e226d42b285771bc2285c36890e286bf26d44ba800d003e006c0658921025202e408b8e9e8387381418181df030200340c1818500360dc4707866707061ffc40187791056070c38b833b12d205dc065835f235a1d44a31945f1d7e02e43d1893e92d30dc40ba8de112d226143b0498b9be63f9a4c2c65d29ba1b4c38385730aca271c38485430ba211649dd49698aca15dc368818128c6034ca2f8ff30f4629da0e1ce050606077c1b88e0f0cce0e0c3fe85730aca060c0c2817f038625a46dd8f73067626146f081670c663afc1148fea930b36e40bf8f731b6e003400f801b019604a475f8f150172252448c891506ce0a3cac249698ae615b470781df1c0a0c0c33381c30ce20dc42b28181001a060c00f818502fe1d7c3ac81750aa6155438a812906761ca40cf84b3075a4fcc22741c386e21594006801f0aee25a44c281750eaa154c2a681290da20d7c0e190d2930b05dc6f0875a92d30dc42b281830aee06140bf8dbb1ee60cec4b481771bc2058c3688f151fe60a5c4e389cf2d9a274a4b4c18306e206146dd833b001a006c0ba80cb06be3afc05c8dea8ccf25ac19f837112d20d941bd87ff0ef21ea43fe90930ff642440c081850cce264ca3f898102860c04369969526c6261427881751bc6243a333c96b0cce517c3a7875313224e8c4c2466786e206044c586670da61e8c383874b1bba1d44708cde102ed199e1b88181030a0c04a31812b0296376c6f086668f470dc416482e90e82511cb2e8f8b089a1e8a707c1832ce538361a08e09817235ba703c16706753816a6f965f001a005404684091f45380e26984ee9c0314c44b04dff86fe4ce43844dfd859e3e026fdc4ed1b1937e636e89ea9bef1cf433b8540950b37dc542861b14a537de30f8619149537d61148f729be73aec1148f6e83c306040bf8ead1c3207847544df19ebe392c0f08f8094ef273435e8a84938f271c35e8a769bdf18c4af44ded920620343fe87af2af2294a222d44701a611142ab4deba66e37a64878de7817a24b26f1c3492cc1378638a835d21a5377e03f814e8f3f1e7c08c4ddd92d61af44c84ddb92d6045c4874dd9947a27e4a3f8a5a9baf1bcc90f4dd5a296096a304c6230e960c9c19890f90a1a18223a3ca5f0e8d374e37787449ba3197c3a64dcd838a44b26e5c0bd01762d7a6e4cb370dba2bfa6e3d6f3158e2b3430b8ace9b873cfc78b81471cb928ce1378a3304d137060018b189b7f)))) (q (q (ReplayFast.packedGroup 6 0x39221e2c56d0789265e1a7949e855b0094156469981d21a624c9c35b284126461b98bc0930b0ce453749819b461d224bdc48512df13a4a79496b891212ba4b0c7511b05253e38a968c929302eca25493f86ee0cea49ac5232d45070e2b685650be106e638a81b906b6070c869490d8a6a4c720e1c37506e205bc0b88935121a15cc2b68671038615dc3af86f9127306047c58f391fea037c1678996926b06e4496c35b0c5a57a2487c6dd0d4d24360dc835b0c6506e60dc800d0036033a171c073000507861a4944c8373003400a81b9011614b40dc81c30e2a06040c182e312c2243c0f0895f12a225344ac890d08c64a4c06a892d064e09a46d7894e925b434c319836112690b8e0e1892d02ee37840b882e2926b257c4a8894d12b225941a0851b25d924b60e18db285c700540dc91ed05c524561db8d76846748cc77641c382ea08cc0e18921122a4f5c75f4915817627e2487c9911bd1070e4878551038608cc99b83830ffa1ebc294885328be2454496897b1c1a26ea48ad57928a224d2487c233038614a4a2948cf811650ba171c30b02c9070e17188cf06b60d5c18381c30619233e17193d70e2a060c0c2817f06760dc4185824105990b8e11987150ae615b40c18185119e18cc19d83750ce20b8c81348cfa7ae003400f835b06ae04a478d8ec9130a376a119c5530aaa1d443aa8715001a007c9eb88cf0466434c19e835b06ae1cac0948915127e46644874915a89a1ebc3fe8383141e25d44da84650c36045c79342338ae615b42bb836106ea0dc40b8816f0ce21be42298233126a02ecac68a1f122a276436e8ee8926b24844a4947f1269233e3a887550e2a003400f892d13f2296c1b388cf21a60d5c0948938919f0dd41b888ce92730d0c3a8818302fe37644dd8d6f13220d6c12487272135249e1a18d6e923b175c6ff4915941e26643238a1e91df1a1c13642e386c20dd41b882e3119f0d0c1c087fb0ffa42443d79579133e292c4ef938314b50b8e48a893f0c8e2522158c3430a460572157d45729b9026646784e7119e22ec15782e3056228f40c0818502fe02644c088ef064e0be4379893891df05fc477896f1172277a477c34306c656f44e0950c8563233c2b2800d003e15dc51a82e3055e23bc45d42af919e1594006801f0aee28d445d88cf055e1b4c0c1891d05621c5c1bc863323fa29a248ec91d0da637e4483c14323910ac60c1817f151a241c2928d7113260d4c8e489eb01260ac4b5142af919e1594006801f0aee28d445d88cf05c625ac157848509c2249c4f5c36306ce050c4f749cd8ea6518a4b5c34306fe54343fe86b50f5e27fa171c8cf11760b8c1b38363151a36c44f549038d6a25aa171c9032b1a294a158c60b2a890abe46788bb001a007c4e682e3056204a415786330ada15dc6b286f8856315942bb909b0da20ac43198ded15190b8e46788bb0aca003400f8577146a0b8c493ca890c650b8e2b685770eb21be41718303124e247648e8a89855e29a6158909a924f15b42b285f1001a060c00a801b12ca2a2449385d91326382c1a98d54939b15b42bb89cd0df228f453482b11acb060c542c90b295d29a646788bb2136043c5348a8d06ce203447187fb09e24c4a534d4c9215528f64678565001a007c2bb8a358da204a484d49cd919e1bcc3a98307146a15cc2b685650aee149c31089cd28a128d62b9856d0aca15dc15b8527090a514425789cd88f635924c8c0b9017625ea477c3531301233e47788bb132218cca808db9146a0d4c4e688cf2a0255b44dd4a35917623bc4c88db907061ff43d7945d0ada15940c0800d002a05fc16685f10116390ca0149cfa97221124d7c0b903c126464c889cf1176294c29192ab117626444e78a53001a007c3d887a90252045c48193d70176377c75384ed14692646477899106a618ca4c8c8bb11de26bc4c849d3860637324d7c34314a65244062910f1b5e1ecc18d89af0fae08c49d78a8493831ad43fe8d93058526060c2817f12870afc38082bc9273249c4c9409986ce0d0c2928098923b0d9c1a1818502fe1494a8695b911c50266a86809911c523be45d891d12720d9c4778d9b14d123be49c8367068606140bf85251b42543447186b50d7a043c4e082c506a626046b888ee927315dc2b686f7151a14940c1817f124e264c49c87af21265174a0f8807014e182c6bd89d292730d0c0c081850f4e1ff41bf836105f20c040959501029a241c4e9807d06062592493c5251ae2241a48ec8bb068606140bf891d151a27bc1b1801d2a1a1ff435a86bd0f5e274c855810f058a0d4c4c994ab120d24761a1818502fe0d9c40687fb0ffa42443d79093266a29a4a8690ab28ba433435a810f13820b141a98a3d018a260248cc6db275122ee4a18345127225241b388bb219e24d245dc91909ce149c24288bb028651b426f88c992164b1245dc919127225244a184e7068a0d9c1bf87fb11761ffc3d490910ada15dc48e86f92606494427883b71192249c0878dde9273246449c8db98ea6517a49ccdb912860d1449f893906f936e648c8943068a0d9448a93af127e0e0c49cc7fd212652c44964919928624e428e8919126a36deb3396b89233250c49c96cd129224646d8891c9233250c49c8db712325b344a4886d0ffa424c3198353121e4dd44964db7ad9a252428e88071152) (q (ReplayFast.packedGroup 6 0xd5454289f906aa0494a6d8175044e0e0c3fe87d321260d141408a03058a1ad439185211645280e10580a7030e08d41158aca93f30d5409294db02ea089c1c187fd0fa6424c401882b068a0a0415e89af014e0dc428e93e72d721ad49aa82c5030e0ab41058235133e08ac56449b98ffa424c9f386b526aa0b14156804301361a1c4fa422793f205d41aa8281024a536c15e89af0c0e089c4dc80a71b560e0c23188010f2a49a406a80f500fa2fc24fcc35505020494a6d82bd135e089c4dc80a706e22aec4fc8ae307061fec3fe87ff21221f6c3e987791426280c06a944728da2cf4b008b2e9427536c06489f494070d9456792f5041a08ac12b818703c60b144fec6b50e1527e611394788c0f000c59a422786e205b4a6d89f90d0e0a04092835500860b1436786c7044e3cdc30349e58b7e1152303cd6b0045089e140812506aa536c4fc868700860b1436380c9057a26bc0ba852f13ca082c94d82212512159c303822710e127e615e94db06aa0a0409289af02ea026c4f2cf5929c252ba4dcc9b9057b536c092828106aa0c0c6b482bd004a52bc04d89e50d0e49ba4dcd4db014e0d540ba8125050226bc5f08b111a0e26e42318cf893eb49bc2b949b98a864f0c9e649afa6d61b34a9342278d6a4daca6d80a706aa05d40928281090a122424989e52c8e0ad4113936b000629dc7ee4227935e3f544dc8f6715862c2c58882270a661474ad0853e93cb0a041818d6926a2007a4dcc9e50eb61bdc4dc95e120f52796a6e89df8da60a8a4dcc51d27ce4c6c453836510565ae456e49b585024d54162830325b526be56f8b0d15962cac1b292f521b60dfc59b87fd29ba1f4c369822b0546061ca92499fa9b604942978339028651b4242926f0a2e181c4cf860529b24c7c073875b241257ca4cfc0c90ac9244e1b3870f041a0d044894991842a0ca4143824321a2010c00f49818a5e05fc25a4975a6b634ca4b2c62d0e9e4dda345c5210d15258e27984f10db613024b0c33f022e56aa4afc06d2165005601b801492b31dec3e787950bb201f49e69333045207aa4a8c51b0d1524e600591be925b37046514921900620ac3fd909106ce14d428e8df7265d079e30b81e691ff165c2ff8022801b00344c048fb801a2a323a3c00d0e8d0e16006838491eb00346bf48e7801a368a398c00d0e61236e0068960801f003400748d5801a358a467c00d1ab9071e00681c6918300346ac48bb801a353a44cc00d1a99218600697088e5300346a54687801a301232ac00d133d18ce0068bf68b1b00345f442d9801a0b622bcc00d17c915de0068bd68ae700345e9456d801a26422b2c00d15210b3e0068898859b003452f41ef801a27e20e1c00d144506e60068654835f003450d4183801a284a0c0c00d140505fe00689fc825300344fa40cb801a218204cc00d1371008e0068578803f0034011401b847606ba00ac1ef0b1a4aba006c129003e077c0bf8181001a00540458e4303860b343aa82cd0196007c0ef812902fe060400680150116390c186856d282606e42b6801f03be04a4065817f0302003400a808b1c86504c0c1830d211a026400d42cd8196007c0ef8181001a0054045830d11fe0b340c1817706aa52ba166c0cb003e077c18540cb801a005400f81df0116360a00dc00d0036032c00f897511b626bc49041b982fe060c846800d0036033ca6d4129803e077c0c0800d002a05fc467401f8252007c0bb412991820b341ac801f025206e4319875a837323041668359025215ccaf4801f0ada06042bb86331b763e2c6ee837102de05c41ba86f91e7224e47fa8687059e3f444f288d508c6277a094c8c1059a007c0dc892d1bc223d447388fb08c2150c42490910e51007e0ba817f03062304166801f06b64f5c120401f8aca15dc4ac86d11ba2285c4da895102ea003400f88bb0252045c789495991820b340068183003642fc0ba80cc8ae715cc2b283591bdd254635e89b4929b0284a2f48c192a237a46e888c102ee25444af89650c6637a44b18359129a52f44ac495f9bd225446e8895f2d9a258a6f4c1b91181379e76490110856409245dc8bb1241079e2908d9683cb079c7208f5d03ca3dfa6eec35921a5376e293847b09da155a6ecc6d32cde1cea6e8c1750131373635e931a9b6711b4b754db186a63d626cdc6170a420d9c6cb4d93890a139c270472986e20de439488d49b130dd44a74d83830205fc6f84d7d9a7651345dc4d7b87565b4a2dbd20d27e90bc636d85b726690bae17882eb067535e6143939e9aef15bc31a45a18b4235e24cec3d31339012e02592b69ae722b40b684de9acb147435e8d55a2b2201a68ac35d2cad2f062c8858f0e59002e00580070289153e2a7840309dd2e061a794b4951b3014a3c4a8986864522537cf19028e397a519c36f066a0a2451945718ae23ad2534c5372c1927be19f89ee94b718ccab7423b804a08ea529c52d1ae5005e29a80168eeb0f5c3ba4a4b8a4e514251ec5271bf518263a78608830b06146be4a3b89ce494251ac3771ba11886293862092a701044a941978b1a065a50fc591234126161988984941f36945c04a05804a3622116c347045927fe0bd962293f350e451d46a786d21a9a4f7c363217927ae44d913a93b30d94a0e41c797ae071a4e0c33f140926ee19f93e8933f0dcc68a4999804a) (ReplayFast.packedGroup 6 0x24a6485851692231494511454b8a962502388ce7b208e497c81a454b8a961d4c23c8a4b0e2123861d686208e23152c48888cb0ea619748d9847928d2155c99285c92761152e388854b0a4e24442ab875512811c4623c8710917b148c6f147118e2224442aa88fd119628c41c4838b00fe1fe6746904124be41522a5c8cb02ea22f43fc854b126e28e23fcc945146d152e1b388cb0a420d142a5892908be0f7c3fc837e917b242448288bd0a42288c4704937926e252a4a2c905126e2512488c957122226e44888957119628e449b890894370d946f149ad8da613024abc9410aa6517a4a0c711119628c40ba894111fa24de22f895687bf0e241c5807f07bd245e2cb862311ce46ca488c4e702ea23861b38995126e563447848c580fe15d2413c81d104d208630586b51a291e861c4838d10411c4646583890f4223142948175125222f4470807f0e22252c3a889931222186c05e90608e231e840ba88bd119624a43888647122e51e40958971870654cc0eb47118f4205d4465892911c2175c388838291c3117423288e0918b23143d08a1a918b1e844658389071a185c290834529622294414842f08ba05d449447a1935a232c4b887a08ff31fe440147a1918a1e8454289ad0a46242453b8da111c623c452fc10f14bd29de48488d106ce378a462c9ad118a232c4b8c45d11c123161bc87a1135a148c1c4838d150a236c53b835b12e220b421880c5118925c61a1877f0f6e5244ade89708f430e241c687a094ef26b4291837311b60d5c53b4a85935a241253bd69111a120861a28521104126e60ba894a936b04d44e0498da9724332465c475119613b44c68a1b101614a438a89b507120e2c0ba8557117a252c497875512821194a3f8937137240b4893932b074e10740d74a1b82ea25124fcc3a727b526c61b3958c932b0d9c48d498d89da232c4da8995120a1c54294880b12120d9c48d88f1090a26324cac9b509da232c4ca89b107061ff43d7957914a926c64da880b07061ff43d7957914b926b62328956932b26d41b3891b2b1a28fc4da83672b1a232c2768a55090a149c38a898d8a2e25f61c4838b076e1074995902f074e06ba48fc3112609246e1c7838b0a6e1b6c97c9334919713b446548218c2e2084a5841eb8bb201f40c381ea9197232c48d89b5068a05d448f894b0a4e155c3a9894107061ff484994b1125d247e4da88cb0a4a246c2938557123e29741bc95011ae226f44be83830ffa1ebc84990ab28ba427ca0f810f014e1ad430584b3096253c41d3848929ae15945fc491f8e3a286ca5e95790f5e1ff4895891f0ea626c4ae28994923f1d644d6953113191f7e1db84df2b2a571c245848d0d121f7c2bb83a90ac9246e48d89191369246e4da8367123605d449b958d147d246e4da8367068a246c278852506fe1fec848930326c61b4c8e4817513f1246e4da8367068a288c1bf87fb0ffa424484987230d6a201c31083a7213626d41b381751236047c2b2946d123e1b7439c89b92c11288e1b3834511c6240ca8648cb936a0d14465890906ce13b40ba88bd0a4a149c6d088f111c6543424290b69197232c0ba88bc91971c5c4da84ed0a4e155c3a988fd2a0223444e788c51196024c30b88e891970d8c1b288d72162232a4dac8dd08ea26d40ba892309da202c50c85270aae1d4c5088a1b13f527e60a1891e936b28844fc8a19136a1d6451e4a1b87120e3423287a0936b286c500853702ea248c386838f071a05444da4a1b88ea13ac1db8a1b265605b4228961f083a102c209803f035d286e2ab850b1ae527e65108a23143628444fc87b3105229dc29189fa94ef0e241c689fb08ca02ec21849f993f6054438789f902b6078429b810f136e280452fc6cd2135288e3aa8dda943705d44914a1786ba236a4abc389071a55e429189569407182c68a49f987120e3c1c6852301761fcc3d688232af210c42328a1093730edc49b49b58a4a14243db81cb13f5267e30b941e8f43185c3d0489586e6236a2afd27b0ae50af60ce85e9041108d611a82ac844f0b3c0b9403186aa2a141aa812529b600c404d837105020b1402182350d0e26d4937855f003e088407381728063089c0ba89b9000614741b8828106aa1ad436786c713f2223c44a909310565aac29f8533142e00c4ab28654806300c41aa8281024a536c15e89af02ea267c61149f98d8e1b3c35a822702ea26e4001851d29b627e450196ab114e20ac29f8a171b9e284a50bc1751372000c018835505020494a6d82bd135e267c9e54a13a9ba16349444a0380620d54140812529b60af44d781751776267c383870b18461b4c36d85d91856309ca6e8a35251127e636386cf0d6a536c04d83390a5e0dc414080c92892356c937801f03a6373c18049b98062089c1aa8281024a536c15e89af014e05d41b88b0d156214744dc88491096213484887d321261de45428339133e2c2c4fc8b1314060b1435a86cf0d8e5aac383870b15861b4c2ec8d5b29ba195c5874a038416029c0c3823515860d3c11549f984164cd4b0086db061e2b5c4cd82150d6a2b0c9d382c4937300c41138175161a14741aa8281024a536c15e89af2d7214fc5858535133e3d645894031844e05d415e89f900620d54140812529b60dc44dc838293f3536c0538371070620043ff87950f5227e403e936693f3))) (q (ReplayFast.packedGroup 6 0x1a5c18f8a3f0a6a1c3c191891d021e049418a89c28647118c47843178d2e0f7c29a83231432295428d831686471a5c1ef831f09860c8c1b3810f0a621c543f98485122e26f432487fb0ffe42443d4969502961b4c095912709ca10741e1817e904310740bf47f38a362312191c4c3021e1a5c1ef85350e1e0c7c4fd8323122e0c544db432388c6237218ac51b07120e3c1c6853b1092212c3f987e1104a0c54191842f10420a72465c60b0ebe4dda261c31f0d2e0f7c26189171196146c4de833f2ce25b0c3fd90912d2a4c0436989e111d2050c23491c909d22892465c69707be231629a831689873804053853513f6232c46e43df8d2e0c7c14783df0986298a2a5c6f50131130e1ef8a090986043c1ef89770a62152c4e488f7067e1c541b383df090a145c462896d067e0d9c1ef88c512fa28b24bbc3670986043c39a83df14f20d141bf87fb0ffa1ffc84890930f5204944e4814b025625dc6ec91c892ef0f7c53c8389094a128c3ad86bd2089130e1ef8a0906ce0f7c4bb8a79068a0dfc3fe909307be23dc1ef80031392130c403497786ce121429783df0e2a24dc2a586b5139219243ff87790e0e1b4c36e89e728da050c408d2c509c91a5e18f828f07be1a5c4088a7914c62a04abe85311412211c3a7838314e21ffc3d48779090a145c4bb8e01126e027435a82a30e161b4c2eb8905145a01149ed497786f2255a4a0c4e9236924de70085312c9e345248bc12514a63802484c74f26ee245c9dc4905890a0de40d794dd02e6207622684e490232044147831f0d2e0e241c5881d151e2864482837911d62a1caea945f014253044f689d10da60d8c19f837f04ee1fec40088030fca207c41582d524a6150c0958a3708b213a43ef481d90220c7c40e8a2111ba14c438a838907165864508846d0a86213c40f9253130d23f629884850d9a0494469c4e90961207618f88d3103a23ac423874f1b56118c526481dac3223f440e8daa91a7242452e88d188c636aa40ec46111d12046147831f0d2e29b45358a0111e223ac53287a18e9e211a34bc697140223c453683df14c60de4408897714ca263c4e14697926e1a5c4848a2112ee27540188a5d11a627c234bc9370a3a1a5c1bc88dd11d21e8447e94c1131e234234bc9370d2e1c5c28e83890716250440388a3103a494c2978987890a27cc28b84e912f925064a083790e3a0f7c4db898f0ec1250638b838b01a62504a23852f2cb10b2e1bc86f305951a5e49b89770a3a23ac4c387fd0ffe200c849877910560b4c2a1860b08b2118c4de8a4d132a197405086d32a3a1a5a4cac65d29b9261e1a2871d2b7a0dfc1b089870de627a44c789b2930f0f7c4c1c7490e9a19743b049778a3a52e4403493787be2a0426183df11ee0de41ef8a090e3a000c4e48d81100e1b4c45494630e9a1dfc3b0865f126d25b62748a2c8f4311843d048119022212c42a90930efe0bcc89589832a622692390c72126e9252e246813b023649624a0d46309a6136c82a491d8a360e241c6891d1c0123464df88d089870f7c28e8521148d0a3e147831f87be05da147c28f098604d40958941063e27ea461c51d1186201a18fc12b026a250418f851d129629544ca88e914ba23ac3a78a4c929729544ca884714b90c7e29983178a7e21543bf838f071a0c5c94b831d062a0dfa18bc31f062e0dfa4a0c5330a36235c05394db1296248c4d9837111a2146c49180a729b614bc05e894112d9252e053852f13b623741b880bd12ee2506107835902d604742b948d78a36232c46e88d700622344491c33f071e0e348a4831d063e4a5a465c389071a146c23188ca89870a3c491853307160e3c261883b109a14fc28d89fa92771ad4b34492f89121592491c28f0a660e2c1c784c3296e20fa147c3df1276248c54083df0a96282447b89c9125e0e0c3fd87fd0fb620dc849894109e20a3c3a7880714f10a3e1ef83791412152c4e488f707061ffc3d487fb0fb620dc4a089570a0213fc27888010f2a1ff441287e10fa60e3c1c58a711296261c4d089b9098e053436994dd243e18f44d58365041a561412e828f052603b49c249b987be04ac0a3944728f203544d580f506ca029c9a68e0114f126861ef88f707120e2c0a7814b00ee01fc0958a2d1e1645841f28f0892af043c0918956929714bc107894b021e255e08e814b025615ca4a5c35907be0e241c6816b148e029c2328430928b112c8fb856492831c5c29783df071e0e2c26184c102561b4ca2394dd01aa18f490f844b1356145c1b2848904ba1594106820f130d24de89589aa925f0f7ca2f805c8ebb1d7402e492387be265450443e792460f941f483e71d09248e4918e7107fa39ca491c3ff0802414248ec0a71197282c218454b87be000c47b43df8a96237446589f307be117c4fd43df8a9623741ef89fa92371d448834827878602321efc54b119627cc1c4838d02ea248c29180bb07be209c21849118da6364a481d5470bdd1c4684987af2156240c84f454b9196152c3888a248ff31d5442947118e22154c2a58175125e0d0c2738a3f132a2974883946328be26843698a4d06ca2472388c54b0ff223a429387110aae11e452647f98a9605d4474892f0e2229343a9875514ba29541b3891b122228fa388c54b1196289403f846b0e2215541c4838b0ff11c461c4838b0e21) (q (ReplayFast.packedGroup 6 0x1e6667f953127961e6464b834b221233ca3ccd5311a064f2c072846d28f203ac1ba8cf30a3a15044259093042a0d6430b91090e3e0c3c35a91390c7a09cc03789c311320cdc01282c48d171e6464b831f1392147434586e319e60d2c67f846d17661da2411c36921411e6662f868b19fe27240bb8799041a0bcc45287d72c5e21aa3ccc31f1392147434586e306f2317c67f846d02ee308c679861713da13f410794db006227d40538cbd025610d41b48823105a209441487e50f3221dc45294590cfa52c412a938893db27243458cff063e11b428e86e319e6185c2a0884f0ef62ecc33e468b93921a2c1bc94c1131e1b4c6b28c968d17317c4e48177063e340c28e8cf30d16212c84989ed100e325a4f6cd0306da33cc345851d08c644e431e884f0f2a27b403e8bdb00ee01fc171963719d127b6b1780fc93d308541ac837528720aa49a281b904de36fc08d92250506144c72249e7a92653f418195b69393272418f49e18a5e035407480e301f205fca9449db8d0e51244eac41d03a927460538399086127264e48d00939b0d94106949d28f527264688d2c938748948588144937f0b34a6e46e39a06317c3718cfe937b540464b49b398fa55b463849a5a9562692034c2a900d126960e58c30934311b42318d2a92cf0d2c88447f79a8655b46974787900e2dba2f0d01d1cc64a8c8084439838626421c4c35b11b50c7e18f84f1161610e41bc8787071205d446d8aa106ae5a44576438988722c2c3c38b2f0fee2a841c485e115910e26597843916161e1c18f84f107111fde0ba87868537140427f87f12a160a6a3c3cb0b08722cac3c39619165a259c6d54787965610e45858b2f0f0e26843fb8adc934351c421c47f7961610e43c38b2d06ca4cbc30b8b20887310e45978b0b16620d9c18f84f10a6a2cac0ba8aa11bc62bb43fb936b0c161b34471810f101a1ff44128755165a14a427e85550aa612cc25883990b3212242438b21221e10bc564845d0c4e2c5c01183a70772250e2b2911a8fef0c7c5988535165610e4597817515422c2c1b384f11bc6214c5764439966210e43fb8aa091db1ff400e47f796420c7c29a8b2b16162684564834506ce13c46c88aed2a1a024c47196a30d6a182c30b842b085a043c0538b2d0a4e11e43fb8553096612c40cf95070912121c2b28453245a1a247e747f786a6379c81c8ddb299e448c162470186a60664140894289071c0415f4439863e2cc429a817516550c7e21c8b2b090614a4585831f16620de43a888db02ea264c19e835715422b245768d6f018a2c8218fc43916560c7c585836711da1fdc56448ed89062c2c1a188ed165a25f456e8375042a0d6c38a880d0ff653ac848863d26c61b74075947915fa261e175827292fb0d9c844931091db120c21c8b2b266e2b2458583670fef443c590448388722cac18f8b2f08722cac58589a11592120c59885e18bc22cb4a98898712f917861a885250ea64ebc4e68add0da60d946f18aed01265a8c30580a71bb6567c58b8ab70bba37fa241c483165a261c4d94483851e268456495c515ba0d9c1a8852502a21c344768b21101a0c4c3fe950d0126238ca7586bb0d6e184421281110c961fdc241879a871336e41c48b2c88732c2c1c18803105610e45969489164110e621c85e10f422cc458589a52cce51d24dbc30d05f926aea3c80eb285a4efc0a289eb020a38024d2c51b1641248e1a091488bc317845988b2f16160d144d5878786f214744c794c1137e2bb22f0cb2f2d9a2c2a21ccaa1134a1e1c21c8b0b06861d3c596961d0bc22b24a988add06ca259c89f45e1954226943c384390e9e2cb44918b2088732cc421c8b2d2c3a2a84590846116160d0cb3c4439934a2a8458584390a5a58742a08459068626dc564835b0c5a2c8422d8b1729d61ccc31e86c30d92071c2f0869a936f2c840628312934b2a845978351134a26ae5969109164126964d589a515922cbc5508b0b06f20d44ae2898f15ba2bb41b296649357594c3c349a5934a2cba3c3c9ab136e2cbc3c38b31137314b44c94787964258745508787165a118458583432cd51e1e4db8b2f0f0e26aa4dbc9b716622a841a88b212212517c59649b795420d44b0e8b0b2cf22c2c5508b210eae26ce3fe951a93572b244d28b2f1542214ca438aec934b2a844d0c8b91641261e1a8909329622c824becadd0ffa44aa4bbc34512db4c0c84395bc92cf118459049219242546a491c96729110c7e0ba8aa0851f0a3c0ab831e91130dcc37989828ee31dc4444491d8e620e1426e48f7864e1d2c9f1800c8c07121429687150e5a43e43648327001a180c3a548f18a5a026439648e984361a1a46ec3730dd61d32359c48b0d651826328860890e3106c438481da9ba121440e944691af1bcc51a48d386ca5632462c76100b91fce38e875a8d2f06bc0b942af855e511a261c7410e610f7e2c8858f1a290efe1e184de871f10741c6c52f028206bc0bf89f887170de42b943898c322e0218bc6bd1aa50c561df932a851f0a3c18f869707be0c5c18a43238a5e1214469431d890a250218bc70f0a3a0c5c29a838f071a4a5c18e94670da65b3428e88dd0a7e213c40f848507120e2c929894113e50c5e28e8535062e270c4918a00862f14d451f851d0a7e21543bf94db014e235c4368a00862b0a3c18b8a6b07be) (ReplayFast.packedGroup 6 0x141ae846d0e2a150c42587d310e633cc64b834706ee11b405e88cf278a082c06a8583243d21ce2368543109e25643bd884b104a1f4c1268735051a33cc236851b017a186c2618435086608bc340867d083200dc43946e399fe02b46118c5f041a0c7c236854310961f4c3718c97068e33cc467c0bd0c3608c2371cc23063e11b42a1884f12b21e5442588250fa60a34679846d017a186c1178a09002a10ca084c51f0a362e7a056c177000a02b4072821506ea253c075947902122f1c0a240e581ca083c47d4395860e3e820eac62f0c4e008a056c31f015a256c18f80ad19fa34f40028395063e017469e879f000631ecadb830719ba3e847c09483036e3e8c5fa854f2cfd02b605680fb93c20c7a056c31f000a1b8c67f89a10a86213c3ca853106b633cc0ea854318be21343bc884f0ef61e54423835b2b6e32f407d8c97060e02b47d08f8109de153c20281b7040e2f6a07dc8cf1a2a03ec305933317b5233e35a82d92a3e1c1a07dc1991a2a182c34091350ba233a4a7e80770112021c07e80fb119e029c06a82172725046e18181990502046ca5749e1934236aa371c6e30a3633ca1cac79f0a620e0c400879506b6075610789e103aa511a08dc39526a257c410b811b003d130e2ea86150d0104b6320860f0cf902b62368543109e1dec2988f8d015a18f426186690cc619fc04c948c815b11b42a1884d0ef2213c3ca88490fca0da4a6e90170da6190412a90a10e121c1c07d9459025a175435c807b015a1fd2508cd030dba32f2505c36f270125764ae8c3e9403576c45849ff87de45ea4d9d1f108a91e661b38798934b0c7c06887f71d7d265e3d7908e92bb1b7460c4877ab1e2eba42ccd2f0dba334a3fbc7f7017a02ec5ab47f7986202e45cf479f88da565a002c005063e34046968877175a1e5ea649578805b024471e40058f2e0014016868a8c9b1934437879e805b0c7c0ba802d299226923dccd470ff907ae38c912e800b001410a95af03d50a3e9c887fc83d71a2c0028797063e51e409581752a6207ac3fb875906ce56344b889bc83d72e7c5d58d9b175d05263b187b881ff0b34a3140058f2e0c7c34581eb000a03fc4d287b30f5e1f5c3fe8db9029244ac63841498292265ca8d8c3e80430a3c0104835851e58aa3fac28f13fd1f3e147908a8ed70a3c3b54773851e1dca3b1c28f0ec51e7e14787f48f0f0a3c41a476f851e21622adc28f0ab51d9614787648ecf0a3c3b742ad851e1d9a07fc68b0f2e03fc0f54149a97a300a07fc00514420c7ca5e817516ad00b65cf94bd16ad0016002831f0a4a11e46dc80ff18e234bc1b2898d062656946cb88e3194a029c35a860b021e0d4cacf802d06e20a049aa82c5034a0ab44fa82170d0d00b65f58d2f18e21bec0168cd281ff55e43d787fd11a6203463f4005944228446dc84790a42286418f834522564c6c6cb87fd10021ffc35a860b21261e543d4800502ea1e1c2938a0109da2d1403e80ff06e21e7c06a817302560524087895d074e12ca3cfc0fb2b9203d207fcb45175e1bec5bf802dab7e0c2c36e892a800b0a3c89587ff0f5220043ca852102ea24cc5ca8dcd00fe25c422f8ddf141203ec07f802d015a03643cf800483d71e5c18f868b03d61f3c4d98c31295228844d9c5210c2e52f46cb836518051f3e69594bd187907ae511831f1416149418f89b32ada44acb4883650ffa2004652931b1b2e1ebc3e786b50c165a8c85580a7021e53c45f581eb0489288e51181751755288e50c834507021ff484994b1144305d45cf4a1986ca28460ba8b64941734ac4698c7c93e7018c4d449bd947a34423cbc8770d161e5c4f94997841a265a3cbcb8919e622e461195c517120c7c67981cb0f6e22a484f86b50176512c30588b9184626f45008bdb00fa0c7c5c48cf31172308c05d944b0c16072c3db88a9213e1ad44de8a0108f21ec43d483510a4a057c06a87971b7a48245088bdb18be32f4adf830b2bdd28061a98a008f2f035418f8db91a06317c4de81cb0f5a424405d944b0c161ec43d488b91846567c505879714230dc453a4797997a0c2c3cb4a0b81aa0db436986fb274a1ce41b8825502e647fc7574a0980fe572a500d4bf033246024f9c877063e2e244f98cfe93f71c0c33f49f980fe57e24f9d56d19e521fe03f846b0bae21fc07e49f186e627b63a9957a819f0fbc067918f2355276e2a88e8c939315542a8904090ef05d4345c31f0d16272467e8d3f10ee57144ed487799fa34fc1a28d3d07061ff4849887693931a2c69f831f139231ea4edcc3b297a34a2358d0930e1a0b4c3589156939333f40018caf06ca34a44c7c5211b99257625984b1074a121c24481c70aee159471c4877a96234a2416c34506ca0dec3fe870d269a1864106948f0d6313e4116468b93920c7c345882d1b56118c35888772d9a34ba43bc3750a3a28d44c786d31b023292358c31f08c61ac418f8463068a14746388d2f06ca425a358c3792982263c3698d6519490bb610a83750e2e28d432f95830676437c35882ed0df914561b8817303ab276c343851506720752416c31f134220b2435c58329b920b66d5868a8f330d9463f468b863e272428e81770d161e64ae28cf31846118c9ba861f017a229445388291056257421a47998a3a33fc2368799184636cc179861909fa2294414938719e5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6bc4ee89d4846f1b748c3930082a711dc3ef40fb85b607ac0dc826a81f3051c78d40ad9132554410b894e812f025c05680050a521d5423c855701f60c7c99b80f90fee08dc2ac87970e7a1cb487c86b5064e0cac0a980eb0cc21a9c21141538fee1e5c1e2879902a6192c1bd910f0ffa20043ff893316ca2dbc5d787d30f2a1de4106822b14120a8c38581890daa1b643e74797878a32946b78b9e8e7b001404b80ad0eaa0c7c99b80f901f611e411b85590c1628f43fb864b01d6198422a90b5232d1a9e075866108aa0fc434f464b878a1e640a9837b221e1ff45b287d3276d156604b80ad0ff20012211d69b04e508de3aa93370fee33cc6118b8929221ecc3ca8a091bb633a20a9cc3116ae302c6018523143503ee0029619015b02b404b8005063e054c48d80fb1a8634ac1b380f9046d03ee002809702a6246c056831f02ea108c5cf83431a5e0d9c1c087ff0f5203ec51e88531a22329408b8dde81f7246c38a837528f203ac2aa8559194a0d5c9b5860b0c96085485889c3244a189c31782a90016226c07d464b973e0d0c697836707021ff43e987fb21221fdc618873d046213c41059363295e21622accb9f068634bc1b383810ff6424438a96911ade13c43fb94eb26c60d6c10a863d130e2162211c31f000a025c056815302ea11942ac83672b1a0e0c21188010f2a207c3bd83e1172a11d47e84423863e025c23285550845156632591070ab1192e3a885598f2e2eba1f0c4650bae44d403f89f9085a0f820a9c0ad012e0c7c0a98d2b18fa0d940ba8237ab1a2eaa0a9c31f015a001404b815318e203e45cf8237134a14a41ad90f90c160d941a1838110021dec4c98d2f0c8e19f423589bc846f2e7c1a18c7106ca1c543a883811a5e1fec3fe897d21221ebc278938302ba1cf4669810f06b6378c65294af05024dac36682370589054e18f80ad000a025c294846501f215643258367134a56341ad8b6521f2191c30581528c9702b400280970a520c7c4d289930f3256345d745598ea21e64ac68baf16ca191c232838310021dec33f85d7172a11d4211c5531f89054e43c8382815b02b467f831f012e33cca3c8175171202ec232842302a603446118edb0c3611d42ac4153812e51e4211831f000a33cc48d8175171202ec232852906b6054c87c84750c16156643f8ce888470c7c002809719e6246c0ba8b89017611942aa855302a60344769415382560c7c679809706ea05d45c48153192e0784155c11721fd054e681831f19e62e2405d80050e2a42c44e18cbd0df636f436e8ed8815b33fc62f8005012e33cc0568d030c8e0db418f846501f22e2405d852312aa054c64b834903c21eb43d987b121221e54414877b0fc603f408b89f900fa4c4439c84fd13f610c4420829e82a7148c05d80ad1a06365498a40f982ea025a056c5290ea2211c4c98b8912aa308a04bc1770ab233f40568d29063e00143d08d4106ce025cae280eb0cc230ec05e947b0ffa20043e987951412346c23b8e3908a6106c04c8d152b5e182c105915c812f00143d08d4106ce14c41ae8d29063e000c657833f14c231ec3538c3b017a0834a3d87fb0ffa20043e98795276e08ac504860b0316062468d873308ee0aac07c84230d921b0c2bb8153012e035443540978fb603d412e8257012e01e432587cb83821d9c3e5415382a609e448940f988ee03e406a86c90d8615dc435ce3908a6106c04c46a7863e31ec00287a11a820d9c0018caf067e0e043fd87fd0fc221ac1558cdd018e0324343853102c2256428a42ab855609dc353486b800a0d74298862d0e661ad418f8003195e3804087829f030e091239ecc3121062e7a2acc1770e7a21ac48683670a6a1cd418f966712a230c41a0947528f653ac27c87fb0ffe18f484887a92d2a21642ac80eb28f24efc09594a317d515661b38c3128f61ffc3d487fd000a0d74387871518e2244c018837104ea32944ab833b1c02029c94d85591196345420d849d1e1d1cf60bb8005015a2434435862d1a2a1ad41b385351b5611641c187fb0ffe42443bc873d0e1618f42e8869a921b05dc43580ad000a0c7c3d088d11a5d21ae18f890d27962684611886b27922e22435c31f19e6118c4d08c23121a340c4a8884f0f2a4fac5ed80ad000a21ac4d5c661135521ae18f84631342308c4868d0312a2213c3ca884b104a02f428d80ad000a317c50480f906da33a406a913908ee18f42298e39082e106c435843493c3026468a49a1921a4f2c056800513422e24a4395f7192d268618f890d1a0633cc4a8884d0f52001428d93cf197a14c41b8820f12ae14540b68959a67a1592486c177000a1e8405648cb8fa60cfc1b2820d2bc65612371c0c9003d0f161a1833f16dd03ee1e29172815b0c7c05680fb19fa000c6578c3b068e1b8c7048ba88dc703ec18f86e312b51e7e1b892868dc703ec18f8d3d0f3e1b8a435c09914051b8e07d831f000a1c540568d3d000630ec657834719fa0e0c3fe87d310021e543bd835d1a520de405e861b119e03e433e820b01aa18f443540fb81f61b8a439d3ed0c691b8e18f80050dc602b461193cb19fe11b468193c7171221cc1ba875f27724ddc2a1860b0b2e21244278a7b2122256431e930117b632f40e280eb04e6087431a487399fe340c2368c5f11962432371ccff015a1b8c0bb831f1846) (q (ReplayFast.packedGroup 6 0x2c5e29c868d288e1d6c0bb8531060e2b8c37f8b1708b21a4c68a86b51642477c369887a96434b247d14b1795c62bb457ec45523be1a148c98d1495db44141e183948d1b05b40a08ae30a721a3405080730eb60234b7380391c0205da346c13b15c614e437f807515da1d6c57e868d0d262c8458b8456964314e426b843b2ace05da57ec53915c62bb43ad814102761bfc03a8afd072a1a243478453162f107420d8b0b844205dc1ae8d1525ae473a57ed105222e196422a4395860e0e5456a80912ca92bb6183865d06f21d342698fa295c7119c29c847d0ec205dc48b839494bb551c52e4adda32a0e1256ac201255a081a0e8c21503a12b2627491c8903b050c379881c9543441455084de932f424c4cb4ab7874e564226ec5bf09b9298653093fb0115265e998899695434414aa74a918e364a62547d24d09692a363718161273d29761ef85ee944f0edcab98a5d2236289a543cb3b08c22ca2542cef101e2394a540c43f0ef929e634f869d08aa163c1db83c10be5122e24584e294ef17a4011487f8b2e0b1221ecf2b1e9a051c741443990fe3bd2144c43d0ef907460e7833b0512074421c4a758e2a14b48934a718e2e145a052c17302761a5c20e80a494db163cad14a6b82da25ea2fbc5610bed122e24586f894cb12149fd8a610119298e89e84ab0e6529860318067265529761db88ac827b04f46bc4a4d88aa1144901841b1499295610196f1222d29362e19174948f067410141e39ece3e140f18fd2947f11b469b40f981f23d0a51cc55d251528de9788244946317fc2294a2d9b7a481a513d3e30ce1289628e851b18ed209ea79882709bd288e236846318e9288613b95c094372e4468795a728b928661b1836515a9280e2de963093f717242de841292eb14e423187e32d9a25d2157c6f3055d27e610a8d8893ab3f4477a80f11cad270e2f4869a937b33ec64f81e11721269608b8c9493430e9c205499b868a0d0c5dc498788ee0edc0a981af12fb038cb494965807e44f24a2c7332522075249fc35b0a5a121437486ef03aa21c404c87328f7f111c963448f81a60de4b2e44238752104203ac07528850af638b8215127d01d603a8717090a14bc28b841d08362514aea865d12ca083c1ac83792a62108ca6e8697035e27d4adb8013023a1ba437788e7258a10fc183816b0f7e481c15e8dc3091e25f44c09519181e38f24bed1230b2638f24a2c53900ea1c5c242852f0a2e107420d820f06f2241434b84230dde251408e80d30ec2026449b49598bda1a843a0869a916b3b6474080ed1dfd108e21185728ab306648464337a1d6244a047c46d08c633da006c3790c4a18ac473800d0d0a537203ac075066e2c4c047820f0a721a9c48b8af50d6a121429887150a2e106c20e8099035e0f04a3c84e515ca1b4c1b287072672192219bc539011e1a9c48b820f090a0cdc1b385310e2a01d428b841b083a02640d783c10e7a139428d86d3116a1924575433780ea023c38a85310a721a9c35a84851612146c29a853f279e213457b877928da050c2ac8706848f4e6c0a5408f866e091c03a946d2a5625645898b3d16522c7c582845b011d0cde12380752a5651b427485390eb625645898b3d160a0cdcaa58d530d6a0c8a4acc5350a7e21543bf93cf15ee546c5814247848e1214435c52f1191091e03a952b090a21ac4ac8247021a590a123c97d10c62c441238ae692fb2c4c59e8d8115e92566107852f06b205ac08e856490d721aca6d493382da4caa435c0c910d5244e1408300921b218cb5b8ad6916b421cb4a487fa9d23f42435c94b0ac9210601295fc905327744a747f7a06e1dd4513902c878b0d9c18ac36d2d6502960a081af13ba0292086c0c70fed01d629c810d12960d64297820f0062552c48b94db018e06bc00f8227062a13a44fa856507860cbc1b091df0da60f14a3387e30a8621343bc882900ea02440cc94ff058920a69d285cb033258c416243c58a72147428d89751b5633e218ac485062a53ea086c10d078a51e41ac84850a5e083c41484e912161f8c8938543083a212c426885521261de43bf884110f221aca3680e90aca05fc91e486b98b221aa43ccc9f2746343a435c37f0c920d1465b48418a5e242c893841b0a721a9c35a809907825852414c52f090a4caca7983c31216449c20e817f072d0f160b6820f028204ec1e2448d8aca123496284de8fc711a42318d18866f0c1c80e422786ea089a199c543278603f2123c6bd1335043629a8539090a043428e851b066632ac67c833f06ce0dfc3fd90910e761b741238cd912ea050c4b74333821a146c107852f090a14e438a8517083a106c0d786a70d921b0c04c83c12656139427484a50da6170c37a8307066603a421f808d0fc60d9cb4a88b5116e20ac3bf854308d2192465043338a6a05cc2bc836108b25b0439d410d841e043409d8422821b083c2978485066e05cc197833306c2145c20e873d0786007c0bf810c8e7b121427286d328cd0cde107852f090a0d6407180e90aca05fc0b5810d066e0a1c28b873d258a10fc99584e9240e0c1c3f147f7819206ba3f1cdc30fbf11a4a91419b842a066a3ccc03b1c011e5e0ea8d148e7b4b1427286d310c5066e1ac819a8dc7031c37146a7a7723454316875e8c9708541204559a58a590a168c1b705a1108e2b28141078b) (ReplayFast.packedGroup 6 0x146c27e413d828604f42b9438f8e2a1df420e852d15220f041e1809915c50a265529491159906566e58aa9018a2b4202dc39508b6016c1c78289032a1f8c4ba96cd164d065603a8b1708b60e541c7832300b6187ca21837f032a14745128d3b19b21e2461b4195900620ac3fe909328ea34ecad988070d6a0654656432386820d1461b4195824a0c8a02dc38f051214e44448a6b00b606542334add974a5b345d348fd8ca623f2531c04914c51f8e3f18f5a82370d6408d423786d608da4d7c357135d006e2cd801a872f14441cb4a21a3a62b722f3c62b0bcd270e31589c2855f050c15748418692288215cc2b910812ace03a8096944f0fa492f49d380c24822491c21525c9243e1b789d28a1b0da448743978a1a0e5a456c339289111a61ad862d0e650e3e144839508b60e3c491871508b211a4298835d00ea245c3be8a91083a08842a5805b060e4ee445d901d0d861b2425286590af238040b8965b25b111a6b0c88ad08d23d6c4638a9e92470a241c78466915b2e4c4638d1890230d941b18c54871f1c54a21897b071e1df23efd573144e170c48a445b8512118c1ca87df08b629ac28d807515124bd484b8a8910222cf222dc7df0a360a24231845b072a58644568075163e2b145448922915b1f7cb0c828908c60e544568a8986ca0d9c57248ad80ea0edc38a851b0512118c1ca8459115a14d499f93cf229218f419e8341067e55cc83f8ac12c722afa456c39500ea586428d828908c62b945688383068208346d787fb22922aa427f85010fe2245c57a8277162e2c123efc28908c2118c1ca87df00ea2ce457088ad15991f7e28d828908c2118c1ca87df00ea2a1c5668367124714d449147df8e2a146c144846108c60e541bc807515c22b341b28341041a1da46d791490ff62a9427f85010fe20d74423827500b60ceca368605263d1cc628e83452291187e1b2836718f115ae28f8a88872b0a241ca87df16120a241ca87df08b62c1a1cac73126e20a245598075072a15ac9e78b17197515ae2318b1115860d3c30f856a95671cc41448539111229ac03a805b011e18dc6e38fea94d714e4444805b28bd23f632c88fc8e632bf45598cfb0a6a0a2422c8075161230843ef93c9170e14c41ae8b2114d651b4ab98cbb0e6248d2590cab316120a243ef805b162f050c4bd4ab38512116457e845b08c6146c56b8b13160e0db49e783b7267e243457b863d0da6050c5594b0b86ae06043974afdac320a240478b0f011e1184584425184a21e2a576d49118552b8e0bf8936903701d440d4a81917623f604c86851a2922b61b288ac9037206c58447999a161e64614486b99864dd46094811915a2b42144cdab05111cf60cc830a87630b1430594a685130ec49b8828918ba319403a8ad717fe1bfc27ec85b26ea187c27e92f68c1b33e45888c29102233ba144c3b126e214e403a860d0512050ca368177072a0db4242886b0e790e561ca8b1285130a2457b83151625183603a83b10a72222402d828901a6517c5848b11158618f43068b0e876336ac47e83b118ba319c28d85350a82212c3d7807517fe52445b08ad70512152e0a1854b28d90ec647e85390762050ca3681770a97038c074854a902302f4504454b8a621c54242817f152220442a5893687630a2457b8b0916260da41d84a1f818a2b0a460c51f0a86212442590910f5e230467d8a03a79e32ea460d49111824c0461549978ebe214a47ed443108e207402d48c1ad4a2de2456c61f265d220e1a9899690372c4442d8ac28f7b5a9c5c7441f883e2e423ccc61b0cf91e2698090870ed30d0444f4721868a1c82306c34f0ed1107e5bc83158a6a1832144c07500b636ac3de82890f120c5428d8799083d0a2603a805b051236aca2f878907291ef66d5828900b632eca2f8cfb2d3e150a3c4c85302a90a2603a805b0a721e2403a8dab00b614e49b8841f1fa205dc1448395062a1e6636e9464851336ec14480d28f1305dc9bb93b90a62165c54886348dff2ffc05e8c5c883f304c6618cbb2742314a1d8c6dd0a36519210fc41f043d0e566878c67185602869d08cfa80e752f4608405b80b601d429c839501c603a41d880a100e61d6c8de81770d1b2264700439580b60e541db8539076211dc0508455115a1d6c32c86850ca623021d8c05b072a14e43b088fd02ed07fe266820280b7016c535839480b70e541db853900b6511c0bb875b0ebe11dc57e405b872a0edc29c86ff00ea04ec02d847708aa114434286530cba1074585875a80b7050409d8307076e0f2437f84b90ebe1d8482495b702ee016caa383df0be2011c0ff8409080e2932023c1b3008e010c700405b8a620d74183805b0f0213349da82010f7a345202dc30729023bb47d28f9f1c963e0402d83b11106206c7d48789230a48ac7d68eb30e064a2496c8faa872b2b8c29c839501421d6c48b8176899b00e43cc43958d1a2b8c29c8b17072a1a3c266874f02ee345453a85110892280c27244cd95c60e543448695162e03a4071868d0a721bfc3ad83792982287c0bb8a812b2a4c9483f84cd11ce05fc2c984b4950314e40bb852f09a90e5658b80e90d1a14e437f8a810eb60e5421f8a74872b2bb41ca944f23bd2a0607485392b6e0e545408176962f1a345718539288e05cc0bb875b06622c5c344868f2c3e3454a9683c10131))) (q (ReplayFast.packedGroup 6 0x14f4426877910961ebc4de8d150d6a22743568cc481ef146c02d93cb01562c4c231853d10961ebc50d8097162603dc9e584631a1e216c61583590a3614f4426877910921f9429c875b024a536c01889e9198a1bec63381350dc20da4982889d1eaa40ac13a86b502de08d416240f7a796118c28d853d1096424c43c40e58422035c3b640ab8a7202ac07b899701ee02ac072805b012e4f2c134895110924244983884b212621ac3d79335061e513401887bc84e7071413940f78156039402d8097279614e43af80f7072a25444268779288624ec9dc43958a362c3c573846111f21b6c29d8a9b109a2e2c9dc40f784d2118c4a889670db221244258d0b185242443e980bd0c3603da134cac3161e222458840ab81ca016c9e580970a36510c134846312a2212442790910f2a4c1c05583950bc20dd401886db15da1cdc9f5863d17a250b4075947927aa27ac34645e1a88602ac02d80970a3623021cac0ab288609a402d809701ca25444249091260e212c849803110d50c5623186ff18ca0e545ff40ab80b6025c134895110924244983884f0f2a118ca2180e5062a17840558c89180e4facae88bcc81570d742988951109a1de43d4884b104a212484884630ce6146c36d88510e0e1c2435a86bf0d72169c68a872f0c521a4c0238f6502f20a5cb098ddf029e052c2ef807b00f204bc43290f70f761dbc156970d22a6106405584308bc32544426877910961f4c42490910db6580499a86ff17fe0c6c18787070d6a566468a431592a2212484893071096424c23193cb0a721d6c43583150bc218ac36ccc0710b63272315c8c32ba22f82134d44301ca016c04b93cb0a3614fc4249091260e2bdc1b8884b21262b8c1ae8531109a1de43d486db10a2243431e87070d6a3454397869301d6255c22a928d2c7638020e8cac329222a6a0e1c1d103d618ac0e181b92ad5074610a837106b2434452480c703a20cec13480e713211ab6107852f0db10396a21805b0a7203944a888491096424484986ad0ebe206c4298097260e146c0188cc10db6330c5279466903714e402d809701ca254442687792886206c356805b012e03944a8884921224c1c9e585e110a24cd431e830f11ae33048848cc291af14e43af846300b64f2c18a967d17be44245f046ada886016c04b851b0d5a27a4460c0310db60f14a3346ad80b6025c0728951109a1de4a2185390d5a206e49d86a68db314540b680e901c615940bf933c8d5b03944a888492122571402d80970bc31784b008c488bc3016c04b96010753230c632431583be01f418685e081cb510c28d805b012e4f2c36d8315161e118459586ad0c8e039456b43158db614e429f890d109621344f490930ef22b9c4038b110e0e1ad43534237826a528a0ebc2d7260a075c26483692205068e2158e1e826f1b9c9ae40f7868e421499a4075826a3d3a02dd44300b614e41d480750f420c5203ad443075214c438a80750a7204dc1d480f70346230403a944300b651e407592630cc204ac40d86d906220d0411b8c168db30d9cb638459071e11521d4c05b0a721b6418a83a90db303dc03a81a30646016ca3c812b0db2498c46b8925965223ac69c48d786ce5b34b638a3f164d1b6619186d910372ca44b88d188db30d9cb6696c726b62c9a36ac341067e30220d1c0f700b614e458481a3011e150c4249091118232ec980831519f5197e2eb900c834703dca21805b0e7e32ec0d187a119f64c041b586dd1162245c3f48c95273642820d1c0f700b61cfc9b88a03034633ea30fd3a3006232522dbd2ab192915061a0834316a913661b1873088cf03ac4ba441f8a5a4fb430144118c36187a07bc05b0a7203dc18a83a98346016a18ad4791bae487c33780eb131221d409d814109b6134c26c847d0836107400f88e7062a16dc1384315875202242f58410834728d437786e90cbe235c9d6853928f22534075817709b60c1c22b96212c3e106c20e95af232e008c0d7832b2232068c1048039124903de02d807501ee0c5422c846108c6107c5438467159a03ac29a83412ae618f4a75441f883e0c566d580f781ee0c542308463161d0c5618a944301ee14c438a80750a7204de3af93b9026e4dda18ac51b00b6150436a80bd072a343c18a873f19851b5658985351035150603a851b0e7e2bb207bc0f7083f118c28d805b0e7e498cab440f7918201d402d851b15da107c5898543109a1ea41238543109a1ea44278795017a0dd407b81d724c633c220fc51b00ea230420f805b16422bb429a85411096213c42688250f2a1de459593eb0a362cac05e85310e2a01d424289170a2e0c1c20b84350c16345435a86c90d86011c0dc83150e161c1c5e889d70ba21b6436a942d04121f3c266921896570c5457b4b2180ea2cac5908d0f162602f41ca4b2180ea2c82595cc2b1643146c29a85411096424c18a886a883f01d4460851b083d230639f805a883f230420f4afd8a6a0d9c8a44aed98560c54609461f8682443c18d861e8c27184c3b7465b8cb63de24fec84d0ef2213c3bd93330bb2182c4fe4ae3ad3a2c423c1c7630f0527f64fe8d1494d714c49bb83091615259e42d8c2712ce301a504caed172125d63308ef29113118442d46ad8a6a1ab439b47898c362ed230fd491018a58a22cfc59f141113f6302907f29b1116e079814e872b) (q (ReplayFast.packedGroup 6 0x52bc3058c392c6a0b12219cadd1b6e10c64638d2e86670054199851f170d0cce00a8333086210cc38a96b91092212c84887af19f62e1c501960105023174aef8c2127822c22219c4312d72212442590910f5e424c67d8b8719f25804a2e941f18ba029c30592b1184252ac5844431ad720f8642587af075316dc5c34333802a016c67943158e8e195c45d42e382e60dc466241c98392465a0e1c37106b208540e142278d0e089a00ac0150a36016c6db8096855323ac507426986c6247cade418586b659da096c353295d02ce1b28648802b061400a80b308c6146c02d80970a66150c424884b109a20dc4128779288609a43d08847025a03ac3379479243e04ac36984c9098a0ebc281847f08ae107420d86d306ba0aa4393863505c653d409188fa855353fc68a412d80b6005405981852886025c13487a108c6150c427879510961f4c42487db025a18f4334866313c2182c907863514f6166c6138c63017a4fac106833317be08c403b830f2b9a080a096c05b002a02cc0c29443012e09a43d084630a86212c4128849106e14cc28d94dd0da604b405e859f278a0ccc06a807b00f2511c09584c50a06120421a84310c3618748fa8a0d18c6202406b8762825b0054a6e805b01660614a21809704d21e841bc84630a86213c40f87950ef6309c1f08bff0c8a04b426189730da60d7418a8c0729b64dac018929b06120aa437e431588c6150c42687790f52212c412870712ae1ad435c8e011a2a1e1c053860b101e0ccc8f3843284d3118c2a1884f0ef614cc1bc853913061b4c18a86370ec2034c31e87991fd6216c134431588c6150c42687790f52213c3ca884b21261f4c42487e50a660de44a6865d0db24e8c383870918521ae44ab93eb17c20ea418a80eb277e542443543a998520d1c23193eb017a285428d820d0c1a167c115823108ee1f3c14b85a71e5106161d4851b01662acc23185330a7a00541bc805b0a7e510c0c286690cc621343d4884b104a14c404c89571a2a380430581d5014e121c3b68432830b54c429c84631566146c299853d109a1de43d4884b104a0de438b94dd0bc20024a98835b06f236b49b5954b13ea0c2c4cc812b029a061403b89e68bc31b4c38386b51a2a182c1ad89571c02029c063929b0866253c2c183992bb203a44c040c98d5a05da004c009000e0324346453f8d5a510a1d4c51b01662acc23185330a7a21343d4884b104a212441b801500b614e41d4876128c6034c369863d0b8605dc1ac86ad0dfa1aa435785e10a7e330a2f0c51b08c614cc29e884d0f52213c3bd884b104a212441b8a67198214fe09a953f098a043c28182e28753146c55984630a6614f442687790f52212c84988490fca0de429c944306b20bb44a689830da61ab4adb830707522acc38485d10a7e4e8c2308cc28a7f322409a8237029a2f3403b820688c304d441140c3826a1b8441140b38bc2005428d805b01660c7c299853f1092212c4268837104a1ea43bc876f06aa030c3d08b0f08c21cdc0188af68187146c061831e8edf146c299853f10961ebc0e8476d873212d229dc281024a536c8c88303135d09a630b8c268167178400a851b00b614ec18f85330a7e2124425884f109a20dc3e988250ef61ea413487a1158623645738b0f068e118430d933301662b5c37f8e01014e10d4281947926da487a37fc10f024604740a5812b044d09a628d80c38a6614fc425909315c502ce30d9379014e02cc06191351c02043c0a5814f026604bc13445e1802a146c02d85e10dfe0d4ca21809715ee14cc29f88491096213441b88250f521de44a68b0f08c21cde09a889d0dc254fc35a84c5021e140c23f82e285a30da4168418586f2551ca6e912110fa53d40c282c48dff178400a851b00b60c7c299853f10921f9457b8ae70c5a0da4a988ad68c5b09dc98245e18bc200c4a21462ba1261ebcadd433783321c5c1a994af042e0dcc1409565034e0694166868729ba0cdca2345e18d5a14ea1d4c3a9189114ee28d805b063e14cc29f884b0f5e2a6c9558ae6872b1ad436486c30e0e1b4c31942698f06021200ac01511a209a2171c52f02d6274425a42738fca4c12134c05b04d2005210ec1c506ba4b94136865b043a2a02134c31f0a3636da11ad6670a7d066e0cd82cf1245046e19a832b058103de47494ae81571b6c43140158a36016c04b93cb01562c4c231853d1096213c3e988250f2a03dc686823504d20a34a21811b185602f49f5861b086608bc2cf80148237146c9e58b1308c614f429c87151a1a21343bc80970d4e27f435a8be3113a046c66242698156327c589851b00b6025c9e584630a7a212c3d789bd01ee08d4686884d0ef214e43af89fd27724ddc5f186b50b2e227466283710d5a30ac31a80bd068e18042fe93c504d2035413942359a1a146c58984630a7a212c84987af10921f946878a1b2962598c1878311193e4c140188cc481ef02ac589851b00b64f2c231853d046a03dc1ca8c2b017a213c3ca853901fa01dc1718852872b02ac11a8c2b193e0d1c58984630a36016c04b93cb0a7a213c3ca93eb17c6212c3d78a0901ee26ac134c4630a3614f4427879518564fac05e884b0f5e282442687790fa62874633820d0b3e08c43058d150d6a1c1c38586df0dae1f3a11ac0f700b6025c0558b132bee18b428d93cb08c6) (ReplayFast.packedGroup 6 0x21fa072c359057902ae107817f012b4cf400f408f85de295a02dd3770c5218241ae8314802f0aac9554015802e02ac072944302ae0a3404a801500b6025c3d08273021204d40ab871d1612023c67b86e10a86075c426827f04fa1ea43bc814d02961c2444e807b0baa1b043b8811882131b8409a8533210208d43fd80fb89e6428a072c0ab002e00540728b2719f223ac4a68d3681cb005400b8095015614e402d868b288603ec28e96b910aa1dfc4368b090a3a5ae442687a9046e21543bf886d13ee1de442488370fca04d40ab8533051a1b84a9f84c509921c2416b814d0a06120402a85ad00f6536c08c80a70f3a1f0c3b180e5037d03ee57d80fb1b5632ea07dc46d129a335a055c10900b602ac04b8157012a005c00a87a104e609a407d8c9484d309dc13481d7826a14cc5848cf7011e1b842a18849109a27f43f288370f52075a139ccbb05522bea084c01500b6025c04a853305e6042464684d91955042608481d384ee09a2055c095002a016c05540ada7ca432a055c0ad0a6602ac6468b6d192a0d8c2b540ab8a6602ac13b81d304d30d8c115c38304e61fea0e9d487170d02b60568b9e8157521c5be4095a88600c402d9443002e02ac04b81d30a62005404a822b04d21ffc40187a90ef220ac37f82930a86380468a845901d619bc22a928d2c7509a61c18094845703ec19f837307061ff43ff88030f521de441596b90a8613dc27c82910d5a255c134822b1c010a465118ada84d330d44758ac684570d9405387d306ba1c5c106915d2b0a08ac30582750522345419d87070d921b0c3698a12812b510c00b80ab03a60d741b98015192a33dc584808f0a86212c427884d13fa1f4c3bd87a90ef22f641348c5d0dfe071470080a7033630841a393c501aa0a4c68a860b0cfa08c431e809485271ad436486c30e0e1634a8f419b857a0a1c0cd4269a886005c05581d3002a2c240478543109a1de43d4884b0fa632541b986ad12ae30847008347041a029c118860b072a3452055d443002e005402d8539012e0bcc055826910aa1dfca3883a881570bcc14982f30a6628d43698235070613cc05587fa852714cc1b983a90ffa1ffc40187d30f5220acb5c8543140e13dc27c8a252a5632ac1b2833f29821ab43698c3705460834ac282910526116c11543a9875232ac0598c76875314cc461873106ca3132179cc95118633e2134d6b90a86147451f952a848f1b0c364865483a724f400b40fb87c232a2056c51f19e632946f193df022e0d943d88c71004b1ea41234017804a005467d80171249009600b8025002a016c04b80ad19ae32ec4758afa815b14d41b586e7026e13cca33402584d2009400a801701f60d7429887150a721d7c9bb93b90d6a0dc417994af0c0229ac5858009047222b49108e01015a074c17b42f385e60ea4b5d83e191d62baa1d4d6bb19510bce58486db011e21ea134c05b012d03ee07d8025002e005402d85390ebe214c134851f08662e1a134d6b908c60f8207dc01500b633cc4638b9e815720dc9cd84c4804b005400b80250a3a34dc9b888eb2a55009600a801700b60014b5c884921224c1c01280ab1b4a33644908cba81570054b5c88550efe02ac1c18cf881570054b5c884b212602ac17989210d5a3082055ccf72d9a34da012c05b002a005c00296b910924244983884b0156009465d892119ad02ae5d288c719f1009684987af01561ddc1798921170e0ea462e8c21050242c41a980250c5502ae67b88c71745005e00a80fb0156016c69784f309e233ec00b8cdb026a1b84262883f0efe1fbc1344017802a03ec00b80ab0a3a34ec67d871500620dc465683830ffa1ffc40187d30fc21ea43bc882b0a8611643f186ad12ae30e470080a708621ad436486c30e0e1c2c9c285770da617440c480cf086a2fca218cd150c1627648ae958718f103ee00a805b0156025c07d947f09e613c409b8cba81f7005c218805b0156025ca3f80fa886b127420d8099039a56b207dc0150db61ab421a87070d6a03ec9dc44358db613cc278888d212220dcb008435098903ee6108031192a345430586290d0a1a3c023851b01f6317228dc6db09f213dc1b69601041a22bc458822d112110c602d8015015614746968017086233e209bd307026a04da218d6bb28c232ac09a803119b10cce93e94a28157016c00a80ab1a5e5ae442a877f070633ea055c017066610c40558333002e146c218801500b62bf41a095f71861146e218801500b6118e0558ca5067e2bf2218c01500b610c404b96b910924244983853b197510d69cd8c5c8863005402d80972d72212442690910ef24c1c65d801500b6025c64a86db2c022144384870718ba18f42e886b5038634546108629008e03ee07d96d529422f6207dc1c3008e0dc41ae8715061a03ec10e81c5285a086c101817f237a3802199c017002a016c19984311a5e34ecb5c834510aa1dfcade8cdb118600c465644318666005402d80ab2d9a34b2199c01519f6005c00a805b012e5ae4424884b2122424c9838cf90c3e32ea084c8c319b1005e00a805b066610c428f81092a822e9c1b384332bee1504844801688675aec5b644318666005402d8431173e02ac5d3443180b6005419984330e2a0d0c21896b9109621543d787d30efe151495595bd021e231c6568cdb06ae4dacafb86cd0502)))) (q (q (ReplayFast.packedGroup 6 0x2d4454a838310021dec069863d2c0a2d4c51e894495bb36e44a2497f8bb225fc1c14acb89ce514a0dec46503791e260ca80b9174d18665aa86191749120e5ad87891745099e35e8482844f293c47c8617146907fe023835d29ba0dcc38b860502da038413381eb06760bf42c68227061a0f7c0ff4ab98b2616643504ab38c2e1e42551c85d121a54f45104a8f8be2457c71c4a8b8652574a239c3d908e5271e38a8357295e18049b54505938e141464d8af107061ff43d79579195114160ba8b72802b0054282475d802a1d72496c01512592a1e00a8d74950b00546e44393802a0e4a4adc01512b511ce00a847280bb005402e4a81802a590253ec0152a0529ee00a90fc93c700544f14a6b802a2bfa533c01515bd298e00a8c8294b7005453e4a4f802a2cca524c0151a65290e00a8b0c947f00545214a35802a2c8a238c01508e128ae00a8c56944b00546474a23802a3352510c0151995287600a8cbe943700546704a15802a338a509c0151a35284600a8d28941b005467e4a09802a34f2503c0151a7d280e00a8d069403005467a49fd802a33aa4f3c0151a09271600a89c493c3005460649dd802a329a4ebc01515dd274600a8c98938f005465849bd802a32ca4d7c015196926b600a8aca9357005460d4999802a310a4c8c015186525d600a8c2492e700546204971802a2f3a4b3c015177d257600a8bd492a300545ee494d802a2fea4a2c01516b124ee00a8b96924b00545d04923802a2dc2490c0151545247e00a8bfc923b00545f64915802a2ae2486c01517cd11be00a846e91f3005459a48eb802a31ca474c01518f5235e00a8c8091a3005463048c7802a34c2462c0151761230e00a8cde918300546914891802a3422446c0151a69222600a8d489103005459b487f802a321243dc015188921e600a8d2490ef00545154875802a344a435c0151631218e00a8ca290bb0054634485b802a30ba42ac34d138d17fe2ff8a5a909f1b3426c476f971e02ec67c458589da12ca1d0c3a102ed15b62a6851685871dbc57841a18d9e0a0418181a10ada0b0c19e85848cd71bbc335471b83722614137415f8a4602ec0af47198e321c6c011484d86ee1d22425c327254921267d28f9d079a3e7a41fc449258d087e3a0821f11cd20ae411948d203d208e35a885d291a4082299c533104641741ec903a90470f748ee48219c963e840798eb2903f00546178ca32daa2f9a40dc35913ba1b8c12047e3802a1f8c59a43178a420c5a14dc2770535203e00a94591a41200e00a88c480e701cc65647ef86ce4cd23f1cd5315fd1f3e3b087bc8c0f00543034003802a000a2a2c6db0a891f2600a8ec08f87186430b8c208f7b005402e8b0c8f3b59a43ccc88d111e42443f093730e751e2e04c92908f071a5456a477d9606290457d477795e632acabc8b74891f04ac2474287a7ca56f2113c287044d1dc63be80968edf5404552476da7e230823b1c7150a5a4e623a7c66129290cce373887685a30ccc16847478db61b846624737826a005a373c6db0dc22e0a1e2c3c518ce0da466244d98a5a12c453184ac848f0d6c296824709b1195e37386568ad71cd42b5419b86b2066a09bc537026d04f61b8813c83571b3c0d54731802a313a397c91d21f115c62b88f648e53107443a4713a59a3f5237fc3ab095d1b669468a2122351ace9fb87868d630654594469395525af454c468b86ca0d9c5b3465fa60e421c1c1465794024c1a322c6dd0e11171e90185c7089d07460e88b088c4b1cbc34987328ab30d34b1496a88357049c0d5949683df08542ac862503dd19061e990508c572a147e2461f807a3dda07cc0f91cc5187636782a5151518367a484bf208d18268bc80228bc317942f580228b6f047c00f448b8916137a2d6c65d08a90bde88f82f68b3f15a4ab1459b935a53722b6c1a12a8515ae36d8a108a8b1b84582401b858a4d54181801a8a8725743708c1c8a8334bc3708cda8a7f04e493742cb86f251b498f82cb0de6050c489830321d514f63ad94548a771af4383888d111e20dc849888084d7261413545398a4a4d3229ac6b10ff914ceb568e7a8a3f46a4102451da51a2a3a20fc60b0a3905260a49152848f107c33186690e82091a28ec6b52645146e3b288850d8103ee08b814b01f6005a02dc74f00b514165e7827717a9140e3e486c089ef521448a429d8dc204d498287e70fda1e2c41e850509890a662ec82f081f703ec3d2422d868256f43ff87a9111508961b1834106f61ff40a8811704ee1f843d7815d02b20a6414e84f70452089411644d98e5e43e42cb856c808f0d74298937d008d127641080dc89071b6c986960088db0d0c9c19087113d0c56296831488c70864ac9445b91ea1d3221ac2752a4910ce3d782b084a309447c044318092003a123c35b0a5a091c4a2441f86e60d6c3a687290a5a1cccafd82468833121420f43e1834e120cb2242d98cc60b6447a88e70d650ea61ad86030c4e22ea1cac4190c82183c1098712862b091c399413182624cd2179c50d0ff509ce232827285df0d5c46d42bd92be114a155c52709610aa61a88d8a85271b140c1429185020b12139d31d09e24c520e6d0c9288d060691f81cd030109a67dd8ebf08523f4211acf9d1f4210a475941d7a0023b242149010837f431c158411988ba197a084ca37066a) (q (ReplayFast.packedGroup 6 0x8ce3398a4312b60994521800313a208cc50e8277068e088c3398307140202f430d82db1b3e14d216dd479243e27ac43e94f50c8109961bc871702ee290c00186730f7a1d841ae82db02e6099490f866f0cd61ca426d85830dd2134c4c489850d2e520c1ef84cd08450996521800313a208cc50e830704ee0d1c13242db9486000c4e88233143a0c1c13b834701d60996468820d06d2367c6ce878d0fae233c50042338ce61f3c521867312b6088c0bb8a430006011c1ae871506e22744138823304ca05cc16d82eb03d60cec47a82dd07be5b5431842db8cc61c5411192890442380420e80dd2b122802132c7150446290c001817704e20d741b8823304ca011c4e886050aca07ac26688f507be43944a8820905b6080a119c22302ee09c4468835d0a621c54a6e823301c603a439e919b29b218044388d1509263f5430d8a008e7b05dc1118a430006011c4e886730f7a3d7c0bf8a011e0e186c14b939484670dc40b982e9231208ca138d47901d6487c17a82708c8318d4762453591a236741b4938e84830d9410685350ed104261a9824502120902318c20112a1180e1818a2884a70d0412987fb113d0ec61a9931b1b2e1ad41d845ff9ea63a440a38f2e8b9f0f44742450987ba190225ec913136d0a461a98290891f0b14140830a870f0c9cabf429b85361fdc3ba83868843403c76384291ffd0b0e31886cf0b3212ca14dc7f705360f641e58e72853739ac1e990308513173c3c5802284fb33dc035c069174605d4463406980d634dc463806904fa34e41b3880d0ff64244144936309e2378c4718a5f0a090a2646386d30dba364c0a18cd684fb01ac69b8069118e29ec08dc52909ce1214301841914e223dc2ff406b80d2231c38887fd101a21b469c881d19ad01a60348d2b1b4234e41bc88c70686089453d87512a0214942828d71186a01ac3a686d3271a1ad408d8cd710fa53d41b195bd026a18c4b5187ff1b6a029c3d4810f29e2528c5f7411b8e2e0d0c8588aef18ea043cb6e889e80d734ac1128da11a7229ec2928d71186a540428283790e2e1d0408d812b026a05cc66b90b1092a244c181806b21cd046e69582251b4234e453d85251ae230d4a8085050e2e231c6da810f02361b8466b8aef21621ad463a83652a2d046e6da810f02ae4e342a985550d6a3d3c8328aef1136002c0b680cd1e0603bc77140699a56368469c8379044a034ca3185c30da609f4308850510a634dc2928db5271a35c408786b5186a2bbc1a98069292e1cf408d427d9b4234e4a3186d301a6231c29383790e2e04ac09a817319ae112c28b848904fa04a469b9501271a141435a8aef024e15ca13ec157044a54dc61a422d826a1842112ca4f04fa2ce458782890842089459d836706fe1fec8489335063e08b458086dd07422c9424782c309e20d9c1bf87fd0fc21fec1ad893511c6029c087909b0d6a1b34393829b0a09123e1128b3b149e09f459c8b0f06ce214c0ba8505117a2a92210ca4f161e0d0c1614289844a2cec5278b0f051205d4552822d1b420c7a1d0c3672db108b6527827d167208b4294871528da050c576428996022b345278b0f164a05d455294910f5e23b2112ca4f04fa2ce4294875106f2264c1778b0f02ea2b342828aa5051208945804289949e09f459c822d06f20bbc2828175154a1d443a486d31016451c18f848f0c2108b6527827d167214a438a84e7063e2c3c116812b026a2c041b8817502e62a942a9855102a236844298b3b0a0a1d2c4c98117089a2b3459280d10896148c14480c5074203743db8d611d4611fc2488ea5097a14242108ea0845b293c13e8b3909ce2c3c18f822d16020dc40ba8aa51b422cec3a8874905de1b4c282861181f613c400b422d949e0b0c527827d1672139c587831f0a52368459d87511326214c566822d0a090b0e0ba8aa484fb2c3c5278175154a0b0c13e8b010c220c7c165871116761ff44064611949e09f45808175154a2c3c6d08b3b15be1ad4161871d0c221ff43d790932156507c0878aef1b8d18461c18b0e84fb293c5878175154a0b0c00e87fd0e220c7c6d086e1026a2cec38b8379164a14845878363068a56f46a988b9126a024c3fd86bb0d6e2b3406080b10c221f9416b82d504ea09f485687f515c12bbe38b8337292e04b256fd4bb161d2b762948d86952b14a46c24425884a1e6a4a2c443288e487422094dc8e8f0114932456b8ad61d1c681490782ea02b229dc5370db614ea056ca9515ba2d7c5a880ad2d762d5a056cadf015a2d3ca368143128a241c5ae85290e2a2bb66c984d526552b7e2738944815b0b2456f8b51152a2b745af812b2ce21b740564adf928a139c56e8d93265617dc2e49631213618841db8892920f251454a8add16be2d441b386490ffa424c3fd909109ce201c278897726c62d3c3698906952b2b7c5a88add16be2d344a28aed0aa62a545ae875528fe2d5c439d36b090a2a444394a9596a2251454a8adf0aa62b745af8367169a1c741a2875906fe1fec3fe87ff2122424c3d487ef16ae2d5429095b30d6a426c08781271bbe261c5a94aed95be15344a24ae389ce241a56fcb4d15be214c5ae4adf95be2d6c5a88add16be0d9c0f38b5495bf251423c8b5115ba2d7c525947f16ad2b764a28add16b62d441c187fd21262b7c3a88b5d14822d5256fcadd16b6) (ReplayFast.packedGroup 6 0x894001805d0ec20c341ae806b0336071407080e703fe011c16f8a5707be080c2668095011901ae112805d0ec2091c112805d05ba000c3b0806b07061ffc3d488010f2a1fec3ed88d706ca05dc1ae830d288e03541b9871712e6011c4e680bd041a18f407a90c104ae53744ab807708b2203c0da919b22c2080c1f884fc85bb0b74174822500ba1d840018505067e04ac25c88c5022e222c3d387a90f5e1ffc0ac80b30172235c4fc89728973537402e876106e61c5c1ae833b243e0e0c3ff87a90296043c70082472511129600182248663279c11989752a6205dc4f3823312ea083c4f38a4300062744a3c816d046625d419885311122002428a8a0d087f5b3c50e433193ce290c119833112e90256043808902fe1a1c04a442383fa17d21e1d27f0a12173c73843bf8ac222fa1d5c59f24250e3e4f0937513b90e367ef86771fc10cc6a98875c8653002404b431984461e24358420184460804a0880b917250b6e2df93bc8597090447042c18b6648ba121cb790dba2e4208cc1190eda02e45c342418c42012484d4201823250420e4c527224d071e101820905ce513a0d3c5e314ed069600484e71266002422a81558aaa3f7209ed3ab19e100b60ef802c821b154c2aa959481f303e4468836d112103e61b3836510fd010e1ac9316801b09044ee400982ee121429780f906ba29d41c7841d027a0694004812302fe06bc34b83bf2092129447e862508a900260d2813d02ee002407c854b060e29d420e838f06ba1c542978a91090a380449b86b501321c9c00681c7034e137c4bd84e502e61284a5285bd0662090c0c3884910c627f44f78a20801b03e40bb89370a5e2a4404c8e01034a04f4004854b060e29d420e838f001a0dd4a3c866b0d2e0e34086895b099a010c022961f039205520d3c0f902ee24dc7008a75083a152c1ae87150a5e2a4400481c712f6069a0e3c13b02de043496b92ce834f03e40bb893706ba29d41cb84a11c02481c2978a9101320694004854b060e0e3c24284e502e6462c2de832f06322a340238201154506960bb800901f2152c1838a75083a0e3c2978a91090a03a40b6817f09be25ec2728e01126e128436992070d6a02642de8319054627f209ec0f914ea10740bb838f0a960d7438a852f15220034004805d2772201445d86c30d92196409e857901d203ac27e817102fe0cec700965b25ad04f607c800902ee003402e852f100a011c0d293770a960c1c53a841d071e1a4409e8141035e05fc2668e01041201140aac319103d04f607c817726ee003402e8691001214bc4028047034a2a441ae88bb2772152c183838f090a51e426f84e50942172c0f484b881f305dc2978485001a002440181a51252107409e83c3089210ec223817f28da069c4c4830702e61d6c07c832712f104f60bb84850a5e003440181a512521074548813d087e05543ad83791306239ca2386971c06048c37f415582ee0024242852f125204f421f946d02a904f60bb84850a5e003440181a5125210745488009034e13940e3875b058251b437686f501d2112c011817f291604f41d5910085831d6c18385f7202240248d0902904ca01fc1e883cb1cc6408c933900084cb218c35e88c0838f12140d384e502ee14bc0068803034a24a420e8a9104ca1974473944701aa03a40bf838310021e540e38565273e0ca40b580a7231e03d44e1807d00fe24320e3c6d307564b744c041a782ee1214297800d10060694494841d152200240a18141060e05fc0d781a706f2260c4738e03128e35ea0d3c75b202205b477c80f101de398c9038ec8834b0edc4bd847712fa0e3208cc0bb017a02b2006ca35001a23e4290800d11f200244eb880711521dfc35e8a430696134c3f1873f14cd00360bb8a43001a22041b3800913ae0464095814314d62a1413b82d50fd21ffc324411994860034440800913ae0cfca3c8a670a9629ac9a187fb0165003600483792c32152c53a8307083a00341c6897a801b28d4112886b08fa297408c4009800628d416081a5001a0b6c0018225001226b4208891712410696006800905820b6ca38800311f226b4090ca670e4228d2006c00905820b2cb0c82db000629ac47c89ad146a158c436400985820b2ca9895b7001258644ca800d0da61ba437782db0006071c50c88f9034e0d1436785e710d637fc2e885dd0b462454a8393b30845002600480e301d204840bb894b0dc61a32090c177058254c41658265000628641128a3503ce23e2004c2c1288e0de40bb810d014a048400481a5021114d61ba94c30d2d0b06160800302ee290c51a873f150251e40a086050c6204344d685350682158c1bf4631800628d41aa816b1c021464303834506fe1ff4849872526ea182c86889ac8c0b0584a61889885830b040bb450d89e20e82160c125058200c40bb42c1a3e6000c5218a67110229ac54282c104ea181447c850d0ff64202286c27521221f94286938305420d0411289152b5226b2302c86d068a0bca160ca4314ce2a245358a85146a0b041858a430c0a26b40cc88cd058a23e435a85211aa518168878721124214d648b88f885834b7416044d3913e290a25cc8491545108e52381c685b705dc132ca430006274413289e71212265450186d30d7a28042908d5484cb08cc4ba867300ba1c5c25c87610ee224fc107841d1209))) (q (ReplayFast.packedGroup 6 0x345a13ccd1710ea0d9c137c711266a025a125c875212213c41258d1926c61b4c36d86dd012e2b8c089424b828a149468b851910ea1d444298ca1132606d44b042018ffa1ebc0a295790a5257b40da82011a321d444c942018ffa1ebc0a295790ff6424499a80972556076c65041f183e205146788b1f07061ff43d795791a3107c60ba887883bb142c2ab41b584024ff20b4d44d163a079c112414582d22e740a28b9528fe2e120a2c93b028a2e6c0da81db8a52139c24286cd25de4daa0dac169173a24ec5c2836716d619243fd909103b62e640da81130e7e050c5b1864712221ce20edc93b028a2e6c2948755159506d60b48b9d170a0d9c32487fb0fca0cfc36e934321964e6c5b14169828a2e6c49d8b850ea214a4a3180d3153a1b4c31e838310021ffc3bd877902d2044c38386b5127a1cb45cc860b0cfa11945c94169828a2e6c49d8b850ea20de41778b6b28c61b4c4da811b172905165c28145127605a45ce81b506c6044c1578553228d06d60b48b9d127636e45cc81e7172505a649d8145121605a4089897709e2354c35a86bd0a4e139c24281c914ca426c1208b6b036a2a8420e811f0d32007a0dac1b502d2044c1b38a9d0e3a42bcade87fb21221ce431e8b93222652f405641b582d21b740894169828a05a439f8b6282d30514a36890b06ce24ec89587fb212205a436987390c7a069429384d482d324ec5718145828a2e7448c8b94828b05146dc893a828b2e641c187fd212629045c9411399722be45108cc707061ff43d7957902ea2dea037c16902261f04b368113001205a43e081450786044c26b84db0a660b94037824b222e03ac0ba81b50a6a012413c8306836b0344889832d088e07220a2c24b05ca01bc88b816903b6044c0a284d7001205d40ee81f1036a2be45bd958d198d07760758b07135203448898447121615b44ea41b585ca01bc88b80eb03ba044c26b87c1036a1394330869b2b8a4934131c3b5261106d617281db02ea0a1c1b581b5044a2e64ac68068836b0b940ed8175050e06d4095828f04de098c5c9428f86861b74b47428799a233c458f8b9d1a320d0cabc87af0ffa56f213cc527152245e484d84af0b3a008a0a2c113240a0b94037824b222e07740a281db036a04ac369827905ae1f9c3f487af11621ffc3698d5f003a0c1c37c85f719e22c1c2b7858706d6307c39d84f1278109e6172814515f20b940ed8cd10da605a40b689a91972029c1a1850d062505160a2886b04df05d454e414580de092c08982e5222e06d4095814502ea06943308b931732098e2328fc4828b000c0a2424b822617342e585c683e30d8c1b38cd082d30b9403781f102d2493c08992411f1d076e08982e500de56dc33581db02261f04b3687c1022609e4125816d051a24b490f84db04de098c0d2426f86ee09bc3a08a4a84f30f0c26d921e84970b941834145944227f44dd886282270b9413c92cb220a044c90f824b243e01bc1729129222a525c539411384f20b9488292cb0b9a01bc0898715028a0c1c0ee83570a122282089c279216a0a1c51e8279050e493c3e090b5082a1d6485a82e5220a1f043a7924b0eaa1664172910521ea4764ae2940b02250a1e13c90b505ca4414143828f0fe609aa147c27905ca441485a82870ce61d7a143c7c105ca06d43a7805d063e04ac440865714d509e63e082e50a2a152c2098279050e1f042a584130a2a01bc17291290256158c2d1880b03da06d4adb8175000a173c65c8ccf16f62be42928d71131a0e0c60a828f1915173e37082d70fce424c2e78b8519de0d442928723108a433439286b5183e324c3058f968b9f1fa43ff90af2b79168e50982e5144204ac0da86e105ae1fa43ff838313f9158e172806f02d257d2143c5630f82152c209851505ca06d409582871a3a333437082d70fd21ffc035880b1a4e33340ba8b9919da0d44ade42878ac61f042a584130a2a0b940da812b0b464ebc5098a2104d61b844fe82d7068a0a1a2d1c56305ca56da2b1c7c10a96104c28a82e504f309e42b0c6fb1fb5152e17281f1246d14563e082e507920f0c0f8893884f309e46648d1e84f31b6c3708cd08117022c04880670815044e1ba865b0e35040e097827902261204081450f8a1e1af438e8a671006145444b87070da6265228ad4b711a1143e43f88d12d76002447442579102580412b45098d8e187221ac89d086a4c1227ed479025603ea272c7550a1d134e366949688d30d443dc837c85bb000c521834514d60d8c1bd87fd21260b744d6937514690b760018a4314d60d8caa58177068a134c4f48a3514ce56dc290931b269e1ad430594bf122a0c2ca9e41cd82560732135c06b04d60b74234817689a7290c4408a8509720e82234ca4314d60d8c29887a1110212e4542938b26c61ad445b84690efe51ec4d644b98a6e095a252d47f06510b7616e826a85bf028c19d42dd80d60b743d0817685bb002400187c90df60c1c7d6426b9436280c30389bd03a60024503425780120c7a073d0ed108101ae4f3800901ce01ac46181d3141107fe6cf81fe81cf129428240b386ee1634135406b844a05dc4f380e711ae129428280b30ffe1ea43fe837100d61ab44ab827d12e63c1c05e8d9f1b3a232a128d4ed0f01039e13880e683ff3674128406b80d6039e4ad822480d7279c16e8177288e) (q (ReplayFast.packedGroup 6 0x290a034c11302d2051403480e719de0d440528cf113fa04f4a2687b71152267c6dc8cec827b01a4583411380d2339a073c169028a01a4673852313fa0294678875110a6324c07384e719d21cdc00b8113025604a449e9447183e33b458380d50f25039e03480a519e227f440584590ea2214c649852928c6264c08d86d3183e33a40b4814500d22c1c05c80a519e2045c42a8611039a1eca052c069160e05a40a2824b183e02e409e8c9304020d5c9b581f1014a33b40da80e70d6a1cd44fe8ce709b20c240688465090a121c37b8ce90db6155476c424b80d204f4649820126d6182c48580a519da06d4583816904460a3c313862f19ce516c28884850912121c139802318b619b4a3c80eb216258f422b420183e2029439a875883e301a40528ced027a324c4298200814b07c403489fd121604f464987f919de06d407386b50a4e2c1c0b4814519ce072c45c87ad183e57148488c5b2c0233a4242909b0482072415d811f23b60e1c2b280a483e301a44fe813d19261fe46778b0702d20514305894919cd06d6034813d192627f40da81f10ff233ba0f8c06903e2307c0b481451172339a0f8c06913fa139c6748537027a324c48581f100d227f40b48145036a4cdc6778351160e22bc3d7944d19cd06d60348ced036a08061008cee83e34cd4981832d21d106d603489fd027a36a4649413d81ce1ad403489fd0a4e2c1c0b48145069204f42738ce90d7a045c29b86db01f633bc095855326961cb41ad860b183e02e442a87b30fae4de40da413d80d204f467789fd0a4e07c43d18cec83e301a409e8cef0e2a0a3407386b513fa149c0b481f1090a090426c863b091a0c9c0b941f180d207c40b48145069233a429b86db09fa5b3c62d90e901f6044cb008647053204ac1b888af116222cc0b987af10761f7406a815d1baa258a0f8c169022e051209ec6bd01cf01a40f88cef0e2a27f429387350496139c242851704de076c09e80e7192509e6366835709b1039e125806913fa139c0f88cef0e2a149c242851704de044c0b4814501ce13c41b5938a84df050ca3684492655092e03481f119de05a40a28ce90496214c64982658692045c12cc6db0a6e1e72125c06919d21b6c29b8169028a092c6498349022e1e72125c06903e233bc36689fd0eaa33b41258b070aaa418c2328ce6849701a467489fd0aa601a40f88cef0db614dc0b4814510a6324c1a481170f321c1a100c06902d22c1c673956d028907c60348169160e516c74b8144836b51e462d416982ea01a44fe40b7890a488a034c069036a05a46378365163e02dc1328d1882d307c4339824b06ca09bc1008145215e0e043fe87af02d2345c125836503e209bc10090af07021ff48498145283e182c84f86b50f5e42ac087945d014e4334422867302d230b412c8ca084df02dc0f8875104de092c1b2814506860e043ff877906f2518c06982ef0da61c247d785d9060e29cc16482e7288e3e2c226914b1f8509be05b8751142e09bc3a18ff506e6044c9bb898b0b2e1b847d7809705b20c1a137c0b713161ad43a889df0e89092e05b8279036a2b640f8824b18da0e0c3fe90930f5e2114a2e90ab2b36427ca0f8c01014e043c62586b50c16096657794f10616220a125c379036a02dc294875102ea264c17781451802383462541f1816e09e40f8824b163a06d456c8b150e422b141b28d8f15d2148c0348b1f016e08943a989352256365c98d80a70ffa182c21686b50f5e567c855810f07622bbc891830b2001092e0da81f115b20d9405b8225162a4cdc8878ac483e307c408981b5016e092c12c88d313e231aa12cc1b500d2234c637424b83e2044c03480b71a3227c413e41f180d20d0c1b1837b0ffa1ebcabc8d19016e36e413e41b583e206d405b41f180d207c20dad10728f203ac337921f0aaa4dfa034c0b704f201a412c80b704f20d9c05b880d0ff61ff4848826e83170c0c3804069816e05d41b3814500d206d440683130ff624d41254069816e05140c59337163626c4034432da162044a17dcda1012d062e1b380b703162c540f38b1d07061fec8489335012e09e41b380b7117a076c5744265ab1a09e212cc367163a563468b420182ea02da0c5c0b707061fec3fe87af04f20d9c0ab958d0496080205bc0b710f20ddc49640b7925a02dc089827706c60cfcade87fb0fca4c1412c40b790d605dc00180b700b6099205bc86b100621ac0bb852f000624b4485835d031602dc087881d09de0e5c28b848705f60a8c80c86d30d9218ca17dc10f1c021ad414b8d15288a3dd205bc17703160e0c3ff87a90ffa1f841b9892d016e1bcc27789571e3102de1b982fb04ea02dc40e86b514ba13bc41542fb86e60bec095814a83170cb4431818b10f20ddeb5d82598012284a0c5c32d060e2074196837710d60e0c3ff87790ffa1f4c183830d03be218c19f890b076a1ab4a6e863d10d61e841c187fd10c6025c08184ef0ff61f6c1b98a5d059221dc42d8047243e21741b2820d139a3f4c7ed8f6704b2036406b85a903161f2a1dac35d0da61bac378919b0e0e082c35a8d150f2e182c42d8231017a21d21bbc30704cb0dcc13289df13050cb6001886a851f307c649835b109d0a1e30d935e84f305d40a2420186ce0d0c0ab957910ea09e4100838084f355e414387fd0efe22dc13c4287aa36) (ReplayFast.packedGroup 6 0x3d948db8f3107e2091a01ac20b1eca46dc79883f1048e51047b083211ee20fc42268f6d0b5e01b41058f650b7e49ac8dd85f3242e3dbc2bd858f1e0a1a8c7b580350bf2109c51f86b284db3db47b88f3101aa0e4c0fe81f51bfa0bf47ab826d04aa28aa1c9cf651c760c8e078805a86430fc426784ee84bb1a247b942479c760ed40a38f6109463c12105c20b0d2a3dca105c3f108f9068607f81a1048e288c0528363068a1c344ee86bd04ee0dfc6c78d5313de1fec3fe892509f2061c3f8909306b2082cabb9558848f032407f41a1814a27741c187fb0fca0684511836304ee4c140048a10834303fc524805b0342091c4ad41a1949219cc135893d014a00241c940ff93220e0c3fe83dd186e03fc60b843f012e1b8407f8c1706c60f744c88ac707061ff48498c370ffe1de43d487af0ff620dc3f287db0e0e1aec35b8175015a42aca2e941f0e22045408880a9012e4c1409a82370642053416b812101da1e3c12e85f90fe903fe1ee899107061ff48498c370ffe1de43d78323187203fc3a9827d0c6e154c0d085d10bb22ef422f87070d7a3024181901b202a15543a0867b1025117e381909f120d06861918c3913222b1c1c187fd0f5e1ffc3bc83dd186e03fc3a9827d06f21ea4400877b0e161c2435a86bd0da630243a681750c7a02b433f90ab28ba03cc1e1810f03420e9c2c2445d8ba61b7c38441a186f2053409589f481ff264406994630da61c1c38486bd181205d405685251fba13b4138831904fa2ef432881a101fd0f761918c3906f226441c187ff0ef21ea43fd88370ea205d41679463015a30243699691022e13c4279811b012e1c24260814f147a0e5a191c3831322241c4c887fb21221fbc61884e706461ff4293836706861c4461b887314ea30246f184f107421b741378c1686472b1c4c8852706461d5416e86d521b630c427383dd00fe29947464323864630dc4c8836721b60dfc61884578ffa10fe3888906885b3a3c834838d20ad10567a09005097e406a1eec47b07b9104e1008049044d103e181953887bb13ac27243db8c360f521ecc3190e110f560f583d487af1714b4c43d584e21a021a7c351069e02b21e9c2cd0c11064e02f85b103250f260f5827120b906f61a181bc810b0f2404243d18792177a1e7c3c908e10e6e1e4839a873b0f241ce43b387920eca1e6c3c908dd01a62ed806887970f6c0344081810201a21e2c45f00d10f0e2358068876b0f6403443b187ae01a21cbc3d500d10e361e98068870f0f440344381879e01a21bbc3cd00d10cb61e5806886530f7403443198bba01a2138c5d700d106560ca827080030f4400041db83b60292189c76f16210b060158472843714b410d405980b20b02177c3ed12890bae62c83c485bb1fe405242d9952a0292169cadd01490b3e17780a4839b0734b4b42c580b20b043e3886f04aa16cc2fc864e8553149415442bb8e32356a153c32726950a6e2c9889280bb017402d428f8e0a01a2144c407084501fe03f806884e7541418341ed8d3608948c6838d231a19e433d8fe480a7448c1f2805303da3e8a138c3191871095e2a4883e849716fc117c83f078d063e2dd85290aa62f0427685ef0d061cb4478849327c505160c78145054e3a62113ca6f1e81086e36194d0840314cc20a806883e3049c26941eb88ba01a20e7d25713ca17ba0e6c529014900062378a8710620004a1b41b58a8a0c7a0c1d2ab022e3e1a0b4c7c90a79051607880ef1c35020e0418068818f104c1e1806881572744506843f1121028e0bb80ab0c520d74298871d0ce609ac1b880a50e2a016c06394791466028c19d88ef043626a42668686818f05b4a3c40ab8e3a19cc135873f02ee380405280471dee1c74339826b012e02ac7d3830d02460474167821c8157278443d96bb12e9028e02d81cf038a1e04186816480271c74339826b0026028c0a28169018e02aa0b4c0a3028a011438e867304d60dc48c78172828b011438e867304d60dc41ae80a50e2a1a1c04e809b06760bac0f587d5094e34549dc868f0d0a44f4ad681828147004c38e867304d60dc43d0835d0a62029438a805b1c0205fc255811d0932128c02486a71a2a4ee431293ed008e188c34786850ae605b44d4851724f6289c05191a705d60a22009c71d0ce609ac1b88013000e04fc2b9413d881e0a6c03440a58006016e0bb805b00620292089cd6d1481029608988f900b6029416e82268243132427d84c6814b290c5358363022623e41a2837f0ffa424c05282d282271c7413581130ce6265c02d411380b605dc535811329b605dc521816102ee016c1aa853102d6029c1b18715122e4dac366831f0c1608ac0bb805b06aa09d418895df058a56f44d681870ffa1f4c117411382ee29ac298805b06f2290c1b1871506aa0e0c3fd87e50226043c0b5891726d60c7c94d939d2609044e52183830ffe1ea4a9f832880b7016c0bb8a4313ae0024356831f03a629aa073c5370db64e2a02dca4313ae0cfc02d88810012436c18f405b8012016c18f947900b6290c4eb83830ff61f94095964d04e229aa052c5211469016e4d68a4313ae299c02d806b105a23e4035817714861da43fd9091014a22041bc87ff0f52255c51a8e010c36029c4ec40a589724c4202dc673148605dc53387690ff64244052826b11f2016c12b40a58242))))) (q (q (q (ReplayFast.packedGroup 6 0x280a0b2c6ad12e9009e0ba809702ca016c4a8838310021dec48e806b08ca130c186805d1f423e8c23e92a30a9e0fdc1f58e4b1f4a3e747cf807b004e509a0b2c17512a205944a687a128fe247a0b2c175123a254400a805b297a1ab44b3401582ea0054339826b02ca25444b8891d062e25720b2c175001205d400a809700b60c140db95c528f203ac91b89eb02c906de02d836f036e274450e88d104ee0b421b7c67304d604ac09a9479143a28945118a7d131d06de339826b0e3a29f41b787ff0f52528a00ac17500b601ac00a82c7012e0fcc23289dd1402288c32f8135136a22344dd86d3036e487c47543f382ea0c1402d801500fa3e8472592a31f450b1e0ba8008802b25444ae801507061fec3f2895106c600249828096839b1d6c16340dd87860f1413e402981ba00a47d740dd81ba154c1f980dd8bd2037401481cd1f410fce01481cd0aaa402a1cec22909350e061ce90388527154480e4155888241da06ec5eb08f9016681a8e7b0702411a014c1fd039a164c2f581551f663f147288da7099246dc79981471e1a03740aa81cd0b2607f42f58fc51f6613240ef8595000216447e68e51236e3ccc0a38f0d0af6163c0f98f83093e369c1498eef1f9200a402c8fca81bb111c06e439384523862177c3931f7d05562f4815500ba1d841ef817682ab15440fe85930bd217ac1f98e531f6a0e047df815500b60bbc4ad44c99ca20e047de44c78ea249e20e6c5eb0bd2073425cc27d078a0892257cfbb0aa63ed2255cfeb0aa63f5224dc0ff1841126636d8540839b07342f585930b2217440f583c300b61c745848621000a05d454f8499131a2baa24cca9f068a436c4e78b2901fe54c40c58afb10221b846ff41cd8bd60f0c02d85eb03d60f0c58485930b1e164459381cd24f21d445758b292d76188404b42a78ea209c41c187ff0ef21c2438586d30d6a0a9c3a442d38d9a0b4a247c48f061911ee23d8e6320220e34194900923e2408a249ce31070e38b2241c49309060ed41d88e6089273fe472e83cb2019120e72c83291ff911ee7319001076a4042239c1eb04e20f242a9906a88e310a486d446f91723172235ce87071a414a230c7511099117e22f832d071a39b222fce79076a40ca16fc2df0a2d00a67b28029006e399a21dc483015a186c30c442986860d0405644279dba41bc215905c834739ec0d18e86884741cc1949066880b410483383b51d190ff629380a487e73ed47e283b51ca50f861a983e087cb09c438443dd80fe05321e7c6e108c2534c44e43cda4ea248a1cdc0c70aaa3a341cd839720e50e767418381209d0e6e827855120a903de140890f038a03dca87808924aa42621c9ce5307023ed21bdcfd31f6a0ddc7df41a1834228021b7c64906f60d144de40a3808e080c8de80a28647029451243218256528a160c60d20c9022e30f808a852720fc4af42618c960c9c885425d9dfa3bec1c38f00848f0a4c16c420b807200f45454179820a45fc92e4105a4b6114202cc1790b6601642fc87c50f9a20d494f4041820a01044a9801f013605bc8fe41dd82ea016a02fc175014900060008f6680ab44a44b540518b7a1aa492a8a830df900d60ee84de8003097400084051c760fac7b183f71ec200d47b4802704ba00042028e3b006a3da41fb970d1ec1009e2d594248003091c0138f6104ba00047b183f31c7600ac01a8f690b02014402f886480a3014402a80011ec600d47b480271ec216047b2825d089a4a547b685a707a1014602a80271ec209740008f6307e638ec01580351ed216047b28eeb2382014202fd0f7284d015612e80011ec60fcc71d8f65006a3da450281df1c863d7c02a83231dd5015690682e7256a0dbc7b290eb04c24a54035869f0d361cac4c1875a8003009c7b08f65006a0ebc09e805500ae082c00089d31d51000610580351ed210a402f90eb252a000202fc0351ed2450440491550b5609747ab805f0765082e01a8f6904ba077c02d820b006a3da42d5825d0766017c9388f56841716ac2c08815103243dc43383d108ca0e6a02ac4e904b9009e7af825d07fe38ec1f28f631eca00d47b484a309423c147b78027028e15fc798820b1c7601547b485ab03be080c4ce91d105ca3bac8998f6c841700d47b491ff0415097601a8f69140a097471d839707960ca47b18f611eca124421d849a84bb0974136c4e70011097695980351ed23d941d883871ec23d8c25092471ede082e3818f70806b00d47b1820b1c76102412e826d1eca0cb47b0803f09ce48ec02b426d8aa209761058e3b0812092e00484ee8417082c7b28403049601fc02d424b8496082e7b98553006a3d8c1c6820b07fa3d84015805500d6016c232825d0766205487b839c84bb3dcc2da85b11ee23db43a0875e848f154c7b9420b806a3d8c1c683fd1ec219cc2f6820b1dd6091c95e881710660f342138f6b0d1e3dca123c5b10b723db48758f56841719cc1c6805501e20b041e78f6b105e1a0c8aa8f6d0b620eca01ac03504163d9201ac5510069082e8db8f3107e2082c123424b8aa23d92105c3f107ba427401a8a05041615243df420b806a281403383f10416092c2a38f72841700d484e926b08f2154c53c40358b7e46dc1f8820b064200d47758393213a510403384cb08460974926826d11e5108e1c983f107bb108c7af43938416) (q (ReplayFast.packedGroup 6 0x214593886d12ee1ff429b8711063d02160428aeb00b62c240108b2902ea2a7c04fc7151b420c7c0ed81c9083a1b3424284e729e609040d7408580b62c240108b2902ea2a7c1b183431bc613c44b6402186f2016c1b180f900422b1c1c48b27003a1ff43888085012d008605f822506f2008457582cf013d03e607c805a828b2bac0108ac6817f0de40a24085817e2bec1b18d8f15d60de40a28085044905164f6805a817f016c1b989ed015f54045758717044a273c56390b1066e2b6c1b28468810b273c563852506a204d41b186e11aa636d404996a31bfe1ad4087860b014e1764a788ab4804300840ee8a9f010a027e29c8b26810b00840ee837900b61d443a486d328f61ffc3bc805b0ea22a7c1a088e512c2045c05780bf0236025c308812f07ca15d43848133055a17643c2808480430de402d831b06ca0d8c56d8afb275e08940a28a1711b61d442308a9f235a451c36985c30dd6249cb48863d0cca025c2c68383015e13d4308812f0ffa1ffc3bf88f1054e0a8c09987d30ef2182c2cc84ed0d72027c22e85fb004241020a2c05b164e263407cc175153d038636d8abc81a7091406240c980b654040ba8a9a818b03145618095063e0324568805b0ea22b3c02d8175103a10fc05688ed1581032656180c5012a0c7c02d80c9159e1d541b3805b0a52139c4398ac7157e22f448340c995860d9c02d8095063e0d1406940c59586025418f805b018a2b3c97a80c915a20d9c069c45706fd032602d91471582115cade40c5812a0c7c0ee8ac310a62afc02d80ad02362b441b388bd158d025604a8ac2814b240c01485f4812b016c06280951b72016c0ba94b9015a2b3c6e3941e812b025455f805b06ae02945608895018b2b4402d81751b4202b2052c095157e0b4c56887ef116e1dfc0ee801d0159025602d81750129028e1b1862c812b02b404a8ac10dc208b204ac0ad00b63684a808ad1159e1d4449e8a83044a02542a884ed031e11cc5634095aa022b3c6d08ad100b61d44a3e86d30c2204ac2948444811f2aac0628a9280bf55d45564047801a288a018c00d14550066458877907b1004e7da8fd306f60ec42218fc4801b05dc00a800d038a465c0098177002a00340e2819b00b600c41b88803008e006402f80eb288e1a1c266835d29ba0054a2382e9011e0f7c104405f81c2545200cc0130cde00360bb8019001a004ca23813f002a2654a2f82e905ea017c23b878280bf004ca23899505d21ab432e813f00b600c400a871706e216b46b384532966017c20e8583012a059c0a2400d802605dc01880190f42032402d800d140628049d08164801b004c0bb801900b600c406a801501f2003430580a3014900360098177003200c43d080c901aa0d9400680d3214e1ab44f040d3802605dc00c87a10d5a2662006c05b0ce600c400989cd13b218f405e80d3001a29ea064ca630a1e1cc2052c0e901c605fc297816b0656004c4ca86eb0cba0054a9681a70d35028e02d838310021e5406a80f9132a197405380f500ee01fc2f6869b288a071a00cc17700d61ab40d6801901aa03a4071817f00b601ac4018e01014e430423281a111d6276433b89cc8033004c0bb86ad00d606b402d8031002a511c095880307060d7402387ff0f520f7400c860b1a2a0c5436186c90836198c3198191234d0066009817700b601ac35681ad07061ffc3d488010ef600c44018047288e04ac00a80190cfa1a0431e85d1234e537200cc465034223ac4ec80f30299004e02d895b00322244064887b0026182c44680bd13b205dc43f95d10029004e0bb801500b6256c00c80c9031222441c181b70bda077c23b87ff0ef21ff43f087d310f602944d78a5b0ce6004c68a888d0d6a02f49c2818d038601dc10084e905461c2c04b80a30dbe1b5c1e8887f10ca184c4ec41c380b60064064887b111a02f43ff87a910021e541b89366836f1ffc3d488010f2a016c03f814f021e05dc70080a7111a0f1407e41898032016c064887b11222224a5e888c81f3116423b807f23c900660bb84a5036e006407c81890496394a0c4c371099a48ecb42808c81f3129400c803113a21d6c50186bd0012025c27786db20f60eac83c4019836e00c44e8818900321d6c50186bd01f20254749800907564b5404b40f98312038c1b8946d012e099c46881c5242900660c4805b12b603e42668095003211dc2b2841d08a2114c1dc81c281f3016c4ad8a0100260d740c485ed08ee00c44e8852f040213a404b80a301f223443568975068e02f499a80e7115e1ad43e9937b0e6506de29780310312016c4ad807700fe11dc2f681b70e2a004c100813d09d20ebc04b85370db6028c07c83bb093a4cd407388b10d6a20ec25a821d88fe13020e1c35d11fa194c45d40a38062070c10e81c5014506de4e88a03036e1af400480970a76051c12c41cd84463454305935f034106b61198974831300540bb405f844253648d5405da9da2082013c75f00b9005602f82c702ea016c013807d061a062400a809109de397a0c4c30d02ea016c013807d1c96009c0ba89dd03420624111830d035900560ba8027061a094423b805b00fa00540e68e4b29da482411a41cd9c9653b4921401582ea07340ba8027061a016c03e801506e2392ca7184cd0abd094602d807d1006256c298835d04a2392a0dbc33f0696) (ReplayFast.packedGroup 6 0x36418b829702461a14191896503ba037403d8067024603641e382ff05b6082c94684ac841705b40469207041605c404884b715aa0c0451783068647080489192eb227a491497781dd000e51dc94690b5078e080c16d8a8b02e205b4a0d8226852f0c5c06e807b052e0804975913d03ba067c003917f08a601ac18dc16d1e450a5e035829705fe01ec26d806728ee209c01e84b701b2037448584d528da05cc7bd830720150a5e18b80dd00f6289c14b90650e06417218bc5bf0d1e017218ac0dd00f609ac4b2805a84bb037403d825d07220c5c2138fc506460e1c18a425d84ba0a1e06e807b1f89097618d800501ba01ec143826b007e0c8c077923b04b90c8e76883871db90a1e18d80dd00f6499c143431b81ba01ec02c912306090c5e933912301ba01ec0d183171da63d9482f8229048a01fc062431788d60e342158ed0862b10ac82943058e26091424d42f58d1e4372168c12914c9016602c82d11cd20cb473842ed81ba41ea168c059071a0ed4817424181ba0902163c2c70be902be12280ae859f0d6c99142cb87220012163c4e30b7a047424542ab82320742153c05d013e1372151c48504690a5e8319071076240fa14ac9a32655081e347818e80a7081c02982088527402c7fd83b51cbd02de09480b68137034404d908c850f3efc7e2832d1f6909ae1359035205e0e1c81d426b84d6411c1bb905c84d70cb41d89050800713940014257898e000a12ac2a7000509462578002849743ec00142418526000a01ac035000508d642f8002846749dc001422d93b6000a110c257000507fe1558002821b043400141e98482000a0eec2cb0005046e08d800283b7161400141cda8a6000a0e4c3890005071e48d8002838b169400141c39392000a0dbcdb9000506ce3888002835b364c00141a19bb6000a0cdc52b000506469d78002831f292c001418d947a000a0c4ca3b000505de6c6800282eb1884001416b9016000a0b4d09b0005059ea35800282cb4cdc001416189da000a0a2c4eb000504a6293800282471d54001411d8ea6000a080c751000503f623c800281cb155c00140dd8aaa000a06cc54d0005035e294800281870c2cb1640bf8956000a05ec387072e3a02055c1750005028e23a800280f7154c00140798aa2000a035c0dd017e001201bc0372571016e00185530006031c22c839a8007000c02d405d8bea00a42f7404794724a12018c06521cd00961019105018d0036859800724c9002697e9105148a031a001c0250ce60034135871d00060c1c0048169006213bc03f8e5f276653b425b803f0966167c8908994806305dc0128673001a09ac38e8003060e00240b48031132a0054339800d04d61c743ea94f52342011c072806a808f1f540b6800b002a17b423b83792b6e011c0d982050cba16b4229943f248e067a023c5ed08ee256411d81e880630094339800d04d61c740018307001205a4a2380e3004a000c00683070ce609ac38e800902d226540128177002a17b423b852f0ce60034135871d00060c1c0048169008e00c41ac895902d60bb4a2281e88063000c0128673001a09ac38e800929ea468443e830702d20054297806b00620172035c00d29ea21f423b867304d61c7431c94c680bb00542f684770a5e56dc32e844f0a22067c25a83ff0a3d011e23b816100ba05fa018c44910c100960018009012e01ac01281ad0662274400688d1015628741b495b704ee200c0bb83070246030c1e787e70fd61ad414a877b03fe0732012c0251005009e03f83c301f900960188079001a0e0c3fd87e50012025c01380a3004a54c44d54025801a00941c187fb0fca002404b87fd0fa620043bd81770146009c08e8e01014e011ca6e86d305461ad414b95531a29011e035863d050e288a012c383004a1ffa018c06b070620043ca87fd21261fec848811d0012025c018812b026a011c520817702523804053818929f25162018c3830012025c03c87fb0fca00c40518046806300341c180790ff61f94004809700f6028c018407b900601ac1c187fb072a1ff40bb84650012025c08187ff0ef220043bd8795023a380405390c101fa035c06c807b017a278c3b3877308ba130c41a87870dae1c1a05ec9b513761b9412a87f50c2a19f203cc06b00060e0c3ff87790f5220043bd87fd21261fec3f2811d0012025c1e689c5001a0c8c09a8363017a1cc44ee846514820e544de8e01014e0534982953f113a117426190c100f201ec08086a50f0e035c3b340bd8012025c006800300d60e0c3fd909102ce0de41e687fd21260474a9889e113ba051423280bd218605ca0a2c38f13d638044de411d82ca009c08e81768247002404b81452a7d0476a23811d024615920c4c00d00d62854af294790061059e1919307135d0596095810f02960516001800d0012025c3d287a90fca1ffc1c1833113a2287406188d08253003450d40f981e63ada00cc0190e7502fe0f584b8815f1c4c1c8849a813f17d401490dc810b117c1c0402186d61ce2002c05b02ea2c2454f802115f6001459480bf044a02bc59382d302520512002c05b16120d9c0108afb02ea2a7c1a1800515d6378c27883a10da62b8cb5d8096800b016c0ba8a9f1612027c02d8b0902ea2a7c593852506ce0d0c02d88e32a2e043c35a909b21b60012010c05b02ea2a7c58480211652))) (q (ReplayFast.packedGroup 6 0x24407e81290192182c0099239012a07f40fa80290bc61a0c0d38455090e018491d9207096e12d40b680990d52014431c82fd041e0ad425f81350842024a04ac0c9002603f40478129012a0732064c3af009a02ac516825d025201340558a2d0192023c04880fd027a00a42f1869d0aee1c6424380fd0d3a0134516808f0a2e112c21c8269000904f607e8095875e020a047c0ab009a499c01f808d025225946de80c900f603f4350404d811e0ebc07e804d00b1023e04a808f0b26480409480c9875e073405ec01304b9025604b808f0b26480403d80fd2cf6023c2c9920100f60ebc07e9123012a1a0c22a816d053657ca04ac2b3048a0252047c3af01fa031c09e802509221284094808f03da145c20d807b2246080c10480fd0d3e2ae410589cb0cc2001c52a82e72521023e1d780fd018e04f4251808f004a02f473e9123028e0824101807b0192371410540bd875e03f409e8397224603f4063813d09420dbc012820904061c0c05e8e8305ce047437d42b3817e15c41c6839300010a3619891e28453402c03d9010833722d41aa8e9d01e238820cbc9bf061505de0fe830c811705840b54059881a0162034c1df0ce60c3414680692bba02440458223272e581c933840907ea3eec0cb8177264a4b0c000408b80d257740ef86730c6e126c0cd91af1fd647846fa8ebe80d3077c185807d0ce61d641b9808b00d2066c114829180f6394a114c67306e6586c2ca849b0c6e10248d787128337126c339863703be0c3403e8291235e176475c8fdf017208a421d80010566066a148c5d91ca901a60ef867301220294034408b83be0c2c339875906e60c3414083532aca36c410b8291056e022c048806980d2395215bc21706a6077c15b85a123960f3e9798244856f0cdca4b859d07a619a44df408b8ce6077c185830d0eb2085c148835304460a04045833704460a3433980010212065c11c8fb71f72037433d8fb281170a3415b82b30002065c72680dd00f6022a148c3732a8e586c898859514da472c14843cd8252009407243cb9f8a03747ee43c78146031a1e0c5bf00b90eae51c82bb0c6d0e861c39072873b2aec5588abd0a4256921cdd12304050e3e238819485a309b41684045808a4ada1c4d40128161bda1c0c11d03410dde2928521174d024e65d8cdb16fa024c66c4319943e2a6a040c08106323a12069c71301a50dbe216836f072e0e1c73f436f9cea0ca48254105a2f604121b3c0590e8e031a0bccdbd078e42cc2ae92010402269c01c817886bb0fbc04d80cc86b32cfca074355916a03bc0798e2a80a346cc32e8050868f416c836838d1d29091e123824a862f1b340878168862b121c35481fe83db07b41c683291bc907b66ab83871aa103260f680c8810b39b4194904281070214041430180f63a0a15acf3f1e7a0cb479d408380f6020a064c0c91c6507b61808f4706523d120e2c09100ce427485a8ad4832f4afc877819681c30d9c07090030652401a070c397071a4032064ce37070e38d2047c317011e3c7c1c68f24811f0c5c18a83291e39021603d8359065a0ec482c4083838a0d1c835406d81c20c7a026c07b01090096026830b004a09b40b0806d236e257c934406d80f6058403c808301220212026c16100f601e41b7402580f2020c0b080910906242c0b080790122020c064813d06160dc4055826d216a01ec012891302da0f5c29f816108a6107434381270a3a0ad4026806d011d0096185837102c204a48ff85c9004a05ca047c9d503d9020e03d808e8087020c03f804286030e341cb8f4a811f01e404741e583ca0c041c4838d1d210796835904f072e3a0a047c35d04da025c25184a102c202448918377061a0c2c247885305220d540688381011e388c0f28b3e811f025c1c080d10122001404781e583ca3a4474190b507130e1c180408f811e388a1c0c08300fe2aec002809511722a4a1bbc16106df024423d43679cba396c1c38e6086bb128c2508161012217d42c985f30ace16ec891847b061a0c2c42982910c721a721acc1c520660e1c821434b88560e721a3c377209d0cae03c832a8663215c019432b81ba41d2191c3af1e1a3c449338f09065a3c2a18bc4931c5d0bb61769064817b02f473b832920990c561cb83871c5d0c0682c83291cf10bd6186891306150b6e3ac936b06190b068338e8d071a4152049c36701250a5e0948485119109ce4d380ae84c316ec02e422f9d1a41cc1e5904084172ae41d641cf86ce0bc2096c077087a0ca42ff40c9861a120a036d24501a208e411e813d2d5e1344b1e93d9025a0c3202fcb1101922b9a021ca93157a3684558402580da08ba009c013062a163c17a818900260c542c782f50d1e037403d806b012e073c0b682c08027036406e807b12160c5c1058727004a010c0338965078e45fc2cf82db00264a32021c025216a082c3938597062e036406e807b121608048919245092e129c9628447052e26a413082032676017a012c20b0e4e165c18b80d901ba01ec48583010402448c975913d248a125c25380b715220f04962844711fe047431c89a904c21b1c021800504de5a04139802505d637c45498ab1117a2aba180c0d900f6299216dc51727f608d420e85b684170c5c06e807b041615742cc820100ce05d41e34297946218e2105c20b03ba42d2105c07b01ba) (q (ReplayFast.packedGroup 6 0x2433080eb08a65714a3c80430032000c0c880130d1e502c9318467232e23fc37b82e51055010e07e83cc8033159c2ae856901fa000c004866103220054ae280eb0c7203440b384551c7215e42e685bf0b92024405f809701c2066c04080430db6075a006c30b06e20bd2004c00d023a002400c81792d62057c0068025023a002400c80f502f2035403b80e702a6072c03687ad2d42025a0bccbe317960d94ac68bf282bf2f0cac68bc481ab0064b5880f50012009400680fd01ce0d440a9958d0396057c5e187ad01aa4244b00802d012d039e07a8019001203f4012800317c2039c5e44153803203d4004802517b22f14073c80d210e039a07ac025001a01fc07a4019804a003403e801901eb02447294019801a03d400483830ffa1ebc3ff87a90686047407e802500060054a51812b02a6006417d8d7c82a7002400680f507061ff4849811d004a427c35a83830ffe1ea4b098117021e528c09587fd0f5e55e400c80971b4208dc6568cdb09660dc41d389f481eb0034004811d01fa009400a8153115e22c445987af21261ea43f48795034603d4a8081cb28ba42ac84f8c9518ba0aac08786b50bce04a40bc84b1033e12cc2438a270aee113a07ac07d01fa000c00a8c65062633e407a944d01aa0c440e68cc30dba0a820e6c32124d1054e006807d0012047407e8025000600540d180e718ba319405d81cb2c061ec43db80d50f5222a484f86b502a6025c98394a30f3e314a0d1c07d01fa000c67d8d0f2b4e072cb0187b10f6e03543d488a9213e1ad40a98097294608dc09582e282a706840f4898681cf03f41b69335012e00640b6802d89ee55ca00cc0fd02a5002608e80fd004a000c006801500120e0c3fe88010ffe424c3ca87a900320dc4016809728fe2ee44cd8b4b00fa528c095817301aa479407a95c9174d00b6242814328da0a5c26f4019802a009408e80090616006400683830ffe1ea401680e70da617dcb0b83830ff6424400a868b01fa00940018b4916964d8c39c84f10c7a4c6c0d286b5076e0772073c485239204ac8da83dc80331bec199901a80130474012800d002a03f45a08b6100fa0064185800904862de4af7892b005a1bea00cc0151682003403e80250032538c29f830d1cbd00661b8801516c204745c8836d1682003403e80250346025c07393350a6e1b6c35a88b100321ea4b0994a3021e04ac0ed8173074e15920d1c02d1ca5054e1db815300690036012800d023a005407e800303462a6c5898ad716220db4292870f02a2005407e8129005a025c29b9335000a093c45787571da6424c154941f08fe10920d1c0fd002a0474001800d03462aa4553834521b600b404b41a3823a2a2407e8003001a0d0c1bf87fd005a025c6d08b3d000a1d5c1e5402d82521214530400d801a047400a8025005a03f40018a9b16262b5c588817986da03f4094806d012e14dc17893350db6174445788b1018e0aa441d83af043901b607e806d034100b607e8015023a00340128003005a2aa4553834521b605e40d0402d801a03f401281a1005a05e604b806d956e261a016c11d15120d0c1bf87fd01fa00940018da1167a00143ab8fc4801b0474485800d00f600b4048801502f2068c04b804d008601b473841a3812203f40d1946d061607b414941a3812203f49fc81a3039a0b1c8f88292839b0bf437a91ef0525068e04880fd06160c341b883fd12261bd48f784d500b105e6016809101fa031c95a80e102f251b41b880d9091a135417a841282f3024407e830b2026402c1948e5e81c303f404880c7002a025c021806d81fa00140098179034500b6048801501fa01ec0168097009a010c73892b52d3248742df8e8b04020734036402d812201ec0a1830b01fa0a4c0b681ed01c248740048123000a448c0168823073907b607e86891365003604880fd0019047607e8381023a0244006c025001901c67d388210189015603880552c79075e7148e47058a3a220e6d1231c7d069e09491250311055619c83350252121416f81ae825b0224043801e810b1214136807f04e20b441538e8480cb058415183a502520c7454888e680674a6c11f402f815a27645b34011831a001e00380791fb9001e0038091005e07f40089011203a00cc804832d200100ce04881fd1216019c84e9207044210e40eb8004805f3f440088fe307623eea008c011000e289c048802f03fa3f0c7f183871fa100be008818f005e001c01f808d00ca48ec51391230022484479c80570066128404b9011026a02147908387064502168049029051a3e4a019c007007e48ec5138011046500be003803f144e004493284a320120e84833401180f2001ca0b803f1e720244513808d03be004403282d122460eb404b81350b3a41d482a8f991efa478c83c87c50f7600bc0198ee523963cb2003c15500f2395c7e88085000e0ed47dd4007871a055479c84a324ca001c0c7814721663c82042c3b502aa0214251812c82ab0554006c2c1080a00342118e8c82ab069c117835f009208bc07e8e8d20e60e5c03f9055044a0f8c195867502a9069e07e81a7075e4cac04b813d013e41ea0d3d05501fa0f02006c18f001904f625f8f50819316644558516813300fc9d9409586e20bdc24a409386ce0972047c05100f20dea041c48904690146041826a809b025c1d7808f009a) (ReplayFast.packedGroup 6 0x325402d8b6880bf0114055805100f6002c08e800901fa066403789ff00be027404d868508a501be05580510086025c00180672c0222bc00481991a8e2e1c290835311621fa4849836d048a2a2c30587250e3e0c4435a9305057e0c0c5bc405f808a01ec005811d01fa017a033c0ab00a2011403d800b023a0e0400480fd16262e4467d95011292327c305819906ba082202fc3ef0199016e02180970a6e002c08e8351289a25243d6860b21224dbc0f840518006011402180970246002c1c08051185630a4b0088af0f5e02ac056804b28b90146055805b00060114091805100be2e3c9d08b8680bf016c00180450246002c1c0805f0142343a02fc05b0006011402180970246580445787af2956513467c405b8006011402180970246002c1c08b1316220db4098800480070114091800315ae2c4402f80ab06ea2a6c0f780c511720012001c0450086025c091800b0702002402d800318ce2ffc63280ab16c2540462481990316351c17596328007011403d80030015016e005811d00b6198411f800b023a011403d822301fa033c1c080672b1233ea033c0450086025c36d807b0246002c1c083891fb5016e022812318ca02ac2378b608087016c005811d008a01ec021405b808a002c0048089048d014602281230b160d3c2148b8e809b368459e404b80160e0413540458342002e485800b008a0134025807b000e3f0c8db83d703d9012e005837100961444028805b03ca4754106808c80b7002c02880fd025203944858045009a002480281fd01250146025851101fa04a4072890b008a0dc4962844702e6004c09f90b303e1012e07e812901ca242c022804b00ce05e40e2404b81fa04a40728371017a012c8ea92070026002407e80d303f6448c028404b81fa016c344844e808b04a424282430a2d002e0db8129017a03f400580e5008a17dc37d82d10096016402d82072246014e90080d2809706dc02286fb0bee1724b1881dc808b03f409480bd036e002c072826f05a206240d6816d00a6066c34786890af245e41838293008a012c122807080a70b4400480fd0402014c037816684df02f40db800b036a3f6a033c067213a45fc00981f0838b42d40b3400b80f609b437d81b5001502f603f80ab04de09ec51682d100f603f47e283c5002602f418296f5038909ee148826f81fa001c0b6843911be2752135c38f0231079607e805b03c903de18180f684d3002416d42638252555a12ec0a30fbd08ce5268232834f069c0d6425784da0a5205bc26d016d05ee051817a849b09b43b14247828a261a023c009008d090e136826e847f03f4925423b82020ea2118c26d083107be0f78008845f102c135422180124a1210ec0fd0511083609493fa84170024a064209ab3e0022101c0fd236107d600485f083e303f434d41ed81fa1a7a0ebc009168d07360048bde837309b415141b18202211a0d1c0090be9066e2f48008832304a4256417b823a2a3a0bcc6890579024e02d868f01fa024a0b3c00901fa0e6c100411982320c64002416581ba3b5a0afd4b91481054e36d9064827b03f41f683c0823b17b400440f5a0aa04f483d40c986be0374791403381ba08b2001c129014603ac1ba80090cc2571400194c5251a098a012c79119f1008e38a800505a6214c16e86cd26d633ec009802502c218bc313802313f2028c019817102de0dc43ef8cbb012e1bec00a8074806727e49b5871500664dac366894f0476525c10b81f1023e007c4fa800f13e5008e0b08275065e0cd414082851976008cae1809702ea0ef40b481e909524cac8fe81af013a3b0a012c0f50246004c0128cfb000a034408c80c8805b03ac051802c81eb2e1c00282d92c1632541ad8117184221543d887a901ea053c0d0807e81eb00145c382d9192a045cb05835b184221543d98795023209f40c68026804b035c080884704ae264c0e3802481930c2439a81610192025c36d8ee3077e35dc37b40c981ae1c5406440e790a6001407380d1023201ec75b40c9890a03240ba40e7a6d6066442980e704fa1cd400987270c4e03d465d86dd023a075414289f918ba19c43238fef0df60edc0d2411d8332214c39380f519761b74009873502c215840b085e506ae035c38a848502d207a41de81b10a2e137c08f812d013a05bc0aa90be81eb0d5c38a840f295d039e07e800902ca048c05582d90496091c01286c50d96178c0dc869e81c301ec73d40d58c7e190c41a855b04f6210a040d05d00db03748394043814659b2012c60b170e31746108005041a04641a682310fb21ed42ac945d10aa13c467c802504fa045c64a82d30fa233ea012c2dd1349006625681db09125602005c07920da001c00591511d2a0d1c19491b720f9005624c885880130094004866101fa0054ae280eb01a21154021801923e2119c39f909d13520b2a00cc043001203f4ae2801501a20064931873f01220c2c80582012542020200cc0fd0012198402180eb08aa0ebca3c812b2b8a0054068801903220934339809700da4b4c8ff80d5032a3b747708edf1dc63ac42be85a70bf21b5c0bd864c81ab03442388a690db620e477187af055501b600a80092b8a025c0688019032201b49098ec320361b6c0ca40819eea3b0c1a5901480db0024ae2801501a2530ca3c819110563b0c88c86fb06b2469447d404381fa)))) (q (q (ReplayFast.packedGroup 6 0x1744021800d04423e8c09480e500a607cc0fc858f039e01748f5819103b6121c2f083850c0200bc025805a805f000c305801d044a00140b581d5160a031450580ab08220654017405b8006043c00287590c6e28dc0598327067a058c3a686d30e1237fc44783650f5e0ac454b40538006007411286b50e4e1c2c974888f0606424c3be404b8322076c2438385238a4a32021cfd500060894005831f0ba2001430b861b0c2a183c0218383018a1ff43ff87af0ef21c2c38486b50dae0b3c00289010eca02ac4428aa71a8a1b02021c003044a0c7c4b4845c801b15a42ae8567008616fc006804b00b6014c05181a280a708742f081f900a60bba025c00d0096016e06e901c8097000c1848a39008624c42e085bb0b7e16f4005831f0096214c3a2907b01ea0c1c02d86db02da037c572404b81ba003600180430b8216ec2df85bd0aba002c18f812901ca012c51c80130e4e17940bd844f083a067cb698431001a1052025c12901ca017c7e280030b76159c2ae8005044a07ac33b85e50096405a02fc003025203942dd85670aba0014112901520be07ac2f2804b832e09a2021c003044a010c0258fd31f8a19ec7ea404b80060894051827100d9010e00182250086028c138801320e5010e0018a39061215a4005831f0252001411283c901ca05ac1dc87271342031c1178043245a20ac02580ab020a0b8493d8303287e28ba025c07700160c7c186808703ee012c349881b0912460a025c0050a4636840c18af4808701dc005831f000a113c22a841d033e0184007810f11aa05fc0a7869308661e9a005c0030016121400e8225000a010c581861700de063418e83b70eb21d040d240438016010c025405bacfa0e8a021c00300860632025c003090a089413882a720e6010e15787588017000c24282250e2a00b4035827100160a9c13c905d060e093417481a6805b2c5c02d8048803b00b400e804b012e1214164805f008609b403780498e2a035c242851704da107418e896f00e20c540d78049043501be001822504e20a9c037907280e30c741db90d7034901be001822504e2004c153906e80bf0d6c242826d01ae040411d82310ad21cbc6e9402d818a000c112800506c651ec400877b07b61fec84884110096025c136801d0156016c5548253005a2a5a02dc101023500760018225000a02ac08980030096025c242812900860d8c1128005154e148c6f1801d15e61ff4037805f104a2cf40dc8a710732105c217806503d5010e0018005044a185c305805b00864dac037c0030dba1cd40258097044a1d6402f812904da03940b480ab0d6a2a9c00e87ff0ef2028c147404380060014112861706c6010c001805b000a089430d80c50c160d6c99182c9060e012c04b806f0d921b0c13689f905165574083808304ae089a037c0ab00de000c1128a9908da2b4a037c363000a0cfc45e827707060bcc54b405b80060014112861b018a182c1b1805b00de06140808af5117a0112037c003000a089430b836300872bcc45e804280b7182c9b5805a80bf01bc002405b8006016c00282250c36031430b860b0096025c59e805f00df043c0928aa7037e007202fc6ef02d206e423180ca80b7000c00282250c2e182c025809706c64dac59e917900b62a9c00e89350ffa029c3d782b1021e05a43678003000a089430d80c50c16212c22d405b8006012c04b8005044a1214136861b018a083c092806504c5012e02d800306c6089402f806f0dc204d44e08005260a0b5c188817d04fe06ec44f87fb0ffe0e543bc889d00961c22037c003044a079c002405f800604d43708363044a00144e081e7000604d43708363044a017c1be87fb0ffe1f9441b8779260a0b5c090889d26921c2413f92e10baa140a02fc363062208aa02dc7e90ffe4202028c379039101363f6883d0fd2013427f85010649013609a86e1098a141c14e404b8baa146a022c0ab1551010e0558aa68017000c13882a7202500260018af7044a09c432240038156012c028804500f6002400183031f45000e0228043000601440048199009a0d1403d800b07021bec02d837f0ffa351c1998fda80b7002c1c0836103de0baa025c043012e0344025805b00a201340228043012e01ec005811d070200247618edd06061bec77186e70a8606d4381949a80b7016c0014051800601341a28043012e436c055806f00a2017a037c04d00160e041bb8003068a0d941bf87fd2126201c001800b070232b45bb88d315e9017e026800b07022d9ca808c5080a30144026800300160e040048cad16ee2bd4ac6807306c659d46484051809a002c1c083770006010c04b80092a0236045d38aa90dce52f4b3a80ac809b0134001805100b7010ca3f809680a30114091800b070202ac5dc404d80060114091800b070200241a1804d00a21ebc3fe95bd113e016c6438d3b19ca148cb3a8d71188d016e001804321b6025a026c003008a010c04b812300160e04026405180060d0c0ab80450086025c091800b0702436c6be4003808a010c04b812300160e04004800300a2016c5888d0f2c020db445788b10f5e1fa40558b8f00be327467c944d02b60c4408793050c06330a033c12d0401017e022805b0246010c04b800b0702343c0558b8f0006580445787af1622078467c405b8006010c04b80ab00ce0db4133805f15ce) (q (ReplayFast.packedGroup 6 0x1ff43d780a101fd00460088017299202ea008c157002201fc00b807d003600b40358ed3145a39ea016c01b002e01f4008807f02ae03747728a2d1d19006e00b807d002201e4035807f02ae0c04516811a8023063400b802d012e00bc008810100de14dc36d801b007235143d690912c0213f4021401b805e0044080806f005a025c00b839f26d61b341ab801b021e02b43d687b121221ea49839601017a011402181cd01ee51e200dc161096607fc1d3847f026e01141b88281003500be0168097002e01f40b081570e3a02c445c9501289600343d687b10f6e00bc01c860b106e1ea4454909f0d6a02740878aef096601141d381350dc2033c06e8121039a0ebc08294f0813b02c43d887a92a0200e445c802f02ae02f4a9f81cd03160432016c017073e04a4242851702461edc454802d001a004405b837926ea540484f802f00721ad41a9816903d2047c1c58155035e0ae404e824880932c5c0244123816235140568011062e00e2002c3b7000a2b22070c03301c100ae0768271010201ec015411d845a3a0a08dc06b0227044c77280dd1da5044e03d80791db502a600b8cf918422e1c3e180a8821730a4008861b00e2042a086c045016a2de2085c1651dcd02163a08454800b1d040864003800a000c042410980060eaa07ec003079d03e600183c080d301a400240f5837a001205bc003016d03ce00192e681e3000c130405d80060172077c0f90009009e013800480d7000c03540a580060292076c3c3000901fe03f8004813f000c04f40dfa3ca001206dc0030875036600182c281a718ac00240cf846e0012065c00304b9031600182328187548400240c183b2001205ed613000902eeabc80048173000c91140b5aada0012059c9a9000902c60e58004815b056c00240a990d20012050d44d0009026ea548004812b000c9744093800647aa046c0a90009021e05a8004810702e4002407d81760012039c0ef000901c6232800480df000c686406d800618d2030c0030c6d017e076800480b701f4002405381e20012027c0f30009011e0018a0e808b000c66040438006318a01cc0030a0900be0018c26803f000c5c6401d80062eda00bc00304f900460018d0a801b000c3ac400b806e3df2004c039020900160018009063e004406e807b001a0014112800b00d60f2404f81528017000c00e8017001a002418f8537002201ec06c870f0016001411280ab15360544291801f115e22c43d790930f524aac4cf8ae716221c5428b84170f3612ec36690a9033d007e001801d075e002418f801101ba003400582252bca2b5c075825f08a900760018009063e00340058225003a22bc41c95e515ae51e40958a68803b000c002800b01562a6c2918151002e0034004831f0a6e004403d80d911b21c3c11287af104a424c955899f15ce2c4438a8517082e10743cd848126d61b343058191033e0e641d3811f086e159400f80c10162013c1dd876b01b63bea00bc017075e007423f8003001a002418f853700160894a3c8ad70043579436d92f8803b000c00b8513001a002400880dd0e6a002c0028225021605b4b1e80ab1536148c00e87af21264aac0e8899f15ce2c449b590b10db10076004816d00220374006831f251a18f44578850802f144400880dd110e004406e807b0912005c4d0801101ba250a00bc487002e11fc001840100120c7c00880dd00f603640068735001600143ac80ab026e2bdc1b8926923aa269c1c88727003212cc04a81fd2845005e00880dd00f6016424483a7128500262428003002201ec112800900d6005a004c01d0012003400583b712820694369814315ee18f4010401d8006004406e807b01b208944b784e109be01ac0098929013e111c4094009800622c43bc87e9115e424c3d7801100f6003439a800b000a089409580ab028605b454d81d115ee267c1b58b1100121b7416a825d04ea27e200bc003002d00460018011031e11641368485044a063400bc271054e0202008c00b002202ac54d401180160c7c00e8ae7000a148c008812b002d0076001800d00161b6c002822510a62c444cf88a30ef206341f2400d80162c4c006800b038e2b5c001800b0202001411281b1153625544dc8ac2801b000c0058b11044a00140558a9b133e229c3da88a50ef6185ca80944b1566074457380a7021e0f54051816100060014112800b1622185c7ea81090586066419b85fd008e030a005c003003a0894005816104da09c418f81cf001a010c59e8b0306e6029401740438006002c0b08225000a185c520909507a900be03d800300d600ae03c906a801b000c005826d063e08940b08271000a0e0c12a88010ffe00343bd8779018a0f54385835b083d00360018225000a0d0420890db0089002e001800b063e0894002800d04460d0430d84111fba436c7ea863702020112006c00300560034005831f003a08940628fdd1fa6176401783cb28fe19e47eb8043160a2af4b3a91a28087000c080874126c23f6c3818fd8805f000c112802b1fa63f5433d83ca805700342e8804304423e8c01580531fb900ae001800d005e080c09e804304423e8c0f981fd00ba3efc0c884870bc217f47298fd91f6a3e147eb802b0b12064c4049426800300dc000402f8006003402182211f4607cc0ef805d003a00bc7df8a7f1f0900be001800b063e) (ReplayFast.packedGroup 6 0x5dc00c86db24aa406a009c00f00ee004407a80128017000c00381610042088c007801102ae002c06e8025144e002475b40258022000c003800f004205840ab82230016037410d8025045e00bc0168187006e077c1278244805f055c0088003002e025c003800f02c20084028835b045e00b4991936b0d6a00bc0388cfb04ca3252017c1131eca093c0fb900a805b058410d83b903a9009681d81c3206a08bc33d83b903aa40f2005c0d701ca3b9483983fb005a176400581c28043021c046807d001e01dc00b8097000600440ab801313ee0144ad385370db6008464a811701f6060c0a78133025e13cc3d287a70ee64244428834904b21afc06a4021802e025c36d800300a2004c0038161001e009401d811f00421beca1f80751975009600186cd0026001c0b0800f002e025c0ff81db08fe122401f8137197600861b8828123aa20a2009c00f00ee005c04b80030686436c1c187ff0f52053c0a68117025604d4028800306b6003c6568cdb0d9a49bc1b8828123aa187c414400f800e005c04b80030022004c010802f006a436c1c187fd0ffe1ebc3f087a90ef2028452c8161001e088c012808d010e010435a86cd0e1625fc65685d5022e222c081829f02660522020c02502c20e0c3ff87a9008232b408b814f009e0f2a020c35b2646582c06e80a702c21c5406b80c704020e9c020804f00e60ee471481d5258a1abc8bc4041818605c40b689f4804b05840ab8927004a32b4020885301ba3f12007c15701a2003c0124035800e058400b809702ae008401a95a70026001c001871501ae004405180a7018e08041d78043009e01cc1f38e290cf2113474440438186054c4fd86f70d5e4b1201ac00702c2004c0038011004a028c0ab8007002600d2020c459006b27fc069402582263b7470f84590cf2031c012844d1dc1006e003815701a2003c00d402f8686008400380170022055c051802f00fa01c400a803501a2044a01ac011005e01c4006805b06860d240108013000600d464f8be306060a040cc89c70302081201ac017012e00440178071000e028c18786db266a22bc3d780ad021e0584064900b05d20bb2017c00701460d0c1a4830f0042005c04b80030022055c67d8c950532039c5ec40218006001c0808051001e055c06881611dc9004e00380030026022c080815708060144068800f1dc9005637d856b20ca01ec83640138ba2001c00b80030146004c1a183830ffa1ffc3d787a90ef20284384870b0d6a00541f8809303b6043c0a78159009e3f1200ac6d30146035c0b080590b2600541d392910042178420d907f27c624bc228402186e205ec105816d0979004e003801302c2394a009c0070146005c04b80030e2a035c0088013075e0fc406980eb258a11fc7e2807119f6317429b8020804b030c029804f1d35004e00380a302ae058402c83a7020a03bc7e24007802203b403f800d002e004403f809102ae28b401581fb000e004c08d8245001d001e01580ed0236001c00740178022005c015801701f203c40d24017828a000c00b897b02da05040a1813b060e0c2c169802f025a009438a8034805f005c4bd816f02da050409d8143060e0c2c001802f01ba1c5405980358082294a017c00306ae1c5416c824b054a165c19d860100da20a411c8089018100b6068823d03090096a6180ca802f0514001901d02020122007c15700fa020c07f8118801b038408e40059fba01e47e84003801a025c001800f000a005a006c00d068600441c187fd0f5e00940ae84f309e20564043808d2156000c00780bb0ffe1de43d487fb106e1f6c00b845d2a7e052c05e814f026604bc02f8a5119b22fc415696750f8a205463b81c104b60ecc31e859a804b045c0878003001e003400883830ffa1ebc05d87ff0ef21ea43fd87e5002e055c012877706a6001404b802d17e225fc03480cf0d6a4d5466c402d86a6180c0cc8cd906c610d2012c10f0006058400683830ffa1ebc84987fb0a4a5174ad981b30d6a025c0ed802500ee013c0a3805f005a02041fc831b1df900b641b85d10e0604841d783c6804b004400683830ffa000c29290932b661ad40ed81b3012e0d0c392800f0ffe1de43d4814d0256009433d94f901bd009638484bf07cd003e0138002800b0514a9880a3076e03140b680050069003600680030022058467c80710795000e00b80030021003600b8011001e000e076807f0056000c078809f000e5374006400f802e004405a9501192a0d4c1a88161004e1c5c1bc9531014631740078db1067632ecadb827505060da40128097026a1b849828db5271a1f9c3f6804d022a044435b86bb0f5e1eac10882130fea51740a6804f1f2900960c68161016e0c74016802e801f028c0138011016a005ca9881612a02325410b802500ca25ec1db80c5024e003a012c335002202d40138017014604a40c6837902c2540464a802529ba45e447a83a503560f844fa88ad0616015433340258e820f2c10c80b51fae19dc01280bf021e0362017c485046a041c0ba402d874e0e941c5821f035d009e006818c800f01742e0809f0346001c08e8d9900c6482c0fd837105f2481c54540178022055c00b8027016a02a2013c011002e30a4030815701a2020c04d810b0151005e008838302ae20043ca80170106009c068801b82c23ada00bc58b0706))) (q (ReplayFast.packedGroup 4 0x4c1d28015258a004424480090aca016c0d482731ca500561178059005216448f684b2802704a44df82cd0caa112c35592908023038c05181610e2e04a422692c511ba26fc24485e1074a019a000c00d0016001c051800112f60c741db816d0109000600580a3000e00340b08003012e0004183900b002201c400f803903a6011a008c003000e002c006809700022e1c5be81d316d900060808001001f036c03080be800304040b083791f46088c18581df0332003c0008250801f06641a983a713ea226c06680fc801b0634005c007001a01fc0058379014a0264a76808f22fe0bfca6e400d80fe04a41368a65001701ac00640078252002c03f806b000e025c1368a65006639ea003c0030156003c00f800b000d003e055800f001702ac01380030092025c00880130006002c04b4013800651fc5d380710009004604b871502c22e1c00f8b9100e21b6c29b818d01460bb400a837100220d6c009860b263a2d8407590b1042a160a009d32324aa49b4409401181a20464769400f8006001c005d47f003900161438004800f03b403f802b001a482c00340099682075c5a1815f1691001e12082288007006c001800f000e00440ab802100a2004c005840707ea005c03880090225005e00780070802058400b80970006035c0ab802319f6) (q (ReplayFast.packedGroup 3 0x58400280070002003406e800301a60374a23813f027204040b083790012551c20083f5002a00440fa8281002604240fd82bb01a202ba004c0dd02020584007820d011200f494680090cde00c40f1400fa88e037408080171ace20740b081290d0e49ec20e81df14e2121c32a800f033a088c02b80371f69005e1d383e92d261a1a009c6eb22f100460b08129003256043688487046900160038001001a040400581610252000c051800f002202e407984890aca0e9c0098655043248e46d880950032012c00280ef1ca5004e2cb858f096600ec10040118006001c00681010002002c094800f01d2028c0b0871708c6) (ReplayFast.packedGroup 0 0xab0016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40583 : (runProg 6 (evenMask 217) (s40583,get4 s40583 0) p40583).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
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
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 27] [12] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 57] [12] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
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
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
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
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  intro h12 h24 h28 h44 h60 h64 h72 h76 h79 h80 h88 h96 h102 h103 h106 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u109 (R u103 (R u79 Z2423 79) 103) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s40583 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3617,(R (R Z7696 u28 28) u64 64),(R u1 Z3 1)⟩,⟨(R Z1037 u88 88),(R Z4531 u96 96),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1860,Z5421,Z1860,Z1860⟩,⟨(R u113 Z2714 113),(R (R Z6652 u44 44) u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z160,Z3833,Z160,Z160⟩,⟨(R u93 Z1281 93),Z4707,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2096 45),Z5577,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R (R Z2866 u24 24) u64 64),Z6861,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4041 u72 72),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1412,(R Z4845 u72 72),Z1412,Z1412⟩,⟨(R u45 Z2305 45),(R Z5741 u96 96),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3051,(R Z7152 u44 44),Z3051,Z3051⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4346,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5134,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2525 49),(R Z6208 u44 44),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3341,(R (R (R Z7567 u24 24) u28 28) u88 88),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3658,(R Z7721 u28 28),(R u65 Z32 65)⟩,⟨Z1091,(R Z4551 u96 96),Z1091,Z1091⟩,⟨Z1925,(R (R Z5455 u96 96) u102 102),Z1925,Z1925⟩,⟨Z2757,Z6729,Z2757,Z2757⟩⟩,⟨⟨(R u65 Z233 65),Z3875,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1335,(R Z4762 u72 72),Z1335,Z1335⟩,⟨(R u106 Z2176 106),(R Z5608 u102 102),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R Z2892 u88 88),Z6907,(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨Z502,(R Z4146 u96 96),Z502,Z502⟩,⟨(R u29 Z1477 29),(R (R Z4870 u72 72) u102 102),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2337 45),Z5779,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3180 u64 64),(R Z7264 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z924,(R Z4387 u102 102),Z924,Z924⟩,⟨(R Z1736 u42 42),(R Z5160 u102 102),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2558 113),(R (R (R Z6452 u24 24) u28 28) u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3418,(R (R (R Z7635 u24 24) u28 28) u88 88),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3733,(R (R Z7753 u44 44) u64 64),(R u65 Z66 65)⟩,⟨(R Z1142 u88 88),(R Z4600 u102 102),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u103 Z2009 103),Z5499,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2791,(R Z6805 u64 64),Z2791,Z2791⟩⟩,⟨⟨Z265,(R Z3986 u72 72),Z265,Z265⟩,⟨Z1356,(R Z4801 u72 72),Z1356,Z1356⟩,⟨(R Z2210 u44 44),(R Z5659 u96 96),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R Z2971 u42 42),(R Z6984 u28 28),(R Z2971 u42 42),(R Z2971 u42 42)⟩⟩,⟨⟨(R u79 Z556 79),Z4175,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u29 Z1502 29),(R Z5077 u96 96),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z5856,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3242,(R (R Z7346 u28 28) u44 44),Z3242,Z3242⟩⟩,⟨⟨Z960,Z4446,Z960,Z960⟩,⟨(R u103 Z1808 103),Z5328,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2605 113),(R Z6504 u28 28),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3496,(R (R Z7654 u24 24) u88 88),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3774,(R Z7799 u44 44),(R u65 Z115 65)⟩,⟨Z1186,Z4673,Z1186,Z1186⟩,⟨Z2044,(R Z5537 u96 96),Z2044,Z2044⟩,⟨(R u103 Z2823 103),(R Z6833 u28 28),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4011 u72 72),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1391,(R Z4822 u72 72),Z1391,Z1391⟩,⟨(R Z2238 u111 111),Z5700,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u60 Z3009 60),(R Z7018 u44 44),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u80 Z708 80),Z4296,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1553,(R Z5104 u96 96),Z1553,Z1553⟩,⟨(R u113 Z2508 113),Z6035,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R (R Z3316 u96 96) u124 124),(R (R Z7502 u24 24) u88 88),(R (R Z3316 u96 96) u124 124),(R (R Z3316 u96 96) u124 124)⟩⟩,⟨⟨Z992,(R Z4479 u102 102),Z992,Z992⟩,⟨(R Z1844 u44 44),(R Z5371 u96 96),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2660,Z6572,Z2660,Z2660⟩,⟨Z3564,(R (R Z7674 u24 24) u88 88),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3632,(R (R Z7704 u28 28) u64 64),(R u65 Z20 65)⟩,⟨(R Z1041 u88 88),(R Z4535 u96 96),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1864,(R Z5434 u102 102),Z1864,Z1864⟩,⟨Z2731,Z6668,Z2731,Z2731⟩⟩,⟨⟨Z183,Z3848,Z183,Z183⟩,⟨(R u93 Z1293 93),Z4718,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 (R u106 Z2116 106) 109),(R Z5587 u96 96),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨Z2871,(R Z6865 u44 44),Z2871,Z2871⟩⟩,⟨⟨(R u65 Z446 65),(R Z4047 u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1463 u76 76) u124 124),(R (R (R Z4850 u72 72) u96 96) u102 102),(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨(R u45 Z2312 45),(R Z5746 u96 96),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R (R u60 (R (R Z3077 u28 28) u44 44) 60) u64 64),(R (R Z7228 u24 24) u88 88),(R (R u60 (R (R Z3077 u28 28) u44 44) 60) u64 64),(R (R u60 (R (R Z3077 u28 28) u44 44) 60) u64 64)⟩⟩,⟨⟨Z894,Z4352,Z894,Z894⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5142 u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2530 49),(R (R Z6356 u24 24) u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3359,(R (R Z7575 u24 24) u88 88),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3675,(R (R Z7731 u28 28) u64 64),(R u1 Z38 1)⟩,⟨Z1114,Z4568,Z1114,Z1114⟩,⟨Z1937,(R Z5462 u96 96),Z1937,Z1937⟩,⟨Z2771,(R Z6741 u44 44),Z2771,Z2771⟩⟩,⟨⟨Z249,Z3879,Z249,Z249⟩,⟨Z1342,(R Z4767 u72 72),Z1342,Z1342⟩,⟨(R u106 Z2180 106),(R Z5621 u102 102),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u113 Z2921 113),(R (R Z6947 u24 24) u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z506 u76 76),Z4151,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u93 Z1485 93),(R (R Z4875 u72 72) u102 102),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2358 109),(R Z5802 u102 102),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3197,Z7268,Z3197,Z3197⟩⟩,⟨⟨Z928,Z4402,Z928,Z928⟩,⟨Z1754,Z5178,Z1754,Z1754⟩,⟨(R u49 Z2577 49),(R (R (R Z6468 u24 24) u44 44) u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3434,(R (R (R Z7639 u24 24) u28 28) u88 88),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3758,Z7770,(R u65 Z70 65)⟩,⟨Z1146,(R Z4604 u102 102),Z1146,Z1146⟩,⟨(R u103 Z2016 103),(R Z5510 u96 96),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2802,(R Z6817 u64 64),Z2802,Z2802⟩⟩,⟨⟨Z290,(R Z3994 u72 72),Z290,Z290⟩,⟨Z1360,(R Z4807 u72 72),Z1360,Z1360⟩,⟨(R Z2214 u44 44),Z5666,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u106 Z2989 106),(R (R Z6991 u28 28) u64 64),(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z4186,(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u29 Z1506 29),Z5086,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u80 Z2474 80),Z5868,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨(R Z3260 u111 111),(R Z7370 u44 44),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨Z969,Z4451,Z969,Z969⟩,⟨Z1818,Z5338,Z1818,Z1818⟩,⟨(R u113 Z2615 113),(R Z6520 u28 28),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3503,(R (R Z7662 u24 24) u88 88),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3801,Z7805,(R u65 Z125 65)⟩,⟨(R Z1195 u88 88),Z4686,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2048,Z5546,Z2048,Z2048⟩,⟨(R u103 Z2830 103),(R Z6841 u44 44),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u103 (R u79 Z344 79) 103),(R (R Z4015 u72 72) u102 102),(R u103 (R u79 Z344 79) 103),(R u103 (R u79 Z344 79) 103)⟩,⟨Z1396,(R Z4828 u72 72),Z1396,Z1396⟩,⟨(R u106 Z2270 106),(R Z5711 u96 96),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3037,Z7032,Z3037,Z3037⟩⟩,⟨⟨(R u80 Z712 80),Z4314,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u29 Z1564 29),(R Z5116 u96 96),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2512 113),(R Z6057 u28 28),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3320,(R (R Z7506 u24 24) u88 88),Z3320,Z3320⟩⟩,⟨⟨(R (R Z1014 u24 24) u28 28),Z4499,(R (R Z1014 u24 24) u28 28),(R (R Z1014 u24 24) u28 28)⟩,⟨Z1848,Z5378,Z1848,Z1848⟩,⟨Z2667,Z6592,Z2667,Z2667⟩,⟨Z3575,(R (R Z7680 u24 24) u88 88),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3641,(R (R Z7711 u28 28) u64 64),(R u65 Z24 65)⟩,⟨(R u29 Z1056 29),(R Z4539 u96 96),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1868,Z5442,Z1868,Z1868⟩,⟨Z2742,Z6692,Z2742,Z2742⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z3860,(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨Z1316,Z4732,Z1316,Z1316⟩,⟨(R u106 Z2164 106),Z5597,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z2878,(R Z6873 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R u12 Z460 12),Z4131,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u29 Z1469 29),(R (R Z4857 u72 72) u96 96),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2322 109),(R Z5755 u102 102),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R Z7232 u24 24) u88 88),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z905,Z4362,Z905,Z905⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5147 u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2550 113),Z6428,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3385,(R Z7586 u28 28),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3690,Z7735,(R u1 Z42 1)⟩,⟨(R Z1119 u24 24),Z4575,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1946,(R Z5475 u102 102),Z1946,Z1946⟩,⟨(R Z2781 u102 102),Z6758,(R Z2781 u102 102),(R Z2781 u102 102)⟩⟩,⟨⟨Z256,Z3883,Z256,Z256⟩,⟨Z1346,(R (R Z4788 u72 72) u96 96),Z1346,Z1346⟩,⟨(R u106 Z2185 106),Z5643,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u113 Z2934 113),(R Z6964 u44 44),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u12 Z520 12),(R Z4156 u102 102),(R u12 Z520 12),(R u12 Z520 12)⟩,⟨(R u93 Z1490 93),(R Z4893 u72 72),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2365 109),(R Z5807 u102 102),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3208,(R (R Z7308 u24 24) u88 88),Z3208,Z3208⟩⟩,⟨⟨Z933,Z4419,Z933,Z933⟩,⟨(R Z1787 u39 39),Z5183,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2587 49),(R (R Z6481 u24 24) u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3454,(R (R Z7643 u24 24) u88 88),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3762,(R Z7776 u44 44),(R u1 Z89 1)⟩,⟨Z1161,(R Z4613 u102 102),Z1161,Z1161⟩,⟨(R (R u103 Z2025 103) u111 111),Z5520,(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,⟨Z2815,(R (R Z6821 u24 24) u88 88),Z2815,Z2815⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),(R Z3999 u72 72),(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨(R Z1381 u28 28),(R Z4812 u72 72),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2224,Z5671,Z2224,Z2224⟩,⟨(R Z2994 u124 124),(R Z7002 u44 44),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4270 u96 96),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1510 29),(R Z5091 u96 96),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u80 Z2479 80),Z5996,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3293,(R (R Z7382 u44 44) u64 64),Z3293,Z3293⟩⟩,⟨⟨Z980,Z4463,Z980,Z980⟩,⟨Z1824,(R Z5352 u96 96),Z1824,Z1824⟩,⟨Z2628,Z6536,Z2628,Z2628⟩,⟨Z3527,(R (R (R Z7666 u24 24) u64 64) u88 88),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3823,(R Z7820 u44 44),(R u65 Z129 65)⟩,⟨(R Z1199 u88 88),Z4695,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z2055 u39 39),(R Z5553 u102 102),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2835,(R Z6849 u44 44),Z2835,Z2835⟩⟩,⟨⟨Z360,(R Z4027 u72 72),Z360,Z360⟩,⟨Z1403,(R Z4834 u72 72),Z1403,Z1403⟩,⟨(R u45 Z2297 45),(R Z5716 u96 96),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3043,(R (R (R Z7111 u24 24) u44 44) u88 88),Z3043,Z3043⟩⟩,⟨⟨(R u80 (R u79 Z758 79) 80),Z4323,(R u80 (R u79 Z758 79) 80),(R u80 (R u79 Z758 79) 80)⟩,⟨(R u93 (R u79 Z1591 79) 93),Z5122,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u113 Z2516 113),Z6072,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3326,(R (R Z7510 u24 24) u88 88),Z3326,Z3326⟩⟩,⟨⟨Z1023,Z4511,Z1023,Z1023⟩,⟨Z1852,(R Z5388 u102 102),Z1852,Z1852⟩,⟨(R Z2676 u124 124),Z6608,(R Z2676 u124 124),(R Z2676 u124 124)⟩,⟨Z3589,(R (R (R Z7684 u24 24) u64 64) u88 88),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3649,(R (R Z7715 u28 28) u44 44),(R u65 Z28 65)⟩,⟨(R u93 Z1077 93),(R Z4547 u96 96),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u45 Z1879 45),Z5448,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2749,(R (R Z6719 u24 24) u88 88),Z2749,Z2749⟩⟩,⟨⟨(R u65 Z221 65),Z3866,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1328 u28 28),(R Z4755 u72 72),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u106 Z2171 106),(R Z5603 u96 96),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R Z2888 u88 88),(R Z6890 u28 28),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R Z484 u42 42),Z4138,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R u29 Z1473 29),(R Z4863 u72 72),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2329,(R Z5760 u102 102),Z2329,Z2329⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7241 u28 28) u44 44),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z920,(R Z4378 u96 96),Z920,Z920⟩,⟨Z1712,Z5153,Z1712,Z1712⟩,⟨(R u113 Z2554 113),Z6444,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3399,(R (R Z7617 u44 44) u64 64),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3718,(R Z7747 u64 64),(R u65 Z62 65)⟩,⟨Z1131,Z4587,Z1131,Z1131⟩,⟨Z1950,(R Z5480 u102 102),Z1950,Z1950⟩,⟨(R Z2785 u102 102),Z6777,(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨Z261,(R Z3938 u102 102),Z261,Z261⟩,⟨Z1350,(R Z4794 u72 72),Z1350,Z1350⟩,⟨Z2189,(R Z5653 u96 96),Z2189,Z2189⟩,⟨(R u60 Z2950 60),(R (R Z6976 u24 24) u88 88),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R u79 Z550 79),Z4170,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u93 Z1497 93),(R Z4899 u72 72),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2435,(R Z5813 u102 102),Z2435,Z2435⟩,⟨(R Z3233 u64 64),(R (R (R Z7342 u24 24) u64 64) u88 88),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z953,(R Z4428 u96 96),Z953,Z953⟩,⟨(R u103 Z1797 103),Z5192,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2591 49),(R (R (R Z6491 u24 24) u64 64) u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3488,(R (R Z7647 u24 24) u88 88),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3767,(R Z7786 u64 64),(R u1 Z100 1)⟩,⟨(R Z1170 u24 24),(R Z4617 u102 102),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2030,Z5531,Z2030,Z2030⟩,⟨(R u103 Z2819 103),(R Z6829 u28 28),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z306,(R (R Z4005 u72 72) u96 96),Z306,Z306⟩,⟨(R Z1385 u28 28),(R Z4816 u72 72),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2231,(R Z5678 u102 102),Z2231,Z2231⟩,⟨(R u60 Z3004 60),Z7014,(R u60 Z3004 60),(R u60 Z3004 60)⟩⟩,⟨⟨(R Z692 u16 16),(R Z4278 u102 102),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1534 93),Z5097,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2490 49),Z6016,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R (R Z3312 u96 96) u124 124),(R Z7490 u28 28),(R (R Z3312 u96 96) u124 124),(R (R Z3312 u96 96) u124 124)⟩⟩,⟨⟨Z985,(R Z4470 u96 96),Z985,Z985⟩,⟨Z1831,(R (R Z5364 u96 96) u102 102),Z1831,Z1831⟩,⟨(R u60 Z2646 60),Z6556,(R u60 Z2646 60),(R u60 Z2646 60)⟩,⟨Z3533,(R (R (R Z7670 u24 24) u44 44) u88 88),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3829,(R (R Z7831 u44 44) u64 64),(R u12 Z146 12)⟩,⟨(R u29 Z1260 29),Z4703,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u103 Z2064 103),(R Z5558 u102 102),(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2846,(R Z6855 u64 64),Z2846,Z2846⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z4032 u72 72),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1408,(R Z4839 u72 72),Z1408,Z1408⟩,⟨(R u45 Z2301 45),(R (R Z5723 u96 96) u102 102),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3047 u124 124),(R (R Z7127 u28 28) u64 64),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4328 u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 (R u79 Z1595 79) 93),(R Z5127 u96 96),(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u113 Z2521 113),Z6148,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3333,(R Z7524 u44 44),Z3333,Z3333⟩⟩,⟨⟨Z1030,(R (R Z4518 u96 96) u102 102),Z1030,Z1030⟩,⟨Z1856,Z5408,Z1856,Z1856⟩,⟨(R u49 Z2682 49),(R Z6628 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3613,(R Z7689 u28 28),Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3618,(R Z7697 u28 28),(R u1 Z4 1)⟩,⟨(R Z1038 u88 88),(R Z4532 u96 96),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1861,Z5425,Z1861,Z1861⟩,⟨(R u113 Z2719 113),Z6656,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u12 Z161 12),Z3835,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u93 Z1286 93),Z4708,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2107 u42 42),Z5579,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z2867,(R Z6862 u64 64),Z2867,Z2867⟩⟩,⟨⟨Z429,(R Z4042 u72 72),Z429,Z429⟩,⟨Z1441,(R Z4847 u72 72),Z1441,Z1441⟩,⟨(R u45 Z2306 45),(R Z5742 u96 96),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u60 Z3054 60),(R Z7156 u44 44),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4347,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),Z5137,(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u49 Z2526 49),Z6216,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3351,(R (R Z7570 u24 24) u88 88),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3671,(R (R Z7722 u28 28) u64 64),(R u65 Z34 65)⟩,⟨Z1095,(R Z4552 u96 96),Z1095,Z1095⟩,⟨Z1927,(R Z5458 u96 96),Z1927,Z1927⟩,⟨Z2762,(R Z6730 u64 64),Z2762,Z2762⟩⟩,⟨⟨(R u65 Z239 65),Z3876,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1336,(R Z4763 u72 72),Z1336,Z1336⟩,⟨(R u106 Z2177 106),Z5612,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u49 Z2895 49),Z6908,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u106 Z503 106),(R Z4147 u96 96),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u29 Z1478 29),(R (R Z4871 u72 72) u102 102),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u45 Z2338 45),Z5781,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R Z3181 u64 64),(R Z7265 u44 44),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z925,(R Z4388 u102 102),Z925,Z925⟩,⟨(R Z1737 u42 42),(R Z5161 u102 102),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2574,(R (R Z6456 u24 24) u88 88),Z2574,Z2574⟩,⟨Z3427,(R (R (R (R Z7636 u24 24) u28 28) u44 44) u88 88),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3735,(R Z7758 u64 64),(R u65 Z67 65)⟩,⟨(R Z1143 u88 88),(R Z4601 u102 102),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u103 Z2010 103),Z5501,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2792,(R (R Z6806 u24 24) u88 88),Z2792,Z2792⟩⟩,⟨⟨Z266,(R Z3990 u72 72),Z266,Z266⟩,⟨Z1357,(R (R Z4802 u72 72) u96 96),Z1357,Z1357⟩,⟨(R Z2211 u44 44),(R Z5661 u96 96),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u106 Z2978 106),(R (R Z6985 u28 28) u44 44),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨(R u79 Z557 79),Z4182,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u29 Z1503 29),(R Z5079 u102 102),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z5859,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨Z3255,(R (R Z7352 u28 28) u64 64),Z3255,Z3255⟩⟩,⟨⟨Z962,Z4447,Z962,Z962⟩,⟨(R u103 Z1809 103),(R Z5329 u96 96),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2612 113),(R (R Z6508 u28 28) u44 44),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3498,(R (R (R Z7659 u24 24) u64 64) u88 88),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3793,(R Z7800 u44 44),(R u65 Z116 65)⟩,⟨Z1187,Z4675,Z1187,Z1187⟩,⟨Z2045,(R Z5538 u96 96),Z2045,Z2045⟩,⟨(R u103 Z2827 103),(R (R Z6838 u28 28) u64 64),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u103 (R u79 Z341 79) 103),(R Z4012 u72 72),(R u103 (R u79 Z341 79) 103),(R u103 (R u79 Z341 79) 103)⟩,⟨Z1393,(R Z4824 u72 72),Z1393,Z1393⟩,⟨(R Z2240 u111 111),Z5701,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3012,(R Z7020 u44 44),Z3012,Z3012⟩⟩,⟨⟨(R u80 Z709 80),Z4306,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u29 Z1554 29),Z5105,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2509 113),Z6036,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3317,(R (R Z7503 u24 24) u88 88),Z3317,Z3317⟩⟩,⟨⟨Z993,Z4493,Z993,Z993⟩,⟨Z1845,(R Z5372 u96 96),Z1845,Z1845⟩,⟨Z2661,(R Z6576 u44 44),Z2661,Z2661⟩,⟨Z3566,(R (R (R Z7677 u24 24) u64 64) u88 88),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3633,(R (R Z7705 u28 28) u44 44),(R u65 Z21 65)⟩,⟨Z1042,(R Z4536 u96 96),Z1042,Z1042⟩,⟨Z1865,Z5437,Z1865,Z1865⟩,⟨Z2734,(R Z6672 u64 64),Z2734,Z2734⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),Z3854,(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨Z1304,Z4720,Z1304,Z1304⟩,⟨(R u109 Z2121 109),Z5588,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2872,(R Z6867 u44 44),Z2872,Z2872⟩⟩,⟨⟨(R u65 Z447 65),(R Z4048 u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R (R Z1464 u76 76) u96 96) u124 124),(R (R Z4853 u72 72) u96 96),(R (R (R Z1464 u76 76) u96 96) u124 124),(R (R (R Z1464 u76 76) u96 96) u124 124)⟩,⟨(R u109 Z2314 109),(R Z5748 u96 96),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R u60 (R (R Z3078 u28 28) u44 44) 60) u64 64),(R (R Z7229 u24 24) u88 88),(R (R u60 (R (R Z3078 u28 28) u44 44) 60) u64 64),(R (R u60 (R (R Z3078 u28 28) u44 44) 60) u64 64)⟩⟩,⟨⟨Z900,Z4354,Z900,Z900⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5143 u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2531 49),(R (R Z6404 u24 24) u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3361,(R (R (R Z7577 u24 24) u64 64) u88 88),Z3361,Z3361⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3677,(R (R Z7732 u28 28) u64 64),(R u1 Z39 1)⟩,⟨(R Z1116 u24 24),Z4569,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1940,(R Z5463 u96 96),Z1940,Z1940⟩,⟨Z2773,Z6746,Z2773,Z2773⟩⟩,⟨⟨Z250,Z3880,Z250,Z250⟩,⟨Z1343,(R Z4784 u72 72),Z1343,Z1343⟩,⟨(R u106 Z2182 106),(R Z5623 u102 102),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u113 Z2927 113),(R Z6952 u44 44),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z512,Z4152,Z512,Z512⟩,⟨(R u93 Z1486 93),(R Z4889 u72 72),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2359 109),(R Z5803 u102 102),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3199,(R Z7271 u64 64),Z3199,Z3199⟩⟩,⟨⟨Z929,Z4403,Z929,Z929⟩,⟨(R u106 Z1758 106),Z5179,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u49 Z2578 49),(R (R Z6472 u24 24) u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3437,(R (R (R Z7640 u24 24) u28 28) u88 88),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3759,Z7773,(R u65 Z71 65)⟩,⟨(R Z1147 u88 88),(R Z4606 u102 102),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u103 Z2019 103),Z5511,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2805,(R (R (R Z6818 u24 24) u28 28) u88 88),Z2805,Z2805⟩⟩,⟨⟨(R Z294 u72 72),(R Z3995 u72 72),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1374,(R Z4808 u72 72),Z1374,Z1374⟩,⟨Z2217,Z5667,Z2217,Z2217⟩,⟨Z2990,(R Z6994 u44 44),Z2990,Z2990⟩⟩,⟨⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),Z4187,(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44)⟩,⟨(R u29 Z1507 29),Z5087,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u80 Z2476 80),(R (R Z5984 u24 24) u88 88),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R Z3261 u111 111),Z7371,(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨Z970,Z4452,Z970,Z970⟩,⟨Z1819,Z5339,Z1819,Z1819⟩,⟨(R u113 Z2616 113),(R Z6524 u28 28),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3505,(R (R Z7663 u24 24) u88 88),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3809,(R Z7807 u64 64),(R u65 Z126 65)⟩,⟨(R Z1196 u88 88),Z4687,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2049,Z5547,Z2049,Z2049⟩,⟨Z2831,Z6842,Z2831,Z2831⟩⟩,⟨⟨(R u103 (R u79 Z346 79) 103),(R (R Z4016 u72 72) u102 102),(R u103 (R u79 Z346 79) 103),(R u103 (R u79 Z346 79) 103)⟩,⟨Z1400,(R (R Z4829 u72 72) u102 102),Z1400,Z1400⟩,⟨Z2273,(R Z5712 u96 96),Z2273,Z2273⟩,⟨Z3038,(R (R Z7083 u24 24) u88 88),Z3038,Z3038⟩⟩,⟨⟨(R Z722 u77 77),Z4318,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u29 Z1566 29),Z5117,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2513 113),(R Z6059 u28 28),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3321,(R (R Z7507 u24 24) u88 88),Z3321,Z3321⟩⟩,⟨⟨(R (R Z1015 u24 24) u28 28),Z4506,(R (R Z1015 u24 24) u28 28),(R (R Z1015 u24 24) u28 28)⟩,⟨Z1849,(R Z5384 u102 102),Z1849,Z1849⟩,⟨Z2670,Z6596,Z2670,Z2670⟩,⟨Z3577,(R (R (R Z7681 u24 24) u64 64) u88 88),Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3642,(R (R Z7712 u28 28) u44 44),(R u65 Z25 65)⟩,⟨(R u29 Z1057 29),(R Z4540 u96 96),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1869,(R Z5443 u96 96),Z1869,Z1869⟩,⟨Z2744,Z6696,Z2744,Z2744⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z3861,(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨Z1317,(R Z4752 u72 72),Z1317,Z1317⟩,⟨(R u106 Z2165 106),(R Z5598 u96 96),(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨Z2880,(R Z6882 u64 64),Z2880,Z2880⟩⟩,⟨⟨(R u12 Z462 12),Z4132,(R u12 Z462 12),(R u12 Z462 12)⟩,⟨(R u29 Z1470 29),(R (R Z4858 u72 72) u96 96),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2323 109),(R Z5756 u102 102),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R (R Z7235 u24 24) u88 88),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z906,Z4366,Z906,Z906⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5148 u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2551 113),Z6432,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3393,(R (R Z7587 u28 28) u64 64),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3691,(R Z7740 u64 64),(R u1 Z43 1)⟩,⟨(R Z1121 u24 24),Z4576,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1947,(R Z5476 u102 102),Z1947,Z1947⟩,⟨Z2782,Z6770,Z2782,Z2782⟩⟩,⟨⟨Z257,Z3884,Z257,Z257⟩,⟨Z1347,(R Z4789 u72 72),Z1347,Z1347⟩,⟨(R u106 Z2186 106),Z5645,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨Z2942,(R (R (R Z6971 u24 24) u28 28) u88 88),Z2942,Z2942⟩⟩,⟨⟨(R u12 Z521 12),Z4165,(R u12 Z521 12),(R u12 Z521 12)⟩,⟨(R u93 Z1492 93),(R Z4894 u72 72),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2383 45),(R Z5809 u102 102),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3209,(R (R Z7335 u24 24) u88 88),Z3209,Z3209⟩⟩,⟨⟨Z934,Z4423,Z934,Z934⟩,⟨(R Z1788 u39 39),Z5186,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2588 49),(R (R Z6484 u24 24) u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3455,(R (R Z7644 u24 24) u88 88),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3763,(R Z7777 u44 44),(R u1 Z91 1)⟩,⟨Z1166,(R Z4614 u102 102),Z1166,Z1166⟩,⟨(R (R u103 Z2027 103) u111 111),(R Z5521 u96 96),(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,⟨(R u103 Z2816 103),(R (R (R Z6822 u24 24) u44 44) u88 88),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),(R Z4000 u72 72),(R (R Z299 u72 72) u102 102),(R (R Z299 u72 72) u102 102)⟩,⟨(R Z1382 u28 28),(R Z4813 u72 72),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2225,(R Z5674 u102 102),Z2225,Z2225⟩,⟨Z2999,(R Z7009 u44 44),Z2999,Z2999⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4272 u96 96),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1531 93),Z5092,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u80 Z2480 80),Z6000,(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3298,(R Z7387 u64 64),Z3298,Z3298⟩⟩,⟨⟨Z982,Z4466,Z982,Z982⟩,⟨Z1825,Z5357,Z1825,Z1825⟩,⟨(R u60 Z2633 60),Z6540,(R u60 Z2633 60),(R u60 Z2633 60)⟩,⟨Z3528,(R (R (R Z7667 u24 24) u44 44) u88 88),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3825,(R (R Z7822 u44 44) u64 64),(R u65 Z130 65)⟩,⟨Z1200,Z4696,Z1200,Z1200⟩,⟨Z2056,(R Z5554 u102 102),Z2056,Z2056⟩,⟨Z2840,Z6850,Z2840,Z2840⟩⟩,⟨⟨Z366,(R Z4028 u72 72),Z366,Z366⟩,⟨Z1404,(R Z4836 u72 72),Z1404,Z1404⟩,⟨(R u45 Z2298 45),(R (R Z5719 u96 96) u102 102),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3044,(R (R Z7116 u24 24) u88 88),Z3044,Z3044⟩⟩,⟨⟨(R (R u79 (R Z776 u77 77) 79) u111 111),(R Z4325 u96 96),(R (R u79 (R Z776 u77 77) 79) u111 111),(R (R u79 (R Z776 u77 77) 79) u111 111)⟩,⟨(R u93 Z1592 93),Z5123,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2517 113),Z6080,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3327,(R (R (R Z7511 u24 24) u64 64) u88 88),Z3327,Z3327⟩⟩,⟨⟨Z1024,(R Z4515 u96 96),Z1024,Z1024⟩,⟨Z1853,(R Z5389 u102 102),Z1853,Z1853⟩,⟨(R Z2678 u124 124),Z6612,(R Z2678 u124 124),(R Z2678 u124 124)⟩,⟨Z3591,(R (R (R Z7686 u24 24) u64 64) u88 88),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3651,(R (R Z7716 u28 28) u44 44),(R u65 Z29 65)⟩,⟨(R u93 Z1082 93),(R Z4548 u96 96),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5449,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2750,(R Z6720 u28 28),Z2750,Z2750⟩⟩,⟨⟨(R u65 Z226 65),Z3868,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1329 u28 28),(R (R Z4757 u72 72) u96 96),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R u106 Z2173 106),(R Z5604 u96 96),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R Z2889 u88 88),(R Z6894 u44 44),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z491,Z4139,Z491,Z491⟩,⟨(R u29 Z1474 29),(R Z4864 u72 72),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2331 45),Z5774,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7247 u28 28) u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z921,(R Z4380 u96 96),Z921,Z921⟩,⟨(R Z1733 u42 42),Z5155,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2555 113),(R Z6448 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3403,(R Z7622 u64 64),Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3719,(R Z7748 u44 44),(R u65 Z63 65)⟩,⟨Z1139,Z4588,Z1139,Z1139⟩,⟨(R u103 Z2004 103),Z5494,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R Z2786 u102 102),(R (R Z6794 u24 24) u88 88),(R Z2786 u102 102),(R Z2786 u102 102)⟩⟩,⟨⟨Z262,(R Z3978 u72 72),Z262,Z262⟩,⟨Z1353,(R Z4797 u72 72),Z1353,Z1353⟩,⟨Z2204,(R (R Z5654 u96 96) u102 102),Z2204,Z2204⟩,⟨(R u60 Z2957 60),(R (R Z6979 u24 24) u88 88),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨(R u79 Z551 79),Z4171,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R Z4900 u72 72),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R (R Z2456 u44 44) u64 64),(R Z5816 u102 102),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨(R Z3234 u64 64),(R Z7343 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z954,(R Z4434 u102 102),Z954,Z954⟩,⟨(R u103 Z1798 103),(R Z5316 u96 96),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2602 113),(R (R (R Z6492 u24 24) u64 64) u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3489,(R (R (R Z7651 u24 24) u64 64) u88 88),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3769,(R Z7796 u64 64),(R u1 Z101 1)⟩,⟨(R Z1171 u24 24),(R Z4618 u102 102),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z2041,(R Z5532 u96 96),Z2041,Z2041⟩,⟨Z2820,(R Z6830 u28 28),Z2820,Z2820⟩⟩,⟨⟨(R (R Z322 u15 15) u39 39),(R (R Z4006 u72 72) u96 96),(R (R Z322 u15 15) u39 39),(R (R Z322 u15 15) u39 39)⟩,⟨Z1388,(R (R Z4817 u72 72) u102 102),Z1388,Z1388⟩,⟨Z2235,(R Z5679 u102 102),Z2235,Z2235⟩,⟨(R u60 Z3005 60),(R Z7015 u64 64),(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R Z693 u16 16),(R Z4280 u102 102),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1535 93),Z5098,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2505 49),Z6020,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R (R Z3313 u96 96) u124 124),(R Z7494 u44 44),(R (R Z3313 u96 96) u124 124),(R (R Z3313 u96 96) u124 124)⟩⟩,⟨⟨Z986,(R Z4471 u96 96),Z986,Z986⟩,⟨Z1834,(R Z5367 u96 96),Z1834,Z1834⟩,⟨Z2647,Z6560,Z2647,Z2647⟩,⟨Z3536,(R (R (R Z7671 u24 24) u44 44) u88 88),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3830,(R (R Z7832 u44 44) u64 64),(R u12 Z152 12)⟩,⟨(R u29 Z1261 29),Z4704,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2073,Z5572,Z2073,Z2073⟩,⟨Z2852,(R Z6856 u44 44),Z2852,Z2852⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z4034 u72 72),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1409,(R (R Z4840 u72 72) u102 102),Z1409,Z1409⟩,⟨(R u45 Z2302 45),(R (R Z5724 u96 96) u102 102),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R Z3048 u124 124),(R Z7138 u44 44),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4334 u102 102),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R (R Z1627 u16 16) u24 24) u28 28),Z5128,(R (R (R Z1627 u16 16) u24 24) u28 28),(R (R (R Z1627 u16 16) u24 24) u28 28)⟩,⟨Z2522,(R (R Z6187 u24 24) u88 88),Z2522,Z2522⟩,⟨Z3335,(R Z7546 u44 44),Z3335,Z3335⟩⟩,⟨⟨Z1031,(R (R Z4519 u96 96) u102 102),Z1031,Z1031⟩,⟨Z1857,Z5410,Z1857,Z1857⟩,⟨Z2705,(R Z6632 u44 44),Z2705,Z2705⟩,⟨Z3614,(R (R Z7690 u28 28) u44 44),Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3619,(R (R Z7698 u28 28) u44 44),(R u1 Z18 1)⟩,⟨Z1039,(R Z4533 u96 96),Z1039,Z1039⟩,⟨Z1862,Z5426,Z1862,Z1862⟩,⟨(R u113 Z2720 113),Z6660,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z164,Z3842,Z164,Z164⟩,⟨(R u93 Z1287 93),Z4714,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 (R u106 Z2110 106) 109),Z5580,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨Z2868,(R Z6863 u44 44),Z2868,Z2868⟩⟩,⟨⟨(R u65 Z434 65),(R Z4043 u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1460 u76 76) u96 96),(R Z4848 u72 72),(R (R Z1460 u76 76) u96 96),(R (R Z1460 u76 76) u96 96)⟩,⟨(R u45 Z2307 45),(R Z5743 u96 96),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R (R u60 (R Z3074 u28 28) 60) u64 64),(R (R Z7203 u24 24) u88 88),(R (R u60 (R Z3074 u28 28) 60) u64 64),(R (R u60 (R Z3074 u28 28) 60) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4350,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R Z5138 u96 96),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u49 Z2528 49),(R (R Z6248 u24 24) u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3352,(R (R (R Z7571 u24 24) u44 44) u88 88),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3672,(R (R Z7726 u28 28) u64 64),(R u1 Z36 1)⟩,⟨Z1101,(R Z4555 u102 102),Z1101,Z1101⟩,⟨Z1934,(R Z5459 u96 96),Z1934,Z1934⟩,⟨Z2764,(R (R Z6736 u24 24) u88 88),Z2764,Z2764⟩⟩,⟨⟨(R Z244 u77 77),Z3877,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1337,(R Z4764 u72 72),Z1337,Z1337⟩,⟨(R u106 Z2178 106),(R Z5619 u102 102),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u49 Z2902 49),Z6909,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u106 Z504 106),(R Z4148 u96 96),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u29 Z1483 29),(R (R Z4872 u72 72) u102 102),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2339 45),Z5782,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3182 u64 64),Z7266,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z926,Z4399,Z926,Z926⟩,⟨(R u106 Z1752 106),(R Z5163 u102 102),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2575,(R (R Z6460 u24 24) u88 88),Z2575,Z2575⟩,⟨Z3432,(R (R (R Z7637 u24 24) u28 28) u88 88),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3741,(R Z7767 u64 64),(R u65 Z68 65)⟩,⟨(R Z1144 u88 88),(R Z4602 u102 102),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u103 Z2013 103),Z5502,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2794,(R Z6807 u28 28),Z2794,Z2794⟩⟩,⟨⟨Z267,(R Z3991 u72 72),Z267,Z267⟩,⟨Z1358,(R Z4803 u72 72),Z1358,Z1358⟩,⟨(R Z2212 u44 44),(R Z5662 u96 96),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2979,(R Z6987 u28 28),Z2979,Z2979⟩⟩,⟨⟨(R Z562 u76 76),Z4183,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1504 29),Z5082,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),Z5864,(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨(R Z3258 u111 111),Z7362,(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨Z967,Z4449,Z967,Z967⟩,⟨(R u103 Z1810 103),(R Z5331 u102 102),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2613 113),(R Z6512 u28 28),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3500,(R (R (R Z7660 u24 24) u44 44) u88 88),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3794,(R Z7801 u44 44),(R u65 Z117 65)⟩,⟨Z1190,Z4679,Z1190,Z1190⟩,⟨Z2046,(R Z5540 u96 96),Z2046,Z2046⟩,⟨Z2828,Z6839,Z2828,Z2828⟩⟩,⟨⟨(R u103 Z342 103),(R (R Z4013 u72 72) u102 102),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1394,(R Z4825 u72 72),Z1394,Z1394⟩,⟨(R Z2241 u111 111),Z5707,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3015,(R (R Z7021 u44 44) u64 64),Z3015,Z3015⟩⟩,⟨⟨(R u80 Z710 80),Z4310,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u29 Z1555 29),Z5109,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2510 113),Z6052,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3318,(R (R Z7504 u24 24) u88 88),Z3318,Z3318⟩⟩,⟨⟨Z999,Z4494,Z999,Z999⟩,⟨Z1846,(R Z5373 u102 102),Z1846,Z1846⟩,⟨Z2664,Z6580,Z2664,Z2664⟩,⟨Z3572,(R (R Z7678 u24 24) u88 88),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3635,(R Z7706 u28 28),(R u65 Z22 65)⟩,⟨(R u29 Z1044 29),(R Z4537 u96 96),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1866,Z5438,Z1866,Z1866⟩,⟨Z2736,Z6680,Z2736,Z2736⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3858,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1307,Z4730,Z1307,Z1307⟩,⟨(R u109 Z2122 109),(R Z5589 u102 102),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2874,(R (R Z6868 u44 44) u64 64),Z2874,Z2874⟩⟩,⟨⟨(R Z455 u77 77),Z4126,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R (R (R Z1465 u76 76) u96 96) u124 124),(R (R Z4854 u72 72) u96 96),(R (R (R Z1465 u76 76) u96 96) u124 124),(R (R (R Z1465 u76 76) u96 96) u124 124)⟩,⟨(R u109 Z2315 109),(R Z5749 u96 96),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7230 u24 24) u88 88),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z901,Z4355,Z901,Z901⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5144 u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2532 49),Z6416,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3370,(R (R Z7581 u28 28) u44 44),Z3370,Z3370⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3679,Z7733,(R u1 Z40 1)⟩,⟨(R Z1117 u24 24),Z4571,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1943,(R Z5464 u102 102),Z1943,Z1943⟩,⟨Z2775,Z6755,Z2775,Z2775⟩⟩,⟨⟨Z251,Z3881,Z251,Z251⟩,⟨Z1344,(R Z4785 u72 72),Z1344,Z1344⟩,⟨(R u106 Z2183 106),(R Z5624 u102 102),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u113 Z2928 113),(R (R Z6959 u24 24) u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u12 Z515 12),(R Z4154 u102 102),(R u12 Z515 12),(R u12 Z515 12)⟩,⟨(R u93 Z1488 93),(R Z4890 u72 72),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 (R u106 Z2361 106) 109),(R Z5805 u102 102),(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨Z3205,(R (R Z7277 u44 44) u64 64),Z3205,Z3205⟩⟩,⟨⟨Z930,Z4407,Z930,Z930⟩,⟨(R Z1761 u102 102),Z5181,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2579 49),(R (R Z6476 u24 24) u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3451,(R (R (R Z7641 u24 24) u28 28) u88 88),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z87,Z3760,Z7774,Z87⟩,⟨Z1148,(R Z4607 u102 102),Z1148,Z1148⟩,⟨(R u103 Z2022 103),(R Z5512 u102 102),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R Z2810 u39 39),(R (R Z6819 u24 24) u88 88),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R Z3996 u72 72),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1375,(R Z4809 u72 72),Z1375,Z1375⟩,⟨Z2218,Z5668,Z2218,Z2218⟩,⟨(R u106 Z2991 106),(R Z7000 u64 64),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),Z4254,(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44)⟩,⟨(R u29 Z1508 29),Z5089,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u80 Z2477 80),(R Z5988 u28 28),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨(R Z3263 u111 111),(R Z7376 u64 64),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨Z971,Z4454,Z971,Z971⟩,⟨Z1821,(R Z5341 u96 96),Z1821,Z1821⟩,⟨(R u113 Z2617 113),(R (R Z6529 u28 28) u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3506,(R (R Z7664 u24 24) u88 88),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3813,(R Z7817 u64 64),(R u65 Z127 65)⟩,⟨(R Z1197 u88 88),Z4691,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2050,Z5549,Z2050,Z2050⟩,⟨(R u103 Z2832 103),(R Z6847 u64 64),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z354,(R Z4025 u72 72),Z354,Z354⟩,⟨Z1401,(R Z4832 u72 72),Z1401,Z1401⟩,⟨(R u106 Z2279 106),(R Z5713 u96 96),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3041,(R (R (R Z7107 u24 24) u28 28) u88 88),Z3041,Z3041⟩⟩,⟨⟨(R u80 (R u79 Z755 79) 80),Z4319,(R u80 (R u79 Z755 79) 80),(R u80 (R u79 Z755 79) 80)⟩,⟨(R u29 Z1568 29),(R Z5118 u102 102),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2514 113),(R Z6060 u28 28),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3323,(R (R Z7508 u24 24) u88 88),Z3323,Z3323⟩⟩,⟨⟨Z1017,Z4507,Z1017,Z1017⟩,⟨Z1850,(R Z5385 u102 102),Z1850,Z1850⟩,⟨Z2673,(R Z6600 u64 64),Z2673,Z2673⟩,⟨Z3578,(R (R Z7682 u24 24) u88 88),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3644,(R (R Z7713 u28 28) u44 44),(R u65 Z26 65)⟩,⟨(R u93 Z1070 93),(R Z4545 u96 96),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1870,Z5444,Z1870,Z1870⟩,⟨Z2746,(R Z6700 u64 64),Z2746,Z2746⟩⟩,⟨⟨(R u1 Z195 1),Z3863,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1326,(R Z4753 u72 72),Z1326,Z1326⟩,⟨(R u106 Z2166 106),(R (R Z5599 u96 96) u102 102),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z2883,(R Z6883 u64 64),Z2883,Z2883⟩⟩,⟨⟨(R u12 Z470 12),Z4134,(R u12 Z470 12),(R u12 Z470 12)⟩,⟨(R u29 Z1471 29),(R (R Z4859 u72 72) u102 102),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2325 109),(R Z5757 u102 102),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R (R Z7237 u24 24) u64 64) u88 88),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z907,Z4367,Z907,Z907⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5151,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2552 113),Z6436,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3395,(R Z7605 u44 44),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3703,(R Z7741 u44 44),(R u1 Z44 1)⟩,⟨Z1127,Z4582,Z1127,Z1127⟩,⟨Z1948,(R Z5477 u102 102),Z1948,Z1948⟩,⟨(R Z2783 u102 102),Z6771,(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨Z258,Z3885,Z258,Z258⟩,⟨Z1348,(R (R Z4790 u72 72) u102 102),Z1348,Z1348⟩,⟨(R u106 Z2187 106),Z5646,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z2946,(R (R Z6974 u24 24) u88 88),Z2946,Z2946⟩⟩,⟨⟨(R u12 Z522 12),Z4166,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1493 93),(R Z4896 u72 72),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2385 45),(R Z5810 u102 102),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3211,(R (R (R Z7336 u24 24) u44 44) u88 88),Z3211,Z3211⟩⟩,⟨⟨Z936,(R Z4426 u96 96),Z936,Z936⟩,⟨Z1789,Z5188,Z1789,Z1789⟩,⟨(R u49 Z2589 49),(R (R Z6488 u24 24) u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3456,(R (R (R Z7645 u24 24) u44 44) u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3764,(R (R Z7781 u44 44) u64 64),(R u1 Z92 1)⟩,⟨Z1167,(R Z4615 u102 102),Z1167,Z1167⟩,⟨(R (R u103 Z2028 103) u111 111),(R Z5523 u102 102),(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,⟨Z2817,(R (R Z6823 u24 24) u88 88),Z2817,Z2817⟩⟩,⟨⟨Z300,(R Z4002 u72 72),Z300,Z300⟩,⟨(R Z1383 u28 28),(R Z4814 u72 72),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2229,(R Z5675 u102 102),Z2229,Z2229⟩,⟨(R u60 Z3000 60),Z7010,(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4276,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1532 93),(R Z5093 u102 102),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u80 Z2481 80),(R Z6004 u44 44),(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3304,(R Z7397 u64 64),Z3304,Z3304⟩⟩,⟨⟨Z983,Z4467,Z983,Z983⟩,⟨Z1828,Z5358,Z1828,Z1828⟩,⟨(R u60 Z2639 60),(R Z6544 u44 44),(R u60 Z2639 60),(R u60 Z2639 60)⟩,⟨Z3530,(R (R (R Z7668 u24 24) u44 44) u88 88),Z3530,Z3530⟩⟩⟩,⟨⟨⟨Z139,Z3826,(R (R Z7826 u44 44) u64 64),Z139⟩,⟨Z1254,Z4701,Z1254,Z1254⟩,⟨(R u103 Z2061 103),(R Z5555 u102 102),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2841,Z6853,Z2841,Z2841⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z4030 u72 72),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1406,(R Z4837 u72 72),Z1406,Z1406⟩,⟨(R u45 Z2299 45),(R (R Z5720 u96 96) u102 102),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3045,(R (R (R Z7117 u24 24) u64 64) u88 88),Z3045,Z3045⟩⟩,⟨⟨(R u80 (R u79 Z807 79) 80),(R Z4326 u96 96),(R u80 (R u79 Z807 79) 80),(R u80 (R u79 Z807 79) 80)⟩,⟨(R u93 (R u79 Z1593 79) 93),Z5125,(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u113 Z2518 113),Z6084,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3328,(R (R Z7515 u28 28) u44 44),Z3328,Z3328⟩⟩,⟨⟨Z1025,(R Z4516 u96 96),Z1025,Z1025⟩,⟨Z1854,Z5403,Z1854,Z1854⟩,⟨(R Z2679 u124 124),Z6620,(R Z2679 u124 124),(R Z2679 u124 124)⟩,⟨Z3593,(R (R (R Z7687 u24 24) u64 64) u88 88),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3654,(R (R (R Z7717 u28 28) u44 44) u64 64),(R u65 Z30 65)⟩,⟨(R u93 Z1083 93),(R Z4549 u96 96),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5453,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2753,Z6723,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z227 65),Z3873,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1330 u28 28),(R Z4758 u72 72),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u106 Z2174 106),(R Z5606 u96 96),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R Z2890 u88 88),Z6899,(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨(R u106 Z492 106),Z4142,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u29 Z1475 29),(R Z4866 u72 72),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2332 45),Z5775,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3158,Z7257,Z3158,Z3158⟩⟩,⟨⟨Z922,Z4384,Z922,Z922⟩,⟨(R Z1734 u42 42),Z5156,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2556 113),(R (R (R Z6449 u24 24) u28 28) u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3412,(R (R (R Z7633 u24 24) u28 28) u88 88),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3722,(R Z7749 u44 44),(R u65 Z64 65)⟩,⟨Z1140,(R Z4598 u102 102),Z1140,Z1140⟩,⟨(R u103 Z2006 103),Z5495,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z2787,(R Z6795 u28 28),Z2787,Z2787⟩⟩,⟨⟨Z263,(R Z3979 u72 72),Z263,Z263⟩,⟨Z1354,(R Z4798 u72 72),Z1354,Z1354⟩,⟨Z2207,(R Z5657 u96 96),Z2207,Z2207⟩,⟨(R u60 Z2959 60),(R (R Z6980 u24 24) u88 88),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z554,Z4172,Z554,Z554⟩,⟨Z1500,(R Z4903 u72 72),Z1500,Z1500⟩,⟨(R (R Z2457 u16 16) u44 44),Z5853,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨(R Z3235 u64 64),(R Z7344 u28 28),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z958,(R Z4435 u102 102),Z958,Z958⟩,⟨Z1799,(R Z5318 u102 102),Z1799,Z1799⟩,⟨(R u113 Z2603 113),(R Z6496 u28 28),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3493,(R (R Z7652 u24 24) u88 88),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3771,(R Z7797 u44 44),(R u1 Z102 1)⟩,⟨(R Z1172 u24 24),(R Z4619 u102 102),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2042,(R (R Z5533 u96 96) u102 102),Z2042,Z2042⟩,⟨(R u103 Z2821 103),(R Z6831 u28 28),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R Z323 u39 39),(R (R Z4007 u72 72) u96 96),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1389,(R Z4820 u72 72),Z1389,Z1389⟩,⟨(R Z2236 u111 111),Z5693,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u60 Z3006 60),(R Z7016 u44 44),(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨(R Z694 u16 16),Z4292,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1536 93),Z5100,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2506 113),Z6024,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3314 u96 96),(R Z7500 u64 64),(R Z3314 u96 96),(R Z3314 u96 96)⟩⟩,⟨⟨Z988,(R Z4472 u96 96),Z988,Z988⟩,⟨Z1837,(R Z5368 u96 96),Z1837,Z1837⟩,⟨(R u60 Z2648 60),Z6564,(R u60 Z2648 60),(R u60 Z2648 60)⟩,⟨Z3540,(R (R (R (R Z7672 u24 24) u44 44) u64 64) u88 88),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3831,(R Z7842 u64 64),(R u12 Z158 12)⟩,⟨(R u29 Z1266 29),Z4705,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R (R Z2082 u72 72) u102 102),Z5573,(R (R Z2082 u72 72) u102 102),(R (R Z2082 u72 72) u102 102)⟩,⟨(R (R Z2864 u24 24) u64 64),Z6857,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R Z4035 u72 72),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1410,(R Z4843 u72 72),Z1410,Z1410⟩,⟨(R u45 Z2303 45),(R Z5738 u96 96),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R Z3049 u124 124),(R Z7145 u44 44),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4335 u102 102),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R (R Z1628 u24 24) u28 28) u64 64),(R Z5129 u102 102),(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R (R Z1628 u24 24) u28 28) u64 64)⟩,⟨(R u49 Z2523 49),(R (R Z6188 u24 24) u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3337,(R (R Z7551 u44 44) u64 64),Z3337,Z3337⟩⟩,⟨⟨Z1035,(R (R Z4520 u96 96) u102 102),Z1035,Z1035⟩,⟨Z1858,Z5411,Z1858,Z1858⟩,⟨(R u113 Z2708 113),(R Z6644 u44 44),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3615,(R Z7691 u28 28),Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3620,(R Z7699 u28 28),(R u65 Z19 65)⟩,⟨(R Z1040 u88 88),(R Z4534 u96 96),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1863,(R Z5432 u96 96),Z1863,Z1863⟩,⟨(R u113 Z2726 113),Z6664,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z177,Z3847,Z177,Z177⟩,⟨(R u93 Z1292 93),Z4715,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 (R u106 Z2115 106) 109),Z5586,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z2869,(R Z6864 u44 44),Z2869,Z2869⟩⟩,⟨⟨(R u65 Z440 65),(R Z4046 u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R (R Z1462 u76 76) u96 96) u124 124),(R (R Z4849 u72 72) u96 96),(R (R (R Z1462 u76 76) u96 96) u124 124),(R (R (R Z1462 u76 76) u96 96) u124 124)⟩,⟨(R u45 Z2308 45),(R Z5745 u96 96),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R (R u60 (R (R Z3075 u28 28) u44 44) 60) u64 64),(R (R (R Z7227 u24 24) u28 28) u88 88),(R (R u60 (R (R Z3075 u28 28) u44 44) 60) u64 64),(R (R u60 (R (R Z3075 u28 28) u44 44) 60) u64 64)⟩⟩,⟨⟨Z883,Z4351,Z883,Z883⟩,⟨Z1659,(R (R Z5139 u96 96) u102 102),Z1659,Z1659⟩,⟨(R u49 Z2529 49),Z6272,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3357,(R (R Z7572 u24 24) u88 88),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3674,(R (R Z7729 u28 28) u64 64),(R u1 Z37 1)⟩,⟨Z1113,(R Z4556 u102 102),Z1113,Z1113⟩,⟨Z1936,(R Z5460 u96 96),Z1936,Z1936⟩,⟨Z2769,(R Z6737 u28 28),Z2769,Z2769⟩⟩,⟨⟨Z247,Z3878,Z247,Z247⟩,⟨Z1341,(R Z4766 u72 72),Z1341,Z1341⟩,⟨(R u106 Z2179 106),(R Z5620 u102 102),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z2916,(R Z6910 u44 44),Z2916,Z2916⟩⟩,⟨⟨(R u106 Z505 106),Z4150,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u93 Z1484 93),(R (R Z4874 u72 72) u102 102),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 (R u106 Z2356 106) 109),Z5784,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨Z3195,Z7267,Z3195,Z3195⟩⟩,⟨⟨Z927,Z4401,Z927,Z927⟩,⟨(R u106 Z1753 106),(R Z5164 u102 102),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u49 Z2576 49),(R (R Z6464 u24 24) u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3433,(R (R (R Z7638 u24 24) u28 28) u88 88),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3756,(R Z7769 u44 44),(R u65 Z69 65)⟩,⟨(R Z1145 u88 88),(R Z4603 u102 102),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u103 Z2015 103),Z5508,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2796,(R Z6811 u44 44),Z2796,Z2796⟩⟩,⟨⟨Z281,(R Z3992 u72 72),Z281,Z281⟩,⟨Z1359,(R (R Z4804 u72 72) u102 102),Z1359,Z1359⟩,⟨(R Z2213 u44 44),(R Z5663 u102 102),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u106 Z2982 106),(R Z6990 u28 28),(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨(R u12 Z567 12),Z4184,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1505 29),Z5084,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2473,Z5865,Z2473,Z2473⟩,⟨Z3259,Z7364,Z3259,Z3259⟩⟩,⟨⟨Z968,Z4450,Z968,Z968⟩,⟨Z1815,Z5335,Z1815,Z1815⟩,⟨(R u113 Z2614 113),(R Z6516 u28 28),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3501,(R (R Z7661 u24 24) u88 88),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3799,(R (R Z7802 u44 44) u64 64),(R u65 Z118 65)⟩,⟨Z1193,Z4680,Z1193,Z1193⟩,⟨Z2047,(R Z5541 u96 96),Z2047,Z2047⟩,⟨(R u103 Z2829 103),Z6840,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4014 u72 72) u102 102),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1395,(R (R Z4827 u72 72) u96 96),Z1395,Z1395⟩,⟨(R u106 Z2269 106),(R (R Z5708 u96 96) u102 102),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3018,(R Z7030 u64 64),Z3018,Z3018⟩⟩,⟨⟨(R u80 Z711 80),Z4312,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u29 Z1557 29),Z5114,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2511 113),(R (R Z6056 u24 24) u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3319,(R (R (R Z7505 u24 24) u44 44) u88 88),Z3319,Z3319⟩⟩,⟨⟨Z1005,Z4495,Z1005,Z1005⟩,⟨Z1847,Z5377,Z1847,Z1847⟩,⟨Z2666,Z6588,Z2666,Z2666⟩,⟨Z3574,(R (R Z7679 u24 24) u88 88),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3639,(R Z7710 u28 28),(R u65 Z23 65)⟩,⟨(R u29 Z1050 29),(R Z4538 u96 96),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1867,Z5441,Z1867,Z1867⟩,⟨Z2737,(R Z6688 u64 64),Z2737,Z2737⟩⟩,⟨⟨(R Z191 u76 76),Z3859,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1315,Z4731,Z1315,Z1315⟩,⟨(R u109 Z2128 109),Z5593,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2877,Z6871,Z2877,Z2877⟩⟩,⟨⟨Z459,Z4130,Z459,Z459⟩,⟨(R u29 Z1468 29),(R (R Z4855 u72 72) u96 96),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2316 109),(R Z5752 u96 96),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R (R Z7231 u24 24) u44 44) u88 88),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z904,Z4356,Z904,Z904⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5146 u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2549 113),(R Z6424 u44 44),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3384,(R Z7582 u28 28),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3689,(R Z7734 u44 44),(R u1 Z41 1)⟩,⟨(R Z1118 u24 24),Z4572,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1945,Z5468,Z1945,Z1945⟩,⟨Z2778,Z6756,Z2778,Z2778⟩⟩,⟨⟨Z255,Z3882,Z255,Z255⟩,⟨Z1345,(R Z4786 u72 72),Z1345,Z1345⟩,⟨(R u106 Z2184 106),Z5638,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u113 Z2933 113),(R Z6960 u28 28),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u12 Z516 12),(R Z4155 u102 102),(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u93 Z1489 93),(R Z4892 u72 72),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 (R u106 Z2362 106) 109),(R Z5806 u102 102),(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,⟨Z3207,(R Z7282 u64 64),Z3207,Z3207⟩⟩,⟨⟨Z932,Z4414,Z932,Z932⟩,⟨Z1765,Z5182,Z1765,Z1765⟩,⟨(R u49 Z2586 49),(R (R Z6480 u24 24) u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3452,(R (R (R (R Z7642 u24 24) u28 28) u64 64) u88 88),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z88,Z3761,(R Z7775 u64 64),Z88⟩,⟨Z1160,(R Z4608 u102 102),Z1160,Z1160⟩,⟨(R (R u103 Z2024 103) u111 111),Z5516,(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,⟨(R Z2813 u39 39),(R (R Z6820 u24 24) u88 88),(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R Z3998 u72 72),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1380,(R Z4811 u72 72),Z1380,Z1380⟩,⟨Z2223,Z5670,Z2223,Z2223⟩,⟨(R u106 Z2992 106),Z7001,(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),Z4258,(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44)⟩,⟨(R u29 Z1509 29),Z5090,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2478,Z5992,Z2478,Z2478⟩,⟨Z3292,(R Z7381 u44 44),Z3292,Z3292⟩⟩,⟨⟨Z979,Z4462,Z979,Z979⟩,⟨Z1822,Z5347,Z1822,Z1822⟩,⟨Z2626,(R (R Z6532 u28 28) u64 64),Z2626,Z2626⟩,⟨Z3512,(R (R Z7665 u24 24) u88 88),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3821,(R Z7818 u44 44),(R u65 Z128 65)⟩,⟨(R Z1198 u88 88),Z4692,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z2051 u39 39),Z5550,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R u103 Z2833 103),Z6848,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z357,(R Z4026 u72 72),Z357,Z357⟩,⟨Z1402,(R Z4833 u72 72),Z1402,Z1402⟩,⟨(R (R Z2293 u76 76) u124 124),(R Z5715 u96 96),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨Z3042,(R (R Z7110 u24 24) u88 88),Z3042,Z3042⟩⟩,⟨⟨(R u80 (R u79 Z756 79) 80),Z4322,(R u80 (R u79 Z756 79) 80),(R u80 (R u79 Z756 79) 80)⟩,⟨(R u93 Z1590 93),Z5121,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2515 113),Z6064,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3325,(R (R Z7509 u24 24) u88 88),Z3325,Z3325⟩⟩,⟨⟨Z1019,Z4510,Z1019,Z1019⟩,⟨Z1851,(R Z5386 u102 102),Z1851,Z1851⟩,⟨(R Z2675 u124 124),(R Z6604 u44 44),(R Z2675 u124 124),(R Z2675 u124 124)⟩,⟨Z3579,(R (R Z7683 u24 24) u88 88),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3645,(R (R Z7714 u28 28) u44 44),(R u65 Z27 65)⟩,⟨(R u93 Z1076 93),(R Z4546 u96 96),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1871,(R Z5445 u102 102),Z1871,Z1871⟩,⟨Z2748,(R Z6712 u64 64),Z2748,Z2748⟩⟩,⟨⟨Z218,Z3864,Z218,Z218⟩,⟨Z1327,(R Z4754 u72 72),Z1327,Z1327⟩,⟨(R u106 Z2170 106),(R Z5602 u96 96),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z2887,(R (R Z6889 u24 24) u88 88),Z2887,Z2887⟩⟩,⟨⟨(R u12 Z471 12),Z4135,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u29 Z1472 29),(R Z4862 u72 72),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u111 111),(R Z5759 u102 102),(R (R u109 (R Z2328 u77 77) 109) u111 111),(R (R u109 (R Z2328 u77 77) 109) u111 111)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7240 u28 28),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z908,Z4374,Z908,Z908⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5152,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2553 113),Z6440,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3397,(R Z7612 u44 44),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3716,Z7742,(R u1 Z45 1)⟩,⟨Z1128,Z4583,Z1128,Z1128⟩,⟨Z1949,(R Z5479 u102 102),Z1949,Z1949⟩,⟨(R Z2784 u102 102),Z6773,(R Z2784 u102 102),(R Z2784 u102 102)⟩⟩,⟨⟨Z259,Z3886,Z259,Z259⟩,⟨Z1349,(R Z4793 u72 72),Z1349,Z1349⟩,⟨(R u106 Z2188 106),Z5652,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u60 Z2947 60),(R (R (R Z6975 u24 24) u44 44) u88 88),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R Z538 u15 15),Z4167,(R Z538 u15 15),(R Z538 u15 15)⟩,⟨(R u93 Z1495 93),(R Z4897 u72 72),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2394 45),(R Z5812 u102 102),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R Z3232 u64 64),(R (R Z7341 u24 24) u88 88),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z941,(R Z4427 u96 96),Z941,Z941⟩,⟨(R u103 Z1796 103),Z5189,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2590 49),(R (R (R Z6489 u24 24) u64 64) u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3458,(R (R Z7646 u24 24) u88 88),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3765,Z7784,(R u1 Z99 1)⟩,⟨(R Z1169 u24 24),(R Z4616 u102 102),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R (R u103 Z2029 103) u111 111),Z5527,(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨Z2818,(R (R (R Z6828 u24 24) u64 64) u88 88),Z2818,Z2818⟩⟩,⟨⟨Z303,(R Z4003 u72 72),Z303,Z303⟩,⟨(R Z1384 u28 28),(R (R Z4815 u72 72) u96 96),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2230,(R Z5676 u102 102),Z2230,Z2230⟩,⟨(R u60 Z3002 60),Z7011,(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨Z671,(R Z4277 u102 102),Z671,Z671⟩,⟨(R u93 Z1533 93),Z5096,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R Z2482 u111 111),Z6008,(R Z2482 u111 111),(R Z2482 u111 111)⟩,⟨(R Z3311 u124 124),(R (R Z7489 u24 24) u88 88),(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩,⟨⟨Z984,(R Z4469 u96 96),Z984,Z984⟩,⟨Z1830,Z5362,Z1830,Z1830⟩,⟨(R u60 Z2645 60),Z6548,(R u60 Z2645 60),(R u60 Z2645 60)⟩,⟨Z3531,(R (R (R Z7669 u24 24) u44 44) u88 88),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z141,Z3827,(R (R Z7829 u44 44) u64 64),Z141⟩,⟨(R u29 Z1255 29),Z4702,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2062 103),(R Z5557 u102 102),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2843,Z6854,Z2843,Z2843⟩⟩,⟨⟨(R Z375 u16 16),(R Z4031 u72 72),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1407,(R (R Z4838 u72 72) u96 96),Z1407,Z1407⟩,⟨(R u45 Z2300 45),(R (R Z5721 u96 96) u102 102),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z3046 u124 124),(R Z7120 u28 28),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R (R u80 (R (R Z829 u72 72) u76 76) 80) u96 96),(R Z4327 u96 96),(R (R u80 (R (R Z829 u72 72) u76 76) 80) u96 96),(R (R u80 (R (R Z829 u72 72) u76 76) 80) u96 96)⟩,⟨(R u93 Z1594 93),Z5126,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2519 113),(R (R Z6124 u24 24) u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3331,(R Z7516 u28 28),Z3331,Z3331⟩⟩,⟨⟨Z1029,(R (R Z4517 u96 96) u102 102),Z1029,Z1029⟩,⟨Z1855,Z5407,Z1855,Z1855⟩,⟨(R Z2680 u124 124),Z6624,(R Z2680 u124 124),(R Z2680 u124 124)⟩,⟨Z3594,(R Z7688 u28 28),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3656,(R Z7720 u28 28),(R u65 Z31 65)⟩,⟨(R u93 Z1088 93),(R Z4550 u96 96),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u109 Z1917 109),(R Z5454 u96 96),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2754,(R Z6724 u44 44),Z2754,Z2754⟩⟩,⟨⟨(R u65 Z232 65),Z3874,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1333 u28 28),(R (R Z4759 u72 72) u102 102),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u106 Z2175 106),(R Z5607 u96 96),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R Z2891 u88 88),(R (R Z6905 u24 24) u88 88),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨(R u106 Z495 106),Z4143,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u29 Z1476 29),(R Z4867 u72 72),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2333 45),Z5778,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3179 u64 64),Z7259,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z923,(R Z4386 u102 102),Z923,Z923⟩,⟨Z1735,(R Z5159 u102 102),Z1735,Z1735⟩,⟨(R u113 Z2557 113),(R (R (R Z6451 u24 24) u28 28) u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3417,(R (R (R Z7634 u24 24) u28 28) u88 88),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3724,(R Z7751 u44 44),(R u65 Z65 65)⟩,⟨Z1141,(R Z4599 u102 102),Z1141,Z1141⟩,⟨(R u103 Z2007 103),Z5498,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2789,(R Z6799 u44 44),Z2789,Z2789⟩⟩,⟨⟨Z264,(R Z3980 u72 72),Z264,Z264⟩,⟨Z1355,(R Z4800 u72 72),Z1355,Z1355⟩,⟨Z2209,(R Z5658 u96 96),Z2209,Z2209⟩,⟨(R u60 Z2961 60),(R (R (R Z6981 u24 24) u64 64) u88 88),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R u79 Z555 79),Z4174,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u29 Z1501 29),Z5073,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z5855,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨Z3237,(R Z7345 u28 28),Z3237,Z3237⟩⟩,⟨⟨Z959,(R Z4436 u102 102),Z959,Z959⟩,⟨Z1800,Z5322,Z1800,Z1800⟩,⟨(R u113 Z2604 113),(R Z6500 u28 28),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3495,(R (R (R Z7653 u24 24) u44 44) u88 88),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3773,(R Z7798 u44 44),(R u1 Z104 1)⟩,⟨(R Z1173 u24 24),(R Z4620 u102 102),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2043,(R Z5536 u96 96),Z2043,Z2043⟩,⟨Z2822,(R (R Z6832 u28 28) u44 44),Z2822,Z2822⟩⟩,⟨⟨(R (R Z326 u15 15) u39 39),(R (R Z4008 u72 72) u96 96),(R (R Z326 u15 15) u39 39),(R (R Z326 u15 15) u39 39)⟩,⟨Z1390,(R Z4821 u72 72),Z1390,Z1390⟩,⟨(R Z2237 u111 111),Z5698,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u60 Z3007 60),(R Z7017 u44 44),(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨(R Z695 u16 16),Z4294,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R Z1552 u96 96),Z5101,(R Z1552 u96 96),(R Z1552 u96 96)⟩,⟨(R u113 Z2507 113),(R Z6028 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R (R Z3315 u96 96) u124 124),(R (R (R Z7501 u24 24) u28 28) u88 88),(R (R Z3315 u96 96) u124 124),(R (R Z3315 u96 96) u124 124)⟩⟩,⟨⟨Z989,(R Z4478 u102 102),Z989,Z989⟩,⟨(R Z1840 u44 44),(R Z5369 u96 96),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨Z2651,(R Z6568 u64 64),Z2651,Z2651⟩,⟨Z3563,(R (R Z7673 u24 24) u88 88),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3832,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u29 Z1267 29),Z4706,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2083,Z5576,Z2083,Z2083⟩,⟨(R (R Z2865 u24 24) u64 64),Z6860,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4036 u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1411,(R Z4844 u72 72),Z1411,Z1411⟩,⟨(R u45 Z2304 45),(R Z5739 u96 96),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R Z3050 u124 124),Z7150,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4336 u102 102),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5132,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2524 49),Z6200,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3339,(R Z7556 u64 64),Z3339,Z3339⟩⟩,⟨⟨(R Z1036 u88 88),(R Z4530 u96 96),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1859,(R Z5420 u96 96),Z1859,Z1859⟩,⟨(R u113 Z2713 113),(R Z6648 u44 44),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3616,(R Z7695 u28 28),Z3616,Z3616⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40583 ok40583)
