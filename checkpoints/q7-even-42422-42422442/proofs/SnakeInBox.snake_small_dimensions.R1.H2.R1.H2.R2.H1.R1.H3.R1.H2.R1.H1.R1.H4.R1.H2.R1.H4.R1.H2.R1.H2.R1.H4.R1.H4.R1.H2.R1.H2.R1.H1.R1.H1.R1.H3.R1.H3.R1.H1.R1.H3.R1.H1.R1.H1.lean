import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s24313 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9298077833243826683932) (lf 57349) (lf 57349)) (node (lf 3825524745) (lf 882795697320525860) (lf 3825524745) (lf 3825524745)) (node (lf 1044949476249747652) (lf 6789149499130388987926) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 16040935654)) (node (node (lf 109961364447364) (lf 7527136368864564609070) (lf 109961364447364) (lf 109961364447364)) (node (lf 134702322573477) (lf 1130534362313244752) (lf 134702322573477) (lf 134702322573477)) (node (lf 64327403610181) (lf 13959364688) (lf 64327403610181) (lf 64327403610181)) (lf 17249042656)) (node (node (lf 46732801187861) (lf 738675560167014408) (lf 46732801187861) (lf 46732801187861)) (node (lf 105565532881048) (lf 8560027915313891016712) (lf 105565532881048) (lf 105565532881048)) (node (lf 2056403) (lf 891813887195267128) (lf 2056403) (lf 2056403)) (lf 3391821)) (node (node (lf 48929945329673) (lf 10403086356) (lf 48929945329673) (lf 48929945329673)) (node (lf 17248559295) (lf 1107962482066653196) (lf 17248559295) (lf 17248559295)) (lf 15638241445) (lf 7084252369413516525592))) (node (node (node (lf 4630618117) (lf 9297933719155262193694) (lf 4630618117) (lf 4630618117)) (node (lf 11068532865973856059404) (lf 1130531060959739942) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 100344827939109294114947084) (lf 8707908120375079010326) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 68727329169461)) (node (node (lf 95118293049483) (lf 138550545711156) (lf 95118293049483) (lf 95118293049483)) (node (lf 1499191) (lf 140754334580840) (lf 1499191) (lf 1499191)) (node (lf 1098999269653250196) (lf 17181769832) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3514795)) (node (node (lf 117110136316053) (lf 1071941932593037320) (lf 117110136316053) (lf 117110136316053)) (node (lf 2056371) (lf 1153022668803866632) (lf 2056371) (lf 2056371)) (node (lf 15101305037) (lf 9002902928456405270596) (lf 15101305037) (lf 15101305037)) (lf 3391835)) (node (node (lf 101165338624136) (lf 1130537656821645332) (lf 101165338624136) (lf 101165338624136)) (node (lf 125908377247941) (lf 6125057700878335901710) (lf 125908377247941) (lf 125908377247941)) (lf 6912794663) (lf 98966247473176))) (node (node (node (lf 2617319431) (lf 7896161313535881281566) (lf 2617319431) (lf 2617319431)) (node (lf 16040452267) (lf 1130537659237564472) (lf 16040452267) (lf 16040452267)) (node (lf 8707854109071898132620) (lf 108862791794726) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1103514964915290292)) (node (node (lf 385039) (lf 138551351017536) (lf 385039) (lf 385039)) (node (lf 100617327796375) (lf 6124958618387998687240) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804116066455) (lf 8707691955289546227748) (lf 135804116066455) (lf 135804116066455)) (lf 3359007)) (node (node (lf 47832447049751) (lf 882790748511567884) (lf 47832447049751) (lf 47832447049751)) (node (lf 12953559197) (lf 1044909887320686600) (lf 12953559197) (lf 12953559197)) (node (lf 193520556802128) (lf 1044943972181147718) (lf 193520556802128) (lf 193520556802128)) (lf 3309929)) (node (node (lf 1288046537603203086) (lf 1130537656955863062) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 126458200121478) (lf 1107963581578280974) (lf 126458200121478) (lf 126458200121478)) (lf 15638249700) (lf 116558433779736))) (node (node (node (lf 13355901063) (lf 7084369473998944649260) (lf 13355901063) (lf 13355901063)) (node (lf 3691421747) (lf 1130517868967493702) (lf 3691421747) (lf 3691421747)) (node (lf 794705) (lf 114362363281476) (lf 794705) (lf 794705)) (lf 2056435)) (node (node (lf 149538950201356) (lf 1736788) (lf 149538950201356) (lf 149538950201356)) (node (lf 4362543159) (lf 8707538817509052563464) (lf 4362543159) (lf 4362543159)) (node (lf 12691760790363645214744) (lf 7674674288259443916838) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3375425)) (node (node (lf 118209782210711) (lf 828747553117241358) (lf 118209782210711) (lf 118209782210711)) (node (lf 516143) (lf 8707538819708075819020) (lf 516143) (lf 516143)) (node (lf 1925351) (lf 8781713156148537688168) (lf 1925351) (lf 1925351)) (lf 3219847)) (node (node (lf 125356406571173) (lf 16846028880) (lf 125356406571173) (lf 125356406571173)) (node (lf 48933166948361) (lf 1153049057888632852) (lf 48933166948361) (lf 48933166948361)) (lf 110016824868412175078228012) (lf 9297933718055750565916)))) (node (node (node (node (lf 1106053) (lf 117658213859356) (lf 1106053) (lf 1106053)) (node (lf 7046897701) (lf 1071946881670430756) (lf 7046897701) (lf 7046897701)) (node (lf 1044949476249731208) (lf 828744800714293270) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 131407344877742)) (node (node (lf 9597722763) (lf 116559910174766) (lf 9597722763) (lf 9597722763)) (node (lf 101716973625493) (lf 138004279394392) (lf 101716973625493) (lf 101716973625493)) (node (lf 102762089264516544363790356) (lf 135253889826896) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 17248813248)) (node (node (lf 83418980840616371656237060) (lf 1130504670667014152) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 11584834534455200006170) (lf 6789149491433807593480) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 9224371956932425629850) (lf 936849883469054008) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3539279)) (node (node (lf 10330573028832560988180) (lf 747682760227078164) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1153027620231151800) (lf 82472901722126) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 16443547845) (lf 9297861658262689251352))) (node (node (node (lf 9463472261) (lf 7527082316872943042590) (lf 9463472261) (lf 9463472261)) (node (lf 11611185293) (lf 1130537658029604902) (lf 11611185293) (lf 11611185293)) (node (lf 130305886871749) (lf 101166076067876) (lf 130305886871749) (lf 130305886871749)) (lf 13724904574675183108148)) (node (node (lf 112710479093893) (lf 7822338321638029361206) (lf 112710479093893) (lf 112710479093893)) (node (lf 30239992635415) (lf 1108016360619688046) (lf 30239992635415) (lf 30239992635415)) (node (lf 48934106488855) (lf 135256305746036) (lf 48934106488855) (lf 48934106488855)) (lf 3457297)) (node (node (lf 117110136283269) (lf 1107970729612066824) (lf 117110136283269) (lf 117110136283269)) (node (lf 9224227824150015983770) (lf 8560172030501967134728) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16980353237) (lf 1153035866970128452) (lf 16980353237) (lf 16980353237)) (lf 3408225)) (node (node (lf 1302683) (lf 16845553686) (lf 1302683) (lf 1302683)) (node (lf 1026932878649892996) (lf 8781397854696597929998) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 15638257831) (lf 7822284261949826400280))) (node (node (node (lf 4764852231) (lf 117658348077086) (lf 4764852231) (lf 4764852231)) (node (lf 12819226767) (lf 1130512371275055172) (lf 12819226767) (lf 12819226767)) (node (lf 7449747527) (lf 135251071254566) (lf 7449747527) (lf 7449747527)) (lf 7986896983)) (node (node (lf 783713206178758790) (lf 117661166649416) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 135802505322663) (lf 8781289765007005958152) (lf 135802505322663) (lf 135802505322663)) (node (lf 1108003719927611542) (lf 7305793448880598712356) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3490079)) (node (node (lf 118207768879251) (lf 85221547114508) (lf 118207768879251) (lf 118207768879251)) (node (lf 16980091061) (lf 140746615881736) (lf 16980091061) (lf 16980091061)) (node (lf 1153045214564942032) (lf 9076843028238220197958) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3285391)) (node (node (lf 122606218043535) (lf 11006148635) (lf 122606218043535) (lf 122606218043535)) (node (lf 57729259987013) (lf 90169885884436) (lf 57729259987013) (lf 57729259987013)) (lf 15638233288) (lf 1245208))) (node (node (node (lf 4899020805) (lf 7822284272944942678060) (lf 4899020805) (lf 4899020805)) (node (lf 12282388627) (lf 1130531063107223622) (lf 12282388627) (lf 12282388627)) (node (lf 123709085556937) (lf 130855037943876) (lf 123709085556937) (lf 123709085556937)) (lf 1711436585126035516)) (node (node (lf 1543675923) (lf 138552827412566) (lf 1543675923) (lf 1543675923)) (node (lf 35737953542169) (lf 107761266884616) (lf 35737953542169) (lf 35737953542169)) (node (lf 761931) (lf 9002839861568947552294) (lf 761931) (lf 761931)) (lf 3522881)) (node (node (lf 7896026205551489900690) (lf 1130512367651176462) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 12953575583) (lf 114358605185036) (lf 12953575583) (lf 12953575583)) (lf 7315726437) (lf 3441021)) (node (node (lf 10847144912193109417990) (lf 16846225512) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 57729796874249) (lf 101165136543766) (lf 57729796874249) (lf 57729796874249)) (lf 139104127590605) (lf 9297969746852769595420)))) (node (node (node (node (lf 1204359) (lf 138548935098396) (lf 1204359) (lf 1204359)) (node (lf 11745468587) (lf 882796796832153638) (lf 11745468587) (lf 11745468587)) (node (lf 15772246155) (lf 882787996242837526) (lf 15772246155) (lf 15772246155)) (lf 16443662547)) (node (node (lf 13624270987) (lf 100067638165556) (lf 13624270987) (lf 13624270987)) (node (lf 134702859460757) (lf 138005084799064) (lf 134702859460757) (lf 134702859460757)) (node (lf 134705007206597) (lf 15972810840) (lf 134705007206597) (lf 134705007206597)) (lf 3195139)) (node (node (lf 99516339626131) (lf 1130512367248523272) (lf 99516339626131) (lf 99516339626131)) (node (lf 1548443) (lf 8707610875103090622472) (lf 1548443) (lf 1548443)) (node (lf 8389402717) (lf 1107986671322464312) (lf 8389402717) (lf 8389402717)) (lf 3424599)) (node (node (lf 101715094462613) (lf 1130511268542185492) (lf 101715094462613) (lf 101715094462613)) (node (lf 11953940561512800755716) (lf 90169483231246) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 1892455) (lf 7822194189957278826520))) (node (node (node (lf 10000375941) (lf 100066161770526) (lf 10000375941) (lf 10000375941)) (node (lf 15906218125) (lf 1130512370469748792) (lf 15906218125) (lf 15906218125)) (node (lf 114912724033677) (lf 11006574628) (lf 114912724033677) (lf 114912724033677)) (lf 134706483601589)) (node (node (lf 918820095354028164) (lf 1490998) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 101717107957911) (lf 6789032397843495747592) (lf 101717107957911) (lf 101717107957911)) (node (lf 12618104419557713788998) (lf 747687704002871332) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 3277077)) (node (node (lf 7822230218758660702340) (lf 1130481581190922252) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 8389140541) (lf 7674737322161552801800) (lf 8389140541) (lf 8389140541)) (node (lf 16980353181) (lf 8707908145663846449220) (lf 16980353181) (lf 16980353181)) (lf 3514795)) (node (node (lf 10478164998020038606868) (lf 1130511268676403222) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 5839069255) (lf 882783598196326414) (lf 5839069255) (lf 5839069255)) (lf 16577781959) (lf 7822320290746845429784))) (node (node (node (lf 9597689991) (lf 7822203208151649861676) (lf 9597689991) (lf 9597689991)) (node (lf 131403384971431) (lf 1044942876092203076) (lf 131403384971431) (lf 131403384971431)) (node (lf 7449698319) (lf 114361557975096) (lf 7449698319) (lf 7449698319)) (lf 135805189939383)) (node (node (lf 95668115988614) (lf 138551887888456) (lf 95668115988614) (lf 95668115988614)) (node (lf 9076653869361651925158) (lf 82472499068936) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 48934106603545) (lf 1044925280483475492) (lf 48934106603545) (lf 48934106603545)) (lf 3162407)) (node (node (lf 100615582834823) (lf 1098963530625744908) (lf 100615582834823) (lf 100615582834823)) (node (lf 1564735) (lf 1153051256106614792) (lf 1564735) (lf 1564735)) (node (lf 140752589652176) (lf 1062963868517204048) (lf 140752589652176) (lf 140752589652176)) (lf 3228021)) (node (node (lf 999903581552459918) (lf 16845684774) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 44535120453641) (lf 9932832788) (lf 44535120453641) (lf 44535120453641)) (lf 15906726091) (lf 6641539521041959993372))) (node (node (node (lf 4899151881) (lf 7896161321232462676012) (lf 4899151881) (lf 4899151881)) (node (lf 31339638464533) (lf 1130537660177088582) (lf 31339638464533) (lf 31339638464533)) (node (lf 5839167571) (lf 114362497499206) (lf 5839167571) (lf 5839167571)) (lf 9445872513900345000124)) (node (node (lf 12013723795) (lf 1130480481410842632) (lf 12013723795) (lf 12013723795)) (node (lf 101717107974297) (lf 127552476479496) (lf 101717107974297) (lf 101717107974297)) (node (lf 1810635) (lf 8560226090190170095654) (lf 1810635) (lf 1810635)) (lf 3227973)) (node (node (lf 1253401) (lf 1130533258372415502) (lf 1253401) (lf 1253401)) (node (lf 1581121) (lf 135249326424076) (lf 1581121) (lf 1581121)) (lf 7852630117) (lf 3359103)) (node (node (lf 100067236438150) (lf 16846274670) (lf 100067236438150) (lf 100067236438150)) (node (lf 110514274869385) (lf 127553416003606) (lf 110514274869385) (lf 110514274869385)) (lf 1135037413930598604) (lf 9297978754052024352796)))) (node (node (node (node (lf 872488965) (lf 7527046288075924013086) (lf 872488965) (lf 872488965)) (node (lf 15772016811) (lf 1130517866820010022) (lf 15772016811) (lf 15772016811)) (node (lf 59928820162629) (lf 8560181045397803286550) (lf 59928820162629) (lf 59928820162629)) (lf 16309182643)) (node (node (lf 3020136461) (lf 116560312827956) (lf 3020136461) (lf 3020136461)) (node (lf 9002857885867424759956) (lf 1130537662458789992) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 990909030104334484) (lf 129757942218856) (lf 990909030104334484) (lf 990909030104334484)) (lf 3326211)) (node (node (lf 99516339658901) (lf 137997836812296) (lf 99516339658901) (lf 99516339658901)) (node (lf 1564827) (lf 7674674271766769500168) (lf 1564827) (lf 1564827)) (node (lf 8389369933) (lf 9076870042139403075640) (lf 8389369933) (lf 8389369933)) (lf 3277145)) (node (node (lf 84122707067016) (lf 1044920335634071572) (lf 84122707067016) (lf 84122707067016)) (node (lf 125907840344261) (lf 127552879132686) (lf 125907840344261) (lf 125907840344261)) (lf 7047274535) (lf 7527055291976643887128))) (node (node (node (lf 13221666949) (lf 7822338308443889827870) (lf 13221666949) (lf 13221666949)) (node (lf 61026049777679) (lf 1130531062167699512) (lf 61026049777679) (lf 61026049777679)) (node (lf 130305886822541) (lf 135250937036836) (lf 130305886822541) (lf 130305886822541)) (lf 134705544077493)) (node (node (lf 1171471) (lf 116561118134336) (lf 1171471) (lf 1171471)) (node (lf 135802505339063) (lf 9076428662987640897544) (lf 135802505339063) (lf 135802505339063)) (node (lf 118211661586583) (lf 1153012775078117412) (lf 118211661586583) (lf 118211661586583)) (lf 3391773)) (node (node (lf 30238650343447) (lf 1130493675819008012) (lf 30238650343447) (lf 30238650343447)) (node (lf 8389107757) (lf 936823495189987336) (lf 8389107757) (lf 8389107757)) (node (lf 123160269340830) (lf 936857580050448454) (lf 123160269340830) (lf 123160269340830)) (lf 3228003)) (node (node (lf 990878240020267148) (lf 1130533258909286422) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 126458200129735) (lf 9076689875064563744782) (lf 126458200129735) (lf 126458200129735)) (lf 1908841) (lf 112160387203096))) (node (node (node (lf 10134610055) (lf 7822230229749414133804) (lf 10134610055) (lf 10134610055)) (node (lf 1425580) (lf 1130534361507938372) (lf 1425580) (lf 1425580)) (node (lf 1712209) (lf 130854232637496) (lf 1712209) (lf 1712209)) (lf 1112522164304265398)) (node (node (lf 5435940873) (lf 117661435084876) (lf 5435940873) (lf 5435940873)) (node (lf 9076653868811560468630) (lf 7305586267904576503816) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287332377) (lf 9003056033251550101540) (lf 53332287332377) (lf 53332287332377)) (lf 3522863)) (node (node (lf 118208171532435) (lf 698140415144149006) (lf 118208171532435) (lf 118208171532435)) (node (lf 532543) (lf 6789041407241773760524) (lf 532543) (lf 532543)) (node (lf 1594336947366314084) (lf 1108013059601662040) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 3252619)) (node (node (lf 10773348927599370608644) (lf 16845930564) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 48933703852101) (lf 17181081620) (lf 48933703852101) (lf 48933703852101)) (lf 68726792478797) (lf 86871887822876))) (node (node (node (lf 900803497552822404) (lf 138550008840236) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 93091568025198314593337364) (lf 114359611883600) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16309215443) (lf 130855172161606) (lf 16309215443) (lf 16309215443)) (lf 25636552766)) (node (node (lf 1220629) (lf 1130484879457419272) (lf 1220629) (lf 1220629)) (node (lf 105565532897460) (lf 17180983304) (lf 105565532897460) (lf 105565532897460)) (node (lf 1827019) (lf 9003056034351061729318) (lf 1827019) (lf 1827019)) (lf 3162439)) (node (node (lf 31337759301641) (lf 1130537656418992142) (lf 31337759301641) (lf 31337759301641)) (node (lf 175926223028284) (lf 891789697939456012) (lf 175926223028284) (lf 175926223028284)) (lf 6778560549) (lf 3473791)) (node (node (lf 1035927981531652230) (lf 2097403) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 128107132035269) (lf 17181098006) (lf 128107132035269) (lf 128107132035269)) (lf 9298226494919463764140) (lf 109961632350236))))) (node (node (node (node (node (lf 155653) (lf 116558702215196) (lf 155653) (lf 155653)) (node (lf 7046897703) (lf 891802896575283236) (lf 7046897703) (lf 7046897703)) (node (lf 936859236700815496) (lf 8560036930209727168534) (lf 936859236700815496) (lf 936859236700815496)) (lf 131407344877742)) (node (node (lf 1006739467) (lf 105564793733166) (lf 1006739467) (lf 1006739467)) (node (lf 134702322573461) (lf 1130537660848177232) (lf 134702322573461) (lf 134702322573461)) (node (lf 48933972254741) (lf 127557308317776) (lf 48933972254741) (lf 48933972254741)) (lf 17249042624)) (node (node (lf 83418980732527781374738436) (lf 747682759421771784) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 516157) (lf 8707601867903835865096) (lf 516157) (lf 516157)) (node (lf 1728667) (lf 8560181064089500958776) (lf 1728667) (lf 1728667)) (lf 3490125)) (node (node (lf 48932092846101) (lf 16845537300) (lf 48932092846101) (lf 48932092846101)) (node (lf 12953559225) (lf 8707908114877520871436) (lf 12953559225) (lf 12953559225)) (lf 16443613413) (lf 7526974227183351070744))) (node (node (node (lf 2483200005) (lf 7379481342685233922078) (lf 2483200005) (lf 2483200005)) (node (lf 11611234469) (lf 1130533259983028262) (lf 11611234469) (lf 11611234469)) (node (lf 114912724082885) (lf 9076843001849941131286) (lf 114912724082885) (lf 114912724082885)) (lf 13724936101522781798484)) (node (node (lf 112710479093899) (lf 105565330604086) (lf 112710479093899) (lf 112710479093899)) (node (lf 31339772698647) (lf 1130537662727225452) (lf 31339772698647) (lf 31339772698647)) (node (lf 1761367) (lf 135255768875116) (lf 1761367) (lf 1761367)) (lf 3547567)) (node (node (lf 99516339626117) (lf 1130534357481406472) (lf 99516339626117) (lf 99516339626117)) (node (lf 1400987) (lf 7305793433487435923464) (lf 1400987) (lf 1400987)) (node (lf 16980386013) (lf 9076689904751377694788) (lf 16980386013) (lf 16980386013)) (lf 3539291)) (node (node (lf 237595) (lf 1107970730417373204) (lf 237595) (lf 237595)) (node (lf 117111747289221) (lf 8560027918612425900046) (lf 117111747289221) (lf 117111747289221)) (lf 16040927463) (lf 7084369463003828371480))) (node (node (node (lf 4764803079) (lf 116558836432926) (lf 4764803079) (lf 4764803079)) (node (lf 12819226791) (lf 1130538758749208632) (lf 12819226791) (lf 12819226791)) (node (lf 8707854107422429315212) (lf 114360350015526) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 9298262528114529304756)) (node (node (lf 3154370575) (lf 7822338331533634011208) (lf 3154370575) (lf 3154370575)) (node (lf 135801968418983) (lf 6789041405042750504968) (lf 135801968418983) (lf 135801968418983)) (node (lf 1108007568553951430) (lf 8781478931584518651940) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3408159)) (node (node (lf 84023517546404981246148614) (lf 1130511268005314572) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 16980123837) (lf 1062924286098604040) (lf 16980123837) (lf 16980123837)) (node (lf 193520556769360) (lf 1107994367903858758) (lf 193520556769360) (lf 193520556769360)) (lf 3195245)) (node (node (lf 1288063580369010710) (lf 1107970730551590934) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 1646665) (lf 8707908115977032499214) (lf 1646665) (lf 1646665)) (lf 128108541542600) (lf 9298113859841822457880))) (node (node (node (lf 13356032135) (lf 7822239236948668891180) (lf 13356032135) (lf 13356032135)) (node (lf 12282405043) (lf 108862053744710) (lf 12282405043) (lf 12282405043)) (node (lf 5436448841) (lf 13154058308) (lf 5436448841) (lf 5436448841)) (lf 2056427)) (node (node (lf 149538950201352) (lf 138552693194836) (lf 149538950201352) (lf 149538950201352)) (node (lf 35737953558553) (lf 90169080578056) (lf 35737953558553) (lf 35737953558553)) (node (lf 12691792317210438467608) (lf 828753596807315494) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3408193)) (node (node (lf 118209782145159) (lf 882790748645785614) (lf 118209782145159) (lf 118209782145159)) (node (lf 516127) (lf 9076473701182937939980) (lf 516127) (lf 516127)) (node (lf 1990887) (lf 9076870068527682142312) (lf 1990887) (lf 1990887)) (lf 3375485)) (node (node (lf 125355869642884) (lf 1269848) (lf 125355869642884) (lf 125355869642884)) (node (lf 57729259970569) (lf 9076870022348193775636) (lf 57729259970569) (lf 57729259970569)) (lf 139104127639757) (lf 95667980976156)))) (node (node (node (node (lf 1138821) (lf 117658213859356) (lf 1138821) (lf 1138821)) (node (lf 7046733833) (lf 1130537657895387172) (lf 7046733833) (lf 7046733833)) (node (lf 630859) (lf 8560117995003019984918) (lf 630859) (lf 630859)) (lf 1990771)) (node (node (lf 11476770955) (lf 117659421818926) (lf 11476770955) (lf 11476770955)) (node (lf 134702591025317) (lf 138004547862616) (lf 134702591025317) (lf 134702591025317)) (node (lf 102762974726248130400632852) (lf 17181573200) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 141304157438144)) (node (node (lf 86321931657363) (lf 882790748243132424) (lf 86321931657363) (lf 86321931657363)) (node (lf 1564861) (lf 7674593206973476683784) (lf 1564861) (lf 1564861)) (node (lf 1810525) (lf 8560226100085774745656) (lf 1810525) (lf 1810525)) (lf 3391829)) (node (node (lf 10330573028832560988168) (lf 1130494775867523092) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1613893) (lf 7305586271203111387150) (lf 1613893) (lf 1613893)) (lf 16443547813) (lf 7895918115857467949080))) (node (node (node (lf 10000343173) (lf 98966650126366) (lf 10000343173) (lf 10000343173)) (node (lf 15906218149) (lf 1130538757541249062) (lf 15906218149) (lf 15906218149)) (node (lf 112713566560397) (lf 107763145932836) (lf 112713566560397) (lf 112713566560397)) (lf 13724936101521842143284)) (node (node (lf 112711552835717) (lf 112162400469046) (lf 112711552835717) (lf 112711552835717)) (node (lf 34638307581975) (lf 1130538762373087342) (lf 34638307581975) (lf 34638307581975)) (node (lf 65426915254295) (lf 17181868148) (lf 65426915254295) (lf 65426915254295)) (lf 3490065)) (node (node (lf 6641530511650192507012) (lf 1130538755527983112) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4362575925) (lf 8707745983091911983112) (lf 4362575925) (lf 4362575925)) (node (lf 14832803997) (lf 1044942872669519940) (lf 14832803997) (lf 14832803997)) (lf 3440993)) (node (node (lf 1269907) (lf 1130494776001740822) (lf 1269907) (lf 1269907)) (node (lf 1026937276696404100) (lf 7674674275065304383502) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 16577847527) (lf 7896071238244798824472))) (node (node (node (lf 2617434119) (lf 1294366) (lf 2617434119) (lf 2617434119)) (node (lf 16040583343) (lf 1130517868833275972) (lf 16040583343) (lf 16040583343)) (node (lf 5436399631) (lf 17181229094) (lf 5436399631) (lf 5436399631)) (lf 7986667575)) (node (node (lf 86871016292486) (lf 123158724870216) (lf 86871016292486) (lf 86871016292486)) (node (lf 135802505322647) (lf 81372987424776) (lf 135802505322647) (lf 135802505322647)) (node (lf 1108007568553853078) (lf 891802892078989348) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3522847)) (node (node (lf 87421443301511) (lf 1044920335097200652) (lf 87421443301511) (lf 87421443301511)) (node (lf 12684992669) (lf 8707908112678497615880) (lf 12684992669) (lf 12684992669)) (node (lf 123709958095056) (lf 1153049061244076102) (lf 123709958095056) (lf 123709958095056)) (lf 3482023)) (node (node (lf 855771350710796430) (lf 11007123492) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 40136939708425) (lf 101165002326036) (lf 40136939708425) (lf 40136939708425)) (lf 1925227) (lf 138548666662936))) (node (node (node (lf 204809) (lf 105564659515436) (lf 204809) (lf 204809)) (node (lf 16308953267) (lf 1130533262130511942) (lf 16308953267) (lf 16308953267)) (node (lf 14027423944) (lf 134153572876356) (lf 14027423944) (lf 14027423944)) (lf 141304224719085)) (node (node (lf 10134659219) (lf 1835104) (lf 10134659219) (lf 10134659219)) (node (lf 3825639449) (lf 108860778528776) (lf 3825639449) (lf 3825639449)) (node (lf 1558296054108602394) (lf 1153022670817132582) (lf 1558296054108602394) (lf 1558296054108602394)) (lf 3547567)) (node (node (lf 7896026202252887867526) (lf 85221681332238) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12819292335) (lf 9395961868) (lf 12819292335) (lf 12819292335)) (lf 7852597349) (lf 3473789)) (node (node (lf 100617059360903) (lf 15838961772) (lf 100617059360903) (lf 100617059360903)) (node (lf 57730333745161) (lf 108861718052886) (lf 57730333745161) (lf 57730333745161)) (lf 139104127590573) (lf 7084369465202851627036)))) (node (node (node (node (lf 1204363) (lf 6641602572536254922782) (lf 1204363) (lf 1204363)) (node (lf 11611234443) (lf 1130511269750145062) (lf 11611234443) (lf 11611234443)) (node (lf 128656552321162) (lf 9076680872263355498518) (lf 128656552321162) (lf 128656552321162)) (lf 16443662515)) (node (node (lf 13624500363) (lf 105565196386356) (lf 13624500363) (lf 13624500363)) (node (lf 134702322458773) (lf 138005219033176) (lf 134702322458773) (lf 134702322458773)) (node (lf 121510330671253) (lf 16375513176) (lf 121510330671253) (lf 121510330671253)) (lf 3219847)) (node (node (lf 117108525670547) (lf 936833943771676680) (lf 117108525670547) (lf 117108525670547)) (node (lf 2056381) (lf 9076545756577952743432) (lf 2056381) (lf 2056381)) (node (lf 6510321693) (lf 8707908139066776682552) (lf 6510321693) (lf 6510321693)) (lf 3490135)) (node (node (lf 101715094462601) (lf 1130512368053829652) (lf 101715094462601) (lf 101715094462601)) (node (lf 11953940565910847266820) (lf 108861181181966) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 7449944167) (lf 7895981166252251250712))) (node (node (node (lf 11074117765) (lf 7527136360068471586846) (lf 11074117765) (lf 11074117765)) (node (lf 130303739076749) (lf 1130517868027969592) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306155323533) (lf 127554355527716) (lf 130306155323533) (lf 130306155323533)) (lf 139104664461525)) (node (node (lf 918828891447050372) (lf 138550679928886) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 135802102669491) (lf 630578720528236552) (lf 135802102669491) (lf 135802102669491)) (node (lf 12617969311018801217558) (lf 8560036937906308562980) (lf 12617969311018801217558) (lf 12617969311018801217558)) (lf 3326231)) (node (node (lf 7822230220957683957892) (lf 698139315498287116) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4094074909) (lf 891787498916200456) (lf 4094074909) (lf 4094074909)) (node (lf 15101321431) (lf 9076843027138708570180) (lf 15101321431) (lf 15101321431)) (lf 3539297)) (node (node (lf 10478164998020038606860) (lf 891797948437413910) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12027736550504451858438) (lf 8560172033800502018062) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 16577781927) (lf 109961363914776))) (node (node (node (lf 10134560903) (lf 95669054717996) (lf 10134560903) (lf 10134560903)) (node (lf 131403384938639) (lf 1130531062973005892) (lf 131403384938639) (lf 131403384938639)) (node (lf 7449665551) (lf 12348751928) (lf 7449665551) (lf 7449665551)) (lf 135805928259798)) (node (node (lf 783713206178758790) (lf 7896161338824648720460) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 9076653869361651925142) (lf 6051207670890045292552) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332287348809) (lf 1062939679261392932) (lf 53332287348809) (lf 53332287348809)) (lf 3211559)) (node (node (lf 118207768879239) (lf 1130537656284774412) (lf 118207768879239) (lf 118207768879239)) (node (lf 4362592311) (lf 1153055654153191432) (lf 4362592311) (lf 4362592311)) (node (lf 942181) (lf 1107999865461997648) (lf 942181) (lf 942181)) (lf 3277173)) (node (node (lf 8191210140077751713934) (lf 12349300792) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 57730333745223) (lf 127553281785876) (lf 57730333745223) (lf 57730333745223)) (lf 15772246187) (lf 7084261378811794538524))) (node (node (node (lf 110511187370119) (lf 116559775957036) (lf 110511187370119) (lf 110511187370119)) (node (lf 64325255864357) (lf 1107994370387132486) (lf 64325255864357) (lf 64325255864357)) (node (lf 14430150867) (lf 13288276038) (lf 14430150867) (lf 14430150867)) (lf 9445872513899808129212)) (node (node (lf 14161207443) (lf 698136016694919176) (lf 14161207443) (lf 14161207443)) (node (lf 106115288719513) (lf 129751499767816) (lf 106115288719513) (lf 106115288719513)) (node (lf 2056413) (lf 1044926379995103270) (lf 2056413) (lf 2056413)) (lf 3260741)) (node (node (lf 13745439023113) (lf 1071941932995690510) (lf 13745439023113) (lf 13745439023113)) (node (lf 1441187619047702584) (lf 17181016076) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 7315693637) (lf 3383707)) (node (node (lf 126456052433063) (lf 16510050422) (lf 126456052433063) (lf 126456052433063)) (node (lf 128107132035271) (lf 130851950936086) (lf 128107132035271) (lf 128107132035271)) (lf 1135037413930598572) (lf 7822284264148849655836)))) (node (node (node (node (lf 1409359877) (lf 7895981169550786134046) (lf 1409359877) (lf 1409359877)) (node (lf 1053937981860438154) (lf 91269867700262) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 44535388872717) (lf 936831191771381782) (lf 44535388872717) (lf 44535388872717)) (lf 9224480056519836713138)) (node (node (lf 5167620109) (lf 117659824472116) (lf 5167620109) (lf 5167620109)) (node (lf 9002839869819446395028) (lf 1108013062084804712) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1098999269653364884) (lf 130857453863016) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3416479)) (node (node (lf 117108525703317) (lf 1044920334828765192) (lf 117108525703317) (lf 117108525703317)) (node (lf 2056383) (lf 8560117987306438590472) (lf 2056383) (lf 2056383)) (node (lf 6241755165) (lf 7674737355146901635140) (lf 6241755165) (lf 6241755165)) (lf 3293529)) (node (node (lf 101165338640532) (lf 1130531059751780372) (lf 101165338640532) (lf 101165338640532)) (node (lf 112713432342661) (lf 130851414065166) (lf 112713432342661) (lf 112713432342661)) (lf 7449927719) (lf 7895990173451506008088))) (node (node (node (lf 13221798021) (lf 112160789856286) (lf 13221798021) (lf 13221798021)) (node (lf 11142328850567594852366) (lf 1130533261190987832) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8707854109071898132676) (lf 17181212708) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1135041812513980628)) (node (node (lf 3154239499) (lf 9298113881832055013440) (lf 3154239499) (lf 3154239499)) (node (lf 101717107859607) (lf 1152998479547695112) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804116164759) (lf 7305739405685070168100) (lf 135804116164759) (lf 135804116164759)) (lf 3440925)) (node (node (lf 47830836387863) (lf 1130494775330652172) (lf 47830836387863) (lf 47830836387863)) (node (lf 8389107741) (lf 8560226073697495678984) (lf 8389107741) (lf 8389107741)) (node (lf 1843297) (lf 8560226107782356140102) (lf 1843297) (lf 1843297)) (lf 3178857)) (node (node (lf 990895282651873428) (lf 1071941933532561430) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 117661167575174) (lf 1044913185855569934) (lf 117661167575174) (lf 117661167575174)) (lf 7047258185) (lf 9298077831044803428376))) (node (node (node (lf 11208351879) (lf 7896017206044386557996) (lf 11208351879) (lf 11208351879)) (node (lf 12886327468) (lf 1130537660042870852) (lf 12886327468) (lf 12886327468)) (node (lf 6510223437) (lf 135252279214136) (lf 6510223437) (lf 6510223437)) (lf 135805122822326)) (node (node (lf 5435924489) (lf 1671244) (lf 5435924489) (lf 5435924489)) (node (lf 1515577) (lf 7674521149379438624776) (lf 1515577) (lf 1515577)) (node (lf 48933972287513) (lf 9076843009546522525732) (lf 48933972287513) (lf 48933972287513)) (lf 3424565)) (node (node (lf 118209782145171) (lf 1130485979371716622) (lf 118209782145171) (lf 118209782145171)) (node (lf 4228309023) (lf 81373255860236) (lf 4228309023) (lf 4228309023)) (node (lf 1892581) (lf 140753058463832) (lf 1892581) (lf 1892581)) (lf 3277175)) (node (node (lf 99517413499013) (lf 13288824902) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729796874309) (lf 7305658332095684329492) (lf 57729796874309) (lf 57729796874309)) (lf 68726792233005) (lf 9297870667660967264284))) (node (node (node (lf 109960357789828) (lf 98967723868206) (lf 109960357789828) (lf 109960357789828)) (node (lf 101716973740197) (lf 1044949473161969744) (lf 101716973740197) (lf 101716973740197)) (node (lf 14430134419) (lf 134153707094086) (lf 14430134419) (lf 14430134419)) (lf 25636487230)) (node (node (lf 29139004497941) (lf 698140414741495816) (lf 29139004497941) (lf 29139004497941)) (node (lf 864792845495992472) (lf 6125057697579801018376) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 2056415) (lf 9076843010646034153510) (lf 2056415) (lf 2056415)) (lf 3211591)) (node (node (lf 48929945346057) (lf 1107970730014720014) (lf 48929945346057) (lf 48929945346057)) (node (lf 175926223028280) (lf 8707754992490189996044) (lf 175926223028280) (lf 175926223028280)) (lf 15906709733) (lf 3506559)) (node (node (lf 3825524773) (lf 747687708499165220) (lf 3825524773) (lf 3825524773)) (node (lf 114912455598217) (lf 6125057705276382412822) (lf 114912455598217) (lf 114912455598217)) (lf 1135037413527748780) (lf 7822338307344378200092))))) (node (node (node (node (node (lf 155655) (lf 116558702215196) (lf 155655) (lf 155655)) (node (lf 7046750217) (lf 90170356072484) (lf 7046750217) (lf 7046750217)) (node (lf 1044945627757707400) (lf 7305739397988488773654) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 16040935598)) (node (node (lf 2885804043) (lf 7822338317239982850094) (lf 2885804043) (lf 2885804043)) (node (lf 103916265447589) (lf 1130538760359821392) (lf 103916265447589) (lf 103916265447589)) (node (lf 64327403610133) (lf 130855843250256) (lf 64327403610133) (lf 64327403610133)) (lf 141304157438144)) (node (node (lf 83418980840616371656237074) (lf 1130494775062216712) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 516139) (lf 9076536749378697986056) (lf 516139) (lf 516139)) (node (lf 2056395) (lf 9002902921859335503928) (lf 2056395) (lf 2056395)) (lf 3408207)) (node (node (lf 48932092846089) (lf 738675560972320788) (lf 48932092846089) (lf 48932092846089)) (node (lf 17248559293) (lf 9076842996352382992396) (lf 17248559293) (lf 17248559293)) (lf 15906676933) (lf 7895909108658213191704))) (node (node (node (lf 4630683653) (lf 95668115193886) (lf 4630683653) (lf 4630683653)) (node (lf 11611234445) (lf 1071947981182058534) (lf 11611234445) (lf 11611234445)) (node (lf 130306155323595) (lf 9076897045045469675542) (lf 130306155323595) (lf 130306155323595)) (lf 13724936101522781798452)) (node (node (lf 112711552835723) (lf 7896107283534492270646) (lf 112711552835723) (lf 112711552835723)) (node (lf 65424767508519) (lf 1099009161364930670) (lf 65424767508519) (lf 65424767508519)) (node (lf 48934106587159) (lf 135255903092846) (lf 48934106587159) (lf 48934106587159)) (lf 3375377)) (node (node (lf 117108525670533) (lf 1098963530357309448) (lf 117108525670533) (lf 117108525670533)) (node (lf 2056363) (lf 7674728314962298044424) (lf 2056363) (lf 2056363)) (node (lf 15101304989) (lf 936856480538820676) (lf 15101304989) (lf 15101304989)) (lf 3318163)) (node (node (lf 253979) (lf 140754333892628) (lf 253979) (lf 253979)) (node (lf 1026937276964864197) (lf 8781388847497343172622) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 16577798375) (lf 100065759117336))) (node (node (node (lf 1543626759) (lf 116558836432926) (lf 1543626759) (lf 1543626759)) (node (lf 11745419407) (lf 140754334187576) (lf 11745419407) (lf 11745419407)) (node (lf 8707854109071898083468) (lf 11140792358) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1135041811574325428)) (node (node (lf 96217938911371) (lf 112163608428616) (lf 96217938911371) (lf 96217938911371)) (node (lf 135801968418967) (lf 8559928836122088685576) (lf 135801968418967) (lf 135801968418967)) (node (lf 999917328870719638) (lf 9002839860469435924516) (lf 999917328870719638) (lf 999917328870719638)) (lf 3440927)) (node (node (lf 87421443301523) (lf 1130512367516958732) (lf 87421443301523) (lf 87421443301523)) (node (lf 12685058221) (lf 1098953083654438920) (lf 12685058221) (lf 12685058221)) (node (lf 141302345490641) (lf 140750776631366) (lf 141302345490641) (lf 141302345490641)) (lf 3244397)) (node (node (lf 1288063580369010702) (lf 1130538756467507222) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 44535120453701) (lf 8781695092272004923406) (lf 44535120453701) (lf 44535120453701)) (lf 128108541542600) (lf 117657945423896))) (node (node (node (lf 7305658333200028598407) (lf 100067101294636) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12148170899) (lf 138001997561926) (lf 12148170899) (lf 12148170899)) (node (lf 6510223437) (lf 127556503011396) (lf 6510223437) (lf 6510223437)) (lf 2072701)) (node (node (lf 149538950184968) (lf 138552693194836) (lf 149538950184968) (lf 149538950184968)) (node (lf 3825655833) (lf 91268592222216) (lf 3825655833) (lf 3825655833)) (node (lf 12691792317210304249880) (lf 8560118003799113007142) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3473729)) (node (node (lf 6715326495144419672198) (lf 1130511268139532302) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12953575607) (lf 90169349013516) (lf 12953575607) (lf 12953575607)) (node (lf 1990891) (lf 1153055660595642472) (lf 1990891) (lf 1990891)) (lf 3391869)) (node (node (lf 125356406513796) (lf 2056280) (lf 125356406513796) (lf 125356406513796)) (node (lf 57730333810761) (lf 90170020102166) (lf 57730333810761) (lf 57730333810761)) (lf 139104127639725) (lf 7527082315773431414812)))) (node (node (node (node (lf 1204357) (lf 1277980) (lf 1204357) (lf 1204357)) (node (lf 7046897673) (lf 828753601303609382) (lf 7046897673) (lf 7046897673)) (node (lf 15772262603) (lf 9076626829067826954262) (lf 15772262603) (lf 15772262603)) (lf 7986913395)) (node (node (lf 13624254603) (lf 1425454) (lf 13624254603) (lf 13624254603)) (node (lf 134702591025301) (lf 130852286480472) (lf 134702591025301) (lf 134702591025301)) (node (lf 134704470319301) (lf 15570108504) (lf 134704470319301) (lf 134704470319301)) (lf 3162371)) (node (node (lf 99516071190675) (lf 1130511267736879112) (lf 99516071190675) (lf 99516071190675)) (node (lf 1548467) (lf 747672310840082440) (lf 1548467) (lf 1548467)) (node (lf 6510321749) (lf 1153035866164822072) (lf 6510321749) (lf 6510321749)) (lf 3424597)) (node (node (lf 10330573028832560971784) (lf 1130504671472320532) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 11953940565911115726917) (lf 675618015336906766) (lf 11953940565911115726917) (lf 11953940565911115726917)) (lf 15369543845) (lf 86871619387416))) (node (node (node (lf 11074084997) (lf 98966650126366) (lf 11074084997) (lf 11074084997)) (node (lf 12684992653) (lf 140754334040102) (lf 12684992653) (lf 12684992653)) (node (lf 121510062301381) (lf 108862657576996) (lf 121510062301381) (lf 121510062301381)) (lf 139104664576213)) (node (node (lf 112711552966797) (lf 116560447045686) (lf 112711552966797) (lf 112711552966797)) (node (lf 65424633159703) (lf 1130538762775740532) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426781003799) (lf 6789149506826970382372) (lf 65426781003799) (lf 65426781003799)) (lf 3522833)) (node (node (lf 7822122132367603810436) (lf 140747891343368) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4362575917) (lf 9076680864566774104072) (lf 4362575917) (lf 4362575917)) (node (lf 16980353229) (lf 1107993268392230980) (lf 16980353229) (lf 16980353229)) (lf 3473761)) (node (node (lf 1269899) (lf 1130504671606538262) (lf 1269899) (lf 1269899)) (node (lf 1026937276964839556) (lf 8781478919489890746382) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 16040911047) (lf 105563317338136))) (node (node (node (lf 4764917767) (lf 138549069316126) (lf 4764917767) (lf 4764917767)) (node (lf 16040452239) (lf 107762542116932) (lf 16040452239) (lf 16040452239)) (node (lf 7449747471) (lf 107764488110136) (lf 7449747471) (lf 7449747471)) (lf 13798700558169410289718)) (node (node (lf 95667109314694) (lf 1638472) (lf 95667109314694) (lf 95667109314694)) (node (lf 135801968320663) (lf 8559955857719852957704) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798001593970114710) (lf 8560181053094384680996) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3195173)) (node (node (lf 100615985504407) (lf 1130531059214909452) (lf 100615985504407) (lf 100615985504407)) (node (lf 16980091053) (lf 9076842994153359736840) (lf 16980091053) (lf 16980091053)) (node (lf 140752589668572) (lf 9076897071433748742214) (lf 140752589668572) (lf 140752589668572)) (lf 3178869)) (node (node (lf 999886538786652302) (lf 16845668388) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 48933703852103) (lf 107762072190996) (lf 48933703852103) (lf 48933703852103)) (lf 7449976939) (lf 138548666662936))) (node (node (node (lf 4899151881) (lf 105564659515436) (lf 4899151881) (lf 4899151881)) (node (lf 1089971177462849682) (lf 1071965573368102982) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 15034097868) (lf 135253084520516) (lf 15034097868) (lf 15034097868)) (lf 141304224719037)) (node (node (lf 12013707411) (lf 2064508) (lf 12013707411) (lf 12013707411)) (node (lf 4362543129) (lf 114358336749576) (lf 4362543129) (lf 4362543129)) (node (lf 1827037) (lf 7305793449980110340134) (lf 1827037) (lf 1827037)) (lf 3178821)) (node (node (lf 7896026205551489900678) (lf 1044920335231418382) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12819292319) (lf 127552744914956) (lf 12819292319) (lf 12819292319)) (lf 7047258181) (lf 3506557)) (node (node (lf 127005875364007) (lf 16846258284) (lf 127005875364007) (lf 127005875364007)) (node (lf 114912455614661) (lf 114359276273686) (lf 114912455614661) (lf 114912455614661)) (lf 130307497500845) (lf 7822239228152575868956)))) (node (node (node (node (lf 80273610948740) (lf 7084324430306089467934) (lf 80273610948740) (lf 80273610948740)) (node (lf 15772000427) (lf 891803996086911014) (lf 15772000427) (lf 15772000427)) (node (lf 1679437) (lf 7674737329858134196246) (lf 1679437) (lf 1679437)) (lf 16577880275)) (node (node (lf 7453250302387237781643) (lf 112162266251316) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 6936804533563976614036) (lf 17181925464) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 134704470204565) (lf 16509747288) (lf 134704470204565) (lf 134704470204565)) (lf 3260675)) (node (node (lf 117110136283283) (lf 1130517864806744072) (lf 117110136283283) (lf 117110136283283)) (node (lf 1564851) (lf 1153012773199069192) (lf 1564851) (lf 1564851)) (node (lf 8389369941) (lf 9003056044246666379320) (lf 8389369941) (lf 8389369941)) (lf 3178841)) (node (node (lf 101715094446217) (lf 1130517865612050452) (lf 101715094446217) (lf 101715094446217)) (node (lf 11953940565911115702276) (lf 114358739402766) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 7986815079) (lf 94568200896536))) (node (node (node (lf 13221601413) (lf 105563719991326) (lf 13221601413) (lf 13221601413)) (node (lf 8707709974640019669132) (lf 138001058037816) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130306960629957) (lf 129753378816036) (lf 130306960629957) (lf 130306960629957)) (lf 139104664461493)) (node (node (lf 918828892453707914) (lf 112163071557696) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 105015777091751) (lf 8559919828922833928200) (lf 105015777091751) (lf 105015777091751)) (node (lf 12618104419557713788950) (lf 8707610890496253411364) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 3424537)) (node (node (lf 7822230220957885309060) (lf 10403020812) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 8389107765) (lf 8560181037701221892104) (lf 8389107765) (lf 8389107765)) (node (lf 15101321375) (lf 1153049061109858372) (lf 15101321375) (lf 15101321375)) (lf 3162467)) (node (node (lf 103914386137229) (lf 85222218203158) (lf 103914386137229) (lf 103914386137229)) (node (lf 127008023060679) (lf 891790797451083790) (lf 127008023060679) (lf 127008023060679)) (lf 15503777959) (lf 7896125281440327368728))) (node (node (node (lf 11208302727) (lf 6715425585324827770924) (lf 11208302727) (lf 11208302727)) (node (lf 8781505959233624260750) (lf 1130533261996294212) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1504246260973486094) (lf 127555697705016) (lf 1504246260973486094) (lf 1504246260973486094)) (lf 135805928259766)) (node (node (lf 1006739465) (lf 116561923440716) (lf 1006739465) (lf 1006739465)) (node (lf 9076626847213796245654) (lf 6124994647185017716744) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332287348761) (lf 8707908128071660404772) (lf 53332287348761) (lf 53332287348761)) (lf 3457325)) (node (node (lf 118209782161559) (lf 1107970729880502284) (lf 118209782161559) (lf 118209782161559)) (node (lf 4362592303) (lf 1153056753664835592) (lf 4362592303) (lf 4362592303)) (node (lf 942183) (lf 140751447720016) (lf 942183) (lf 942183)) (lf 3309941)) (node (node (lf 1351717) (lf 16845832248) (lf 1351717) (lf 1351717)) (node (lf 48933166964745) (lf 134150351650836) (lf 48933166964745) (lf 48933166964745)) (lf 9224444023324234301610) (lf 7526983236581629083676))) (node (node (node (lf 110511187370117) (lf 116559775957036) (lf 110511187370117) (lf 110511187370117)) (node (lf 64325255864341) (lf 1130538759688732742) (lf 64325255864341) (lf 64325255864341)) (node (lf 16309199059) (lf 127556637229126) (lf 16309199059) (lf 16309199059)) (lf 9335178535360133824700)) (node (node (lf 14161436819) (lf 1130481580922486792) (lf 14161436819) (lf 14161436819)) (node (lf 106115288703129) (lf 130851011411976) (lf 106115288703129) (lf 106115288703129)) (node (lf 1810587) (lf 140748629147686) (lf 1810587) (lf 1810587)) (lf 3293509)) (node (node (lf 31337759301653) (lf 1130534357884059662) (lf 31337759301653) (lf 31337759301653)) (node (lf 1441187619047702584) (lf 9076545758776975998988) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 7852564549) (lf 3408255)) (node (node (lf 126455515504774) (lf 16846340214) (lf 126455515504774) (lf 126455515504774)) (node (lf 114912455614601) (lf 134150485868566) (lf 114912455614601) (lf 114912455614601)) (lf 1067481769849749676) (lf 105563585773596)))) (node (node (node (node (lf 4630585349) (lf 94568603549726) (lf 4630585349) (lf 4630585349)) (node (lf 1417261) (lf 137999850078246) (lf 1417261) (lf 1417261)) (node (lf 59928820162573) (lf 9076734915458884042774) (lf 59928820162573) (lf 59928820162573)) (lf 2007157)) (node (node (lf 5167751181) (lf 1474612) (lf 5167751181) (lf 5167751181)) (node (lf 9002857884217955877012) (lf 1130538761970434152) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1098995421161226388) (lf 134155988795496) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3449251)) (node (node (lf 99516071190661) (lf 1130531058946473992) (lf 99516071190661) (lf 99516071190661)) (node (lf 1466539) (lf 8707691939896383438856) (lf 1466539) (lf 1466539)) (node (lf 8389369885) (lf 891820484265033796) (lf 8389369885) (lf 8389369885)) (lf 3342681)) (node (node (lf 828746454143238280) (lf 1071941933398343700) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 125908377215173) (lf 135249460641806) (lf 125908377215173) (lf 125908377215173)) (lf 7986798663) (lf 95667712540696))) (node (node (node (lf 7231862348606289805445) (lf 112160789856286) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11745452199) (lf 1071957876786708536) (lf 11745452199) (lf 11745452199)) (node (lf 8117504253868195217548) (lf 101166210285606) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1135041812513980596)) (node (node (lf 3154370575) (lf 117660629778496) (lf 3154370575) (lf 3154370575)) (node (lf 135802102669479) (lf 78074452492296) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804653068487) (lf 828752497295687716) (lf 135804653068487) (lf 135804653068487)) (lf 3473693)) (node (node (lf 47832447000599) (lf 828747552983023628) (lf 47832447000599) (lf 47832447000599)) (node (lf 12953559221) (lf 8707800026287440527368) (lf 12953559221) (lf 12953559221)) (node (lf 1585320401323098192) (lf 9076734941847163109446) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3211625)) (node (node (lf 990895282651873420) (lf 1130534358420930582) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 126457260597382) (lf 1062927584633487374) (lf 126457260597382) (lf 126457260597382)) (lf 1621353597059760200) (lf 7896161310237346398232))) (node (node (node (lf 13355835527) (lf 98967589650476) (lf 13355835527) (lf 13355835527)) (node (lf 1573038) (lf 1107993270875504708) (lf 1573038) (lf 1573038)) (node (lf 663629) (lf 17181376568) (lf 663629) (lf 663629)) (lf 1112522164304265398)) (node (node (lf 149534520999944) (lf 138552156323916) (lf 149534520999944) (lf 149534520999944)) (node (lf 35737953558581) (lf 675614716802023432) (lf 35737953558581) (lf 35737953558581)) (node (lf 53332287234073) (lf 1153049058962374692) (lf 53332287234073) (lf 53332287234073)) (lf 3522875)) (node (node (lf 100615985488007) (lf 10403037198) (lf 100615985488007) (lf 100615985488007)) (node (lf 516151) (lf 7305586270103599759372) (lf 516151) (lf 516151)) (node (lf 1925349) (lf 1108016358136594520) (lf 1925349) (lf 1925349)) (lf 3449251)) (node (node (lf 125905692565637) (lf 16845946950) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535120437257) (lf 7305739396888977145876) (lf 44535120437257) (lf 44535120437257)) (lf 13429788191944845590604) (lf 94568469331996))) (node (node (node (lf 900803497552822404) (lf 7896026214343152943150) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 101716973740181) (lf 1130531063778312272) (lf 101716973740181) (lf 101716973740181)) (node (lf 1089988771796639890) (lf 135253218738246) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 210014640652350)) (node (node (lf 46731190542357) (lf 10402988040) (lf 46731190542357) (lf 46731190542357)) (node (lf 101717040857240) (lf 6789140484234552836104) (lf 101717040857240) (lf 101717040857240)) (node (lf 1826971) (lf 1153049059096592422) (lf 1826971) (lf 1826971)) (lf 3260743)) (node (node (lf 48932092846103) (lf 698140415546802196) (lf 48932092846103) (lf 48932092846103)) (node (lf 175926223011896) (lf 9076689873965052117004) (lf 175926223011896) (lf 175926223011896)) (lf 16443580645) (lf 3539327)) (node (node (lf 2617548809) (lf 828752501791981604) (lf 2617548809) (lf 2617548809)) (node (lf 128106595131529) (lf 6789140491931134230550) (lf 128106595131529) (lf 128106595131529)) (lf 1957999) (lf 112160655638556))))) (node (node (node (node (node (lf 1161938600137375748) (lf 9298113862040845713436) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 3825508361) (lf 1044925283906158628) (lf 3825508361) (lf 3825508361)) (node (lf 1044949476249747592) (lf 7674674279463350894614) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 16040902830)) (node (node (lf 5033287691) (lf 112161863598126) (lf 5033287691) (lf 5033287691)) (node (lf 103916265447573) (lf 127553751547992) (lf 103916265447573) (lf 103916265447573)) (node (lf 64327135043605) (lf 134154378182736) (lf 64327135043605) (lf 64327135043605)) (lf 141304157438144)) (node (node (lf 83418980840614172431630340) (lf 828747552714588168) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 516123) (lf 1153011673687425032) (lf 516123) (lf 516123)) (node (lf 1663131) (lf 9076689898154307928120) (lf 1663131) (lf 1663131)) (lf 3457359)) (node (node (lf 10330573011789929414664) (lf 1130493676355878932) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 17248559289) (lf 1153049057351761932) (lf 17248559289) (lf 17248559289)) (lf 15906676901) (lf 85772107743256))) (node (node (node (lf 4630814725) (lf 95668115193886) (lf 4630814725) (lf 4630814725)) (node (lf 12684992677) (lf 1130534359494672422) (lf 12684992677) (lf 12684992677)) (node (lf 114912724082829) (lf 91270471270436) (lf 114912724082829) (lf 114912724082829)) (lf 13724936101522781667380)) (node (node (lf 95118293049477) (lf 109963377180726) (lf 95118293049477) (lf 95118293049477)) (node (lf 65424767508503) (lf 1130537662861443182) (lf 65424767508503) (lf 65424767508503)) (node (lf 65426915254343) (lf 17181818990) (lf 65426915254343) (lf 65426915254343)) (lf 3408145)) (node (node (lf 117110136348821) (lf 1130537656016338952) (lf 117110136348821) (lf 117110136348821)) (node (lf 2056347) (lf 882780299661443080) (lf 2056347) (lf 2056347)) (node (lf 14832804045) (lf 8560226106682844512324) (lf 14832804045) (lf 14832804045)) (lf 3375457)) (node (node (lf 1286299) (lf 10403102742) (lf 1286299) (lf 1286299)) (node (lf 954875284611965060) (lf 8560036925811680657422) (lf 954875284611965060) (lf 954875284611965060)) (lf 15638257863) (lf 9297978751853001097240))) (node (node (node (lf 2617368583) (lf 9298113863140357341214) (lf 2617368583) (lf 2617368583)) (node (lf 16040452263) (lf 891820488761327684) (lf 16040452263) (lf 16040452263)) (node (lf 5436432455) (lf 127554489745446) (lf 5436432455) (lf 5436432455)) (lf 2023543)) (node (node (lf 96217938911367) (lf 116561655005256) (lf 96217938911367) (lf 96217938911367)) (node (lf 105015642742935) (lf 8707502788712033533960) (lf 105015642742935) (lf 105015642742935)) (node (lf 1108007568553951382) (lf 1153022670682914852) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3473695)) (node (node (lf 100615582834835) (lf 1130517865075179532) (lf 100615582834835) (lf 100615582834835)) (node (lf 12685058205) (lf 1107960283043397640) (lf 12685058205) (lf 12685058205)) (node (lf 141302345474257) (lf 9003056051943247773766) (lf 141302345474257) (lf 141302345474257)) (lf 3260781)) (node (node (lf 10551816850382935736334) (lf 140754333909014) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 48933166964805) (lf 82473304375316) (lf 48933166964805) (lf 48933166964805)) (lf 15638249672) (lf 123155503644696))) (node (node (node (lf 1122313) (lf 7527136367765052981292) (lf 1122313) (lf 1122313)) (node (lf 16308936883) (lf 1044943975603830854) (lf 16308936883) (lf 16308936883)) (node (lf 6510223433) (lf 129755526299716) (lf 6510223433) (lf 6510223433)) (lf 1711436585662906428)) (node (node (lf 1204243) (lf 1753174) (lf 1204243) (lf 1204243)) (node (lf 4362543157) (lf 101164197019656) (lf 4362543157) (lf 4362543157)) (node (lf 761939) (lf 8707691956389057855526) (lf 761939) (lf 761939)) (lf 3506497)) (node (node (lf 7895918115861830975622) (lf 891797947900542990) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12953575599) (lf 107761535320076) (lf 12953575599) (lf 12953575599)) (node (lf 133056612319460) (lf 1153056760107286632) (lf 133056612319460) (lf 133056612319460)) (lf 3416479)) (node (node (lf 1026919682631049348) (lf 15570526312) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 48933703852041) (lf 91269531746326) (lf 48933703852041) (lf 48933703852041)) (lf 130307900154029) (lf 98966515908636)))) (node (node (node (node (lf 1138823) (lf 138548935098396) (lf 1138823) (lf 1138823)) (node (lf 3154485291) (lf 1130504672680280102) (lf 3154485291) (lf 3154485291)) (node (lf 13758980235) (lf 7305793441184017317910) (lf 13758980235) (lf 13758980235)) (lf 16577896691)) (node (node (lf 11476787339) (lf 138550143057966) (lf 11476787339) (lf 11476787339)) (node (lf 103915996881045) (lf 138004682096728) (lf 103915996881045) (lf 103915996881045)) (node (lf 117112149942421) (lf 15838576728) (lf 117112149942421) (lf 117112149942421)) (lf 3187075)) (node (node (lf 117108257235091) (lf 891797947497889800) (lf 117108257235091) (lf 117108257235091)) (node (lf 1548459) (lf 8560036922513145774088) (lf 1548459) (lf 1548459)) (node (lf 6510321741) (lf 1044936275599753272) (lf 6510321741) (lf 6510321741)) (lf 3359063)) (node (node (lf 84122774184073) (lf 882790749048438804) (lf 84122774184073) (lf 84122774184073)) (node (lf 11953868503918762827780) (lf 9076473702282449567758) (lf 11953868503918762827780) (lf 11953868503918762827780)) (lf 9003074085041038983332) (lf 7084324427007554584600))) (node (node (node (lf 13221568645) (lf 9297969747952281223198) (lf 13221568645) (lf 13221568645)) (node (lf 15906349229) (lf 1130511270958104632) (lf 15906349229) (lf 15906349229)) (node (lf 130306155323589) (lf 114360215797796) (lf 130306155323589) (lf 130306155323589)) (lf 139104664576181)) (node (node (lf 774704907278172292) (lf 117659958689846) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 101717107957927) (lf 76974940848136) (lf 101717107957927) (lf 101717107957927)) (node (lf 65426780905495) (lf 7305658340891777351716) (lf 65426780905495) (lf 65426780905495)) (lf 3195157)) (node (node (lf 7822230220957885309074) (lf 140754333794312) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 4362575901) (lf 1153029265873731592) (lf 4362575901) (lf 4362575901)) (node (lf 14832738461) (lf 140750642413636) (lf 14832738461) (lf 14832738461)) (lf 3490145)) (node (node (lf 10478164980977407000588) (lf 882790749182656534) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1630279) (lf 7305793436785970806798) (lf 1630279) (lf 1630279)) (lf 16040911015) (lf 9298023787849274884120))) (node (node (node (lf 4765048839) (lf 138549069316126) (lf 4765048839) (lf 4765048839)) (node (lf 96218744414351) (lf 138001863344196) (lf 96218744414351) (lf 96218744414351)) (node (lf 7449698375) (lf 108863999754296) (lf 7449698375) (lf 7449698375)) (lf 135805995245751)) (node (node (lf 95668115988618) (lf 138551887888456) (lf 95668115988618) (lf 95668115988618)) (node (lf 7010591510958326464662) (lf 1153002877594271752) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332287348821) (lf 9002902910864219226148) (lf 53332287348821) (lf 53332287348821)) (lf 3309861)) (node (node (lf 118208171548823) (lf 1130533258238197772) (lf 118208171548823) (lf 118208171548823)) (node (lf 16980091037) (lf 1153049057083326472) (lf 16980091037) (lf 16980091037)) (node (lf 140752589668560) (lf 1044949469739286608) (lf 140752589668560) (lf 140752589668560)) (lf 3195253)) (node (node (lf 999903581552459926) (lf 11141341222) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 57729796874311) (lf 114359142055956) (lf 57729796874311) (lf 57729796874311)) (lf 16040960235) (lf 6346391615862070296604))) (node (node (node (lf 598025) (lf 112161729380396) (lf 598025) (lf 598025)) (node (lf 1482805) (lf 1130534361642156102) (lf 1482805) (lf 1482805)) (node (lf 15034097864) (lf 17181474884) (lf 15034097864) (lf 15034097864)) (lf 141304224653501)) (node (node (lf 14161191059) (lf 698134917183275016) (lf 14161191059) (lf 14161191059)) (node (lf 106115288719541) (lf 9127526408) (lf 106115288719541) (lf 106115288719541)) (node (lf 1810643) (lf 8560181054193896308774) (lf 1810643) (lf 1810643)) (lf 3195205)) (node (node (lf 7896026205551422750854) (lf 1130531059349127182) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12819226783) (lf 129751768203276) (lf 12819226783) (lf 12819226783)) (lf 7047258149) (lf 3539325)) (node (node (lf 127005338427527) (lf 15973179502) (lf 127005338427527) (lf 127005338427527)) (node (lf 128106595147973) (lf 10067050518) (lf 128106595147973) (lf 128106595147973)) (lf 139104127393965) (lf 100066027552796)))) (node (node (node (node (lf 1089541) (lf 7379472335485979164702) (lf 1089541) (lf 1089541)) (node (lf 11745452171) (lf 1130512369261789222) (lf 11745452171) (lf 11745452171)) (node (lf 42336231399437) (lf 891795195497594902) (lf 42336231399437) (lf 42336231399437)) (lf 16577880243)) (node (node (lf 1155085) (lf 112162266251316) (lf 1155085) (lf 1155085)) (node (lf 9002857885867424759972) (lf 1130533264412213352) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1098999269653364932) (lf 2097240) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3318163)) (node (node (lf 86321931657349) (lf 85221278679048) (lf 86321931657349) (lf 86321931657349)) (node (lf 1564843) (lf 7305739390291907379208) (lf 1564843) (lf 1564843)) (node (lf 6241820701) (lf 1153049060304551992) (lf 6241820701) (lf 6241820701)) (lf 3211609)) (node (node (lf 828746454143238280) (lf 137998642118676) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 117111747322053) (lf 9530179598) (lf 117111747322053) (lf 117111747322053)) (lf 7047274567) (lf 94568200896536))) (node (node (node (lf 11074183301) (lf 109961766567966) (lf 11074183301) (lf 11074183301)) (node (lf 1433647) (lf 1044936279022436408) (lf 1433647) (lf 1433647)) (node (lf 121509793800333) (lf 130852890460196) (lf 121509793800333) (lf 121509793800333)) (lf 139104664330421)) (node (node (lf 918828892453707908) (lf 112163071557696) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 105015777091735) (lf 8707493781512778776584) (lf 105015777091735) (lf 105015777091735)) (node (lf 135804116164807) (lf 9002758795676143108132) (lf 135804116164807) (lf 135804116164807)) (lf 3473689)) (node (node (lf 1237015) (lf 16845471756) (lf 1237015) (lf 1237015)) (node (lf 4094009373) (lf 1153030365385375752) (lf 4094009373) (lf 4094009373)) (node (lf 14967038111) (lf 9076870048736472842308) (lf 14967038111) (lf 14967038111)) (lf 3195235)) (node (node (lf 846763051944411276) (lf 1044920335768289302) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 118210990497927) (lf 8560181040999756775438) (lf 118210990497927) (lf 118210990497927)) (lf 9076870068535266164902) (lf 112160387203096))) (node (node (node (lf 13355786375) (lf 7084360466799689891884) (lf 13355786375) (lf 13355786375)) (node (lf 12953444525) (lf 1071964473856475204) (lf 12953444525) (lf 12953444525)) (node (lf 1504262754050588686) (lf 129754720993336) (lf 1504262754050588686) (lf 1504262754050588686)) (lf 135805928128694)) (node (node (lf 5435940877) (lf 9298113888429124780108) (lf 5435940877) (lf 5435940877)) (node (lf 9076653869361651826838) (lf 7231799291609604079624) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 48934106505241) (lf 8781695104366632828964) (lf 48934106505241) (lf 48934106505241)) (lf 3457327)) (node (node (lf 100615985488019) (lf 698139315632504846) (lf 100615985488019) (lf 100615985488019)) (node (lf 4362592287) (lf 78074720927756) (lf 4362592287) (lf 4362592287)) (node (lf 942187) (lf 1153049061915164752) (lf 942187) (lf 942187)) (lf 3162487)) (node (node (lf 3557138469) (lf 13154607172) (lf 3557138469) (lf 3557138469)) (node (lf 57729259986953) (lf 135249863294996) (lf 57729259986953) (lf 57729259986953)) (lf 1941613) (lf 7822131141761518780444))) (node (node (node (lf 83572078723204) (lf 1409068) (lf 83572078723204) (lf 83572078723204)) (node (lf 64324987297813) (lf 140754334302278) (lf 64324987297813) (lf 64324987297813)) (node (lf 14295916691) (lf 129755660517446) (lf 14295916691) (lf 14295916691)) (lf 25636552814)) (node (node (lf 7748434236364146507923) (lf 698139315229851656) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 864792845495992472) (lf 135249057988616) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1827027) (lf 8707908129171172032550) (lf 1827027) (lf 1827027)) (lf 3342661)) (node (node (lf 48929945346069) (lf 1098963530759962638) (lf 48929945346069) (lf 48929945346069)) (node (lf 1441187619047702584) (lf 7674674273965792755724) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 7852564517) (lf 3441023)) (node (node (lf 126456052375686) (lf 2097307) (lf 126456052375686) (lf 126456052375686)) (node (lf 128106595147913) (lf 135249997512726) (lf 128106595147913) (lf 128106595147913)) (lf 1135037413930401964) (lf 9298023790048298139676)))) (node (node (node (node (lf 1409392645) (lf 94568603549726) (lf 1409392645) (lf 1409392645)) (node (lf 59926403915789) (lf 1044926383417786406) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928551661581) (lf 1044917583902081046) (lf 59928551661581) (lf 59928551661581)) (lf 68727329415253)) (node (node (lf 42334217805837) (lf 138550545711156) (lf 42334217805837) (lf 42334217805837)) (node (lf 9002857885867424645268) (lf 140753058881640) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9003002017000365523092) (lf 135255500439656) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3482023)) (node (node (lf 117108257235077) (lf 1130533257969762312) (lf 117108257235077) (lf 117108257235077)) (node (lf 1466523) (lf 8781478916191355863048) (lf 1466523) (lf 1466523)) (node (lf 15101305045) (lf 8560181070686570725444) (lf 15101305045) (lf 15101305045)) (lf 3359067)) (node (node (lf 101165338640520) (lf 1098963531162615828) (lf 101165338640520) (lf 101165338640520)) (node (lf 117111478853765) (lf 17181032462) (lf 117111478853765) (lf 117111478853765)) (lf 7986798631) (lf 7084360455804573614104))) (node (node (node (lf 1006706695) (lf 9298077834343338311710) (lf 1006706695) (lf 1006706695)) (node (lf 11745452175) (lf 1130534360702631992) (lf 11745452175) (lf 11745452175)) (node (lf 8707800064226900869260) (lf 107763280150566) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1135041812513849524)) (node (node (lf 253967) (lf 1572928) (lf 253967) (lf 253967)) (node (lf 135802102669463) (lf 6051171642093026263048) (lf 135802102669463) (lf 135802102669463)) (node (lf 122609976533143) (lf 8560118002699601379364) (lf 122609976533143) (lf 122609976533143)) (lf 3490077)) (node (node (lf 30238650327059) (lf 1130504670935449612) (lf 30238650327059) (lf 30238650327059)) (node (lf 12953559213) (lf 1153035862943596552) (lf 12953559213) (lf 12953559213)) (node (lf 193520556802136) (lf 1153035867104346182) (lf 193520556802136) (lf 193520556802136)) (lf 3228009)) (node (node (lf 8117414155484147122316) (lf 1098963531296833558) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1035945575462789254) (lf 1071934784022446094) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 128108541542600) (lf 116558433779736))) (node (node (node (lf 11208417415) (lf 98967589650476) (lf 11208417415) (lf 11208417415)) (node (lf 1573036) (lf 1130538759554515012) (lf 1573036) (lf 1573036)) (node (lf 663625) (lf 108864805060676) (lf 663625) (lf 663625)) (lf 2072827)) (node (node (lf 1225023080049508360) (lf 117661971955796) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 31339772813337) (lf 8559964864919107715080) (lf 31339772813337) (lf 31339772813337)) (node (lf 12691792317210438565912) (lf 7305739406784581795878) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 3350935)) (node (node (lf 118208171532423) (lf 738675560569667598) (lf 118208171532423) (lf 118208171532423)) (node (lf 4228243487) (lf 675616915825278988) (lf 4228243487) (lf 4228243487)) (node (lf 1990885) (lf 1108019656671527000) (lf 1990885) (lf 1990885)) (lf 3187075)) (node (node (lf 98967590576260) (lf 13959913552) (lf 98967590576260) (lf 98967590576260)) (node (lf 57730333745221) (lf 8707908119275567382548) (lf 57730333745221) (lf 57730333745221)) (lf 13429720636300764741676) (lf 94568469331996))) (node (node (node (lf 109961364447366) (lf 100067235512366) (lf 109961364447366) (lf 109961364447366)) (node (lf 99517816152213) (lf 1130533262801600592) (lf 99517816152213) (lf 99517816152213)) (node (lf 1744981) (lf 17181491270) (lf 1744981) (lf 1744981)) (lf 141304224555201)) (node (node (lf 46732801155093) (lf 16845438984) (lf 46732801155093) (lf 46732801155093)) (node (lf 105565532897432) (lf 738665111585325064) (lf 105565532897432) (lf 105565532897432)) (node (lf 1728715) (lf 7305793459875714990136) (lf 1728715) (lf 1728715)) (lf 3293511)) (node (node (lf 31337759285257) (lf 1130485979774369812) (lf 31337759285257) (lf 31337759285257)) (node (lf 12953575609) (lf 1062926485121859596) (lf 12953575609) (lf 12953575609)) (lf 15638241477) (lf 6715317487938654404632)) (node (node (lf 7046750245) (lf 1130504672546062372) (lf 7046750245) (lf 7046750245)) (node (lf 128107132035209) (lf 8560027923010472411158) (lf 128107132035209) (lf 128107132035209)) (lf 909359) (lf 112160655638556))))))
set_option maxRecDepth 524288 in
private def p24313 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1392760c5cd0bbd35fe2e68d7e9d7f09147064ebd88720ea221bc4370856142275dc4b70a113ae60aa819e9d6f010c74c4eb58cd61a0a759c2c305920ca239bc7610e6e1562758c57b0deb16942e046978d2e1bd23abc75f0ead39ee2d383ef1cf53abe2e785f49d5b36441944eab857a07da754c5a91d4f15ec2e04ea59d2617c2751c60f0cd618ea750c6ab0d853a7e00e84ca9d3b16a42e04e9b8b52384274cc59d094e0eca74bc22d044a0ca274ac4f9087518262b286089d27159431d44cb8aea12041c944c9899213dc2654dfb80c637ea748c473098d3a3e30785890acd0b5e241839285ab0b5418a82d69d1b00a472d4e8b8c76099c31f4e89801a00240b24e878012059a14fc05d07790a6e14f830d05353a1628f8e838a66152a6edc0631bb53a060a78537098d39fe23486449cfb0fe473dc57f0b7d39e60148077001e02ca0b6c16d17960604629416d82fe06145e8416982da00440b44e7185ce39c273bce771cf230cc1038c549cf3082c1068c289cef2bc4573820915c539d601981de9ce70d5c7144e718f420bb444941759ce22f44629817517dd39c67388bcb02fa2f1a738c18302ee2fa23b5c0eb0255191628f854a8c7f19142af863e8bf7004c0518d9c8bef17ec2ae85f68dab11a429084448443146404e8e2d0bb608843b5874b0da939be341854e83cf16340f34e6d891e1422735c60f0b1218f2734c2b905660ca20fcc36d06de07e2733c36b059d399607581668daf1b5c11d4e6381d604c2730c0890199396e04480b28cb7197c34246578cae158c32d41138226396a72fc5b303f139760668213011208d22a8c51f0a420eb22a7c55109da153a72dc52b06f9396615f84c4837b069c0de4e578a6a152a72ac0890161394e37d874f8ec21d3a728c0890195393e13e812a9c9b084c00a4e4b809e0eca3a9c7490ea5392613183289c8f16bc2b34e458022004c065475d948209c44d0470d8eba1c32721c619065139062b386610c2a14223b2c5a30b810dd636781d886ab0d541ba469b8eca1a6c394853e9c7f0cbc1bb4e3d8ebe1be271dc05300f138e62d185be9c6b198471a4e378ada0f6c1c84e358c221422719c6370ce138c6075812c816f073c1b780d0816b02d400580b69b2f0db46cb4e299c5214fa717c527072e10f21afc1a506be030c0e2497586aa25d2716c3390bb619a2715c5411c530de4713c72f0e621b9a0e7c1a9039d389625a869d0d8919ce2968672826b197c33886730c1e160c2b3412f825e003409a4e23805a02062c5828b03c901fe040800900fd3886029807e8d2700e41d34691800e1a4c3484e1f811a109c0594e1780c2385a70ec5411c3719ec70cc7710e4d1ad63ae86b49c2f13042d883c09c2b15fc1d24e138b6a07d2708c2bb03ed12461f985c6891b123424885089c1f16a40fb4e0d8b5207d2705c57d0b81382613583289c0f149c2204e0584c60b424bac33106f11d566b887ff013a1f7a357c4730a1100162c284350759000600280010d5d1a5e34b875492e725d44b985089c07163401d83a88d5f041c35784e08d9b1c5c3b086cc9c03128c2704dff8b4e0ef23d8c4830f6137f60768328812b06b404a4df1848608f419447198e921c626cac09101950a06140858b0c26190a360cdf10d81115622a869f0d8d1c1e6ca87069bf716d41de4df98b6607da6fbc0eb02c937d6234854a9af314946bc4df3869606ea6f8c7730e4d37be0928113002937b6087811f002906ee29581ba9bd7149c24c4de98b6a0f026eac1a71ba9379e2da81f89bcb1484234843c9bc711cc24f4dd3834e374a3acc6f30d631d2435847458eb21d126f0c60f0c75372e290843c8d5f372c3574ddf8cbe19ca6eec7610ddd376e2da81f69bb31d143ac86f08e1f1dcc3874dd78d561ca234fc69f0e0d1c4e6c487288e231cc4389469d8d3a1c426e2c1a71b8937562978dd3868206f2367c6f50e4a1b3a6e8c52d0885373e2708dcd8dde372e3b087169af714bc6bd4d7f8ab235fc3764dc58a6237126e4c6ef0ec21cf26e3c1a9035a032a6e2c34f03791b6e36d875d0ed1370e2d586009b8316942df45c98ab619522e3c5c70ab617226dfc5630aca18026dec55b0aba18026ddc6bf0ed936e616c8db7863a09526dac0a9037936ce20785089b63197c1a685ef0ce936be028807b0016032a6d6c69f0d52038235cc6e30d571d9c35c46a18d421aaa6d5c0ab03b608d26d4c0f90c3a126a6d3c2631b4b08441a283289b47068c28e81b09b4336243714d9f868e04641be4d9d837a06e41a381309b3714743334d99824206826cbc1a9029a073a368c57d0b7d181e2c483aa8c0b1d7c36840d18c0a158430340cf819e003c06847358efa1ba61ba86a38d461ba236cc6a30db11a3e34787350ab11b5e36b867a9b2b1d2c3bc4d9382a2067a36bc7790e961b5a6c8c3670d05363e075801483a306a40e84d8d88e6126a6c5c469119936263b387649b0f06941ab8379038a36163708d838ee61b026c0c77b0d931cc436447718ee61dc26bfc75f0e6935f63b887730dc135ee0d380ad1af30d2c0de4d77865e068c1bc80990dce06cc35fc6a10d7d35d60708d738d721d9c3534d718132026c43741bb834e046c0dd437d834e06ea1bdc37d06060dea6b7c1a30a260cbc0d84d6d881a10ea6b5c45b11b535a6171835306f5) (q (ReplayFast.packedGroup 6 0x14cc2a646d98db21c22388c7110ef53ea62d887608dbf1b7c3b64fa78b1607827d2c49b092e3e8e01c8e4e9f4315942f84f9f806e077a7cec58103c13e6e2928dd29f3314940de4f9780c20eea7cac36505e60e227c9c6a90d8d3e461b582af04a93e3e0c78e649f1b16047c5c02d03c51d6e1fb875a9b1f01646c74edf8c8218ec1318ede9f1303b41364f2d890e3cb2129c05b04a53e1e2b286408037006c1f082d69f0b0e041944f6787e63d9a7b7c58d1edd3e0e2c087649ed700dc7b54f818a6e0742309c61304d93d1e2c6803b1e8d3dfe0fa8da703ed3df601b858b052607923e3c45b0f8d3dee01a83a69ef3163401d83ac9eef15942ae86409eeb0e0c1944f73848a09627b8c0eb051204c27b7c03b07553db62bf83f91e0d3c3e01c8f0e9e0f00d47834f6b8b023da614481e49ecf01846ff4f658af20e427b1c40d0ba9170e2d385c29ec3098c1694f5f8786171a368c5a707de1b422e2c5810b893d767ad8ee90ab607940f1827b044637c419482b503e13d6e113828503bd3d661118328849309241bf825c9eaf162c0f24f5589da131a7a9c55b03c53d460908d8c9e9f16040f14f4d8a3e12647a5c4f70a953d262d485811e8f07dc0fa81e51b4e078a7a2c58d03c93d0e01783fb00f53d062c681e29e7f08a40f14f3d82ee1ace1d984a90df1007e0748083003e1aca79dc053032601da359c6b307653ce601681de9e6f015403b4f3580ae12825c8c02f07fa01ea3afc119068e14bc1be4445832a01da21fc43f09e21112154c0250551094e129875e808f011c5c843b3809a0eca799c60d0996193438f86f297fb12a45fe4f298a7e1a543944f1d84c60a52738c5b303e9372610c856699870cf414b4c378e7a16f2615c66d0c7d2f9624a83ac979315842f84047808e01546178767089a30da5b2cdc90b7927266de87648d1b168c75346058a5e3c9a1c7c4a917f5011e5c88f29008d0aa6241838e808f3c7402383f7185908de11b825882070e1c12f4047808e2e4205dc56b0b7902162b485bc808f39c46138b91198630c402b8c2f1856011c0424087851a125a042c74916c9011e78e8193032a30cc0b883c30b32011c5f289c917920094375848301d21bb4379868d0c0a1ac438c8087010a02ec7678103055207a2615cf1d07e230aa377c6ef0dd5335e2d683c0998730bc02b844d19ae0f042d6820319853cc628f84989e5f148421d4cd7889a0f042d68cd69dcf00847734f2d8aea0e4a795c30b05b13ca62258c2e9e4f0d041be4f2586d2072a78ecf1d17213c467888c2c9e47099407b4f2180aa01ea78fc5a51d993c767868e719ce230ba78dc26901ed3c6624c84ff08793c5e27c854a9e2b01543b34f138a6a0732788cc3109522f92787c4950c0d3c3602b83ba8eb7015c3ad4f0b881e02526dcc36b1b712d965c880d716c93b9e20d8e369ce3112c6164e4f8b0a0ea2719cdbf1de136d61b68d9d8a6a07423b9c52503711d9e123875f8b5e07d2003c6b1000d0efe2da83be8eb7169c1df474b834e3672304c5ab0c11088619c82208e9300a403b473980a201da398c3711ce11cbe0768e4e8e4b197c71941b1834606c20e2c1a503891c862978db48367068c0d941af834606ba0e3c1a5038d070e0d281c2838306940e046eb87be3b9a365c6eb0d951ab637586ac8e071cc439746df8e621c0a34cc6df0d311c6e392871a8dff1c9437f46a98e961aa234ac7670d291c063b3870089d71dcc275471f8e921d6a346c75f0d19156639c855889d71c7c27546958e4213aa003c695000d1a3634680068d331a640034ec9834e3b22784c5ad07713ade1ea8eb68ce7197c3394e1180be38426bcc1a71af103de0d580f68c37198430d41b7834e06da0dcc1a7037106fe0d381be8bab198c2ea46718cbe19c20e6c1a90399074e0d481d2839706a40e546758cbe19d26cdc33b1b350b3602f82cc898316c42604e9b80be3a6a75fc05b1d7d379e0318de69b6314b46d84f0788620ea2391c31d062e0b4236ec473098512960a280148613015412281f48557132c6e684e485530ccc15482ab06121b74375872309c21394252851309d53c1602b83c09dcf00947734f03802602ba780c5ad07793bfe2e785f09d7b161475e4efd86023bee12e8da504bd3be602980769b4f0dac6d34ef780aa3aaa77ac38706013bce27784c2855f0abc1944ef18b56194a777c05302d6003403b4df980ee002c06642cd859a37e2359c6910df5050e35981429ddb0af4775c5b303e53ba60fb81f5055e37c22fdc52f0bf51c2e3b3870a9dcf15b416b4ee58d720dca771ce350a1203cc23e4ee18462097a730c2451cc137a60318de89cdb03bc28446098c12194a249c4931cd93b7e1a483289cbf017c1668e5e9d47160c75143b389520eca76ec2bb1bb53b6e04685089db301741e04eab8b663aaa76bc5d10a111c560ca87149d7712f475d44c180c213041df4ed58a4e126a769c5a70ec3015c1de47438ec21d0a768c575090e18a2767c0e902ee120c01281069d9b183c3294715805601e237cc6f90ebe1c5427044a18b4e0fdc1de407d831e01f224ec49d09de128238ec6970c511ace35986df0e393b2e2be87649d9314ac0dc46038aba180a763c57d0de93b1627f8ec389f2130a75ec0351d790a1e146830084fb0a1c13e83288ddf1bbc24187610e2e) (ReplayFast.packedGroup 6 0x3b4447d860d12520afc0b2816f02e2380201fc9e7040a273a003c9eb0192161c11581e104de241c81d8a11007600dc00b80090066075402684fd0a0625840698eab098e001c37b803f12da25ac4ab897712c6293409f8e9e8def26dc4d7897d136a270c4df856d0036120c306871c8d331d4c314403f807e03544a4403f807e12ac54d8a5d134615b400d813f8eb23b3a01fc03f01aa255201fc03f093a06a43de8999133e263c4998a4d0b2a3a7c2408f3301061bdc420813f0d311ef606a894b12a225045268e9f008b18344e94007802e40f448b88f711de23ec4798ecf01d2020c02280068193032402688fc819301344c2893d0192002402d895f01aa1ef44a540c9809a261449e81a70192257c06a80d9129629ec1188433016925860d584fd0a0606a402f82cd05763b74261816e927b082c4e54907809a24f448389671365241e483897b123524f60268981142208ac0198f7311fa258449e80d5129524f610680d5127926064c0891b1206080c483496192da08344b049bb9376240448181fb120d1ef60d381ad0f79269e51281fd141126164d389851235274e34b8ed092bf25b4105895e931308ac2f94981930226224ddc9bb040e08044fd49bb941a07f44fe49b3946e082c4fe4967841a259a4d3c9a7143e07f450349a7840a082c4fd4989946e08145064985920607fc4804981841a080450f497b8412083448049679236081c503495982aa066a064c1ad03520914064487d831e01da3dec231015d08ce2c3823303c501363de804d1d52273a026c04d13a607ec4ac47bd809a274c4f3820912b1013627e85030f7a05c40ca819310fa259c755904d098e3aa44bd83bf148e269c4ed89e31302275c4f9804d208d259e43e87bd12ce171c4bdc075208121f63de819300e6014402a805710fa259e4c289599402272a43ec4fd0a0613141918319063e15ec3468dc104aa0b644ac89cf12f6259c5398a6d14c608e415684ab10f925ee4f7845312d625ec25482ad0bfe21f24acc9591366114c4dd47bd94021ef40d581a9134e014c0b38165057e0aec4e58989130928060168a109313171c27e850307ee130a2e1c57b0b851ef63de802b005e26044eb84f50a0612644f1848302ee1efa3dec0770e721ef402a8a1106460c644c4868d04aa0964118904e9313272c4c2c9cf03fe279a3ded04300fe01dc1ff83f500aa021c4c48a110a0613d424c84fd026e13144c28a0114061ef450281ff150d280e53381ff1405280650081ff14a126164cc81ff1309284611586d89313140c27a849909fa04dc2628a1b142a28444c487bd8952120c0bb87bca0bb095412c505b849a033a82cc5a70b81034e12280d2a09706ac0d6904aa0af0a2424d40d3835a06a402d80d2a0ab01446e350538a3a0cec33450519b0a0dda526c3e307d62932827c9df12ba035c49a4e1380c6384a523ca47209e0f241ef8a62948f291c52883d31499413e8278a66a087161401783fb2085413e1e38a86a09b06ac0d6802f0029412e0168014a093295c4ce8a3d1e5a40ec552499d941228f47b5899ca08f120c37c50458b461802043c1ab034e13d4281812d010e04aa821c42f075141060d581ad002940fe20f83e3072140f681e803b005e240281ec90b005a2802392c52906921c9237cc4a70df23a627a3c5b500c63d1a81dc28b03c1027e04f81b2a07316142c18496a06f14ac04880890a120c4c0de50358a261b6a819cdc500623ffa818c15902be0052817c473093140b62878420a05718bc31a85668daf083c06086d6a0530db429b8161039d409e2b1855b0c81409620484030b4e0f02811c513201940861b6814d0395407e29b814f0399407629b814f039d1b5e1b085ff0dad406e1b6815d03954066289900d1bae14fa80bc4610a2640346eb8540a02b02fc23081c50d82150a809c54301c21ab63568732a023162478783ab201f02a40df500d866e02640d9500b869e19c2245c47109a2122a0e3c363038d3f7e2988fde9fff14c47ff50099d160a52803c11905352c0e5818cd5040a32d2800c53120013b2608d8ec89fdf0d1c7f748c78902231a802c153033d400e2928d9ea00304647ffc34f06f93ff61a78dc5086619ca7fdcd7d0cf13fb62918fec9ff30d9c12c4ff7868619fc7ca4ff5867a0bd41c44fdb80b607c23b4cfdb0ed13fce1b1867a9fe3047400a4fef823206da36cc58703c508ee11d86d908ad3e1e2c18f870be93fb633f8dde9fd7185423e4fe98c2e3e220e3cd81038d3f9e02f81f09fcb161c0f04fe38a3e3eaa7f0c34107113f7e1a78dde9c5b14647164fdd869e06ea13cc62104f1108620584209d5f160c7574fdb8e1a122a7ecc1eb1ccd3f5e1ac86788e230cd43108666896b1c4425a4fd58b0a0eaa7e9cda10cd13f462928d7906fa00c4050810b002909e619a82790ccd3f3e292837c9f9b11dc07b4fcb8b0e07927e4cdc50a6208c46ef4fc782320a627e2c47309893f0e78b84409f83048414c4fbf88d6153a3bcc76d0e0614f2384c5351b2d1c161b186790d9736040e2469f8b620ee233ec0c30bfe115c38287090d3e1a543658779038e12b433e4fbd8cfe23b27ddc40b1f693ee62ff867a9f6f192c47346db81f606c213cc6db04f13ed633d870708ad3ece093837c901f176c4074fb18a4a3c9a7d7c64b0cf13eb627b84969f57))) (q (ReplayFast.packedGroup 6 0x321e6408c8709023182832c51720c93bae3a480291dd541ae2988fff051a19d2834c5311b8a08c433a473f8e8a1cfa833c517065e419607e81b0a0c707fc61e506182a23f6282fc369071108ce11988fca0bb0c541c44fd18b4a3f4432a505989f2028404a504f8676184a824c33b1b4522be23888aea08f098c16746bf812e1afa821c1cf00b2074281ec3450246029c0db503b80ee1d2401581b6a06f1dc44ab4f599eb22c52056c52b015940b65228aa1202308344974ef99d123be2807c47d0a1135ce38e8d7301b92f961b1895702822f92805d00b040e0804613500b95ca07ec5714fed9fda080c1008af09fdb311c1068ae4945b24bc1008a2c9fa3157c2e04fc984fe0ca26fcc0511bf13f1e6758b15040e32e27d9c209184d1afe35f871c9f5f014c0b54f8f80aa39c27b2c05503ed3bae00780b0933b1214333476f933a1dba6f3ceeb1bce07c402f84c89eb32c1c0ff8b4e9e83117c0714f3f86a60b8c1bb4f33817e2102796c3310ccd196e32d89f89e0b1b841bd4ed3878616f2768c68918b93a961978ea49d9f053c0cd4eb185e22562539c0bf14e53aae35c86129d4b3b943094305860a03826c3c0bd1b0d3a7e18b82349cc30cbc3094e2589de131270cc05100b20662700cd831bb30d5c4d74dc98dc2360c4d74dad842e0ca2084c153076e1322082c109000604125f2cd8103852aa627784ff08852a966dd871c95371a8407144a582961292546c05100f529ce6d686c694db06840cd8a6780a601ea52ec1ab04ca369250fc51d067629740d846df818e287a210ce2d0dbe1082531c123201d29766dd8d9a94af074404489e694a3017c0fa4a4d8c760a62523cdd90bbd28f6088812300291ae635c83789367149c4d94a37853624a424e45199b0a0712210c5190bb61082301c55b0c05289618e830f052d287e062801493a7274c4a04a1b852e0a6450ac03703c528361328014824f149c1cb8127092d282608880148d431a843734a07842e0952502c37d13f606f2501cdc9065127f60198f4e93f700c405949ef8d720dea4bbc26706510a764bb829c842b0ca410a856693cf073c0e880590199276e1a2827b1eb1273e01a83ac9397004c0b549c38a5e322c21981bc937f18542b349bb88da322a4dbc4091e0a10024dac05503e126ce1cb843a935f02fc0e249a784f60ca2480c52b1201108604e845d0841268e10a8f62933f02fc6c3430581720742110c3311c5a08843b78305133b1a8c1bc499986da0ca24c7c0331e7d24d61a38934931305040e1412789fe10ea056c345024e02b40df497d8a3a40324bdc2ed06f525de18e82348c3f187c39b496d846a084412e496b82320d1c0df4967868e0df2083c023020d188e1f5862282cb0f840b24963834e40da377c3df0ddd17ee00585fa91ef162447b41f980c607e24b0c5930109257e22d902c92bb0d1c7e346db869a3f2219bc3330db50b5e01282d6813f0cdc04f495786ba3eba38ec33b0e39255602d8e6092a3009c7b2494b8b1640ea388c5150e2125261f08e9e92830094796493d80a63e3a49ac52b1f6524ce1b48d9c8e43069c3904283868206ea076c28301d9172e2c485ca925300ec7a0492586863fb2490c53120150efe03183be83cf00ec0f3490b86c6360c3b8890a921f0da480e490b91f6070c3238137098d027e28d809e920f14d42a64903837a40cc059490186fa06f40448dee824b04940df48fb86c619e247bc3a50a5e4042309c51b0c2523ce1a58fd091df144c29f48af9c4a070a44cc2e106f521060e28f9301c51ef609d81c28f6313542a147598a7e1d5e70c86788ea705341b682ce8e3b14740d946f7894e2e32368c03909263f52339c5ef0ce5184e04d81b2886b10a421a850888ab11540e041f98b6a0f0429b81f9039d041e2428277020d03b607686128c4715b45b28e9e8b9700e45f245c387fa3b4a2cfc05301d6063c0b544cb827604f441843118b5a180215fc5831d4908ce49a80d512b9075600483bc82cb06043d8413f8ada0e42069c3ed010f10bc7014017806608ca003c9eb002e001a01fc3870d05005e01f8ea9002e01164e581fd139d005e75880170bfa3aa41158a1100120c8c18c8dc720b9005e3468ea9007e15ec51289a7151a2aa40fe8201142208ac0648a3d133a005c0f08a57207609bc1f08aa5008a412201fc57b1d3a013401f88fb1206245c2bd84fd06320c7c28186f5098e0b6449482ad095622ba01fc04d120600fc04389bb006e2842043c57b035613f428181a90dea064409f80d3010e00240b390590985034e150804d0af61bd4494859f1ed6240448b81ab034e00e4069812d0256249423f826f0aee1834314874d0eae193473d84a7121d04fe27e8503035237dc0b48061098500fe0268917062213d418f850311ee00fc064890101a60a74492849b090a09dc44c40d3809a1b442e3868d121e0fe449084491225032601d8a10807f013427a85030932242c01f804d0af617042b1863b0cd624b201fc03f009a245c47b8483004a240c2bd89250aea132c37686f30ea61bd4494859f0c1a3b44311868f04ee19942e58989120100fe026891707860f1c2e1890e800f27ac02681ab0352241c06481d50b0e284411580372076002400b81e104de001c01f903d1236245c47b89250ada0f7c16b84830de61ac438c87531d9e) (q (ReplayFast.packedGroup 6 0x147429e87131b3517c681c85f10cc63b5a750d0491d42070a19bc3371d421ef27e0c26305e23f028b1c5a707713d8e2f18f628ed31c443108768a2c30ccc0d8515f80b63832834c34d20d13ee61b08fb8a2bb147c48350358afa3a7233ec333206901261b1867c803f012400f4e1b9c3614fa8adcb2707b62d028acc2971e1e0a5219cc3390ccd36ee6dd8e2ca2af017c7324e3f86ae38fa8aac00f001202ba586cb0d0a81273e2da8566887310e44e75153859a130a8a8c20b03fa33c214ec29d074d44f689d913ca29f0cbc715513d964e44f45a0514d869219d2803d0070ef51d5e3ab8540a2970c541858296a2930d6471551478026003405951458a6219d28a1c3591c394506047832884cb003413281152121062e036818aa27f0f8c69249998352266251eca3d06f944ee89d8d2b0796350289ec3c9166544ee1eb83e31a3944e680c87d2a0f30cc483c45f98b0e17e289bc155208d44d670183a50d26162414d49038a6237140448902a267378414b4e938b063a4c2fc51318afa160414b512f8afe0eaa835c34920d522ee288850d117522f632588bc8ff7144c287850d0ff50a7601d829ca25b21142678848a2570d24815867482470d1c0918035036d403e132832104ce403a894c499093618e41d4512781361f3a892c5871f15200628885130a1e20023d9c7b309aa137446446278c4e30a2891c92909320a4c24b4215868a0852318c6310935201e28885130a1a201a890c8b710da027c3fa511f865e0cc44085115991a31141018c52a01334e46a783d7167133962e58296997f16141d249cf8b0a273a659c345201132b688a88348fc30cbc19683310fc12af655e8cad16d203545764cad81ae03645574b5780ae2c6e016807a961b1b040e14abd972a2d5c06d8abc8fab027404c87d4960300b454649a7850a269a57ec18f039d2bee5808b0d15fa07fc1058afa961b2c04106820315f52bf657e820519592c065808b0d03f6081c57d4b0d99ca07f458d4b01997e32cc1008b0095ff447c57f81ff04162c3257fcaff040a32c288fccd1168207f4679429d868a00d401c829ca217442c3e284cf0f81444688888bca23b099408680f6a237053c262483f8a22143c41f4a0d941a0ca2803c7030a813cb62b1855b0c753a2e74590068edf0cc43b78f2ca2331e3426c8844a22f0d5c0e2c5410d82071288ac2e11061444e3d684d91171235e288850f0a1a235a888c4cf11711ece3e284d30f65443e14c860f149b4204526510d8e06150a885c4d509b2237a54dca9b06f5272e00789caa213004400481329d5f24847578fdea20f05440f582d4a20b0b0c6f8463d8b1618f2881c52b0379440602c8166a1ef029c08b81b6a1130b1487b40cb80a24224065508b8016422a87fc193039d43f60058009019543ee0168076937f26fc28450f983f630ba87bc0f10c2e09b222bc0c108ad43ae7ff810b21d64082127c24f05b143d60f889b500be065a879c5830c8543b6297811721d90d5619882dd0e2236841aa41258a560d2c0538124a1e307fc59d4fe59f4e3f9473a81e71f3e428a877cff9071143b605481b8a1d740cc36f50e98462096a873c32b06f139062d88e4088af17fc22b50e58016004c09850e39ffe40cc0984eff9b7a3bfa339c34d0ce543861a68328a1b3149c22190d90881437e2c48640a1bb161c2f850db8026004406650d9872e11ba86bc0310255435630c847b04d91cd61ac8734a1a70fd403c50d1a03a195a867c013001a02c2755c32f1d55433685f8dbb0e213b961748ee5066d1ba66d186e888af102c22e8456a19709a416950c79b061dc48528ff30172431a864c46d16d1431e2fe8254961f183c32a46bb8b4e159a11dc36d161d083e107823a8313062435d4da38676368a862c58103c9430e11e8722a18315f42e085630c79368e3558d891b4609d46cd50bf8666145c08081b084f314740808278a17b00ac095498986b6262285dc55b0c7942e60a2826ca16f03c413650b58d5606c27a2c03b1e89418e2be863c9757003400880768c570fd42624627a0c631522a9c62b0aa6189a5bbcb77163203545d550b38b5e1802858c009025942be1a4907f0ce942b67189090a157003c00480b2a1530d8c0e150a7869218dc2948674a14b0d8c0e24deb874604a46f550a38a4e110c27f849e8ea740841228752a1434244016829492a30f0c4a84b1584062c5284fc3b5080d427610b80a31e15426e1a98372a0ef02e483b50998b0215f414d50979f1a0a6a84ac47321270e5c6f546598b66196239ac7350cf51b2e7f983630d95424614a908103c539460288e508be7161c2f9508f88e6149c1cb849682bb15842f9415782ba055c00a508d86b626ba4bbc66112ed1abe29386ae95cb2bc457281ff15c5422e00480cca113002c03b50878e9200a400780ae94c714bc1a38a62a10b183c2e4863aa10711ec2844a09865a0de20c4c6b5031117ee49a8347034e14bc3af87210bf628244b35081852a162c14c423b86c203042ff845d081608ea4ccc263133122be26888aea0ff0a5c2c38a1aa0fb13e426240dd9f26037283dc02b025941e61ac8378a0ef14dc0e9507586d20742839c52708752c3e29b816103a52c2604c8d7295f72c2457d8209161d41c628084f3093141be06d8ac29fdb3fb45738c3d040a3152836c6890e49) (ReplayFast.packedGroup 6 0x188c48f401993ca14042798497139e0a9c1d784050032197454989268033279428084f3092e273c1d7840501a642cc00c88c7124d006628084f3092e034c32e8aa712c21cf46ee801908a6254c4aa89788cbb034c463459d921217cc556859d0c4629022cec0d30a0a13cc2c58f7d131e41c44c684430b3a24fa16bc9cf13ca0ebc153840501a61414279820d121a464c2f982d70b163df44c7907111f2110c478859d8906107c46142d7921a0ebc20284f30a02463a153c747054d00060c184a700021be2153c9cf13d2279428084f3092e00b4069859722f20a9c52d82d70766270479d82a713ca034c2cb850109e6125c8bc8a5b05ae0ecc4e0802d1482080c51482cd0be63c545518f3712622a9a16bc0d30df61bfc6ee874105ae26848cd8a41040628a42f98f151546258455342a793ca14042798497075e13ec153859d0e3e04dc25484c511362794069859707661bfc3a08501075e13ec09b84c50cc20c6c19082cf0cba16ac4ad8203147e25842f98a3a92b7283c509848109d51c7e2ce82a70a0213cc24b871f13a2080c4ea48df9356080c4d6471f805a279406986630e3e237c4dc919b12fe1bac6ee873d12c2370c4de48df805a3cea38fcf3b1361167615389e50a0213cc24b859d0e3e120424289b1132246540c98f708e3f0a9c2ce84fb075e279428084c309e6125c016871f14463cec4e2471f89f60ebc28084c309e6125c51388df0406129c515459d93ca14042cb84f3092e034c1d986fd0e3e16742408a8a8b3b297c509860d055a1672153c9e522f2165c28084f3092e034c8cf895b07661bf438f8a8b0902121452f89910c1a167415082a71eca28bc2ad8f68951712a427d83af0a02130c46f495b89f60ebc4f2850109e6125c8bc919f098600b44ad8f3b138a129c44dc65f11d2237c3108481090a226c144899092b745e48cf895a944f13ec1d785010986290c5138a2e92b7279427d83af0a02130c2798497005a17cc78a8a8b1e6e24c45558a2714b124c68bc802d01a60c4c190896108a6173439e874312b6063c14c81e503be156c10e82290612177c498841f12c9256e18d832105a6256c12289b4a33f165c4f280d30b660b348cf83b31e2a0c244de845312b5467e2cb80d3233b1bfc3a085bc937317cc4dc44eb82fa1aca227c44f09d5466e0168289032a2eac098519981a616f28cbc73d12c11d1e2c58746a32b284c1018a2ea167198c8594f69806e3da282bcd8b0d012ab651d820d123d2a4e1028a28939f273c2c084f30a02170474e85a50e8e125c82b8a5f155a2a4c8c5c48111c1415e27d83af0a021694261865f2306287454a90570d05460e25388e695171404279849709f60ebc2618aa314aa2a2c5138ca2a0af0e1c1008a34939f273c527c3ff0b8d273e2c083af09f613cc280890d139e249c2e085a5092e2464261892b144f1204511c4a711bd273e2c087478cc2197c7be90710c75034e7af80d28d33197c34045598a0a13cc21e80170875034e4f480d30ab227741eb88fe8ab3034c0168559218a3d1434c8a4f14d11a6606985591e8a00b48628699079227a234cca4f14a5156606986990ab23d7c53445598ab2034c02a8a1704061d1a34cc55900aa1a641e98747040628723a3c0d3078613cc2808a4f23063dbc71190568d333d7c4f44559805a0f0c03d40d3878615645ab80d28b77141427980c91c9611022acc5592322273c529858d0c3e28841e18f6f1c063d142dd8699153116ee14585ba8d33140430e8ed5051216ee1008a388ab3273c1e183e90b76083410285591bf6284a2acc3af0cc6141419384fb09e600ec494858d1e8a45f47018f6f043a187c720826f0b5a105423f8a23141e28ac51380811d8228a43a3860d0d31034e8c8891d0b76273c486858d0c3e24148be85ad124613ec27986630a0a0c9c720892b0b220f0c01d9191123a462c48a80d3232a247c3a285cd0ab218344938081040624228cad17d0b5a248c7018415125208740698ec1123d273e4e783e307860f7c5ab8918a32717cc48f49cfa322273c48e83c316ad46462c086ba939f0f84544461f8cc619844e745dd8e86187c2ee518f924e125c463518d8cc216cc3294f71806e3dc28c5c3e5123118f6330865f051618f235dc6630cc21aea8c4c0330452396a81fc18513c9006600c8569207d461e20f8390a30b17cc4f64a239432284c50b80d3144517ce331865f0be50c4633183108be708ac2f95183946a0f4c5184a4fa3060f241e98a4ea30729941ef8a48a303060c270404f9462013c507517f8ab6194a8bec6630cc216342b3517b8ae2120420c838ca2f315b42b58a5aa2ef3dbc2348f78a0730d0c81c51658a3e459258dc055163519362c48d8c836f0d040db459d894e1674326517584fe3e228b9c58104560782832c2891ce9309e572820b040a309a0c4c0fd0312419288bc3571c5515de05f8461222d0dd629a8369039d07662bc83748047008c2bb81d880fb014c015807ca2e312f434f4fc79f8e08040fd8b06a2df10342204e4b845224a24fec22913f930f62d08e4a985330a461e81fd15cd45b601381d89ff70d647fd9078a00f401c7eb516b83f62c2a8b4c4ff09e2125a1cac5331f890dd61ba83948557120415550b1802242c28b3c33d22960e228b2c49709ee153281cc67f0ce1363628f8d8c9daf)))) (q (q (ReplayFast.packedGroup 6 0x34c32f8e0300fe021c82b902c810f00647a2831306420a64090808700fe11fc8be859101a646442d185a5054a24245188a3b146a28fc52185cd1d6e1bec52085710c1a1cda152c321063616942d482d10ab213ec28084c3120a24ac4888919054a129c45245598b52169432e82010086287451581850df115561f88f0c8aa729bc55584a7151d0e363068e991ca618a215ec01907e22d5a0eec9110892248a0b2c45909f613cc2a5801908b216ec6b588ea8033077422c801900ce17e48c88165081237ea0b2c1650bf2464400c81dd08b2156406c80db12de46244a64165803205941028a1282cb077415e801908b2156420c8205041a283c31e85548033059400c919112223e3410e8a490b02077422c855901a60b5c4c78a6b128a15cc20c819d0de21d1433186611d82188c5374165803227740b282bd83ba11642ac82d713d905960b2855313d227640ee805708b21564279850108320e3430f858b092e1d9c55382bd151d177639f917a871b27c40ee84190ad20e344e84555945213cc2808497057a28721c6c5990406198433185ad0ace162c0ee80d3071a2d9471b438d81a600945b280d3071a11fc2aa84811342466c3214555946a466c4cb455382ca077406986630cc22474491890d0b5a159c2c589270aa6021439e8ddd22f624622a9c91d0b322414222c0630ecd05960ee80d302ca24744868593088a23c439f8ee6888b077422c85592312113447a416593b2034c2f9858b088a164c2a980d303ba17742aa850109e6125c20c8569005a11642ac83210e8637747608ee70dd608744a989a103be05948cd895d016915562aa917a8bbb077420c85930ad2034c54885dd071a1cfe6ee85528bbb10642c985690b9a034c4b085dd0e7917ce222802d03c608a401681e3043a15a40ee80d30be6250c20e85fd92c21cfc76045f3805a078c10e85930ad2077406984191d821d0c2a9c73d0109111601681dd0b9a034c5298573083211140f1898f043a17cc4a644458b162a640ee8a53083211642ac84f30a022a2424b82bd890223520eec01903ba0af42a9844514d20a9c48e44458b02464448883ff1c7211145374553857a461400c80d30aa6292453485730b0217f47b5863d132629c44a086ed0b8216442d185a514de29d42e6860d0d1d17f600c8a310bfa160438fc6630cc2159a32eca310bfb16a41008a168aa70af42a945958cbe00fa2a9d19113d10af615e81dd0aa616522cec05310f9165600c89dd054e0c444914553857a00642a98a6f003242cc1028a168aa70af418889f0857b077415e859d0b2646142a985951bba17f41068643945e28d452086eb1efa26322fec1dd230a0af42c9859d0aa616546ee820d145e252451a45958b2615a40698c368aa746142b480d3186e24348c2856901a613cc2808ddd0e9e06744788229131e39d42c5891904de249c2408553092e165215ec5f90b3a164c8c2856901a617f439e8ddd0c7a0af432e890d124e06744a088f10c8623e232ec63d1bba46142b480d3040a284c514819d128224ec4c58643845241922fed1850ad246622fcc01913b916768c285690032034c2798501054e292453289610e7a37743a7819d0dd625144c982291efa39d48918a7104de12042a98595871a176c43945559bba465a222c02d0bfa034c19284fb06362c6c546807b142e25a412a80530472074c05f8822857b13ec28085b51bb6018c76e82bd098e0f02153c3f516ad07762ac81dd05ae29fa0eec2a714960064530919114fa15b4069859d03ba28cc00c8a612322190c53e41dd803229848c88a7d0aaa2a0c52580d303ba28646ed8063057a2a142228767150111162ca860d0ada17344b087370e79077600c8a610aaa2a0c1538a4b0bf20774222865c8b3b2a042ce8960888b46442228a7c8b3b1cf46ee819d0b391116102891500ae111232ec5f9232229f406989951282377439e89611b7a2a022fcd19114fa16642b680d30cc61414330832709f613cc7208f690ace2a144ca85ad0c1a25046bf8a808aab0064530919114fa162c30f863d1432080c51942a78ab20a9c4a385f90aaa29fa321c20d0406245478a8a188bf3198c32f85f88aab292c20f88da854f0064530919114fa292c06980331cea078c137858b15060a9c144855513290a9e00c8a61232229f42ac82a68bb3176434745558ada25044e98ddd0aaa30da153c03303c639d41898321146642041068915054e05922f9ca470339167611489468033167400c89e08b3b198c2f990450b3a190c20c841b0032156416b894f2312112c4b84643803215641d780d3080223122f9c44913e1167600c8a4b0b3a17cc52985810cc61984311c5a30acd17ce00c8a4b09f60c6c224844b14b225941298a1304060814517890d005a1ce487f905a8b3b112452c42d78cc6197c86e42a7823202d20cec021230d05961148e78803327944e783af01a6198432f82a7080a0064529891d00860b5c2c58f7d20e2266c32181650302120c145819d0df228e454e8201059a288216bc9cf0032294c15389e5075e101406984f30a02125c4638a988033165c15389e501a600644868205142642cc2f98a5914aa258439d8e3d1d6e0ecc52f82cd1361006616b8597139e27941d782a7080a198432f859d0032162c7be828b20e2190a00cc5f313ca165c15380191546) (q (ReplayFast.packedGroup 6 0x2405841c3a0a2070a507c36f1b39086610c8f62941726bc2308a7288cf119c2a149ff86de273a4f7c57d1bc127862ab86c112e1277635680e28093069402447bd868214947cc87bd06f927660e890431201274e26a88ee888f111c22486950eea19da3dec375138224ca386c3311fa60de234dc50d0d361c42245c48b0e1a1ef2350c6a101c9273e29a8d9d1b1e073a4e6c6ab1b1241246d48666915f04ec457470d8e1a1b124e3c2bb1369271603a80730029270604480311b1d26f60e8830b037926e614d8929214526c64f7900c935b148c29a834f06fa3e648198d9d039e02246c740438af2120c02149ab80ba0eea2e7c5cf0b5a159a4d2cc89173a036457b49a18a1a14fa22ac0bf0816117422a499b8a661b722d7c5af048e0abc0f94997806a10e41d685890ce926561de85610825264e01b8f48932300b40f249058a2224123b4c5150ed1263601783a685a739c416981f08ebb1d742ca8275041227524c5c2dd2135261e7d484c4913f18fc735849890bb227c42e85db11291d762e389e884eb00044e64273800209cc4ff8a0b04ea261a139c75d04e609dc4c6497f8ee23ee22cac59513f125e60158f2092e311842a046b986ae0cbc28986b9036525be2398496835f03f40d7496992ea36141af4965801a3a1a4aecfb91b020d7a4adc70308c2150a33cc4af18e5113e1b6814d05e23d82183c4710a1a14f439387710e1e19e433b84b1060e113a4aac35720292436642890d18e123461ac851111a1254e3448672928f144c29f8e271275251619582e906ed250e1988e7292770cbc1c642b58ada0ad2498c689192d24ae1b2892a925f0bbc702492b85de3d82493c4d92025248e1b187bc908301ac42049199eb207f41058cfc8e9f1d3c61d4911992231cc2298b96921b114c5ca490986c217fc0608fb4920b1a6c33448f986da073a20dc41b08322dba47ac357141123a66388c8109522fb246fc4a7172d23461988e28919304ec5fc48c78a260cbc88b48c584c64242461ce2706ed229e080889a914b0bbc1c4489b809e2f420dfc34f037d21f629b911a90e70cc479f483784c60bbc411c365059d1f161ac8e288e9f2be40fe8c4a8e9b325c637848317b11d1e8058c288e7f11942a047378c8e3f5a38ac4fd0a990126205845d009108ce6e382328df314cc261465d810e2fba321c533098918f61b48f808c4714d430fc5250a9918361b7901c8bfb13b41be45f9895e2d7a2f9d13b07aa0fac1f08d1e83b30f1c1e98b28804f009c0ec45df87be2cd22ecc35b161916ee6dd809e8ab30bc489b4557817e4292272c36f039d0e361ac837685af025c15ecaa520a50ad677383db16c90abe15a82ae854b156c2b085f485331cf43a1874f0bbe155c314419d80aa1c520b2c6371f81034e38490d0815b15cc0ce4087810e2fac2558c7c810f12a42538bf6809f013c5e6848117a9013e242848318d5010e01383928033148c81c400182ca278400c804f0086000434c90108033013c00c8f45010e0a2c01d80d309f60c6c19083fb16022c6c5ab807b1ede014c7e282cf11be074c46488a7028220da027c001015a006401d80d309f6013c1fd82bd00f63dbc0298fc50d32232453b84a9138d013e0218001003245f434c8aa10b5228b2021c0ad00323d14043828b1efa45f4069898d053224240218181147246442d285a907f21974521804f1ede11fc37c4299815a00647a28087051645f42c8803b01a60fec03f8b5700f63dbc0b88a3100a611fc35989ac808700647a280870516163448480431462187c2ac4043810e3df400c8f450516263448480ad0302163406986630cc2010c14c8a431d6e1be437f847f0e823de4102842f141e2ab47238961147d0a6604380191e8a0a2c2dd917c800302b400c8f45010e0a2c7be917d01a645dc23f8d8b1c060fec1fc83ed05ae00044c68a39121228c40c080430df21762000c47f0a7609bc14c820d11f2244448f818300021394495871b0b561d044b089228533266c48e8a690306010c37c8a9d0b660a92056c0d3015a362c04380191e8a0a2c51a8e0307f60fe41c640ad810e00647a282990c3a059449480d3015a11b21c6c919041a2a22056c0ad0cbe0e5c3fc88cb1dae234214cc0191e8a021c1458f7d0cc20c4c32f83211499021e00c858d09e6197c28080871ed2126c8bb82990d022a5214cc01912520874043858d1ed213cc280849b22ee3dbc1fd83f91ef2105421789e901a60a6432f8681125d0a66331866105322a8c2b482051452391c2fe8aa685330a641c389f88533197c34389a5090a2382043c019010e3dbc8bb83f90532197c3408aa0853300640438f6f07da0fec8be84fb0a020a6448489191222080c48285b30986460c49542998032021c8bb820d0cbe1a045224087803245f47a2826f01a611fc04383fb07f20fb414c8909147228d45208a310ad6010c1c685d9948616ee2d98559840a283a14cc019010e0fe41fd917d053216cc2ac820d040624122acc01922fa16cc48e82a58402288214cc019010e0fb41fc83fb1e8a0c4c190829902420a9427d850109862a2448e8a69153a061425387c4854b0064043839707da0fec23f820d09f61404261801922fa16447a2826f0cbe464c493892b123224442b4860d094e18a446c88e90bb21d32043c0191e8a0c4c19082990242) (ReplayFast.packedGroup 6 0x924082417f992a036c62d80851892007c63681fd18723dac00b917304562f5c5b8826f0516120c0c08ca9093a250437986b1020b041404c879105ea097a083c44918f9036e04288ca81870f8464a408581862bdc0bf8c39010a081c62d408582fe30e406d80c315ee02145eb8e9b054e40d45fb86f3192a32a407486b1020d05fe0618af71d7e258206dc0c315ee02145eb817f02e6316c74d8bf681873afc5ce80550186128463e40c388a63c5465240858186128c0428af70eb632544b78086810b021406185a901b62bdc27083f3085a3252270cc9501b62bdc06184a3077e16a4216c0871d3629442168c5a81b7030c25183ff0eb6325403e80868187030c06d84e115ee0ffc0ce44e1803e31b474d8bf7054e1bcc38c9035192a32a41f0817b09021382153c01f18da40d464a894919510a662258c7c81b73224061808515ee06741fb80da810b1d0c04240c38b8e0a640618c7d07e61662061c29915ee316c2d483af054e457c7068a5103e62e745fb901b02f2067c264879b01861e2a153cebf054e2e72216c9f313ea081c61c80371e9e4314121827f1b490a9e229824719490a664bc83ff07ee322406dcc7d0896021675f8b9c803f007c06d8c9e803f0a9c2e18c7d010a30e400f86ff0e8215bc1e185970b79007e2168af7054e32541e185c318fa165c549801e810b0a9c1e185c318fa165c64a859d17ee0ecc37f8741010a0a622cec42d15ee007c01c859c8b8710b457b85c307e20a9c64f474381b23222216c01f085a327c3a18c391ed6316c4f982011892264c02d8960919708046244743885a327c03381fd18923afc4e345999d7e2692216c8cb003e10b41538c95040a31242cc8c7d0b2e0f0c2c687431ed23de402f8c5b08fe13ac5fb442d840a3124033842d0e86016c4d2442d885a232e1058c38885b10b421882a707320e5c1028c4900ce007c01c87431ed2004402f819f0e9604b23a1c01f007227cc106820b18b629d461c4599854e0fb464480d9173a09147094445886211aa153c01f054e316c20e8c39041607fc57b819d189110762c68f68854f08341018af7189200bc79040bb8b2e0a9c63e401f81b6327c4f9801f15ee02ec63e841d18722a041028c48883b036c64f801f04162bda153c5990b2631242228ca48177007c57b80db193e02ec1068c5a8533032465140bb81b6327c2cb8bd7192a007c57b83eb13e6082c61c803b010232a42428f3d040a2fdc624805f14e9007e64a801f18720a6463e80db193e165c05d856f0412316c8ce80db193e165c01783b31e762fda14cc01f1872036c64f83f103fe094e6fd8c48817700bc06d8c9f07860f4c63e805700f5007e64a80db193e007c1e983e518fa0a9c644401f992a007c63e82a707e2232a00fca01194616344c78b71083a00bc0f2826f03c6087406d8c9f0ad22f5c2cb801f1912094c62d8e231952121414c80ba84a7165c2b485bd0e7a1d0c760844b194a2e7412982031891232e5008c890b1a263c7018a3f08c2232a00fc0db193e165c2c6898f16e200bc5eb83fb151a01ec5ce8053003e2fda20ec415083a380c1fd8c8894ff0fb414f47518e8a1d4206dc0db173a15fc53f8af70b860ff471c8c7d152b114c6524a7f81b62e7403380d516e23db44d249c78b5239f44d24961973a27f406a8b7081b7271c61c896115ee27f45b88a7f01b6322253fc3f90b8d09264f9820118b609244ed49c7938e3afc62449c783fe327c4b081fd15ed25860288b908e770fc403d46fb841a2bda359cc5b041230e45008ca307863c54652830907f6392c494896119122dc410e873d083a1d0c53f4309992a0f0c636830918fa165c2ee8c491e2a32943598c5b041230e45008ca312c21cf439d8ddd1c7a1bac1d98bd712de2fda359cf15194a165c359802b17ae1bac3768e3d0766114c5fb8b9d048a271a359cf371e7605c40ca8bf70d66120c5eb45dd8b2e07fc1018c3918b600b45008e231e76328c6548bf709020ecc35986fb02ee37745eb80ad05122dc41148f3886130f0c1fa8c89061231242cc81ff040630e462d8a011c46328c2ee8ca886133c542da8ca5061211345ce4a9392de0ecc5fb4a9188d241ca547c34f22892a2e1798656950b0034004816a93a719f46eb89d295070cbc7144a8180023d1a0d7c517035d264e000899283b30f540ec4a7f8ad23b0253ec3d922f5291e28f8a4692df00ac2ce492f86ca24ba2bcc51f12dd05961a4816484ef15e48b6402384ee008a4c8c5811321268e2f389a29273000449c429d997e0a7251ec347147929de18f900e93b700044ed4a7580023d724d3c001134d29ce135861a94e3360c2ab49c3869e270c7ef4a6f88ee1262461c8c30a7d29ae13481471ccd299632f90e0857b026c15e4a619af6096a52fc6ab118f1ca44b84519865e0d5c463837901ae146252dc5131aed2966199861294a70dac16c4a4d817e2c2238ac4f50e29292e07c90b49493191428f8fac948f14cc2a44a4589b226820dfc531037d29061fd849c947f14847e14a3b984e2b9462381fd186528e61ac87111b422512519c4690a9128be1998ee4945b11a42a74a2b8d12377a514c0d515f1289e86386e094472b44510c17d15dd0dce6e48372943b18dc7a84a1988da11bc1fc84428f8f14ec3e387b6942f038c35685409427076459140b1801e))) (q (q (ReplayFast.packedGroup 6 0x3d1422149a5841a2c52113c223044e0ca24c9c1190335264608b80a7036d252e04d894a92f3198470442d78a4a0b5a036c06d1e812586781816692b703f4750494b9aea1c724a4c3f9092d25060bd8bf8925710042d889b681130d1c04447078dbe427222bc4570e0e3ee20abcdd50e42044c05181570de124a609387b289d3118427447518a2215da314cec10ea218a235cca710e4d146628c86b88ea7098c3a949199256455c497442d86de283c0e781450dbd02262928f9906fa00c41b6842d0112367222dc5ff08b63eea481c45b0bfe450a056c1df1f4e02b247bc39b2049232e2428d9a904b14b4220479b8b120e923c5c32f0282070a3bcc5d11bbd1bce1b485370de618f23b6c4ab1a451cf629b903103a51bf671a8566837f0d3c39e88f70dfa06fa054c0a3015200523b3c57d0af62a3a3adc1bb061640720afc52b02be40c46f784ea8e8b1c0c0bf47438112066470c802900291cfe29b84730a56069c0e681d1137a40c418d8eda8e7b00e47878fd5151d09c61388c528e33256c37346ff8d0a325a37ec439151d1bee29b863d06d237147ff86f39382073a088c47b02b2044479146f186de1b7c0e546ed9ffa153a35fc67f0ce51ace20685668d63148c33f854c8d1f14cc748460b9bda00541d184988bfb18dc6d845e3895623ea2f0c75d0a1117761dc83bb0ab600241d445cd875215e22e2c4c50b620a7a2e1c6a312750b5e1a58d7901420df405389fe85430a8416b45bd8cae006a2d7c5230d0513ae1cf902e85af195c325801a824f0e5c275861d024e45a42eb82d71c5d168e33f8523120d16862908a328b3f14846fa459d8a6e3f120c6c06b05d606322cdc33d1c91166606080bf1049165e36f81d28b0f345c5a7820119f913a61b084e9121115ce20d856f9bae2962275c527143e366c07c876d0d7e3c62270c5e30acd12865278aee893b127416f82e3112512763d082dd0f5910b629a8157039d107e2178cbe86c30d8423085ff1c39106e287873e87671a2c6454309869e240a163c32d22910afe25584a718090aae10b80948553005409581310142440a153c03721890a661a581bc8517084412a4285862a36da13dcc05181a129c604425380760202124c32b2291086e2928e8283eb452c57e829a83e72c0c0f98cf703fa2d2a0f9c20b03fe2c420f0cfc719d6331c0fe8b2083932aec10f8b50833b24647ac8cb9040a33720bfc51112e104fe28887790e21041e2308c8a820b1a0c65340db8a221c32061cb9f14522dca056c929006e1272042cddb22a5016e296867480870b1c1608328803f005410b8e4d1ea607d200ec0610781006e00d8c9f003e31b400e83df192900ce2fe81ce803b00cc6518043003a2bda021c0431892006c64f89f313ea08341058c5b018630e200ec01d0036327c00f83088087006c64f820503fe2bdc5008c388067007400f801b193e00cc6248205008500ce00e801f0036327c0198c390416010e1848af68067007402d801f18da006c64f856d13e6010c3b38ca50b2629d40198b7116ca02b202dc01b193e316c35986fa8087006c64f89f313ea003c004805b00aa018c5ce8af718fa083462d8f5b0086088c2d78a9480873d6c0ef81e304f6156c2ae8df103e6086c157401d803e31b400d8c9f0ada27cc4fa804315ee007410682050416316c6248c39010a030c65185bd0e7a377409f80ad082a2dc40198229215629d2061c587045628440f0800b00120a1413d8ee91be2158410d82af03e102ee33582be810b006c05d8c9e808732540218c490036327c0618c390412316c0ce8bd7010a31f42cb801f18da1bac3768e3d07662fdc0c98e208187010c58d8c48810b094c021c0431872006c64f801f18da2d5c63e85dd1929010e00d81ff193d00962b285f48037006c57b804317ae00940ca807f00362bdc0218bd7005600940ca8739173a0ffc1fb8299191100960128c39010a030c6244043810a31240128c390086030e0fd8c5a80870214624802518723d7c00d8af7003e31b464a80430dda38f42e383ff07ee322463e844b187a2e742518087089201440c98ca51e762eac7778167049a002c15b81c913cd009664a801b15ee030c01285a3194a006c57b8f35020d009600d8af71e6a31f40168f5f010a312400f8c6d0b8a0ffc64480251ed6388c5eb8ca912821bb471e8c3d0896021c5ce81930e7100962e2801b15ee3cd463e8f5f010a312400f8c6d18b6009425184c9187a1bf438c80db12de2f5a06dc4832301009662d801b15ee0ffc6448f5f003e31b406d8bd7004a060c0828ca908c20aaa082cc89003e31b400d8af71f1a08747af89fd1402106c65182a90ae61bc43a28ec11d96329206dcc5b010a312400d8af71e6a31f42d08f8d13220d147af801f18da27d47be8ca9090213ac5fb859f127a1c8c4cc40c3949e322200dc01f18da030c0428c49003607f47c18c388037021462480db18b6006c7b581fd1871006e06d8c5b194a05fc65185cd003e31b42b980851892166c64a8bd7003607f437686f118721a3c3a289fd0c162dc420f810519520a2c4a59063043a19942f04105810a312464a801f18da05fc651857317ae006c0fe8c3913fa2dc420f86f30d621bc43a28ca50c3a12740828f9d043a3b02082c9fd16e20214624801f18da32540c080d5173a120c06d8c5b04de) (ReplayFast.packedGroup 6 0x3f1250ec5110a262042505cdfb1f520b5244fc89f093527d60d085cb080926f661789bd163207f467049bd840e45aa4a9c0cf0da316645cf46278c4e1b441018fb28da330cc0fd8c468b0f161c3688b21040a33aa465cc2f119608240fd8cf09197342c0ff8ce09137320c6288203188505b60b68acb15ce060c577489398a62bbc1008c44910b156c5e445198a06146243ecc5115da080462144879136324c2438c628fd332341018c448fcf06ac6fe47bb8a22143c3dd47e580a640ea053c473014d146628090d50651088e000833f04463e120d9c33506661fda089c3eb07be2c92013c3b30366044c39280270fc9044e1d9851902261f943398c97100e25c439486ab1b1222e43fa88c1119641223f2c3b30a76146444289ba8fa314a450e47b988da32023bcc401005e101a23fc3451b550ece29d868882c7058c0ad84cc853b0e942c4829c852711cc26180611d21009e20a847308fe06cc137821d0a761a2c1d9908f072e31bc0139093052630ea28cc5190e6f0cbc28989f48a33044c40643518a5a44aa0d9ca750ef214641a881130e6e144c19989710e521aac8b081b301f2425453847798a320d4439b851312e21ca43558aba8e6f044c1a887f48a33224c1a8ca7502260d4439b85130a321de43dc89710e521aac7308d6f01f2425441e47b98a2614644b887290d5642fc42247798a3220b239bc7370656267c3ec47378a761f442bb85110a1e1fa44a987e486a329d41a8851312e21c9c39487710d5639846b780f90ef211cc84a88970cfa1cdc3dc477986a2144c4b887290d56398439986a30a76227485f877912a623523bcc6ab217e296447243518a6e06a4089853b06a211cc3f3865f069a14a428489bd10fa3a042d886890ef204d24ded02913791f9e239853b0d0a282c74086470fce144440847e795fa25c21a8c1130fce2bdc29d868914160d4433987fb1d0225c43238afd8e4e1dc47eb4af7900e25c43948d89100a1c4440847e782261f9a39bc7371d012b962868804957742fc45c4aa5954a213a555c5110a261fda3f9c5130a1a1fca553c0ab099929d629d846f08c229d21a8c34d09de11e433883511bbd17160a785370b8a3a021d9c4610a7611bc1d94aa38a26143c3ff4a71916e026c3fa4a0ba0520bec24e8c5c93bb00bc72749d98356420a4dec2fb093a3b42266c4cd014a00524d2c0d516d5262e6b5854092eb0d2c1be45e58bca3ddc54748918122104a24ec891093a228a448c49d1121258e0b1815b00291f066b587c091231e941748890924f224c46086211171221623288b48f831a2c4dd47a184da158c0fb479d89de3d523ccc55b0b4a0eb420245ed84c60b622f3c5ed0bce159a3c6ce8f0809133626680148e8b3f2c4de474386b2251239fd0c51e8a1012368c9a50b0d10f621e86d10881150e4ee85428dff00047e4459786de165a356cf451eae125a295c5430d5a0392266ce4d1e15116e195898a86c3054c55143518bd6190214cc153098a015c0cc4113822627842858299012e0d8c505415984d22992053c34b09de11ec14c837d014e04c2092c05721a5044e0898743106a049449a91191af620e429f87330d46069c29d878d1ad220c40ac865f1b4e13a441341598d0a213c4fc89751b4e209a092c8351af60d6441e8a710f1a251441641138e86056481485371af60d2c0d384730a5624d408981250e7e27644b1837d0552363c18d805d0a12133420985650ac219520acc3510a6e1d0c1b08159207a2ab43a2845b1576371404b80a12062073405c8aa708c2249a22dcaad09d21e72171c3310a2245220acd0290a6e0b8c0ac88a085c70bec29d86650d0a31743d082e311210d861a890290e8614ec13782fb08b61bfc8198aad06c11bfe13782fb0d0a317417482dd0f4d116e13786650d0a18fc62e8cab05d21f021a8c45b0a6e35ec1a581250e7e2764556835088b714dc3a18d7b0dfe23046e2903301422ab481881cf039a0d461a880b908b51bfe889853b0cca1bfa0accfff1b8a40cc87180dd01422ab40ac436184de14dc6bd83611ffe371487180dd014205660ac8aaa86c3235c1b08ae509d222121b0c32b06b22b941b082e909b2230a1b0c3610f312b96195846522912ab629b836f03a2073c0ac86de955703340e648398a1a143c41c474390960d2c0dd8d7b203a294480f835101721d0c2308aa70a1a116c5568aab20022aee274888e955b0cac715445b916e116c44147438a761994342901f14a2053c1a581bb155a044408c87431fdd2ab655386650c7e32ac3108aab89d221ea553c4e911112a96422862110592a8e0a48014954300544e290048f8318843e0473f824a1cfa54cc6ed1f0d009619480ed1f122a3c2af802481bb00440048130817b0d7c05e80dc952b442c6404a5383da294a549c469072e100a4d6c36f135928be28d8a2e9503442c64b4a5b86b2296a4e1c689138529d63448c8a94e3389c20d46599d66185c32c45c38e521ccc6d185c294b3368c49d47138e2625c2528c36f04220d2c4f980330de21b7c252905903a100ce0a2810b006528ce19981b2945314842a284690bc1287e029816e93ff00bc0d0494b8bae2aa2060c0c1129527f61858a5693eb11848a447458e8a41e24f9c34b21ed1d163a286e6938f02a46ea46c192e21b0484649c18a2215043898e2c937b)) (q (ReplayFast.packedGroup 6 0x4461b7811114c61b7c84e873c8f971f2c3db492997d62fdc22c84a30a7e1f34494878697ef15045f5c5110f99110e19e84429013128c4044bd7827a20c2540c53b0d121c9454047b58d721ed25e6c5110a1a23923edc5110a261f6a3ebc5130a1a1f5a423c5110a1a211a3d5c6b90f552f2617881550ca20b542da84c885a70b4c41b49438a22250a3bbc7770c961a742234bc78ac642ea1afcd8906be225a136c61904d92e86394889a92971c74829809712952e7626a87ac972b3d3c3a344478a26068c23884cf060e111c25849b9899e4062445c4cf10091bce32587ee837b009c2978f270de606f2334cd890d560cec38e90490cd2025c07c85d713711e8e4ab87a28f27222c150887e813f027c3c94ae58a5a18dc8538473086a378a404c8b112ae2022541c4e91119277e29685ef13bd1dbe2898ae48c5312bc63f45718e06226a06dc3590a22234417184cf08ca0cc41bc876f01b61b843b885711ff619ec324862889bb144c541446789ba119a305c5270c152dce1028ba096e3051c86546b3887e381c1d086b2961f044c5874b65861a3caa5afc30d01ed2d46006800902dd2ca65948b51041207ec67b4b5199aa080c65a4b299a2633040ff8ce696232d445948203041a2c42594ccf704022d2a089cb29022624c2594c3d907ca0f9c5944b519a262c741028ce695972f445e3817b15952cee59d900907a62cc2587d15b16712c0601c83a895fb01840b34aa785a60b3a548c19f051a06622cec657161e16c42ce4a5780be067a515c269021e3f3250cc2ef04c644c42e08e9d0b4a24ba509c637211d277e1a48a2a93b708640f6902a84a30ca412882d8831313440c444eb802a37b427549d98cd641fa4e6c10d1fe127062988d9f1fba3f7c7c389208f4b192c3d241db83b600524ddc51f0935257e19d89cc8eff0b843d24675861e085c50245eb85ba1dfa2bec34d0bd615f433a49319a4e353c1f08b3a8f730a843d2415984220dac0ac479fa27a17cc50941018f021ea4080879e8e6310242d384028e1b1cc43d644e786ae1c3209ec4d506ba192c09e84e70eb11ae635c84d50a7635ac3dc47b18a5218dc85744b588c21ec209ec957027a12d2452c33d11491ae601386b911b122f623689de8c270bbc78e43038606184a435c257019d1e3610b88a08e031f9c09846fb8a7624c235cc0270a76239c26a84650f7112d632584b4882f105c24445ff804e239a2fac8bd1145150e4ab8830883717fc413430588c20b1a04ec06b0a85009e46d84650bea143c01382c700ee1e32013cd6b0d7226ec0138305013a106c39487010d721bec29d86891fbe175c4af43058df601dc435402780ee14ec05a8027013a4322013c077004e1ae41b787df08361cb4354853701360c124ddc53b0d0226ea2fad0290d7117462e885f493431f1c2a0481d88ca27022edc81d0bb621324c9c35914111ae620d86b9109522861b58e4886bf2284716885e841f276400a4027841e1194013835f13262704447499386be01dc429497f8f2e136443a4953813a449a2e9c5d308251f2e3ca8e2d0f951f8e08a81290029009e232802686bf143c4a98540804f0d7c01380770a1e1bec2a089530fc6405c429495392fe1c9a1afc50f0a821c9c6c1835e8ba7174c19444eb8a5213aa1afc84b06be22323c5c35b0f151bfe14786fe92070bd44c9489b899e26822cdc3650b350a8625182a091070e5c54841b3865606ca440c07711cd0146028874883870d5c0e14307899e0c1a437c0950029009e230802690cf144c19788c2904b13644024027804e083e2748886804f083c412850f058e009c4294825841e143c48147e98e521aac890420f841e220401386d710cd083e4418027041e21b23c6c86f08361ccc35187971ad2219224fc637093d1b461c3889a88870d9445242fd805e0eb203bc02704ae0bf406780770da10bf617e8027121e37e431e42fd804e01dc17e890f019e243c36842fd80ee254c0138077067e0da431e838906d206a48148fdb05fa276c3a741f18bfe22320b1cafd099100f60c98191007a0d8203bc02704ae009c0b18077104a14ec340890f019e11b42218db1070e07c40cf819b07ea01cc7be84c91ce2189a0f8c46d02aa054c0a48de7099a01d450c4163904a01dc013853b070e0e040b180cf1bf214dc821902903e22864340416388da0e041c3863d14ae034434089a30fd2384c0b1878d00aa39c4264478d9b6213242d98ec70f19058e70985ef02c6397c055839b15523b0c6e847e988da36c450c83ff0fd2189c0048053208e3d5a52bc3870d02379c23685ef14320fec1fa83ff1df2189c1148aa920fa374250cc46d0a5a36c42f787471fda08a42488a191d8e3b123f4c3ff21f6189a250cc53188a1fa410084a0888714b46d885ef07e60fe476381091d8a13242218149154d279e81385c0904b009c29d8b01019e14dc1b4890f1bf2279c52b902901223f6c1c3887d0e8e35ac11588250d012c860bc8c1a96032c040134b1b89da3a5258ac4ef09da1312586c407080615fc3b24b03988643e462845c98abe172203bc0270a760e1c1c085c708de11846288c831606033c8458537121e410c03b8b09841a2bb2581c53b004e11bc580c4610c7a16645ca4afd88f2195257bc47314ea29c403c4abb8426025253ac02f00561262538c05300ae) (ReplayFast.packedGroup 6 0x109a0f0c12920020bd447382f105b60784106c1030e49078610681e10fe614fc3938d831312228a0f0c35703c20dec43386e70ae21fb2106c7d70a7e1ccc351837b04190436094800d05ea0bc416d80f7021a24d450e84270aee127e36088a2884f1f6441a89b1103d083689c881483c326246c18f04838b118405f81c4824705040e1410d91ce0434267912d22221d44472410d821a048c4aa88ba8247043429f87270e66360c35189890246228a086c8470a7e1ccc35181231069003607b81290a76067c0d0810d023a0784340865f069212b400681530c6a07dc2ad85a9142a39da0f0c1290342046408e8d99033e325c57c8c5d03c2127c1068426893f0dac0aa88a5093d12b61319061060a2732228cde1143500360b7800d00be2e52213c6d919410c160d6878c8247048c1bd42e1a122078c74541d19fde1d7c8a390ab02dd003673b8fed00be05bc0fb800d1ea5048e65682e1128622ca07bc45106de04a407b9001068e1d7c7f781bb0232367c27681d11cb6048c80e88d70a761a1464b874d22220c1443a40f786de04a42138263029a113c17890611cce07b480e8d97204213dc06289cd032e03dc378802d1d9a0a6a213c36f02524074213449f91ce444444584cf08a70d642898d7710e9114609482f50ea604a41b78ff50a761144800868088a304a4487842791ce0d4615087ef202e2192094c09d150604a429d8351084e095c32d8da70f8e22f21a8c12900ee2a0c29d83510cb6109c6d389f7025214ec34585fd2216278a213c129013a1ee44404351825207be12b8a82813b1ae409483451506084404e853b06a21a0412b8427110201dc32d81ef13ee2282213c53b1506027409486b906a21a0412b83450422220432d89f711422f5a1a8c25713bd06960d2853f0e4e360c1b18e1b0eb2429485484ad08a23ca2146c363202909061968878825304a412086b90f7626843948d890f950906094802715020d2432f8129004e0274541824104c60bbc3d8910b13c6166c2fd821712ca42b40598dc4848317fc35c87b8813f009c3da809f0f0904b66ed879f1ec904a6094812d048212844738107211e4254148828d21de097a120c12d192d0866722910083df05a446487b8825b04a429d85870d0204b41c387b104c607bc47384d50f7104b629d86810252161c04e83870f62098c0f788e702d204b20f7c53b0d02284c237846100fe171c6288b09190504a612f81292216325c0f782ef04c60274094853b0a72442c19e8a830d321a044ec89e30bf62594856849f08c237542138a9483df04a4473809d02d2442c096cbef09961ee2094c351025a07bc53181a715060d9c0948245047e1ce43a781e0825304b409481ef0a5e069c5418367067a42741c489f91e4e2e7c51e827d076e090463f8453194d07be5f58c96825b2a0c04e853b0d020e1c296812d048a093487e82190e721efc3a3412d8a761a042968387150604b40d3909d1baa28f404b81ef0a560d4604e9119017e17ca0f7c367067a091c11e81ef06a114ae449806708c214aa31acb951fd904b629d86810a5a0e1c34c8a83013a2fac31a8783025a091c79b82190f7e39dc75485a922551efe50881e30ab644aa096c367067a224c5d5812d21220c7412a89c91b7a078c31346358a5a098c85786350c5e1efc12389da8f7f098c1b3833d125e19444f18a028f0700242308e890f06376c0fb879f8b6613223c1c893005a2c0c527862686a325dc10c83508be7027488c836313c21184420850d0f7d04a629d81288bbf144c287878283b344f43cf85f303b2177a3f1c3d11a811d3e4d3874e8df72d1c56e84af1665041e29d846f020d1b6602f8e0e8c7b306c2578d388b0f41b4342411185421fc204ec111013a128464b41e18b0e3d3c0f045fb84c60cf46f88836894313543e4412988de11846aa411182522a0c12281110a7611b435c87c70d120e1c12b86d116063e3443e449f8a623b8c5474129822202742518a830a761a24340833d070e095c7928d6b08da2a5449a87b104ca02d41318faf1579044629d86890a761a6404e84a315060dbc0d4833d0bf6044406280c7047e0e1c50681cf09ee13b434084a102520e8c24f44a19506442c23084a1190117ee29d8699013a128c541836f0352044406280c7047e0cf4506859b150905ae69684af182104461c38f251506095c088853b02d6098c3d8868082d702742518a8304ae0cf4088826502d6017c49a9155150a3ebc29d907509f2436436c87468223044404e84a322162b92088c3871e4a0274251910b0a762a0c34c846f04ae06a4088859b0482430c70b891082232e5c77781110bf637540308431080a272448841119dde2bbc4e58a85015e269204ec5ff11ce14ec31e809d08c21a04645409d82220cf40de8881150614ec22c8c0901720314063846f0df62fac04e87c88df7425437d8c0c8c7b06a429b8a83022222045fb863d018a031c3f1833d037a2fac572c46119011f8e32f87e315c9303608a801486a30d442f4856697ef2fdc604c63d02212fde29d846f1426044419e81bd11022fac64b833d037a2a0c5f58387094309142504beb92fe405c412c8250f0d058e0b184c48e7b085c78541118f922a0c473853b004e2ab4088868b192e136447086fb88e637aa088ca830a76009c088807720da1bec412901712fd))))) (q (q (q (ReplayFast.packedGroup 6 0x2a0c528825710690c1e3b883068adf14ac2b789e10a22143c46e89e106c6143c2b290011ad615c487388948ae31b8437381d1221915be541802504ae278428788b48acb220401245438f1242fc3e141bd921e06f229ec72902fd143628690be8a7314ec4e141db868a0bc4182840f04c63c7483081da8a5b114c2a043398e520e5c19c452b9af60092063caa30fea031c45b451d8f5a1fd445c8025217e2204286c6ab174113ae012878f20321e02274d01710f1134e12b802486a30d4414244b195fe12ac5698bff040a2fea256c6f31015127e253801a838302fc0708f93038111b6029816688cb119441d41b99cea3e7c0dc4271986209c45e841cb87763e5c02e81ca88b712940e64127913a236c4768127219a2382229c3330e521ba43994447829e0662213c83514b2213a019c0330c15103e17884ac81ef147407b4027804e1eaa1d9c33d14310d7e25185f486a346341a841bd868206f2113c001044d0b1e1ad85de82b306ac0ac426d843a0b1a04ec171013903d607a826c86b705c435c4351863a19621a4c5b10f310cee1d9867286731aac6c4833a83630d24289800d1026206c40b833312e20ce484a402583620094163881f0693144c4f0433b9296257a163d017036306c4163828310190ce65258728866327146c98014858f238401282c710950c1e2a18848858f14344f041b1917e0094163881f03620cac4cf42c7841a0b1a170c35911850b1e012884a8483051c51540c788ca031a106c1e111e900ce0d6803283a3360c3b885e32151048e16e8122838704cc0d58e6c821f053485c40338a4e1424207860a804b00cc0e880250066239c29b814f1d221d6c08781c308c220043238541200e1fa20e1c0250066239c0e1810f8066043c0e8c90f11cd070e29b814f1d2211cc26281a90cbe14a475d81c3047628ac2e2805d012213aa0e1c537029e3a440d48473098a14a432f8ebb0b6219542b284130122407a087c03311ce40a4012803311ce14dc0a78e9108e6167476a811f021e165c12d40c78ade1502019c0250a7600cc0638fdd05061f02063c033016a14ec2368d6b101a35c45b44033804a031c141803304b5031e012835104b205346cb9021145613dc06380c50c15065e60e8d53095234f209fc4d311990096012813f05c21b5c4444025827e065c019802510ea108446a4025827e065c00688e50066009209fca830386183447381d1041a0b1c23084cf0a1a14f409f87270ee2255c46083070c8e22cc0a6824120410b1e267850d08c21a6c1638878841b133c286800d08c214f41af872883a3065c0e1800d0049070e0cb8a83006743b401981450e0e1292019c36f0de2073c085803309ee2d7a012c36f0352197c7ff853121d60d3c5028217004906c6006885e832f065c48781d10386114c1984197841a07440e183310a26003480b846112e221c442c87270e520ccc3b886ab12ae06c443180f9029a0bcc81081970172019c50b4331a02e21a2170c4e910a108360e881c308a5074640281c38a1a074410682e115060ce419881c3029a4084120864711ce226c393870f088d0ce6006890f202e215a0e1c00d0386405c42d41c3801a133c80c81c310a90cc600688e71372215a106c1d10a1a0834170ca5f217d08361ac850d001a35dc42f41d184b21834473850d0c1a07441a8820d0fea143430681d10a7e053481084710e4e1c3c3b882410c8e19dc2588449060d0906179824505a908363ef853f0e661a8c4c941c592ae35f422d41c38eee255a0dbc11d00ea0682006c00d150503de19d86ab1b1226740d8400d825200340db80f702421c948538637224a040c14d40f7825206dc8008129001a06dc32f8349038603dc3b781c50a590746445880a81ef003403380f7103e1f6404c90230d7a1aa423080e48387098c1788240836f06dc49a8129036e04840e181d1117e0bd451b861d041a405c408420d8a221c4c19c41d1838607444368331143a14b20e8c1b7038603dc09487db102a1f3c41082f5041a231a0dbc1c3001a03dc094853b0a560d1c08c842706b614e424f82f506ce367c3af81b712060e2427784ed0052074404282e1213235ac23686d0893f22ec24f45398252213c3af881d10790d6e094800d0a56109c07b881f10f2219428886c0838b071480b835b0fdd14b63608864866304a4006853b06621a644fc452b8a56201c4f0452b81ee212a106c6ab1b121c74106810d0c3a19a2213c119068e098c17890a086630bd419e8263048312b4850420d9b360ce43e741c3838624d41068bcd0aed08361b880f7038604a43af820c83871f844cf81c283c3380437041c381ee1f6452d881e821b254c3ea8818801b0784094800d05ea0bc408681c30fa20904451835b20021fcc0e24241825204340e187d120021dbc2bb81e1825204340e187d12002003417a82db01ee1f5c21341c38252003417882f505b603dc0f081191b3e1d7c0cc850b026e08340e188a308c217620e1c1c306620902106c83d109e20d4110881e83c304a400682f105ea0b6c0f0820d0242066409b852b155614b436090170fd514b636088608a571f840e1420d83c204a400682f105ea201c24f88070aed0786094800d05ea0b6c07b852a821b04a400682f105ea0b6c07b88e7021a40040f0852b041a133c44591110f1622b2295c7d90a26) (q (ReplayFast.packedGroup 6 0x38043b140559d9206ec08d8241015205440cc805516c90126446884b117e01b411b82831af6238428a804911b501b6446806d10960cac6c3406d804e22fc03b806d11d901de45f802700ee223c45f802700ee115c46e40778cfe1b6c4e0406d8cfe1bb2013c00d11d50096131833f1f2a0bcc78e819b0342088c0a8904a801b003401281290aca01b44ab877d0d462262006c025001a04a45418257042201dc013836f013a027c2b2409d868a26640a682f1089e46348234027804a04a42b28027013a15da062cbe51161027601281290aca2f94036c8b1004f2a0c012800d042204a412b83450a76009c34389f713f22282013c65f02b2076a012c89d004e01b401281350a26040404e888111ce031c2938110813b144c04e84a309aa442c3d987cd0a4e0ce4494402581b6009c0368025026a144c06281010a4e041c44088e7022311cc274895f0a79041e04e84d5173a24a42e187cc82030d6c0de40c580da159409a8513004e031420a88bf11da04fc093835908b214b2062c513131622fc1ac845311d9009603680c5004a444c8858a5b00ee25fa012c06d018a009c012856500ee133c88888e506b2114c0bf40c5813a20944458564804f009c0628881026a144c0808a5f0cf9040680b8794818f02745f540c5804e1284036402781b6009c06280c70aca071445840c5804e0314063c49d02c10316012856500ee027e1af85bc804f027c09a806d0e6e2e744739029173a220488980270a761a2408383c3202e06c204fc025026a027c19d83590a2635ac8a7409f804a027419d80c680db031409e811100da144c29f87290d5619f411d85130a7e1ca4355867d0e4e1dc404e809f1b46251c27587a31101027e3d787a705ba251a036c101018a04f40af81570a2214fc39486ab013e0cd46c486670c3a239c847872b0d6a1cb43548a8302320d9c088809d0fde1e1c0e987f905be062c09b907700d9057e062813d02ae144429f87270ee202744044157813a204208cc111013a06cc08c85110a7e1ccc35187f5013a055c1c64119813a1e2408c87f682232a0c01282570aca044447787270ee2255c394815f1b46251c451415f8aca044447787270ee2255c45941118aca02740af8565013a04420afc5110a7e1c9c3b88808827b04f40af8249034a1444080813d02be14fc3948d89013a1e1c19a81ef0fbe0d6c33384610c3a1cac35a8fe500d6075c0c68ae3185e03e4520807e83a7027414687d8834b0274062881082bf036c09ec1a5027a057c289853f0e521aac33e87ac834b04f40af813d02020314289856511de1ca4355916101f228cc04b87330d4636245418241013a06cc1b5853b049e24146cd85d7018e187485181a50746109c36f814d03a613e486c424f818a230209ec0c5013a04f4468881082c314ec17d8ed0818b03140b081350493144c29f87290d5619f411dd01903de1e5a0b0c0c5013a058411d85130a7e1ca439986ab0d4619f412484ea8477031409e8359013a1e1c38c894482c3031419d835b02c206f62b987b682c302741ad82c702c21e02062ca83004a04d412b8025067603140afc35909b904d604e880c8203027409a8807150614fc39487330d561a8c0af867d22c242fc0de85431b4625f449d879104ae04020dec09d026a201c0af833301b606f417382e0837b027409a88070a7e1ca4355815f0cfa14720afc09d100a04d404e869b1021055e17485ea826b04d40ab88810aca144c29f87290d5619f485f90190f2104d609a832b02bd05861ac832b1c51057e04e876f0f8904d609a815713a614343d4901903de1e420abc135013a04bc04e880502ae03fc5e84157813a1e1a09ec09d0fe904d6541813509a60cec0124135813a1fec29f87330d4604d41ac90e6813f0d6c04e85651102027a09ac0c501b60d6c3e440db89a62a0a062c0c7013b031406d809d1139046638c8742818b04d409e811901b60d6c54181570e861b8437387710e063f5c3238161037a0314233815f08c20b8c467415f8a6e057c74840c5818a42720dec4610a821444426416181b60d6c230811906e214e209ac11901b61d0c3738703148a04d40bf88e2826b036c08c87430dce1c0c5228157027a02741ad817115060dc44218537026a05820abc0db02321d0c3738703096a239a09ec11906ae036c174832b06e5046645f80db0232135447381bd109611841b180bf1081046645f80db023222c409e88e7037a212c1ae901482332a0c08c80db06b622fc0ab823a8233036c08c84d911c1046645f834115060d9c06d835b0a5e02740b8823b1e4e1c840988e631e4a073c27d811884770a34425416188c214bc0d3853b0d120bec24e89211fbe343481385831eee109437e4135847605841a7836b0a5e069c29d868912423f7c7bb90270bd204d4320826b049e25e20abc34102ad09261ac8a090f2d036e06d87c8823308fc3f340db8ade14ac2b88a83004a29442b2850f01b620fc1ac84650eae192c45840db849215c42b28a83004a29442878211069609b408c80db105d04660d381188a1f161c124857106b20dc4541802514a214ec23285970a1e20e483688288b2f2a0c0128a510aca1d5c32588308b0f092432f8a83004a29440d38da7105509262b88a83004a294423282490a1e20ea08cc11905e23c7400088a08aef0a844184571804a) (ReplayFast.packedGroup 6 0x4fe09f8bf082470f0c091439387860e4a1c8c3c307210f861f088cc87c70f8c46643df87be2332037c06f119901a603488cc88c7118c46643dd87ba23321edc3db11990f9e1f388cc87d7135c46643d787ae23321eac3d511990f4e1e988cc87a30f4446643cf879e23321e6c3cd11990f2e1e588cc87930f2446643c7878e23321e2c3c511990fa61f588cc87cb0fa4466435187ca233218fc31f06a109b613684be85a70bbc16944d9842219d2054c96b0151046e294811a82c30c4c0b0414b8afe052a26ac467229909461b5825089a7002447b42158e3e08521eccf0d22c60192185c3d9119905f60be830a899f136c466414988e60a4c74881490065071e0e38ff284db09b460f84af1ab1021e043865c897f30646a084ab1a9112d62e985088943101416384690b950cee299833a88bf117c466449d8aa23a0a241c4b9097e10d2031c5b500c614cc1e0440796ee101c8378b588843014c7d78db502cd10260d0816d0f910cce0cc842085b3140c27f8ebb09720b620c2c33300c905f60be818516410196032840911990ba644e82e9117d05f659c817d15b5119e291802688cb13fc23d8abb002911860008e031ede108c35743b18762233211bc2370efe1eb2203c0d901ae2ac2038c07111990b1e20382c688b70c7430d42c7858e2332229c06119ad07660ec88cc8153374c05441db94ba076a227c44b18f110b62e48dc0884f433c86b4305860a4392212cb1309562b52210c1730f91105e27c854c874f12a463d438d9ede45621bec3a90c9a0e9a169c26306ca0b4a1bcc33d0c250dce28d870b01fa134423884170d290b9644e88ed0c422382170c09306510b7e26587a4858f0b1c17082df05ca2cca1afcfb711610d762af917e86b72f1c76643558e3e280a1a7c34f0b9903fe07d80fe869f15e401c8d8c82ef2b7c0bb8acc86773bcc2a643398672305c680817916650ce619c8c0502f62c5a19cc17d030a2b620a0c48302810cd62f484e08667170439885c685db0bb445f430b980e2c640bd8d0885cf0b9c5628ba703fa2e8a173c2e7158207fc55f42e784162dca172c2e1079e2d02171cc2f22a243c458542e1858e0b7c1f283cd16690b7e1f483e70fc50b1e59d900907d60f5469d42bf8c061d92117c22f06510a566488af502f62fca146cbf3192205f462c428989de3d2a143c2bf1a0d09b625384a91845093e67481ff024d09261858e9e8477148c2be423785da0b94451422191a6192c45441ef830a2fba0b9cacb03de05cc0c08bee83df2bbc0bb8ad083d739ec030902480b73f541d3860700b5075e2788f1683a71e7474141d180863f9a07fc0ff10050716239847b026106f629986b083770fd43b041b9804e3ef445f41b38a9e16bc2a541b18a3e15320d2cf6514ae07da0c6c0f5065105762ad815c8317065414341838bb620ea0bfc7dd101e1ff20b0c32100020a520afc2890371055e3de8026829b0ffc235414b87fa00bc1d5413583060032011c48500461b3409a414187be373c375413f991a12a463a413d8276256a006c00d0ddd04d600684de82470034271411b824218dc24d41198232046c09181ff181612a468141298412080c65b412799f233640fd8d148247337c2548c008237343c0ff8ce2823332f45fe8cba82272be44a08c96822314946cf80a8821314cc2cf41078122124a080c52512cd036e7cb83bb1e1a44240cc4087810e19e400d40c7872e26cc33584968153004412f409d88623dea032cb0f0226019449883dd1a5501961f4913e8023027412b809d132235ec00c88e7121e009c2928e8311e611ac00c88e702a600440078109076e01cc55080cf1dda019204ec027013a149400c88e70a66027e341854c813b0064473802711e60d2c29289f31af606ec6bc8e830a66265c2f2865f001e006447381a708d6104c08483b700e60d242028767137d006600c9003004d01de4178813084220a200cc019113901b629a842c80ab063c167404986523e243d08dbf0509006602a82830092009c00c8fb101f21ef4476884b11c211c4388876903a21d8a00cc2830cfe249400c825715310156013805500ee1994341809d0c4602a419a806c813b01dc332868300aa009c45189570eea1dec6c486c90e2222e48ae8989106901de02a8027013a01dc02489ad013e02a60e28830813f0cac036409d80aa009c02488c1114626b44ab88350ef6050436490a880db048c4584055804e1c2442588bf004e097c195804906d6084447981eb06ae289c1bc40498092009c801887b004e400c02480550dae217a02ad0031af6115c44b404980aa01b40138049013a046c444405580da009c024870900aa1c443b1903710fd01b6024802700da1ef412d409d8a4a14d43b989fd06f901b60248055004e1ef438485350cca09bc6bd88f31be627cc007814b08b60174036809d038a22b204ec35508ae22aa036c4a30cae18fc493835f184a35342548d5e80ab0124013870900da015403bc1c51165015602487bd00a901b602480270f7a230402aca6100921ef412d8fff021637147ee85250cbe128c29a826f034e179405084130a1211f43089068809301544138049108a37cc36b881e80930154036804906b21c443b18771083619ea02ac04900da0cd425180771be6361c3c9885304423fec443864700a901de4b488890e22))) (q (ReplayFast.packedGroup 6 0xcd455480290266145214cc15503322a442e38f0f2212409c1de81d88483009c29985230a9611ac3ae8155048211cc3478fc50c5a18cc01986511f52159c2df8299081a12542b886ae866b009c3ae815503772a440dd8eb0835f009c7f1833505e206bc31f43359d720554271415b82b63eac0aa82f11416056c74184c90c9e2f2423583350a861a0a19ac33509a906ee0aa853305e2282c26284ff0992138c5e482911d46103c17880d11f1e411c41b83170d06175481541af8a463eaa0d1ce850a66055417983951d22067c2d881ba80f3014c03c40fda0060042010c4d10a2e03f423881a302760d8c4918337115e122c36186c50c921aac38586b50d3a06bc244818709660dcc2ba802107960e4434b8624827b0d8c09e424f849e33121bcc26305de0cf46728378877f0efc26044b585c212d20b3c1a7067a0d94131859b1d2e022c50240b18162433c0b340798a3e01e457b8a8488c7118c46d45db86ae3aaa2ecca250b35174e2e98d25164a0f5468d45d38ba60f841e58d388ba72cc41e38b388b9b3aec34f45cb8a8e17822e2c44d08922e4a2e1cb010926156c270800f077916be53c83e5150d167657483db15e1165e1ee8c648b0f42c403081728afb3e5c0cc45738d3e3c247cb8db88ae3278c4eb83e104c115be5ff8adf03fa300a2b2cf9703b114ae3358fa48a1b14cc6ed80850c850b86170850889e31024349806489c315741d08412871713c457642cb95de0f4c575429d9ab60f946aa427984f234bc6aa83dd169109e613c8d2907ce2cba13cc30b07c22cfa0adc541004e148427587c90a3e056c14e8f7b0eaa09e20adc4eb0f92056c038807f04c32bc42958aee82b7009c130854702b60b2c637426188ce009c13083711cdd0986270838b004e148427587c90a3e0984631898d00e22bba270c0270a3e1484177913509c10e2e013838b09c3171c1d342cb992e0f8457c415b89d6009c28f854108ce098c27a84ed09de138479a815b098614fc83d82cb0ca2193c4f79099042a425a275c02702aa0bc4270819e874f13ac2a3850d074d150e1788263067a20dc887819f023a3c82260c837098224ba29fc4ed09de14fa1e4c3c90a8631941e28c748a870f6c1e78c5e8a831494013453f9cb2130a1e4cc7118c20f24641453d8a42241a29dc60f21bd14e6108836b1b4e1c0229bc07f0a51065e0cb863d0956129c60a44af8a6e14e425584af176914e637b8b8a8a6f2ee45e084a9171d14be5598351156914b65a783df165d14ae1ef8ae88a53171c0ec45278a4e2ec45da83c91775149e2938baf07be2eda293c3c707a62eca28ecb49169e0f4c59b451b87aa0fa45db4515801a00a453640198032239a278cc8307c6318201ac0350862395226ec217042202ba25fc4bf07a60f1c69944bf9ab20f2469644998dfe04ca243c4e9007227fa0a1c1430245033629986ae80b3033c066805906e9114600483aa874f31942788c8c850f0d74228427b84f60a1c68084af1a210a1e254828686f70fac37d430795ce314c0bd8be8860725948aa89608567149400c8fab11cd09e60b8807f00e22aba0edc36b03b5098626788b881270cfc7ca400d804e064c049819502e2153c1ff800c81270e1c049425b89920fd40e941b18a9e06c41fd84f71e6107861fa83f11e99064e049802703c206f429982f5032a3ec4179819305b6227440688b111da098412d8fa91f8a09e4470425b870e05620f0c09303263c3454581cf810e239a0d5c657010d024e0138193012606ac78981cf151906ae0f0884a82b31e747d5404f809e121a006c54f1942325c5ec83fb001a31ba049c075004e024c036825c8127024c0138533032606541e181e10a2a042403981b307ea131423d89c509fe116426e84a300ea0b6c0b8806702b239340d58097106a1a841bd41ab89460424281809501722a6c3e9809b1065056608680b50a05024e28a81e10786009c0c9819511ce024c04383f507e20a2400d82db036613b429a8499136e056417890270fb22114453882c82b317d41bd83070dc1024e01380930e12195a049c3030126195a09fc1ad03562712049c15901261454178819311ce04fc77b807506ba0794788825b074e12a464b415985720acc77b8073004e064c0ca83fb209a0a2425f89c51cde38cc0ac808f14ca097a049c1930a2a239c09f8ef7004e065420085450a8e38cc0498a411c463c4412d83a7095207fc62243a783fe2f9a12dc1ff18810566503825c81270bc447381e10326024c552863f074d024e15c82b31dee024c7f5825d02b2097a049c65f0326065425f89c5035a1424048809304aa299412d4515804e064c2e383f707fe0a2432188e7010e144e1ae86f4874f324c1d38bf48a23097c6d886828a1f3c34274c4e918ea32341e38c648a1b14341ed83df19011436631835118c1140e5ad8b6b16da05045b344f18616320a275cc9718de0f7c65044e989d20f4c1ef8c5e89d331cc1e48c6289c73eac270c4ef0f3a3ea432141e18786203445f82db03c10c0e1fa83f107ee24aa06fc09b017e117406f86a50d4e360c3558303135d07860f08e3e89bf14cc2a7854d07ea389226ec5331e860fc414484c489b712ac5ae44d78a660a244c381d2882f13c420b44bfa23a3c6c17c416b82d634721e1c111004d073e0c980270a6a073c1b7908b1e25) (q (ReplayFast.packedGroup 6 0x1d5449b413993ca060447f410d804e1414193850109f613cc2a68a290f92172c330865f07ea0fec08690710272057c879816704e622720b3c02709f613cc77a854c82bf009c27d83270a0a1404279854d145200041928eeb046904e632f85f713da21740bf80fb1305043601387c909f613cc0008325064e0c6c32f8501084e04bc85e802b0be2004c0758127046a273c4738139021a060c4a74139827626a2098c2e90e1904466298be90952313a085c02706963f3a07cc45d11b5039620281d8817b046410481fb180502ce5498026814f221475340a39e8a0a9c03240a182762fa203bc0a302ae009c7cd8fb1012e03e400a87c9009201dc47383eb014e04ec0c386b700fe1aa456880e501d62bf40508462814f055c42540778092009c00a815700ee212c03f87c901462b4409c80a71af6118c2358aec814f01fc05188ff1f623e6c0188525014e02cc04681671161029e03f85c70a66152c2188260814301fc2e38af10a6e2bac21883cf15d901de02480271f6201f47cd85330a4a028c2e3854b088a0982024c027002a1f2429280a30682055c024825700ee0284299854d01a2106c1c3828d0fca2bd2050c8e700ee009c7cd8049044a095c00a87c91f6200c4051834102ae069c141838706fe187c27d827d1d2e1f9c154813101420ac40b440a18c3e13ec2a781570836033c0688fb10682069c14a805707f645940768e69011716642574077804e00543e48f9b009208a412b80970a4a3ec405181a30682055c03b893501163a0c29984590a9a03441c3810b026e0702045c0bd0f26246413182ef06ba44ca03bc0270092095c7cd8097014601dc04580bd0f25022e01380151f36012404b852501463a0c29980a708b2039448586a480ef009c00a87c91f3601240508fb1006214940518157034e0d9403b8e830a66029c4b1854d0c860e1c1fa811080ef00c4473813b00ee2b4447f80eb15fa3a5c57582c5093e2bba03bc13b0e7225bc05f8b888093009c00a87c91f363ec405181a302ae022c473804900ee04ec12c815f050e39e47d88f9b00620d040f78184850f00c456880eb1cca398c57e8a932155057e1a08157126a246413182ef050d01de01380490346022c47380150f923ec47cd803101460d040ab825902be061403b893505a5061679b903b0e7225bc16a8fd91c660c7a03bc2af00ee11a40eb818480ef17dc03b4185872e220c032857b03090abe422863f154a13445a24077830601dc1758b1c82bf009c29281a702ae0d040d18f9b1f620054024825900620e1c0af8a2d0c3e17dc72d8e7909b2060c27d8f91055e36f43b281f285a72464131828685070344067841b051a03ac2108af4809309641b380271f623e6c01885250682069c1418fe1145a187c72d91472156136427d827d00910a0e045801502ae05a447387c901460d041c38657022240ec02b80868117009c00a87c91f623e6c018852501460d040ab8e830a66042470f854d21560e1c04581671bee40ec088cad114420c1a085c1f10519022e73c88fe802b009c7d88f9b006214940d18341034e03f4159900305060064741810b07020e1c2998e1f002a0424550808b066e0b4c0aa825b07fe18ac280863f070e096473a910505ca044219bc01900620bf428c8335831e18aa00ac533070e0e042e5805b013a14640458361002a067c02b8a4f09d10c2602e8d948147009c03587c905660e1c05142fd8c7e387c0d38a050bee11ac04582fc814701ac3e480670032149474182b305a615147cd8fb1006203f4141900303460d040d3819f06c2028c04585f70c7e00c470f806708d60e0417ec5190a120c8400082fd09860fcc1da83ed0b1e1c7a17ec5c906921c7c32a8615096907be1c38a2c838b40fc4ea41678a663e6c7d880310a4a069c2848167038905e6033830702f207ba169c01905e63ae20d1c15b004e3f7c6e281a30866153a14cc1f101a2033c127c5991735068e0ad8dc5034614c432f8341034e0c245028eaf0116093c1b28fe11f220962127c15b1ffe37140d185310682281404586710cbe069c0768ff90651070e1e0808683471b6c0adc67f004d028e6ea86050e42028c0758e63002a054c00c41298b0a0bf2093c47b0c850046093812902b61a0c02d815506ca067c4ac81a300e601d41698aa704d20964008813282b70bcc34141298d02049e02d8155004e097417984df033d04461278129024d016e02d846f0221016e14c875d0222016c0aa85330a8e0cd40068a0b12b23f14321802b02b613fc0e180a9013a171c2744335822211ac14c8155033e0bcc02d85108533044414c8fe308dd0a660888155053211bc1598fab02b206640cf853f09d6194488483bc853304440aa84e308dd09061f483e11a6906be2968b488223044422f8c8a822304440d785c7058d06ee1f383cd06162c8a0d7c15509ae009a088c15502220034505411182aa37ec08882d505e6074c34441118eba055432884bd096e0ef400780090b8e0194088819f03320bcc0d78435086e28fc34441af8d260ea42708492822304440d78a7b07d2244a0d7c3e706a2246a088c5af122d016e013805b1fee068c088405b835e016c3414111804e1d740aa81bb0c7d016e01381110a6606bc0aa85230cd619b42a5846b04820a6402d8335066e409c3b0864280b700bc02d433788f6) (ReplayFast.packedGroup 6 0x33b40428f65136a091427f855b131e0aaa054c1710946003424e818f003e055403d8c730ada0504091871b0e82080c5ed8f650b223b4a00fccff1a02340c0a08bdc8007127403d83ff07ea0cd400681710336137c7be8393003e000c627401f80f60fd4282850109de009c264800d033604fc09682c9003e3acc24c81b501510e4e1c98d1f0aea351a1c9c56d0ad63482001c4a31882080c68f8d411832351c02582a30902048c0a18717000637741c944df80f60ffc1fa849d001a142c26f8517195e33341018cba8a2f01ec1fa800d0a2e082462744df87ea009c4e285050a02137c264800d033609d423883ff027e0cd40968f8f042e3acc28c858f0cde17dc12b86828a330a44615451780f60fd41ff8c748a170fd401389c50a0a11e428084c9093a0ffc09f8335001a142c28b8d1f1a82340c0fd8cef025a3e3c16482171dbe462c6a3451787ea003428b820903fe337a28bc3f5004e271428284790a02132424e813f066a00340968f8f0592085c76f820919fe34048c58d048a170fd401389c50a0a11e428084c9093a0ffc09f8335001a33246658ccd1976080c657812d1f1e0b2410b8edf2316333a19ac27504e60abc2398a7114ea13ac19a807a893b09d424e82af14e23d0a24ec02f0a1616341b9849c8a1707a4616850b03d20034627450b829607a41048c7483d300bc02b873a815f1a4436981e8811b08a405780b5011a135a0fac1f514f90d5e1ab8f3281bf211446a80df1009058e26485a504ea058a094c1291069139e3ec8eab10690af668583df1a1107d66e6812283a709d40d941cd880614a20cac181035a36ca094c8b701be1fd2053c47309d5001619b84670302029c19b82af000a145c0ec85d7043601940c781d31d4607340ca8a01025107361448275000a063c26281d30b620cdc0c084670bee095c00885c91f4219520cac3370302119c28582af04360654643845d116e2374273883c832b201446a82bd11c904a60c7819504ea00ac55681cd03ea436c09940058a32160c0948005001a0cdc0c08467055e147c6598e928a3f28040024519825200140068a01053504a619b818108ce029c19b82af000a00344ac818102520a241d380750a1a3f2c31340058332053c28c82af066e001487e82af087310e455e4519866e060423380a700c9145e01c80048a23076424f83f31629049e6318c73078a3202013c127004d08ee11d802681fb03f4013407980f2009a286c50d004d0e9e1d3802689bf137c01341e183c2009a0d8c1b1004d0ace1598026872b0e54013425b84b6009a0acc159004d1416321802689d73cc401340cd819a009a271c53d004d016602c802689c31afc013406380c6009a250c4a1004d042608480268843108401344d99b96009a26bcf2f004d13064dd8026882f105c01344bd8e2a009a25bc5a1004d0cee19d802686fb0df4013421b8436009a1a7c34f004d12ce2d1802683a7074c01341bd837a009a044c089004d127624e802685130a2401341d783ae009a0d9c1b3004d127e7d580268917191401341018202009a036c06d004d0b5e16b8026891326b4013447b9452009a238c59f004d11be51f802688d3291c01344639492009a222c907004d10ce4cd8026884f273c013441b945a009a202ca0f004d0f2e2bc802681a7034c01343c79b1a009a1c8cfb1004d0dd61ba802686e745dc013435da2ca009a1adc933004d0d268ae8026866f3a0c01343279fee009a192c925004d0c867cc8026863f3e6c013431b9fc6009a185cfbf004d0bbe737802685d71c2401342d39e26009a157ce85004d0aa673f8026851b154401342878daa009a141ce57004d09f66f2802684eb14cc01342738a3e009a103c535004d07be234802683b3153c01341c58a9a009a0e0c54b004d068e2a48026830f151c01341858a8a009a0c0c521004d05fe0bf8c71078e31820bfc3cd0616317a0b3cc7106a231d20b0c3cd07a6320a086c0270a3e1ab204fc6f9004d012632588b2807f009c27d84f30a9a141419385010b9600fc02480270cbe13ec279809e817728d451884a7148500fe01384fb09e6153432f803f004e13ec19385050a0213cc2a685cb0cbe02ec08680010cc205846cc8e7720c625220b0c0270cbe1414193850109f613cc2a685cb07ea0fec8388497031e048426288e702bf0d6c04340bb804e043427d83270a0a1404279854d0b9628a432f868301760fd41ff807502c2057c0bf80b504ae03440b3417f8cbe0004192850509f613cc280817f046a095c77f816682ff1d5449c893f041225320afc0cf04ae057a0b0c027063601b480e80d301a207c42a988e68177009c32f84f309f6153434181a1017600c40b080d103e227c20b0c2570eaa23c449c8207127d02ee01381a1033e03ac32f84fb09e6153434180010cc619841908133052e02ec796863b0c0244c40b080610782243c000850509f613cc280815f04ae39740b3c1f10b3225ca0afc0b502bd05860d0819f01d603944fa8039052e04ca09cca8914d2129c54e410d804e13ec19385050a0213cc2a685cb021a04e41fa859502c200ac27d831b0a0225bc79b84c5208e06ac47341398f92279447f8275038a05ec4d4820b03fa27a474d89d0821b009c28283270a0213ec279854d14521f2400083250cbe043409c8983084e04bc2f8823502bf)))) (q (q (ReplayFast.packedGroup 6 0xad6183817100fd0806068859903e22b245d68201175100fe189803e83ab171c0ea423b8476279c6d840998fde026443242ad855a0ad42fc8b78856b129c26d42ad96c62e042548b7c81b32b7406c8b8c8557117441e427f84e604843184271897e09fc69183df1a9107ce57f81f307d215ba130c3e704e20d442558ade81af0b8c06b82e682cf06840178a6c82c3059c0b0826082cf059c63942a39636070214fc59905cd035e06b80d90a5d0a6e5ba8ab9040a2e12146c15b03b10a2e1af801a8437086c00c427788ea183c2604069871601a42ce4253840e23e2127c62917f1082e0da8af083e72b7456b83df15bd075603281ef03750456139811514dd06ce4358257057e03a60f8824e81ab430470582f5036502be4a886cf04ed02a612f828b04b9020e122840480d30e2c1f2859680832bcc0208c7707aa323a020c0410b8e2bcc1f18c98808303540ea8dfb0536082c67b804100d207cc5888f6f04a6107472583c717be2e0c1dc8f9713563c2434f859118422f0c0548ca3055a03a404180ae84170a6c10580d5051a27ac8b18dff001244bc0668423055d0a6e06a85c71a61082e06a828d13d6319c2ee827504160df40058009077a26542ad83a5091a0d3a146ca9714aa15fc35d41d581aa2cac5a5857f0b4e0a340ea83a8851b169c2bf891f13d6458c6ff829f00122b1c1d580cd084610ac59e80d7156d035606a8b2b16860d4459e891f13d60a346518291a2e20a3c2d8869f04160ef4004837c851f060421185cc851b2d0c1a88b3d0b7227ac6fd828d04ea11840f9428d91ce3e5c2558ae081ab0354633420b8b861a4a06ac3e507d2354410585dd135610c45de80d516fd082e1f483e51aa227ac13a84610416334a140c3bb0772156c228410b805239540858e8c84ff12fc6a1427186a20f9c5a64261991a0f3c640425b860217b417f417786a20f9c0bb42418d06429c18042398472090459b83cd167d09061f383d51a7d08e66aa8b4907a235120ddc26103760f8c1f48c62835f06bc1208d5b07c634ba0fcc8371e8907d62e381f903ea11ac03f8064844700ac09241f983ea11ac1e4800507b107d60fa838708d632fc13982ef051214aa0facfa313ba10220efc9651c7506ee0dd826082d705ac0ef84a70952304a0efc76d181d06ee64683e118c906d616583e907ae31ca0c9cc9b19220fa457a417f80fe174c0dd85d303262c9c1e28b32824f05fc093407b80a62d4403d41b39b323cb20c9c5d307a20f7468e412d80060ebc13a818108e2048c2398a75072a10cc3ae8140804f053c1fd8335004e003412b814b04b604b42e48f8b0c4d009e006813f00ea000c1d7815512b200540138505026614042fd414f829601d400183af04ea0a242628155029d058e1b3818704aa36541c2803f0a11053e13a81c10512100414685c90985052e00183af04ea0ffc14484c5098605547e841438b32149a091c5c7024502de13a814f016d048e0918003075e13a2091c193005e048c1d5805b0b91050613a836109760652091c02f0c0e3dbc0a58003075e13240c7829b11c2048c5e98c9d090a3232091c3d304e22272073c0cf03e216645d68ba504122f1206fc2af063611cc235842308f502a667b8bc304723582046c0150785012e45f88db1d56203200fc20d10ed000e006849d003e000c02585b90152023403d83db005a0af41048c2e811b075c00284d7001a023462880e718ad02362dc840104ea070423384f303ae001426b81d904360cd403384a302e202346408141179e063c12d8203188607e406f8c870c7e14640a1408d8b7201d413a81c108ce075c00284d70436003403384a302e202346478419222a048c78a8c908247164c3ff88dd056a11346b9408d82461c5c6ee8ee70412039c5b7808d1869039e20c88da8153012c00f8003000a127400684a302e202a46268c6318ce15a4091871b0e823b4c1018593187e3c54634404b893a012c0738c64828700340cd812d081e3e3a073c01f00060a2413a81431e6a039c26141439e6a09d400f80030512127400684c3098a33fc66482cd03f633b2025c275003e000c0e08467093a00141448335094605c4054804b07ee130c4f78c7118e631dc0fa8c7a81cf160437a404b82c601d413a81c108ce13d427981d7000a135c0ec821b066a0034033804b1d9e066c1b080e7009e162c7ab82811f1636446d2404f809e037a073c1d7019e09641148aba8097058c0d98401076a09d40e084f503b2063c12d804b04ba19542e4861704463e2a025c18f02c60a240d9850d00ea086c19a800d094605c40da813301ce2fc46238c55191a012c1518142836b09d40e0846709ea13cc0ec89cd051e09fc10b8eac836701d413a81c108ce13cc0068959002206cc12b81df051e103a0b1c401076a01d413a81c108ce13d4279800504360cd4006816302aa2564008825b06d6193c0d981b505860aac2ec8291081d0aae0ec863f0b1e0e141aa41b586d629ac2ac813282c700140eb84d70512003428688cb11b6106464c40a9803e000c24e82750382016c0548f35074d02a61448275098610b4274401f893a014c02b807300b6058c2744003801a000c03a805b005a007c6ed8f350c4d007e527800d00ea121a001c07b07ea0ffc0018c7502e2128c006849d031e007c1b0815504ea02a41048cc90406) (q (ReplayFast.packedGroup 6 0x3dbc0128744801f002c00c8011002a0b1c072803f03de00d41c38381070a06140c389f50342067c01c80eb001e04cc01e873f006d00f601c81a906b6041c2134037802200540728035070e06840058019033e03ac01c82c703de0e140c2818713ea003c099848f070200fc01b8331035a12d41608746806f05bc02f8afa801f002c0128f79075a0a5c1bc855d14ee2244209835b001e05ba01ac011002a0b1c0f780e5006a009417a8ff51ef227d48a54035897a004400a82c703de03940058019006e0bac1ba835b06d20d240a28035004e00f484582570106195c3aa835f053500f60088015058e07bc01f80e5001600641d681330abe068485b8f74806f105c0088015058e07bc072800b003200dc17980931f2a06840cf80b503ce0c3c01c814706620254067824515f500de005865700160a2a00ec05f147500560058019002200540ec83ed003a0bd401b81f51bd200f41e0800922120d740408a3a807b156c7b48a3a806f0dfc1c182f305ea076401f84bd001637a400880610782158c2ad90b70652009c1ad8b5103ca28ea013c08f047e016200ec015001637a400c80110342067c07580611c2e00740b7836906923fd4099803715f500761b282d1061a3e5200ac00b1bd2006400883870342067c07580611c2e00540c081ef05060194269816f072e24bc099401580160e1c0cf8061078215842b18e1708a606840758385070237a4008801500ca00fc0c28187003a05bc0d4835b1122142423e80251bda3e248a0401d8ab60044175892f05a2007414281f10b3204445d482051591007687e81e51ced00560058387033e01841e0855b034200441f68039075a00940518e76802300741798011033e002c00c81510342171c00a802707660a9c3a34027870a383474e823d04ae15fc201803f03de010c05a8232802b005400e82f30b8e002c00c836501263e5420d830d016a0b4475f80c2803b002c14580158016144a008c0150b4e002c008801d033d00462e383f3001607ac2e383ef07e60a3406a84630b4e0bd400581f522120f02005c0110b8e004408d890f004e0bd400590c5070e0e0c1bf84bd0a2204540d9803d211236b412c400b8022009c17a800b009e3e741c3803d82120acc0ec8511016a0fe401e404f8022243c0d940278022052c0d080270b52013c01b8746809f004401385a902962e5400880270b52052c487825710d60802013c0110b8216040a5819f02aa06943a34011802a02140de804f00b600440aa8026809f02140de804f00060ebc13a8273004a11cc36e8395031e227a027c085001a04b402780b50452095c6f38626809f021407e807500e603b400183af025a019c0de890f022e095c0678465013e1414842818f009d045e042812d094605c412c80270eaa063c28140fd82460212076c12d131a0fec0a74085810a0bd40768f4505e60e1c24f84ef0a1a28ea076c0ed0332021417980e51bb60bd451d838706fe3e7c25e81591fd2089a076c0e5121e03b409b80fc81db02140c08387093d021608d82750342067c0a98085004a0cf44e68117030204240ca849f097203b407283150719045e08b8085004a05940d084a101ca3de48a580ed22cd045e0cf8137121e03f61d7884b08aa236a042c11f023a067c0aa81a1037a09d40428541063e0d0410d82b301fa045c1c082fc810b03ac13a8133007200dc07284b9010a2bea08fc19f02aa068408f847304ea02140868746823b067c0a981a101d6046c13a89c70212047408f8140823b04cc01c81ba81db067c0aa81530342046c4878275023a27340d680ed0212065409084b9042e039437f83ab0ab607dc57d40ed8342067c0a9811d02aa03b40728f79075a156c0fb874681db046c0cf81a102a627340b280f9037a0554487827509720ed40768f7907da07dc4de40ed835a0cf403281870a120b84184841104ce03b48ba85670b1e17dc12b8f7f0401059623584f0824309d4084819501a2033c0f8859909722efc28d8ac8823713cc01f8336822b076419d8f6702b104461ad85991789029e32588aa804b048408881f502360bd46cc81b700e605947a183ff022a029c0f08257004a195c1af80d103e204d65f18d631a32357409a8d3683c30bd419e88c5143e01b412c41658222046c17a81b71b320cf409081f504e60a0c19b8165118a099450f41658222046c17a8d9900e6048414484eb172209cc24d863904fe0cdc14181e1027e06c40fa8257004a034487a8657143e16dc1c080f10429046e0b2811a83eb0ccc006819a82cb09cc24f87d10d05012e45888bf06a6012a08dc11b0293195c145411b822204840b282f10d0606c46cc4111822207d40908149001a059a088c1f50222429c08d842f0511052609081a105ea0664157875d0b8e04440fa83a305de061415e81418282052215ecf97036b06d45788c8d07aa31d2157c5c7024209cc24f82af001a15f415542af84e6127c2e38d991e1a0aae64b8ca107a631fa0fac12109d60a240fa8a4f03ea0484053850e83eb048405381990b8e1592088c46b04e60c2c0fa90a702420bbc14482f5225213ac0178d988143028418382b517d20aac1fa8111072a239a155c273055e0a0c62888e702760aaa050c307056a04240f780a1072e239c5f4811109563cd4495801a81430ad40848471040e239c26880a11089) (ReplayFast.packedGroup 6 0x7a44c28afb086210bc211818104ea01a4124805b015225b41868a7f0ab60c4c066850907560b6457d8039007643f422382f680d3097c02dc387038900ee23f8345042225b4845835b053d0006002842300020dcc2c6803b1e8a078c4d185670b62016c13a80cd0526410202dc1e913563e5c473805b00160d6c1df87c900e20fac2658adc80b73e5c4d581e91bf602a418c805b030a0094033c1130f91016e211849306650016002805b0b1a017e4c7846e80b737ec0f48a3a800b07a46fd80c905c6175c0038ebd15fe00144d580d6800b0f9c0f48351123a016c75e842903023aec002405b89063e5a002c3e706a224740c0826111ce09d4002843d02ee1f2202cc5850b9d01561188102809f0e1c0ec4049831e00ba01fcaff0ade12ac5a68cfb03fa336a017c02f00160f0c01f804390962034197899e807f002c45f403d9096176c406402f840e1394017401d805e007410384e4803b076400e806708b207bc00582b302520d641ab84e71079007600e88e71e1a00de64b8c7f09522fe2019c24f003500be005825c803b000c24f83af162900462bb8848801f171c034400b8016003c00881d911ce0e04146801900ce007410382eb06ea0d6c14180d30916063c05c8181021603e400d80e316d2320425680490d4e026c07b8220803b00440ec800b001e006403383710532095c0dc880d10ee2934425401383020702008c00f001a00440ad8327064a0d0c500838906ce43bc4da84e1029a189a008c4590016003c00c800d00ce239c008807503de0fd41ff8013067e0cf412c8f3900da00740c183631e6500763aa80b50bee2dac5bd84a91652129c5b082cd1945004e009800f00220ffc1fa83fb0016239c7ca801d031e06aa00ec00f001a417c87782571f2a002c47380cf0cae00ca00ac30d20b9004e00881ef001e04fc01f800d07020e140c28187003a00bc25a831d002627143f380f10335004e0c2803f001e004409f8381070a07bc0c3801d005e12d418e83f500ea002c4738019002600540c781330b3606aa00ac185007e003c008813f07020e140f78187003a00bc25a831d002a0d6c1ff83f507f6002c473800d0336287c021859b058a00cc12b8f390c4d00ce068859903e22e4c5df84a7026900be007813f001a002c01789c508fa00cc721402f81de03cc0cd401d870a0e040078011027e00fc0178477003a271419480338426085c12c402f804a061c007801107ea0fec00588e709d6125c0c7815e803b0c7400a800f00220ffc0f7800b003213fc23b89c5012a02d412b822901a20d6c007800d01cd00560c38185070a0e04007801107fe01d409f8073007e002c006802706520054067905b1c8a095c12281630c3211f401280ad0c4d005600582eb06ea051425280910a1203d430c802508f90046007800b007e171c23581811e1a00442af80150352081c1ba835b06d2138c01383850652043c0128a77084613a200ac5c708d60044005800f1e1a36bc00a8143001e36bc00a83a10862162420f8f6f0016003c00c800d04b23d0c0b3833f046a289488440159b7a002c0078f0d0b8e006400684e9005e0e847b785891e86059c7909109050a330a008c00b001e171c786800d002200541758daf003a07b42748f4320c2441c2d58284803b00742cc8b9307a62e6200ec0d10b3207c45df40158022002c00785c708d63c3447384e9007e003c01783ab1e0e108c0128015035200da00ac00f005e3c840058f0d0b8e36bc00a825700f6195c01982ac802b003c0178f2100163c3406886570b6d0046005800f0b8e3c344738011002a00740178f0714ce0ab201bc181040e0d6c1b484e30a12009c1c2818c803b003c005850e802b003c0058f0d0b8e003432b865306ca13a4135802f07563c8402a8276802311ac007800b11ce00740088daf05d6195a008c5c708d6025c007800b11ce00740088f0d001a13a401784231e420054719825906ce095200ac00b062e0c3c19183890ca6185423d40118016003c78685c7001a0cfc00889a309d2159c0178423085e185400a823504920c8c23d8388803b025c005800f1e1a171c006801d067e095c06889a30ace13a401783ab084610bc0b38475002a08d4787845a803b002c0078f0d0b8e0074274802f08463c84019c00f005e025c005800f0032003404382a100a602641b28b710e4621ba00ec00f20aa009c6d782eb06ea081c007818f0b8e002c7868181007e00640e28381070a0ca404c864b04e200bc1d58423004a123424d8475216d004600582570c11003e008800f03760074007838703b211ac17a8011085e3d1419280331e1e2f1c0cc8e11033900ce007801d070e076423581810016239c17a8f450066071427b8a8b0022126c0c88087006b37a451d403380160074007838705ea006400880db00de147200ec00f0016006400881a1033e03ac7cb82c701ca11ac21184311e1e00e40c08015003a04cc19e838d22ce061453b401d8022002c007819f1f2e0b1c01f80e503420074103836900790076008800b001e067c7cb80e50342123c163846b007e03ac01a8185003a00ca01ac00f0022002c0cf8f9701ca0b1c23584230862068401c801501d600740b7803501263dcc57d401d801e0044005819f1f2e0394163846b084610c40d08039002a007201ac4cd1bda1cf412c40158302))) (q (q (ReplayFast.packedGroup 6 0x26233865f08e600241e5402f9dee02a2016c0a711b1008e5d5846c803b24342e2844f1735000600083f503b10006000801d00fe0006000823904f2008c016802f1aae0f9c5a7402f87d20d4459f402d847209e4011829d1691008e8b1827508d2068c0c08e148003171c0008b491ab60f5c6a28dfb040a33d2000c5c70002008c28e83e907aa352a011c023035e1d741484023925a0fa454f4001805a171c0d78bf9006212ac47382750992131c748847906e6107c04e8041004600043cd4023806212ac0d7802f004500c65aa83e91acd008e01883e916a62c1c56781c9004500c66b28cdd170e2f8410f8022805f0004349402d8b8e06bc3ae8bf9005a0fac267817b11ce1474496827505223a44470402d80e22d22014c00b0f91001e00382811e1a06ba009c541034e0d2c29c8974801b00c4182853913f500262c282070352142421a85d0800f239c1d88c7e800b003403f40038052001c0c0802903de0a0c002802d0052002400181ef039a0e6c00980b30f922c34017804f052a0ce4224817c805f1f240b483b31cc6013c0b6402d821200a62e38013800a1f240048003058e07bc03882c703de082a003c00500260bfc18081ef0302097412f802d005200240c08507000e175c47e844104520112014c25d04be08441b582631df6299427d86830345004e0028029002500b60f780090006091c0f689a30ace0e640e64013805a002400181ef000a004c586813104ba097c01781dd11fa369a017c9151226369a009c009000607bc58b8013162e2c6412e824d08962b0a016c005046e097412f802d0012091c01789c915f500be00481ef049a08a4203402d800a08dc0048003005a00a458b402d800a08dc0048013005301ac3e4401383de2c642248b1e80130604002802500262eac0048df9066e1084169401789a22382009c00500262eac23680090b32005c03f8003004a1de479b8df90802097402788e7095e00d40fc8656802f001400b802500a6000c00280090026014401486f51756239c236808a8053001400b8025030215ec151401384ea00140128012801300140128181066e0024002802503020a0a004c0050196001403f8025005a005c0048029087e136412f85ef09f201ba014c1811dc20a8a004c005002e002403f802504ae0d9c0eb827d09ae00a4843857b009a1a3479b83411fc20a141aa815b02b900b60018009000a2eac236802500fe10043bc8f370732239c01a8a0100bd00260028025009e097c002802503020a0c00280cb001200940344009800a2eac2368025009e000c004824b1e2a3bc412d4009804a013c473821d00fe10544d1802d002e002417f8301008e0dac13780af01523bdc0b5402d804a013c03f84010ef20e6479b8567015216dc1b58656804b07bc03f401787fa01fa002c003000a005c0f78025080207340048f8c804b005c0f780050076392c0024017800a005c7a280251edd005e00180050b8e0394016800d009229b2002c03f000a00bc00b83fd0b8d005e005825f002e08c4029c1d709b100fe01f81d90006014c0598005007e07342bf86f50016097c341823b03a6002c12f825d0d06197c0ed828a80a7171c002403f800a00be0f785c6800b000c002802f058e10c4072402f800a002c0c08029001a012401780530a2a07bc09f8471050613ec728825d04be08b426680f11be2189a01ac11900ae00fa002c003000a003401a862680af08241018cb1071e32ba01fc03f017a07ec67984a919dd00fe6688ccd09522ffa01ac035000607bc2008399000a04fc0398779001604b4473800d04ba097c11e8243048a133402c80470b66015c104827b017600fa02bc12d11ce09b409c803f81e208bc237403580060014024800d02ce13a2002c2c703de06d2001c181000a07bc001803500ae002c141805b0b5a16d412f803f0882092418480a8807f00140f780570016097c2f7803e80b7015c005800500c20e6401a81ef00b2097a02bc00500c20e641cb81e9006a07bc02b805904be0c7c23882750782161c3e44057800a00d402d806103d216d402b406f8d0612da036cda704b90186002803500c101a60c0833680c307bc0eb827c80b7169c1f78ea7050d015e0018a3a806b015c01a825e80af002c02d80570e91016e02d8003000a106c2388063070e2bea02dc0050b4e17041f781ef0af6016a01ac035000a07bc118805b963611c201ac1e9000600141f7818103de02ac0528399085600d413a909f076e1c7c10740598302159c2f3916e807f002c177403b819211ba00bc1810545000e002800303de06042d383ef0b02159c2068d6d002e1362001c005075e00ec02b83f1005a43ec00183c10ab600240f1403b800a07bc03283990736263c508846e801308ac1148286800b00145ab85c7000206ea002c0010b8e00141d780091bf628ea004c00300fd00166fd8f0d0d3e3e5c47381f315fe00fc25583df07d22cb2000ce7b03d237ec00085ad1e123c0402c8009000a00ec4c2805b1b7a0eaa02dc27507421acc239871f086d00ee2c68f6f131e1aca002cf0100123c2413a81e91bf600141b984611302020420e83c6800b10c41888f0100c23c2413a81e91bf606044c28afb051e01a402d896d068a2d9417c400183d237ec002800115fe00ec34f8f9711ce00fc1f4842503fe12c4582403b9bf6) (ReplayFast.packedGroup 6 0x400188bf065640a41b6825311ce007409b818911c20aa446d8359145d001600980038002002c0ab8375096600a400c8003000a001c00782a9002d003e01480032052239c1b4801a800f00043b5812f005600e41548007001d0016000835b067a009c4cc84710eb9000e01484b306ea055c00581a9000a000c010400580020064154807900e2001447383eb15dd0086005812f002f18fc44e80ff05ca2f52001c4b300320d6c1b481a9067a000c0138976802700540098017116d007600d88e68033004c46d4015802a02341b8801311b623b43e48d7b003e212c00c80b9003a22c443986e50d52008422f807101c5008608482a111cd00760008d7b003e212c04687c901120db4814889d11ce28e400d82a911c1006e1f581cb076231ca00ac013002a236a00bc181002d006620280d103e2041200ac181002a0dc400bc6830889005688f899f1095004e20a80130f92002c046801505d6012a00ac03d117d004e00080130a8201dc34181c48027105407c8013002a2034060888c802b105420580f91212223a009c8ed101a413c2dd86ab10ee1b8c4bd8257117d00460388ae700fa0ad2006c0010389001e294849103750016000807901be0752000c27511ce09d40008029040e001c00a80050b7a195c009808717de00441d783eb08aa07bc0534005802a001c0c280010052002c1038443000a391487e873902e601dc0954005802a0014003800d00020614221800b04ae005c012807f175639e40d8831f2179005e0008185022600a200ac005002a001c0c28001001609d410384f712ca05a410c82bb056e110c011810d001a005c6de87651475005e000825500ee005a002c015000e0614000800b04ea081c27e84fb000a25940b4821905620adc2218e6300460e441c18329001a005e26e80c2801b081c06880e8800b00540038185000200a40058077001a110c0978173000a0fd40038185006d00361508275000200a410385bd095a004400688ac802b001c0c28275000200a40058077002a005c0ba812f0886195c01a8223010d005e000807704ea00a4005820712ca38c4011816c802b061413a80010052002c103801512ca05a401f84430ed500560c28001002a09d4014800b09da13dc0bc8031144629d479b8125010e208c32b400d827a0082003c0010052003409d8006802700040058275040e0b7c2de400d84ea0524000800b04ea081c27e84fb06ca004c10c800d157a01dc181833f04ae3a5c112822903a20ac43a3401380262fb456880f9002e09ac001401780020d94014800b09da13dc5f7804f002e0b3c53a8f36801b0004005800c802700ec000c0070002081c2cc81f10d95000645f8013000209d40a4836b003213f41068877101a176c108834d11b625e4001401386c626bc6c186e120f223b2000c001000e09d406288e68003001c13a88e7000223ec3bd86c912461f22000c007000209d410386470026018c16a813715fa09a4168836b0035004e00980bf000d004e0098b93002609d446f88e6803707c42cc81c68027081c06782450026000413a820704320b5405c800704ea0d7c38240138c8e02e43828007840e212a000c00105de004c003801b04ea239c18082ff003a00b431780030f9203e400b8c80805b0bbc27e84fb09aa00b42b1800300da0a92016c2ef09aa09d44db8ed90aaa10e200ec5a71d4e382c26a4013840e000413a88e700260734163857f0dea1d9404382190039004e10382750046081c13a88e7010e195c77b8e330572032c054400184ea239c0c28001006e011c006c20704ea008a000c00703de0614103800104ea0fd403382190162030a003c01b04ea001c8b18f0d050206ea003c007030a171c155400784ea006c10388e7000e049c0b0912f0afe25946e08086800f09d4009400180360004006800680270a041ec400784ea006c34185c7000d003613a81bf001a06141ec817e801b07647fe830a8003000400d84fd09f60c0417f8101068e0c8400981ef001a43a2009c00106020d1c190805503b10006020801b04ea239c27c84ed000207bc21d80130d063ffc8358a8f01ba14ec81381c28027106c000c7c904ea239c009802d030a044c00080330cae38cc15c802e805b0c0483580f90d06322a009c01b040e13ec27680cf1c8a43f43a58e5b00260bfa00dc04503b2090427b84ed09f201140ec802d05de031c07c801b04ea239c1038eb5092e13041f8893d11d10116016801b09da13dc0c283fb0362062c24b402d80fe006e0238049008a010413a8207058e0194031804d072e0e7c1ce8333003612540168b6500a2033c02e8ed914a624043974051803609d4473820700a216645cb84ab171100b616d827505f600b42fa893506b23a94256405180c613f427d84f716ca36e453982510b9e1cbc54782ee809b0b1c031827511ce081c4d587c907d6006c5cb85990ae60b7c06c8c1a809301140208275008e0b1c032869f072e1f2407c8c8117da05ec5764047830a01040334045808209d427684f7008a12440238f1f0b4a39f424b404784ea073a022c2750a261f2413a88e7008213b427b80450b4e39ec7058496808b065c0e680f9072e01c41bd404184ea081c0b482b7056213f427d8efc807f09d410384f709d605b41fd81de807701ac014403580520dd42de82df00d62b42018c0a118a5)) (q (ReplayFast.packedGroup 3 0x1e00288bf08ce056c00640058006000402140038006000400a8dc5012e212c05f8dd9003e1b1c6bd86a901f20382001c077117d000600180010f92023417581490096183405b812d0212171c0f881928003000c45f800505da0002002c32d065e21dc4068d7b05ae236c22b888c8003000400188bf000a001c1ac873506ee07c4371848906de1aac4068e6120ce236c47082a90c6e17f485380090039001e00188bf000a2274195800b0f920ba4003848903e21cd2005c003117e0cac17588b102920b7439a860d03e1001e000880d113a000c45f817105d203ec00388b105f60d4c5e58ea5025e236c1548010800f) (ReplayFast.packedGroup 0 0x140018001117e2034425800711da155c4ae86c3111a1aac12b897d10ed))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24313 : (runProg 6 (evenMask 217) (s24313,get4 s24313 0) p24313).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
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
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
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
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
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
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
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
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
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
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h39 h56 h60 h64 h72 h80 h84 h88 h103 h108 h120 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4709 u56 56) u60 60) u120 120) u124 124)
  have u81 := (R (R (R (R Z4710 u56 56) u60 60) u120 120) u124 124)
  have u33 := (R (R (R (R Z4711 u56 56) u60 60) u120 120) u124 124)
  have u97 := (R (R (R (R Z4712 u56 56) u60 60) u120 120) u124 124)
  have u20 := (R (R (R (R (R Z5412 u56 56) u60 60) u84 84) u120 120) u124 124)
  have u63 := (R (R (R (R (R Z5870 u56 56) u60 60) u120 120) u124 124) u127 127)
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s24313 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5163,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u20 Z997 20),Z6362,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R Z1865 u108 108),Z7321,(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R (R (R Z2834 u103 103) u120 120) u127 127)⟩,⟨⟨(R (R Z193 u72 72) u84 84),Z5533,(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨Z1342,Z6616,Z1342,Z1342⟩,⟨Z2150,(R (R (R Z7461 u16 16) u80 80) u108 108),Z2150,Z2150⟩,(R (R (R Z3311 u120 120) u124 124) u127 127)⟩,⟨⟨Z478,Z5974,Z478,Z478⟩,⟨(R (R Z1465 u84 84) u124 124),Z6800,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u109 Z2323 109),(R Z7698 u108 108),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3672⟩,⟨⟨Z580,(R (R Z6174 u16 16) u80 80),Z580,Z580⟩,⟨(R u88 Z1641 88),(R Z7020 u108 108),(R u88 Z1641 88),(R u88 Z1641 88)⟩,(R u113 Z2552 113),Z4910⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5220,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1119 u24 24),Z6428,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1948,Z7383,Z1948,Z1948⟩,Z2965⟩,⟨⟨Z281,(R (R Z5650 u60 60) u124 124),Z281,Z281⟩,⟨Z1360,(R Z6672 u64 64),Z1360,Z1360⟩,⟨(R Z2188 u108 108),(R (R (R Z7478 u16 16) u64 64) u80 80),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3337⟩,⟨⟨Z501,Z6014,Z501,Z501⟩,⟨(R u93 Z1495 93),(R Z6838 u64 64),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2357 109),Z7738,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3735⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z6224,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨Z1755,Z7082,Z1755,Z1755⟩,(R u49 Z2591 49),(R (R Z4988 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5292,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 Z1178 88),Z6524,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1974,(R (R Z7414 u16 16) u80 80),Z1974,Z1974⟩,(R Z2996 u124 124)⟩,⟨⟨(R u39 (R u8 Z310 8) 39),(R (R Z5750 u60 60) u124 124),(R u39 (R u8 Z310 8) 39),(R u39 (R u8 Z310 8) 39)⟩,⟨Z1400,Z6735,Z1400,Z1400⟩,⟨Z2235,Z7517,Z2235,Z2235⟩,Z3460⟩,⟨⟨Z531,Z6062,Z531,Z531⟩,⟨(R u93 Z1529 93),(R Z6863 u108 108),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),(R Z7776 u108 108),(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,Z3799⟩,⟨⟨(R (R Z746 u16 16) u47 47),Z6284,(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨(R (R Z1817 u97 97) u103 103),(R Z7156 u108 108),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R Z5039 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5443,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u29 Z1255 29),Z6572,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u39 (R u8 Z2039 8) 39),(R (R Z7445 u16 16) u80 80),(R u39 (R u8 Z2039 8) 39),(R u39 (R u8 Z2039 8) 39)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u24 24),(R (R (R (R Z5847 u56 56) u60 60) u120 120) u124 124),(R (R (R u8 Z377 8) u16 16) u24 24),(R (R (R u8 Z377 8) u16 16) u24 24)⟩,⟨(R u20 Z1418 20),Z6774,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R Z2266 u60 60),Z7580,(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3614⟩,⟨⟨Z557,Z6126,Z557,Z557⟩,⟨(R u63 (R u29 Z1568 29) 63),Z6927,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2511 113),Z7833,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3868⟩,⟨⟨(R (R Z931 u81 81) u84 84),(R (R Z6320 u16 16) u80 80),(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨Z1833,(R Z7282 u64 64),Z1833,Z1833⟩,Z2759,Z5100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5179 u56 56) u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z1004 20),Z6386,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R Z1870 u108 108),(R Z7346 u108 108),(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R (R Z2839 u103 103) u127 127)⟩,⟨⟨(R u65 Z221 65),(R (R Z5569 u60 60) u124 124),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1347,(R Z6632 u108 108),Z1347,Z1347⟩,⟨Z2158,(R (R Z7466 u16 16) u80 80),Z2158,Z2158⟩,(R (R (R Z3315 u120 120) u124 124) u127 127)⟩,⟨⟨Z485,Z5988,Z485,Z485⟩,⟨(R (R u29 Z1483 29) u61 61),Z6807,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2328 109),(R Z7705 u108 108),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3688⟩,⟨⟨(R Z588 u16 16),Z6182,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R Z1655 u80 80),(R (R Z7053 u16 16) u80 80),(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u113 Z2556 113),Z4919⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5238,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 Z1133 88),Z6440,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1956,(R (R Z7400 u16 16) u80 80),Z1956,Z1956⟩,(R Z2970 u60 60)⟩,⟨⟨Z291,Z5673,Z291,Z291⟩,⟨Z1374,Z6694,Z1374,Z1374⟩,⟨Z2198,(R (R Z7486 u16 16) u80 80),Z2198,Z2198⟩,Z3395⟩,⟨⟨Z505,Z6022,Z505,Z505⟩,⟨(R u93 Z1499 93),Z6842,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2361 109),(R Z7747 u64 64),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3759⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z6236 u16 16) u80 80),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1761 u97 97),Z7103,(R Z1761 u97 97),(R Z1761 u97 97)⟩,(R u113 Z2605 113),Z5005⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5300 u60 60) u124 124),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u88 Z1182 88),Z6536,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨(R u39 Z1983 39),(R (R Z7421 u16 16) u80 80),(R u39 Z1983 39),(R u39 Z1983 39)⟩,(R u63 Z3011 63)⟩,⟨⟨(R Z347 u72 72),(R (R Z5776 u60 60) u124 124),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1404,Z6744,Z1404,Z1404⟩,⟨(R Z2239 u108 108),Z7522,(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3465⟩,⟨⟨Z542,(R Z6074 u108 108),Z542,Z542⟩,⟨(R u93 Z1533 93),(R (R Z6868 u64 64) u108 108),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R Z2482 u108 108),Z7785,(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3823⟩,⟨⟨Z768,(R (R Z6293 u16 16) u80 80),Z768,Z768⟩,⟨Z1821,(R (R Z7188 u16 16) u80 80),Z1821,Z1821⟩,(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R (R Z5051 u56 56) u60 60) u120 120) u124 124)⟩⟩,⟨⟨⟨(R u20 Z157 20),Z5457,(R u20 Z157 20),(R u20 Z157 20)⟩,⟨(R u93 Z1292 93),Z6580,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2067,(R (R Z7449 u16 16) u80 80),Z2067,Z2067⟩,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R u1 Z408 1),(R (R Z5860 u60 60) u124 124),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1425,(R (R Z6783 u16 16) u80 80),Z1425,Z1425⟩,⟨(R u45 Z2299 45),Z7585,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3619⟩,⟨⟨Z561,Z6136,Z561,Z561⟩,⟨(R u93 Z1582 93),(R (R Z6938 u16 16) u80 80),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u49 Z2523 49),Z3876⟩,⟨⟨(R Z962 u17 17),(R (R Z6328 u16 16) u80 80),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨Z1837,(R (R Z7296 u16 16) u80 80),Z1837,Z1837⟩,Z2777,Z5125⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5190 u60 60) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u93 Z1070 93),Z6410,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 Z1917 109),(R Z7355 u108 108),(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R u113 Z2927 113)⟩,⟨⟨(R u65 Z233 65),(R (R Z5595 u60 60) u124 124),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1352,(R Z6644 u108 108),Z1352,Z1352⟩,⟨Z2179,(R (R (R Z7470 u16 16) u80 80) u108 108),Z2179,Z2179⟩,Z3319⟩,⟨⟨Z491,Z5996,Z491,Z491⟩,⟨(R u93 Z1487 93),Z6813,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2332 45),(R Z7716 u108 108),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3719⟩,⟨⟨Z594,Z6196,Z594,Z594⟩,⟨(R Z1735 u33 33),(R (R Z7068 u16 16) u80 80),(R Z1735 u33 33),(R Z1735 u33 33)⟩,Z2575,Z4959⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5255 u60 60) u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 Z1137 88),Z6500,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1963,(R (R (R Z7404 u16 16) u80 80) u108 108),Z1963,Z1963⟩,Z2982⟩,⟨⟨(R Z295 u72 72),(R (R (R (R Z5702 u56 56) u60 60) u120 120) u124 124),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1389,Z6720,Z1389,Z1389⟩,⟨(R Z2210 u47 47),(R Z7494 u108 108),(R Z2210 u47 47),(R Z2210 u47 47)⟩,Z3417⟩,⟨⟨Z509,Z6032,Z509,Z509⟩,⟨(R u29 Z1504 29),Z6848,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2365 109),Z7754,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3763⟩,⟨⟨(R Z694 u16 16),Z6256,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u39 Z1770 39),(R Z7130 u108 108),(R u39 Z1770 39),(R u39 Z1770 39)⟩,(R u113 Z2615 113),Z5014⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5424,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1187,Z6546,Z1187,Z1187⟩,⟨(R u39 Z1993 39),(R (R Z7436 u16 16) u80 80),(R u39 Z1993 39),(R u39 Z1993 39)⟩,Z3045⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R Z5786 u60 60) u124 124),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1408,(R (R Z6764 u16 16) u80 80),Z1408,Z1408⟩,⟨Z2246,(R Z7546 u108 108),Z2246,Z2246⟩,Z3498⟩,⟨⟨Z546,Z6090,Z546,Z546⟩,⟨Z1553,(R Z6877 u64 64),Z1553,Z1553⟩,⟨(R (R Z2487 u80 80) u108 108),(R Z7798 u108 108),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,Z3845⟩,⟨⟨(R Z774 u80 80),(R (R Z6300 u16 16) u80 80),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1825,(R (R (R Z7195 u16 16) u80 80) u108 108),Z1825,Z1825⟩,(R u113 Z2713 113),Z5060⟩⟩,⟨⟨⟨(R u20 Z161 20),Z5488,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1321,Z6592,Z1321,Z1321⟩,⟨(R u45 Z2084 45),(R (R Z7453 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3207⟩,⟨⟨(R u65 Z446 65),Z5956,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1442,(R (R Z6787 u16 16) u80 80),Z1442,Z1442⟩,⟨(R u109 Z2315 109),Z7606,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3635⟩,⟨⟨Z565,Z6152,Z565,Z565⟩,⟨Z1606,(R (R Z6944 u16 16) u80 80),Z1606,Z1606⟩,(R u49 Z2527 49),Z3880⟩,⟨⟨(R (R Z983 u81 81) u84 84),(R (R Z6336 u16 16) u80 80),(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨Z1848,(R (R Z7301 u16 16) u80 80),Z1848,Z1848⟩,(R Z2781 u120 120),Z5136⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5213,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1083 93),Z6420,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1936,Z7364,Z1936,Z1936⟩,(R u113 Z2939 113)⟩,⟨⟨(R u8 Z261 8),(R (R Z5635 u60 60) u124 124),(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1356,Z6664,Z1356,Z1356⟩,⟨(R Z2184 u108 108),(R (R Z7474 u16 16) u80 80),(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3327⟩,⟨⟨Z497,(R Z6004 u108 108),Z497,Z497⟩,⟨(R u93 Z1491 93),Z6831,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2337 45),Z7728,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3729⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z6210,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨Z1750,(R (R Z7076 u16 16) u80 80),Z1750,Z1750⟩,(R u49 Z2579 49),Z4970⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5278,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1167,Z6512,Z1167,Z1167⟩,⟨Z1969,(R (R Z7409 u16 16) u80 80),Z1969,Z1969⟩,Z2992⟩,⟨⟨Z300,(R (R Z5735 u60 60) u124 124),Z300,Z300⟩,⟨Z1393,Z6729,Z1393,Z1393⟩,⟨Z2230,(R Z7500 u64 64),Z2230,Z2230⟩,Z3452⟩,⟨⟨Z518,Z6048,Z518,Z518⟩,⟨(R u29 Z1509 29),(R Z6856 u108 108),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R Z2433 u103 103) u127 127),(R Z7769 u108 108),(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,Z3769⟩,⟨⟨(R Z719 u80 80),Z6276,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R (R Z1812 u97 97) u103 103),Z7143,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,Z2628,(R (R Z5026 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5436,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R u88 (R (R Z1250 u72 72) u84 84) 88) u120 120),Z6556,(R (R u88 (R (R Z1250 u72 72) u84 84) 88) u120 120),(R (R u88 (R (R Z1250 u72 72) u84 84) 88) u120 120)⟩,⟨Z2030,(R (R Z7440 u16 16) u80 80),Z2030,Z2030⟩,(R Z3049 u124 124)⟩,⟨⟨(R u8 Z360 8),(R (R Z5804 u60 60) u124 124),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1412,Z6770,Z1412,Z1412⟩,⟨Z2255,Z7554,Z2255,Z2255⟩,Z3543⟩,⟨⟨Z551,Z6106,Z551,Z551⟩,⟨(R u63 (R u29 Z1557 29) 63),Z6890,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),(R Z7821 u108 108),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,Z3854⟩,⟨⟨(R Z908 u17 17),(R (R Z6312 u16 16) u80 80),(R Z908 u17 17),(R Z908 u17 17)⟩,⟨Z1829,(R (R (R Z7201 u16 16) u64 64) u80 80),Z1829,Z1829⟩,Z2742,(R (R Z5070 u60 60) u124 124)⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z5506 u60 60) u124 124),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1330,(R Z6602 u108 108),Z1330,Z1330⟩,⟨(R u109 Z2121 109),(R (R Z7457 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩,⟨⟨Z459,Z5964,Z459,Z459⟩,⟨(R (R Z1461 u84 84) u124 124),(R (R (R Z6792 u16 16) u64 64) u80 80),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u109 Z2319 109),Z7620,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3642⟩,⟨⟨Z573,Z6160,Z573,Z573⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z7002 u108 108),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,(R u49 Z2532 49),Z3884⟩,⟨⟨(R Z988 u81 81),(R (R (R Z6348 u16 16) u64 64) u80 80),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1856,(R (R (R Z7306 u16 16) u64 64) u80 80),Z1856,Z1856⟩,Z2785,(R (R Z5154 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5174 u56 56) u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u20 Z998 20),Z6366,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R Z1866 u108 108),Z7326,(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R (R Z2836 u103 103) u120 120)⟩,⟨⟨(R u1 Z195 1),(R (R Z5539 u60 60) u124 124),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1343,Z6620,Z1343,Z1343⟩,⟨Z2151,(R (R Z7462 u16 16) u80 80),Z2151,Z2151⟩,(R (R (R Z3312 u120 120) u124 124) u127 127)⟩,⟨⟨Z481,Z5978,Z481,Z481⟩,⟨(R u29 Z1468 29),Z6801,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2324 109),Z7699,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3677⟩,⟨⟨Z581,(R (R Z6176 u16 16) u80 80),Z581,Z581⟩,⟨(R u88 Z1643 88),Z7022,(R u88 Z1643 88),(R u88 Z1643 88)⟩,(R u113 Z2553 113),Z4912⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5225,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 Z1122 88),Z6432,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1951,Z7386,Z1951,Z1951⟩,(R Z2967 u60 60)⟩,⟨⟨Z282,(R (R Z5660 u60 60) u124 124),Z282,Z282⟩,⟨Z1368,Z6680,Z1368,Z1368⟩,⟨Z2189,(R (R Z7481 u16 16) u80 80),Z2189,Z2189⟩,Z3339⟩,⟨⟨Z502,Z6016,Z502,Z502⟩,⟨(R u93 Z1496 93),Z6839,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2358 109),Z7739,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3741⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z6226,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1756,Z7089,Z1756,Z1756⟩,(R u113 Z2602 113),Z4991⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5294 u56 56) u120 120),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 Z1179 88),Z6528,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1975,(R (R Z7415 u16 16) u80 80),Z1975,Z1975⟩,Z2997⟩,⟨⟨(R u39 Z320 39),Z5754,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1401,Z6737,Z1401,Z1401⟩,⟨(R Z2236 u108 108),Z7518,(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3462⟩,⟨⟨Z536,Z6064,Z536,Z536⟩,⟨(R u93 Z1530 93),(R Z6864 u108 108),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),(R Z7780 u108 108),(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,Z3811⟩,⟨⟨(R (R Z747 u16 16) u47 47),Z6286,(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨Z1818,Z7158,Z1818,Z1818⟩,(R (R Z2677 u84 84) u120 120),Z5040⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5447,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1281 93),(R Z6574 u108 108),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u8 Z2043 8),(R (R (R Z7446 u16 16) u80 80) u108 108),(R u8 Z2043 8),(R u8 Z2043 8)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u24 24),(R (R Z5848 u56 56) u120 120),(R (R (R u8 Z378 8) u16 16) u24 24),(R (R (R u8 Z378 8) u16 16) u24 24)⟩,⟨Z1419,(R (R Z6779 u16 16) u80 80),Z1419,Z1419⟩,⟨(R Z2267 u60 60),(R Z7581 u108 108),(R Z2267 u60 60),(R Z2267 u60 60)⟩,Z3615⟩,⟨⟨Z558,Z6130,Z558,Z558⟩,⟨(R u63 (R u29 Z1569 29) 63),Z6930,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2512 113),Z7838,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3873⟩,⟨⟨(R (R Z932 u81 81) u84 84),(R (R (R Z6322 u16 16) u80 80) u108 108),(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨Z1834,Z7288,Z1834,Z1834⟩,Z2768,(R (R Z5112 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5180 u60 60) u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z1005 20),Z6392,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z7347,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,Z2893⟩,⟨⟨(R u65 Z226 65),(R (R Z5574 u60 60) u124 124),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1348,(R Z6636 u108 108),Z1348,Z1348⟩,⟨Z2159,(R (R (R Z7467 u16 16) u64 64) u80 80),Z2159,Z2159⟩,(R (R Z3316 u120 120) u124 124)⟩,⟨⟨Z486,Z5990,Z486,Z486⟩,⟨(R u93 Z1484 93),Z6810,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2329,Z7706,Z2329,Z2329⟩,Z3708⟩,⟨⟨(R Z590 u16 16),Z6184,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1712,Z7059,Z1712,Z1712⟩,(R u113 Z2557 113),Z4931⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5243 u56 56) u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 Z1134 88),Z6444,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1957,(R (R Z7401 u16 16) u80 80),Z1957,Z1957⟩,(R Z2972 u60 60)⟩,⟨⟨Z292,(R (R Z5677 u60 60) u124 124),Z292,Z292⟩,⟨Z1377,Z6696,Z1377,Z1377⟩,⟨Z2199,(R (R (R Z7487 u16 16) u64 64) u80 80),Z2199,Z2199⟩,Z3397⟩,⟨⟨Z506,Z6024,Z506,Z506⟩,⟨(R u29 Z1501 29),Z6843,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2362 109),(R Z7748 u108 108),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3760⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z6244,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1762 u97 97),Z7120,(R Z1762 u97 97),(R Z1762 u97 97)⟩,(R u113 Z2612 113),Z5006⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R (R Z5307 u56 56) u60 60) u120 120) u124 124),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u88 Z1183 88),Z6540,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R u39 Z1984 39),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u39 Z1984 39),(R u39 Z1984 39)⟩,(R u63 Z3018 63)⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z5780 u60 60) u124 124),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1405,(R (R Z6749 u16 16) u80 80),Z1405,Z1405⟩,⟨(R Z2240 u108 108),(R Z7532 u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3467⟩,⟨⟨Z543,Z6078,Z543,Z543⟩,⟨(R u93 Z1534 93),Z6869,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R Z2483 u80 80) u108 108),(R Z7786 u64 64),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3830⟩,⟨⟨(R Z771 u80 80),(R (R Z6294 u16 16) u80 80),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1822,(R (R Z7191 u16 16) u80 80),Z1822,Z1822⟩,Z2681,(R (R Z5052 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u20 (R u8 Z158 8) 20),(R (R Z5460 u56 56) u120 120),(R u20 (R u8 Z158 8) 20),(R u20 (R u8 Z158 8) 20)⟩,⟨(R u93 Z1293 93),Z6584,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R Z7450 u16 16) u80 80),(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,Z3195⟩,⟨⟨(R u65 Z434 65),(R (R (R (R Z5863 u56 56) u60 60) u120 120) u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u20 Z1427 20),(R (R Z6784 u16 16) u80 80),(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R (R (R u45 Z2312 45) u47 47) u61 61),(R Z7587 u64 64),(R (R (R u45 Z2312 45) u47 47) u61 61),(R (R (R u45 Z2312 45) u47 47) u61 61)⟩,Z3620⟩,⟨⟨Z562,(R Z6142 u108 108),Z562,Z562⟩,⟨(R u93 Z1590 93),(R (R (R Z6939 u16 16) u80 80) u108 108),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u49 Z2524 49),Z3877⟩,⟨⟨Z979,(R (R Z6330 u16 16) u80 80),Z979,Z979⟩,⟨Z1838,(R (R Z7298 u16 16) u80 80),Z1838,Z1838⟩,Z2778,Z5127⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5209,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1076 93),Z6412,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R Z1920 u97 97) u103 103),Z7360,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,(R u113 Z2928 113)⟩,⟨⟨(R u65 Z239 65),(R (R Z5605 u60 60) u124 124),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1353,(R Z6648 u108 108),Z1353,Z1353⟩,⟨Z2180,(R (R (R Z7471 u16 16) u80 80) u108 108),Z2180,Z2180⟩,Z3320⟩,⟨⟨Z492,Z5998,Z492,Z492⟩,⟨(R u93 Z1488 93),Z6816,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2333 45),Z7718,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3722⟩,⟨⟨Z599,Z6200,Z599,Z599⟩,⟨(R Z1736 u33 33),(R (R Z7073 u16 16) u80 80),(R Z1736 u33 33),(R Z1736 u33 33)⟩,(R u49 Z2576 49),Z4960⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5259,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1140,Z6504,Z1140,Z1140⟩,⟨Z1966,(R (R Z7405 u16 16) u80 80),Z1966,Z1966⟩,Z2989⟩,⟨⟨(R Z296 u72 72),(R (R Z5705 u60 60) u124 124),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1390,(R Z6724 u108 108),Z1390,Z1390⟩,⟨(R Z2211 u47 47),Z7495,(R Z2211 u47 47),(R Z2211 u47 47)⟩,Z3430⟩,⟨⟨Z510,Z6034,Z510,Z510⟩,⟨(R u29 Z1506 29),(R Z6849 u108 108),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2409 109),Z7757,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3764⟩,⟨⟨(R Z695 u16 16),Z6258,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R Z1789 u33 33),Z7131,(R Z1789 u33 33),(R Z1789 u33 33)⟩,(R u113 Z2616 113),(R (R Z5018 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5428 u60 60) u124 124),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1193,Z6548,Z1193,Z1193⟩,⟨(R u39 Z1996 39),(R (R (R Z7437 u16 16) u80 80) u108 108),(R u39 Z1996 39),(R u39 Z1996 39)⟩,(R (R Z3046 u124 124) u127 127)⟩,⟨⟨(R Z352 u103 103),Z5796,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1409,Z6765,Z1409,Z1409⟩,⟨Z2247,(R Z7547 u108 108),Z2247,Z2247⟩,Z3500⟩,⟨⟨Z547,Z6092,Z547,Z547⟩,⟨(R u29 Z1554 29),(R Z6882 u64 64),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2492 49),(R Z7801 u108 108),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3847⟩,⟨⟨Z776,(R (R Z6306 u16 16) u80 80),Z776,Z776⟩,⟨Z1826,(R (R Z7196 u16 16) u80 80),Z1826,Z1826⟩,(R u113 Z2726 113),Z5062⟩⟩,⟨⟨⟨Z176,(R (R Z5490 u56 56) u120 120),Z176,Z176⟩,⟨Z1322,Z6594,Z1322,Z1322⟩,⟨(R u109 Z2110 109),(R (R (R Z7454 u16 16) u80 80) u108 108),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3208⟩,⟨⟨(R u65 Z447 65),Z5958,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1445,(R (R Z6788 u16 16) u80 80),Z1445,Z1445⟩,⟨(R u109 Z2316 109),(R Z7612 u108 108),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3637⟩,⟨⟨Z567,Z6154,Z567,Z567⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R (R Z6945 u16 16) u64 64) u80 80),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,(R u49 Z2528 49),Z3881⟩,⟨⟨(R (R Z984 u81 81) u84 84),(R (R Z6342 u16 16) u80 80),(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨Z1850,(R (R Z7303 u16 16) u80 80),Z1850,Z1850⟩,(R Z2782 u120 120),Z5141⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5216,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1091 u81 81),(R Z6422 u108 108),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1937,(R Z7370 u108 108),Z1937,Z1937⟩,Z2942⟩,⟨⟨(R u8 Z262 8),(R (R Z5640 u60 60) u124 124),(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1357,Z6666,Z1357,Z1357⟩,⟨(R Z2185 u108 108),(R (R Z7475 u16 16) u80 80),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3331⟩,⟨⟨Z498,Z6006,Z498,Z498⟩,⟨(R u93 Z1492 93),Z6833,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2338 45),Z7733,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3730⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z6212,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨Z1751,(R (R Z7078 u16 16) u80 80),Z1751,Z1751⟩,(R u49 Z2588 49),Z4973⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5281 u56 56) u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1172 u24 24),Z6516,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1971,(R (R (R Z7410 u16 16) u64 64) u80 80),Z1971,Z1971⟩,(R Z2993 u124 124)⟩,⟨⟨(R u8 Z303 8),Z5736,(R u8 Z303 8),(R u8 Z303 8)⟩,⟨Z1394,(R Z6730 u64 64),Z1394,Z1394⟩,⟨Z2231,Z7513,Z2231,Z2231⟩,Z3454⟩,⟨⟨Z519,Z6052,Z519,Z519⟩,⟨(R u29 Z1510 29),Z6857,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2435,Z7770,Z2435,Z2435⟩,Z3793⟩,⟨⟨(R Z720 u80 80),Z6278,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R (R Z1813 u97 97) u103 103),(R Z7152 u108 108),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,(R u20 Z2644 20),Z5027⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5437,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R u88 (R Z1251 u72 72) 88) u120 120),Z6560,(R (R u88 (R Z1251 u72 72) 88) u120 120),(R (R u88 (R Z1251 u72 72) 88) u120 120)⟩,⟨(R u39 Z2032 39),(R (R Z7442 u16 16) u80 80),(R u39 Z2032 39),(R u39 Z2032 39)⟩,(R (R Z3050 u124 124) u127 127)⟩,⟨⟨(R u8 Z366 8),(R (R (R (R Z5811 u56 56) u60 60) u120 120) u124 124),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1413,Z6771,Z1413,Z1413⟩,⟨Z2257,Z7555,Z2257,Z2257⟩,Z3566⟩,⟨⟨Z554,Z6108,Z554,Z554⟩,⟨(R u29 Z1565 29),(R (R Z6902 u16 16) u80 80),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2506 113),(R (R Z7822 u64 64) u108 108),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3855⟩,⟨⟨Z926,(R (R Z6314 u16 16) u80 80),Z926,Z926⟩,⟨Z1830,Z7218,Z1830,Z1830⟩,Z2754,Z5071⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R (R Z5518 u60 60) u124 124),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1335,Z6606,Z1335,Z1335⟩,⟨(R u109 Z2122 109),(R (R Z7458 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64)⟩,⟨⟨Z471,Z5966,Z471,Z471⟩,⟨(R Z1462 u124 124),Z6793,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2320 109),Z7621,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3644⟩,⟨⟨Z574,Z6162,Z574,Z574⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z7004,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,(R u113 Z2549 113),Z3885⟩,⟨⟨(R u20 Z991 20),Z6350,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1857,Z7307,Z1857,Z1857⟩,(R Z2786 u120 120),Z5158⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5175 u60 60) u124 124),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u20 Z999 20),(R Z6374 u108 108),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R Z1868 u108 108),Z7344,(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R (R (R Z2837 u103 103) u120 120) u127 127)⟩,⟨⟨(R u1 Z206 1),Z5552,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1344,Z6624,Z1344,Z1344⟩,⟨Z2152,(R (R Z7464 u16 16) u80 80),Z2152,Z2152⟩,(R (R Z3313 u124 124) u127 127)⟩,⟨⟨Z482,Z5980,Z482,Z482⟩,⟨(R u29 Z1474 29),Z6804,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2325 109),Z7702,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3682⟩,⟨⟨Z585,Z6178,Z585,Z585⟩,⟨(R u88 Z1647 88),Z7025,(R u88 Z1647 88),(R u88 Z1647 88)⟩,(R u113 Z2554 113),Z4915⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5231 u56 56) u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 Z1124 88),Z6434,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1953,Z7395,Z1953,Z1953⟩,(R Z2968 u60 60)⟩,⟨⟨Z283,Z5666,Z283,Z283⟩,⟨Z1369,Z6690,Z1369,Z1369⟩,⟨Z2193,(R (R Z7484 u16 16) u80 80),Z2193,Z2193⟩,Z3392⟩,⟨⟨Z503,Z6018,Z503,Z503⟩,⟨(R u93 Z1497 93),Z6840,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2359 109),(R Z7741 u108 108),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3756⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z6232 u64 64),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1759 u97 97),Z7091,(R Z1759 u97 97),(R Z1759 u97 97)⟩,(R u113 Z2603 113),(R (R Z4999 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z5295 u60 60) u124 124),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u88 Z1180 88),(R Z6532 u64 64),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1976,(R (R (R Z7416 u16 16) u80 80) u108 108),Z1976,Z1976⟩,(R Z2998 u124 124)⟩,⟨⟨Z340,(R (R Z5757 u56 56) u120 120),Z340,Z340⟩,⟨Z1402,Z6742,Z1402,Z1402⟩,⟨(R Z2237 u108 108),Z7519,(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3463⟩,⟨⟨Z539,Z6068,Z539,Z539⟩,⟨(R u93 Z1531 93),(R Z6866 u108 108),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2469,(R (R Z7781 u64 64) u108 108),Z2469,Z2469⟩,Z3813⟩,⟨⟨(R (R Z748 u16 16) u47 47),Z6288,(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨Z1819,Z7159,Z1819,Z1819⟩,(R (R Z2678 u84 84) u124 124),(R (R Z5044 u60 60) u124 124)⟩⟩,⟨⟨⟨Z139,(R (R Z5451 u60 60) u124 124),Z139,Z139⟩,⟨(R u93 Z1286 93),(R Z6576 u108 108),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u8 Z2045 8),(R (R Z7447 u16 16) u80 80),(R u8 Z2045 8),(R u8 Z2045 8)⟩,Z3158⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u24 24),(R (R Z5850 u60 60) u124 124),(R (R (R u8 Z379 8) u16 16) u24 24),(R (R (R u8 Z379 8) u16 16) u24 24)⟩,⟨(R u20 Z1421 20),(R (R Z6780 u16 16) u80 80),(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R Z2268 u60 60),Z7582,(R Z2268 u60 60),(R Z2268 u60 60)⟩,Z3617⟩,⟨⟨Z559,Z6132,Z559,Z559⟩,⟨(R u93 Z1580 93),(R (R Z6932 u16 16) u80 80),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2515 113),(R Z7841 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3874⟩,⟨⟨(R (R Z933 u81 81) u84 84),(R (R (R Z6324 u16 16) u80 80) u108 108),(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨Z1835,(R (R Z7293 u16 16) u80 80),Z1835,Z1835⟩,Z2769,Z5118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R (R Z5187 u56 56) u60 60) u120 120) u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z1009 20),Z6406,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R u109 Z1905 109),Z7351,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u49 Z2895 49)⟩,⟨⟨(R u65 Z227 65),(R (R (R (R Z5581 u56 56) u60 60) u120 120) u124 124),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1349,(R Z6638 u108 108),Z1349,Z1349⟩,⟨Z2170,(R (R (R Z7468 u16 16) u80 80) u108 108),Z2170,Z2170⟩,Z3317⟩,⟨⟨Z488,Z5992,Z488,Z488⟩,⟨(R u93 Z1485 93),(R Z6811 u108 108),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2330 45),(R Z7711 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3710⟩,⟨⟨(R Z591 u16 16),Z6192,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R Z1733 u33 33),(R Z7061 u108 108),(R Z1733 u33 33),(R Z1733 u33 33)⟩,(R u113 Z2558 113),(R (R Z4934 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5244 u60 60) u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u88 Z1135 88),(R Z6448 u64 64),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1961,(R (R Z7402 u16 16) u80 80),Z1961,Z1961⟩,Z2978⟩,⟨⟨Z293,(R (R Z5690 u60 60) u124 124),Z293,Z293⟩,⟨Z1380,Z6704,Z1380,Z1380⟩,⟨Z2205,Z7490,Z2205,Z2205⟩,Z3399⟩,⟨⟨Z507,(R Z6026 u64 64),Z507,Z507⟩,⟨(R u29 Z1502 29),Z6846,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2363 109),(R Z7752 u108 108),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3761⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z6252,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1763 u97 97),Z7124,(R Z1763 u97 97),(R Z1763 u97 97)⟩,(R u113 Z2613 113),(R (R Z5009 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5308 u56 56) u120 120),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u88 Z1184 88),(R Z6542 u108 108),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R u39 Z1987 39),(R (R Z7434 u16 16) u80 80),(R u39 Z1987 39),(R u39 Z1987 39)⟩,(R Z3023 u60 60)⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R (R (R Z5783 u56 56) u60 60) u120 120) u124 124),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1406,Z6758,Z1406,Z1406⟩,⟨Z2241,Z7533,Z2241,Z2241⟩,Z3489⟩,⟨⟨Z544,Z6080,Z544,Z544⟩,⟨(R u93 Z1535 93),Z6872,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R (R Z2484 u80 80) u108 108),Z7794,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,Z3842⟩,⟨⟨(R Z772 u80 80),(R (R Z6296 u16 16) u80 80),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1823,(R (R Z7192 u16 16) u80 80),Z1823,Z1823⟩,(R u49 Z2682 49),(R (R Z5054 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u8 Z159 8),(R (R Z5461 u60 60) u124 124),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R Z1304 u81 81),Z6586,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R Z7451 u16 16) u80 80),(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,Z3197⟩,⟨⟨(R u65 Z440 65),(R (R (R (R Z5869 u56 56) u60 60) u120 120) u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u20 Z1430 20),(R (R Z6785 u16 16) u80 80),(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u109 Z2313 109),Z7588,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3632⟩,⟨⟨Z563,Z6146,Z563,Z563⟩,⟨(R u93 Z1591 93),(R (R Z6940 u16 16) u80 80),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u49 Z2525 49),Z3878⟩,⟨⟨Z980,(R (R Z6332 u16 16) u80 80),Z980,Z980⟩,⟨Z1845,(R (R Z7299 u16 16) u80 80),Z1845,Z1845⟩,Z2779,Z5131⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z5211,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u93 Z1077 93),Z6414,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1924,Z7362,Z1924,Z1924⟩,(R u113 Z2933 113)⟩,⟨⟨Z244,(R (R Z5621 u56 56) u120 120),Z244,Z244⟩,⟨Z1354,(R (R Z6652 u64 64) u108 108),Z1354,Z1354⟩,⟨Z2182,(R (R (R Z7472 u16 16) u80 80) u108 108),Z2182,Z2182⟩,Z3323⟩,⟨⟨Z495,Z6000,Z495,Z495⟩,⟨(R u93 Z1489 93),(R Z6817 u64 64),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2335 45),Z7720,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3725⟩,⟨⟨Z605,Z6204,Z605,Z605⟩,⟨(R Z1737 u33 33),(R (R Z7074 u16 16) u80 80),(R Z1737 u33 33),(R Z1737 u33 33)⟩,(R u49 Z2577 49),(R (R Z4962 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5265 u60 60) u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1146,(R Z6508 u108 108),Z1146,Z1146⟩,⟨Z1967,(R (R Z7406 u16 16) u80 80),Z1967,Z1967⟩,Z2990⟩,⟨⟨(R Z297 u72 72),(R (R Z5721 u56 56) u120 120),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1391,Z6725,Z1391,Z1391⟩,⟨(R Z2212 u47 47),Z7496,(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3434⟩,⟨⟨Z511,(R (R Z6042 u16 16) u80 80),Z511,Z511⟩,⟨(R u29 Z1507 29),Z6850,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2412 109),(R Z7758 u64 64),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3765⟩,⟨⟨Z714,(R Z6266 u108 108),Z714,Z714⟩,⟨Z1799,(R Z7138 u108 108),Z1799,Z1799⟩,(R u113 Z2617 113),Z5023⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5431,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1200,Z6552,Z1200,Z1200⟩,⟨(R (R u39 Z1999 39) u47 47),(R (R Z7438 u16 16) u80 80),(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨(R u8 Z354 8),(R (R Z5799 u60 60) u124 124),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1410,Z6766,Z1410,Z1410⟩,⟨Z2249,Z7552,Z2249,Z2249⟩,Z3531⟩,⟨⟨Z548,Z6094,Z548,Z548⟩,⟨(R u29 Z1555 29),(R Z6883 u64 64),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2496 49),(R (R Z7802 u64 64) u108 108),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3848⟩,⟨⟨Z883,(R (R Z6308 u16 16) u80 80),Z883,Z883⟩,⟨Z1827,(R (R Z7199 u16 16) u80 80),Z1827,Z1827⟩,Z2731,Z5064⟩⟩,⟨⟨⟨Z182,(R (R Z5491 u60 60) u124 124),Z182,Z182⟩,⟨Z1323,Z6596,Z1323,Z1323⟩,⟨(R u109 Z2115 109),(R (R Z7455 u16 16) u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z3209⟩,⟨⟨(R u65 Z452 65),Z5960,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1451,(R (R Z6789 u16 16) u80 80),Z1451,Z1451⟩,⟨(R u109 Z2317 109),(R (R Z7617 u64 64) u108 108),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3639⟩,⟨⟨Z568,Z6156,Z568,Z568⟩,⟨(R (R Z1628 u24 24) u64 64),Z6969,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,(R u49 Z2530 49),Z3882⟩,⟨⟨(R (R Z985 u81 81) u84 84),(R (R Z6344 u16 16) u80 80),(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨Z1851,(R (R Z7304 u16 16) u80 80),Z1851,Z1851⟩,(R Z2783 u120 120),(R (R Z5145 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z5218 u56 56) u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1095,(R Z6424 u108 108),Z1095,Z1095⟩,⟨Z1940,Z7375,Z1940,Z1940⟩,Z2946⟩,⟨⟨(R u8 Z263 8),(R (R (R (R Z5647 u56 56) u60 60) u120 120) u124 124),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1358,Z6668,Z1358,Z1358⟩,⟨(R Z2186 u108 108),(R (R Z7476 u16 16) u80 80),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3333⟩,⟨⟨Z499,Z6008,Z499,Z499⟩,⟨(R u93 Z1493 93),Z6834,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2339 45),(R Z7734 u108 108),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3732⟩,⟨⟨(R Z615 u108 108),Z6218,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1752,(R (R Z7080 u16 16) u80 80),Z1752,Z1752⟩,(R u49 Z2589 49),(R (R Z4976 u60 60) u124 124)⟩⟩,⟨⟨⟨Z87,(R (R Z5282 u60 60) u124 124),Z87,Z87⟩,⟨(R u88 Z1175 88),Z6518,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1972,(R (R Z7412 u16 16) u80 80),Z1972,Z1972⟩,(R Z2994 u124 124)⟩,⟨⟨(R u8 Z308 8),(R (R Z5740 u60 60) u124 124),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1395,(R (R Z6733 u16 16) u80 80),Z1395,Z1395⟩,⟨Z2232,(R Z7515 u108 108),Z2232,Z2232⟩,Z3455⟩,⟨⟨Z522,Z6058,Z522,Z522⟩,⟨(R u93 Z1527 93),Z6858,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2456 u47 47) u64 64),Z7774,(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,Z3794⟩,⟨⟨(R Z721 u80 80),Z6280,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R (R Z1814 u97 97) u103 103),(R Z7153 u108 108),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,(R (R Z2649 u56 56) u60 60),Z5036⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5439 u56 56) u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R u88 (R (R Z1252 u72 72) u84 84) 88) u120 120),Z6562,(R (R u88 (R (R Z1252 u72 72) u84 84) 88) u120 120),(R (R u88 (R (R Z1252 u72 72) u84 84) 88) u120 120)⟩,⟨(R u39 (R u8 Z2034 8) 39),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u39 (R u8 Z2034 8) 39),(R u39 (R u8 Z2034 8) 39)⟩,(R Z3051 u127 127)⟩,⟨⟨(R (R (R u8 Z374 8) u16 16) u24 24),(R (R Z5814 u60 60) u124 124),(R (R (R u8 Z374 8) u16 16) u24 24),(R (R (R u8 Z374 8) u16 16) u24 24)⟩,⟨Z1414,(R Z6772 u108 108),Z1414,Z1414⟩,⟨Z2260,(R Z7556 u64 64),Z2260,Z2260⟩,Z3596⟩,⟨⟨Z555,(R (R Z6110 u16 16) u80 80),Z555,Z555⟩,⟨(R u63 (R u29 Z1566 29) 63),Z6923,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2507 113),(R Z7828 u108 108),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3861⟩,⟨⟨Z928,(R (R Z6316 u16 16) u80 80),Z928,Z928⟩,⟨Z1831,Z7239,Z1831,Z1831⟩,(R Z2755 u56 56),(R (R Z5098 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z191 u84 84),Z5526,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1336,Z6608,Z1336,Z1336⟩,⟨(R Z2133 u97 97),(R (R Z7459 u16 16) u80 80),(R Z2133 u97 97),(R Z2133 u97 97)⟩,(R u63 (R (R Z3237 u47 47) u61 61) 63)⟩,⟨⟨Z472,(R (R Z5970 u16 16) u80 80),Z472,Z472⟩,⟨(R (R Z1463 u84 84) u124 124),Z6795,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u109 Z2321 109),(R Z7622 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3647⟩,⟨⟨Z575,Z6170,Z575,Z575⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z7007,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,(R u113 Z2550 113),Z3886⟩,⟨⟨(R u20 Z992 20),Z6358,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1860,Z7309,Z1860,Z1860⟩,Z2787,(R (R Z5161 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z5176,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u20 Z1003 20),Z6378,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R Z1869 u108 108),Z7345,(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R (R (R Z2838 u103 103) u120 120) u127 127)⟩,⟨⟨(R u1 Z207 1),(R (R Z5556 u60 60) u124 124),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1345,(R Z6630 u108 108),Z1345,Z1345⟩,⟨Z2156,(R (R Z7465 u16 16) u80 80),Z2156,Z2156⟩,(R (R Z3314 u120 120) u127 127)⟩,⟨⟨Z483,Z5986,Z483,Z483⟩,⟨(R u29 Z1475 29),(R Z6805 u64 64),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2326 109),Z7703,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3684⟩,⟨⟨(R Z587 u16 16),Z6180,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u88 Z1650 88),(R Z7026 u64 64),(R u88 Z1650 88),(R u88 Z1650 88)⟩,(R u113 Z2555 113),(R (R Z4918 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5232 u60 60) u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 Z1132 88),Z6436,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1954,(R (R Z7398 u16 16) u80 80),Z1954,Z1954⟩,(R Z2969 u60 60)⟩,⟨⟨Z290,(R (R Z5669 u60 60) u124 124),Z290,Z290⟩,⟨Z1370,Z6692,Z1370,Z1370⟩,⟨Z2197,(R (R (R Z7485 u16 16) u64 64) u80 80),Z2197,Z2197⟩,Z3393⟩,⟨⟨Z504,Z6020,Z504,Z504⟩,⟨(R u93 Z1498 93),(R Z6841 u108 108),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2360 109),Z7742,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3758⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z6234 u16 16) u80 80),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R Z1760 u97 97),Z7101,(R Z1760 u97 97),(R Z1760 u97 97)⟩,(R u113 Z2604 113),Z5000⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5296,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u88 Z1181 88),Z6534,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u39 Z1978 39),(R (R Z7417 u16 16) u80 80),(R u39 Z1978 39),(R u39 Z1978 39)⟩,Z2999⟩,⟨⟨Z343,(R (R Z5771 u60 60) u124 124),Z343,Z343⟩,⟨Z1403,Z6743,Z1403,Z1403⟩,⟨(R Z2238 u108 108),(R Z7521 u64 64),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3464⟩,⟨⟨Z541,Z6072,Z541,Z541⟩,⟨(R u93 Z1532 93),(R Z6867 u108 108),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2475,Z7784,Z2475,Z2475⟩,Z3814⟩,⟨⟨(R Z750 u47 47),(R Z6292 u64 64),(R Z750 u47 47),(R Z750 u47 47)⟩,⟨Z1820,(R (R Z7173 u16 16) u80 80),Z1820,Z1820⟩,(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R Z5047 u56 56) u120 120)⟩⟩,⟨⟨⟨Z141,Z5455,Z141,Z141⟩,⟨(R u93 Z1287 93),Z6578,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u8 Z2048 8),(R (R Z7448 u16 16) u80 80),(R u8 Z2048 8),(R u8 Z2048 8)⟩,(R (R Z3181 u61 61) u64 64)⟩,⟨⟨Z406,(R (R (R (R Z5857 u56 56) u60 60) u120 120) u124 124),Z406,Z406⟩,⟨(R u20 Z1424 20),(R (R Z6782 u16 16) u80 80),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u45 Z2298 45),Z7583,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3618⟩,⟨⟨Z560,Z6134,Z560,Z560⟩,⟨(R u93 Z1581 93),(R (R Z6936 u16 16) u80 80),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R Z7842 u64 64),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,Z3875⟩,⟨⟨(R Z934 u81 81),(R (R Z6326 u16 16) u80 80),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1836,(R (R Z7294 u16 16) u80 80),Z1836,Z1836⟩,Z2770,(R (R Z5124 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5188 u56 56) u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u29 Z1044 29),Z6408,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 Z1906 109),Z7353,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u113 Z2921 113)⟩,⟨⟨(R u65 Z232 65),(R (R Z5584 u60 60) u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1350,(R Z6640 u108 108),Z1350,Z1350⟩,⟨Z2171,(R (R (R Z7469 u16 16) u80 80) u108 108),Z2171,Z2171⟩,Z3318⟩,⟨⟨Z489,Z5994,Z489,Z489⟩,⟨(R u93 Z1486 93),Z6812,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2331 45),(R Z7712 u108 108),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3716⟩,⟨⟨Z593,Z6194,Z593,Z593⟩,⟨(R Z1734 u33 33),Z7066,(R Z1734 u33 33),(R Z1734 u33 33)⟩,Z2574,Z4955⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5245,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 Z1136 88),Z6496,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1962,(R (R Z7403 u16 16) u80 80),Z1962,Z1962⟩,Z2979⟩,⟨⟨(R Z294 u72 72),(R (R Z5694 u56 56) u120 120),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1388,(R (R Z6716 u16 16) u80 80),Z1388,Z1388⟩,⟨Z2209,Z7492,Z2209,Z2209⟩,Z3413⟩,⟨⟨Z508,(R Z6028 u64 64),Z508,Z508⟩,⟨(R u29 Z1503 29),(R Z6847 u64 64),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2364 109),(R (R Z7753 u64 64) u108 108),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3762⟩,⟨⟨(R Z693 u16 16),Z6254,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1765,Z7128,Z1765,Z1765⟩,(R u113 Z2614 113),Z5010⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5310 u60 60) u124 124),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1186,(R Z6544 u108 108),Z1186,Z1186⟩,⟨(R u39 Z1989 39),(R (R Z7435 u16 16) u80 80),(R u39 Z1989 39),(R u39 Z1989 39)⟩,Z3041⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z5784 u56 56) u120 120),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1407,(R Z6763 u64 64),Z1407,Z1407⟩,⟨Z2243,Z7536,Z2243,Z2243⟩,Z3495⟩,⟨⟨Z545,Z6084,Z545,Z545⟩,⟨(R u93 Z1536 93),(R Z6873 u64 64),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R (R Z2486 u80 80) u108 108),(R Z7797 u108 108),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,Z3843⟩,⟨⟨(R Z773 u80 80),(R (R Z6298 u16 16) u80 80),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1824,(R (R Z7194 u16 16) u80 80),Z1824,Z1824⟩,(R u113 Z2708 113),Z5058⟩⟩,⟨⟨⟨(R u20 (R u8 Z160 8) 20),(R (R Z5478 u60 60) u124 124),(R u20 (R u8 Z160 8) 20),(R u20 (R u8 Z160 8) 20)⟩,⟨Z1307,Z6588,Z1307,Z1307⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z7452 u16 16) u64 64) u80 80),(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,Z3199⟩,⟨⟨(R u65 Z441 65),Z5954,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1440,(R (R (R Z6786 u16 16) u80 80) u108 108),Z1440,Z1440⟩,⟨(R u109 Z2314 109),Z7599,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3633⟩,⟨⟨Z564,Z6148,Z564,Z564⟩,⟨(R u93 Z1593 93),(R (R Z6941 u16 16) u80 80),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u49 Z2526 49),Z3879⟩,⟨⟨Z981,(R (R Z6334 u16 16) u80 80),Z981,Z981⟩,⟨Z1847,(R (R (R Z7300 u16 16) u80 80) u108 108),Z1847,Z1847⟩,Z2780,(R (R Z5135 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨Z35,Z5212,Z35,Z35⟩,⟨(R u93 Z1082 93),Z6416,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1931,(R Z7363 u108 108),Z1931,Z1931⟩,(R u113 Z2934 113)⟩,⟨⟨Z247,(R (R Z5622 u60 60) u124 124),Z247,Z247⟩,⟨Z1355,Z6656,Z1355,Z1355⟩,⟨(R Z2183 u108 108),(R (R (R (R Z7473 u16 16) u64 64) u80 80) u108 108),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3326⟩,⟨⟨Z496,(R Z6002 u108 108),Z496,Z496⟩,⟨(R u93 Z1490 93),Z6830,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2336 45),(R Z7722 u64 64),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3726⟩,⟨⟨(R Z612 u80 80),(R Z6208 u108 108),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1749,(R (R (R Z7075 u16 16) u80 80) u108 108),Z1749,Z1749⟩,(R u49 Z2578 49),(R (R Z4963 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5274 u60 60) u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1148,Z6510,Z1148,Z1148⟩,⟨Z1968,(R (R Z7407 u16 16) u80 80),Z1968,Z1968⟩,Z2991⟩,⟨⟨(R Z299 u72 72),(R (R Z5722 u60 60) u124 124),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1392,Z6726,Z1392,Z1392⟩,⟨Z2229,Z7498,Z2229,Z2229⟩,Z3436⟩,⟨⟨Z512,(R (R Z6044 u16 16) u80 80),Z512,Z512⟩,⟨(R u29 Z1508 29),(R Z6855 u64 64),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2421 109),Z7764,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3767⟩,⟨⟨(R Z718 u80 80),Z6270,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1800,Z7139,Z1800,Z1800⟩,Z2626,(R (R Z5025 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5432,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 Z1229 88),Z6554,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R (R u39 Z2001 39) u47 47),(R (R Z7439 u16 16) u80 80),(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,(R (R Z3048 u124 124) u127 127)⟩,⟨⟨(R u8 Z357 8),Z5800,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1411,Z6769,Z1411,Z1411⟩,⟨Z2251,Z7553,Z2251,Z2251⟩,Z3540⟩,⟨⟨Z550,Z6102,Z550,Z550⟩,⟨(R u29 Z1556 29),(R (R Z6886 u16 16) u80 80),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2499 49),(R Z7807 u64 64),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3850⟩,⟨⟨(R u20 Z894 20),(R (R Z6310 u16 16) u80 80),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1828,(R (R Z7200 u16 16) u80 80),Z1828,Z1828⟩,Z2734,Z5066⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),(R (R (R (R Z5503 u56 56) u60 60) u120 120) u124 124),(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨Z1327,(R Z6600 u64 64),Z1327,Z1327⟩,⟨(R u109 Z2116 109),(R (R Z7456 u16 16) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩,⟨⟨Z455,Z5962,Z455,Z455⟩,⟨(R Z1460 u84 84),(R (R Z6791 u16 16) u80 80),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u109 Z2318 109),Z7618,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3641⟩,⟨⟨Z569,Z6158,Z569,Z569⟩,⟨(R (R Z1629 u16 16) u64 64),Z6984,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R u49 Z2531 49),Z3883⟩,⟨⟨(R (R Z986 u81 81) u84 84),(R (R (R Z6346 u16 16) u64 64) u80 80),(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨Z1854,(R (R Z7305 u16 16) u80 80),Z1854,Z1854⟩,(R Z2784 u120 120),Z5146⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z5219 u60 60) u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1114,Z6426,Z1114,Z1114⟩,⟨Z1943,(R Z7377 u108 108),Z1943,Z1943⟩,Z2952⟩,⟨⟨Z267,(R (R Z5648 u56 56) u120 120),Z267,Z267⟩,⟨Z1359,(R Z6670 u64 64),Z1359,Z1359⟩,⟨Z2187,(R (R Z7477 u16 16) u80 80),Z2187,Z2187⟩,Z3335⟩,⟨⟨Z500,Z6012,Z500,Z500⟩,⟨(R u93 Z1494 93),Z6835,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2356 109),Z7735,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3733⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z6222,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1753,(R (R (R Z7081 u16 16) u64 64) u80 80),Z1753,Z1753⟩,(R u49 Z2590 49),Z4980⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5283,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u88 Z1177 88),Z6520,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1973,(R (R Z7413 u16 16) u80 80),Z1973,Z1973⟩,(R Z2995 u124 124)⟩,⟨⟨(R u39 (R u8 Z309 8) 39),(R (R (R (R Z5747 u56 56) u60 60) u120 120) u124 124),(R u39 (R u8 Z309 8) 39),(R u39 (R u8 Z309 8) 39)⟩,⟨Z1396,Z6734,Z1396,Z1396⟩,⟨Z2233,Z7516,Z2233,Z2233⟩,Z3456⟩,⟨⟨Z524,Z6060,Z524,Z524⟩,⟨(R u93 Z1528 93),(R Z6862 u64 64),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),(R Z7775 u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,Z3795⟩,⟨⟨Z722,Z6282,Z722,Z722⟩,⟨(R Z1815 u97 97),(R Z7154 u108 108),(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R (R Z2675 u120 120) u124 124),(R (R Z5038 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5440 u60 60) u124 124),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R u88 (R (R Z1253 u72 72) u84 84) 88) u120 120),Z6564,(R (R u88 (R (R Z1253 u72 72) u84 84) 88) u120 120),(R (R u88 (R (R Z1253 u72 72) u84 84) 88) u120 120)⟩,⟨(R u39 (R u8 Z2037 8) 39),(R (R Z7444 u16 16) u80 80),(R u39 (R u8 Z2037 8) 39),(R u39 (R u8 Z2037 8) 39)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R (R Z5840 u60 60) u124 124),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1416,Z6773,Z1416,Z1416⟩,⟨(R Z2265 u60 60),Z7579,(R Z2265 u60 60),(R Z2265 u60 60)⟩,Z3613⟩,⟨⟨Z556,Z6114,Z556,Z556⟩,⟨(R u29 Z1567 29),(R Z6925 u108 108),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2508 113),(R Z7830 u108 108),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3866⟩,⟨⟨(R (R Z930 u81 81) u84 84),(R (R Z6318 u16 16) u80 80),(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨Z1832,Z7278,Z1832,Z1832⟩,(R Z2757 u56 56),(R (R Z5099 u60 60) u124 124)⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u84 84),(R (R Z5529 u60 60) u124 124),(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨Z1341,Z6612,Z1341,Z1341⟩,⟨Z2136,(R (R (R Z7460 u16 16) u64 64) u80 80),Z2136,Z2136⟩,Z3306⟩,⟨⟨Z475,(R (R Z5972 u16 16) u80 80),Z475,Z475⟩,⟨(R (R Z1464 u84 84) u124 124),(R Z6799 u108 108),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u109 Z2322 109),Z7688,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3649⟩,⟨⟨Z579,Z6172,Z579,Z579⟩,⟨(R u88 Z1637 88),(R Z7017 u108 108),(R u88 Z1637 88),(R u88 Z1637 88)⟩,(R u113 Z2551 113),Z4909⟩,⟨⟨(R u20 Z993 20),Z6360,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1863,Z7314,Z1863,Z1863⟩,(R u63 (R u39 Z2807 39) 63),(R (R Z5162 u60 60) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24313 ok24313)
