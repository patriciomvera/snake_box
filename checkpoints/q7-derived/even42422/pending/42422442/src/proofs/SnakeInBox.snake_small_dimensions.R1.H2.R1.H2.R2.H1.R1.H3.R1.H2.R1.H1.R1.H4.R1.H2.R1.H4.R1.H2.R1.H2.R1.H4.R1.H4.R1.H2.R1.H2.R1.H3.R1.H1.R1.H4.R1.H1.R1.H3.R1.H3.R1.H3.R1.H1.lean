import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s32146 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 864777994370547742) (lf 57349) (lf 57349)) (node (lf 3154468903) (lf 7379562407478526738462) (lf 3154468903) (lf 3154468903)) (node (lf 14430134419) (lf 9372063005305799114848) (lf 14430134419) (lf 14430134419)) (node (lf 16980549861) (lf 1153011673687425032) (lf 16980549861) (lf 16980549861))) (node (node (lf 9597722763) (lf 1008905283517022260) (lf 9597722763) (lf 9597722763)) (node (lf 11437260579116744491030) (lf 1008916274136809512) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 9224371956932425629850) (lf 1130494775464869902) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 141303956054201) (lf 8781587005880947834894) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1237015) (lf 783713207050420254) (lf 1237015) (lf 1237015)) (node (lf 16980091061) (lf 7896026214343152943150) (lf 16980091061) (lf 16980091061)) (node (lf 1990891) (lf 1107975678689460260) (lf 1990891) (lf 1990891)) (node (lf 3227913) (lf 7969930278730879074340) (lf 3227913) (lf 3227913))) (node (node (lf 29140078370853) (lf 963880281889751112) (lf 29140078370853) (lf 29140078370853)) (node (lf 40136939708425) (lf 9371864823832450269238) (lf 40136939708425) (lf 40136939708425)) (node (lf 68726792478797) (lf 1062958374113345606) (lf 68726792478797) (lf 68726792478797)) (node (lf 3391835) (lf 1153040265150922822) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1597587) (lf 95660598951971) (lf 1597587) (lf 1597587)) (node (lf 1071961176664227982) (lf 9371864810638310735902) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 103367511432038939215151126) (lf 137997836648456) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 113039213253971786519461942) (lf 7969885227341442498568) (lf 113039213253971786519461942) (lf 113039213253971786519461942))) (node (node (lf 13758603405) (lf 918839882200670272) (lf 13758603405) (lf 13758603405)) (node (lf 9076653869361651826838) (lf 1135024762163740712) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510338135) (lf 738675560972320788) (lf 6510338135) (lf 6510338135)) (node (lf 14020088513050138345532) (lf 7305649325995941199894) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 118209782145159) (lf 117658213859368) (lf 118209782145159) (lf 118209782145159)) (node (lf 12953575599) (lf 117659421818926) (lf 12953575599) (lf 12953575599)) (node (lf 16443580645) (lf 1130534359494672422) (lf 16443580645) (lf 16443580645)) (node (lf 3440927) (lf 936849888703545382) (lf 3440927) (lf 3440927))) (node (node (lf 88858040197222780681601030) (lf 1144050655263965304) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 57730333745161) (lf 7896125303430559924288) (lf 57730333745161) (lf 57730333745161)) (node (lf 1067481769849749676) (lf 1071971070926241872) (lf 1067481769849749676) (lf 1067481769849749676)) (node (lf 3342697) (lf 1153051261475323992) (lf 3342697) (lf 3342697)))) (node (node (node (lf 11074117765) (lf 819749701120606252) (lf 11074117765) (lf 11074117765)) (node (lf 16308936883) (lf 864785690750451752) (lf 16308936883) (lf 16308936883)) (node (lf 5973401673) (lf 1130538755527983112) (lf 5973401673) (lf 5973401673)) (node (lf 140204310323383) (lf 828752500785184780) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 11745222791) (lf 1144024267454660680) (lf 11745222791) (lf 11745222791)) (node (lf 516123) (lf 7896071249239915102252) (lf 516123) (lf 516123)) (node (lf 1585320401457348688) (lf 140754333892628) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 9445881521099734106302) (lf 1153040261929697302) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1302683) (lf 819750800162471982) (lf 1302683) (lf 1302683)) (node (lf 17248559293) (lf 105565196386356) (lf 17248559293) (lf 17248559293)) (node (lf 16040927463) (lf 130854233006190) (lf 16040927463) (lf 16040927463)) (node (lf 3424565) (lf 127555697705028) (lf 3424565) (lf 3424565))) (node (node (lf 2751782921) (lf 7527046288075924013086) (lf 2751782921) (lf 2751782921)) (node (lf 1044953874766045320) (lf 9372062987713613070400) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 7449944145) (lf 140754334449752) (lf 7449944145) (lf 7449944145)) (lf 3391869))) (node (node (node (lf 11208302727) (lf 900815593925050414) (lf 11208302727) (lf 11208302727)) (node (lf 103916265447573) (lf 1144009971319816232) (lf 103916265447573) (lf 103916265447573)) (node (lf 680011) (lf 936833944040112140) (lf 680011) (lf 680011)) (node (lf 136905775554793) (lf 6125057700878335901710) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1204243) (lf 16912449603) (lf 1204243) (lf 1204243)) (node (lf 1400987) (lf 138550008840236) (lf 1400987) (lf 1400987)) (node (lf 827459) (lf 140747891458070) (lf 827459) (lf 827459)) (node (lf 1157564758855778496) (lf 1044936279626416164) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 1302685) (lf 1144013271868620852) (lf 1302685) (lf 1302685)) (node (lf 12027664485213765386246) (lf 7527136373262611120182) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 136904835899593) (lf 127553751547972) (lf 136904835899593) (lf 136904835899593)) (node (lf 3227973) (lf 140753461772398) (lf 3227973) (lf 3227973))) (node (node (lf 3020251173) (lf 7084360459103108497438) (lf 3020251173) (lf 3020251173)) (node (lf 8707854109071898132620) (lf 9298167931624653324364) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 68727597867061) (lf 1130538762238869612) (lf 68727597867061) (lf 68727597867061)) (lf 98966986522676)))) (node (node (node (node (lf 77978150488493595035746308) (lf 10940039198) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7449468967) (lf 8265006123018195828766) (lf 7449468967) (lf 7449468967)) (node (lf 134155184308434) (lf 1130480481410842632) (lf 134155184308434) (lf 134155184308434)) (node (lf 9298276040563618513076) (lf 1153012773199069192) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1207006482449645572) (lf 1144013272338382900) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 101717107859607) (lf 13690830888) (lf 101717107859607) (lf 101717107859607)) (node (lf 8389369933) (lf 891797947900542990) (lf 8389369933) (lf 8389369933)) (node (lf 9445854497302812229816) (lf 828744804740546580) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 3691241495) (lf 918821195871780894) (lf 3691241495) (lf 3691241495)) (node (lf 1564735) (lf 105564793733166) (lf 1564735) (lf 1564735)) (node (lf 1990819) (lf 138001058676774) (lf 1990819) (lf 1990819)) (node (lf 3195149) (lf 9002947946860493013028) (lf 3195149) (lf 3195149))) (node (node (lf 88255274414894044026257412) (lf 13691486284) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 57730333745223) (lf 139650191573046) (lf 57730333745223) (lf 57730333745223)) (node (lf 7315497005) (lf 1098987171132375110) (lf 7315497005) (lf 7315497005)) (node (lf 3440993) (lf 8781623070961850581072) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1409359877) (lf 100059182333987) (lf 1409359877) (lf 1409359877)) (node (lf 4362461225) (lf 138549069316126) (lf 4362461225) (lf 4362461225)) (node (lf 135804250415255) (lf 1130517864806744072) (lf 135804250415255) (lf 135804250415255)) (node (lf 140204444672243) (lf 7969930263337716285448) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 112711552835717) (lf 963877535526600768) (lf 112711552835717) (lf 112711552835717)) (node (lf 136902151184567) (lf 95669054717996) (lf 136902151184567) (lf 136902151184567)) (node (lf 6376054815) (lf 85222083821588) (lf 6376054815) (lf 6376054815)) (node (lf 9445872513900345131228) (lf 9076536757075279380502) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 963870385950048390) (lf 139648446742568) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12819292319) (lf 8265105211006091182126) (lf 12819292319) (lf 12819292319)) (node (lf 16443547813) (lf 12349300804) (lf 16443547813) (lf 16443547813)) (node (lf 3227941) (lf 8560226090190170095654) (lf 3227941) (lf 3227941))) (node (node (lf 100617059360903) (lf 810734797835272222) (lf 100617059360903) (lf 100617059360903)) (node (lf 128107668906183) (lf 9371864829330008408128) (lf 128107668906183) (lf 128107668906183)) (node (lf 1957999) (lf 1107999867945271376) (lf 1957999) (lf 1957999)) (node (lf 3309941) (lf 9076897092324469669996) (lf 3309941) (lf 3309941)))) (node (node (node (lf 1006706695) (lf 11544059948) (lf 1006706695) (lf 1006706695)) (node (lf 1482805) (lf 963864884028997672) (lf 1482805) (lf 1482805)) (node (lf 15101272279) (lf 1130481581190922252) (lf 15101272279) (lf 15101272279)) (node (lf 9372063017957968232630) (lf 7969732107153134878732) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 783713206178758790) (lf 13691805772) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1564861) (lf 109962706092076) (lf 1564861) (lf 1564861)) (node (lf 15101321425) (lf 85222218039318) (lf 15101321425) (lf 15101321425)) (node (lf 141304359002361) (lf 828753601907441700) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 12684861589) (lf 963865988238589998) (lf 12684861589) (lf 12684861589)) (node (lf 581699) (lf 112162266251316) (lf 581699) (lf 581699)) (node (lf 16577847527) (lf 135252279214107) (lf 16577847527) (lf 16577847527)) (node (lf 3359035) (lf 1107994372333289542) (lf 3359035) (lf 3359035))) (node (node (lf 7046766629) (lf 9297933719155262193694) (lf 7046766629) (lf 7046766629)) (node (lf 1053954476615417994) (lf 123158724870216) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 893033) (lf 1130534363923857512) (lf 893033) (lf 893033)) (lf 3539325))) (node (node (node (lf 13355835527) (lf 13087653934) (lf 13355835527) (lf 13355835527)) (node (lf 103915996881045) (lf 12214255656) (lf 103915996881045) (lf 103915996881045)) (node (lf 1810635) (lf 1062934733606715404) (lf 1810635) (lf 1810635)) (node (lf 141303956299961) (lf 7674584203072756809742) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 14161191059) (lf 1117010368419266646) (lf 14161191059) (lf 14161191059)) (node (lf 4362575925) (lf 9371909854331165917228) (lf 4362575925) (lf 4362575925)) (node (lf 843811) (lf 138001058660388) (lf 843811) (lf 843811)) (node (lf 3195139) (lf 936838887815807012) (lf 3195139) (lf 3195139))) (node (node (lf 1581213) (lf 12215091254) (lf 1581213) (lf 1581213)) (node (lf 127008023060679) (lf 9150449851752004452406) (lf 127008023060679) (lf 127008023060679)) (node (lf 1117020816129425608) (lf 130852286480452) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3162439) (lf 972886377069330500) (lf 3162439) (lf 3162439))) (node (node (lf 7315234829) (lf 9150395795362336374814) (lf 7315234829) (lf 7315234829)) (node (lf 53331750395977) (lf 123159664394326) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104933028083) (lf 1108016360619688046) (lf 139104933028083) (lf 139104933028083)) (lf 1278019)))) (node (node (node (node (lf 1597573) (lf 1008893184392585246) (lf 1597573) (lf 1597573)) (node (lf 96218744414351) (lf 109961766567966) (lf 96218744414351) (lf 96218744414351)) (node (lf 134155184259220) (lf 698140414741495816) (lf 134155184259220) (lf 134155184259220)) (node (lf 66528440377399) (lf 1044936277747367944) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 11610988683) (lf 13087719478) (lf 11610988683) (lf 11610988683)) (node (lf 135801968418983) (lf 1135019264605519912) (lf 135801968418983) (lf 135801968418983)) (node (lf 15101304989) (lf 972862741193359374) (lf 15101304989) (lf 15101304989)) (node (lf 2072827) (lf 7674584206371291693076) (lf 2072827) (lf 2072827))) (node (node (lf 47830836371475) (lf 1116979579476443166) (lf 47830836371475) (lf 47830836371475)) (node (lf 8523358271) (lf 9298023799943902789678) (lf 8523358271) (lf 8523358271)) (node (lf 7047258181) (lf 1130512369261789222) (lf 7047258181) (lf 7047258181)) (node (lf 3244303) (lf 8781623046772594769956) (lf 3244303) (lf 3244303))) (node (node (lf 125906229436549) (lf 1144026466008154188) (lf 125906229436549) (lf 125906229436549)) (node (lf 57729796874309) (lf 9298167919530025418806) (lf 57729796874309) (lf 57729796874309)) (node (lf 139104127639725) (lf 140750777180230) (lf 139104127639725) (lf 139104127639725)) (node (lf 3539297) (lf 8781695128555888640080) (lf 3539297) (lf 3539297)))) (node (node (node (lf 2483134469) (lf 112163272884264) (lf 2483134469) (lf 2483134469)) (node (lf 368681) (lf 9298122870339612098590) (lf 368681) (lf 368681)) (node (lf 9076798002144061571222) (lf 1130531058946473992) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140204444672215) (lf 1153040260990173192) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 9961448981879698046982) (lf 1144021520621748288) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 136351858475188) (lf 7527082324569524437036) (lf 136351858475188) (lf 136351858475188)) (node (lf 17114587351) (lf 1130517865612050452) (lf 17114587351) (lf 17114587351)) (node (lf 9335178535360133824700) (lf 1153012774138593302) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 5972877321) (lf 900814493943660588) (lf 5972877321) (lf 5972877321)) (node (lf 17114325151) (lf 9298167915131978907694) (lf 17114325151) (lf 17114325151)) (node (lf 7047274567) (lf 114361558589520) (lf 7047274567) (lf 7047274567)) (node (lf 3211559) (lf 9002983976757023670310) (lf 3211559) (lf 3211559))) (node (node (lf 819750800901554310) (lf 10603528222) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 119311039013001) (lf 138551351017536) (lf 119311039013001) (lf 119311039013001)) (node (lf 139654017663206) (lf 1044953871208480856) (lf 139654017663206) (lf 139654017663206)) (lf 3309943))) (node (node (node (lf 1543626759) (lf 1135001675037114412) (lf 1543626759) (lf 1543626759)) (node (lf 11363716799950764785700) (lf 810743593928343592) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 136903762043081) (lf 1130493675819008012) (lf 136903762043081) (lf 136903762043081)) (node (lf 2039929) (lf 9076536751577721241612) (lf 2039929) (lf 2039929))) (node (node (lf 1171593) (lf 1135019269370642508) (lf 1171593) (lf 1171593)) (node (lf 2056381) (lf 112161729380396) (lf 2056381) (lf 2056381)) (node (lf 17248821469) (lf 1130517865746268182) (lf 17248821469) (lf 17248821469)) (node (lf 141304358969537) (lf 7969741127546529169444) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 10551960965571011592206) (lf 1144009973333737518) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1663171) (lf 117659824472116) (lf 1663171) (lf 1663171)) (node (lf 16577781927) (lf 17181376667) (lf 16577781927) (lf 16577781927)) (node (lf 3375425) (lf 1071971072872398928) (lf 3375425) (lf 3375425))) (node (node (lf 1400875) (lf 7527055295275178770462) (lf 1400875) (lf 1400875)) (node (lf 59928820162573) (lf 9372062992111659581512) (lf 59928820162573) (lf 59928820162573)) (node (lf 1990771) (lf 1130538761970434152) (lf 1990771) (lf 1990771)) (lf 3441023))) (node (node (node (lf 7305658333200028598407) (lf 1144009973803499566) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 9002857885867424759956) (lf 900825483422728232) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1827019) (lf 1098963530625744908) (lf 1827019) (lf 1827019)) (node (lf 141303956283625) (lf 9002749776382260445198) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1220629) (lf 1135030264486920288) (lf 1220629) (lf 1220629)) (node (lf 8389107765) (lf 7084360467899201519662) (lf 8389107765) (lf 8389107765)) (node (lf 1925349) (lf 936838892849070116) (lf 1925349) (lf 1925349)) (node (lf 3326211) (lf 140748494766116) (lf 3326211) (lf 3326211))) (node (node (lf 123158188507292) (lf 1135007172125491254) (lf 123158188507292) (lf 123158188507292)) (node (lf 963880284776317062) (lf 7896107283534492270646) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7449976939) (lf 17181139012) (lf 7449976939) (lf 7449976939)) (node (lf 3293511) (lf 140751447654468) (lf 3293511) (lf 3293511))) (node (node (lf 130303739076749) (lf 7379517371482252951582) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027432137) (lf 138553498501216) (lf 14027432137) (lf 14027432137)) (node (lf 139104664576181) (lf 140754334695542) (lf 139104664576181) (lf 139104664576181)) (lf 138549405122684)))) (node (node (node (node (lf 1597575) (lf 1135014319085289502) (lf 1597575) (lf 1597575)) (node (lf 855780147877691534) (lf 112160789856286) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 48934106488855) (lf 1130494775062216712) (lf 48934106488855) (lf 48934106488855)) (node (lf 69826975260727) (lf 972852292208853000) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 10537246853) (lf 1135007172595253302) (lf 10537246853) (lf 10537246853)) (node (lf 7010591510958326464662) (lf 16643981352) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16980353229) (lf 1071941932995690510) (lf 16980353229) (lf 16980353229)) (node (lf 2072701) (lf 9076861015148939018260) (lf 2072701) (lf 2072701))) (node (node (lf 118209782145171) (lf 100066027552808) (lf 118209782145171) (lf 118209782145171)) (node (lf 4228243487) (lf 112161863598126) (lf 4228243487) (lf 4228243487)) (node (lf 7852564549) (lf 1044926383417786406) (lf 7852564549) (lf 7852564549)) (node (lf 3490073) (lf 9003056033251550101540) (lf 3490073) (lf 3490073))) (node (node (lf 1026919682161262724) (lf 16912711804) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 57729259970569) (lf 7896107289032050409536) (lf 57729259970569) (lf 57729259970569)) (node (lf 130307497500845) (lf 1044949473161969744) (lf 130307497500845) (lf 130307497500845)) (node (lf 3342691) (lf 1153051260938453072) (lf 3342691) (lf 3342691)))) (node (node (node (lf 9463472261) (lf 136350381572136) (lf 9463472261) (lf 9463472261)) (node (lf 1466419) (lf 9372062969021915398174) (lf 1466419) (lf 1466419)) (node (lf 1777753) (lf 1130534357481406472) (lf 1777753) (lf 1777753)) (node (lf 136905775308983) (lf 6051171644292049518604) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1215997190170861574) (lf 963880277192015907) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 499763) (lf 7896026213243641315372) (lf 499763) (lf 499763)) (node (lf 1843297) (lf 1062934734143586324) (lf 1843297) (lf 1843297)) (node (lf 14093884496544365527102) (lf 1044936278686892054) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 153937533648904) (lf 1116987276057837612) (lf 153937533648904) (lf 153937533648904)) (node (lf 141300197744825) (lf 7527091336166825705524) (lf 141300197744825) (lf 141300197744825)) (node (lf 7449927719) (lf 127555698122856) (lf 7449927719) (lf 7449927719)) (node (lf 3506473) (lf 9076861025044543668262) (lf 3506473) (lf 3506473))) (node (node (lf 8486322024707295297670) (lf 6420241643651337650206) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 972891882211819656) (lf 9371909865326282195008) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 139654017630382) (lf 1130534362850115672) (lf 139654017630382) (lf 139654017630382)) (lf 3506553))) (node (node (node (lf 4764917767) (lf 810743593928343587) (lf 4764917767) (lf 4764917767)) (node (lf 101716973740181) (lf 11677319208) (lf 101716973740181) (lf 101716973740181)) (node (lf 1117015867454570696) (lf 138001058463756) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 1693419988264583256) (lf 1153035863212032012) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 14026907785) (lf 15033172035) (lf 14026907785) (lf 14026907785)) (node (lf 2056383) (lf 9298077842039919706156) (lf 2056383) (lf 2056383)) (node (lf 17248821457) (lf 1071941933532561430) (lf 17248821457) (lf 17248821457)) (node (lf 1157564759124410592) (lf 101166076166180) (lf 1157564759124410592) (lf 1157564759124410592))) (node (node (lf 10671546511) (lf 12080873524) (lf 10671546511) (lf 10671546511)) (node (lf 97926681079912863791333380) (lf 139650057355316) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8121032745) (lf 114359611818052) (lf 8121032745) (lf 8121032745)) (node (lf 3522881) (lf 140751985377368) (lf 3522881) (lf 3522881))) (node (node (lf 15772000427) (lf 9150368773764572102686) (lf 15772000427) (lf 15772000427)) (node (lf 130306155323533) (lf 138552156323916) (lf 130306155323533) (lf 130306155323533)) (node (lf 16577880243) (lf 1130534364192292972) (lf 16577880243) (lf 16577880243)) (lf 107212988186654))) (node (node (node (lf 13490004103) (lf 918841538447507508) (lf 13490004103) (lf 13490004103)) (node (lf 1499191) (lf 1144019866924613672) (lf 1499191) (lf 1499191)) (node (lf 2056403) (lf 698139315632504846) (lf 2056403) (lf 2056403)) (node (lf 136905641238713) (lf 1153012773601722382) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10537312389) (lf 1144052854756982908) (lf 10537312389) (lf 10537312389)) (node (lf 12953559197) (lf 9297969756748374245422) (lf 12953559197) (lf 12953559197)) (node (lf 1925351) (lf 1130531060825522212) (lf 1925351) (lf 1925351)) (node (lf 3482023) (lf 8707755005684329529380) (lf 3482023) (lf 3482023))) (node (node (lf 1368227) (lf 1116998271174115392) (lf 1368227) (lf 1368227)) (node (lf 1646665) (lf 112162400469046) (lf 1646665) (lf 1646665)) (node (lf 16040943787) (lf 972886381565771846) (lf 16040943787) (lf 16040943787)) (node (lf 3424599) (lf 1108015258624950340) (lf 3424599) (lf 3424599))) (node (node (lf 1062952877763674252) (lf 8264961087021922041886) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1761491) (lf 9150593984532266614870) (lf 1761491) (lf 1761491)) (node (lf 139104933028021) (lf 828752500516749320) (lf 139104933028021) (lf 139104933028021)) (lf 774708756708950046))))) (node (node (node (node (node (lf 90117) (lf 900827138461597726) (lf 90117) (lf 90117)) (node (lf 3154468879) (lf 7527136360068471586846) (lf 3154468879) (lf 3154468879)) (node (lf 14564352149) (lf 9372081019704308629600) (lf 14564352149) (lf 14564352149)) (node (lf 139104664461493) (lf 828753600028393480) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 7453250302387237781643) (lf 1116991674574110772) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11437512784544503578646) (lf 1117002666804314152) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1810525) (lf 101165472792590) (lf 1810525) (lf 1810525)) (node (lf 136904835801273) (lf 1153035863346249742) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 2080563219) (lf 810734804814692382) (lf 2080563219) (lf 2080563219)) (node (lf 12684992669) (lf 8264961095818015064110) (lf 12684992669) (lf 12684992669)) (node (lf 1925315) (lf 140748495478820) (lf 1925315) (lf 1925315)) (node (lf 3293449) (lf 8560226089090658467876) (lf 3293449) (lf 3293449))) (node (node (lf 88255274414894044227608610) (lf 1008916278163537992) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 48933703852103) (lf 117659958689846) (lf 48933703852103) (lf 48933703852103)) (node (lf 68726792478765) (lf 1130533262130511942) (lf 68726792478765) (lf 68726792478765)) (node (lf 3318163) (lf 1153049061244076102) (lf 3318163) (lf 3318163)))) (node (node (node (lf 7158066364012550996100) (lf 95668450738216) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8781505959233624260750) (lf 117658348077086) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 122610110881991) (lf 891797947497889800) (lf 122610110881991) (lf 122610110881991)) (node (lf 113038991888536552793096246) (lf 8560181037701221892104) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 13758734477) (lf 918841539252813888) (lf 13758734477) (lf 13758734477)) (node (lf 9076653868811560468630) (lf 1135030259721961512) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8523620447) (lf 747682760227078164) (lf 8523620447) (lf 8523620447)) (node (lf 114852565098911132447113276) (lf 7674584207470803320854) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 819742003734659206) (lf 123155772080168) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12953575583) (lf 123156980039726) (lf 12953575583) (lf 12953575583)) (node (lf 15638241445) (lf 1107976778201088038) (lf 15638241445) (lf 15638241445)) (node (lf 3490079) (lf 1044936279760633894) (lf 3490079) (lf 3490079))) (node (node (lf 88859811084653856798556166) (lf 1144052854287220860) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 119311039013063) (lf 8265060184905422045248) (lf 119311039013063) (lf 119311039013063)) (node (lf 1135037413930401964) (lf 1130534362313244752) (lf 1135037413930401964) (lf 1135037413930401964)) (node (lf 3285391) (lf 1153052360986968152) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11074183301) (lf 864785697394393132) (lf 11074183301) (lf 11074183301)) (node (lf 12282388627) (lf 900814488306286632) (lf 12282388627) (lf 12282388627)) (node (lf 8120901719) (lf 140747891343368) (lf 8120901719) (lf 8120901719)) (node (lf 140204310192311) (lf 738667309266403340) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 11745353871) (lf 1144024269602144328) (lf 11745353871) (lf 11745353871)) (node (lf 1007679) (lf 9150449846254446313516) (lf 1007679) (lf 1007679)) (node (lf 1585320401457315920) (lf 738675561106538518) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 9445881521099733975230) (lf 1153049058022850582) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1269907) (lf 864786796436258862) (lf 1269907) (lf 1269907)) (node (lf 17248559289) (lf 8265006135112823734324) (lf 17248559289) (lf 17248559289)) (node (lf 16577798375) (lf 138004682702958) (lf 16577798375) (lf 16577798375)) (node (lf 3359031) (lf 17181376580) (lf 3359031) (lf 3359031))) (node (node (lf 7046766631) (lf 94568603549726) (lf 7046766631) (lf 7046766631)) (node (lf 15772262603) (lf 9372081002112122585152) (lf 15772262603) (lf 15772262603)) (node (lf 909417) (lf 1062977065811017832) (lf 909417) (lf 909417)) (lf 3416479))) (node (node (node (lf 13355786375) (lf 900815587818102830) (lf 13355786375) (lf 13355786375)) (node (lf 101716973625493) (lf 819754091852234792) (lf 101716973625493) (lf 101716973625493)) (node (lf 104576584825608356753915930) (lf 972862741059141644) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 136905775554745) (lf 828752500919402510) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1543675923) (lf 16913031292) (lf 1543675923) (lf 1543675923)) (node (lf 2056363) (lf 8265105209906579554348) (lf 2056363) (lf 2056363)) (node (lf 827427) (lf 140754333909014) (lf 827427) (lf 827427)) (node (lf 1157563659344150720) (lf 1107986674409717796) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 12953313437) (lf 864791194482769974) (lf 12953313437) (lf 12953313437)) (node (lf 12027736542807803314182) (lf 105565330604086) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1117020816129425608) (lf 138004279394372) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3260741) (lf 140753864425588) (lf 3260741) (lf 3260741))) (node (node (lf 59926403964965) (lf 7527082316872943042590) (lf 59926403964965) (lf 59926403964965)) (node (lf 1062970472097464460) (lf 9298276018015710412876) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 13724936103172250681396) (lf 140754334613612) (lf 13724936103172250681396) (lf 13724936103172250681396)) (lf 100066498150454)))) (node (node (node (node (lf 1106053) (lf 10603749406) (lf 1106053) (lf 1106053)) (node (lf 7449468943) (lf 9150449838557864919070) (lf 7449468943) (lf 7449468943)) (node (lf 120960776290452) (lf 698136016694919176) (lf 120960776290452) (lf 120960776290452)) (node (lf 2023543) (lf 891813890416492552) (lf 2023543) (lf 2023543))) (node (node (lf 9887797121270128132100) (lf 1144013269854871604) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 135802102669479) (lf 963882476215304232) (lf 135802102669479) (lf 135802102669479)) (node (lf 1843421) (lf 1130512367651176462) (lf 1843421) (lf 1843421)) (node (lf 9187586568371679461560) (lf 828752501322055700) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 5838725143) (lf 10604478494) (lf 5838725143) (lf 5838725143)) (node (lf 4362592311) (lf 7896071250339426730030) (lf 4362592311) (lf 4362592311)) (node (lf 8929278100447367282850) (lf 91269867536422) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3244301) (lf 9076734923155465437220) (lf 3244301) (lf 3244301))) (node (node (lf 99517413499013) (lf 963882480913006668) (lf 99517413499013) (lf 99517413499013)) (node (lf 48933166964745) (lf 8265105215404137693238) (lf 48933166964745) (lf 48933166964745)) (node (lf 68726792429645) (lf 1130537660177088582) (lf 68726792429645) (lf 68726792429645)) (node (lf 3473761) (lf 9002983999846767853648) (lf 3473761) (lf 3473761)))) (node (node (node (lf 2483101701) (lf 109955994943523) (lf 2483101701) (lf 2483101701)) (node (lf 385065) (lf 139648580960286) (lf 385065) (lf 385065)) (node (lf 135804116066455) (lf 972862740790706184) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905775538391) (lf 1153035862943596552) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 112711552966797) (lf 1008911876090257472) (lf 112711552966797) (lf 112711552966797)) (node (lf 136902151184565) (lf 7895990184446622285868) (lf 136902151184565) (lf 136902151184565)) (node (lf 8523603999) (lf 891797948303196180) (lf 8523603999) (lf 8523603999)) (node (lf 9445872513900345131196) (lf 1153011674626949142) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 963870386419851398) (lf 783720903631814700) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 17114325175) (lf 9150548926545760272430) (lf 17114325175) (lf 17114325175)) (node (lf 1892455) (lf 16845832260) (lf 1892455) (lf 1892455)) (node (lf 3309861) (lf 8781587019075087368230) (lf 3309861) (lf 3309861))) (node (node (lf 127005875364007) (lf 819741997224230942) (lf 127005875364007) (lf 127005875364007)) (node (lf 119310502125705) (lf 117660629778496) (lf 119310502125705) (lf 119310502125705)) (node (lf 8523735087) (lf 1130538760359821392) (lf 8523735087) (lf 8523735087)) (node (lf 3162487) (lf 1153056760375722092) (lf 3162487) (lf 3162487)))) (node (node (node (lf 1543577607) (lf 13087637548) (lf 1543577607) (lf 1543577607)) (node (lf 33538661720085) (lf 1008900880973791272) (lf 33538661720085) (lf 33538661720085)) (node (lf 14564384969) (lf 698139315498287116) (lf 14564384969) (lf 14564384969)) (node (lf 9150697582724241866934) (lf 8560027917512914272268) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 9597722761) (lf 963882483530252364) (lf 9597722761) (lf 9597722761)) (node (lf 1548467) (lf 7896107278036934131756) (lf 1548467) (lf 1548467)) (node (lf 17248821471) (lf 891797948437413910) (lf 17248821471) (lf 17248821471)) (node (lf 141304359002337) (lf 747687702660694052) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 8117414155484147122316) (lf 1008901984512376878) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 614467) (lf 7896125296833490157620) (lf 614467) (lf 614467)) (node (lf 16040911047) (lf 135252279517302) (lf 16040911047) (lf 16040911047)) (node (lf 3391803) (lf 140750777417798) (lf 3391803) (lf 3391803))) (node (node (lf 57727112224777) (lf 9371720695450234617886) (lf 57727112224777) (lf 57727112224777)) (node (lf 1679437) (lf 138551887888456) (lf 1679437) (lf 1679437)) (node (lf 893009) (lf 1099005862830047336) (lf 893009) (lf 893009)) (lf 3359103))) (node (node (node (lf 11208417415) (lf 1008901984982138926) (lf 11208417415) (lf 11208417415)) (node (lf 134702322458773) (lf 1008906378532012072) (lf 134702322458773) (lf 134702322458773)) (node (lf 2056413) (lf 1130533258238197772) (lf 2056413) (lf 2056413)) (node (lf 136905775456473) (lf 8560027918612425900046) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 12013723795) (lf 1135024766928781398) (lf 12013723795) (lf 12013723795)) (node (lf 4362575917) (lf 9298167914032467279916) (lf 4362575917) (lf 4362575917)) (node (lf 942115) (lf 90170355908644) (lf 942115) (lf 942115)) (node (lf 3219847) (lf 972867685371641892) (lf 3219847) (lf 3219847))) (node (node (lf 1843357) (lf 963870386285101110) (lf 1843357) (lf 1843357)) (node (lf 118210990497927) (lf 9298023804341949300790) (lf 118210990497927) (lf 118210990497927)) (node (lf 136355080093896) (lf 138004682096708) (lf 136355080093896) (lf 136355080093896)) (node (lf 3211591) (lf 1044943972181000260) (lf 3211591) (lf 3211591))) (node (node (lf 59926403915789) (lf 9297969747952281223198) (lf 59926403915789) (lf 59926403915789)) (node (lf 5436448841) (lf 136353804124246) (lf 5436448841) (lf 5436448841)) (node (lf 16712114419) (lf 1130538762373087342) (lf 16712114419) (lf 16712114419)) (lf 1597596)))) (node (node (node (node (lf 1138823) (lf 1116982328389730334) (lf 1138823) (lf 1138823)) (node (lf 131403384971431) (lf 7896107270340352737310) (lf 131403384971431) (lf 131403384971431)) (node (lf 134155184308372) (lf 1130485978969063432) (lf 134155184308372) (lf 134155184308372)) (node (lf 69827109511255) (lf 140749837500424) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 13758472331) (lf 963877534855512118) (lf 13758472331) (lf 13758472331)) (node (lf 105015642742935) (lf 1144026463994478632) (lf 105015642742935) (lf 105015642742935)) (node (lf 1810637) (lf 1044920335231418382) (lf 1810637) (lf 1810637)) (node (lf 2089211) (lf 8560027921910960783380) (lf 2089211) (lf 2089211))) (node (node (lf 47832447049751) (lf 1134993977985957918) (lf 47832447049751) (lf 47832447049751)) (node (lf 4228309039) (lf 9371810776238875213870) (lf 4228309039) (lf 4228309039)) (node (lf 7047258149) (lf 936839992360697894) (lf 7047258149) (lf 7047258149)) (node (lf 3375385) (lf 9076770951952484466724) (lf 3375385) (lf 3375385))) (node (node (lf 810742502000967812) (lf 14362574934) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 44535120437257) (lf 9298276005921082507318) (lf 44535120437257) (lf 44535120437257)) (node (lf 130307900154029) (lf 140754334302278) (lf 130307900154029) (lf 130307900154029)) (node (lf 3162467) (lf 1153049061915164752) (lf 3162467) (lf 3162467)))) (node (node (node (lf 4630618117) (lf 1335336) (lf 4630618117) (lf 4630618117)) (node (lf 532525) (lf 9371909846634584522782) (lf 532525) (lf 532525)) (node (lf 9076770979996205891734) (lf 1062934733338279944) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 140204444672183) (lf 9003056017858387312648) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1215988393071165446) (lf 918844288233209928) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 136352328261814) (lf 98967589650476) (lf 136352328261814) (lf 136352328261814)) (node (lf 14967038111) (lf 972862741596012564) (lf 14967038111) (lf 14967038111)) (node (lf 2089087) (lf 891813891356016662) (lf 2089087) (lf 2089087))) (node (node (lf 5972860937) (lf 918828892453175340) (lf 5972860937) (lf 5972860937)) (node (lf 1581121) (lf 9371954891426951331886) (lf 1581121) (lf 1581121)) (node (lf 7047274535) (lf 138002669437008) (lf 7047274535) (lf 7047274535)) (node (lf 3227943) (lf 1153040263003439142) (lf 3227943) (lf 3227943))) (node (node (lf 1035927981531652258) (lf 1008893184392364062) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 128107132035209) (lf 139650862661696) (lf 128107132035209) (lf 128107132035209)) (node (lf 1144045712696983726) (lf 1130531064315183192) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3342711))) (node (node (node (lf 2617368583) (lf 1135001672419401772) (lf 2617368583) (lf 2617368583)) (node (lf 11363716799950764785684) (lf 819750793317302312) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 15101272265) (lf 747682759690207244) (lf 15101272265) (lf 15101272265)) (node (lf 66528440393833) (lf 1153011673955860492) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 14026924169) (lf 1144026468625399884) (lf 14026924169) (lf 14026924169)) (node (lf 1564851) (lf 7896125292435443646508) (lf 1564851) (lf 1564851)) (node (lf 141302345441489) (lf 1044920335768289302) (lf 141302345441489) (lf 141302345441489)) (node (lf 141304224751809) (lf 8560036937906308562980) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 10551960982613777399830) (lf 819754098697355316) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1728707) (lf 123157382692916) (lf 1728707) (lf 1728707)) (node (lf 15503777959) (lf 17181925560) (lf 15503777959) (lf 15503777959)) (node (lf 3408193) (lf 140751448506448) (lf 3408193) (lf 3408193))) (node (node (lf 3154485291) (lf 95668115193886) (lf 3154485291) (lf 3154485291)) (node (lf 59928551661581) (lf 9372081006510169096264) (lf 59928551661581) (lf 59928551661581)) (node (lf 7986913395) (lf 140753058881640) (lf 7986913395) (lf 7986913395)) (lf 3506559))) (node (node (node (lf 1122313) (lf 819754099167117364) (lf 1122313) (lf 1122313)) (node (lf 9002839869819446395028) (lf 918839882200645672) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 2056415) (lf 1130537656284774412) (lf 2056415) (lf 2056415)) (node (lf 141303956283609) (lf 9076536752677232869390) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 10537312403) (lf 1144037461594194016) (lf 10537312403) (lf 10537312403)) (node (lf 8389107757) (lf 7527082325669036064814) (lf 8389107757) (lf 8389107757)) (node (lf 1990885) (lf 1130517866685792292) (lf 1990885) (lf 1990885)) (node (lf 3350935) (lf 7674737337554715590692) (lf 3350935) (lf 3350935))) (node (node (lf 303139) (lf 1144014371380248630) (lf 303139) (lf 303139)) (node (lf 1035937878814244998) (lf 9150485880549023481910) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16040960235) (lf 17181925444) (lf 16040960235) (lf 16040960235)) (node (lf 3342663) (lf 1044953867785797700) (lf 3342663) (lf 3342663))) (node (node (lf 846771849111306380) (lf 7527091324072197799966) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 15101206733) (lf 139653010145376) (lf 15101206733) (lf 15101206733)) (node (lf 16443662517) (lf 6124958618387998687240) (lf 16443662517) (lf 16443662517)) (lf 139648916750462)))) (node (node (node (node (lf 1204363) (lf 1144001175226966046) (lf 1204363) (lf 1204363)) (node (lf 1071961176664260774) (lf 7896125284738862252062) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 65426915254295) (lf 101165472743432) (lf 65426915254295) (lf 65426915254295)) (node (lf 65428660084791) (lf 1044909887320522760) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 11610988677) (lf 1135007169977540662) (lf 11610988677) (lf 11610988677)) (node (lf 9076653869361651925158) (lf 16912449576) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14832738461) (lf 1130534357884059662) (lf 14832738461) (lf 14832738461)) (node (lf 14020088513050675347548) (lf 6125057705276382412822) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 100615985488007) (lf 109961632350248) (lf 100615985488007) (lf 100615985488007)) (node (lf 8523341871) (lf 7896125293534955274286) (lf 8523341871) (lf 8523341871)) (node (lf 7852564517) (lf 1130531060959739942) (lf 7852564517) (lf 7852564517)) (node (lf 3522841) (lf 1153049058962374692) (lf 3522841) (lf 3522841))) (node (node (lf 8412526040113556504708) (lf 17046929534) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57730333810761) (lf 9150485886046581620800) (lf 57730333810761) (lf 57730333810761)) (node (lf 139104127393965) (lf 1130531063778312272) (lf 139104127393965) (lf 139104127393965)) (node (lf 3178857) (lf 1153052360450097232) (lf 3178857) (lf 3178857)))) (node (node (node (lf 10000343173) (lf 783720904101576748) (lf 10000343173) (lf 10000343173)) (node (lf 3691421747) (lf 9372080983420424912926) (lf 3691421747) (lf 3691421747)) (node (lf 53332287348809) (lf 1098963530357309448) (lf 53332287348809) (lf 53332287348809)) (node (lf 140204310421719) (lf 6051198665889813790732) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 10671480971) (lf 963880284506996808) (lf 10671480971) (lf 10671480971)) (node (lf 499739) (lf 7379562415175108132908) (lf 499739) (lf 499739)) (node (lf 12986944728738600517712) (lf 1071941933398343700) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 115457101795695841518534718) (lf 1107986673470193686) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 153937533632520) (lf 1135001674567352364) (lf 153937533632520) (lf 153937533632520)) (node (lf 17248559295) (lf 7896026217641687826484) (lf 17248559295) (lf 17248559295)) (node (lf 7986798663) (lf 138004280049768) (lf 7986798663) (lf 7986798663)) (node (lf 3211569) (lf 9076897053841562697766) (lf 3211569) (lf 3211569))) (node (node (lf 2751782949) (lf 6641602572536254922782) (lf 2751782949) (lf 2751782949)) (node (lf 1044949476249747592) (lf 9150593972437638709312) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1144045712696983726) (lf 1130537661385048152) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3187075))) (node (node (node (lf 4765048839) (lf 810743601377476654) (lf 4765048839) (lf 4765048839)) (node (lf 99517816152213) (lf 963865983540641832) (lf 99517816152213) (lf 99517816152213)) (node (lf 778333) (lf 85221546950668) (lf 778333) (lf 778333)) (node (lf 1693419988264484952) (lf 1153040261258608652) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 1712269) (lf 15033983072) (lf 1712269) (lf 1712269)) (node (lf 1466539) (lf 9371864818334892130348) (lf 1466539) (lf 1466539)) (node (lf 9445746397716005191888) (lf 1130534358420930582) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 1157564759124410560) (lf 891813892295540772) (lf 1157564759124410560) (lf 1157564759124410560))) (node (node (lf 14966579351) (lf 1008905283047260212) (lf 14966579351) (lf 14966579351)) (node (lf 11953940559313576148996) (lf 8265105214304626065460) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7047028777) (lf 138002668585028) (lf 7047028777) (lf 7047028777)) (node (lf 3547567) (lf 140753059119208) (lf 3547567) (lf 3547567))) (node (node (lf 11745452171) (lf 9297942726354516951070) (lf 11745452171) (lf 11745452171)) (node (lf 1062970472298815690) (lf 139651667968076) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 16309182643) (lf 1099008061853302892) (lf 16309182643) (lf 16309182643)) (lf 10940022824))) (node (node (node (lf 13490004101) (lf 12080144436) (lf 13490004101) (lf 13490004101)) (node (lf 65424633258007) (lf 918844280247222312) (lf 65424633258007) (lf 65424633258007)) (node (lf 1728667) (lf 698140415144149006) (lf 1728667) (lf 1728667)) (node (lf 136905641107641) (lf 936849887092932622) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 12147990677) (lf 1144052852273938499) (lf 12147990677) (lf 12147990677)) (node (lf 16980123837) (lf 7084369475098456277038) (lf 16980123837) (lf 16980123837)) (node (lf 1990887) (lf 1062939682415673380) (lf 1990887) (lf 1990887)) (node (lf 3547567) (lf 8781541981979301953572) (lf 3547567) (lf 3547567))) (node (node (lf 1400995) (lf 1135012669683630144) (lf 1400995) (lf 1400995)) (node (lf 44535120453701) (lf 7896125297933001785398) (lf 44535120453701) (lf 44535120453701)) (node (lf 9224444023324234301610) (lf 1130522267014070342) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3490135) (lf 7969930297422576746566) (lf 3490135) (lf 3490135))) (node (node (lf 8707709974640019669132) (lf 9150404802561591132190) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1990867) (lf 9298167937122211463254) (lf 1990867) (lf 1990867)) (node (lf 16712114405) (lf 7674584199774221926408) (lf 16712114405) (lf 16712114405)) (lf 783715955963707422))))) (node (node (node (node (node (lf 155653) (lf 918821190502998046) (lf 155653) (lf 155653)) (node (lf 7449468971) (lf 105563719991326) (lf 7449468971) (lf 7449468971)) (node (lf 14832836757) (lf 9372081032898448162936) (lf 14832836757) (lf 14832836757)) (node (lf 16980549813) (lf 7969741112153366380552) (lf 16980549813) (lf 16980549813))) (node (node (lf 1155085) (lf 1135006073083625524) (lf 1155085) (lf 1155085)) (node (lf 101717107957927) (lf 1135017065582231592) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510321741) (lf 138001058480142) (lf 6510321741) (lf 6510321741)) (node (lf 9445854497302812360920) (lf 1153040261392826382) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 5838659603) (lf 819742004069449758) (lf 5838659603) (lf 5838659603)) (node (lf 16980091053) (lf 9297978763947629002798) (lf 16980091053) (lf 16980091053)) (node (lf 1925283) (lf 140754334023716) (lf 1925283) (lf 1925283)) (node (lf 3326217) (lf 8707800041680603316260) (lf 3326217) (lf 3326217))) (node (node (lf 88255274378863047984037892) (lf 1117002669220626504) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57729796874311) (lf 123157516910646) (lf 57729796874311) (lf 57729796874311)) (node (lf 8389501005) (lf 1071965573368102982) (lf 8389501005) (lf 8389501005)) (node (lf 3375457) (lf 9076861042636729712710) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1089541) (lf 107214061027368) (lf 1089541) (lf 1089541)) (node (lf 3154485289) (lf 123155906297886) (lf 3154485289) (lf 3154485289)) (node (lf 135804250415303) (lf 1130512367248523272) (lf 135804250415303) (lf 135804250415303)) (node (lf 113039213253971785714155574) (lf 8707754990291166740488) (lf 113039213253971785714155574) (lf 113039213253971785714155574))) (node (node (lf 95118293049477) (lf 12885450816) (lf 95118293049477) (lf 95118293049477)) (node (lf 106115288719541) (lf 1144037459110920232) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510338079) (lf 101165472841748) (lf 6510338079) (lf 6510338079)) (node (lf 141304224719085) (lf 8560027923010472411158) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 963857191810515078) (lf 136349911810088) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 17114341567) (lf 136351119769646) (lf 17114341567) (lf 17114341567)) (node (lf 16443613413) (lf 140748629696550) (lf 16443613413) (lf 16443613413)) (node (lf 3178789) (lf 140749837746214) (lf 3178789) (lf 3178789))) (node (node (lf 88859811120682653817520134) (lf 774706000279437342) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 128107132035271) (lf 9150503900445091135552) (lf 128107132035271) (lf 128107132035271)) (node (lf 9298226494919463764140) (lf 1098992668690514000) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3457393) (lf 9076861061328427384936) (lf 3457393) (lf 3457393)))) (node (node (node (lf 738671712145571973) (lf 918828892922937388) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 16308953267) (lf 918828887084204072) (lf 16308953267) (lf 16308953267)) (node (lf 6510288969) (lf 140754333794312) (lf 6510288969) (lf 6510288969)) (node (lf 9372063017957968363734) (lf 7305649320498383061004) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 96217938911371) (lf 13691543628) (lf 96217938911371) (lf 96217938911371)) (node (lf 417835) (lf 9371810775139363586092) (lf 417835) (lf 417835)) (node (lf 1585320401323098192) (lf 747682760361295894) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 9445881521099197104318) (lf 9076861016248450646038) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1269899) (lf 900815593455288366) (lf 1269899) (lf 1269899)) (node (lf 1153027620231151800) (lf 9371810779537410097204) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15638257863) (lf 134152767889524) (lf 15638257863) (lf 15638257863)) (node (lf 3408183) (lf 972886383511928902) (lf 3408183) (lf 3408183))) (node (node (lf 57727112241161) (lf 7895981169550786134046) (lf 57727112241161) (lf 57727112241161)) (node (lf 13758980235) (lf 112163608428616) (lf 13758980235) (lf 13758980235)) (node (lf 909393) (lf 1130533264412213352) (lf 909393) (lf 909393)) (lf 3441021))) (node (node (node (lf 10134610055) (lf 900827139535339566) (lf 10134610055) (lf 10134610055)) (node (lf 134702591025317) (lf 864790088797028392) (lf 134702591025317) (lf 134702591025317)) (node (lf 1827037) (lf 1044920335097200652) (lf 1827037) (lf 1827037)) (node (lf 141303956300009) (lf 738668408778031118) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 10134659219) (lf 17046683715) (lf 10134659219) (lf 10134659219)) (node (lf 2056347) (lf 9150548925446248644652) (lf 2056347) (lf 2056347)) (node (lf 942183) (lf 747687708499165220) (lf 942183) (lf 942183)) (node (lf 3162371) (lf 140749837729828) (lf 3162371) (lf 3162371))) (node (node (lf 1581215) (lf 900819991501799478) (lf 1581215) (lf 1581215)) (node (lf 98531217821732469624815622) (lf 7896071254737473241142) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136355080093924) (lf 129752774836292) (lf 136355080093924) (lf 136355080093924)) (node (lf 3293509) (lf 140753998643318) (lf 3293509) (lf 3293509))) (node (node (lf 3020201997) (lf 98966650126366) (lf 3020201997) (lf 3020201997)) (node (lf 1062970472298815628) (lf 9372062994310682837068) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 13724918087124272316468) (lf 1099009161364930670) (lf 13724918087124272316468) (lf 13724918087124272316468)) (lf 105564056289344)))) (node (node (node (node (lf 1204357) (lf 13087522846) (lf 1204357) (lf 1204357)) (node (lf 25841409253391) (lf 9298023791147809767454) (lf 25841409253391) (lf 25841409253391)) (node (lf 1098999269854691476) (lf 1130481580922486792) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 69827109511283) (lf 936849886690279432) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 1207006484530044932) (lf 1144021519816441908) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 135802102669463) (lf 1008918473160097832) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101305037) (lf 936833944174329870) (lf 15101305037) (lf 15101305037)) (node (lf 1024123) (lf 738671707312914452) (lf 1024123) (lf 1024123))) (node (node (lf 5838921751) (lf 963857192145567774) (lf 5838921751) (lf 5838921751)) (node (lf 4362592303) (lf 8265006131814288850990) (lf 4362592303) (lf 4362592303)) (node (lf 1876069) (lf 137999849914406) (lf 1876069) (lf 1876069)) (node (lf 3162383) (lf 1153035864822644772) (lf 3162383) (lf 3162383))) (node (node (lf 125906229502117) (lf 1117004868243882060) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729259986953) (lf 9298122883533751631926) (lf 57729259986953) (lf 57729259986953)) (node (lf 68726792233005) (lf 1107994370387132486) (lf 68726792233005) (lf 68726792233005)) (node (lf 3490145) (lf 1153040265822011472) (lf 3490145) (lf 3490145)))) (node (node (node (lf 4630585349) (lf 109962102112296) (lf 4630585349) (lf 4630585349)) (node (lf 532527) (lf 8265105202209998159902) (lf 532527) (lf 532527)) (node (lf 9076798002144061571270) (lf 1130522262853320712) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 136905775538359) (lf 8560262102494514708488) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 7527046286980775231620) (lf 1135012667535679552) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 105565532897460) (lf 8264925065921484406828) (lf 105565532897460) (lf 105565532897460)) (node (lf 15101321431) (lf 1130512368053829652) (lf 15101321431) (lf 15101321431)) (node (lf 9445872513900345000124) (lf 828753600967917590) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1543675913) (lf 810742501396086828) (lf 1543675913) (lf 1543675913)) (node (lf 12819226783) (lf 9298122879135705120814) (lf 12819226783) (lf 12819226783)) (node (lf 7449944167) (lf 108864000450630) (lf 7449944167) (lf 7449944167)) (node (lf 3326245) (lf 1153035864956862502) (lf 3326245) (lf 3326245))) (node (node (lf 127005338427527) (lf 864777994169024542) (lf 127005338427527) (lf 127005338427527)) (node (lf 128106595147913) (lf 123158187999296) (lf 128106595147913) (lf 128106595147913)) (node (lf 140203773485231) (lf 140751448268880) (lf 140203773485231) (lf 140203773485231)) (lf 3252619))) (node (node (node (lf 2617319431) (lf 1008900885470511148) (lf 2617319431) (lf 2617319431)) (node (lf 64324987297813) (lf 1135001672419213352) (lf 64324987297813) (lf 64324987297813)) (node (lf 16711885015) (lf 698140415009931276) (lf 16711885015) (lf 16711885015)) (node (lf 9372063017957162926262) (lf 8781388846397831544844) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1171597) (lf 1008918479804039244) (lf 1171597) (lf 1171597)) (node (lf 1548459) (lf 8265042159511796252716) (lf 1548459) (lf 1548459)) (node (lf 15101305049) (lf 1130512368188047382) (lf 15101305049) (lf 15101305049)) (node (lf 141304359002305) (lf 7305658340891777351716) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 1302559) (lf 1116988375569465390) (lf 1302559) (lf 1302559)) (node (lf 680003) (lf 9150503893848021368884) (lf 680003) (lf 680003)) (node (lf 16040911015) (lf 138005219573878) (lf 16040911015) (lf 16040911015)) (node (lf 3522875) (lf 972891881070067792) (lf 3522875) (lf 3522875))) (node (node (lf 7046766601) (lf 6641611579735509680158) (lf 7046766601) (lf 7046766601)) (node (lf 59928820162629) (lf 139651399532616) (lf 59928820162629) (lf 59928820162629)) (node (lf 860241) (lf 1130537662458789992) (lf 860241) (lf 860241)) (lf 3383707))) (node (node (node (lf 13355901063) (lf 1116988376039227438) (lf 13355901063) (lf 13355901063)) (node (lf 6936804533563976614036) (lf 1135007169977434152) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1810587) (lf 1071941932861472780) (lf 1810587) (lf 1810587)) (node (lf 136905775456441) (lf 8707601871202370748430) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14161207443) (lf 1117015863829921888) (lf 14161207443) (lf 14161207443)) (node (lf 8389140541) (lf 9372062976718496792620) (lf 8389140541) (lf 8389140541)) (node (lf 106994141370981130044981282) (lf 891802896575283236) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293443) (lf 1044925280483311652) (lf 3293443) (lf 3293443))) (node (node (lf 15101075613) (lf 1008906382558887990) (lf 15101075613) (lf 15101075613)) (node (lf 127008023044231) (lf 9371810780636921724982) (lf 127008023044231) (lf 127008023044231)) (node (lf 136355080077512) (lf 134150821412932) (lf 136355080077512) (lf 136355080077512)) (node (lf 3227975) (lf 140750776483908) (lf 3227975) (lf 3227975))) (node (node (lf 130303739125925) (lf 9371756724247253647390) (lf 130303739125925) (lf 130303739125925)) (node (lf 6510223437) (lf 138552827412566) (lf 6510223437) (lf 6510223437)) (node (lf 136905641320629) (lf 140754334629998) (lf 136905641320629) (lf 136905641320629)) (lf 117658684194902)))) (node (node (node (node (lf 1204359) (lf 1134996726899245086) (lf 1204359) (lf 1204359)) (node (lf 131404458746023) (lf 9150485867354883948574) (lf 131404458746023) (lf 131404458746023)) (node (lf 1761367) (lf 738675560167014408) (lf 1761367) (lf 1761367)) (node (lf 69827109511223) (lf 891787497708224520) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 112710479093899) (lf 1008906383028650038) (lf 112710479093899) (lf 112710479093899)) (node (lf 135802505322663) (lf 14362001448) (lf 135802505322663) (lf 135802505322663)) (node (lf 2072797) (lf 1130531059349127182) (lf 2072797) (lf 2072797)) (node (lf 2056435) (lf 936849887495585812) (lf 2056435) (lf 2056435))) (node (node (lf 100615985488019) (lf 1144001177240715294) (lf 100615985488019) (lf 100615985488019)) (node (lf 4228309023) (lf 109962840309806) (lf 4228309023) (lf 4228309023)) (node (lf 7315693637) (lf 1130517866820010022) (lf 7315693637) (lf 7315693637)) (node (lf 3408153) (lf 1153040262869221412) (lf 3408153) (lf 3408153))) (node (node (lf 1026919682631049378) (lf 15033663584) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 57730333745221) (lf 7527172407557188288576) (lf 57730333745221) (lf 57730333745221)) (node (lf 139104127590605) (lf 972891879123910736) (lf 139104127590605) (lf 139104127590605)) (node (lf 3195235) (lf 8781713142954398154832) (lf 3195235) (lf 3195235)))) (node (node (node (lf 4630683653) (lf 1597480) (lf 4630683653) (lf 4630683653)) (node (lf 532521) (lf 9298167906335885885470) (lf 532521) (lf 532521)) (node (lf 9076798002144061472918) (lf 1130533257969762312) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 136905775440087) (lf 1153049057083326472) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 1215997189164187654) (lf 13422362691) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 136352328261812) (lf 7084369473998944649260) (lf 136352328261812) (lf 136352328261812)) (node (lf 17114587295) (lf 1130522263658627092) (lf 17114587295) (lf 17114587295)) (node (lf 14093884496544902529118) (lf 936849887629803542) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 153933104447496) (lf 11544002604) (lf 153933104447496) (lf 153933104447496)) (node (lf 175926223028284) (lf 9298276001523035996206) (lf 175926223028284) (lf 175926223028284)) (node (lf 7986864231) (lf 118759605100632) (lf 7986864231) (lf 7986864231)) (node (lf 3309863) (lf 9003056034351061729318) (lf 3309863) (lf 3309863))) (node (node (lf 1035923583015338118) (lf 1134993975837786142) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 128107668906121) (lf 8265105220901695832128) (lf 128107668906121) (lf 128107668906121)) (node (lf 131407344877742) (lf 1062968269717995608) (lf 131407344877742) (lf 131407344877742)) (lf 3424633))) (node (node (node (lf 4764852231) (lf 1135014320024813612) (lf 4764852231) (lf 4764852231)) (node (lf 11363716799950764670996) (lf 864786790262095912) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 16711950553) (lf 1130494775330652172) (lf 16711950553) (lf 16711950553)) (node (lf 66528440295513) (lf 140749837533196) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1712271) (lf 14362001475) (lf 1712271) (lf 1712271)) (node (lf 1564843) (lf 8265060173910305767468) (lf 1564843) (lf 1564843)) (node (lf 15101272273) (lf 1130531059885998102) (lf 15101272273) (lf 15101272273)) (node (lf 141304224555201) (lf 9002758795676143108132) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 10551960982613777399822) (lf 864790094971142196) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 11953940561512800755778) (lf 136351522422836) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 1908841) (lf 108862053597252) (lf 1908841) (lf 1908841)) (node (lf 3440961) (lf 1071975470918910040) (lf 3440961) (lf 3440961))) (node (node (lf 11745468587) (lf 7895990176750040891422) (lf 11745468587) (lf 11745468587)) (node (lf 100344827939109294114947084) (lf 117661435084876) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16577896691) (lf 140754334580840) (lf 16577896691) (lf 16577896691)) (lf 3539327))) (node (node (node (lf 4899282953) (lf 878307492533633076) (lf 4899282953) (lf 4899282953)) (node (lf 9002857884217955877012) (lf 12885426216) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1826971) (lf 1107970729880502284) (lf 1826971) (lf 1826971)) (node (lf 141303956283577) (lf 1153011674090078222) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 12147925139) (lf 1135043456478969976) (lf 12147925139) (lf 12147925139)) (node (lf 12953559221) (lf 98967723868206) (lf 12953559221) (lf 12953559221)) (node (lf 1876163) (lf 972867689868099620) (lf 1876163) (lf 1876163)) (node (lf 3416479) (lf 7969885242734605287460) (lf 3416479) (lf 3416479))) (node (node (lf 319523) (lf 918839887569453120) (lf 319523) (lf 319523)) (node (lf 8486466154191170060422) (lf 9298059833138968330294) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906726059) (lf 936857584546742342) (lf 15906726059) (lf 15906726059)) (node (lf 3391821) (lf 140751984590916) (lf 3391821) (lf 3391821))) (node (node (lf 1062952877763674276) (lf 100066161770526) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 15101206729) (lf 139654620758136) (lf 15101206729) (lf 15101206729)) (node (lf 139104933028069) (lf 8559928836122088685576) (lf 139104933028069) (lf 139104933028069)) (lf 89620801191966)))) (node (node (node (node (lf 1335435) (lf 94568939094056) (lf 1335435) (lf 1335435)) (node (lf 1071952929991475342) (lf 9150503881753393463326) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 65426780905495) (lf 138001058430984) (lf 65426780905495) (lf 65426780905495)) (node (lf 69826975031351) (lf 140746615717896) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 13758472325) (lf 1144014371850010678) (lf 13758472325) (lf 13758472325)) (node (lf 9076653869361651925142) (lf 17046683688) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16980353181) (lf 1107970730014720014) (lf 16980353181) (lf 16980353181)) (node (lf 14020088513050675347516) (lf 828752501456273430) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 118208171532423) (lf 112160655638568) (lf 118208171532423) (lf 118208171532423)) (node (lf 8523341855) (lf 8265060175009817395246) (lf 8523341855) (lf 8523341855)) (node (lf 6778560549) (lf 1062940781927301158) (lf 6778560549) (lf 6778560549)) (node (lf 3359007) (lf 9076861023945032040484) (lf 3359007) (lf 3359007))) (node (node (lf 1368103) (lf 1135024764311535702) (lf 1368103) (lf 1368103)) (node (lf 48933703852041) (lf 9298059838636526469184) (lf 48933703852041) (lf 48933703852041)) (node (lf 1135037413930598604) (lf 1062963871671484496) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3211625) (lf 1153049062452035672) (lf 3211625) (lf 3211625)))) (node (node (node (lf 11074084997) (lf 878297596391964716) (lf 11074084997) (lf 11074084997)) (node (lf 12282405043) (lf 783720896249823272) (lf 12282405043) (lf 12282405043)) (node (lf 66526963769431) (lf 1130537656016338952) (lf 66526963769431) (lf 66526963769431)) (node (lf 140204310421687) (lf 6051207673089068548108) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 11745222795) (lf 1117002669690388552) (lf 11745222795) (lf 11745222795)) (node (lf 1007677) (lf 7527136367765052981292) (lf 1007677) (lf 1007677)) (node (lf 12986944728738600517712) (lf 1130534358286712852) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 141304358953199) (lf 140749837615126) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 253979) (lf 1144008873822109740) (lf 253979) (lf 253979)) (node (lf 12953559225) (lf 7379562419573154644020) (lf 12953559225) (lf 12953559225)) (node (lf 7986798631) (lf 129754721378412) (lf 7986798631) (lf 7986798631)) (node (lf 3244337) (lf 108863999754308) (lf 3244337) (lf 3244337))) (node (node (lf 22542605918217) (lf 6715389548831227346974) (lf 22542605918217) (lf 22542605918217)) (node (lf 1044953874296258696) (lf 9298167925027583557696) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 7449976913) (lf 1130538760896692312) (lf 7449976913) (lf 7449976913)) (lf 3219847))) (node (node (node (lf 9597689991) (lf 819750800632234030) (lf 9597689991) (lf 9597689991)) (node (lf 134702322573477) (lf 1008901980485435432) (lf 134702322573477) (lf 134702322573477)) (node (lf 761939) (lf 891797947766325260) (lf 761939) (lf 761939)) (node (lf 1693419988130267224) (lf 9076861010750892507148) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1712265) (lf 16644333688) (lf 1712265) (lf 1712265)) (node (lf 1466523) (lf 117659287601196) (lf 1466523) (lf 1466523)) (node (lf 843877) (lf 1107970730551590934) (lf 843877) (lf 843877)) (node (lf 9482770506747171569856) (lf 936849888569327652) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 12819095695) (lf 1116991674104348724) (lf 12819095695) (lf 12819095695)) (node (lf 11953940561512599404548) (lf 9298122882434240004148) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 108807751456828358694338600) (lf 118757658394692) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3178821) (lf 1108015263054217324) (lf 3178821) (lf 3178821))) (node (node (lf 15772016811) (lf 9371729702649489375262) (lf 15772016811) (lf 15772016811)) (node (lf 990906280989769868) (lf 9150548943038434689100) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 9224480056519836713138) (lf 1130537662727225452) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 94568940011564))) (node (node (node (lf 109960357789828) (lf 13087703092) (lf 109960357789828) (lf 109960357789828)) (node (lf 65425170161703) (lf 13422362664) (lf 65425170161703) (lf 65425170161703)) (node (lf 2056395) (lf 738675560569667598) (lf 2056395) (lf 2056395)) (node (lf 141303956185305) (lf 140749837549582) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 12147925125) (lf 86871887904798) (lf 12147925125) (lf 12147925125)) (node (lf 12685058221) (lf 7379517380278345973806) (lf 12685058221) (lf 12685058221)) (node (lf 1892547) (lf 1130533259848810532) (lf 1892547) (lf 1892547)) (node (lf 3178761) (lf 9076689887159191650340) (lf 3178761) (lf 3178761))) (node (node (lf 1466531) (lf 918844285615964232) (lf 1466531) (lf 1466531)) (node (lf 48933166964805) (lf 9150503894947532996662) (lf 48933166964805) (lf 48933166964805)) (node (lf 1941613) (lf 1044943975603830854) (lf 1941613) (lf 1941613)) (node (lf 3539287) (lf 1153035867104346182) (lf 3539287) (lf 3539287))) (node (node (lf 1062952877763625100) (lf 9297978755151535980574) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1728659) (lf 9371954913417183887446) (lf 1728659) (lf 1728659)) (node (lf 136905641205941) (lf 7969732104954111623176) (lf 136905641205941) (lf 136905641205941)) (lf 810737553727979550))))) (node (node (node (node (node (lf 90119) (lf 918841536971112478) (lf 90119) (lf 90119)) (node (lf 3154436111) (lf 7896071241543333707806) (lf 3154436111) (lf 3154436111)) (node (lf 16443449493) (lf 698134917183275016) (lf 16443449493) (lf 16443449493)) (node (lf 16443547829) (lf 9002758780282980319240) (lf 16443547829) (lf 16443547829))) (node (node (lf 1206988890263601156) (lf 1135006070465912884) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 105015777091751) (lf 1144024264971190312) (lf 105015777091751) (lf 105015777091751)) (node (lf 8389402717) (lf 85221681168398) (lf 8389402717) (lf 8389402717)) (node (lf 9445854497302812360888) (lf 9076861011850404134926) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 2080563207) (lf 864778000343236638) (lf 2080563207) (lf 2080563207)) (node (lf 16980091037) (lf 7527136368864564609070) (lf 16980091037) (lf 16980091037)) (node (lf 1990851) (lf 101166211096614) (lf 1990851) (lf 1990851)) (node (lf 3178765) (lf 8781587017975575740452) (lf 3178765) (lf 3178765))) (node (node (lf 88255274414891845003001860) (lf 1135017067730141256) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 44535120453641) (lf 136351656640566) (lf 44535120453641) (lf 44535120453641)) (node (lf 8389500973) (lf 1130534361642156102) (lf 8389500973) (lf 8389500973)) (node (lf 3408225) (lf 8560262142076933308496) (lf 3408225) (lf 3408225)))) (node (node (node (lf 872488965) (lf 98966985670696) (lf 872488965) (lf 872488965)) (node (lf 385069) (lf 136350046027806) (lf 385069) (lf 385069)) (node (lf 119311441649815) (lf 936833943771676680) (lf 119311441649815) (lf 119311441649815)) (node (lf 113039213249465437307715638) (lf 1153030365385375752) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 112710479093893) (lf 13087801408) (lf 112710479093893) (lf 112710479093893)) (node (lf 136901614297269) (lf 1144052852273938472) (lf 136901614297269) (lf 136901614297269)) (node (lf 8523604055) (lf 138001058529300) (lf 8523604055) (lf 8523604055)) (node (lf 141304224653501) (lf 8781388851895389683734) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 963870386419851410) (lf 138548935098408) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12819292335) (lf 138550143057966) (lf 12819292335) (lf 12819292335)) (node (lf 15906676901) (lf 140754334040102) (lf 15906676901) (lf 15906676901)) (node (lf 3195173) (lf 7969930279830390702118) (lf 3195173) (lf 3195173))) (node (node (lf 88859811120685952352403462) (lf 783713199668396062) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114912455614601) (lf 9298077853035035983936) (lf 114912455614601) (lf 114912455614601)) (node (lf 1135037413527748780) (lf 1130537660848177232) (lf 1135037413527748780) (lf 1135037413527748780)) (node (lf 3178869) (lf 9076870070726705397868) (lf 3178869) (lf 3178869)))) (node (node (node (lf 1105927) (lf 918841537910636588) (lf 1105927) (lf 1105927)) (node (lf 8929043885775664726162) (lf 11543085096) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8120967257) (lf 698136016963354636) (lf 8120967257) (lf 8120967257)) (node (lf 9372063017957968363702) (lf 7674584201973245181964) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 96217938911367) (lf 13690830915) (lf 96217938911367) (lf 96217938911367)) (node (lf 94905178124558540946620442) (lf 7527172396562072010796) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 15101321433) (lf 101165472858134) (lf 15101321433) (lf 15101321433)) (node (lf 9408965512754617893054) (lf 1153056754604359702) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10537312397) (lf 11678220334) (lf 10537312397) (lf 10537312397)) (node (lf 565315) (lf 109963242962996) (lf 565315) (lf 565315)) (node (lf 15638257831) (lf 138005085356148) (lf 15638257831) (lf 15638257831)) (node (lf 3424567) (lf 1044943977549987910) (lf 3424567) (lf 3424567))) (node (node (lf 2751766537) (lf 9150359766565317345310) (lf 2751766537) (lf 2751766537)) (node (lf 15772246155) (lf 117661166649416) (lf 15772246155) (lf 15772246155)) (node (lf 7315726417) (lf 1071984265065775208) (lf 7315726417) (lf 7315726417)) (lf 3506557))) (node (node (node (lf 11208351879) (lf 918841538044854318) (lf 11208351879) (lf 11208351879)) (node (lf 134702591025301) (lf 900819985864507432) (lf 134702591025301) (lf 134702591025301)) (node (lf 1810643) (lf 1130531059214909452) (lf 1810643) (lf 1810643)) (node (lf 141303956299993) (lf 7305649321597894688782) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 12013707411) (lf 17047249022) (lf 12013707411) (lf 12013707411)) (node (lf 9224227824150015983770) (lf 9298122878036193493036) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 843843) (lf 101166076878884) (lf 843843) (lf 843843)) (node (lf 3187075) (lf 891802890871013412) (lf 3187075) (lf 3187075))) (node (node (lf 1843359) (lf 918834390011314230) (lf 1843359) (lf 1843359)) (node (lf 12027736550504384708614) (lf 8265006136212335362102) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 128108541542600) (lf 138004547862596) (lf 128108541542600) (lf 128108541542600)) (node (lf 3342661) (lf 936857579513495620) (lf 3342661) (lf 3342661))) (node (node (lf 7315234853) (lf 7896017198347805163550) (lf 7315234853) (lf 7315234853)) (node (lf 1712209) (lf 9372081008709192351820) (lf 1712209) (lf 1712209)) (node (lf 13724936103172250566708) (lf 1130537662861443182) (lf 13724936103172250566708) (lf 13724936103172250566708)) (lf 1335452)))) (node (node (node (node (lf 1335429) (lf 1008895937332641822) (lf 1335429) (lf 1335429)) (node (lf 61026049777679) (lf 9371810767442782191646) (lf 61026049777679) (lf 61026049777679)) (node (lf 134154915823764) (lf 698139315229851656) (lf 134154915823764) (lf 134154915823764)) (node (lf 66528440377431) (lf 972878683709308936) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 10537246859) (lf 878307492667850806) (lf 10537246859) (lf 10537246859)) (node (lf 100617327796375) (lf 1117004865827602472) (lf 100617327796375) (lf 100617327796375)) (node (lf 16980386013) (lf 1130517865209397262) (lf 16980386013) (lf 16980386013)) (node (lf 1040507) (lf 7305649324896429572116) (lf 1040507) (lf 1040507))) (node (node (lf 30238650327059) (lf 1008893188419354654) (lf 30238650327059) (lf 30238650327059)) (node (lf 4362592287) (lf 9150449847353957941294) (lf 4362592287) (lf 4362592287)) (node (lf 7852597349) (lf 891803996086911014) (lf 7852597349) (lf 7852597349)) (node (lf 3211535) (lf 8560262117887677497380) (lf 3211535) (lf 3211535))) (node (node (lf 125905692565637) (lf 1135019266753396812) (lf 125905692565637) (lf 125905692565637)) (node (lf 48933703852101) (lf 9371909859828724056118) (lf 48933703852101) (lf 48933703852101)) (node (lf 139104127639757) (lf 1130538759688732742) (lf 139104127639757) (lf 139104127639757)) (node (lf 3514795) (lf 8707908152260916215888) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1409392645) (lf 112155286634531) (lf 1409392645) (lf 1409392645)) (node (lf 4362444841) (lf 9150548917749667250206) (lf 4362444841) (lf 4362444841)) (node (lf 8191327264458147414166) (lf 1044920334828765192) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 140204444672231) (lf 8707836055084459556872) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 1171471) (lf 1144019866924638272) (lf 1171471) (lf 1171471)) (node (lf 1116998273120780468) (lf 9297942734051098345516) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 17114603743) (lf 936833944576983060) (lf 17114603743) (lf 17114603743)) (node (lf 9445872513899808129212) (lf 9076545764274534137878) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 5972877333) (lf 819749700650844204) (lf 5972877333) (lf 5972877333)) (node (lf 17114325167) (lf 9150593962542034059310) (lf 17114325167) (lf 17114325167)) (node (lf 7986815079) (lf 138001998348358) (lf 7986815079) (lf 7986815079)) (node (lf 3162407) (lf 8560262118987189125158) (lf 3162407) (lf 3162407))) (node (node (lf 127005875298439) (lf 900806791724859422) (lf 127005875298439) (lf 127005875298439)) (node (lf 128107668971721) (lf 136352327729216) (lf 128107668971721) (lf 128107668971721)) (node (lf 140203773452463) (lf 140754334384208) (lf 140203773452463) (lf 140203773452463)) (lf 3277175))) (node (node (node (lf 4764803079) (lf 1116987276527599660) (lf 4764803079) (lf 4764803079)) (node (lf 11363464594523139899412) (lf 1144008871808172072) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 136904298930391) (lf 738675560435449868) (lf 136904298930391) (lf 136904298930391)) (node (lf 9372058511608756486326) (lf 9002749775282748817420) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 14026924173) (lf 1135019264605519939) (lf 14026924173) (lf 14026924173)) (node (lf 1548443) (lf 9298059827641410191404) (lf 1548443) (lf 1548443)) (node (lf 15101305041) (lf 936833944711200790) (lf 15101305041) (lf 15101305041)) (node (lf 141304358969569) (lf 7674593222366639472676) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 10551816850382935736334) (lf 1135002774078980142) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1630403) (lf 9298077846437966217268) (lf 1630403) (lf 1630403)) (node (lf 16577781959) (lf 17181376539) (lf 16577781959) (lf 16577781959)) (node (lf 3350935) (lf 1044949475108126800) (lf 3350935) (lf 3350935))) (node (node (lf 10920940888539839889416) (lf 7084333437505344225310) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 44535388872717) (lf 9150548940839411433544) (lf 44535388872717) (lf 44535388872717)) (node (lf 1657385143260479568) (lf 1108013062084804712) (lf 1657385143260479568) (lf 1657385143260479568)) (lf 3408255))) (node (node (node (lf 13356032135) (lf 1135002774548742190) (lf 13356032135) (lf 13356032135)) (node (lf 9002857885867424759972) (lf 1144014369366392872) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1827027) (lf 1130534357749841932) (lf 1827027) (lf 1827027)) (node (lf 136905775325369) (lf 8781388847497343172622) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 7748434236364146507923) (lf 1135030262339436640) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4094074925) (lf 9372080991117006307372) (lf 4094074925) (lf 4094074925)) (node (lf 1892581) (lf 1130512369127571492) (lf 1892581) (lf 1892581)) (node (lf 3318163) (lf 1107975676206022692) (lf 3318163) (lf 3318163))) (node (node (lf 1843393) (lf 1116992773615976502) (lf 1843393) (lf 1843393)) (node (lf 1035945575462789314) (lf 109963377180726) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1925227) (lf 135250333057092) (lf 1925227) (lf 1925227)) (node (lf 3260743) (lf 972891874627551300) (lf 3260743) (lf 3260743))) (node (node (lf 130304812884133) (lf 7084369466302363254814) (lf 130304812884133) (lf 130304812884133)) (node (lf 6510223433) (lf 139652339056726) (lf 6510223433) (lf 6510223433)) (node (lf 16980549875) (lf 140754334679156) (lf 16980549875) (lf 16980549875)) (lf 123155772080195)))) (node (node (node (node (lf 1335431) (lf 1134993975838007326) (lf 1335431) (lf 1335431)) (node (lf 131403384938639) (lf 9298059819944828796958) (lf 131403384938639) (lf 131403384938639)) (node (lf 65426915254343) (lf 747682759421771784) (lf 65426915254343) (lf 65426915254343)) (node (lf 66528440148023) (lf 936823494653018120) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 112711552835723) (lf 1116992774085738550) (lf 112711552835723) (lf 112711552835723)) (node (lf 135801968320663) (lf 15033172008) (lf 135801968320663) (lf 135801968320663)) (node (lf 1810589) (lf 1062934733740933134) (lf 1810589) (lf 1810589)) (node (lf 2056427) (lf 140749837598740) (lf 2056427) (lf 2056427))) (node (node (lf 118208171532435) (lf 95667980976168) (lf 118208171532435) (lf 118208171532435)) (node (lf 8523341879) (lf 9150485876150976970798) (lf 8523341879) (lf 8523341879)) (node (lf 7315693605) (lf 972868789379727398) (lf 7315693605) (lf 7315693605)) (node (lf 3424537) (lf 8781695104366632828964) (lf 3424537) (lf 3424537))) (node (node (lf 1026915284114751620) (lf 16644276344) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933166948361) (lf 109964048269376) (lf 48933166948361) (lf 48933166948361)) (node (lf 139104127590573) (lf 1130522267685158992) (lf 139104127590573) (lf 139104127590573)) (node (lf 3260771) (lf 9076861048134287851600) (lf 3260771) (lf 3260771)))) (node (node (node (lf 4630814725) (lf 117660831105064) (lf 4630814725) (lf 4630814725)) (node (lf 1369129474180087848) (lf 9298275992726942973982) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 9076798001593970114710) (lf 1071941932593037320) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905775440055) (lf 9076861008551869251592) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1215997190170861578) (lf 13423370312) (lf 1215997190170861578) (lf 1215997190170861578)) (node (lf 516157) (lf 7527091331768779194412) (lf 516157) (lf 516157)) (node (lf 1144037465621446814) (lf 1044920335634071572) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 14093884496544902398014) (lf 972878684648833046) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 153937533648916) (lf 963864888726962220) (lf 153937533648916) (lf 153937533648916)) (node (lf 12953575609) (lf 9372080992216517935150) (lf 12953575609) (lf 12953575609)) (node (lf 7449927751) (lf 138003206307928) (lf 7449927751) (lf 7449927751)) (node (lf 3326247) (lf 1153049059096592422) (lf 3326247) (lf 3326247))) (node (node (lf 1035927981061849222) (lf 1144001175226744862) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1044953874766045382) (lf 9150548936441364922432) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 139654017663150) (lf 1071975468972752984) (lf 139654017663150) (lf 139654017663150)) (lf 3449251))) (node (node (node (lf 2617434119) (lf 1144008874291871788) (lf 2617434119) (lf 2617434119)) (node (lf 101716973740197) (lf 900815587817930792) (lf 101716973740197) (lf 101716973740197)) (node (lf 16711885001) (lf 101165472776204) (lf 16711885001) (lf 16711885001)) (node (lf 66528306077785) (lf 7969930265536739541004) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1155209) (lf 14362894422) (lf 1155209) (lf 1155209)) (node (lf 1564827) (lf 9150503889449974857772) (lf 1564827) (lf 1564827)) (node (lf 17248821465) (lf 1062934734277804054) (lf 17248821465) (lf 17248821465)) (node (lf 141303956119745) (lf 1153012775078117412) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 86441664369572064459407374) (lf 918833290499686452) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 11953832472922519257092) (lf 138550545711156) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 7047258153) (lf 138001997414468) (lf 7047258153) (lf 7047258153)) (node (lf 3506497) (lf 1108004267937939544) (lf 3506497) (lf 3506497))) (node (node (lf 11611234443) (lf 8264925058224903012382) (lf 11611234443) (lf 11611234443)) (node (lf 130306155323595) (lf 136353133035596) (lf 130306155323595) (lf 130306155323595)) (node (lf 16577880275) (lf 1071986464089030764) (lf 16577880275) (lf 16577880275)) (lf 89620802142238))) (node (node (node (lf 9740205152082650513412) (lf 900827139937992756) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 9002857885867424645268) (lf 963875879145439272) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1728715) (lf 140754333827084) (lf 1728715) (lf 1728715)) (node (lf 136905641238745) (lf 8560036925811680657422) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 99516339626117) (lf 1144050655733727352) (lf 99516339626117) (lf 99516339626117)) (node (lf 12953559213) (lf 8264952088618760306734) (lf 12953559213) (lf 12953559213)) (node (lf 1876131) (lf 1044925283906158628) (lf 1876131) (lf 1876131)) (node (lf 3449251) (lf 8560181053094384680996) (lf 3449251) (lf 3449251))) (node (node (lf 1351843) (lf 12886179904) (lf 1351843) (lf 1351843)) (node (lf 1035945575395639430) (lf 9371846809433940754486) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040943819) (lf 1130517868967493702) (lf 16040943819) (lf 16040943819)) (node (lf 3359063) (lf 140753058463812) (lf 3359063) (lf 3359063))) (node (node (lf 1062944631225090188) (lf 7896026205547059920926) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 123159329734856) (lf 139654889193596) (lf 123159329734856) (lf 123159329734856)) (node (lf 16980582645) (lf 828744803935240200) (lf 16980582645) (lf 16980582645)) (lf 107212987236382)))) (node (node (node (node (lf 1335443) (lf 107213926793256) (lf 1335443) (lf 1335443)) (node (lf 1071961176664260750) (lf 9298077834343338311710) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 103366625961301253300994070) (lf 85221278515208) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 113039213253971786519593046) (lf 7674737322161552801800) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 11611119757) (lf 900827140743299136) (lf 11611119757) (lf 11611119757)) (node (lf 9076626847213796245654) (lf 1008923970718318632) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1826911) (lf 140754333843470) (lf 1826911) (lf 1826911)) (node (lf 14020088513050675216444) (lf 738672806824542230) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 118209782210711) (lf 1277992) (lf 118209782210711) (lf 118209782210711)) (node (lf 12953575607) (lf 9298077843139431333934) (lf 12953575607) (lf 12953575607)) (node (lf 15906709733) (lf 1071947981182058534) (lf 15906709733) (lf 15906709733)) (node (lf 3408159) (lf 9076897052742051069988) (lf 3408159) (lf 3408159))) (node (node (lf 30239724216359) (lf 1135043456009207928) (lf 30239724216359) (lf 30239724216359)) (node (lf 57729796874249) (lf 112163071557696) (lf 57729796874249) (lf 57729796874249)) (node (lf 1135037413930598572) (lf 1130533262801600592) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3309929) (lf 9076861052532334362712) (lf 3309929) (lf 3309929)))) (node (node (node (lf 10000375941) (lf 810742501865848876) (lf 10000375941) (lf 10000375941)) (node (lf 12148170899) (lf 810742494416699432) (lf 12148170899) (lf 12148170899)) (node (lf 6510288983) (lf 1107970729612066824) (lf 6510288983) (lf 6510288983)) (node (lf 140204310323415) (lf 6125057699778824273932) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 10671480967) (lf 1117002671837872200) (lf 10671480967) (lf 10671480967)) (node (lf 516147) (lf 105564659515436) (lf 516147) (lf 516147)) (node (lf 1585320401457348696) (lf 1107970730417373204) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 9445881521099734106334) (lf 1153035863883120662) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1286299) (lf 810743600907714606) (lf 1286299) (lf 1286299)) (node (lf 141300197728441) (lf 7527136372163099492404) (lf 141300197728441) (lf 141300197728441)) (node (lf 6912794663) (lf 138004548485228) (lf 6912794663) (lf 6912794663)) (node (lf 3391797) (lf 118759604551748) (lf 3391797) (lf 3391797))) (node (node (lf 57727112241189) (lf 7084324430306089467934) (lf 57727112241189) (lf 57727112241189)) (node (lf 8560262142083443769480) (lf 9298276011418640646208) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 909421) (lf 140751985139800) (lf 909421) (lf 909421)) (lf 3375485))) (node (node (node (lf 10134560903) (lf 900815587817930787) (lf 10134560903) (lf 10134560903)) (node (lf 103916265447589) (lf 1135002771930857512) (lf 103916265447589) (lf 103916265447589)) (node (lf 761883) (lf 1130512367516958732) (lf 761883) (lf 761883)) (node (lf 141303956300021) (lf 6051207674188580175886) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 114358739894408) (lf 16643981379) (lf 114358739894408) (lf 114358739894408)) (node (lf 2056371) (lf 123156845821996) (lf 2056371) (lf 2056371)) (node (lf 942181) (lf 1130538756467507222) (lf 942181) (lf 942181)) (node (lf 1157564759124213952) (lf 972878685588357156) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 8191210140077751713934) (lf 1135006072613863476) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1630279) (lf 9298167918430513791028) (lf 1630279) (lf 1630279)) (node (lf 136904835915977) (lf 138003205521476) (lf 136904835915977) (lf 136904835915977)) (node (lf 3195205) (lf 140753327554668) (lf 3195205) (lf 3195205))) (node (node (lf 1417261) (lf 6715425577628246376478) (lf 1417261) (lf 1417261)) (node (lf 1062963875027697804) (lf 9298122895628379537484) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2007157) (lf 1108015261108060268) (lf 2007157) (lf 2007157)) (lf 95668451639342))) (node (node (node (lf 1006739467) (lf 963869282075574307) (lf 1006739467) (lf 1006739467)) (node (lf 65424633159703) (lf 963880277192015912) (lf 65424633159703) (lf 65424633159703)) (node (lf 1663131) (lf 747682759824424974) (lf 1663131) (lf 1663131)) (node (lf 141303956185273) (lf 7969930266636251168782) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 810733704834072708) (lf 774706007795662878) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12685058205) (lf 100067235512366) (lf 12685058205) (lf 12685058205)) (node (lf 1892515) (lf 1071946881670430756) (lf 1892515) (lf 1892515)) (node (lf 3211529) (lf 1153030367264423972) (lf 3211529) (lf 3211529))) (node (node (lf 1351717) (lf 13423050824) (lf 1351717) (lf 1351717)) (node (lf 57729259987013) (lf 9298077847537477845046) (lf 57729259987013) (lf 57729259987013)) (node (lf 8389501035) (lf 1130531063107223622) (lf 8389501035) (lf 8389501035)) (node (lf 3359067) (lf 8560262136579375169606) (lf 3359067) (lf 3359067))) (node (node (lf 1433647) (lf 9371765731446508404766) (lf 1433647) (lf 1433647)) (node (lf 16309215443) (lf 9298276023513268551766) (lf 16309215443) (lf 16309215443)) (node (lf 16712114357) (lf 9002749773083725561864) (lf 16712114357) (lf 16712114357)) (lf 878300893987373086))))))
set_option maxRecDepth 524288 in
private def p32146 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x43ba841c67f1e1918960ee82e68c43420c3af44e58c4a13943105109805a434287cc545069e0ea41b9456f9e0a3c0c779856f21f1441e0ba853f0349186e2a39038886b10d4783456f809e43cc03b87050e9e1dcc1a4856f1d9e186c78590c51d46151c87fd0391db943c61ad8ee88c37013c87980770e0a1d3c2b78ecf0ee619ac30d828b1db9186e2a38f0d21fe186c29b8f070d7a3f8a30dc34906ca105432486bd0b7e3c1a2b7c04f21e601dc8788f0b0a7e05d41a486ff0e0a1c0c3de874f0f061e543b9873506ca06940d1861b03fe13b42b785711e0e44162a085b4a1e314fc0ba804f0cd643d438190f10f0609e439a81a4a1e3150c8785103805241fa880c207034543fe1a4864b213a1054783853706c943f61a481750a7e06941b28279082a192a87ccf011dba43b478090f90cda0a34159813302ca403c74850fb83fe0322878c53f02ea0d2437f87050e061ef43a787830f2a1dcc39a8365034610540ff90f10c9543e67798f01009e3c2c875876921ef1eec37e90f580ee43ce0168ee8a1e314042e885b509da15c478350ef9dba40e4876c1311d4543ae1a4853b082e0d92874c4d708b1436686c8458a1cf04341b250e586b6438e7fa876aa1c31d3c3b950df8f061cd286ec6811e19436e23883daa1b3135c78650d7805a0d6286ad0710f35434e10481a2a1a30d1c28c835a886b1af47864433886611bc21a50cf80de4032866c3f9086142ee13f90baa1970de42ae90c98a223ba2863c02b004e391a862c53b083a0d92861c7830e050a8602f807c853f0a7c16982a0a183148433b8568a17f148433c8568a17b014403f8008a17705d485645578f621cd40ba84df0aae187c0d186b303fe16da85cc175040e068c05890b78e6642d63d68710a167109c1ba50b1801a002c09150af80160492856c53300ae0692855c5d50cc6192a1b7c34f06dd09de034837284e709dc1658272a15304f434784a3063a1adc7db81529fe701bc7f9412b884a0dba093c12b002a049a2d3c0e501fd168e2d384f10b45429e298855ca14b0c9c14c50a381ca0492850c5d52139193634986910db9192632484fb0c9906e60bc85510371427e19090068e9b1f54163875b0e991ede14187d10e8f1edc3a3509d8a921af4323509b8c8e191414b842ea1330fec2ee509782f6075c011507f809e41fa84ac1ff0b69424e29f836386920d8a848c34900b60d92847c23d05cd423616782e103e5422e0bc854d0a1542262dc86fca10f153403081b4a10b01dc393c72721071ef437f473d8f5a1cf2840c5b90f3541fe1a4836320fb01dc3b487bb0df941ee1cf8385184941e60ea82188baf142c34a85d7090141de1a481750e5e1da40d2861706c91f062a08564831305cc7f781888deb1f0437a87b58f0e12fa37bc6f70f691a6e243869aa0eb0d1c1ac50738e4a41c63dd8768a0df11b423f83dc830b05cc0c2469d8d1a1a72836c2190b6941ae1a3851107220d62834c70b0e51419e28883950ab9419630286aca0c712d419886c4a0c3124c1ee505f8d2612c432186c2a0bb1b041458220a0b704f418a810902a5416630085ef0a15415e179858d0d4141563c6878f0ead414e34884950bee1ac2828c3250d89413e210904d8ef21c82357c4990d5d412e34886ad0d5e1754292850aa09305dc01e852904ca0662375c0090dd61ba281fc06d207d411e34986290d8611bc2ee504589821ae4821c7cb0f09410609d87890e2f1edc38b503f869e10ac2a78376a07b0cbc363503b8a46159a81cc179051206da81bc513030940861a79020a06b0cac36050338c46137c2ae5031848a0b9a817c49307c11a2e2ff868aa05b08f414d502b81ca04a2363c6930d8d0dc61a783708f530fe424046ef8dde1ea264ccc9b19321202814c7830ec9409e3de872686e3109c1d18370a04b0e94811c5452039408621383a306e91cb607382e68de71bcc3964083828a020a80fc34f06e140761a78372a02b154c10d500d869e405238ed00d0e39406e2d4821e8d371a3434d50198036048a80bc5730b6140562a98372a02715440db501182f206e2807c0e5024540363e68784a01703e40798022a0131404304500783aa087a802c4930815400e1a78376a0033fc42604fff869e154c1bb4ffd82f2154c0dc4ffb87f210427fcc7610e171eb43854ff78d221aba7fac7bd0ebd3fce2a981b68eef1f343bb4ff19f7a1e1a3bdc78f0ef51de637b87789fdf1d943c1872a9fdb0bdc7eb46c18d261b027f5c75f0f7a1e727f4c5e105e21a7a7f3cfe11fcb15cc2cf47418e821edc3e2456d83aa086a2b5c56b09de15b27f1c4fb0a0216c27f0c4ef09e216c27efc5490c8d1e9607e84128df31be43d24fdd8f961efa7edc2a305b6088a7ecc17b02fa0b9a7ebc1d503f13f5639787bb0eb93f4e34883050b361ac27e8c30b0f253f067e083349f9f1d4c39fc7c30e7d3f361a8835309013f2e12b8fc49f9301b41b94fc7847a3f160ea82fd05cd3f0e07881369f833ef43a9479384760a0a3acc7250b731eec39745b78b6e13e42dc46fb8df61d62373c6e70f2613b27dfc3f908193ef63e187c09f771d447dcc7cd0e393ede3e987238f1e1c8a3e5c7cd0f953ed6165829a9f670bf40fa4fb1894a289a7d7c13d094a0c3c0a944c587860f6a261c4c508b6130a5ebc3ed17ad3eb62bd82e10901) (ReplayFast.packedGroup 6 0x3c341338343056943ce7808edd224637ec12c81cd21e63a8c03680e5025209e4144828d1d9e3c2c0ba8533009a069439887370f7a1d3c3af87a121ae2a0c20386531e11435e12c81cd21ee3ba41e583470a22435a879c259009644e476790f3224f152c8a850f384b20734879912700ed45268a48ee8a24f096429987030f061cd48939156a2b301340258ecf1d463fce1448ff2a29714cc880512780d2400a891cf011bf609640e68ef3071a448c76e866f0cf63c2c78491550f3e1e0c381914b0ca2449a8abd1011cd1449e0278259071a07348938ee92292429a8aac50f0ca6429a8a9c1b70a9a45462e18f06a2473bcc6fd804f2245445e2a89116a29f09642e485c31e0a3c34783914d8ae61af42d8514b9d22013c12c838d039a00a403b5149805a09640e691478f3e45163c1870300ed44e60378ffea24709642aa83bb21b243cc12c8ef30a620d241c6841506ca1da43dd86fd039a01da87bc2590a5e432c32985c90b863c347848f051e0e3f2629285731e071a942ce4259a27209641bc8f030a8a0d3c7e48edd1e06448c3418f01227209641bc812f1d2243dc6fd80630e9143de76e8f0321ee448a859c06d2165100e2018480a287151489ec34f22793f267e48ea2a2830d3c036842b06e944fe249840ca27b0de41b950458946411289ccef304b23c0c8918edd0d0644e22f2c5190bc944ee0a68124a2733c041be8ee88e1b1eec386512384b20de42b58f02a22305d488381a304f207fc091801b019143d60968ea28e9300ec03e42958f9a1d2416342599e060a5487a8258a1ef1a0c89150f580d239a40318dfb00da3a8c0378ecf008e006489183a90a8a070487a87030f061cd4880853d02563c2a12cc295008e3c0c7798edd04b2017c0308ea31d9e43dc29f86510d0619b433c8f011e163c2420c90eb0ba609fc88850f780c23b3c02e8e69040e011c02f8ea30a7e05d41a490f71e0210641b2876b0ee21ef43c1875f0e6a069c13c82b11dd204bc74882671e12434401980d71c8d43de0308ecf00ba39a4103804700be3a8c29f817501ae391c3748e91224e44e40d3827905660d0c78646e981c600bc37442599e060a5477982591d9e14fc6fd913b00ca39a402381c1220243dc397510182ea0704880513b9bf63a8c87982591de63b3c02381c100ee14fc1a487050e061d3c3c187730e6a0d940869106a1e3175432242599bf601ac751912300d63a8c76e85471de6011c00b90f30d0604b4748825906920a2c78590f1218909661a48cf319e20ac415981b304b2098419082e704263c1c87090f18ed61ef43af90f0a22b147c88e50f1a24e43c2870c53706c5420e1a79082882704bc7514295852a37ec7818413217b0d3c2a29083875a0dca3d6c1791fe51c4685b80b48ddb18e414f44139e06420c376440f881e119c20946f18c7210ca376cef3052a37ec7818edd0e223a8c30d8ecf0dda0ed47808ee901ae391c01986f08ddb1c44751861b1d9e01f429f805b02ea1bb406882791cd2081c0d387370e9e1dcc8494711869201643d683b51e023ba420c80d71c8e00cc0688e6900fe42f4767853f0dd2081c1b281030e221db285ec059069205e42a381b7036a0a2c0ff8f0b226a43123d6c059069201f40078025007600e47748e911c8e038c0688e690dd23b3c2a381b70ad20a2c2868f0b21ca4312378c53f00b605d41a480d11cd201fc10387ad05660594091812701c21054004836521c21bc23d6c53f02ea09e414681a71e161cdc87090ea8e231eb438880b08ddb445485846e98a7e016c0ba834900fe081c85e86f10dda1ba43a787830f7a1dcc39a870f06ca069c08980b0a2730d2439887bd0ebe43c40198ee8a26f0d8c89ac0b5226742d43b6513188ee11c4216512f85b60862896c0d11cd144463b891110c45449e2039126a257098415a512988520a340935125851a0aca859c545069e0ea4859512189fa13fc011511b869209fc862910721bf437c3b850ff86921cc42b7c7bd0ebe0d6a14acf030ade420c14a91250a1a43f62a38564852b420c14a50ef8c52142a270c04f21d50a56877912109c10a46148829505cd138627184dd1de6013c27085470a823b3c78390f300ee1c0c3c1873521a5138677990fd009e43bc879807709c2446c76744e19e16013c27090f300ee1c143a78773218a43fc751511f89ae1b8a87ed0fd1de5446e27184dd0e061e0c39a81a303fe447a87ec04f21e601dc38287030e9e1e0c3b9873522363b3c87e85d5224f3c2428c8ee8a1df3c1428a8ee8a18f01dc0988133004a431c76e8ea31d22051c13385a68adf3c0c877856e8f2b1ef43ca84ec8c4f14ec1a490c5083a1dc431391118f061ec23b2c179036d1bbe37787648f571eec3d550efa24a444487790f922233bcc76e9111224b07047675111809e0d240bc8547207206dc751828b1e1643143b587bd0ebe4442891c1311e0144461a490f321e115be781856f22224484841d0831db944862a2910ea23f082488c8f06a23b15cc2d0511b82f23b7488bc28b036d444688891171d9d44662b985b4a22f3bcc8799112a22b059415951138a7e41fa888cf030a8e444476e8683207243b478051119e06151c2b7910f8a3e1592885c429205515be781856f22163b3c02690f50dfe1ef43af8ee9221b0d1c016835aa21743e4877cf010a8a)) (q (ReplayFast.packedGroup 6 0x4382678c05b220d13861c584e084ef0d3c13b47a18d2a42623afc05b21251abe34886ae8e6f1a4c828437180da0dc2397c06d20411b162a3903a81df050c07745dd8d2a177235fc6930d7d1b0e34986c28d631a4c36241b582f206d20d9c17903650f261a883c8829704fc0a5419b82ee066a0ccc177033106560bb8194832f05dc0cb41b182f206c22bdc6970af51ab634886ac8d571a4435546a98d221aa21bac34f06e9091e0be8246832705dc0c9415f8282057a30dc6910d610a5e03582968adf153c8a0443580d6186a215c32b20bd0dce349906284c301bc7fe425989323f4a0dbc05500b639820adc2db05aa0a6a000c0011de606dc02a856e80af0fe4216400182b6015c000865104c23c041d5842a8003015c0008ff31db900067678259038600020fec70d0eb9000612c815b06e63ba41d58f0106f23b3c299817520ce1e743cd87bd0f761d7c39781fd000200cc0d18e47040e032c7344373869e056c02b805f086a0dca2b7d0ed1cd110ae21390d8867f1b842fb86de84c3015c12c86550cae3b747858f090856153c14690aa83fb0d6c12c41a58a6605d480981a483ef07dc16681fc80af056c02b806104c23c042b7833f036d15be0ad82611e02015c0308ea300b23bcc19fc55307564072130c15b1d460984028912c84c3056c02b80611d4604bc748874906f2098202bcea304b23b3c0ba8057067e3c040e1856f215a1cdc3a787a104b2070c0db85331dd2419c32a8f0b086a453a2b7c25900ae070c19f8f010a6605d413c827f1e1643b4734820703461cdc3a787a104b2431c86b4435a24e096219fc0570869098612c8ee902b63b7421a8f011d4633cc678812f1d2200ec2b7814d0b863c3478383430826098419f814901fe19d40b880e909a210222b7c15b036e018c06b8e4701a239a403f803304b214441a381790aa606d40ff80b10ade1c3a83bc06320393f2603f80b49e0b00d41ad443582b606dc12c915107560d6603182858a9640720dbc2591de6421c0db82850ca2096476e83591e02195432b8f0b1e123c3414685d521390d660db82851dba442c74890c904b23bcc2988349086a3c2c3298f0d1e123ba401a90e51d9e070c2e190771e0e1eec3ae83590b920f2c7e48f04a1d315cc2ce50e5836e0a1476e910b1d223ba401a90c91de60d2487290e8886b3b740db82850ca20964214828d0c92170c21a41b784b23bcc84381b6a1cf438c1b141b79d46439c748812f1e023b7487a81b6a1cf3bcc12c90871d46439c76790f59de609640e1911b22463c2a873c2851dba19440ad914921ee3c2a142c2591de6421c0ad90c9050a05d412c8ef30a62070c853879b0f761cbc0d1820722591da60ba85310692429c3cd87bb0e5e1da487381a49f8f0c9c7e3428584b23bcc142908786fe3ba23d8c0eb02510a160ad8ecf04b23bcc29882851d223b748a490e91e161dc43c187b121ea3c0420b908702b64524785806102f2096478686751e12174c31185c304f243fc783508782b609646798cf1210e3c3287ac15b04b233cc6788f0d0d02421e19f9151082701840bc90870a9a084c10a90f4867f0cfc895428582b63b3c030817904b23b740db8f010826454a0dbcecf1e1a1a040ad806102f209646798cf10b92170c7828f07210e15341098215036e0a14173833f0d4e447a874c15b22923c2c030817904b23bcc298834906ca431420a8ea3051206dc0d8854d21d23c1a864d0c904b1452603090b8a24709642e18f070a92453a88bc74f0e6d442e0ad825900be101c78486531e160a3488550ff8a9a06da87ac1b721e70a14173509da13a0962876c0d102b5155e2a4855688270a24209461f89be187a874c1ff024e05340618e6921c21db485a80b8a1bb12c481e5081806a43fa809d0810ab90a5e0bc82972025432e0bc828b0aa206ca85cc179222d40ce34090e88257153c095502b80de40721adc3470a220d6a6fdc34921b91ece1a3835a8e0705d40d245578d7a19120adcdfb04b2073486583a102b610548158ef31dba45248768ecf0a6604c4751806d08563c2c32a855702663a443818279201e05340ac8e692172000c03b47038a6605d40d287370e9e1e843d990328aaf096429981cd0e0a1c0c3a787830f4215742e185571e0d43b67f990eca18f096432886571e123c342ea909da13a4542815c259074207341a48531009e0d943b887690f061eec3cf86fd06ee431c78443778a1e195c853415b84b237ec86581cd02b63b748a481311d4601b47f98ecf0a660ddc39b874f0f4204cc748902b051a3c2c32a90d7a0ce3ba27f9c1791fe50dde12c8533069e073486b90f306ed056e12c8dfb219610e42aa8ef3077e3b7412c81cd074229fc20b8f0b08323a8c1468439024e110c21f8a831502056c334848b09b5437620c8364a1973c0486590dd1db943ce2a9854b1d9e3c1c869c17521a5432e6fd825921960e6477450d784b201bc0348ecf229639a2865d1231e0237ec8658e9121ae109c87a50d79bf63c0489190cb1d223b748a4802904b207340968ea321b243cc78590d700ed4526026915902f23b3a86bc6ff21ae1c12879c06d0a9e4494146833d056204a485580eb04e9435e3de874f0ebe1e8486b50cba2463c046fd8259039a3b748798425084e3c2c751852f009643dc5419149219543de12c86531e12) (ReplayFast.packedGroup 6 0x399601780011cca3b341d68f0c9ce7145403f803303d239c60458ff920e9399e38690169ccb00040178e651dce0de473080d71c89398610380531cc139961bc83ad01ae173410380531dda392c730c07f00660f3c05a870f1fea1c2483a808b09ba08c47794e5f829a394625c81709c73053474881a69173150488745579fc6193a1bac54b20050386133840881670d1c03f83cf01661d741ab40b38e1a002405980e1227504162ea865f0aad00be0008e5106ea00bc0308e69020a397c733805900fa009401c803b1cca38e41e78e611cd6151c45c90c11cc639c48a485191ce60d7487187989cc30164864841d1ce642e47314105800239441ba802f00c239a4082807d004a00e42a381b503fe20ac01d8a7d11723984341856908b2147c0b781f7159208bc5cb4e6180a207fc0008ed91c82418c03f81fd816a07f41ab48b98a8e22e485f840e91733a2c0978ede90573a8474f8e3d00aa01fc1e78739a13602d2082c02f00c239a41ba8e5100020414028807d004a00e401d8739105622e481985cd1e3522e645c8e611e1e04bc7494e618a620d8c3b58a139fea0d6a45cce8d025e3baa415cee11c82431476c473980a23bdc7738e451d1e0d1c0e783cf00fe038c3ae87610e1a002438588b91056022c085822501611c6607a80ee839f00cc784410580c239a403e80391d9d00be0178ea520be399c7288e5f06ea29f47308279021a08d45098165173100be752855506ea39440398edb069201547e98e9b14fa035c71f807f039e1ce438c908701661c3c85a876d06c60d842748419020a1bac017813aa10f01fc02a810b06c21db485a822b01693f4e72883751db6421c849875f0ee6445c29f805502123f4a843c75f0eda42d402a8207016a01fc81bc0d71c79405e08180b09db73a9482f8edb1dfe19fc2b54f0580aa3c12509c9f1142604245b849f1821a042c4f84ea5800240dc1ba8e51000242b47528a7d210e3c3402890f50ebe424c3b98109222e3f4e10381a69e1b17347694eab94fe042c4d7439b840e068a1baceab073600041ba8fd31d56398a1bad0171cd6018c1ba85c11cdd3aae1cd80011d5601847348f0d21c23f4e341856a9e1b3aac0308e691e0d3aae1cd8e51000242b487f8fd301ae3aac0288f0d06f64404341845902de0acc13c8e4300fe3b2c388c53f040e1c42880c001215a438287fd0ad1e0f3c1c00050f780fe3bca87ac5330a7e3bda779c2071de50e6e1cd8000a1e3150c3368568a1db042c1b350e58cfa15aa752ce9b00a63a8475281c31e09438676d837b1db1437e590811315fd43662a1866121e1435e26e9074a19300cc2988f0921c60d92863c47707b943160198f090a62439a767ce3d1d4a3a8474f853100aa00cc8738f0887373b3c0318e4707363bac1c88f0ea16f38f420c8e48a15b018c80f505f80c6391a7fec4b502bd3f6e1e280829dfb33b467784809de30c9c7ed4e518002017c150800d004a00e482f8ef1024a04a40a682791dfa39447fe8e60a13b3fd41ab4ffd886a398a730c1b71cc23ff43af853f0ee6445c11581a69ca30154849909d052e151c0da81ff01721c3c85a8ff50eda0d8c26e853b1dde3944855c3cf20e9427602a8e3f1d96419403f80b321371c3c85a8ff50eda41d426e83629dfb0a84006805f024a05340948ef120be391c01c80250002399c7228ee700fe0f3c77e854706ae1d84385808b03d23be4835c51f0acd3bf67338e4500fe09e47668edb00a6081c14680b11dfa42d429e906a9de3017c82f8e4700023b3c7e980011dfe0dec778505f80be0a8400681250002417c0b0897ea1332a041f68a7aa12701543af876d216a081c05c50879dee070c766505f80be417a835c733034d419671f83cf1d95418e76c83cf1c81417e80f8f079e0e3bdc1c88ee687370e6c1c78eeca0bb1d4419a50578f3a41467fa87b2a06f1734735502180a6081c29981a286eb152c1ba50179cd60e147334f178b9a171478b501382de11627fec75f1fd3437c6784fb59f6a0d127e9c4d71f5b19f422c4f0d9e1a116433e8efe9e1b135c77f4f0b8a3e158a784c3cf20d53c1e1c2837b1dd93ba6774875e811f023c0114f058ebe14fc1038ee89e033f8c2ab4ef58a82405a779c0b5216e068a774c773222e068a76ec54d03693b3e7678ef506f63baa767c38f07063b9a388c711034d3a8e2e68ef69d2309e40934e698aa60dd2723c54506e91f362a8909a8f87017480e47bd86564172313c0590c4d1eee34b8fac86ef0e241bb47af8092452a3d2c04d22011e8e02d911a8f330d24862479782e640da3c7c68d20ad1e3634890648f07124c3d2414f827a053a0aac13d02a91a8e34686a2830705cc0c1418782e6061a1aac34706a90d5e1a3835686bb0d1c1ae4157827a055a0a9c13d02a5054609e8150834f05d40d341a182ea06821b2c34906c9068e0ba81a28d771a3c35d46b78d1e1ada35ac68f0d691e063468fe88d3f1a3434f436186920d821b3c34906cd1a8634686a08d731a3c35c475b872a3c1238dc75b0e351d3e3c7878c8e331e3c38c47058e9e1c123b8c7830ee11b963e186e4858f1f0c16347758f861dd2231c7cd08c51d0e3e687428eff1e8c3d747098f7a1c22004c7bb001113b63cc84ec8e971e5c27644638efe118a372c78108c50b1e3a582c680131b940044cf380aa))) (q (q (ReplayFast.packedGroup 6 0x38dc09681589c8b098c07f4e3da0c638e471b8e3d1f0a3bec1c38e449df73de47d38e3d1f0a14dc71c8e371c9200b483f4e4581aa3e5a71ece391c6e38f4025804d1c8a3b1271ecefb20c63ba47cb8e391c6e419471e9087805a3de2832ce391c6e0e4c7bc4e3d9f4e418c7748f9700d2392471c8e3700ee1bfc37e8ff50b7214e479c8e3d20ca397271ece3d00863c747898f789c7b37846ef8f791e2638f478e45398a72434a832c0cd20c73e9c71c8e371d0e012410590630e1a02d403f8e5d01b617147cb50639eba40cc71c8e37009239247d386fd0e4a01dc81b8e5d00fe418c74c8edf025a3e147628537086a3bcc79c5063a06e39741bc8e391c6e3de41c083971f0a3e7c2038fa90a323b2c8118f1d0016405a81bcf791c7238dc1c980db1f2d40ce71c8e37004a00ac0148f1d1d32405e291901184c606627fcc5210ce2158a7e9c06d20453f261e58f178a3a41d2774c5451dd13be629c80271df13c4e28e90aa9e2314dc786c02720fd15ee1e1857a9e1308f414e4f019f52146477fc7b30ece1c1403b415982b23b1277dcedf1d313be61078ef780ee42240d14ecf8a6e41fa724ce491d9e3e9471c8e370382071c79c8f5d1e3a10d40218eef9c763b12776c1331f3d3bae34183af0ad53ba61d282769dcf151434183a90ad13b7e71c8e37025a04cc76290b31f3d3b7634185649db704b47624ed39c7238dc0968f5d04c63a62767ce39039a38da766c5530369392671c8e371c92071c78e4e719c7238dc727c3811ef1392671c8e371eba39240e08f389c9338e471b81cd1f4a148c21a81991d8a098c71dc12d1d3138e606b8e4f1cba38e47628f79068e00cc1e78e3b01a23a1c03f80511c92018c0308f851e720dec7304e499c723b1472e874900fa3a6401e80e31e3a05cc0f280090e0e022a71dce3b076a39c271cce3b1c920ec41da8e389c9339747bc82a1007a3c740fb8e4903ca393c1f383cf07be2912765c03103ca0612753c3b5007a0a821b3c41506cd3a3629481989cd708f4193829c9c773a3473583a71c7638e2751c4ef203939ae74680631cd63c74750c03d00f93a6e17e8fd69c7738ec7464e9181460f7a746c0d71d3639ac78e803d1cba3a440cc82fd1d193a467cf8f851d423e941c485311d2239ac78e803d0a523de47d4803321a21d74838836105423b12746ce9b1fae3e7c7c28ea11f4a0e247488e6b1e3a00f47528f391d463a32752c06100f93a8e0e1820714ad3a867c28f9f1d420df47bc4ea19d1a39ac78e85231d223e1406b8e5d00fe39d47d38e9f8a82159a74dce6b1e3a00f406e8f970b9a3e94749c523032d3a467278f8500f239ac78e803d1bc2377c1f383b71c7a148c79c81991eba3de41bc8e6b1e3a41241318fa91d32146401a87b30eba41c43af4e8d81a23a1a738c5cd1f4939ae7bc80370a3a3e7c06880dd01ae3a1c7cb8e5d071e07941e7807f1ce139963b386f3030d393e06e8f969c9b016c29f90d29c8707947214e49839206ec7d28e459e7210d47ae4e4383920e5471f4e399c723e9271fc51d030a3fbc3d94e3d8a8e148c3b281b503323f1c0cb4e3b80c642f271cc5cd1f2d37ee01b87b287cb14cc0e281a287bf0f7c23483e499df1af4780482b8a7e016c1048ee88ec700d41ab4739842e153480846a7842e3b72209c3290539100e202840286c301646fd40b38bd2142a001c0031c7100be2e990d10c461dfc3b14003816638fc03080d70a8e06d40ff802f075a0ed41bc80010d4e01547218cef1c8a000c724807f079e00cc39c400380c2151c0da81ff01ae391402a882b216e38f46278c5106c21dac3b68ff5216a02d409780031c7643447278e410cf2099c209833d056920ae02a807f006602d441590b508321db41b04e4580aa3a44735913306c133be72186a700aa00040598e3f00c2035c2a381b503fe00bc1da837919de0154732876d216a02d403f85c51c99390e3538055000202cc71f806101ae151c0da81ff005e0ed41bc8435052e390c7248f1300fe14ec89b4e439c86390402a8e8c9c8701547218eef00fe44d48754cef9e223924679807f22691a9e0598e3f005e0eb4773806101ae39140198001079e01fc2a381b503fe0de474982131ce63be42b986a71d4201440fe46a78a3e018406b83ad1c8a3b9c6778ced0a8e06d43b2832706f2000414782e700660f3c1ab87611dfe1c2c353808b03be167a749c0010b8a3bea748ceeb08323a7a0fec07f03f93a3e18f83449c9712fc37287869c7f000401783790166018471f85cd1dda015478b854d01ae06d472581ff1d1b01fc01981fd879e07f273ac05519e6082c89a4e6f8b9a000271fc0011c7e3a8a736c2450f4139ae74f8e4300a23f2205cc1dd0a1502de05c8007016d399602a8cf306c210647534e3f816601847ff40b3816638e600085cd0b9617147358e6d1cea39bc45c867f1cc502ce01783790002399402a8e3901663b441da8ed30a6238fc1b140b3800238e47328055005e0de40598e9b08320d8471fc76b0eda1c2485a80d71d9638fc832807f0066022c11380b481670de402f80d71c7e01547659065006602cc1ab84e921cd38e67328055005e0de43af8773222e14fc10381a70eda42d405c81091cca015401783790ebe1dcc88b853f040e1db485a80b500fe38e481b4e8b82061baa71cce390171) (ReplayFast.packedGroup 6 0x42c0a8478d892a0c043c6517384ca06528b8c525081145be2438fc10d4145b61858281066a45ae3a387548aef1a5c2bb8480a2d3045c08e8022a2cf0fe421b516584d645428b1c5f10c06142a8b0c4a31f2e410c25f515f8942128c5dc515d87820ee42a290029f2f0c5c7cb515b8e3a130a053c0a70295456623b84710861455e38e84bea2a70c1c356511b893a446a8a8c5290335088631884b10d85087611082d50439453e19786b087ab02141ea514b8a52065a8a2c55103654506243878081df1004077513b8b5644d618e84ab0d7144ce2938196a25b1224350512b84ce182235dc68f0c2a08ec3a686b682af1aec7db8156a03702bc80d51278c661b0a3a2c2c70e8a0a023a0c74104a1448e11d8250a23f14a4293861a9f2f128c7cb511b860e3fda3c7c4890f1d0b1616281e104a144462fc86aca21715f430d50a58352429285bc4a7216d441e18886b6a2071614350477b8ef610823dcc74f0f7143d604d90f4a2030754197821ea1ff16ac35c50f58122008a873c23d04e1438e23883e0a1c312ac7cf505f85e2417c34f50d38e8e1c82864c54d03654316033821ea17b1f2c35c50b78c261ada856c1f32157149c0cc509b87f210ba84ac0670045421e3e3874f0975155e2a48556a10310f4261505f8e82094a81dcfbd0f0140de16d81f4a02f0fe42044fab85aa07d27d4c61d0d6d3e9608682829f3f0c5c7cbc6150d6d3e16061821e9ef33f8474f477b8ef61f4a7aec54f20ed3ce60f981d90b393c7602181929e030404305829c9ddf0aa42b54eed8a46065276dc51d1d953b4e2918ec5807a065a74cc3ad20bd39c62908e869cbb1bf483883629c9314fc0d14e3da10a3b2a073c0e7048d1ce603387389c7300ac84290649c6f1ce410b811f01911a9e0258076880b013403b40e58d4e38e471b8e3d080a146c79c804d1c92039478e802b00ee1bfc8138e711cba3b2c28e8f789d0f150433885649ce3033420246a7880a38f41bc81591ce23e120acc0690509039671e8e391c6e1a9c0728379050a3e141c68fa50a8240ea072c6a71c7a03947c2854b050a400c2258e871d3208547d48e391c6e38f4202851b1e7205647d2850f0a6639247cf86570aba1e747fa91091ef13a1e35380e51f0a38f42a590031c7238dc0998f9f084e3b6a072cf5d1c7238dc7438e99005203947d285231c7a101428d8f39009a39247bc8f011dde38f2743c0e51f4a056602190171eb903967ae8e3d080a146c79c853f0d4e38e471b804d1c92039476982631d8a3a640ac91111c7238dc0148e3d080a146c79c804d1c921da68a2873481cb38f4202851b1e7214fc71c8e37009a39243b48ec501ca3a640ac81331f3e3a1c7d4867b056209e47bc87030a224202743cec51c7a101428d8f390a7e38e471b804d1c92143c743819921623de413c90810e053a1e2878e391c6e14fc0268e491c7a13bc2788f792102169e84a81a281cb1a9c0bb8405008603942d38199032613d40119097010207e23b4ce391c6e38f4202851b1e720134724812d1d32010c3b446a79c7238dc71e84050a363ce40268e49001601a40328f851d8a1a9c7d2838d1eba3b4c3b4c1990a1a1da432882b506863eaa727c02d06b51a9e20280651d8a002c2918ed30331146e03386a6880b38e471b80151e72146c20281bd1c9e010c78e4405880a38e471b8e8700923de401680770dfa16e400a8f390736101471c8e371d0e01247bc802d00ee1bfc7fa84dd0f65378603f81a1084702c408786ea880b3de471c8e3707023e141cb8f9f1c7a0e647d2854106f20e4c7cb836f0846378428d80151eba1a0c2b184d5080a13c47f085b5065e1b0c10c83430dc60b3430d4edf8dfa16e43d74e4f8a36005479c8e391c6e06f40e28f1d1eba405c7d2451b8a363d7271dc029072e1eca28dce991c7238dc7768e391c6e04b428d8fa51c7238dc00a8f39038a38ec29991031f0a38f42a58ec500da109c8014e3b9c7238dc71e839f071a3e5c7c2854b0e5e3b6a28dce391c6e00a400a8f391d0e012428d8f1d037a3b7c7c2853f07361cd48618e4f00ed146e2918e3d0a8238e471b8029002a3ce4743804903823b7c0998f851f3e14fc34187a50ad21cd41bc9144802b38e471b80151f4a3d7421a8ec51c7600547d28f5d1c7238dc8198f1d038e146c7bc50338086405a28dc0151f4a3d748198e391c6e3a1c024851b0e56430c03b8379072e15ac3418f9e8a3738f400a8fa51eba40ac7d4851b206638e471b8e8700923b2c72e90371dfd40e628e8dfaa0571484777c6790f8137862908e391c6e0de41cb85630cee3e7a00ace3d0a9a378471c8e37002a3bba721c06b2071005671e854d002a3786035876505123d722d3c04304d2064c18185a6802b38e471b90871bc238e471b8e870092073403b86ff1fea00547d4850f0f663de26f0ce3d0a9a38e48158e36802b00541338f5c802b3a1c10a8f1d1c8600546f04e439c7238dc0e6803f1cba3de483283990e56430c7d34de19c7238dc01580ff080e051c7bc8f9f1c86397210ac0430a5209ac0cc40159c7a15346f08ddf002a039c0da8765042a084c14e82e704ce0cf415a86751f55424e29881cd20fd41962898ecaa0c7144477f5051a0a21bfa815c379071a40ac7c24fa7804e012403b4efb879641d271ecfa71c7a170c7d241599c72)) (q (ReplayFast.packedGroup 6 0x33ec02181951b860e640e68511192e41447d34ddb87460a120cacd65148a33ec0ca8ddb06f20e048118d80832b148c0e081951a3a34f42a391a50ec9376e6b28a4519f6148c65c917d0dfe3fd48688ddb22e634f28bec133025a01dc6da8cd7009e42cc6c04a45838e3b6c39590c322fa370c5228d81009e0e0403b517d838e3b6c39590c307323e9c03b85c3192e01346eb918d042e3472522c1c71db61cac81490c322863e9c7898c971dd236723ddc1331b69001e41e8a45000e11ec236803b0815001e41e87bb000e45f48c583d3183d462e00387bb107a0b3c17081f922fa29148c58285184630ac0f49195183d466e03f808aa32b11fc236837d07c62b1a8c5c379107a1eec003917d232203546058e73183d291616782e103f220f43dd8007148a462c8c8c5cb184d462e00382cf05c207e441e87bb148a45f40f48025231614541e980d5181601fc045870b0ec20d728c5c2cf05c207e441e87bb000e291460f51838392306c7758c2e948b45f423f846d07c646448cd80dd03d2460c52281c900f6462c6b0519188da11fc1f181e907a624ca8c5c03b1d0e1504860517d980e00ec2e48c650a823a1c28b83b52181145e236847b0815001e003917d000e145c62e9025000e462a28bc0070f7620f42e48c650a8246a428b838118b5145e01285c918ca013c03b86ff1fea409c8ca8c4f0a2e46428cac0250086316c625851520ea38ec868918318c6465463851a998ca0b3c17081f90382071c6298c4f18ae1d942918195234b0a9c2b25191a2ea06146275179809e05140a080c9042e314c0e083d18a7e4622003c7bb107a009400383d122f2013c8c885c91926463410b8d19038214fc8c4919f870235828c8c5c91ac20e047395179a2f217246be51798a9640741bc917901aa46428bcce7322f146462e48c9287a30f4400380730f7620f401281450282037c2e58d991aea07340ac83790192085c6898a4d809a14cc8c443e186f20e7c0ac8d7c87a311fc23683e1000e07a403982cf05c207e41af83d1149a0e1c1dd8ac687a30f44526c5c91b31001e3dd883d004a293428b81c7233e001c0278e3d07021ca61c38d58800f01cc012800706f2037c0ac9190800f071c28b8ecb0e521c2c0f48e3d000e460c045519f949a071c28b8ecb0e56430c3dd883d004a05140a09025234a38f47d3804f009a32248cf8d0ea34b0de48c88381071646946ae51a78cfe34d28d2c46d08fe0f8c6b884d307ed46460e385171d961cac81480252321464e33e8d90a32346446aa51859af20e5c6aa4933827e24ca743c46d08f61042526d18503d201cc3dd82cf05c207e48c9917f149a14847438d02949b11fc167846d0c3629342c283e31489464e41e82cf05c207e423f846d08f6010c29183e3232645cc208519383d2341c69481c12325468e0a28141233f085c06451858f76150416782e103f2146c3b291850a463bb42b286c5054e0de46418d291ce70f4c73951858a3601cc67384351986037c775813119e945ee16e847b2172468a3ddc83d001e004416782e103f211fc23a82d708da0b7423d87bb22f6086c8c2919f038e07342df8cff1b8e350429185472172142c8d1d1730bb9467e17082d722f6087c2df919ea343034410f519f81a230da8ced0270e75466e60f803d19d5461617082cf03f211fc23683e30b7e46128cccca9025a33246949197851242c28cac3af218146166368d6903d2464a8bdc2cf05c207e48c285bf22f53136625812d189945ee8ba847f08da31b467f83e31ad20f4c52281c9037645ea8c9c3d3148946461e9835ca30b20f416782e103f211fc236803d07c616fc6b48c6d186e0f4c0f48a45038207348bdcd1f1b8e40ae2a381b4907b0b3c17081f9230220f2425c5c31b85211606a821e907b40ac16782e103f2050c16b8145232645d4422883d043e086c0bc8023230a31a467d8d65079e3674069917b038e30ca41ed175107a05140a080c9028605148c781791096008a8bad19122ea31a28c9c47f08da0f8a8c8c1e503d233ea8c7d18f0416081c68f518f88fe11d4236847b18fe082464c518d828a050406451879a16081c6435181828605148c3502ba0560b3c17081f9028605148c081e703d2461c627518b8b963182836c2e105ae41b28c4c145028203240ff8ef6a30f065c0bb84f50045460616782e103f246028c2c0d52305211e1878334908b050c0a28845108e008a8c1d18307a20f3462d518398c20f4c6ac5181828605144258849004545fe8bf81bb038e305a8bfcce5038230528bbd1770392070c672517799ee06ec68c502b859e0b840fc8143028a31a4815802302ee33ec0f28848a0570b3c17081f920563474634814502820d3c6b28d81006614fc02d917f19f6079428e81bb030a45dc392517f89ea065a8bbc5b90736068c87d8c96a05711fc0a1846d028a05e401184f507c640ac6349177032e33ea8bbcd6509ea15340f28847079e36748bb8dc322f6071c2b383b3186545ee0f2881ea2ef072440f502b88da11fc1f1917703ce211c8bd902b22fb1724632502b88da11fc1f181e7108e45ec167858510aa186c8158c56a2f7079c27a82cf08da0f4c2e48d610b0a35c442a8e870c3545de27a917703d2211c1e9819719d545e62e48d60a2ef065c627483d8286051441e883b004545d60f38c4e82a3) (ReplayFast.packedGroup 6 0x22a41558c1a9c6f19b460d4da58a82324442547ab86f20a143d58c23183e30bc1be85410ac630ac648c67d18851eae1bc87ab07020e5c6be8d790a82464c2b147ab86f235546b0838b0a82158c6ae867d1ae1041608287ab19220de41428d8907420e641c690649b13308c1bf8c1e99231eac08283791922309c1c291551845324608287ab06f20e7c1c691551ae9318e6318399073e3562631cc270722307a3d5c1050f560e643cfc5c31ad1139617082d7028a0504064901504ed041608284e5039a369463180270f3e324464e835b809e01dc37f8ff50b860d6c6b44c918f3e04146d28c9105c20b5c0a28141074640742a9821b0192463c58a4c918b8636da397c049009632443978c7a993b170c6c2479f820a36947378e3720ca13946318027000e149c0e69093193a376c3cf852b0a9a343c026918900ee3b7c644479f8a2215cc01385b5229a363429790fb0dfe430c7fa879f20ea15741e586530b3a1a946c450fb804e3e9c03b8c89009a085c6874c9d820a39bc71b85551af2327414250938ae6149c0bb847505ae424c6bc834f0a96142c80185b10c761b0a849cddb1b2141966ae8ddb1aa938de003857309ca04146d28e6f18c6009c29381cd0a62013c03b86ff0dfa1c04861870920e21cf43cf8739082a38dc6ae90650a1e35b46b881450282134c33986a50b3e167437181df07960ccc8cd823721f6321a832c531028605042ae86511ae233bc6b78799024a332271bc4e5020a369463181cd004e38da631cc6318b6170c636802d1bb6419462e4e6f9b4a139408285c31cde318c6278c6d0056376c62e8c5b20cb013c0e690629cdf170c6d284e5039a04140138e6f2256013c71c80770dfe3fd4781c35b19d539be0e6847f08ea11b423d8e6f1bb633fc71c804901aa3262737cf0319e936966d285cd18c1369627281cd004e36942e68d751ab238de02790629b4b11fc2368e6f07ba001c29384e5004e073408290650ae616748498e370dfe3fd42e68d591b5a43443528da4a34b07fc8c650938b9a3652832c5cd0b863682737c4e5039a0414849912b1cde41942e18f030e56430c2e68e371b4145560ac80dea127009c849512b839a11fc23a846d08f63bf471c85c3009a01246c28d0f0a363222781c1cd1c72170c02680491b6e345c8d18c909ceb32a4727d1a5025a332271bc0271f4e01dc026804b234a33148d18c7a89cb13943d5c5c3186d1dbe06a8c268caf01fc73a44e5820a30ac00385730cae070c60b8c1b0a9a1d9428d90b91c8609e46058c3f1822014406f8ddb184610743cc876f0b621dfc359855909c9195e0038c43183e04146158c07080a15cc0a281411bb6308c298861f187e195c71b80c9181601543d54e378f56016c02a8c17042e302a3d5c14302821e641b28c110ee310540924657806614443b587711fea409c3cf90750a5a45541e58c151876149c781461f8a9245322eac6c30b6114b60e49064880b17346134105880a307c00381cd0a5a316c2ea85c30b9a35a46ac8d710ae6195c37e90710f5604146aa854b200645342d884151ade1acc297861f2355041629884e106ee1ce46b78d6d082a041264ec177028611b423d8145235a31d601180430815195e7d380d5190d175601381cd0f3e430c03b8131009e01346948cc91aaa3fcc685452d8872001c32886570caa14b2146c28d024514b6236847b1a5235b46b885d51add101621c80070a5a194432b865518ea07342024c7588da11ec60d8c3b188630fc2eac5250baa1a94895840a880b001c29686550cae194421c802d193a393c3ae90710b8646cc2028c751c6e110c39c4e379c6e362263acc750a96153c6f451b3800e14b464e85c30caa194421c846d08f614ac2988533081231d471bc47508f636146c68d911a1e1af42ea87cc993b00b428890508e73013c1b2452da366073439c86ff21863fd43cf852d20cd1ce68d981cd0a22393c7fa879d0b86419c8d590a70a5614cc8da8c7518ba36146c68d0f1f4e0a2c39c8c8898eb10e423a847b028a400c8db8d23086237a463a8e371f4e32728dbd03f236e45340988cd8a36f04c467051b59a82352c8a68d50a367301c60d8033236607240e18c15182e46d43ad90d1181e085461d51b5a17230fc297843908ea11ec3ae90710b8630dc2a68e43182210c41b09003184546ce8d9852f0a6630fc85c8c16a36700cc28890570ab914b6297852d0a5614448868c37236330fc8a68c42a35f15cc84551ad869e0ef2070c143027e11b423d80e101fd46ae29786550ab946a627c85a0a34b050c0a08427024946560c581f2a317135c1a18170907b430441e517d87ba1682890c143028a448284ec3f10acd375e33884089593086c0644a4d80ee427437f484b8a3e0ebc2b1483d8cfa1ab23e1c143028204920cac529082106260c49074800f20f416782e103f2001c6b28195186600f48ba87c300f603746c08d9d06f62b223e1c007107a065461987c300f60a123e1c0071bae212c003883d032a30cc01e8cfb1aca31a43e18025228629323e1c2e105ae06ec0e48d1d1b86151c0da83ad0f86087a526cedb0e5640a47898a4581ba36720cac007059e0b840fc883d1aca31a40128a4519f6010c0ca8dc3039a0e648be8a4d0b86375a526d18d042e293468e517d800e0b3c17081f9107a35940128c69148a)))) (q (q (q (ReplayFast.packedGroup 6 0xbc0818545000e147c1a7847f05c20b3c23684e518a601346d883dd107a316c03b86ff0dfa3fd42dc853918da15cc2d0859d03e605dc868850b18e217a445c4e3780ee422429c4db189ca00bc630839318b51396081914309c9369668983931a151d8e835800689cb00bc0818545000e147c1a7847f05c20b3c23682dd08f60f7427285730b4216740f981770a1622e42f485dd0cca1ab2272c027069e050c0a284e502ee008c0218da5009a01dc37f86fd1fea16e429c8da11ad232ec1e787629b4b13940a28143069e05dc01180431923328c0968133198a42cc68b44e5804e13946898d0b19ca3b6c28bcfef1e251396013804d00ee1bfc37e90270b7214e467f8edb1ad113866898d0b19ca0f3c0f28ac6820700bc0828c65185e366468c8d61009a070401383cf072601dc37f86fd1fea16e483a84dd0f4a068c8d28c92805f0414081802f18ca371c61780270a2e32442708d190382013429c87310e6a409c861807706f213946498da52242010c6b085d519ed13861a78143028a05e42a980230086358467b81c71db61cac86184e11b4b44f47d34c91820a00bc617851705c2040c16b8c9109ca087c6d28c651926371c65b8d611b62403468c4db1868e01fc024802702ea3be429c83970e6236c4375837101c6334a6d2c1c11d9a3462648ccb7074604cc6d84517820a00bc28b8d7c98eb465c6694517820a00bc61781031b8e31946b083810cae138606a8c92805f040c00382e1059e147c27081f318ea301c28b8eef184630dc29b8c1f00660b8416b85670aca0de41d786571856302c8c6821b0eca09e40178e37187d00be2b286510ace0de420b802f1876369460d4517a242010c28b83af192215aa63ac2cf05c213840f980070a3e040c16b80d5043e3bb463a83af0d8a159c8c7854514ae40260e0901498eb3bb406a82e102060b5c10f8c750a8e15148c790150382296263ac0d505c2040c16b821f028a050c16784e103e605dc236847b036a402463a501598a6347c687865718fd40268c788689ddf0e942b34eed800e147c1bc8eed0f8615142b34eed800e0de428f8eeb0ace151469683811a51219610d918c908b147c167846d0ace15ac27c86770cfa1ab42ce483d804e00b462d44e182060b8416b8845201220f48c6810309c20fc48158eed231e2192776c1c122fe15ac77682ab1a0d219600384e1107a0fc41f9902510ca41a480a86831dde212c0229120a02b0b3c16b90149ddf11d40a086831dde212c22c900f0a86459a834c7c314ad21960a1847b028a05dc83487c310ca008c0219004a0d30b3c16b8eeb202b43941a25009907a04fc0a083f302e1374e804859e907b11b441e847b1ba6375e1d784089ba720f4003851f0b42168c23684f908f6158c3d58408907b035441e4dcb838e339a6d2c6790ac920f6003851f0b4213e4270810305c20b5c10f883d038206d42b286791a0d20f6170810305ae087c00385a30d4a147c2d084f9059e06d42b2918f0cf228f41a2823314a9138608180070a3e301c27085a30b3e13e484e4837a0d2022a270cc1f0a3e11b423d84e1183645cc81984108e030a9c13844e1986e147c2708c150a56151c2a28c1722fe308c104805b1db61d640d144e1859e11b460d85650cfe19e43564103800e15cc081870109c11f0e8c2838b070235723d5c2cf08da20f23b8c02b004e313a39ec5b10d92449a380c51f223a167c2a082cf08ea0b5c23685b107e2158c36486ad0cc21b0a2eac1c71db513860038103020a31946178d61004e13842ea8cf71db6147439590c30e0238f47d3804d1926468c68c470186f20e041428d7c8bab30bc29387ab0a4e447427085d50e0201248d18c928e03149c88e83cb09c2358403b86ff1fea41d428c8dcb0e021d8c65b4701808645922eacd1907e2013414280771afa1bf406a853f09d716e43d28c9289c315cc0e081c71a3233dc69c81790a9a149c8c0917b0022142a081c007020a0b8416781df03e6149c3d588370baa31940818db109c2070468c8d390a9a390c0988cd289c3077c29387ab0206009c2708549229a374a270cdb10a4e05dc2b9847505ae0b7423d8dcf09c235f41a7854b050a142c2d885dd0d861a941f8859c89c3013c83e84e08207009c6b08ddb1afa013c081852b224215340218d19196e0704096807719a61bf43e19071082a1ce2081cddb1afa013c1a380270ae61c046e7873d0382346469c851b036a1d947218c9303fe09e4669807f0f321dac3b690b50b6202c435981030c4e13ac375473d8a76013c0a1814100ee1bf483887990e721dc466947019bb635f46d2873d0e020ccc6e986bd09a61b8239ec1c11a3242e469c4701809e009c03b91190e0207fc39e82369b4b19bc69c45d5800e0b3c17081f30a8217546eb8da50cd6212a6ebc541000e149c2b9847505ae1b2c3618dd70cfa212a6ebc541234e1592365c5410b6117562a080070ae60b3c17081f308ea0b5c21c8da50d96175423d843908da375a365c4750a82149c2b9813f05ae05042b183f10b3a16c436186cb0d9a05c26d2c541000e0b3c17081f30a4e1594236847b0cc21022314c6290b6120de0828007059e0b840f98145028605dc236847b185e369463a9025106d39be092829c906f00446d28c2b18461504293847508f615940cc8e37187e10b420b8837046a) (ReplayFast.packedGroup 6 0x15342b9847505ae14b239ec08d036e1534003857308fe11b41ee847505ae1d942e68c650a5b147c45c873d0b3906de40f81b71b42170c6cc41b7805e023417082d7036e00f4890852c836f00bc046881f036e0b8416781f308fe11b41ee8ad1148e219c1e78c4f03923192433cd61039233aa0dbc1df10ce06dc1e84867807a46020dbc1b710ce0e4463281e519ed219e0bc8143028a219c6278c65039220d453e886980f6008a433c1e50b8a33fa40fc02f011a0b8416b85470a5b46840da43d198c2073e0f28000836f21a462d408d87a20232064c47f08ea11b423d8c5d03ca3bf2046c2e1103e023400382d70432219c064918f036e0eb4270852d0e5640a40e7918689c3324c1038d18875b33941038c7c836f15cc88240c985ae0b8410c813f0fbe023443382d705c208640db82cf103e07cc0648379075a45dc51e81e519d60e4467b43ad88fe11d4236847b14b2408c56440c9811a219c16b82e1043206dc167881f03e600bc23f814308ea11b423d814507ba032401188c522ee13841d68ac99592343a270d17708fe11d4236847b20461384564c1bb1df9231603d8a5690cf0b5c1708219103e219a0dbc81f05c20b5c1e88219036e219e6298c47189e06ec1038a58836f0b5c17083d1043211fc43382cf103e07cc046802f08da31c41ee8ac9079e23140db81e500f62b1a0dbcce5036e31f429f807f040e44da462c143028a23140114c7186f62b266758c871a1607941038aa892fb0dec6b0486585c20b5c432486983ca33aa433c503059e0b8440f81f3000e13d4806481f805e001c170814305ae05140bb803d2242008c1e8821910d244648c74763840e21a21e8c0d1005d03261a7802f18ba35541e780d1069e343c17082d7043232241038866811b00bc0a18145011a35d41a780c9042f05dc01e80228193344c630802f05c20b3c16b81f3000207940dd80d1043232341038a3c811b344c017846d08f6023406481c3037636640008d31020b40cc82484108193032463041038286051440e881f0045032629f805b028a050406490f71919023617082d701a20862017c2e105ae05140a0802f042e2b240178105020625f40468c271aea20f41e88547042e368429b804f000e147c6ac8765070201dc37e90710e7210543b18c71052e333c1b08d950cd61592638c14305ae0b740a08e6e8ec710d485c8ccf0f3236a21e8c1c7000234c48198435195e04b46674217805e02346138007020a040c4be851f042e07040e38d1300021d8c698421798e2001c2b98105005e040c4be85410b6a02346138d75009e20f417082d7042e08641e88d12842f001c2b98105005e040c4be85410b6a085c06f4c71805e040c0468d75184e0e046ac4c4d8382444a046cc71107a31c4081808d18ba0e1c017810512fa313429b8c6d22f2037a626d07f0382071c6298c4f18ae40cc21a8c4c811b0414017810312fa02341e783cb000e147c2e28d691ae215cc2a085b10b3a1b2445c4c71811a301c1e78c1e811b001c082802f020625f423f846d011a0f746388c23183e0dec5e283b9188619f445c4ac99592037a3d5c51f0f550236081808d070e0e4c6aa47ab8ae615042cf85178f56158a046c02f000e0414081897d0a3e023462e85170382071c6298c4f0ec6315a28bc04f107a316c1abc0770dfe3fd47239074811b0414017810312fa001c23f82e1059e11b4013808d02fe071c28b81f307ba355488a8f111ad102366f2802f020a040c4be800708fe0b84167847508da11ec04681f31dfa0d5c8bf8dcb086a42e466184371a0210748378ad286af3c4467f906f222902360178105020625f423f846d07ba023409f891d038232ac687408d9bca009c1ab876b0e1202321abc02f1bca0414081897d000e013c01383571a4640943af836321ae342a691d033009e1d9c3828077038240940a18141194604b40998cc51a2e44a40928d23082a14ec39c50258a3e1d8e2a386c50aca1a0c1dc4357809e009c81281c11a0e0d5c3b0870b2336320c28d876286af0d5c6945025949a34a26f2c027005e001c082810312fa147c23f846d03be079481286ff0dfa3fd4838906907ba44542e28d691a8243448b98de4a0d311fc23a846d08f63bf4673804f20d210d485c8cc30f323402834c75f19c940960178105020625f4812804f009a012c6878ccb086a34b2812c027046201da655cd2d086a40cc665812d19553be667f8d41206632ea4becc65185e36646be8ef9070e11fc09f846d07ba0eec4be4ef9879e3582723c4dd20fd040e082802f1c8e36646178c65028a050c1a7810302f2008c0128d610a2e33dc0218cb70baa3fcc69c45d5825a334a28bc3930a2e1752723c103005e001c77c8e46a01b41bc2d04f138bd2177277cc51f069e15cc845847f08da0b7423d87ad117218b41ee85dd0bd21672776c1790cf1391e003851f020600bc23a847b1dda3fcc77390b9086245747234eef9dde35741c98d949ddf0e5c1ce8d589ddb00bc69887638b8a3502272c1f30b45040e0818545069e050c236847b028a13940bb802300861d8c1d4840a89cb001c08184e50ae600bc28f847f05c20b3c23681f322f91396272802f1b63309c638c5c5186d19e628f82dd08f615cc45c850b0cf219b42ee44e5800e040c28f84e5038245fc68390331dce328c0998d1689cb)) (q (ReplayFast.packedGroup 6 0x31a43598c33072601242738efe8ec704fc0a0918a8d670b84167813f028a00e40fa80ac89cf005467d81bd039634746e184e71a79085e28e8037034342140c24015960231a40a1814502ee010400a8d1d0342085c0118d65069e360402d853f0d66032c619802d03824622359cb0118d205140208143042e05dc01180151a3a0b8416b8c9704321d8a10bc2170d66335a10bc2170342005468e810118e214f464b46b3842e36040d080151a3a019402f8c9718660704782453d85c20b5c057820700e2086403c8b14842f011c0d080151a3a018c0348c33192e359401682070382173403b8dc30dfa148c2a285b9034614f46ef86b31a79068665181a100c632aa0d0cb0118d201040bb8143028a33940114015802a06846198061042e33961a78cab9aca0dec6c041a18342005600a806100de01ac66b8cab1866337669e9033025a32e2655cc331b8607341f383bb14f900565808c69008205dc0a18145004631c445b8145028605dc5808c690082008c1a783e701ae34f485c8015195610d41dd4cab869e360423a847b086e335c20e88d698e32c040668c68960302146388c97195633745808c3303822c046198c71192e02140038027009a01dc37e90710b7204fc0a0806900ca360466b853f19e20d9408988fc99bb3474033802e99572c04651c1a118652c066388c97010a2c0210bc143028a085a638cc711a3a02bc170813f05ae0864103894698e331c4619808500c2001a638c0af07ce0214630c07301bd30ee0988cd689cf10d42a3847508f601bc85c901d20060ea421841a187263592087c1750e1a16e40d181a10162139c0878008981f03040174c07895605525e2cd1d038a370a580c05d000d0f861c383e09593368429c8d12955333640988db6947b070469249338226187466e48c59f760cd2434c39907423572433c06f1d9917460e081cd1a31138e25590e11f6e416a1b3c4d502e100160028c0b06ce03548c88c3286cf138c0178005181601a40338c1700ca0b8416b851f0ba230dc10d820906ce310c2a186650ac91746271802f000a1744605476fa29a412a388c5430d6719b42b24679802e00642a086788ba315042e846278a3e3a7a2e8c573018216d2271c005181630bc2e6876e86cf304460b8c2308ea0b5c16e847b187e0a8c21b841d04fe2c02002c02f000a308c03782d7015e0b8410c806d08ea11ec1b385450ba230cc06f83a50b7e30dc62185b50b6e0dbc27886bd09c6158a2e8c00518460d9c2a2802f00de0b5c05782e1043217441d291191b6117461b3851f000a308c2a2802f00da158c2a2847508f60dbc621866509c719f42184367805e0014611806f05ae02bc1708219185e172461985c3186e02d62a59118800b219c6158c0705c20b3c00281f3182a07943b69183148d00161b38005041630dc0ff90c9016a30bc13c854d005e01ac608835f180e006460f8d891ce630cc2b985270b66422c35985d10c7a189c61f40b5805e01ac005801905c20b3c74988c503f100166038c1f006600bc603886718560d9c0358c11016a0b8405782d7043e1db402381ad09c60fc400244e3983e13541fb8379075e39cc6178c330a22138c3ae871089c741c43cc91b0800b307c0178c0706be219c615836700d630443b68047000a0d2403f800b08fe11b41e583e3126628f48cd87070012138c0b9907510d2305251ec1df147924ce3ae876100121c2c0b9808b182a077c899400589aa01fc023800501c6303c2038c1f187614643888e670eb921a63628d89185d1db605780de816b00bc1b3806b1822301c03f8047028202d485a876d10d230dc29b90ed13a521a61b3854d2232301c17082cf03f230cc0f48aa88e23307c3d9835d06f20f2c1fb436786be301c03f80af005e011c0a08c1700e2081c29f8711016a09e485a81270eda0d9a433c02f10ce305c0358c11083210e423a847b06be10bc60382e1059e21a40ff820b186e24cc0fc8c3303d22b72499c54d223123162b9854d05ae0b7428f8eed1172422c316829c90d300bc4338c1700d6304421c847508f60d7c21788690352231420c8c0705c20b3c0a081f9186607a455c81091389231617080af05ae087c017806b180e011c0058933118a28f60f291331829231660f837d1822106421c847508f60d7c2178acb118a44541de493385c202bc16b821f0ae600bc0d6806b182210646038047002e002c00c82cf08da0b7423d81df03e6149c8458199118a16748b185dd229a1ab2462c3cb183e00cc1be919b0e0e1c2c838876121ae0d92434c43908ea11ec1af802f00d610bc60884191641219e21c802f001611b423d819d10ce45fc0e18c2f1836148c819819904ca1032433c02f0a7e301c03f80471de51cf6318842c8a5b050c09f80290ee2391462541b7825e328a081c0370a3a219c76d402f811a0374017408d800e11fc236808d07ba06dc2a6873d020636642968764820700bc39e800708da11ec0818527007a0664698904907a3098c20841038e7a06dc01780070ae611fc23683dd05c20b3c23d81f307a200040e4810300761684292841090cf3fbc83a481f870a0e446aa473d8b9a001c046847f08da00bc0bc83dd036e15343b2852d0e7a0b840a182cf028a35841e7881f069e008c01e81f319ee0794499481f9ac2050c0a28d7d06f623244348bc48a5b) (ReplayFast.packedGroup 6 0x458c35e85dc8a5b14c41c68015188e39742968c568f33144483a40c9805e011c00a8c651926009c58080770dfa16e40648cd300d6346429f87a48193324c632802f001217440398101019201c2088c5730d7a16ca064c00700162c0432b8dc70a9a011c2938017003203240ef81968193001c2b9807f004e0054167846d00ee1bfc37e870920e2022c3cc83cb1b9e1dbc2ce40098ba200bc023801505c20b5c0a0908d0ee230cc03b86ff0dfa409c83880c9069229140ff8219035201ac0048cf718ca324c66981731c7a079403f86eb09ba2694088836480130d240178047002a1dc403b86fd0e1a41c42988365188631f46278cc300fe02c4088811310520022621c02f008e144c00a8e390d66316a064cd7d01921e5c6764c3b8b8631b2619cb011afa2f161cc8d5496030e348cf4a45802a42345224a4798fa33cc67f4a45948e089c52c4a3d9a32170c68f467980d2037a296c0771f4e14b22ead0010d411746003802f05ae01a4170806f043200542e880b5231d174616b802f00d20b84037821914b100560038679002a28f4293812f005e002c374819904c6174403581cd0baa32da51ec1cd038e33da00ac679002a0014617812f03923052374c1cd1a7119e6580812f002a00145228a3d0a8619e428f85650cd61ba2522ca3d0a3e1c4251eca3d0cf30054580812f000a00bc035806d00ca2f1433c8075201128f6580812f002a00145228547178a30cc3b18a3c986729142a38b010a3e04bc017800b033200540028bc504ca40cc23d846d08192916580812f005e002c28f8199002a00146198a450cf215941538a3d05c20b5c033821f036530ce28f8b01025e00bc005819900320054002817705c20b5c16e847b053a443c5e280670366087c2b9850b0bda17725e2c1c11a0d04be020812e960300548bf85471602306c5228c42960300548bf81c71b96151c6818a458a3e25f633f85648ddf0b8416b90cb218a42e2374ccc7026234d233bc1331a69179637785e48a7b0ebc33b856a86c30d846cc412f8a4e07c40cb4015802a017c0464015948a04bc4be80150dd203741da874900ba018c6988c831a0e34b4694837b0a791ba601d8015051a01f402e806301ba34d46988c831a0e34b41c1853c851b01e4046412f948a0054146812f01ba0ed403e805d00c2018c06b8ca51a62320c6838d2d18ae34a41bd86e9198d04be00a8cc7194a04bc69a4a45948a005469c4a45802a25f40e18d0692fb018404647bb819600ba29dd0df13a50056236847b002a0234030805f198a070c0dd8cd3020a330a1b0c97d1af9005600a828d801600e4017410f859e11b42d185a10a4a1ab2070c143028a140c2828022802b043c06e810108ea0b5c16e847b011a0174030806322ee147c00a83b50d0643c4151843720260aca00ac10108ea11ec21780e1002a06ec001408d81ba035c046410f8a4e043c0cc41b78a9216d2087c26320923a1a00ac1b71a2d001e00a8d9d021e14ec67d800718660ecc6e181c9021e00546ce800718660e9c6c083b31b8614c41d88db51aca14ec67d851d06f2050c0a087bb0eba3fd4838879d06c246ac66b8ddf00be0a3469e47bb821e359429d8cfb0a3a00dc1bc87b2800f359429d8cfb0a3a00dc087837920a2001c6c0804f1aca14ec67d8037021e0de40e38076800f359429d8cfb006e043c1bc80151b3a0e946e181cb000e01dc29d8cfb021e359428e803706f24142003c7bb19720d3c023804d1a3a139c01f80068f7700546ce87bb021d14ee08780151b3a291401e8043186632e429d8d810f770e8c3dd453b948a00f4619810f06f200546ce853b1b6a0ebc6e18531178a1bf48388739082a29140218cb9007a30cc005814302822c025e2c10f002a367429d8db5075e291401e8c33009e010c65c802506f2050403b8bc5025a34f48cb8cd6960304b40928cd68a77291401e8c33008614ea522ca451b862c048198d3c9603043c5228dc3002a36741d78db5076614ec6194a45821e00546ce846d08f6291461983b10812291461990491a7929160bb810f002a36740a18145148a36041a783a3004636d40368c3a948b0734087804f1aca00b41bc90628d67013c0168efe8a7704cc65c410f9aca14ec087806100d630cc66b86b3039a071c6e18cdd19f51ace29d810f00c230cc016806f1b021acc023800b05c20b3c09f814500ee1bfc7fa9027148a137429890751b860f2c3628cfb03ea06140569174948b14ec087806f1b021acc0308c33005a011c03b86fd20e201ac66b80151b3a11fc23683611b6a13541fb80db07c5043e359853b008e34745228c33005a07040878d810a7e2c0400a8d9d02020354038410f9a3a291461981c1005a1acc29d8047002a3674034806d192e335c10380770dfa036c087807f18d12c0666b8065192e1da43d246b3948a30cc1cc8381005a0e5c6e18d811b6a2c0467d851d0a76006400584e71a3a33ec0de806d19ae01a464b8047040e1acc634807f1d96043c3924b018a463b9c69e4a45802a2912359c01501b6367229dc0151b3a036c01744e7828605140bc806f0045005600a8cfb160231a41f3847f05c20b3c09f846d028a35941ed803709ce36041bd81f5015a1acc0058c33038e313469e907f1a3a14ec85c8dde89cf005467d8d650a3a00dc1f3846d08fe0f6c6388c971602))) (q (q (ReplayFast.packedGroup 6 0x17742f685e9033242342cf4423802e147c2a080190ae618a4285435780fe108a071c04f002a01dc37e85b90dfe00bc1a4800908fe11d4236847b06ae19dc035907f09ba13a429b8c6d1932336471e807f0dd6038c77c4357805e019c1ab467786be40548c78e4886af31341ab4111a0ea3fbc0c240a987961c0a012c00b00120b8416b80250a8e02a4088821f03690d8e37f86fd204e41c41b184dd0a6e061467f411180160326066802e815300240128547001600bc00880070a3e15cc054908a804b0444064800b005e003c00880070012147c00a86771a16343c1c0802506af3b3c68f41118192002c0048015000e067402681110f860d5c432918f0dde1bf42dc8539034614fc6c246ef804a01da1abc00b005e003c008851f0ced0446064800b005e003c00880070012147c00a811106ae19de2b985410a1602a60548573001e00442e8c2cf08da16c4275c76f10510d5e012804d00ee1bf42dc90710a721d7c6c24133801600bc1ec83af10890446005802f06f2043c1ec8844821f043c1c083931ae9043e3948d548193002c0178009000e04cc08790f9009a1514020803f004a002c00380151dde03240888ca100ee085c37f86fd03be3fd42dc8f170a720f2c88a8cba82233bbc0268041004a005400380770dfe1bf47fa85b90a72044471d907519ea36dc1e5821703be4452088c041002a001c26e851d034633fc0ff800f0022147c167846d0ae6142c2d9811101531674054859e819303246544133801204cc1ab84eb0cee0eb623d800b0a8a00440038475075913ae004800b005e04cc003803f06ae1514008847508f632941d6c4351dda1bbc2188ffe86b7002c8114357801643e2099c009001600bc01f8c90821f15141d2906a819304cc7278d5c801301cc00380090192043c1c6839f0732318c43485d11aaa0d5c005803f1ce90d5e1a78015000e04fc0a284e7015a342c06781df03e214cc6438ceb0f4a00ac3ac8796821f03240048d610726036c6cc40c9802a043c6b0802d06ae34641d68d7d06b614fc0268077019213ac37e435b821e0d5c68c804d0012001c1ad812f19ed0eb608783571a3201340048d61005a0054003813f028a0eb4005806906b6324c03b8cf70dfe1bf40f88ff50b7202b41cd87278796435a1d6c34f021e00240a18145075a33dc296c1770082008a1d6c357021e346400a804d1ac200b403b86ff1fea14743d94357821e00240a08357069e139c1d68d39009631d21d6c10f001235841ab834f09ce010467b851d07590d5e6b0802d002a001c09f81451afa013c2968cf703e2010405683cb06ad14b66b0851d009e0eb601680151dfd0d6e6b0851d005a005409f814500ee085c37f81df1fea3bec056410f8012001c087802d005614b2087c5cd06b60024003810f075a1c9c4d283ad069e0d7c273803f1ab232a409990648e4f00241ad810f069e1cbc273803f0e4d0eb600a804700de01a403b8d0b1dbe321a087c5cd06b6002400a800705c204fc16b8145021e1e7c005804700d208643d783d9016a02b40ef81f100ee085c1d687a28f5f1ebc689479f821e17341ad8009000e1e7c4d2ca131a2601344d24a1385c20b5c05a80cf0431269629989a48f5f32343b487ae934b005400382e105ae02d48c482188f3f043c397c5cd00120054397918f0f3e012403b87a38dfa16e41f28a3c8e5f02bc3cf410f80120d6c1a784e7008200fc2a9806f0a22173400a800720ae1cbc6508caf0b860f6465d85732346376c63c8cb3009246ac10b8cbf03be4534087472f802a0d6c00485110b9a41442a9806f00ee0124099872f23461e7e2e1879e8e5f01243978c8c8f3f11fc23a846d08f632640678da08e4f05048cc452d825e33aa1adc00906b614b4012802d00561734003813f028a174405681f119d514b62e6852d002a001c393804f00ee1bfc7fa879f07961e642e8479f802a013c03b86ff204e3fd4003813f028a02b40ef81f10f2e3c0a393c015000e04fc0a28d7507b2033c0568c8903be07c40248ced00ee1c9c3cb473580920334644452d800e15cc04d809d008200fc00a81410a5a1bfc03b804f009a012c6878ccb232e34b2296c015000e409c5098ca919d6144c0c385a1049a14946b6435b8a5a327400a835a8e07077c05645d187b23562296c02d0f3d0f860f880ac81930134005802523110026017800900ce032451e8015005e002403380c90ba230cc1f0852d004e30ea296c02f008e005403b86fd0b720f94104802f008e005429980770dfa16e4381827920e20b5c03284751b0a336455487a306ca37a420a8d410cde19243b186b087c300bc0238c651a32371c0138e368193002406a80070ae600bc004806500ce174400a80c9181e0f846be8d1919a61e8c0db8dce87c3174400480c9005e011c00a83e10e6a430c41e807687c300542e880090192303c0038573005e019403381b707c2343c66590bb1b190f86017800900ca019c00a85cd1a26333c3d18da881930f846cc838d1ae900262e88009019214b46be411190520444825482988ea0b5c16e847b0bba1a94361452d9912005462e8007178a3e9c37e85b92042343c37f8709004e01fc293802f002e002c00c82dd08f632742b9854d211616c40cc819703be022c1e5859d10523642064c02f008e002c00a80c9071a14c4786852c9053) (ReplayFast.packedGroup 6 0x1bc73445a7890a0fb4260452d825e149c0cc851781f2052a274c23d01f61c02273c31d0d6d129e2538fa889c3128c25f44dd85fa04fc04f8fc708d6052a23fc1091f5d108e8278152880b12a4085815287cb129434784c1208a1e142d48fb9213e02bc0aa43e1897e410c35b43ad896a0cc436140818436087c040909487530bf481b826e8373019c0dc43a58b361aba1b3c62f21dd0d8e1988ffc86b701040f8819a86af14948d7428d809a0f920d1cff5207103862a1866b0ad1033e06781cd038239da067cdf3038637d2054c143028a14b2028c54b0b61005626986d8801314bc329855c800f17dc356400585c20b5c004800700a230ac0708c0b019e309c60f838f0346305c10c8207162a00240038051051a308c16b80e105c2068c10c8c0b182e081c0028015028202a4036836b1822274c0858b2081530b5c170821901510016002846d08f600fc20541a3800e002402881a3051a308c1a784e7075a306a146c0510012033c00380151856309c1c1835f077229f20d1c0510012033c088cc270b9a30ba067c051019d038600480e100a3014402e87ba80a30144046806301ba001c071c0e31af235d41c78d5481c7038c6ae83831ab1038e1be837b1b2901460038015011a0b8423a82d708f60504031807900c2017c10c842f14ae3aac662820718f500a628e8110804b147401b8028800f001c01280630119001e0048007004a0ea461783a30809001e0048005000e01440978c1480a3002400280cd0012001c01280e3185e42cc6088005069e0b8416b82dd181601443d58c37043e082c811812b00de30fc15180b5182d01468598c1100a2001c60f80370a3a0d3c00a81df013606142738725182e16e429c8627186d038e004800501c6036c63140e38012001401280e3185e03341ad8c0b069e0b8416b84e7182e08641038b1481c7002400280db0809009600480e3000a036c0718009080a0092099c81f1aea0dfc6ac40e381ba009407185cd1ae9038e00a80e3004a037453e837f070a3562012c025001230bc00a82e105ae0234030805d0432138452c40e3851a038a088c0370221038e01283bb019f002406d8004805343441268e64804b002401483b5075e001c00a80cf004a15cc2a080e320d9043e29f805b0b72169a071c009076a03860668004819f002401483b5000e147c60d85471db900a6003851f0052151c2b34029800e147c74f8007002a0b8423a82d705ba11ec10d80290016011c070805d00be463c835856b0a861a0c363829b086e033a070c009002a001c09f8145000a30dc60b8539183e009439883d9204e02b40ef81f1182a00e601b851d030900a600a8009000e00bc014803902660092014c007005e147c004801501c2448428b859d07b200a2067c141134e298452d893314a500a6014802e8153050c0a28823104a008a014c0d7004b308c6138c37183e305c1bd882a801300a401287c300520094087802900120de4054856a804b01cc012802f00d2037c0048029004a00bc03680070a3e15141bc856308ea11ec05480cf0cda10c41b740cf9a6a0e5c69440a9859e0b5c33e8683068a04fc0a08366804b0334003834f004a139c00482e105ae0864274802906f200247e9834f004a139c8c782d705c20864014837905ba036c6d28eef02560a8c0548393199235bc05ac27f15fd02a669887631b5900a601280070012147c00a82e102860b5c0a280e306c600a41a7854509ce0e9477482190ac602d48c788610046011c03680db05ae0b8410c918f10be218c16e80770dfe1bf42dc870d015214e46298c7f198a34941ab867f05322bf2054c47f08ea11b423d8c6d1a3e32646f08cd88053001c004802501c60d8c014851f002a3554054802f0032005c02380770dfe1bf47fa85b9019e019c68785391b0a15cc2a085b10a1616d426e81ff0b3a1c9c0d140cf8052001c004802501c635540548c5d06c60054017804700ee1bfc37e870d0b720d1c17082d71912108c03f8d85043e14e41058d0f016201ac4108e8b199502a600a8007027e05141ec80cf015a32240f88049015233b2071c3e10052001c071812f19da009400a8d550e6a02a601580770dfe3fd409f8145042e02a478b43e181c603341a7802509ce0f84026804918fd0f8616b834f004a139c1708219028a050c2e8802302ee038407180090a8a00542da83e08ba3038c0048007069e0094273801505c20b5c0238069043213a409783e089d700b452644e98a8a44621f0c3e10b8a3564564802d0ed10f8609f814519fe35a4015821700ee077c37f80ad1fea3f22071c073005e19e400a8029005e41bc02380170032001c004851f00e6317401380770dfa16e406f80671a1e14e46c285730a8213a2014c00901c6009c01483e10ee2312c8198c5687c3038c015802d07c233aa274c5b10b3a137428543e1825e001a1b1c02b005a04fc0a2883d19d60f641f040e389d2038c0278025002a001c09780cd00ee1bf48388a47009e005403b86ff1fea04fc0a2907f06c614dc0ef80ad07963c5c6b444e981c6001c004851f0ae613a42ce80a30b3d13a60048541000e15cc071851f05c20b5c27485b5019a08648458015106913a62a085730a0e14242e844dd8ae60b3c23684ea81c7001c004802501c6108e01780170a3e150400c85730a160b7423d88b90846)) (q (ReplayFast.packedGroup 6 0x39de18b84ab0212332666481529ceb18e40924ddf863e377a737c2fb000d39a617482529ccf0bb43504e6584020a022ebc54f0bad397613086151c9f1c84632c74718c939260e982ef058d319611d8c64998b0c7466290b69c8f3f942b985b2948f161452343a5860a0e92722c3050bd21ab271fc30505cd083610682949c7b07cc2b98e3b8a4e167271cc5910b2e1e9271bc17f0afa07da704c0f108212c062218b008bb700fc07f44018bb610041234e019ada1aaa698c31d1a61311e1888c469beb08ec8b64df39f721f2c61b4de988ae0f026f2c2e91b9d378617887289bbf0aa41a24007892a001a6e9cbf30b562c8a2d9c4ef0b6536960868da49b9f0c4419a4dcb8ea21f2c85b4dc7821604da62dc49918b5370e2d482229b6f12543564c5b8b2a17d435446af8656316a059c4990d5e1ab42c78595016536d62a2850a84a3177c1284cb98bee1aa2194c329197136c619586330da21b0a6d4c31f0da218cc7da4da5862e18743db84a69b4314946e94d9d8a4e36026ccc1a90431363614782189b13090c1734d858a4606626c0c03d033135f67dc87cb187e0b6c61b425182fe09426bcc5fb0bd61eaa61bc31d186d1d6618a87588507044c254828321a6054a6bac5210c1135be2fd850a9adb07e40fa8c0180823a325fec1c9038e38425fcc3530811179e020803f04d9178e2f18c010c2e2ff22f1c6150c3a2fe226fc5e709be178a3d5c5ad0f5535a608d83629acb15342d84d618602332c30d4d5d84e2010c1374d559f6e09826a0c4ab063a054a69ec3010c0a125430d4c07863a301a69cc0fd200934d624983e308ee1042698c3351f760982696c46f02bd02560ed80951fb5078e0f1869c83a307441114d29821a04245164d258b5202bc10e45018a0213e43254d2388960fe48024d1f8236429268ec5250b3d03de07b8191832209ca68cc5510c95311e62386b89a2f05ec0bc821a9a2706a485280650439343e25886c69a1709b466981969a073f840cb4c6d98da09822fec5270b3d17b611e85fd0bda1c0a312c6970c49340635e82e704260a6a67fc3f9089633ee2498408993b147c2b284f90b3d09ee3e58c9d0d1e0c5409e8fb90f96301c13d80af052a074410f4cf7823604540114cf599d633ce035821884f70c5c25584e704f6054a431c69510c533b601f804104e533ae10f82190a9a1d923d4c4930f5133962fc86c90c4d313e24c86af0b1e313a60bc49b05fe305a66ec6171f4933663908717026d333e2ff8497199d30fe255831d1f721f2c61f4cd78656449a669c26d0a5209c23b1c23d0ec5333e07d8cc28d4712242c286a2999709bc2938a5a99931c8438b8134998b1f4c3918404998711347df4cbf8966057a65dc633053932e6259811f02bd32de2a78646996711e4235840a995f040409b44238952108a655c05d00c2086212ec2db04ba07d2627c691075a0dcc25a8549189d32a67d5834490431a4417e882103ea11b4132861a994715342d94ca1839a07047914c9d8b5244d264bc3ff0c5617b45544c9386e61eec33486e298870c742558c432269324671a81c91c01306e3748c1a991b38240e18e34991308f414c4c878f96129a397c4970e5d320e2b287c10a861b0263fc25b05cd31f617e818b01ee09b263dc05f02510ea60c683a898f343248a286c098eb087c10c854d18e301843b24c6d9f6e44d24d2c32f134931a61968fc498cb042414147af892e1eba130c4ab20b506c68a28261036201ac2194c53847a309c7e3869518a5318e185833498bb0bb434f4c5b8c861b1a62bc46d22160012629c23d1f8e0c9c34b8702934b16bc2d689a4989f3f348254c4d865e16bc10d85510f75312e3528272988f1dbc3ea4c439f6e054a61fc4e71e02054a233c46708ee0f8a61dc17d147930de89a901b180d30ce23290e2985f1a5c0ec82e6984f0bf40c685fd04dd24ce0558932818f050c11f8fc4818b031c0624c1781ee029a60ac5d30ca61792608c06b036919662ef8658981f124c1ed4c0b861e23142024bc58ae607d25c5c2fd05b6096c0f94b01821a04da57ec2db059a0b8405c4ad585b60b3413740c5818a008a564cb8b021627e2554c2410bb917962f2867694b709bc1388a4d8086065a523c58715a9291631890dc947b08fc0114a138bfa1a1a4d2c2fd1f8a3f64120850a8e6b124c39a84089267126c0a548b9825e09d23d2c6410f4921a610d8869043d02e67ec80b905cd2196186886490d3019c3b2486586162c0a431c24105cd218627984ef0c95217e1738fd903b2142a410c2fd10412116462905a8037006c094483d836e0eb2414c061036120960ea82fd000a3f2c0f9482183ea207e12b82e68f7712d419886c68f5f03ec0a547ab8b5e142a3d2c63d0a151e8e0ec857a8f3f115c207477186163f023b7c6fb06691da62d6857a8ec70ca41734759822612a40a9473588ee0f6a397c2fd01f602ac0a547298b0a44b2393c1d51f651c0e285863703560a6a31bc62d0c6e142a209c23d08251c0634790448a5b125c29646ef85da45ba162c2ef058913a62ff84e886c30c6c87f40098a1e0022099c13306c105462548150873700dc71f405380a60e6a273c4ab09cd129e18b84a68dd700dc78b46b780b6392233cc397221119de01a90d08c53070c810412b869e04aa1adc52706b5189e24e91528ba3) (q (ReplayFast.packedGroup 6 0x35ec1ca8d56972b170c6f64b918caa34da59ec6970d26170c0288d4295d7170c6ec4ae39afe358c1c08c308dab0bec36a4acf87da16142ea4acd8a220dfc85340e784b6039a2aec5330ab92b2e2498ac7a18e1042551c2db1b192a36270905518c5292e1888487214129262d58700934b0bcc2c385d4903f1a4c4d2475f864e207a399c10919b2416a382c2651801198602f87488bb7176c3308e2680a7014c8cd866b8e161cca1f9c3f31efa3db41c78f808cc33db41cb8f808bb7176c71883811ee9176e1be838b1c390fce1f98f7506f63e321f9c35f0706176a1aac0a107bd07f6332866d1e8619ac7ac86611ec607f470986790ece1c1401683f307d60d5479243eb809a070403b435582620a5c75e41fd87e619b433086651ec63d0c28c866b1eb2150c1f58f5301ae39541e783550eba41c43af81fd1e96018c84141fd806617147b0853f1e4a0a5c03081b50a363af40ff8e7d00b207f229fc53f21211d7e20a8e991e96106475e82970ebe3c921f5c3eb0a860ecc2b343f38cda19947a1866b1eb2150c1bc83f28bb73dc41be8f7c81d31994335866d1eb203a433686651496384a246c35d1faa069a1f5c48d01d106267a28f3d072e382a074c3eb0a3e158433280e9031232e45ce418981d2147c2b08665046a32e454240e98cca19b4291851f01d23d0c7af8ee50b0a161c01440e98cca19ac330866d0ac2148c28f83eb031208d459e8f631ebe3b942c28587049a2e5455d8e9708d2124c20483e301d202ac2ed4189849214347a18f5f1dca16142c380370311291e2518efd220d1236332866b0cda15847a185431eb20fce1be83971c2641dc7a543eb8a3e148c2b0866d0cc219ac3328a4907e61aac65483eb04622b3a1f5caa3151a03740b78ca90d56291c24683eb07de3e321f5caeb16be2f840c083eb00012a8e355816f02ca01d4222844117f628d431c8631081e2e4460180f11ced2a3603a8e0e88d311dc234840887e7147c336866507e63d7a523c0dd01ae0f7a1f9c6650cd6291c33085610a46147c54685871e9a0fcc5518acd087e42e45654aa3888a110485c8ae2948f2a3428f85230ac219b43328aa302de161c2c28a47195211145634a479952291a551c51f0cda19947af4a8d8cda19ac3328f589493147c2b0866d0cd619945518a8d07e62922654c2f71951292e1cb8f429493199433586610cda1584291851f15462a347ac8f5f0b0e292c7a68a430876124c80b8a489497292c7a6c0a303ed2a360b78a8d0b0a3d7a546ca7b151a11147ac4aa38cc2147c33285610cda19ac811816f0d562a1455184450d562a4454283f707d63d32811c6610a3e1994355866b0926103c204847707c6051c493448d85ea408c1a243f387e6123486d84daa173124c80b46ab85f61aaa85bc109062a381236ac6d50d5942d611d8da4a14b128c1768311213a1302850c2ed09c242763b78790a12b111c2615093866a3bcc3ab4e6f8da639ba846c32f0d8142262619085a0aa373a83fd043098541f622b855f076d15ee2c7857aa0df1654300861aa0db0ba419a50698d9a10aa3a6c68f03a61d341b0443d894210f425f4d1786360f822fac3050be91da632f90a089d307743b442e185fe13a2167c2e1000a15f416781f887cb0c741f240819a2e020235dc3170d75175624385d49e5307240dd8f28875314841d450258946409425f4f239ee63c8c70c83911c594196223843f15c9418e179869ea0af128c25289b6a0a3128c25284a11465413e1878404a08b01ac85145dd848217cc2ee50399e0a13027a3c5530a152f46223844517a13d060e68f4107023d1a7ffcf731c323ffc71650378602186a77ecefd0fa5409685e8784a0470b4c164826ea04309043d0501b8bfe1042804c1772011405624e861a877f115c1df501386221c02806c487130d3ff6006823f01ea342a3d7c2ff0f5d1c661fe87189f6f09047db476382821d8a7bfcc1d039a34ea7b9cffd1ee60e047bf500982f607d2800cffd1c323ffe1bf8e209ffb0e341cc8f689fdf1484291826e976f185430e8bb684bb0bf412e4e038602458c30d43e189460f82650cca11fde070c7014fef994238427eec49b07b53f2e18c8e049f9302740114719847e1c62762c5271d893f0613284109f7f121c242898e9f6f17cc3d04fb5888e10fc2228bce9f57102c13584089f5317cc52d485f85fa217a7d3c2c90d8d3e9618c8b069e473dec7c3838d1c513c5e1e98ac69e230bb419a4f0d85d60bb449d4f058e3a054a702c4a522ae054a40fc7a50d8d097e12f881e9bfb3c146fe81bf039638126fecdfd038a3b42782cf0f1c5a06f47974f03888e11145414c8985b60b3413a406580ca019c6444f01890e121450f4eff890e12145d34a3d9fb228f41734efd8e9e130277dc4c10e3a055235bc1c30d6d3be646281549de71d3c2614eef888e196a76ec43f088e2eda00dc013003530de3e58fb903aa0c9c61b4d6f8bd635ba627c331189d32e624a8cb88887042c22183191db93bb618c84049dd3125482c86ac9dcf110c76fc10b1dbb33642024ecf9fba1a82694c23b1c912b266948ac89d9b147c7f24e8d8a521822745c49708151ac625886b08beb165c2fa86aa989f05043498fd9189d3a1e258914e85070c541414933892a102228bc3031265029624b8303014a145a6bec3271af9) (ReplayFast.packedGroup 6 0xf3453d845708a6171c36c8dd481c301740708c390a4e0d7e2e68dc481c30854070805d0872194c69f80b5025e30246098c6681c337740978c7280bb08541af8c3d00ba195c359812f0a32377202ed0330a4602d423982d90d260b7c23c83b51d4e2a1c3a480e1086e017414e8a7f02be299c4f8861d19bd1ace05a8657025e1acc61a4c3d8a4602d434b86950d221a4c0bb83cd14f620c454984570896114c2858a8f1516150c30986d91be130b62888015185a366c8198d32985b00541078acd0b92367a609d0c31ec12b3634b86911c75195e29186970d221674635465381ae3162288c46b08f210446598e8d194d005600a84390cae005421c90ca8763073461a4015802a34dc28880150762134c02986671a99014e34886930db1005632983b100a600546f8464d8d021932029c0530ca51ade23584791c11154634a86930aa20a2c32340538cde014c269864c80a73a342358479082219bc02980b51872098c78e84ef0a4e0ac414583910d6e30c468d81c120451ade6228d27038a408a329c3b108d611e46de84090cc642421d8c5110bca0ec200ac6810029179634886930686136436f43b198260ec42888c2d00a60f9c05a80dd1a6e134c34986911efe2a1c5428a81090e128c38082b70b9217521d8c51100a6179400a86811a76179428880150d0230b41d886970d2635946a143b18a22179400a86810ca20ec46168d2b0ca6420c6a1465383fe342460e828d038a16e43cd8acc8bcb30b4029835f016a1a4c6d98d5f1b720ef401e8d37209236ec2e986531fc230e40cc8cb504921792288cc2d00a637546f68d730a2217246f145118a2202d434b86910d2604bc293859d0bfa31dc1e581df006641d43ae87610b721c2c8cd8c9f0a3616dc69381ff0d6d30e60219010985b170c609c0531b6637546098014984337543298dee802b1a44349801498271a0469d405380a60ebc571d0cb0caf0854659453d9bce085465e405381aa014a299c5ab1799014e06d85231d3e0b64171821f016a014c6378c4904162c52029c5231d3e0b64171821f0a6602d423e82d108e611ac23c805303f23a4c005902b0a7a32646b58e731bb1014e01385231d3e0b64171821f016a1a5c23e847308d61a4423c83db0ace17f436283cb0a56077c29e8d2119320704029453d8cae32040e0820914ad14ce06e853287230b8c16883908a6711ac23c85330a7a375c2b5453d88d611e4622867d081114ce10a853d19650f6e34b86910b39083e23e846b07ba04bc1ed40b5816a083c65c853306f215ac33e8e768a6714cc05a820f15c514ee77e853b1849303683d8c29071a35da299c0b50a660e3429dc37f184114ce10780b51dca30921c8c0d903f102d61c8805d041e037402f806106f20b8c16c82df043209dc6018533191634446668d7f040e148c07082a3016a363a299c391041e037460180190d2e1a540bb85330a46142c16c82e300ba018410c805f0d2616dc29d8d770b8a361a29dc2d905c6086434985b706f2303429d8cd10b8a336a29dc2d905c6086434985b70a7634542e28d208a7711cc34985b705b2057c29d8c8f0b8a326a29dc6930b6e11cc16c82df08f2081c6098dc90a860a8c21b853a9827081c239847913a6042c2e28d331642366c8788436981b0e146d145339ac60dec6cd439186f23a8213bc277072235ec1bd8d9687230e3c1be8d7684ef355c6ad83831abd064e17182d10326066429381f8841f083c6da8d63041e0de413b8d0d00de0a147f54277833a42f2107c34f0d2e0b8c23e869505ca11cc16c846b05be05dc66a839904ee3d1c2eb850b0a960e44036806900c6304c1518223181a30646208c3904fe083c57f439199aa0e640bb82771e8e0de41ca83911d42306434a8697069e142c2a5847308d611f417285d7188230a461682d905be0dc460982a304fe30e460c82e305b2086c0e190dc84ef33541ca839906f214a429384ef0a220d1c16c82df04ee3a8c023806d00de018c6098c19185a30d461e8c0d0a6616ec61c8571041e435c62090c705323cf286bc1750ba609fc2769117034d33566da8cd518620de40318ea09b6b05dc2918db499ab0e5c1c9837905c60b646cd8db31a76431c6e8837119aa435c3d68d1b04fe16ec6e4821b038243761048a52a1af431c16c82df219e0a8a79ec6950d26153c79e4f478d2e1a541a78f46a1a71a5434990d29ec3143c85386511ec1434e2a88644a18f1a54349866f218d430e3ce8ff52185432e2358479081132de34a8693196d424634a86912121431e2a784250c89430e28890c29b47170c6d150c58b9a356a861c399221942f62dd8feb8b8635aa746c6950d22099433d8e8c8f67144434a869104ca3a3432887b31fd6157285cc5cd1b4542461328e8ca1071a4c2db464d868619322ddc69705c60b64349854b02b208642dd50238d2a1a4c3228647082a09e47b14fe98c2637c27eac4d91b2d3d8e7f4853e9b6b1a5c34a834f1b693d8669b8e0f1aa53d3634b869300a13d0e6d98ff50cf13cf6212864e9dfb0e34772c3991aad39de6c98d7307023112707c6910d26135c36c4d8d8c3a353265cccb9185a35ec1c08d5e997332e4610838b1aad32e61be8397184930066008d2e995319546a64c0398060e141c88d56980735dc1bf8d5a98030e2469b4be197c20dfc1c48d5e97c3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe5471143ab87060a1c1a78cb90756308c1c843ab87060a1c1a78cb90f860e421c1c34f19720e0c1c3839186a20d4c1c84387869e0e1c70c8e2106f638a21c3c34f07560e1c1c98f6887570d3c7b783811ef50e0e1a787c3185509de25283152071038e1c1834f06a20d4c07183db09ae131c266837b1b22364c24040e387060d3c13b83ab01c60f9c26c83cf06fa364213bc383069e09dc1f384d9079a0df46c943ab869e0d441a983ab07e60e4626784c909010e0e1a7835106a60e441f3838307e61344265827701c612021c1c4d7098e13346b98d711f990a1e143834f070511de41b8eca87070fac70a83831c2d0fae1c7837d1c3d0a1e1cb828687b7135426b84c7099a36b46d78fcc879f365426c8dbe879b3f546e043b589260fc41ee43b3869e0d4c39e43b189262fe21c8c3b109b2133c1c843b19ee2356c6ac83ab899613447e643a7888e10fc47443a387da23221cec693095e3f321c8cd711ae613247e64287869e0e741c58f66842b11dc60741cf839e395a107c28721e506862b98575043d065627791a8832701843a44175809e00ac0d0412f85e6161c24386a0820b0f3c08140b58ae616cc2ce4085891e1b5202ecb91195236f2028c1c31a1100d626b864c805b10bc3244015802a00b403785531b6a0144039803507ce433c801844b078100b602e80151b6a014401a80b50b8e358c68d802d0a2a0f34082907480bb017400a8db51b8a173401a401580a201cc01a83e7041e005405a8d57010a35fc1dd81931b0604bc62f83cf02e9064e00a8d57010a35fc01a83e700a201cc1dd820f016a0f340bac1cd14f5021602880151aae01cc01a83e7041e02d434b869502ee148c02e8d83079a16f46c385410a1622cc3e08d930cfa0ee2028c01500a236d401a83e7041e172c5668d8280a3014400a80351afe01742e38d8280bb00d41f3820f1599014601a83e7041e014402e8acd186901765718063007a0172028c0b500a202146b180d1192a035c7398c66810b171c01a405d875601f2028c0350b8e30c201ac01500ba01442be8195006a02146bf8193186102166da8c2507223b4a01ac19500ba014400a80b5010a355c6bf83470a2a148c10a9033006a32b46c586770eba05d44be8d9282eb14ac2a085430a8e361c6c78d110ae2174c0ba86e6810b36d40ca8d3b00ba06541d38db51e9a37246b180b505c60b6401a80851b9a346c10d804d041214e452b873107463d0a1d3cdb500e63dfc0e080851a35085600a8d2e832b01742e48050806b085401a4193807a018c1d3807c810b11cc23c85530f5a01bc7f9828b203a400c1d1843080a300540288d571b06064c6128ec503be04bc62f8033010a35fc05a8acd07961e643b0870b2336034c6454193825e317c01980851afe02d434b86930b86361c5668d65079634443cc81058c420faa042c527016a0f6c0428c25020a34441f886c4820b1a5c34981c1009a0fac37e85b90a721b2c6c34085876615ac6c9867f1a5d014605a86970d2a05dc1a78db500a2358c6e2812f0a4e319c7a3850b0066346c295854b1b92082404280dd186102160e0804d1ded014634b869300a20212070d0cf0b7502160bb808501c23d1c29390cf074e0ec2070c1c3039a037460c40859fd60d3c05a869708fa0b94239846b02ee021457585c3025e149c6378f470bae00cc6908b3d1bd61ecc0048de6810b1e6c2dc879d1fea0d3c05a869708fa0b94239846b02ee170c6ec812f0a4e31bc7a385d7006634846f590bb19b60dc46dc875b21a214f202ec6970d22083c1da80151aee36d428840359d1a32ca00ac015006a017404281051b3606546d38519016a04bc29381cd038630a46998d15007a452461c81931b5603846584519810a00546cf81050a2317246cd4195839a30a48248d32820b0054107852307b6148c0428035002a1a5c34a846b08f205dc0ca850b0a8e34540e08c29020a34ca0cac0111d26021400a82e305a211ac23c81f91a6640cc0ca40858d2e1a4c28886cb002a083c56680850b963712042c015041e2b34288803505c60b44349855f0a3202140fc857f007a340a2bfc5c70761157e34b82e305b21a4c2d885b70a9a086228cc0350a3614642af81cd019630622afc1c3006914660e18c548a23171400a820f159a172c6ec41958e0a1042070c2491829017600a820f0d2e1a440708d630a4601740708d63002a356c34b86930b7a1b2c6b540e1802a431202ec59d1acd00d600a8035041e1a5c348805d1c76359a02ec015006a172c6ad4035802a083c1a480b50d2e1a54348869302ee017401a80e10a2a06542918511079a29ec5488831105e2a4c83a850b0eba14ac2af85410a862a3c2de857f1bd61834373451180ba03c400a86b719663a34699419580ba03c42358479032a038428a805d006a00541078349016a1a5c34a86910d2605dc2888d9b079a2a44418882f152641d42bf850b0eba16f429585b91b921b9c84585491a36374430c8cf08a231724070c015041e1a5c34880e1076b38ec6cf40e180ba03c4659805d01e20054107846b08f210442e680b5076a038454c845714f90ed62258449213103860708a950d26184c54e40e18a521a5c348859d0d26371486c80e480bb00541078c2d00ba0f3c544405d985a144410a847908d6102400a820f016a1a44349805d01c2) (ReplayFast.packedGroup 6 0x1e72098c54f026241dc62241318ade338c6a990c7026237021f1d0cf1a4d0e9e06b8c7683f7152434a86931fbe193c20a8365071207f46ea41eb802a34140e381bb188a064c69341459ae6378c00a8d0505c611f4168846b18ee07ec1f181eb1e2d0196008832703aa08f47e380c7028a0b3c2f3802300ca36621d1c3251a1d026600880931f91023e0088099011d0e167058e11070a38321cec0110a4e46ba1c1c00d215d0d4e061817086a30ba4844434f8dc21e32008c3830021038e87e83ba8033030c196900680231c2c4538011046a1fda008c019069e0e7446d8353092e1a4c09f8fcd09620e9c00888e30746130c3628784802300641a7839d11b60d4c38580111006227c07188be869f1c2c1f9817081c71a4c09f839d092e3f3446d84b1088e0d4445d84c30e3a413a008c0190d261c2c00880e311b605c41a9813f0fd5006638588a700320d3c22488db0e1610e4225817106a2130c3c886fb11ce0c441f48a4b066a0ba417584b70ffd0fa621c835109861e4437d84d5108d0d461f3835107d1135617682e905d621f425bc7af01f6027c2818854869f1c2c00883f311b605c4329857101f620341a788b1111a230c17488e311a61214423905511d10d3e406870b07e605c446d86530032234418e857101f60fcc46d8011069e12443a88785096e41b443b44b791c623a42428de510f112467dc87cb1f5e1244883401980322032229c487024b0bb4010d09d097d006646b84a912fa006446d845508a6038c45f8cc51185006625480210032049438584b902e212dc09f849709aa3f3427e85b30cad13f638584fd069e141c36e86451b26338c20e8df092fb1c2c1f988db02e212dc2b884d501f6195a499c3111e2123c61968f8491d712bc35f48e987461302471c3f106a1234638588a6919b0c74202843f22b5224618f889091970a9481648c989460d8245bc31b149116f619285bc91670c842b648a9813e07ca451c10904ed123e2478f9691271b3439b4891854a3c22447c48720c51d3618d874c90eb3e542e18f8e906f1bd4350475b85c61d6a41acec9038237e21f4c8c907d222da29ec2f50a7920c60f38e52905f3c6c0e18ed6900f38744038e2690333b3c89a449f818633aa1a8c351093d201e1bf8e348fd7125c7e684b108b11f660878725007114b60f9852d1fad1f0e04f814a8f671b341d2475b802a07d237ec301222116f617d86cd0689127e24d85bc86a70d4c1c1c1610fd50d4e00c80210706048c1a9870b0dfa1b2424f86fc8e7b0ba4631449f89721e640b843838e7a1c2c195863307060884361849f101a20d43ad86568f330c1c003475b8042006409284b9046a22a421f810b1d7a3b040b8867b0c4d1b167dc86c51f5d195e32b88190ffe0bc43ec8acf0eb6201a1c1c73d0e161b241c1880d0caf238c3f5865705da0bc443a46578ca61d6c567865711451d6e1a880a109360f8c1ee857d07ce175239ec70b0042006439e86c90eb6008400c82a70a2204941c1c44d07051d6e09183530df91cf63ad82a70032008409183530e791d6e385802100321d6c195812306a61e3437e4353869e0d4c2588631086d1dbe21f8761890e42da3adc0210032088409285110e7b1c2c25c86fd19ca05c237ec653101a1cf47dd86fc8e7b229c44884cf11c51bf682d86fd061e223a385c1690fd51c1636883250c330bd430c46fda0b61014449429d864a18cc154829d05961b9e3688dde8dab0bb42508ace8c1b0c0c3064657861e195c46586cb887e042c70246c58216235a35bc6b7088e12fa35bc2ed21391ace187909c8b6703ec2d94677a0761e1a32bc487090a2342329c4a51019193622390b68c4310fc85b461985560d12306c09f1fad176e09d87170eaa0cd22ebd04f021633622e3d05f0f920afc3b745bd81420f722ddc0a10f5d16ce1a98497203515fe24d80a1029515d61748c0a89eb0c4427a457186a63a2a2a9c3070295150e197856c8a7b0a94747453985da302a28cc09f0f5d134617a84d08a2b0c041384511847a0cac65d450386a6181424a841089eb0ba46e58dce850708ec30b828289ab1a4409f849d1f99134611e82a504e1133e1768c62899b156477744cba10a1382264c31b2049131e18883e0892304043058432891f410c25d439d827e12441ce43f382d61faa1edc1c903763cba0c4c1e503123b6a1e7c32120f100e60f380388767197c1b94189a33a08da008c18906f20064008807c87633bcc3e3418987620622143c66d075906260c48287069e3d141c08f3e83130d3c143838b03120ec61a7828707560de427a84fd0ac619fc2ed43ab9ee60e2c1d083971ed50e462588480870f0df41c48e1a850f0de427e834f050e0e1c80083b31c590e1e1438391069e0de427e837d072a0ecc711428787220a1c28184f5069e0eac1c3837d08760ec41e788cd0b3a23c42c28e24870f0ec41bc8387050e0fda1e7c35312650eae27a84fd06f20f6c1a790011c5a158c28183530762102423284950b3a38bc1e783aa87b70e4428184f5069e0d4c1be83db0762102424a859d075638921edc4f509fa0de41a7839106fa0e54711856306a6102423283cf83fa10b21d9cff90bb50eae465858511d50e461bc84f509fa38641a78e150712159c70d438389620eca143c34f19720e0c14383ab06fa0e2c60f8390879b)) (q (ReplayFast.packedGroup 6 0xd60048037219e155417182d9043e03447bf80d5181a29f2016c05f005a00dc00480cb006a34ac02e8d2f0392144c0d190a680bb1a54239869308f219443e6805c8197433c016405f801200dc01690cf180100b601b8009005a017c69b83a11839017e235847900be102205ac2ed0ee2317202fc03700121a4c0288a8705be0b64012805f1506197c14d8a67062e177c34880b50dbe29c43488a8505da009423e84d90ee21a8c34e891b14f615f47ee40b58d262a1c3488a85006e009416886d71502121c05a812f0d36290c2be875a816b128c3df87c70f961d3c35c85c10981017e01b80090d26014434880250ca21b6c36c816d1235013e37d8c62806b0054674402d80120b6416f8025006e013c14c8051219600b402f8be101c200d2016c4730d2611e432f8cb70059017e3498a8705b20b7c14c8a6708e611e42188d8d14fd013e23584790cc2102a01bc037004a013c01280090d221a5405a805f219502d600a82d105be09bc338856a80bf19c46ba405b802a33a46a3824d194d016628f859e809f19f4707404d8a8e31c201bc0091a7500d62e18db9072a35aa004c0090bca0092015c7f50ff608943fc4029802a00a40278cfc8053079c0f28c6a801300ac00a800919f2366c6b1851d0052077c01a8c310726071c10b8175009a35fc8678d1a806b0b8c168801501ae07ca014c02b0012358c6cd802500b600ac0048025005200d400a8cf9038e30c40dd8d1b032632ca014c02b0012358c00a8cf90a3a00dc02c80250d2e1a54235869108f200d401485a507961bac3b386f3030e092420486750c1100a6235847922e1002602c8025002a173400081c91b46356c00a80010d2e1a4434980cb18520e6401481df0b46391c68e83cb03fe369c375875d1fea16e43ce828d001236ac334805e80530e6400a8001006e1a5c348869300521e5c1e587250e56409c05a859d0b7240a43ce81ff0a4a0a346d386790012365c340805e8197032c00a82e308fa0b44235869101b1032e065855e81b30f742724059805601642e485cb1b35017e6d585511a29016e1c780351b6501661af8d9e809f07a4628402b80560092025cbef0b562c8201cc533162900ae34886930cfe0d0c36d4025805637546a9802503d60054682846b08f206ec6938547009500960158dd51aa600e46c980251ae60dec1be8daf1dd63702012c02b1baa00e46c98d530d26009420a805f009e349c8698a871fd22a0a027c0111aa600e46c9802b1baa009402f86970d2a1a4c0278ded0a820164285805b1181017e33686831be2105c6e0405b882a1a5434986451fd222f202cc541002a341434b851f1ae61f646f1404f807220ac6c940258056375401c8d931aa629fc0128ded0a6e013c3b9911700b23934693405988e611e421a8437085e19bc2a8404f8a7e0d946938059086a338a012c01114fe00ac6ea80391b26354c00a8d050d2e1a5423984790a8220b485f850b1bde14346b9802519820d743b5853f1a4e10d40c9843701d21542015cb950072364c0158dc1071214c46a980151a0a1a54239869308f2013c693854d00b61f3414591490cc6193c6228def082a072c39c90d506ed016e00886970072364c0158dc1009e349c2a681790712155423984791be210b420b8655179e35bc342404f871200546828513037e016c0278df123564354875404f80b6005468281bf071214c42898549204619442ae81a50f3609e483881fa805700e46c983591aa600ac33785511a4e04c401c8d93204615245ca402b8072364c02f8c45071a0054682802b1be204c429885130aaa0d240b986910d260364693804f214e30840828279020633c47b18de30e62445c309860f204e13b45e985830f2d041601c8d93071a0054682802b0a62144c3498105028a185c087873920e606120a2cf630c262dda087c1df0aaa3084328838d002a341401585310a260d240b986910c2e184439c876b204e1e540c38583049236846f141058d221a4c5e9861516e9040e00a8d050d2e1a4468e81df073635ca06cc0391b2600441c680151a0a144c2aa8695009e429c61085c30b9237b41ab8de2809f0e3400a8d05009e00ac8a3405f8262354c17182d906e2017c06c8289054220a424f90b081b300e46c98d2702620054682869705c60b441bf85c31bda35cc0828daf01b231dc0f9814502063b6c1e58725032a043a1bfc03906b2364a1b8cdf10072364c239847919c610dc20e80391b2629fc1acc37f1ae504c600a81c91a0900e600a8d05007204c46ea81bf07c504c601c81eb1aa611ac23c8545009742fc2084039826237046b9803906b23114025839706e2338a1cbc397002a341401b86a6872f0054682851d0dfe0d767fa8dfa80970d646228039002a34146b981311b820d746ea90b319c6012c10b81e71bc604c46e08d530d061514785435d8b9a36ba1acc39706b23752082c0151a0a04141d340399ae600e46ea8399188a0d661ac8b94807300546828d730a3a00dc0988dc11aa615143418397188a0e4c6d7884b1bc600e4395902906ba0f4c06d8c76872f15140988dc108d611e4031874921821042098c1311be211cc16c82df08f210e46b983e919c610c420d85d11a4e0a8c13f8b71072a0e5c6ea8e9918890fa60988df107d23f4c6ea43e9802a34146b9852f0caa0e5483381a38346) (ReplayFast.packedGroup 6 0x51e47688810bc223ba082c3171c9e0982054c16b02de059c00f800f01fe1f843f287d708aa0ba40548c0b0fd902a624583f9081501862fb8cc280b702a43f0801f001e02a407f806100b604143f281471aa63f620a3c23b02f2005c00f817706120c8c190832502461f5c3ef87f3027a0424130868f1d123ab474e871f04960804163410580b601840bd817d1aa60b9c08287f3065e08b43ef410585d234c43eb82e9047605e4196833102ba1f7c3f98105000e1fc2082c68f0616133c6a78f251cfa08343a8405b803e003c05480ff00c205ec0be805b05ce04140a387f2820b0c940824147a16a1fb4226840f089a0fe41848017003e177c2fb865f0fe2102c232814708621f941918122828f0bc4241869f02671f2437d906c80b7016c3398cb2820b0cc4367817080c3003c00b801f028204fc05480ff00c2048c08281330ffa04246634133803e005c0a08061024605e40bb8d0719ce331c652827f049a352c6a2865f1aa10416030813f0fc5018616b814102f2005c00f817d00c102a60be81770bfe09ba033c84f107e17844284061853239d414d403f826240d201bc2df06420bd41a281d5018e00dc030814108f60b7423a813f059e179c1368271010205dc05480651ce232ac01f8769183605bc05180cd043201ac21b8a95152e247424289b10c4229a2030c06701460b7c19081d5020a3ecc0c68067018e010404081750b5201847e3816502660fb45bc8a1918da2f6a099c1d505be019c19082f51fb2031c01b80d7019a036c02e821900d6044675a8e95025a3832082c0670642075417a8863006e07c41398525019a038e10f810504310186033803706420bd41a2806101c607c462540e39a7a0186033832105be3f1411c8fc705ea3f6406381d5068a04447d9818d008202042d4817500c2038c36b86650cfa0594066805d043200fc035843317e62b246218a2d1b4a27e2030c1d502223ecc0c6806705be0c840638041010205d417a8fd9068a01840b786d901ae036c02e803f077d018603380cd0642075416f8fc700ce05bc10c8ceb00c201bc0b480db1306248c7a083848223019c051803700ce07c413985250642167406681a080cf0b7c7e383211f8a075417a81f30316019c13e80bd19d5019e17a81d50642218c03380c106e1019e84f80671165038e87e87c1116500de0ea82df05ea0c8401b8b8b059e0b9a01fc06900de086201bc32103aa00dc7d982f505be096c17380a9195609ac62b846d08f64024032818d007e031c0408147019a05bc06d82190a9a1eb420480e3089611342b481331836246a071c7ad0222038c22c411182820c8417a834508ae19f409982370dd2044201bc0db05be15f40028fc703e20c840a381d5006e13bc28f80cd0432060c63887ad077a0e5c48d839d87563c8c1f5839b870e385211bca67150a26bc540876f14fd060e0ea832105ea00dc2cc80cd0432147c277850d05be15f40028fc7068a07c40ef824903fe135c1998c710f5a0eec1cb82370e76409c0c18f07213200021cbcbfd1dc207346fc403786420b7c2be800503aa0bd4431803f018e02042b98037019a0f3a16fc2f505be00541378321068a1a44349816f0bfe1b621cad0b7125d0e4e4628152871f152c1fa901c871307742bd437f887e12fa1bec02d0d850dee31f863b0049029e183849d01f2029a1b8c1d506e10dde0ea900706e308647eb839d03e50d9e18781ef99b2054a0f6c1ed03de0b9a1b2c7110cda21821afc1e901150d763028ffa820713e4153823d09f613bc08143599d8a0f7a1abc3051c8a17d47fb8591004900b62a48ff70ae600b216cc069203d0b462b9854b0049015e2568056851b129478284bc802300443af428b8022217a144c0111c0509f60088c3a842f004451e41fb80223ba20f5c0111add06960088e388347004467b40b3802202ca0c9c0110bd9061e00887aa830b00446bc40c5802203120bac011103d02e600880b882e7004457e41458022314a098c0110f4902060088080821f00441b340a9802202a2082c011235d040e008870281d3004431b40e1802245a206cc01122c5032e008900a80bb004487a40518022425a01bc011211500d60089058805b004482540258022142a011c0110045002601280cb001200dc01680d1183a0e7c699402d81aa009602e8009006e00d4028802d0872009400a82e305a20b64348869305be199c339829b04de086406c8d09190a135c1038a6114be29745288a5314aa121c1788a8c81b30b8c16c821905be0a6c02886d701b2342434886931a9a321413e820714c2297c52e84870b86409206cc01505be0b4413786910d26298c5368a6f14d60bc42e4805e8197002401b803500a200b401280cb0d26002401b803500a22a1c3488a85005a10e416c82df090e128c25f87850f960364305829b14ce45842538a83089a29fa06cc693001200dc01a8051150e128c01684390d222a1424384bf0f0a1f2c06c82e305b2345c35a8dc314ad03663498009006e00d40288015150e1a44542802d0872009417182d1019a07cc521802905e615f402f80cb89ae2a0202fc487094620da01ac0370aaa002401a8f7f00be29f201ac037006a03742e190b8806b00d4065405f806e017c06e90cf1805032e34b86931945017e01b90cf0a7501760128e0f005900d601a851b0abd))) (q (q (ReplayFast.packedGroup 6 0x92e007824a849b003c126425b801e096a01fc00f007d0b4600782d086f7003c1bd402d801e00b21abc00f06ad040e007810280cb003c032408f801e023a04cc00f0131004600780108513003c14441fb801e07ea0d2c00f0349068e00781a28167003c0594193801e064a0c3c00f030d06160078184818b003c0624145801e0512098c00f0261043e007810e81d3003c07440e1801e038206cc00f01b1032e00780ca80bb003c02e4035801e00d2012c00f0049008e0078022870f07b40cb41b3865e0cac0d9400f906608c40074385865a05da0f5c1eb06fb125c0658cc286ef43248a286be84fb062c13e43619e621a94799429385260a3c17340ef848603ba1aec30720290d06006800b02510cf626983af1f590cee0a1805d059d0ce619381d5043206a43488305067201740a18d8886730c14348832703aa0b3c8188376866f12c431886c9065e1b0a0c9c2a7032507b600a81ec864712541ae4309828231a217cc38b070d0b8e1698aa280c3125403040578892015a16fc31f11950b76153851085ab1264837417385aa05ca16bc5231b010b262c987a283270c9c0c942c585d237d20a2c2a702890a6628f83a884bf005412f427f855236a20b9c2e302e509ae1f78a7c84b712c481e838906f50936258837b0d85092e258823985f60c9411bc6cd06fa224a112c6c9000d08866be8750841b0c943688220840b1b8c215420190ce0a7a0bdc487153505de3488e3e801f003c0bd817703d21f9a0f8c32f05cd07a618188a8801f003c4218235103905b60b6884683cf301c1059134806300c423b41bb8376072479b41e1847639a20e9c267055d060e2d58c4282f3121c365416d8ea23ee43e5808c82bb0bb442341579fe210f2072c4a520b502b62438c5c8153111c8b0408d980e349489a40858b0e1bba033c4a5088e016e24384be8057111c3b040298cde0eb200fc49d0aa50076252801785e62b3a007c00f063e007400b82c9055605740b4805a802f003c1908325011a14240078325063e13fc323815d06420c8c1848179002e007c091802b095600a441188390c2a042475782070412055a014c17902ee00a430a81091d5206ec7574029909e0894436401d801e0c8418f80ad001e0c84192808d09ee1424042869900ce18240078325063e13fc323802906420c8c0bb801d1076216c43688230302185478f401d89ee142434c860901521fd440e8839104e04f425582f3003902a60bc819f1e76089430a884e80cf02143468029001e0c841928323061202a40ae806710ae20fc3fc883b109a0bc411d813d0956121c34f87bf0f960a5410286b880cf003c190832501ca0214179815d015200a4007832100ce216c411886b047606043a0888e80cf08940ae800f06461fd4033882682bb003c190831f015b02b4420414785e6161c1f785d480cf003c1848066810b003c1918085064200aa042c085001e0c94190808d90e2089c42b40858052003c190808510760c7c190885d10b61a3c09e8109011a1c7c6a0408d863e0c8442e823b05de0c2439f82c5058d0216007831f010a02340ae801f063e005c19181230a120c9427f86470612051c441861502120cdc75d41478d1e04f411d8e491cba213a046c0850d1e04f4007831f0612023473788511a522212046ce6f113102160bc800f09561f3c184871f02aa02bc18486b90676060a014c00f06420c7c192832306120214014885111f2221440a889900ce21ba014c029001e0c8418f832506121a340a3813d094a02344448857113a21c417881d304760b1c38f905a811b051c046800f02da0c7c190885d0646005c00f812302120cdc75e416d8052051c252816d06c1060e10582091cf105f622290b682db051c007831f1aaa05760b487e2828f003c1918808811b0cec0074029805202a40078321063e0c941918309109a23cc407889510d6019c44040859cde00a2033c23b027a1a3c724871f04c100a62ef800f063e0c94191830900ce02140148857107e213c3fc8841109a18547cb8c650fa100a60338509001e0c9418f84ff0c8e0c84014822710d900a62ef82c91b6e0c8c192831f0642177c042802906720234072c22710e1023604680ad844e2172046c4a302ee18540568d49011902b6113885a811b185417786bb03c23b8a014c8f3101e225443580291101019e0078321063e0c941918067011a02b42be8325063e0c8c179817d030603942f0888909563e7c3e78fbd0d42121c3f0816d028d03960ae8882815b1424192831f09fe191c190832303ce0bcc0be81830b0e04f407280ad110623dc436823b09561d320f3c22710dd060e44b85e110e505f640985e10ff905762f088dc815b1784444861510e5023647c88f5110a205444c886f00530bbc09e84ab003b074c35d400f811a05a427b86910a0a167c23e800f003a1f7401480ad01b6303a046c84902ba060c0bd801702fa02341734183868205740c180d702ee07a4418415d830607c419e82f502ba2074100883e82bb05740bc817703ce20d20f8c17902f605f40bb82e722fe04fc3ed4183800a060c7ec41c39da2070c787418385f20bd4007801702ba0cf40c1820d01ba034406b807d06f207c40bc81770002398c7648e411cc23b62106c2f502ba060c100c33d05f205e40bb883503e306043ee4183846220fa0aec2f90fb5) (ReplayFast.packedGroup 6 0xe42308c44b219917ce79281c11c2504b609681cd1d8516967948000836b0bdc25885090d5e190c2a68c11036a17cc2da889100161692264c5ab099117ce2f985b48c1f07340e08f368c1307340e38f1a8a0b141475e45f5888a111c58b424d864a09322f9c1d917890a368b3842d020210e4146443789621af421b4247888e2f8a015cbf517ee00ac5c4400d801a091a2f6c25f03e5179e32182de87231a4c1c845e5934e039452945d988ca436a29bd1190a6d174e25886ae8ba3450449345c18b82253229bc5370b69171e4ed89cd228227622e0c94f0f0224fa2d9c1f90ade1672077c11901dd169627881988b33075417b90ad1fd911ee23d84008b070c840ea82f71fda15bc0d0859c8af721d42df85c91f21050e0a1872c8aef3ce40fb4571936e22dc4d3456f83f2149c0f945699e5a0704715451189ae144223cc1a902421bb2200c47908020b9a2afc487090a2c7a2aec717195d155625885910b2e05d41bd903c8aa7181c67d455187f210b403690cc8a9f0c4418589fe8a931264144453f830e096a29dc4b10d92335a1c2c1d5070914de0ec81f883e31a4c0ea81f08a6738340e08f208a63129477d452f82ea0202292c9e1141a1e04505451b8242046401145158a36144a123c24709f61d92289c23d054514462cc8593004909c6339868104e1143600a8c7e87eb020c8ac83c707e9142e5a28bc122822f0a1e9c32d07a50e061c08806859315dc16442818dc2189a0cfc19f05011426864914507450dae1b583b88a0f18543db8f968a0b04b474b435ba2a20d6c1ae4007860a001a281c1a91de113fe075821889fb17d408744f7821e4232276c24300450d5e36485f506ae39140c3862f211911561fe845489cb165c2c8802485230a442ec8d1889b7129451144d986220c2c5c744d78d2a40c215dc5d30c461dfc15d449f861e127a15dc2bb0e9513560eb81a289a70c3c18689d4897b400c1dd44b7a0b625aa094c0c71f8e04a2256c2f1159d127e18589f6882f105c34f448188fe2e3223ec4870cee019a235c891208a0b7a163c71f0e420b1c3a38e64867f0e9419f8258851f0a3c075c0eb08d511de37a878088d701ac0944463855600da22dc5bf202511560799004868f1c7c3e784e71a82182c080889080d3153c034411f8c86047c1a344498c86224221ec5ff19fd10c617d81fa883f125401a86a887ff17fc2684069a00640fc0348362848b091478943f58c6a18ac01243e983b6068a1b3c2a5006d0d561228186869b125435686a9059616542c78131007e1e840c3434b87fe2aa21a3c7bb07f212d41b184ad08610aee15d8476857b0c0c3e140e1896603840af41338266399a15dc2bb0fd100b635e802c85770d1c15e82bb11c210fc21c85f7092e405c46a434987e211a41ee434791be111c15d42bd857a10f2056c2ed090e171c05643238bc202d215ec4870d1a0d341a5813d094a118c3a8815d08910aee3f482bb08ee0af40b4868f090e107c525846a857b0af446a87e902d2238415d84770fd20c8c452834906ce0f9c1e5834706aa0fbc23e43678582130c3c886fb1bca21ea1a4c8c7090a0d22191c7e9060e0aec23b868f06461fa4183857f08ee0d9c24288c686cf0aec1a4847686470c8c2bf88a08647121420f846a85770aec23b42c181f60c8a15dc2bb090a231c24f83f90fd20aec24183e905820fd40b483070d22116c09f82d508aa12c424083c306f610f445283c5060e15fc06580f101420fe41b38101086210dc203806300d20d741eb80de895b10dc225815888eb166c7eb44558fd211543f483e90582127c15d83f502d222bc183845b061e02842bf87af01e2222c174906d0bb61d443ab80731f721d3c0aa84c3015e0f9c06f43f5890a116c47d88cf02d222b41fa8475040a226a23ac30b08ea41b419a888705d61cbc42944758ea23ee482d847485771fa40b488a50576129440581610fd1127e15e88d488fb231c67f88b487d31fa41f488e105830b0423bc3f511b10b06160843d82c2202a20fc34d069604f42528e4a87d31e6436488e48693128c15d42c1894a0b0205dc0bf0176008a160c13d06960d3434684870dca1e1c02d42bd86921fa215dc34d069612fc1608785057a0aec231434982c20d220abc48702ae1e021a4c3490216202a1aac40706aa1a947ba42c38b363a42160c34d0696008416082c31c950d2621e8349069a128420f87790f1212fc24384850fd20fa43be871b08ea04dc078847702c2201223bc3070afd11d60b088168473125411c43e987d21fa4224c169114910f61fa87ef07ea11241fa83e9087911ce33d86810d590ea615383a888d70584400445582c2206a224c161102110f60b488aa8837181412c43e989520fa4826904e85730ae466e44178bbe1a842be873488171d440ae43f582d61fa21f9c64321990fae25786cf09b5044e30b83150226108a1f4c34d0692042c20f43db85ea423a0e1c3db03850f8e2f9802487a703140af43bf888e2eba1cccd3d0c0a22e21c0c3991eee0e047c1439987320e347b641e79f721f2c0f343a9847a1452125c495049508de19282fb093208da1d3c34105410e8620d84171d650e7e0218d84872f030c10e438b8d9e23aa0f5ceb31d76105c75b400f801e07aa1bec00f06f90ce600783388677003c19d4237801e08da11cc00f0471)) (q (ReplayFast.packedGroup 6 0xaa0acc4a3145500ae09d8169005604ec0b2890a80fb244c3298728805700ac03e813a82a7129482d894080fb05a44a3402b890a129426087851f7200ac09d831902a6040403e820d20b6056445b8b8882b3114431c82a904021bc203ec13b00fa05a4095c447132d0486650891e822312c41f9407d827605a409d862f00fa121432f407d80fa129424284c10f0a3ee418c81530202190c448822702222acc2568ae0822310ac3218343036a0a7a03ec16902b1018e2238a26805700ac09d806302ca05a4480402b827600ac031820d00fa05a44a8407d8276018c0888169090a129426087851f7201f2088c485094a13043c287cb09ce182c7dc8d41020204ec3178063112205a4252894f095a24fa03ec2611281018e09d802b041a018c24281d9088a2f32031c13b0056018c03e8169041a059448a406380c604ec015820d02d2121401e807d890a22da031c13b0056018c0b2820d02d201f2031c02b027618e42428fcb02022244252862f041a22dc5fb84ad16b100f685b89728057121409d84b9007a05940ad802b087217d418d811103620fe42588737020204ac217402b805604ec192803d09621b0c30587370b52056c1bb84b902ca18bc242816900c6048447e83f70caa03442b4412189720c6429880af0241018e26187890dee1e2c37c80630ab2196c2e78585166900ae261878502b604ec0b2862f02d201f4015848500fa42dc4a0415b8276121401e842b0636130c3c38fbd0c5e14f40b4820902b3121445b899a82570564090c3f70ca900ae0f3802a80fb196448a403d8c5e121409d84b90db200f421c8f0300fa1424090810102ca0442090c4b1219a426c1fb83431eba14ca03ec3f90962190c2e9855100f904462238445142a09dc5b9407d850a10b201ec13b02d204ec0b281110c5e04ec09583430079018e3c28fb90bc900f625c86d907f20484284856b123e1694299803d054201f40318436824312e436c86bd09861e1c7de8325037208240ad83430241056e2588485036a219c14685c08243121414f815b05360404090811905963f2c2e088fd00ba07cc2998d9d03f106e619282a50bce3c242a68c10825712e41fb41118ab612e431786d90276174c284856b09861e1c7de848502220ac40958ca107ee03441058f50825724942e889a9216e298a088c55b097218bc36c813b064a12c4363863f0c76174c284856b05ea0fdc0dc812b08520d0c3228719001215ec2d180cd059e044416d82dd0516100c6694111859e07cc13481108b47037c038805c8af7168c2bd4663935e42dc53341918c0e03f40c8455b897218bc36c813b0ba615ac26187851f7217942ac83f706863d3a2acc55b0ab22c5a322c0d10c8a082e1058e7a8cbf42dc4b4465385e2240a2e0c22711fd082624285c0837312c42e986c71f12194c10481b91e4d0c6e2fa8bd103b30c6c38084450071063e137857d000a07b2028c05d09ca07e40fb81d900a2063c012428d86320a3232cc485116e2402317c3ed0c5e04ec2428169133622dc4a344cd8c161332329cf89041639fa322cf2b040e3a02317c24b027518b636684e50cb21aaa293cbe717ca2884252855e8a1b0bac1768ad8801b002c0064507862e141a1a4c49306910e661808398870f149c1c3426984d214321adc04106b513f636484fc87b70c7c1ed454f861e153a122c62d0489040e193810287270c3c1c9449189461242032c2fd00c918ae04f801e8b170c3418789d88b030c34188830f13b9157e24386b68a77111c18784528a6f111c010413b827618bc29b413b87da04ea06cc30101b21ab229bc13b08670fb45cf413b8c56105409d84330a6e14ec2af86450cbe129418784c10f0a1e1c3c88fb91f7a1bec82d906d0cc6404c52385350ca619446678af910b22bcc7338c5d057716042c582ba8ca704ec21985370a7618ac2af86450cbe198c18784a509821e4437d906d0ca624cc57c4653894a13043c886fb061e14644998b350ca62aba332c5851ccd198e2af84a509821e4437d815d166d197e2af89dd214a276a322c55f1202129426087910df605744a7453b8a6e10cc29d86450cbe121458c465f85820c3c25284c10f221bec8368af48c8b18ac728453b8a6e10cc09d862b13a227742428311094613043c886fb20da273416089008a6f2c24219c22d0865123e51c8645147510ce2198485173d10ce09d848e81df03bc04743bf890e2f6209dc3bf027608d452c43bf845a04ea16ec1d703b20f2209dc62b02763bfc1df8b07139e129426087851f72416c57d842b094a2c4425c86e3159e12b415b8af102a6040416e43bf82763bfc315865709821e147dc83bf0856281418c8153173e04045d884b90dc612b416e8b40877f04ec77f862b0cae197a09dcb090276089c55f413b973e12e431586630a760c1432b848509821e143c48fb90e2e25dc24e809f029603c4502831902a605541df8101027601cc0578305013e190c25886af0a6e037c2a5843307ed198e5cf862b0cae121432fc4c10f0a3ee45b1905b140910ce22584328caf129450246559d06081c796465385d618da323c1611f7d188e0b086228c8b0bb431bc447212518d61758dce8c5f08b458c462b82c21854311c22d128d18861758c628c2b05844bb448f916e2eca200c4470946123a0cdc19b0086010400f43918802) (ReplayFast.packedGroup 6 0x7e400f859103a612c4197813b007a0e441bd814308f60f2481e8013024610dc308828483a7027c00f86e10502074c2038f5889bb08d454740e795ae0bac28940a9802e13ec0ac81b1005612e405484dd01ce13b2296c30b061e27ca289ca1d16fa1294215c30f108902a625183110856121c176855f015221145be442b97c62dfc2718a1e82b313ec12380170056056418d84ec82b313ec12381b1002e12e4371842b09ba128c18885130a1a0564293cbd70abe2f620acc017036213ec25c86e30856056426e4513849600aa285c08d0ea1056618884a302b218dc3598a1c8a133bfc85b8b6081ff1a4419381d5060a01940a180fe89f706c400b8b9e89db08cc56844e79f7a04ba26ecba914420c3c29344cd8da61bf2201c06706533fc40974247802e26220d8c017036102a650e80a913e5056626084c3090e091a00bc329002e05641198161126901462a68cbf022e04740284329802e0a360b0820b82ca25da0acc02b002e0cb40618329197e04740ac4051860a3f8c028415983aa33aa0aac78f1331039e3718e870b5a123c0b84063954e2694527401d864e423a00bc20b090a00ac0aa8017051a00740ac83ed0986018c522833713ea16b4247830b08050076146801702aa082c242802b0f0e3ef400e80e7066e1994514448f8606027c7eb81b90b39039e3c886fb01cd114611989ba83cf08d44da40e78a9e41b466789e4803b1e4437d87871f7a1e143e5828d002e0554105802b003a079c073843105821cf463182eb137510c611989bc81cf0c1c24e832f09621a4c09f81d5013e3f5c01e81f10276164421781b9072211ec00f86a506f60f24073903d002602f427d900f043231c423484371bb6037a0dcc30303aa027c2b7401d87da153c0dc906d003906e616081b8885f07540f441b98a9e121424786650371079e4fa84cf1451007600e89ec802f0554105802b002e079c667823305ba270a201ca2913861634667813313c9079e20183ed0b4e42547d840178806005c0f34403851a1e1c7de84850cca0554105802b08060c6c214c2331385100e125840184662722125c327027e0c0c0ea809f03d23f5c145824b03d90a3600b8155140903e607c80f303b302f4060802282ab12942d3815503b208d425287851f72416c53441d9894a1e147dc905b002e2d8c0aac4a50b4e076418784a5041600ac3c287911f721bec7d7815520da0404057828b051a18e410083f2851b00ac10584a503b20c3c3c28fb902aa02bc1458faf02020c9c09f801709720a343488307080208f431282e701b21b8432185d30426144a200c02b04161e140ec84a5061e3ee40aa80af05161e4437d906d07e708cc11a8a3e851b129418787851f720554057828b0f0e3ef424284b90dc610ac046828c83b3082c0ec801707e5036624e911b032a03621f9c02b06360dda1d8cac5046229e21bbcabf046229d218dc327027e075419c81770497029405e80c109d90766105801703b21294667824a85bb0c0c0ea809f0a590a6e8558fd684972ec42568b4083b3082c00b802b09721b8c21581d90f0a1e1c7de824b005630dc5d8812f157d0a3614685370abe0bac577428d980a1e3c576428b864e04fc18181d5013e183426b856f01c5092e193813f1786142c3c78ac503aa03be26e826903d1023619384971f721f2c6f9808d059a076c0d480cb01de052a105c0171ca108061538e6a82b305642d341e78cae169a032c2a700c904ee19784b1229e1b0c31d85af0d220754182803d09ca380201ec305065e0754063803d08da0014167857d01363ecc30d8081031a17c40c3403d865e07542aa8e9b1f66026c0c6852e802f05a401e80170056082c10682010642079c16d8e6f094a169c3c28fb90276416c4b8420b9cde244a100ce6f134500f601e890a837312144fe81b9146d00f600b848505160804105829f05ba111c125803c84170a341054201894a1214015829b053e0b74223803d097e1ee410042dd890a25bc150c3ed11450a7e4b8864d133d0a6e4cc828da0d2266a145c4a5002e00ac19081e703b207543c28fb920b6082c4b487cb1f7202346be81ab03ba0d0c218420b927608c44934209818e20842be8597000a2094431805d0182038a100c32109621b3444986c30b5e182c31d862c83b312942d3401d93be3e5c4f44017803a00ac1068017122a128c1f68acf134a194c23188fe802f0834252820103b23ee482d8209055235f400b893c8413005c4974201894a083419081d508c6079c256896083cf12946f981d98f0a169a09dc2a9187d007601581d9003a111c0f3820111fe0fb409d4201888e1a4c190848500ce42dc3c38fbd0f1e4504497892d0b0a10ac2e9823d054a0bd40028d0083cf242c0f387890dee111c2588321090a42dc1008037054a0d0c48c84cd0d8508060f387871f7a45044ac401d8402244400e893884031a4c24281d51f622f5c26087851f7224442c284ad20b600144ae83db12dd076625c86990db200ac2428997088e07643c287871f7a08043c7820911fd08067de91410402245448191610a7a2412104c447090a019c85b87850f0e3ef43c79141127a24bc49682a51af908060ea83211be600f41b3896083cf111c0ecc3ed098506e61f68400836b39bc7df413b876204ba015c02b027606c60b4898882b705a44c8402b87da)))) (q (q (q (ReplayFast.packedGroup 6 0x75417b8693045e0ce436685bd015e030406480d101aa054410783ed0ad223f2117c485087e128425f87871f7a1e147dc81d505ee0cac03e8151015e08642c181a900ba0cec12181f0824b0054009812502d22eac181822f02c21214137822504d109be4f0802b15e109a624284a1087e12fc3c38fbd048e00ac2568b10848f3784506422f813e058424284a1087e12fc3c48717045e007c07881b1140908be250843f097e1e1c7de852500562bc41238b0e824b004c092413b92aa37844bd41258416264c48584850056251a06cc2f70dcd01862c0906c802b036400a8061090a004c09d8125045e128421f84bf0f0a1e447dc86fb209e05844e5862113fd08be57482eb09b22e3c19a87511f7211fc0b08a32845310fc01041258a3204940b0854e824b12145f784a1087e1b2c01082e9024904ee0098061002a036409d848517de128421f84bf0f0a3ee4827816103cf08cc4e5413b890a2fbc250843f097e1e147dc904f02c2092c4ee8229136d04960b089ec81b3018400a8235125100560308125002a09a409d80d90466121421f84c70c3a01940b089bc81b301840928485087e13843c886fb0c6a09a411e8061002a049409d82ff027e121421f84e10f221bec0328311066612e411781e7093a09bc193862501b109be0b089b883cf0cd417681e6845f121426441e782c2272209dc485087e13843c886fb098e187409d8635125d04ee119823d090a10fc263860b00ca079c09d8691060208bc2fc82a71aba23fc495841307d21d8a117c485087e131c30989388277121421f84e10f221bec7868dce824b005403084a30026049409d82850c6a128c55c85a70f0a05847dc905b138904ee25182850c6a24da092c06100260a041348061002604942238233045d049611e82ff04de04ec193813f0c4a0ccc25c8125093a036606c86e10bf20a9c6b0422f85c22b92092c48509c21e1c7de81250f1e08bc55041258622128c0928ae6850308cc49b413b84662aaa00ac26900c2004c00a813a848b08d40b089aa827704ec242843f098e187418890250b5201940f3823514a6075447889aa83cf1214172413b8a32128c24283ed0b4e404c45b87850b5225247dc801901ff12dc4864015802a1a441348061090a004c0f3806501fe04fc7e38161090a08d41f6857081ff12140f3843f09c21e143e5823d05fa0ccc11a88c9027617e415382451aba03fc48b41e78a32079a137c4a311920a043e941e7846a248200ac26900c2004c00a831109461214150843f00ca131c812861d0b52079c1f688b713fa006458241e785da2b3a00ac269047a018417e848500260a8421f8065098e182c30982bb013e09bc16082a7184e31f42bb82fd002a079c3b184d508250aee242843f09c21e4437d8311204a16a403282bb05cb10fc26442a18542128c14242c182c228da15dc311066a0bb44a7801912250a8628c8311066a0bb44ce426980c2004c13482a10576121421f8065058211440b082e505d624b2172c48509950b06242843f098e1874032895902c2277c1f688b70636273215dcb510543128c6f282858eae0a063a785a684d30184242801304d210fc27087910df637940328281050a05844f54285890a09ba140c485087e13843c886fb1bca257c242843f04df0c44850426987da0c442518485148e130480985350f0e1e447de86fb1bca21fc5ae82ed0abe133c35082bb0d3d091e0ab8b10848b17e41d44201821604e20e9c61d0ef5065644882df070601ac8518d0a828b06ac4594061828a05840a2819502d2004c8af8a0f17721214030843f216e2db41f684bb0f0a3ee40a880af05160ec20d8c43f1b8d06560a28013032a06c40b084a3090a0fb40e9843f00ca12ec4f78c870f09074e50388a316c906c60ca81450026058424281b100ca28120d8c3ed0946121450385a7116e1e145858c37158208c453b419582d205160a2899a82b300dc1a1878c828b004c4bb8165028a1214032890a828b0594242890d07da22dc4a483e5126e08c4490412999e604a209dc4b9069d03de24282a112d5023e5d8878f157d021603c80de80cb0c743654061941e2c4c0158bb8807b39bc0b8402b86321b2a00bc14505ca0192009c013048e00ac00b8a4507f2125c22681850811005e01e802b048e058400984fb002e01840428adb05d606c2042c017048e13ec009803d010a333c0544085802e091c27d802b02c200f4009815900c30184042408d87de130a030c307093a1a44193813f07f211342fb806120a60914079819522e216840b9857301f2088c0d4829306fa023c1fa408582c204ec0468be7010a2b6a046c161143203dc046850b1bc906c609d8a211702064e252884482770c441878a2081ef18e4193813f05fe0a9c081823d192e080423c8625004a04640c98cd301ee008c13781db04d102360b08b4f13c60234205403d8056091c0b08013007a0cdc52285ad091d00f6015824709f6005c09d831b007a0ba400b82470026333c5a4403d8a5a0cd43a88fb9007a05665bc8d31143104ee0ea809f060607e42be824b0a5a1bbc091c235152102a617582e91561004e123816109f6091c0d88017005612e40ac80a909ba111c009812305d60ba41608ab0824714b419a87511f722864252905b16f100f65c0847f1441004e183849d0d2204fc0ea809f0372) (ReplayFast.packedGroup 6 0x3dc250843f097e1e143c38fb91f7a413c116820b03e2123c2178fd70b5a44042be8143018202f4733827d13d61cf44fe420b8cca276a07bc09f0606121426d85a70f0a1e1c7dc8fbd01ee090c2478fd70b5a15f4733820b02871a4c1958633051603040a142438cca2cb207bc1ff01ed08be250837e8417120451841ed8082058400684850026005402081ed045e128421f84bf0f0a090c119820a848b08cc4dc424380260054006804103da08bc24284a1087e12fc3c28fb9209e1e4437d8743144e090c0e3824484870034020831b090a128421f84bf0f0a3ee4827822d13a508be117823315b908be26d8307027e027c2d3801f0f0a1e447dc86fb01ee0c6c0f8849f171641b44f3847f167507b6020800d002607b40b08485045e128421f84bf0f0a1e1c7dc8fbd209e1e3c514422f85d6121426d8beb0a6e07ce1878a2283db07b4020800d002641940b0848503e6128425f878504173ee482789c283e72b9c57289c509b614ea0f6c04102c207b40068485087e128425f87851f72413c3c38fbd00820ccc00a801309721b8c11681f30496123c2d685012119050e81e846503aa0c0c04f842f017a052c0218143004507ce28c85c683db010400680150026058426d8303027e0ccc34984b90dc608b40f681d5091e07c42d68543052242320f6cb2d09a6157c5954041808200340dbc2331269067e66981308083067c0a08013002a00340db822d060a251c0ea81f10082030c062c33109fe0d8a020c141060a07c40ea84b50662135c1218c4d09ca3f5c0fa804107a6031417141c786160ae46314129866205043498128836f003400989930daa26620d7c7910df625c439e895e833f00341998e5081ef08b4590408f890a199203ec1b70b6a153416f400d81ee1854242801301ee0054047807d033e339476e81af094212fc3c487170f0e1dd43c287771f7200340e383ed03da16240f989ef14160434580861701e2108400f846107a907ce00a8ce5090a004c76e84a1097e1e147dc875916c507b64df87591569071e03e808f033e070611e80fb07321eba0d7c01301ee2eaa0cfc0f71ca1023e07b800d0026023c5d540f782ca005403e800d033e03fc0b480f682ab1b4430c40f7890a10fc25084bf0f0e3ef407b8485087e128425f87871f7a055424286cb056e1284567893a833f01f4006801501fe004c0b484db0b4e1e1c7de89370f1e267203ec00d00fa05a41bb4159860e08920a9c01f02a303c40d8413980562c22047c485094210fc25f87871f7a023a096c169175501f610584b902e2003400a801300fa264c242843f025a264c2508485087e12fc17d86cd0272251c2de87851f72054447f823111f905460a880af045e1ef209dc1c71e2904e6242802b121501f600989930942121403e86cb056e2b3c4cc412d8cbe242a07bc8ff0f1e244a006c00d0a3203da092c313033d03de092800d01ee25da094c1d5018604a41b140f782d2059407b8013024e04ec0ac803708c6121421f84a1097e1e2438b84b902a6043485b8137027223f41f683431d7e3b0409683af07ed054e242843f094212fc3c38fbd120a1b2c15b9103053d04ee0098127090a03dc21f84a1097e1e2438b8015064a054c482810d027604e463c88fd03823ac209dc0f7090a10fc25084bf02a624140868013024e1e2438b83ed068623f409c8eb71d6a073419e8eb881ef059400980f681ff1b343c640f781ee2432006c125002a004c00680ff17561214250843f097e1e2438b87871f7a027c0b08b63021a42dc4f082471f86007a07fc485175603fc250843f03aa0cbc25f87871f7a258c85b89070282030c1b18219027601ac3d8817681ff12145d584a1087e12fc3c38fbd027603fc003c6c9000d03fe24284a1087e12fc4b187850e8603fc578822b14c903fe08680ff0c2e25e207fc7930626250a006c125035e05a407f8485094210fc25f87851f72075417b80150026059409381ed0d9a09a41f68905021a338475f81f101b603547f681f3079e0034855426982a202bc880822f8b5a16bc0fd41ed82ca1214250843f00fa1b2c85b82b7159e25c207fc01302ca136c0b485a70f0a3ee407f41af82d2049400a81af0b7a39bc15841af802606940a9816500fb121421f84a1097e1e1c7de807c82a7121421f84a1097e1e147dc802b02a506960b489928317136c2d34125802a1a4c25c8125047a062c1b38fc7061204fc0b8418b824a14641178125002609a417e80150d2609b40d287630316075c11e8605017609d20d2c01504da121421f84a1097e1e2438b82fd0656004c3028d3d0b2e16440d28e6d004a07b4873902d1e1206bc85141ed8c0a08f417e81ed04ea03c40d889cf045626b20f6c2631a7a0e6416781ec84db08f417e832b0d2612e413781410ec6062c61781d7047a02ec13682a719261b8c41e426f890a09ba05dc0fd01ea068c05d836283171a4c17e876303ae0cac11e8141185e06340c5813103461eec28a836284df250c015890684d32c2c1158a76845f05a4092822f054a00542de816504d2240411588fc84d3121425086cb00560adc567894e845f05a4009894904562482092c12505ba0494009822f1756121421f84a1097e1e1c3c28fb904d202bc0618151120d09a67de8339027508be09280131326059400a8485087e128425f87851f72)) (q (ReplayFast.packedGroup 6 0x7540b888f101860cb410c819d00a20b140868be8848f06640c081e9055e091c370896d02e2074c0ea88f101860cb47f18fdf04323d9402885e2848f06040cc81e912da2d4c0c0832f03a607540b880c306c60864080819d058907a60e98353067106660c081d3013e007c0ea81e9008606e40cc418183022eb2121c09907bd088e12183410c0a34f416a82470f760acc0cb829715aa088a123c61f2042061a121c4b506021a443b1801183ba004211cc4570691088613087230fa6138c89d8b2e83a7074c56f403f84420d342c785950bde061c01f4217819a035410b84990c0a03f4563401183da126481b85490c0616bc008422189d20d3420f86010b5e00fa0f6c4b50b1e16540f68011075a061c3528e6c8417082c2c785950a7e0dec2f8834a8417126481b84e90a92180c2d7825a83eb180467d41319cda061a016c499005a0e2409840b3865e1b2462d81f501660b2c105818707120092105c6c90bd2411a0fac4f90b5e13da0f6c58f0b2a04c20e9c231152d071e89782a283370c1c24e911f0335070616981af85b6064e12080e2831b088419a418b8d4a332a0bac6c90315020618281d503ea3f5c1978693018e063404085af0b5a05d4236828883170cbc1ab8465229e1b0c2d684fc830308d41168a5c81cf039c1b741799f9e09520bbc4ff02ed056e12e8d6c803b0ad400e82b281cf0b6407341439ffe0eac1cd40e78a96433c10e40a9878215141dc404f827e0c0c0f8403d8c620e2a010c041007a050c105826f0152001c009815b087e1284672816104da05e40c087af013e039c30b802108ba062c21089c10efa0bac0274021861642dc01082eb1381060621f8a0305022e920bccb6113e6302c2eb82eb01e218ac55b415b96f62e840b0830b1436129442282eb0f5e027c5694143807a02a400380130286056c17f81610302128421f81c10a5a05e42298a1f216e21142eb84830a1a03c43e1417996fe05e44f9418197be2dec5d08a1b093e0bb40c9415b83da3efc0a180070302263c11787910df6001c26789748287050c01e87050081050e05480070026050c0d781c703a60584086843f02b611742438f0103162f8a0e9cb7f090e05840ad41c797be2dec5ee8487088e42dc12341af82d2050e003801302862f540c08fbf045e1e4437d87850e8626340e389748303001c054896682b708bc3c28fb9087e1284134815b03820bb42968536828705947df8013000e02a40c08b7b17ba111c85b8142807b02a40208007002606bc01e816103a61b240b283ad0c16262c4ab896712ea043439e916b1fa1074e0d78041007a058425a80a9000e004c11c8bd512ae259c11d897506161cf43a8827d131900f60d780a90082001c0098127007a0c1c24e816904861b240e9843f04da3b042398ebc8487001c054801303a610fc13682431672278c5a682818316117485b4243848614b42ba906d13e628743a8823b04fb1d0c66e424394062d841418ba483a72dec50d8b4b1742042425282e9072500f60548013000e12e401e898b1212255c4b38283131906be12181611f7e090c054800703a608bc3c886fb02ca25d40d784cf12cd09b6086810b13e507062848a02830310fc48490b712cd054e2438e66815302a40b0820a815302a410581c104de02a4105813f00821a4c003801302a6286c5018a1f1e0208bc3c38fbd025e08b44e08fc713a1054e054820b05c2129413780070026054c21f8b9f061e413c293915a82a72f7c5d0853b17b902a60038a190026001c105824304de2f54085843f0942054c0c0831b0152130a0a9c013000e082c121826f17aa042c21f84a104da1c847dc87170f0a130c0a980a9886602a41c94153813e054a136d04f1f4a10120c0c013000e082c121826f17aa1e147dc904f167e1e2438b81b101e2007c04f80db06b62af42198001030229ca121c20b000e004c0b48bd504fa004c003820b17aa05a411787850f0e3ee47de8269025e090c50189c1045a0b744e84243845e1e1c7de87851f72082c003904f04860b74136427d890e3c0477f8575169d09be0b4820a847308e4020426d825e2af2134ca1f209e2e9a121d04f00562c1a0adcba5209e28720a1c16514350106003804102862ea411a8a928287001c0ad80418082001c0098bd50246001c5bc4123887e128c18b861d028611741f0404182460104105824302c2001c5cf81c1000e2d2400385751431091e0b08a1a8487004c02080071742082c091822d16360c6c1198ad28417001c4c441ed800e004c5ea41b5892a023e3028d60808305940b4800703a601040da808e824707b432381ed02c2004c00381ed041608bc3c3843f048e090c0918ba684873ef41218974848f05940f6420b82c2262a0f6c007077e001c0f6820b087e01941178a1f0f0e3ef40b48a0304870c4473385bf2049082e003801304162e8411a8a8a841705a40f6cfbf000e01040e9c0070026262a0c5c3150c2e108a0a1c4a7021a074a092c44708ed03de0ed8022811f26346628908808326440328908802b0bdc6ef400d84760492003c04102c2004c00a800d008207b4003848501ee08bc3c287871f723ef48278159011e100207bc48503161e1c7de866502b208cc57340078082058402081ed001a00540098143000e03da0a1c7570e9e062c25085a681ef027c181813f090a) (ReplayFast.packedGroup 6 0x3d6121902f0352035c038404588e20acc02282db00b3087c7f08fe5181d01160228ccb0bb1011602c85d88037006c010403b9aba06441f1401b81d6004400484150492023c196801900aa006c1668219043e01ac2a68ceb1c86045404c826101be068c12a835900760164139401b8492023c0048415002203ac00c8055065a0504058801b047a046c08a86250486026402c85fd008a037c330827480ab12e41f8845900a9006e124808f00121054008816500320acc1a0801b1ffa008c63d806b0be6247a075c78d0023004401040c5830e0fec07a401d85b608f406240118492023c0618249011e12e40b286e1096a1b8c1808053001210540a080eb0566004400e40eb89721b841b186e309320c0419686051a7a0b5420d8d6103da03ac16d8241030e086a07accef0bba061a004c165001100060008f711cb23e4c0e481888163030c1969139072e01b610c8fe31fc2152c0b9405581860cb40a681ff07e2039c7da805509e213e40d0856304110066061832d0282075417e80190146218c1b8405983423472004c16100da00244c9404584c241841ef83c31a3a167c565851f01fa03d41dd81a318f5004e1f884710bb20f7406b81a100b20eea004c249011e030c19681410966004c65f811d022e026413080e1034a092404780130132022c1308427008a0022045c1d505fa4652004c099011600243d48493048603f41e18d1d1ff5022e02e83df193a0eea022c439002612e437183e701ba0fc426180090f121ea424980fd0dee0f5c7fd80450bbe09942b58381130a19742e48f5e80ab0f2c1f88fb51d0a3e0402a80db01ba396c718807f004e02c4387870901160d7c0f28fa10bfa3c52036c02109720d3c14683010492023c061832d189e0d8c094822280d301b4034428d8492023c25c801304160d3a130c1db1fb506961fc8d3881f713cc277864e811f06941308067048e03ec18c802b080a1c8c3e984870042023c12d870502d223244d140fb84c2091c03381a5011e03ec146802104b610fc20a83ff05c211ac144860b1a2e2452146c2f50dcd03ee0108261048e019c0d2808f04b603ec0f78487045e1e1c7de843f099204bc4e5872f122907be4fe8123147503ee382808f804210fc17a808f0056121c07d82a503de439c30285bb133103ee047802b090e0084113878d0d9a0a3420d80fa851b0c6420287230fa623244b9826d1341089e0b4897104da267a047c02109720a84113808f08360a32047c2270542008425c808f051b1b6429e408f854a08f4249808e844f0a8421f84150972049c32482b1044e1b641468487099227fc08686171d8d089e010841b01f6089a158c9fb024628e2113c22702462412113c227139503ee60b80fb05ea1e3430282d50686065c13942a18542121c1178787004203fc7de82b100421cbc48542b18b760a0a150c0ff14510a3611589b4845314640b8422187de2e720f7c0f10632128408581ee834b098411081a4800f0f2c003422184c20a34033816904420a841588013088a08a409542b1890e129425f87850cbe0c7c11e82a5187e266a150c169053e266420d8012853f089c49a4221802605a425882a101460b3c14f8221090e0c6470281010892197a110c43907f2124c16483f90962154c1bd822107450a8649a829f041a04ac24384a5065212fa14fc013096208dc4cc42918b5628aa146c261048e05a44854289890e244a142c48713390a0e47f812f12250a061f78a1084fb08b411389be82a317142e5881880fb121c09783ef210d019e57a824700ce0984137825b0e0a274c0b4807d087e25240b4826f088a054203ecb27090e129425f807d0f0a0aac18f823d187e25420a8c43d128901f6480894f0ec22502033c24704c22c9425c89d300ce054436c853d02d201f20a8c26f083605a403e823d054a06d203ec94109c62542033c26f13a6111c0b486930502121c85b827d01460b3c57f806700fa2522033c0670f121c5c3c38fbd090e1b2c15b869f0bbe0544268428181fe2c9a13ec403125509c61f381c484db042c223828084d3456c072407d80fa174a130c247004216ec728425d846624aa12dc499099901a603483750f75095606e83de80fb01f42bc83da848f188c1464229887a25fa110c5b50a9610b205fc0bf1ad108267ce85c91f4103b638c80f501da44fa103c487045d080e1178992811b111404641e9822a1c620f1c1d71fb5074e2ff83fd01ea09c489f41cb890e257a0e2cfbd082d06fe0788516829f128418582ed090e08a209ec13d02120b1c0a7820704061d120dec4b1089a291431885af0aa2003a0ccc23b05de1d4c0cc873f2245066634687510ea60a547de81e2831f115c0bad06107860f7c68e834882b7056c6ff8f19038a3b520adc15b037e072c703415b9e6a06f4719407b860605c202ec07b00f2008a028c1d3060a1a4402881750282063c0ea88f101860cb41c2886306e20864063809b00ba153403584e507a6056c2329036831f05d40b2818082eb01440e983050d2205d40c781d5006e0c84104418f80a21e340ba818f0da61b340f4819913ad07a60f48221166608ac55241e9960608ac5354199845626ca0c7c1d300a208f40ba82a5063e0c14302818f1a7905d60b880510a32074a028c05102d22652028cbad0332256c0cc81d30302091c0ba81e912da))) (q (q (ReplayFast.packedGroup 6 0xd143c6849300361ac425885ad0d8609343038553082210941318381022e299c4d7900d216d006e124808f0032004425c80030b7605c42b5832105ea0d143c6801b01820354064811d0ad609ac7c985c30b923e6c7f38f9880370924047801907f2004425c80030b7605c4022832105ea0d14249801b0ad6124c1f380df013a09ac08b81970a520f4200dc3f90ad61e340018249011e006c3d680290016007408b81970a52098c7fd40298f5a15ac3b284ef003a045c5268fc0803b15ac1c0891a8037130c3c287cb043a03dc2d49057136244d403140198492023c00884b9000616ec0b8804506420bd41a2807907e200a4093871900ba006421c80a907821594290851f0e6900660018249011e004425c85bb02e2011419082f5068a00a409387190f1a01e402e80530132011c04e83f106f20f2c00c8dbf1c623dd400e801b09d50066124808f002212e400185bb02e20c8417a8345005201e402281270e3201741f8804d00320eec89c80f7123d01360018249011e004425c85bb02e2011419082f5068a00a43c6804d090e0a141138288809b414425f865f009a1e1a029c3f120c20f7c06f83c30b3e147c06084ef0979011619382f5054a0d1201dc66b011100be1f88084802316ec25c8053000609240478171002200ec0228343047a0c8417a80791ffa015435e863d0c82344c04c802f0046064405c40458972000c2dd8171002208f41a181b50db100ee11e834306420bd403c80590ba6112402285ad0076146a008c4b9000616ec0b883430492023c19082f500f201ac21c80111f6a049c02c83f10e3203fc02e817507720f0406691390432087416d8fef018900461a1832105ea0fe402c8553002101e60ed80bd078a024c0414071818206ba035c00300d6092404784b90b7605c417a83210686016403680ff00e2197c22e8487050a25c4089899e80e30a2402687b480db128426d406b8492023c25c80030b7605c417a83210686016410580110c0e33fc03584c300da129425f83ef201901b614084c280d7000c3c287871f720134035848701ca25c2035c39500d3129485b897100fa2592026cfbd05050046022804d1f6e004202cc0530db206d469e857d000a0b5416d81af017a030410b4055847a0bd40ca404d865e1af431d8128808b16bc31f83a2806308f419082f505be22440d581a9023202e404c802e805333fc1338d22803b452c026401999060d94775851f0bb21b0a009cdf7039a3ae2008c187074500260dd882e80070084124808f00320084004801d0022000c33f82868007092404780c300220d8c00480e100d200740098029065a0a9c2ff80ed18f633d40b284b90006324c1098161081e098c0188981123e10fc6fe40319ffe050c1d582f9079900a61f883b680271a040144011801200741538249011e0384061832d0022004c018811b0d06151c21a856702be11bc2a940318492023c004801d054e0cb407080c30022004c2ff8031000601141d38ea502be087406b80dd1fc201b2022c249011e002400e82a7065a03840618011002612e40b280030dbe17fc0188141008a0f9c026811707de0152026c49304ae098c1c3821508210116124808f00120074153832d01c2030c00880130972059400186df008a036c7be8e2b1f260e340e68054808b00740048249011e0a9c19680e1018612e40b280030dbe17fc01881610282011408b891e808b095c13183871a6900c624980fd068234b4208401388ae0fc41db83b9009a046a001c009003a0a9c124808f01c2058424983cb018617fc328832d029a05040ff86990d220c043c68d3d044a0b542c78473031619a433f8011035e1e0c0098fb705ce0e1c0128c89035a03c4022807101ba01e406b8003006201641f78055087e070a02cc3ef178d00c62d28055124210ec73f8f871f16073c72b807f0a1e00c2022c10118f60ef402283d9073a0154067815b09be1e9c38680b680ab04ec53f4045877a037c1f38045098610fc2228980808b1e2438b8135026e0eac21f8980803b0924047800901c2058406185ff065a12e40588059008a0d8c124808f19ea0b3405d8ffd003a31ec0358120808b0cb42ff80c30162016402280e10926059436f805480b3030c11e81e91a3e03d4011405580aa23c416d82cd00b1015602a80fa808b0cb42ff80c301620c043c68d3d05aa0112058c49301fa0644058818908220fec07140e1889a069407040fb8aae1a1a02cca5b00b203ec509418b847e074a0c4c0fd19da34d209dca6702462a1a094c17310d1047608b80f70422097a08dc0c3065a0e5c10c854103ba16c208bc609192103de3078c8c81c3030c1968cbf023a045c07080f581320982075c5051c2502ee16d82cd00b102c616d82cd1ab901b67f28c3280b33fbc52d40558a823b347bc85570b621a241d784c4808b065c0c58ad503250076675801305b6357200dc13b1c61004e07b8cea801305840044011a27201b410e40098492023c061801306c600441d68165224a092404783730b5a002420a801d0b5e1a4c184832d052e086416681db003602ec0cf401b90c23ea432540138492023c06180210492023c196801b02be11c4004841501d60594008801900aa004c166805880271c6420a832d003201540af847108ca11bc05881410972011411e862501ea167c8b8801308b1) (ReplayFast.packedGroup 6 0x2c4bb40318016185200ac4b9001600540b8402381420f9c14083b5078a0174511401580220c1c010857f00b6015401882e901e603c416a80a7014200dc03c80f9004600540178280802b0c1c22380210c6e130c18584310f12157400a4037801600da02ac2e901e2111c01082590586177c1f3863700aa130a018c03100b5020601083e701421db202dc05b0016281202dc01100420c1c00586570afe03c416a80a1088e1ccc02d80f3060e0b54053813f00161a4c5d584b107f21ea41e183c506f6008c2a8840706ba189c5b185d30a3639b4168843680b7111c3998021001606c40858ee70e261c5438b82b7057e0c643bb873f0f12094c11790810bbe11740228421076a182c2388b63161204c481e40558f0e0afc39f8e6880630ba4010801101420c1c2bf80f1088e0c3c04086370bb602bc1f38c60805b0ed41e2805c802b00b40d48ef106aa00c2008c0a902c2015400882f10152002c25c805b01260054187830b040a27ea00ac02101420bc4243833502661d5c2be874f1f6200542604093890e008400584b9141608145b480e5021242dc38f8277087209c202dc05500220bc4058806d0126121c010822f00b61304517843907ce211c0e2875281271e4437d815d144d015604e801181520044160800b00222efc17484b9094a15d4215809317fd00460548161017200fc17480a90042002c25c8055040a004431b83e700f20302008c30f0021015602a82e90c6e0f9c01084b1027e1a4c3d483c50183022402ecd230896115402e836b019501561878054817302a40b080b881770af407c828a817300fc05bca290aea2fb2056c14109621a4c3d48469200a03c42ef80ac815302a40588235124902c60058bae8153266404ec4470bc245043e287c70dee1d3c32e85cd0985024e1028b92807f002c5d8400d9ca2002e006802102ca05a401f80a300061ecc049800b013a072c481895d0c9a254a005c0a30126075417b81f90b2615bc00183250da2043c361859908ca11c400583dd01aa33aa04ec16902ca00ac010803f0f660272049c325015216bc0a2403f8126008411b84b102d2264c006802101661b340b48165007e242c4cb826d12d1024e00081690126083405b81cb016202e4117878709ce24b205cc00116a102c605880b7812608340b4809d090e0bc41018487012608340108169001a05943c287871f723ef4097869f0506177c0728493125e09fc14e8db10352428c237841081270004049816513ca2acc5ab840300022d52058c00116ad02a60ea82f71fda0b3c288400d801a05a413786cd074a0a7c4a3400d80e205a44ac8169001a024c10689928127059404e81690057265c23e890a802b0f9c1ef400d82ca0274243822f02d2027424380930da210fc3c38fbd025e0034480892b216e00544a0400d8f0e3ef43c287430da200ac141801511fa2414086800c812702740b48092813b05a44cc4093890e055c049409b887e080200dc2e90f0e1e4439f86fb20da0afc186801b129e028c04d401d83da0f7c00e83f108b1026e2cd81f704a2096204bc0a30b360c147eb4093922200ac4a6408f811e28346628bbe811f15d427a8a368117075419c817681130fbc5e54081894a0c3c77c405385da121c252805308b61752002c693065e0214063808103b215f42cb81c1000a3f12042c09b011501f60338af680e30924047406b812e078a034c2cd1be5018e0698c7480b30a444e94055861a276a029c48702a10136183911b0b1e07ea022c3ef172d00de13e824480630cac1514029805206143dd4029830a0eca00ec4672009006e116825c80330fbc4bf4011861627f2004c171064e075409f80ee80071a4c19780c705fa028c00182cf03e1000e17e81d5014601e404581f90ade01c401140018972092404780030002008411482fd03aa0c8401b80a3059e17b2000c0210b76000c25c81710492023c000800906420552004c0090022006400d893d1276121c032893680370064004801b1346121c09787c70e9e08bc5f7401b8032004400082ab0012000c00d834700aa3ef4305812f2152042c4ce401b863a092404783210036121c09782f30d961efc13d896a8037006c142812312e1006e18e86cb13390066008801900020aac17a801b047a007200dc001001217fc67f893b090e24bc0be8930803300440008c970492023c00d81030c72006401286970061006e2528001001217fc67f801b028e25fa00dc01b201a25c422283ef04d1006e0348445130d00460048003002223fc144801b12250046008823d00020aac17a801d803217fc52d40198c7208f415582f51fde113434540118006002414480110032006c4e289bd0246272a00dc12f0f8e1d3c117890c803307bc51840118006004447f84a30002002400185ff19fe0a044d289128023000c48a4009804216ec000825b00063942000c0210022124c00c856b000210e47da8f03034a0fe47d581171d4a0022000c249011e004425c80030b7605c400c856b008a000409384591d823e7400d8e3101ba17347c6401b839a3aac1c680e71f010006124808f002212e400185bb02e200642b5804506420ccc3c681ff0036034406b80dd06b231d40ee801d001205ec00083ef0cc5007606b8c7109de167c12a401b87f2092404780110972000c2dd8171003215ac022832105ea)) (q (ReplayFast.packedGroup 6 0x27d40808502800f003417488470ea2002c020800f000e006c0148011089a1244867816c8023002c020801b0052003417484a5000e003c215800100222e1c5b7844707de0d4200dc00d05d2129421585751706002c020800d05d2211c3a887cb094a001c883860b188e16a4187800f1df202bc04a839302020c9c28180cb00d215fa008c333061e0ad40c64007801a0ba4252830f1df202bc1c98101085615d40058041001e001c00e8b89089a00a419386390de2433c0e3400780160104050800f094a0034174830f1df202bc04a88470eae1d3c1c98107085615d4199800703fe12e4370801d00522f4422984c30112013400f8627223614ac06585df080e06b4019400d82d200dc1788011001a1a64251800b008200e40218445014200bc00d8b96805f002c02080a1001e01e424d82bd007603e4065857d005e01142ea4043802200dc00682f10072121c251800b0082003c25f805f0f0e15f47de869f0bbe028411c80450076269455f40398016010400780a10072017c2be8587158600ee1818fd6806f058401d80371762002c02080a10022007c0788043005228140238445172d011e00884a30e662d8a021c4a3001601045038b65020a1ccc5db84450bee08e45cc403b806e002c020800f00762ec40508079060e029c16a801f0bee414c065858f01d239b40128bab089a146c1b686f08077001c0058041001e12e437080391762028403c827903fe0134313911b003e14ac0d585df080e03e40658047006500e60058041088e111476e8029173500ce7ba8e5b06c23a1403f80330076069a01bc0110016010400790b5006e2dac04b816113de331401c8b68806f058421f80110016010424d800f006e028405d8039141a17dc00f80f1135a08e450083ef00ea410426140398016010405088cd0072006c1104039814217dc11c8044806f004485a843f0002001c0058041001e07fc25c86e1011e189c88d83a5009a0c1c0cd85df0a5606ac03c80a10afe032c20380471cb63c541b08f7500661474246403585d2132a016c999001a265a015c6fb1bca25da00cc00b09720cfa007c247001e0064480800f001600644ee84a300ce05a44e782e9188e002c02c40198032003c485401982d201c40078019045a278200cc0190946003c005802b02d22812015c2e900b2311a00cc00f002b002c515400f801e00544a3400f802a003c03384a50042002c0b48019005600a401682e900c21d5c623874f0016023401c402d82d22c22015c16900ce002c58582e90096311a00cc0670aea2c2200ac015090e003c0328071004200644ac8b51005200d200cc015001e121c032802105e200644648993005622dc3e7844d04e100662438065004205a400c802900a6011445b4019845a2eaa007c00b001e266a00ac037005a00544cc8071001616dc464899312b216ac3e987d50e9e1bec03089771cde265c22390950032112c7d183431ea900de016800b133500b6007822d005900d65a388c9088a0fbc83f402d82d2008400a812d005216ac0228b97226a111483f40158216060a007c16900e2002c00a800f16b2008400580610eae1d3c00e8029011a2f32014c0a107e200b200ec00b17dd005600580110aea2d62008c169001f002c5d9400d890e128c092400b800200344ac800d001e008402a83f3001600345a0400f801e00341168066801f003400580711681003601b800d002a003c00e89930042004422683f9015900760068035002200a400a8037090e08cc0618021001e08bc0a787871f7a054c2be8935003a25a201bc03500220084059800f133100d6123800c803b01ac1b180a3034634d402181f6802b003c01b400d801a003e0b08015006a1a6401080a100220924007806d003a016c02a801b178e11140f9845280b701b4243802101420ba4269906d08a61d4c21c84451f7a1a7c2ef8349178d007601a80150aea00742144055814200fe18180a5053610ba01ac021002a00440ac8161001e02da018c14905cd007624384a105d2008421f822f0a2e02ac229878701e20afc39f8fbd049e38dc35040158022008400a800f8c6212c409f869307f21ea4226842d07860f142a8800f0196152c7d3857e802b058400a401b87e2063a00ac0150016006c5d582f1090e08bc3c387891f7a1c5c34f85df025e004400589bf148206c404d80f100ea1e7c55d401b802a002c5d5800b004202841788303090e08bc3c38fbd0d4215f47eb8139140900560088159007d00460088015132d004600880150042058418380a10afe006c00e80310466271a018c01502c2006c17480311f6210ac1c98101006a10e45f58111170d00d600d82e9108e1d5c3a78015002205840108fb1061e3be4183857f01e2176c2618073010100c66058a26803b0ba4078859b04b211d42ef858b03ee41b40bf8178803702c400ac011002a00c400e802102c2006c1f38055006a112c00c4055804208cc1618adc8037111c174816100420cc40a086990c6e130c1858233046a006c061836300aa047c48c4055811624da00ec011002a00c41748161004200741f382c3036d00760b0824701860d8c0808415088e00841988141097218dc840830b04661e240458717125e04dc05f811501e2026400e4035896a050434983f90f5207d41e1837b0f7644c4234854b006900c60188014806f) (q (ReplayFast.packedGroup 6 0x12c1258080800b0044004800101b2007c04f8303005601440098023002a0c6411680591dda125c38f814b1f7a03c439480450952042c0028edf1992003403983f11bd1005600880090002036400f809f06060cac02880290066015400d4013800200ac008800901b2000c01f85390081000601a8169001201440188011013e0c0c00184970496052c00080f1045a022c021804b08860162004c0030022077c0028013011e0abc03a801f1eb6125c181809f0b9a052c72a8f5301ba035470980091cfa07340138049019601fc04387070e1216e437f862900ba3c9401e806f1e95004e047808b0056049c03480030022001400a81d5065e0ab475c85cd1d6a018c009802e802b020402880890d1a000c045804b004a016c01f80230059000e001802f045600a2004c01100a201ac02b400381220044001808b0012003a002c091008e151c03680050aca007c0dc8078800b01b4023854700a207f400b8079003e0c0c04f800500aa006c0d986c0800b0054036800500f2007c217839f05ae0c0c0ea8d531aa2011c007829301d5005e0fe806d000a011c028867d0dbe00ac89c8079002e0184147804f003d005e02c82350071005600b801500d9005e00280470a8e159414c8078802b01e400b8003001d0016002806d002a0a9c007800300f100560368005008e151c00a910f0e4e01e2002c07900da0064023854720d6001200cc2ad008e06a419d81d5056a151c0458561003201ec1074047811e01e4047806d011e022c0b8805f064e011c0028ef50ad9017e047806d011e003c01a8079008f014400280550a8606e48744033892e401c07c82bc80230044118802e801f002c01b82ed0116003a016c23b0059003e003800b006634c40074005800a18340b8400180be000403e402385d20bc402340018002008a030c1eb00c23d1420e8f5680c31064041405d86f201da006c441001900f61c6800c806300ac10240158a8e0052016c313027900ae0158035005a022c0188a450b5a12c4318844d219a154480c81bc806300b401e844d027e29142d6832f096218c43498185219a0fe40de849705c6076c018840c807b00b452285ad017a06f2016c029045a0834005402b889e00f200fc08b02e100761888c3720b9003600e816b12fd00160b3808a80031a64124865100020014046807100560814002802500ce017401685e10ca20bc434c824918c602d4006875308be1cfc0cc81e1037e0192000c02d003e0584000401f82c605a4000c061003e12ac17880250002311a002c1690059000e3498085065e000c00280c703b2401c2d6848f012605bc4bb8095846a247a049c0850d260cbc06381d9000a000c80385ad091e00d2048c16f011f05a401a408d82c200b2045c1610069010e021816b12f1020e1d08f4880af075c0488083078e16ca01ec48b095e00f431883eb0aa20e3c02b403780a200da044c047045a017a040c22d005101e60088233001501d602886e280ab000c02a407180fa00942ba8060800300046e9406d80020602028c00100a101a60008ac880cf0004432406580022ab2030c00113ad017e0008b3080bb0004581405b80022d9a02cc0011769014e0008bfa809b0004487404b80022822023c001177901160008ba2808700045dd404180022d6a01fc001168500ee0008b5e8073000454f403780022fc201ac001132900ce0008b84805f000454b402d8002252a015c001165100a60008b22804b0004586402380022cba010c0011469007e0008b32803b00045e4401b83aa38f47eb40198d2a1a5c01240158a461592008c00115bd003e0008a24801b000403e8b2f163a2c0c59884890645002e0008bac800f2fcc000c0010016001c4ac400b802a0034222843f0022006c21c8007001625fc17884870042001c00783f1082e1efc3e486fb1bca008c67f801912ee17ec2f5832102ca05cc6f9890a8037001c4cc401986d241f200ac00d003e10fc01080070bee11140118cff12fd0046003812a801b002c251800d00320084003800f002a00440b28028802b006c251868f0042001c007801d08be00b418b823b0246008c00a832d018632fc080850700560ba46f28c47058a1d442d4819d03a20a52015c97907f217dc2268cfa8047001c4c9401d8946001c25f802b0f21003600c8007001a0074011400d801600640068e6f000e00b42718996805b001c4b44023800e197a00cc00b00320044011816509460084003800f0053244c14482f100be12fc2be87871f7a0a0c0518fec8047003c00880190016128c003801f055235f43c2801d097d007e0058019000e00b2008c0190016001c0088035003b121c4cc401b82ca005200cc021001e025c003891f046224d200ac007121500460038976801b001c72f400b8016266c003c011001a001c00083f28023002c02080a1001e000401f400d800205a45a08007800e003400580410022058400a84a31bca1d5c3a78019082a00a401184c10986121c2228a168033003400a8de50eae1d3c0088161000e288c1038a28802b058400380148023001c00683330016010400c8161002210540148023003637943ab874f09861114508401b8016079a008c00b0082003c03c80a1003e032c07c80f102c200340038015001641446f287510f96441c30587550e2e0ba462385a9001e288c21f90b5026e) (ReplayFast.packedGroup 2 0x10006000404a4003812225da000c16b011e002c0368001001e0044045800304960132001c001006e0bb4003800f003a0042000c005000200ac008800901b2000c045805100422ec401d857500a5001600880090002036400f808b000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32146 : (runProg 6 (evenMask 217) (s32146,get4 s32146 0) p32146).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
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
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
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
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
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
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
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
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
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
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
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
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h14 h24 h28 h39 h56 h64 h72 h76 h80 h84 h88 h98 h103 h106 h120
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s32146 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4211,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u24 Z1149 24),Z5258,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R u109 Z2122 109),Z5867,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u106 Z2989 106),(R Z6805 u64 64),(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨(R u65 Z221 65),Z4450,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1381 u28 28),(R Z5377 u84 84),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u109 Z2328 109),Z6120,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3097,Z7148,Z3097,Z3097⟩⟩,⟨⟨Z512,(R Z5059 u14 14),Z512,Z512⟩,⟨(R u93 Z1533 93),Z5526,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2515 113),Z6394,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3353,Z7539,Z3353,Z3353⟩⟩,⟨⟨Z894,(R Z5151 u14 14),Z894,Z894⟩,⟨Z1822,Z5679,Z1822,Z1822⟩,⟨Z2742,Z6582,Z2742,Z2742⟩,⟨Z3735,(R Z7781 u64 64),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4257 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1199 u88 88),Z5284,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2212,(R Z5992 u98 98),Z2212,Z2212⟩,⟨Z3022,Z6849,Z3022,Z3022⟩⟩,⟨⟨(R u72 Z288 72),Z4519,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1411,(R Z5406 u84 84),Z1411,Z1411⟩,⟨(R u45 Z2383 45),Z6178,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R Z3182 u64 64),Z7311,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z558,(R (R Z5082 u14 14) u84 84),Z558,Z558⟩,⟨(R u93 Z1581 93),(R (R Z5560 u39 39) u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2550 113),Z6436,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3463,(R Z7580 u28 28),Z3463,Z3463⟩⟩,⟨⟨Z957,(R Z5191 u14 14),Z957,Z957⟩,⟨Z1838,Z5719,Z1838,Z1838⟩,⟨(R Z2783 u120 120),Z6614,(R Z2783 u120 120),(R Z2783 u120 120)⟩,⟨Z3800,(R Z7826 u64 64),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4322,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1287 93),(R Z5316 u84 84),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u12 Z2251 12),Z6024,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3043,(R Z6948 u28 28),Z3043,Z3043⟩⟩,⟨⟨(R u72 Z332 72),Z4586,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u29 Z1475 29),Z5458,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6232 u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3259,(R Z7382 u64 64),Z3259,Z3259⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5103 u14 14),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u80 Z1648 80),(R (R Z5600 u39 39) u103 103),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u113 Z2602 113),(R Z6518 u28 28),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3566,(R (R Z7691 u28 28) u98 98),Z3566,Z3566⟩⟩,⟨⟨(R u24 Z995 24),Z5213,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R Z1870 u98 98),Z5751,(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R u56 Z2846 56),(R Z6652 u64 64),(R u56 Z2846 56),(R u56 Z2846 56)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4382,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1345,(R Z5339 u84 84),Z1345,Z1345⟩,⟨(R u45 Z2306 45),Z6070,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3080,Z7082,Z3080,Z3080⟩⟩,⟨⟨Z406,(R (R Z4643 u39 39) u103 103),Z406,Z406⟩,⟨(R u93 Z1496 93),(R (R Z5486 u39 39) u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2493 49),(R Z6290 u64 64),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R Z3315 u120 120),(R Z7516 u28 28),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),(R Z5126 u14 14),(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R Z1787 u39 39),Z5654,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2668,(R Z6546 u98 98),Z2668,Z2668⟩,⟨Z3635,(R (R Z7729 u28 28) u64 64),Z3635,Z3635⟩⟩,⟨⟨(R u24 Z1096 24),Z5236,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1974,Z5809,Z1974,Z1974⟩,⟨Z2959,Z6684,Z2959,Z2959⟩,(R Z4138 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4222 u39 39) u103 103),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u24 Z1155 24),Z5263,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u106 (R Z2183 u98 98) 106),Z5956,(R u106 (R Z2183 u98 98) 106),(R u106 (R Z2183 u98 98) 106)⟩,⟨Z2994,(R Z6817 u64 64),Z2994,Z2994⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z4466,(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨Z1394,(R (R (R Z5382 u39 39) u84 84) u103 103),Z1394,Z1394⟩,⟨(R u45 Z2337 45),Z6134,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3101,(R Z7177 u28 28),Z3101,Z3101⟩⟩,⟨⟨(R u12 Z518 12),(R Z5064 u14 14),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1553,(R (R Z5534 u39 39) u103 103),Z1553,Z1553⟩,⟨(R u113 Z2519 113),(R Z6408 u28 28),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3373,Z7543,Z3373,Z3373⟩⟩,⟨⟨Z908,(R (R (R Z5157 u14 14) u39 39) u103 103),Z908,Z908⟩,⟨Z1826,(R (R Z5686 u39 39) u103 103),Z1826,Z1826⟩,⟨(R u56 Z2750 56),Z6590,(R u56 Z2750 56),(R u56 Z2750 56)⟩,⟨Z3760,Z7799,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4265 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u24 Z1206 24),(R (R Z5290 u39 39) u103 103),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2225,Z6000,Z2225,Z2225⟩,⟨Z3026,Z6856,Z3026,Z3026⟩⟩,⟨⟨Z292,Z4532,Z292,Z292⟩,⟨Z1446,(R (R Z5423 u39 39) u103 103),Z1446,Z1446⟩,⟨(R u45 Z2395 45),(R Z6194 u98 98),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3205,Z7318,Z3205,Z3205⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z5087 u14 14) u84 84),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1591 93),Z5572,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2557 113),(R (R Z6494 u28 28) u98 98),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3491,Z7606,Z3491,Z3491⟩⟩,⟨⟨Z979,(R Z5195 u84 84),Z979,Z979⟩,⟨Z1852,Z5724,Z1852,Z1852⟩,⟨Z2787,Z6622,Z2787,Z2787⟩,⟨Z3848,Z7846,Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4338 u39 39) u103 103),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1307,(R Z5321 u84 84),Z1307,Z1307⟩,⟨(R u106 Z2269 106),Z6032,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3048,Z6952,Z3048,Z3048⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4592 u39 39) u103 103),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u93 Z1484 93),(R (R Z5465 u39 39) u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u80 Z2470 80),(R Z6254 u98 98),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3291,(R Z7490 u28 28),Z3291,Z3291⟩⟩,⟨⟨(R u80 Z709 80),(R Z5109 u14 14),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5617 u39 39) u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2612 113),(R Z6525 u28 28),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3589,(R Z7703 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R u24 Z1002 24),Z5220,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R Z1920 u103 103),(R (R Z5763 u39 39) u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u56 (R u24 Z2853 24) 56),Z6660,(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4392 u39 39) u103 103),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1350,(R (R (R Z5355 u39 39) u84 84) u103 103),Z1350,Z1350⟩,⟨(R u109 Z2315 109),Z6082,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3085,Z7087,Z3085,Z3085⟩⟩,⟨⟨(R u65 Z441 65),Z4684,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1501 29),Z5498,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2498 49),(R Z6360 u28 28),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3319,(R Z7523 u98 98),Z3319,Z3319⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),(R (R (R Z5130 u14 14) u39 39) u103 103),(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨Z1799,Z5660,Z1799,Z1799⟩,⟨(R Z2678 u84 84),(R Z6554 u98 98),(R Z2678 u84 84),(R Z2678 u84 84)⟩,⟨Z3642,(R Z7734 u98 98),Z3642,Z3642⟩⟩,⟨⟨(R u24 Z1111 24),Z5244,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z2041,(R (R Z5823 u39 39) u103 103),Z2041,Z2041⟩,⟨Z2973,Z6694,Z2973,Z2973⟩,(R (R (R Z4159 u14 14) u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4235,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1186,(R (R Z5269 u39 39) u103 103),Z1186,Z1186⟩,⟨(R u106 (R Z2187 u98 98) 106),Z5966,(R u106 (R Z2187 u98 98) 106),(R u106 (R Z2187 u98 98) 106)⟩,⟨Z3003,(R Z6833 u28 28),Z3003,Z3003⟩⟩,⟨⟨(R u72 Z276 72),(R (R Z4484 u39 39) u103 103),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1401,(R Z5388 u84 84),Z1401,Z1401⟩,⟨(R u109 Z2359 109),Z6142,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7207,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z525,(R Z5070 u14 14),Z525,Z525⟩,⟨(R u29 Z1557 29),Z5540,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2525 49),Z6416,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3385,Z7548,Z3385,Z3385⟩⟩,⟨⟨Z929,(R Z5164 u14 14),Z929,Z929⟩,⟨Z1830,Z5700,Z1830,Z1830⟩,⟨Z2769,(R Z6598 u64 64),Z2769,Z2769⟩,⟨Z3764,Z7804,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4280 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u56 (R u24 Z1214 24) 56),Z5301,(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨Z2238,Z6008,Z2238,Z2238⟩,⟨Z3031,(R Z6868 u64 64),Z3031,Z3031⟩⟩,⟨⟨(R Z321 u8 8),Z4552,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R (R Z1463 u76 76) u84 84),Z5434,(R (R Z1463 u76 76) u84 84),(R (R Z1463 u76 76) u84 84)⟩,⟨(R u109 Z2420 109),Z6204,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3209,(R Z7331 u64 64),Z3209,Z3209⟩⟩,⟨⟨(R u12 Z574 12),(R Z5092 u14 14),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u93 Z1595 93),Z5579,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2578 49),(R Z6502 u28 28),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3500,Z7615,Z3500,Z3500⟩⟩,⟨⟨(R Z983 u84 84),(R (R (R Z5200 u39 39) u84 84) u103 103),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1862,(R (R Z5730 u39 39) u103 103),Z1862,Z1862⟩,⟨(R (R Z2834 u103 103) u120 120),Z6630,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩,Z3856⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4362,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1329 u28 28),(R Z5327 u84 84),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨Z2276,Z6048,Z2276,Z2276⟩,⟨Z3052,Z6957,Z3052,Z3052⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4616,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u93 Z1488 93),(R (R Z5473 u39 39) u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u80 Z2477 80),Z6264,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3297,Z7494,Z3297,Z3297⟩⟩,⟨⟨(R Z746 u16 16),(R Z5114 u14 14),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5626 u39 39) u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2616 113),(R (R Z6530 u28 28) u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3614,(R Z7708 u28 28),Z3614,Z3614⟩⟩,⟨⟨Z1042,Z5226,Z1042,Z1042⟩,⟨Z1940,Z5787,Z1940,Z1940⟩,⟨Z2893,Z6668,Z2893,Z2893⟩,Z3883⟩⟩,⟨⟨⟨Z139,Z4418,Z139,Z139⟩,⟨Z1356,(R Z5363 u84 84),Z1356,Z1356⟩,⟨(R u109 Z2319 109),Z6090,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3089,Z7092,Z3089,Z3089⟩⟩,⟨⟨Z459,Z4704,Z459,Z459⟩,⟨(R u29 Z1507 29),Z5510,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2507 113),Z6370,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3327,(R (R Z7530 u64 64) u98 98),Z3327,Z3327⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R Z5136 u14 14),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R Z1813 u103 103),Z5666,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2682 49),(R (R Z6566 u64 64) u98 98),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3649,(R (R Z7747 u64 64) u98 98),Z3649,Z3649⟩⟩,⟨⟨Z1140,Z5248,Z1140,Z1140⟩,⟨(R u72 Z2069 72),(R (R Z5830 u39 39) u103 103),(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨Z2979,(R Z6712 u64 64),Z2979,Z2979⟩,(R Z4182 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4248,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1195 u88 88),(R (R Z5277 u39 39) u103 103),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2198,Z5980,Z2198,Z2198⟩,⟨Z3012,(R Z6841 u98 98),Z3012,Z3012⟩⟩,⟨⟨(R u72 Z284 72),Z4506,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1407,(R (R (R Z5394 u39 39) u84 84) u103 103),Z1407,Z1407⟩,⟨(R u109 Z2363 109),Z6154,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3158,Z7285,Z3158,Z3158⟩⟩,⟨⟨Z554,(R (R Z5076 u14 14) u84 84),Z554,Z554⟩,⟨(R u29 Z1567 29),(R (R Z5551 u39 39) u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2530 49),Z6426,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3437,Z7554,Z3437,Z3437⟩⟩,⟨⟨(R Z933 u84 84),(R (R (R Z5170 u14 14) u39 39) u103 103),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1834,Z5711,Z1834,Z1834⟩,⟨Z2779,Z6606,Z2779,Z2779⟩,⟨Z3774,(R Z7811 u64 64),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4302 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1254,Z5311,Z1254,Z1254⟩,⟨Z2242,Z6016,Z2242,Z2242⟩,⟨Z3035,Z6887,Z3035,Z3035⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z4565,(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨(R u29 Z1469 29),Z5448,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2435,Z6214,Z2435,Z2435⟩,⟨(R Z3235 u64 64),(R Z7347 u28 28),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),(R Z5099 u14 14),(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨Z1639,Z5589,Z1639,Z1639⟩,⟨(R u49 Z2588 49),(R Z6510 u28 28),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3514,Z7625,Z3514,Z3514⟩⟩,⟨⟨Z988,Z5208,Z988,Z988⟩,⟨(R Z1866 u98 98),Z5742,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R (R Z2838 u103 103) u120 120),Z6640,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩,Z3863⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4369,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1336,(R (R (R Z5332 u39 39) u84 84) u103 103),Z1336,Z1336⟩,⟨(R Z2293 u76 76),(R Z6060 u28 28),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R (R Z3075 u28 28) u64 64),(R Z7015 u64 64),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨(R u72 Z392 72),(R (R Z4631 u39 39) u103 103),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u93 Z1492 93),Z5479,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u80 Z2481 80),Z6278,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨(R Z3311 u120 120),(R (R Z7512 u28 28) u98 98),(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩,⟨⟨(R u80 Z755 80),(R (R (R Z5119 u14 14) u39 39) u103 103),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1735,(R (R Z5631 u39 39) u103 103),Z1735,Z1735⟩,⟨(R u56 Z2646 56),(R Z6538 u98 98),(R u56 Z2646 56),(R u56 Z2646 56)⟩,⟨Z3619,(R (R Z7717 u28 28) u64 64),Z3619,Z3619⟩⟩,⟨⟨(R u93 Z1077 93),Z5232,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1966,(R (R Z5794 u39 39) u103 103),Z1966,Z1966⟩,⟨(R u113 Z2934 113),Z6676,(R u113 Z2934 113),(R u113 Z2934 113)⟩,(R Z4124 u14 14)⟩⟩,⟨⟨⟨(R u72 Z174 72),Z4436,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1360,(R Z5372 u84 84),Z1360,Z1360⟩,⟨(R u109 Z2323 109),Z6102,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3093,(R Z7106 u64 64),Z3093,Z3093⟩⟩,⟨⟨(R u106 Z503 106),Z4730,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u93 Z1529 93),Z5519,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2511 113),Z6380,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3335,Z7534,Z3335,Z3335⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5145 u14 14),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1818,(R (R Z5672 u39 39) u103 103),Z1818,Z1818⟩,⟨(R u113 Z2720 113),Z6574,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3719,(R Z7761 u98 98),Z3719,Z3719⟩⟩,⟨⟨(R Z1145 u88 88),Z5253,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 (R u106 Z2110 106) 109),Z5854,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨Z2985,(R Z6795 u28 28),Z2985,Z2985⟩,Z4194⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4216,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u24 Z1151 24),Z5259,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R u106 Z2166 106),Z5868,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z2990,(R Z6807 u28 28),Z2990,Z2990⟩⟩,⟨⟨Z244,Z4458,Z244,Z244⟩,⟨(R Z1383 u28 28),(R Z5379 u84 84),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2329,(R Z6126 u28 28),Z2329,Z2329⟩,⟨Z3098,(R Z7151 u64 64),Z3098,Z3098⟩⟩,⟨⟨(R u12 Z513 12),(R Z5060 u14 14),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u93 Z1534 93),Z5527,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2516 113),(R Z6398 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3357,Z7540,Z3357,Z3357⟩⟩,⟨⟨Z905,(R Z5152 u14 14),Z905,Z905⟩,⟨Z1823,(R (R Z5681 u39 39) u103 103),Z1823,Z1823⟩,⟨Z2743,Z6584,Z2743,Z2743⟩,⟨Z3756,(R Z7786 u64 64),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4258 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1200,(R (R Z5286 u39 39) u103 103),Z1200,Z1200⟩,⟨Z2220,Z5994,Z2220,Z2220⟩,⟨Z3023,Z6850,Z3023,Z3023⟩⟩,⟨⟨(R u72 Z289 72),Z4520,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1412,(R Z5410 u84 84),Z1412,Z1412⟩,⟨(R u45 Z2385 45),Z6182,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3183,Z7312,Z3183,Z3183⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z5083 u14 14) u84 84),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1582 93),(R (R Z5561 u39 39) u103 103),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2552 113),Z6442,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3465,(R Z7582 u28 28),Z3465,Z3465⟩⟩,⟨⟨Z959,(R Z5192 u14 14),Z959,Z959⟩,⟨Z1849,Z5720,Z1849,Z1849⟩,⟨(R Z2784 u120 120),Z6616,(R Z2784 u120 120),(R Z2784 u120 120)⟩,⟨Z3823,(R Z7829 u64 64),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4326,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1292 93),(R Z5317 u84 84),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u12 Z2252 12),(R Z6026 u64 64),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3044,(R Z6949 u98 98),Z3044,Z3044⟩⟩,⟨⟨(R u72 Z334 72),Z4588,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u29 Z1476 29),Z5461,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6238,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3260,(R Z7387 u64 64),Z3260,Z3260⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5104 u14 14),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u80 Z1651 80),Z5603,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u113 Z2603 113),(R Z6520 u28 28),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3572,(R (R (R Z7696 u28 28) u64 64) u98 98),Z3572,Z3572⟩⟩,⟨⟨(R u24 Z996 24),(R (R Z5214 u39 39) u103 103),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R u109 Z1905 109),Z5752,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u56 (R u24 Z2847 24) 56),Z6654,(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4383,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1347,(R Z5340 u84 84),Z1347,Z1347⟩,⟨(R u45 Z2312 45),Z6074,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3082,(R Z7084 u28 28),Z3082,Z3082⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4644 u39 39) u103 103),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1497 93),Z5494,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2494 49),(R Z6292 u64 64),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨(R Z3316 u120 120),(R Z7520 u28 28),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩,⟨⟨(R u80 Z806 80),(R Z5127 u14 14),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R Z1788 u39 39),(R (R Z5655 u39 39) u103 103),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R Z2675 u120 120),(R Z6548 u98 98),(R Z2675 u120 120),(R Z2675 u120 120)⟩,⟨Z3637,(R (R Z7731 u28 28) u64 64),Z3637,Z3637⟩⟩,⟨⟨Z1102,Z5238,Z1102,Z1102⟩,⟨(R Z1975 u98 98),Z5814,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R Z2969 u42 42),(R Z6688 u64 64),(R Z2969 u42 42),(R Z2969 u42 42)⟩,(R Z4142 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4223 u39 39) u103 103),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 Z1158 24),Z5265,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u106 (R Z2184 u98 98) 106),Z5958,(R u106 (R Z2184 u98 98) 106),(R u106 (R Z2184 u98 98) 106)⟩,⟨Z2999,(R Z6830 u28 28),Z2999,Z2999⟩⟩,⟨⟨(R Z270 u8 8),Z4467,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1395,(R Z5384 u84 84),Z1395,Z1395⟩,⟨(R u109 (R u106 Z2356 106) 109),Z6136,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨Z3102,(R Z7204 u28 28),Z3102,Z3102⟩⟩,⟨⟨(R u12 Z519 12),(R (R (R Z5065 u14 14) u39 39) u103 103),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u29 Z1554 29),Z5536,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2521 113),(R Z6410 u98 98),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3375,Z7544,Z3375,Z3375⟩⟩,⟨⟨Z926,(R Z5159 u14 14),Z926,Z926⟩,⟨Z1827,Z5693,Z1827,Z1827⟩,⟨Z2751,Z6592,Z2751,Z2751⟩,⟨Z3761,Z7800,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4273 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u56 (R u24 Z1208 24) 56),(R (R Z5291 u39 39) u103 103),(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨Z2235,Z6002,Z2235,Z2235⟩,⟨Z3028,(R Z6862 u64 64),Z3028,Z3028⟩⟩,⟨⟨Z293,Z4535,Z293,Z293⟩,⟨Z1452,Z5425,Z1452,Z1452⟩,⟨(R u45 Z2398 45),Z6198,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3206,(R Z7319 u64 64),Z3206,Z3206⟩⟩,⟨⟨(R Z563 u76 76),(R Z5088 u14 14),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1592 93),Z5574,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2575,(R (R Z6496 u28 28) u98 98),Z2575,Z2575⟩,⟨Z3495,Z7608,Z3495,Z3495⟩⟩,⟨⟨Z980,(R Z5196 u84 84),Z980,Z980⟩,⟨Z1853,(R (R Z5726 u39 39) u103 103),Z1853,Z1853⟩,⟨(R u56 Z2796 56),Z6624,(R u56 Z2796 56),(R u56 Z2796 56)⟩,⟨Z3850,(R Z7848 u64 64),Z3850,Z3850⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4340 u39 39) u103 103),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1324,(R Z5322 u84 84),Z1324,Z1324⟩,⟨(R u106 Z2270 106),Z6034,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3049,Z6953,Z3049,Z3049⟩⟩,⟨⟨(R u72 Z380 72),Z4600,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u93 Z1485 93),Z5467,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u80 Z2471 80),Z6258,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3293,(R Z7491 u98 98),Z3293,Z3293⟩⟩,⟨⟨Z722,(R Z5110 u14 14),Z722,Z722⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5619,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2613 113),(R Z6526 u28 28),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3591,(R (R Z7704 u28 28) u64 64),Z3591,Z3591⟩⟩,⟨⟨Z1005,Z5221,Z1005,Z1005⟩,⟨Z1924,(R (R Z5766 u39 39) u103 103),Z1924,Z1924⟩,⟨(R u56 (R u24 Z2856 24) 56),Z6662,(R u56 (R u24 Z2856 24) 56),(R u56 (R u24 Z2856 24) 56)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4402,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1353,(R Z5358 u84 84),Z1353,Z1353⟩,⟨(R u109 Z2316 109),Z6084,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3086,Z7089,Z3086,Z3086⟩⟩,⟨⟨(R u65 Z446 65),Z4688,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1502 29),Z5501,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2503 49),(R Z6362 u98 98),(R u49 Z2503 49),(R u49 Z2503 49)⟩,⟨Z3320,(R Z7524 u98 98),Z3320,Z3320⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),(R Z5132 u14 14),(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨Z1800,Z5661,Z1800,Z1800⟩,⟨(R (R Z2679 u84 84) u120 120),(R Z6556 u98 98),(R (R Z2679 u84 84) u120 120),(R (R Z2679 u84 84) u120 120)⟩,⟨Z3644,(R Z7735 u98 98),Z3644,Z3644⟩⟩,⟨⟨Z1114,Z5245,Z1114,Z1114⟩,⟨(R u56 Z2042 56),(R (R Z5825 u39 39) u103 103),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u106 Z2975 106),Z6696,(R u106 Z2975 106),(R u106 Z2975 106)⟩,(R (R (R Z4160 u14 14) u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4242,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1187,Z5271,Z1187,Z1187⟩,⟨(R u106 (R Z2188 u98 98) 106),Z5968,(R u106 (R Z2188 u98 98) 106),(R u106 (R Z2188 u98 98) 106)⟩,⟨Z3005,(R (R Z6838 u28 28) u64 64),Z3005,Z3005⟩⟩,⟨⟨(R u72 Z277 72),Z4492,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1403,(R Z5389 u84 84),Z1403,Z1403⟩,⟨(R u109 (R u106 Z2360 106) 109),Z6146,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7209,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z531,(R Z5071 u14 14),Z531,Z531⟩,⟨(R u29 Z1564 29),Z5541,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2526 49),Z6418,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3432,Z7550,Z3432,Z3432⟩⟩,⟨⟨(R Z930 u84 84),(R (R (R Z5166 u14 14) u39 39) u103 103),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1831,Z5705,Z1831,Z1831⟩,⟨Z2770,(R Z6600 u64 64),Z2770,Z2770⟩,⟨Z3765,(R Z7807 u64 64),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4282 u39 39) u84 84) u103 103),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u56 (R u24 Z1216 24) 56),Z5302,(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨Z2239,Z6010,Z2239,Z2239⟩,⟨Z3032,Z6871,Z3032,Z3032⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z4556,(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨(R (R Z1464 u76 76) u84 84),(R (R Z5435 u39 39) u103 103),(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨(R u109 Z2421 109),Z6206,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3211,(R Z7344 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R u12 Z580 12),(R Z5093 u14 14),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨Z1606,Z5580,Z1606,Z1606⟩,⟨(R u49 Z2579 49),(R Z6504 u28 28),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3501,(R Z7617 u64 64),Z3501,Z3501⟩⟩,⟨⟨(R Z984 u84 84),(R Z5203 u84 84),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1863,(R (R Z5731 u39 39) u103 103),Z1863,Z1863⟩,⟨(R Z2835 u120 120),Z6632,(R Z2835 u120 120),(R Z2835 u120 120)⟩,Z3857⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4363,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1330 u28 28),(R Z5328 u84 84),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u106 Z2279 106),Z6050,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3054,(R Z6958 u64 64),Z3054,Z3054⟩⟩,⟨⟨(R u72 Z386 72),Z4620,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u93 Z1489 93),Z5475,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2478,Z6270,Z2478,Z2478⟩,⟨Z3303,Z7495,Z3303,Z3303⟩⟩,⟨⟨(R Z747 u16 16),(R Z5115 u14 14),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5627 u39 39) u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2617 113),(R (R Z6532 u28 28) u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3615,(R (R Z7711 u28 28) u64 64),Z3615,Z3615⟩⟩,⟨⟨(R u29 Z1044 29),(R (R Z5227 u39 39) u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1943,Z5788,Z1943,Z1943⟩,⟨(R u49 Z2895 49),(R Z6670 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z3885⟩⟩,⟨⟨⟨Z141,Z4422,Z141,Z141⟩,⟨Z1357,(R Z5364 u84 84),Z1357,Z1357⟩,⟨(R u109 Z2320 109),Z6092,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3090,Z7093,Z3090,Z3090⟩⟩,⟨⟨(R u106 Z492 106),Z4706,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u29 Z1509 29),Z5512,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2508 113),Z6372,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3328,Z7531,Z3328,Z3328⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5137 u14 14),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1814 u103 103),Z5669,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2708 113),(R (R Z6568 u64 64) u98 98),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3651,(R Z7748 u98 98),Z3651,Z3651⟩⟩,⟨⟨(R Z1142 u88 88),Z5249,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u72 Z2071 72),(R (R Z5831 u39 39) u103 103),(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R u106 Z2982 106),Z6735,(R u106 Z2982 106),(R u106 Z2982 106)⟩,(R Z4186 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4251,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1196 u88 88),Z5279,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2199,(R Z5986 u28 28),Z2199,Z2199⟩,⟨Z3015,(R Z6842 u98 98),Z3015,Z3015⟩⟩,⟨⟨(R u72 Z285 72),Z4507,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1408,(R (R (R Z5395 u39 39) u84 84) u103 103),Z1408,Z1408⟩,⟨(R u109 Z2364 109),Z6156,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R Z3179 u64 64),Z7307,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z555,(R (R Z5078 u14 14) u84 84),Z555,Z555⟩,⟨(R u29 Z1568 29),Z5553,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2531 49),Z6428,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3439,(R Z7556 u64 64),Z3439,Z3439⟩⟩,⟨⟨Z934,(R (R (R Z5171 u14 14) u39 39) u103 103),Z934,Z934⟩,⟨Z1835,Z5714,Z1835,Z1835⟩,⟨Z2780,Z6608,Z2780,Z2780⟩,⟨Z3793,(R Z7814 u64 64),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4314,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u29 Z1255 29),Z5312,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2247,Z6018,Z2247,Z2247⟩,⟨Z3037,Z6903,Z3037,Z3037⟩⟩,⟨⟨(R u72 Z328 72),Z4568,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u29 Z1471 29),Z5454,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R Z2456 u64 64),Z6218,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3237,(R Z7351 u28 28),Z3237,Z3237⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),(R Z5100 u14 14),(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R u80 Z1642 80),Z5592,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u49 Z2589 49),(R Z6512 u28 28),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3546,Z7630,Z3546,Z3546⟩⟩,⟨⟨(R u24 Z990 24),Z5209,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R Z1867 u98 98),Z5744,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R Z2839 u103 103),Z6644,(R Z2839 u103 103),(R Z2839 u103 103)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4370,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1341,(R Z5334 u84 84),Z1341,Z1341⟩,⟨(R u45 Z2297 45),(R Z6062 u98 98),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R Z3077 u28 28) u64 64),(R Z7021 u64 64),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),(R (R Z4632 u39 39) u103 103),(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨(R u93 Z1493 93),Z5480,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2482,Z6280,Z2482,Z2482⟩,⟨(R Z3312 u120 120),(R Z7513 u28 28),(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩,⟨⟨(R u80 Z757 80),(R Z5122 u14 14),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R Z1736 u42 42),Z5638,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u56 Z2647 56),(R Z6540 u98 98),(R u56 Z2647 56),(R u56 Z2647 56)⟩,⟨Z3620,(R (R Z7722 u28 28) u64 64),Z3620,Z3620⟩⟩,⟨⟨(R u93 Z1082 93),Z5233,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1971 u98 98),(R (R Z5795 u39 39) u103 103),(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R u113 Z2939 113),Z6678,(R u113 Z2939 113),(R u113 Z2939 113)⟩,(R (R Z4126 u14 14) u84 84)⟩⟩,⟨⟨⟨(R u72 Z180 72),(R (R Z4439 u39 39) u103 103),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1376,(R Z5373 u84 84),Z1376,Z1376⟩,⟨(R u109 Z2324 109),Z6106,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3094,(R Z7120 u28 28),Z3094,Z3094⟩⟩,⟨⟨(R u106 Z504 106),Z4731,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u93 Z1530 93),Z5521,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2512 113),Z6382,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3339,Z7535,Z3339,Z3339⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5146 u14 14),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1819,Z5674,Z1819,Z1819⟩,⟨Z2731,Z6576,Z2731,Z2731⟩,⟨Z3722,Z7769,Z3722,Z3722⟩⟩,⟨⟨Z1146,Z5255,Z1146,Z1146⟩,⟨(R u109 (R u106 Z2115 106) 109),Z5855,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R u106 Z2986 106),Z6798,(R u106 Z2986 106),(R u106 Z2986 106)⟩,Z4198⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4219,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u24 Z1152 24),(R (R Z5260 u39 39) u103 103),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R u106 Z2175 106),Z5872,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u106 Z2991 106),Z6811,(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨Z247,Z4462,Z247,Z247⟩,⟨Z1388,(R Z5380 u84 84),Z1388,Z1388⟩,⟨(R u45 Z2331 45),(R Z6128 u28 28),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3099,(R Z7157 u64 64),Z3099,Z3099⟩⟩,⟨⟨(R u12 Z516 12),(R Z5061 u14 14),(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u93 Z1535 93),Z5530,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2517 113),(R Z6400 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3359,Z7541,Z3359,Z3359⟩⟩,⟨⟨Z906,(R Z5154 u14 14),Z906,Z906⟩,⟨Z1824,(R (R Z5682 u39 39) u103 103),Z1824,Z1824⟩,⟨(R u56 Z2748 56),Z6586,(R u56 Z2748 56),(R u56 Z2748 56)⟩,⟨Z3758,Z7789,Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z35,(R Z4260 u84 84),Z35,Z35⟩,⟨(R u24 Z1202 24),(R (R Z5287 u39 39) u103 103),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2223,Z5996,Z2223,Z2223⟩,⟨Z3024,Z6851,Z3024,Z3024⟩⟩,⟨⟨Z290,(R (R Z4523 u39 39) u103 103),Z290,Z290⟩,⟨Z1440,(R Z5411 u84 84),Z1440,Z1440⟩,⟨(R u45 Z2386 45),(R Z6190 u28 28),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3195,Z7314,Z3195,Z3195⟩⟩,⟨⟨(R Z560 u76 76),(R (R Z5085 u14 14) u84 84),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1583 93),(R (R Z5563 u39 39) u103 103),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2553 113),(R Z6446 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3488,(R (R Z7587 u28 28) u64 64),Z3488,Z3488⟩⟩,⟨⟨Z960,(R Z5193 u84 84),Z960,Z960⟩,⟨Z1850,Z5722,Z1850,Z1850⟩,⟨Z2785,Z6618,Z2785,Z2785⟩,⟨Z3829,Z7835,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z4334,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨(R u93 Z1293 93),(R Z5318 u84 84),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u12 Z2260 12),(R Z6028 u64 64),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3046,Z6950,Z3046,Z3046⟩⟩,⟨⟨Z340,(R (R Z4590 u39 39) u103 103),Z340,Z340⟩,⟨(R u29 Z1477 29),Z5463,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6242,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3261,Z7390,Z3261,Z3261⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5105 u14 14),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1654 u88 88),Z5607,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2604 113),(R Z6522 u28 28),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3574,(R Z7698 u28 28),Z3574,Z3574⟩⟩,⟨⟨Z999,Z5216,Z999,Z999⟩,⟨(R u109 Z1906 109),(R (R Z5753 u39 39) u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u56 (R u24 Z2850 24) 56),Z6656,(R u56 (R u24 Z2850 24) 56),(R u56 (R u24 Z2850 24) 56)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4384,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1348,(R Z5341 u84 84),Z1348,Z1348⟩,⟨(R u109 Z2313 109),Z6078,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3083,(R Z7085 u98 98),Z3083,Z3083⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4647 u39 39) u103 103),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1498 93),Z5496,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2496 49),Z6350,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3317,(R (R Z7521 u28 28) u64 64),Z3317,Z3317⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R Z5128 u14 14),(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨Z1789,Z5657,Z1789,Z1789⟩,⟨(R (R Z2676 u84 84) u120 120),(R Z6550 u98 98),(R (R Z2676 u84 84) u120 120),(R (R Z2676 u84 84) u120 120)⟩,⟨Z3639,(R (R Z7732 u28 28) u64 64),Z3639,Z3639⟩⟩,⟨⟨(R u24 Z1107 24),(R (R Z5239 u39 39) u103 103),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R Z1976 u98 98),Z5815,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨(R Z2970 u42 42),Z6690,(R Z2970 u42 42),(R Z2970 u42 42)⟩,(R Z4146 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4224 u39 39) u103 103),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1160,Z5266,Z1160,Z1160⟩,⟨(R u106 Z2185 106),Z5960,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨Z3000,(R Z6831 u28 28),Z3000,Z3000⟩⟩,⟨⟨(R (R Z273 u8 8) u14 14),Z4468,(R (R Z273 u8 8) u14 14),(R (R Z273 u8 8) u14 14)⟩,⟨Z1396,(R Z5385 u84 84),Z1396,Z1396⟩,⟨(R u109 Z2357 109),Z6138,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7205 u98 98),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u12 Z522 12),(R Z5067 u14 14),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1555 29),Z5537,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2522,(R Z6412 u98 98),Z2522,Z2522⟩,⟨Z3382,(R Z7545 u64 64),Z3382,Z3382⟩⟩,⟨⟨Z927,(R Z5162 u14 14),Z927,Z927⟩,⟨Z1828,Z5696,Z1828,Z1828⟩,⟨Z2754,Z6594,Z2754,Z2754⟩,⟨Z3762,(R Z7802 u64 64),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4274 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u56 (R u24 Z1210 24) 56),Z5298,(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨Z2236,Z6004,Z2236,Z2236⟩,⟨Z3029,Z6863,Z3029,Z3029⟩⟩,⟨⟨Z298,Z4547,Z298,Z298⟩,⟨(R (R Z1460 u76 76) u84 84),Z5426,(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u109 Z2409 109),Z6200,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3207,(R Z7321 u28 28),Z3207,Z3207⟩⟩,⟨⟨(R u12 Z567 12),(R Z5089 u14 14),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1593 93),Z5575,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2576 49),(R Z6498 u28 28),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3496,(R Z7611 u64 64),Z3496,Z3496⟩⟩,⟨⟨Z981,(R Z5197 u84 84),Z981,Z981⟩,⟨Z1854,(R (R Z5727 u39 39) u103 103),Z1854,Z1854⟩,⟨Z2828,(R Z6626 u64 64),Z2828,Z2828⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4350,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1327,(R Z5325 u84 84),Z1327,Z1327⟩,⟨(R u106 Z2271 106),Z6038,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3050,Z6955,Z3050,Z3050⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4604,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u93 Z1486 93),Z5468,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u80 Z2474 80),Z6260,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3294,Z7492,Z3294,Z3294⟩⟩,⟨⟨Z724,(R Z5112 u14 14),Z724,Z724⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5622,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2614 113),(R Z6528 u28 28),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3596,(R Z7705 u28 28),Z3596,Z3596⟩⟩,⟨⟨(R u24 Z1008 24),Z5222,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1936,(R (R Z5767 u39 39) u103 103),Z1936,Z1936⟩,⟨(R u56 (R u24 Z2859 24) 56),Z6664,(R u56 (R u24 Z2859 24) 56),(R u56 (R u24 Z2859 24) 56)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4410,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1354,(R Z5361 u84 84),Z1354,Z1354⟩,⟨(R u109 Z2317 109),Z6086,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3087,Z7090,Z3087,Z3087⟩⟩,⟨⟨(R u65 Z447 65),Z4698,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1504 29),Z5507,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2505 49),Z6366,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3325,(R Z7525 u98 98),Z3325,Z3325⟩⟩,⟨⟨(R u80 Z819 80),(R Z5133 u14 14),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1811,Z5662,Z1811,Z1811⟩,⟨(R (R Z2680 u84 84) u120 120),(R Z6558 u98 98),(R (R Z2680 u84 84) u120 120),(R (R Z2680 u84 84) u120 120)⟩,⟨Z3645,(R (R Z7740 u64 64) u98 98),Z3645,Z3645⟩⟩,⟨⟨Z1128,Z5246,Z1128,Z1128⟩,⟨(R u56 Z2044 56),(R (R Z5826 u39 39) u103 103),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z2976,(R Z6700 u64 64),Z2976,Z2976⟩,(R Z4166 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4246,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1192,Z5274,Z1192,Z1192⟩,⟨Z2189,Z5974,Z2189,Z2189⟩,⟨Z3006,(R Z6839 u98 98),Z3006,Z3006⟩⟩,⟨⟨Z282,Z4494,Z282,Z282⟩,⟨Z1404,(R (R (R Z5391 u39 39) u84 84) u103 103),Z1404,Z1404⟩,⟨(R u109 (R u106 Z2361 106) 109),Z6148,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7240 u28 28),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z550,(R Z5072 u14 14),Z550,Z550⟩,⟨(R u29 Z1565 29),(R (R Z5543 u39 39) u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2528 49),Z6420,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3433,(R Z7551 u64 64),Z3433,Z3433⟩⟩,⟨⟨(R Z931 u84 84),(R (R (R Z5167 u14 14) u39 39) u103 103),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1832,Z5708,Z1832,Z1832⟩,⟨Z2777,Z6602,Z2777,Z2777⟩,⟨Z3767,Z7808,Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4284 u39 39) u84 84) u103 103),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u56 (R u24 Z1219 24) 56),Z5305,(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨Z2240,Z6012,Z2240,Z2240⟩,⟨Z3033,(R Z6873 u64 64),Z3033,Z3033⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R (R Z4559 u39 39) u103 103),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R (R Z1465 u76 76) u84 84),Z5443,(R (R Z1465 u76 76) u84 84),(R (R Z1465 u76 76) u84 84)⟩,⟨(R u109 Z2424 109),Z6208,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R Z3232 u64 64),(R Z7345 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R Z5094 u14 14) u39 39) u103 103),(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5584,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2586 49),(R Z6506 u28 28),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3505,Z7620,Z3505,Z3505⟩⟩,⟨⟨(R Z985 u84 84),(R Z5206 u84 84),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1864,Z5738,Z1864,Z1864⟩,⟨(R (R Z2836 u103 103) u120 120),Z6634,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4364,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1333 u28 28),(R Z5329 u84 84),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u106 Z2280 106),Z6052,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3060,(R (R Z6991 u28 28) u64 64),Z3060,Z3060⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),(R (R Z4627 u39 39) u103 103),(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨(R u93 Z1490 93),Z5476,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u80 Z2479 80),Z6272,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3306,Z7498,Z3306,Z3306⟩⟩,⟨⟨(R Z748 u16 16),(R Z5116 u14 14),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1733 u42 42),(R (R Z5629 u39 39) u103 103),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨Z2628,(R Z6534 u98 98),Z2628,Z2628⟩,⟨Z3616,(R Z7714 u28 28),Z3616,Z3616⟩⟩,⟨⟨(R u93 Z1070 93),Z5229,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1948,(R (R Z5790 u39 39) u103 103),Z1948,Z1948⟩,⟨(R u113 Z2921 113),(R Z6672 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3886⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4428,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1358,(R (R (R Z5365 u39 39) u84 84) u103 103),Z1358,Z1358⟩,⟨(R u109 Z2321 109),Z6094,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3091,(R Z7094 u64 64),Z3091,Z3091⟩⟩,⟨⟨(R u106 Z495 106),Z4722,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u93 Z1527 93),(R (R Z5513 u39 39) u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2509 113),Z6374,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3331,Z7532,Z3331,Z3331⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5139 u14 14),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1815,Z5670,Z1815,Z1815⟩,⟨(R u113 Z2714 113),Z6570,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3672,(R (R Z7753 u64 64) u98 98),Z3672,Z3672⟩⟩,⟨⟨(R Z1143 u88 88),(R (R Z5250 u39 39) u103 103),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u72 Z2074 72),(R (R Z5836 u39 39) u103 103),(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨Z2983,Z6742,Z2983,Z2983⟩,(R Z4190 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4254 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1197 u88 88),Z5282,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2209,(R Z5988 u28 28),Z2209,Z2209⟩,⟨Z3018,(R (R Z6847 u64 64) u98 98),Z3018,Z3018⟩⟩,⟨⟨(R u72 Z286 72),Z4510,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1409,(R (R (R Z5396 u39 39) u84 84) u103 103),Z1409,Z1409⟩,⟨(R u109 Z2365 109),Z6162,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R Z3180 u64 64),(R Z7309 u28 28),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z556,(R (R Z5079 u14 14) u84 84),Z556,Z556⟩,⟨(R u29 Z1569 29),Z5554,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2532 49),Z6430,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3460,Z7559,Z3460,Z3460⟩⟩,⟨⟨Z936,(R Z5181 u14 14),Z936,Z936⟩,⟨Z1836,Z5715,Z1836,Z1836⟩,⟨(R Z2781 u120 120),Z6610,(R Z2781 u120 120),(R Z2781 u120 120)⟩,⟨Z3794,(R Z7822 u64 64),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4316,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1281 93),(R Z5313 u84 84),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2248,Z6020,Z2248,Z2248⟩,⟨Z3038,Z6918,Z3038,Z3038⟩⟩,⟨⟨(R u72 Z329 72),Z4578,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u29 Z1472 29),Z5455,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R Z2457 u16 16),Z6220,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3242,(R (R Z7352 u28 28) u64 64),Z3242,Z3242⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5101 u14 14),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u80 Z1644 80),Z5598,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u49 Z2590 49),(R Z6514 u28 28),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3547,(R (R Z7688 u28 28) u98 98),Z3547,Z3547⟩⟩,⟨⟨Z992,Z5210,Z992,Z992⟩,⟨(R Z1868 u98 98),Z5745,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R u56 Z2843 56),Z6648,(R u56 Z2843 56),(R u56 Z2843 56)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4374,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1342,(R Z5335 u84 84),Z1342,Z1342⟩,⟨(R u45 Z2298 45),Z6066,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R (R Z3078 u28 28) u64 64),Z7029,(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),(R (R Z4638 u39 39) u103 103),(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨(R u93 Z1494 93),(R (R Z5482 u39 39) u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2490 49),Z6286,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3313,(R Z7514 u28 28),Z3313,Z3313⟩⟩,⟨⟨(R u80 Z758 80),(R Z5124 u14 14),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R Z1737 u42 42),Z5641,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2652,(R Z6542 u98 98),Z2652,Z2652⟩,⟨Z3632,(R Z7725 u28 28),Z3632,Z3632⟩⟩,⟨⟨(R u93 Z1083 93),Z5234,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1972 u98 98),Z5804,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨Z2942,Z6680,Z2942,Z2942⟩,(R Z4130 u14 14)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4440 u39 39) u103 103),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1378,(R (R (R Z5374 u39 39) u84 84) u103 103),Z1378,Z1378⟩,⟨(R u109 Z2325 109),Z6114,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3095,(R (R Z7127 u28 28) u64 64),Z3095,Z3095⟩⟩,⟨⟨(R u106 Z505 106),(R (R Z5057 u14 14) u84 84),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u93 Z1531 93),Z5522,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2513 113),Z6384,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3351,Z7537,Z3351,Z3351⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5148 u14 14),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1820,Z5677,Z1820,Z1820⟩,⟨Z2734,Z6578,Z2734,Z2734⟩,⟨Z3724,(R Z7775 u64 64),Z3724,Z3724⟩⟩,⟨⟨(R Z1147 u88 88),Z5256,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 (R u106 Z2116 106) 109),Z5856,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨Z2987,Z6799,Z2987,Z2987⟩,Z4202⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4220,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u24 Z1154 24),Z5262,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u106 Z2178 106),Z5954,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u106 Z2992 106),Z6815,(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),Z4463,(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨Z1391,(R Z5381 u84 84),Z1391,Z1391⟩,⟨(R u45 Z2332 45),(R Z6130 u98 98),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3100,Z7165,Z3100,Z3100⟩⟩,⟨⟨(R u12 Z517 12),(R Z5062 u14 14),(R u12 Z517 12),(R u12 Z517 12)⟩,⟨(R u93 Z1536 93),Z5533,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2518 113),(R Z6406 u28 28),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3372,Z7542,Z3372,Z3372⟩⟩,⟨⟨Z907,(R Z5155 u14 14),Z907,Z907⟩,⟨Z1825,(R (R Z5684 u39 39) u103 103),Z1825,Z1825⟩,⟨(R u56 Z2749 56),Z6588,(R u56 Z2749 56),(R u56 Z2749 56)⟩,⟨Z3759,Z7797,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4262 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u56 (R u24 Z1205 24) 56),(R (R Z5289 u39 39) u103 103),(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨Z2224,Z5998,Z2224,Z2224⟩,⟨Z3025,(R Z6855 u64 64),Z3025,Z3025⟩⟩,⟨⟨Z291,(R (R Z4524 u39 39) u103 103),Z291,Z291⟩,⟨Z1443,(R Z5417 u84 84),Z1443,Z1443⟩,⟨(R u45 Z2394 45),(R Z6192 u28 28),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3199,Z7316,Z3199,Z3199⟩⟩,⟨⟨(R Z561 u76 76),(R (R Z5086 u14 14) u84 84),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1590 93),(R (R Z5564 u39 39) u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2555 113),(R Z6448 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3489,Z7605,Z3489,Z3489⟩⟩,⟨⟨Z962,(R Z5194 u84 84),Z962,Z962⟩,⟨Z1851,Z5723,Z1851,Z1851⟩,⟨(R Z2786 u120 120),Z6620,(R Z2786 u120 120),(R Z2786 u120 120)⟩,⟨Z3842,Z7844,Z3842,Z3842⟩⟩⟩,⟨⟨⟨Z88,Z4336,Z88,Z88⟩,⟨Z1304,(R (R (R Z5319 u39 39) u84 84) u103 103),Z1304,Z1304⟩,⟨(R u12 Z2261 12),Z6030,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3047,Z6951,Z3047,Z3047⟩⟩,⟨⟨Z343,(R (R Z4591 u39 39) u103 103),Z343,Z343⟩,⟨(R u29 Z1483 29),Z5464,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u80 Z2468 80),(R Z6250 u28 28),(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3263,(R Z7397 u64 64),Z3263,Z3263⟩⟩,⟨⟨(R u80 Z708 80),(R (R (R Z5107 u14 14) u39 39) u103 103),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5609 u39 39) u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2605 113),(R Z6524 u28 28),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3575,(R Z7699 u28 28),Z3575,Z3575⟩⟩,⟨⟨(R u24 Z1001 24),Z5219,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u109 Z1917 109),(R (R Z5762 u39 39) u103 103),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u56 Z2852 56),Z6658,(R u56 Z2852 56),(R u56 Z2852 56)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4388,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1349,(R Z5353 u84 84),Z1349,Z1349⟩,⟨(R u109 Z2314 109),Z6080,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3084,Z7086,Z3084,Z3084⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4648 u39 39) u103 103),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1499 93),Z5497,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2497 49),(R Z6358 u28 28),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3318,(R Z7522 u98 98),Z3318,Z3318⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R Z5129 u14 14),(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R Z1791 u39 39),Z5658,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R (R Z2677 u84 84) u120 120),(R Z6552 u98 98),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩,⟨Z3641,(R Z7733 u98 98),Z3641,Z3641⟩⟩,⟨⟨(R u24 Z1108 24),Z5241,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z2030,Z5816,Z2030,Z2030⟩,⟨(R Z2972 u42 42),Z6692,(R Z2972 u42 42),(R Z2972 u42 42)⟩,(R (R (R Z4158 u14 14) u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4234,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1167,Z5267,Z1167,Z1167⟩,⟨(R u106 (R Z2186 u98 98) 106),Z5962,(R u106 (R Z2186 u98 98) 106),(R u106 (R Z2186 u98 98) 106)⟩,⟨Z3002,(R Z6832 u28 28),Z3002,Z3002⟩⟩,⟨⟨(R u72 Z275 72),Z4472,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1400,(R Z5387 u84 84),Z1400,Z1400⟩,⟨(R u109 Z2358 109),Z6140,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7206,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z524,(R Z5068 u14 14),Z524,Z524⟩,⟨(R u29 Z1556 29),Z5539,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2524 49),Z6414,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3384,Z7546,Z3384,Z3384⟩⟩,⟨⟨Z928,(R Z5163 u14 14),Z928,Z928⟩,⟨Z1829,Z5697,Z1829,Z1829⟩,⟨Z2768,Z6596,Z2768,Z2768⟩,⟨Z3763,Z7803,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4277 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u24 Z1212 24),Z5300,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2237,Z6006,Z2237,Z2237⟩,⟨Z3030,Z6864,Z3030,Z3030⟩⟩,⟨⟨Z300,Z4551,Z300,Z300⟩,⟨(R Z1462 u76 76),Z5429,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u109 Z2411 109),Z6202,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3208,Z7330,Z3208,Z3208⟩⟩,⟨⟨(R u12 Z569 12),(R Z5090 u14 14),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u93 Z1594 93),Z5578,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2577 49),(R Z6500 u28 28),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3498,Z7612,Z3498,Z3498⟩⟩,⟨⟨Z982,(R Z5198 u84 84),Z982,Z982⟩,⟨Z1861,(R (R Z5729 u39 39) u103 103),Z1861,Z1861⟩,⟨Z2831,(R Z6628 u64 64),Z2831,Z2831⟩,Z3855⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4358,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1328 u28 28),(R Z5326 u84 84),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2274,Z6046,Z2274,Z2274⟩,⟨Z3051,Z6956,Z3051,Z3051⟩⟩,⟨⟨(R u72 Z383 72),Z4615,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u93 Z1487 93),Z5471,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u80 Z2476 80),Z6262,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3296,Z7493,Z3296,Z3296⟩⟩,⟨⟨(R Z745 u16 16),(R Z5113 u14 14),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5623,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2615 113),(R (R Z6529 u28 28) u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3613,(R Z7706 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R Z1013 u28 28),Z5224,(R Z1013 u28 28),(R Z1013 u28 28)⟩,⟨Z1937,Z5776,Z1937,Z1937⟩,⟨(R (R u56 Z2861 56) u64 64),Z6666,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4414,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1355,(R Z5362 u84 84),Z1355,Z1355⟩,⟨(R u109 Z2318 109),Z6088,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3088,Z7091,Z3088,Z3088⟩⟩,⟨⟨Z455,Z4702,Z455,Z455⟩,⟨(R u29 Z1505 29),Z5508,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2506 113),Z6368,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3326,(R Z7529 u98 98),Z3326,Z3326⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R Z5135 u14 14),(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R Z1812 u103 103),(R (R Z5664 u39 39) u103 103),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2681,(R Z6562 u98 98),Z2681,Z2681⟩,⟨Z3647,(R Z7741 u98 98),Z3647,Z3647⟩⟩,⟨⟨Z1139,Z5247,Z1139,Z1139⟩,⟨(R u56 Z2047 56),(R (R Z5827 u39 39) u103 103),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u106 Z2978 106),(R Z6708 u64 64),(R u106 Z2978 106),(R u106 Z2978 106)⟩,(R Z4171 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4247,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1193,Z5275,Z1193,Z1193⟩,⟨Z2197,Z5978,Z2197,Z2197⟩,⟨Z3009,(R Z6840 u98 98),Z3009,Z3009⟩⟩,⟨⟨Z283,Z4502,Z283,Z283⟩,⟨Z1406,(R (R (R Z5392 u39 39) u84 84) u103 103),Z1406,Z1406⟩,⟨(R u109 (R u106 Z2362 106) 109),Z6150,(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7247 u28 28) u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z551,(R (R Z5074 u14 14) u84 84),Z551,Z551⟩,⟨(R u29 Z1566 29),Z5548,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2529 49),Z6422,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3434,Z7553,Z3434,Z3434⟩⟩,⟨⟨(R Z932 u84 84),(R (R (R Z5169 u14 14) u39 39) u103 103),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1833,(R (R Z5709 u39 39) u103 103),Z1833,Z1833⟩,⟨Z2778,Z6604,Z2778,Z2778⟩,⟨Z3771,Z7810,Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4292 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u24 (R Z1222 u8 8) 24),Z5310,(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨Z2241,Z6014,Z2241,Z2241⟩,⟨Z3034,Z6876,Z3034,Z3034⟩⟩,⟨⟨(R (R Z324 u8 8) u39 39),(R (R Z4560 u39 39) u103 103),(R (R Z324 u8 8) u39 39),(R (R Z324 u8 8) u39 39)⟩,⟨(R u29 Z1468 29),Z5445,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R Z2433 u103 103),Z6210,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨(R Z3234 u64 64),(R Z7346 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),(R Z5096 u14 14),(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R u80 Z1638 80),Z5586,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u49 Z2587 49),(R Z6508 u28 28),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3506,(R Z7622 u64 64),Z3506,Z3506⟩⟩,⟨⟨(R Z986 u84 84),(R Z5207 u84 84),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R Z1865 u98 98),Z5740,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R (R Z2837 u103 103) u120 120),Z6638,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4366,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1335,(R Z5330 u84 84),Z1335,Z1335⟩,⟨(R u106 Z2282 106),(R Z6058 u28 28),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3066,Z7009,Z3066,Z3066⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R (R Z4628 u39 39) u103 103),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u93 Z1491 93),Z5478,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u80 Z2480 80),Z6274,(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3309,(R Z7500 u64 64),Z3309,Z3309⟩⟩,⟨⟨Z750,(R Z5118 u14 14),Z750,Z750⟩,⟨(R Z1734 u42 42),(R (R Z5630 u39 39) u103 103),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u56 Z2641 56),(R Z6536 u98 98),(R u56 Z2641 56),(R u56 Z2641 56)⟩,⟨Z3618,(R Z7716 u28 28),Z3618,Z3618⟩⟩,⟨⟨(R u93 Z1076 93),Z5230,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1953,(R (R Z5793 u39 39) u103 103),Z1953,Z1953⟩,⟨(R u113 Z2933 113),Z6674,(R u113 Z2933 113),(R u113 Z2933 113)⟩,(R Z4122 u14 14)⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4432,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1359,(R Z5367 u84 84),Z1359,Z1359⟩,⟨(R u109 Z2322 109),(R Z6100 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3092,Z7101,Z3092,Z3092⟩⟩,⟨⟨Z502,Z4726,Z502,Z502⟩,⟨(R u93 Z1528 93),Z5516,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2510 113),Z6378,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3333,Z7533,Z3333,Z3333⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z5140 u14 14) u39 39) u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1817 u103 103),Z5671,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2719 113),Z6572,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3716,(R (R Z7758 u64 64) u98 98),Z3716,Z3716⟩⟩,⟨⟨(R Z1144 u88 88),Z5252,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R (R Z2077 u103 103) u120 120),(R (R Z5837 u39 39) u103 103),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u106 Z2984 106),(R Z6768 u28 28),(R u106 Z2984 106),(R u106 Z2984 106)⟩,(R Z4192 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4256 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1198 u88 88),Z5283,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2211,(R Z5990 u98 98),Z2211,Z2211⟩,⟨Z3020,Z6848,Z3020,Z3020⟩⟩,⟨⟨(R u72 Z287 72),Z4516,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1410,(R Z5403 u84 84),Z1410,Z1410⟩,⟨Z2382,(R Z6168 u64 64),Z2382,Z2382⟩,⟨(R Z3181 u64 64),(R Z7310 u98 98),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z557,(R (R (R (R Z5080 u14 14) u39 39) u84 84) u103 103),Z557,Z557⟩,⟨(R u93 Z1580 93),Z5557,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2549 113),Z6434,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3462,Z7564,Z3462,Z3462⟩⟩,⟨⟨Z941,(R Z5190 u14 14),Z941,Z941⟩,⟨Z1837,(R (R Z5717 u39 39) u103 103),Z1837,Z1837⟩,⟨(R Z2782 u120 120),Z6612,(R Z2782 u120 120),(R Z2782 u120 120)⟩,⟨Z3799,Z7825,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4318,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1286 93),(R Z5314 u84 84),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u12 Z2249 12),Z6022,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3042,Z6946,Z3042,Z3042⟩⟩,⟨⟨(R u72 Z331 72),Z4580,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u29 Z1473 29),(R (R Z5456 u39 39) u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6226,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3258,(R Z7376 u64 64),Z3258,Z3258⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z5102 u14 14),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1645,Z5599,Z1645,Z1645⟩,⟨(R u49 Z2591 49),(R Z6516 u28 28),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3564,(R (R Z7690 u28 28) u98 98),Z3564,Z3564⟩⟩,⟨⟨Z993,Z5211,Z993,Z993⟩,⟨Z1869,Z5750,Z1869,Z1869⟩,⟨(R u56 (R u24 Z2844 24) 56),(R Z6650 u64 64),(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4381,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1344,(R Z5338 u84 84),Z1344,Z1344⟩,⟨(R u45 Z2301 45),Z6068,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3079,Z7054,Z3079,Z3079⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),(R (R Z4639 u39 39) u103 103),(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R u93 Z1495 93),(R (R Z5483 u39 39) u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2492 49),Z6288,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R Z3314 u120 120),(R Z7515 u28 28),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩,⟨⟨Z776,(R Z5125 u14 14),Z776,Z776⟩,⟨Z1765,Z5645,Z1765,Z1765⟩,⟨Z2662,(R Z6544 u98 98),Z2662,Z2662⟩,⟨Z3633,(R (R Z7726 u28 28) u64 64),Z3633,Z3633⟩⟩,⟨⟨Z1095,Z5235,Z1095,Z1095⟩,⟨(R Z1973 u98 98),Z5805,(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨Z2946,Z6682,Z2946,Z2946⟩,(R Z4134 u14 14)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4445,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1380,(R Z5376 u84 84),Z1380,Z1380⟩,⟨(R u109 Z2326 109),Z6118,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3096,Z7145,Z3096,Z3096⟩⟩,⟨⟨(R Z506 u76 76),(R Z5058 u14 14),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u93 Z1532 93),(R (R Z5524 u39 39) u103 103),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2514 113),Z6386,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3352,(R Z7538 u64 64),Z3352,Z3352⟩⟩,⟨⟨Z883,(R (R (R Z5149 u14 14) u39 39) u103 103),Z883,Z883⟩,⟨Z1821,Z5678,Z1821,Z1821⟩,⟨(R u56 Z2736 56),Z6580,(R u56 Z2736 56),(R u56 Z2736 56)⟩,⟨Z3733,Z7776,Z3733,Z3733⟩⟩,⟨⟨Z1148,Z5257,Z1148,Z1148⟩,⟨(R u109 Z2121 109),Z5860,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u106 Z2988 106),Z6803,(R u106 Z2988 106),(R u106 Z2988 106)⟩,Z4204⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32146 ok32146)
