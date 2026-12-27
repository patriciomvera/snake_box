import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s20491 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 112162400469046) (lf 155653) (lf 155653)) (node (lf 61026184060967) (lf 936849886690279432) (lf 61026184060967) (lf 61026184060967)) (lf 102762089264516544363790356) (lf 2072827)) (node (node (lf 24740957888523) (lf 1130534357749841932) (lf 24740957888523) (lf 24740957888523)) (node (lf 9002857885867424645268) (lf 7969885242734605287460) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 1827019) (lf 3326247)) (node (node (lf 5838725143) (lf 1130500274633703462) (lf 5838725143) (lf 5838725143)) (node (lf 12684992669) (lf 9076897092324469669996) (lf 12684992669) (lf 12684992669)) (lf 1990891) (lf 3506557)) (node (node (lf 125905692565637) (lf 129752774836292) (lf 125905692565637) (lf 125905692565637)) (lf 57729796874249) (lf 1067481769849749676) (lf 112163608428616))) (node (node (node (lf 9463472261) (lf 698136016694919176) (lf 9463472261) (lf 9463472261)) (node (lf 131403384971407) (lf 6051207674188580175886) (lf 131403384971407) (lf 131403384971407)) (lf 119311441748167) (lf 14093884496544365527102)) (node (node (lf 918828892453707914) (lf 1071941932995690510) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 100617327796375) (lf 9076861023945032040484) (lf 100617327796375) (lf 100617327796375)) (lf 6241820701) (lf 3547567)) (node (node (lf 1543675913) (lf 1130534359494672422) (lf 1543675913) (lf 1543675913)) (lf 12819292335) (lf 7449944167) (lf 138548935098396)) (node (node (lf 126456052375686) (lf 1130522267685158992) (lf 126456052375686) (lf 126456052375686)) (lf 8560262142083443769480) (lf 16443662515) (lf 138553498501216))) (node (node (node (lf 4764917767) (lf 1130512367248523272) (lf 4764917767) (lf 4764917767)) (node (lf 11879694508) (lf 7674584206371291693076) (lf 11879694508) (lf 11879694508)) (lf 1777753) (lf 3187075)) (node (node (lf 1204243) (lf 738675561106538518) (lf 1204243) (lf 1204243)) (node (lf 516147) (lf 972878686393663536) (lf 516147) (lf 516147)) (lf 6510338079) (lf 3359063)) (node (node (lf 51129237020685) (lf 1130531061630828592) (lf 51129237020685) (lf 51129237020685)) (lf 12953559225) (lf 16577781959) (lf 109962706092076)) (node (node (lf 15772000427) (lf 1130537661385048152) (lf 15772000427) (lf 15772000427)) (lf 8707854109071898132620) (lf 134705544077493) (lf 7895981169550786134046))) (node (node (node (lf 598025) (lf 698139315498287116) (lf 598025) (lf 598025)) (node (lf 101716973740181) (lf 7969741127546529169444) (lf 101716973740181) (lf 101716973740181)) (lf 123159866687700) (lf 3244303)) (node (node (lf 99516339626131) (lf 891802890870751259) (lf 99516339626131) (lf 99516339626131)) (node (lf 9224227824150015983770) (lf 1107999869891428432) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 1585320401323098192) (lf 3309933)) (node (node (lf 12953313437) (lf 127555698122856) (lf 12953313437) (lf 12953313437)) (lf 126457260597382) (lf 15772246187) (lf 139649654702126)) (node (node (lf 130303739125901) (lf 1130537662861443182) (lf 130303739125901) (lf 130303739125901)) (lf 14027423944) (lf 140204310192311) (lf 9371864818334892130348)))) (node (node (node (node (lf 1138821) (lf 138551351017536) (lf 1138821) (lf 1138821)) (node (lf 61026049777679) (lf 7674737322161552801800) (lf 61026049777679) (lf 61026049777679)) (lf 1098999269854716114) (lf 2072701)) (node (node (lf 9887797121270128132100) (lf 747682759824424974) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 11437512780695877238806) (lf 9002902910864219226148) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 2056403) (lf 3424565)) (node (node (lf 100615985488019) (lf 137999849914406) (lf 100615985488019) (lf 100615985488019)) (lf 4362592303) (lf 7047258181) (lf 3408255)) (node (node (lf 125355869642884) (lf 138005219033156) (lf 125355869642884) (lf 125355869642884)) (lf 114912455614601) (lf 8523735087) (lf 116561923440716))) (node (node (node (lf 11074117765) (lf 1130485978969063432) (lf 11074117765) (lf 11074117765)) (node (lf 8781505959783715651750) (lf 738668408778031118) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 122610110881943) (lf 9408965512754617893054)) (node (node (lf 2080497675) (lf 747682760227078164) (lf 2080497675) (lf 2080497675)) (node (lf 9076653869361651925158) (lf 7969786164642314584102) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 15101305045) (lf 3293509)) (node (node (lf 1261056275651919880) (lf 1130538757541249062) (lf 1261056275651919880) (lf 1261056275651919880)) (lf 17114325167) (lf 7986864231) (lf 98966650126366)) (node (node (lf 7046750245) (lf 1130533262801600592) (lf 7046750245) (lf 7046750245)) (lf 13758980235) (lf 2007157) (lf 139654889193596))) (node (node (node (lf 11208302727) (lf 1130522262853320712) (lf 11208302727) (lf 11208302727)) (node (lf 3691421747) (lf 7305649325995941199894) (lf 3691421747) (lf 3691421747)) (lf 6510288983) (lf 3326211)) (node (node (lf 10134659219) (lf 1044920335768289302) (lf 10134659219) (lf 10134659219)) (node (lf 1548443) (lf 972874282441408560) (lf 1548443) (lf 1548443)) (lf 778271) (lf 3318163)) (node (node (lf 14832345237) (lf 1130534360165761072) (lf 14832345237) (lf 14832345237)) (lf 1581241) (lf 860233) (lf 1409068)) (node (node (lf 1417261) (lf 1071984265065775208) (lf 1417261) (lf 1417261)) (lf 7449747527) (lf 2023543) (lf 116558836432926))) (node (node (node (lf 109960357789828) (lf 792718755963994124) (lf 109960357789828) (lf 109960357789828)) (node (lf 134702322573461) (lf 7305703376888051138596) (lf 134702322573461) (lf 134702322573461)) (lf 761939) (lf 3490077)) (node (node (lf 117108525670533) (lf 936838892849070116) (lf 117108525670533) (lf 117108525670533)) (node (lf 8389140541) (lf 972891874627551300) (lf 8389140541) (lf 8389140541)) (lf 15101272273) (lf 3277175)) (node (node (lf 12886196380) (lf 130854233006190) (lf 12886196380) (lf 12886196380)) (lf 48933166964805) (lf 68726792233005) (lf 1474612)) (node (node (lf 103915728511117) (lf 828744803935240200) (lf 103915728511117) (lf 103915728511117)) (lf 5839167571) (lf 1144050111280234678) (lf 7527172397661583638574)))) (node (node (node (node (lf 1204363) (lf 117661166649416) (lf 1204363) (lf 1204363)) (node (lf 131403519221931) (lf 9076770936559321677832) (lf 131403519221931) (lf 131403519221931)) (lf 1098999269653364884) (lf 114852565098911132447113276)) (node (node (lf 112711552835723) (lf 101165472792590) (lf 112711552835723) (lf 112711552835723)) (node (lf 101717107957911) (lf 8707800041680603316260) (lf 101717107957911) (lf 101717107957911)) (lf 9224371956932425629850) (lf 3391803)) (node (node (lf 118208171532423) (lf 1130517866820010022) (lf 118208171532423) (lf 118208171532423)) (lf 4228309023) (lf 6778560549) (lf 86871887822876)) (node (node (lf 10847144912193109417990) (lf 1130522267014070342) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 128107668971721) (lf 1144045712696983726) (lf 138552156323916))) (node (node (node (lf 1006706695) (lf 1130494775062216712) (lf 1006706695) (lf 1006706695)) (node (lf 8781505959233624260750) (lf 8560027918612425900046) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 118211661586583) (lf 16980385985)) (node (node (lf 96217938911371) (lf 1130512368053829652) (lf 96217938911371) (lf 96217938911371)) (node (lf 9076653868811560468630) (lf 1044936279760633894) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 16980353237) (lf 3260743)) (node (node (lf 237595) (lf 138000521003056) (lf 237595) (lf 237595)) (lf 1441187619047702576) (lf 6912794663) (lf 116558836432926)) (node (node (lf 3288637449) (lf 1130537660848177232) (lf 3288637449) (lf 3288637449)) (lf 59928820162629) (lf 7852433461) (lf 7822320292945868685340))) (node (node (node (lf 13355835527) (lf 1130533257969762312) (lf 13355835527) (lf 13355835527)) (node (lf 12282388627) (lf 828759098526138390) (lf 12282388627) (lf 12282388627)) (lf 5973385289) (lf 3482023)) (node (node (lf 7748434236364146507923) (lf 747687708499165220) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564827) (lf 8560262124484747264048) (lf 1564827) (lf 1564827)) (lf 14967038111) (lf 3490145)) (node (node (lf 10551960965571011592206) (lf 1130538758212337712) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 11953940561512800755716) (lf 128108541542600) (lf 100067235512366)) (node (node (lf 59927477723173) (lf 1130538761970434152) (lf 59927477723173) (lf 59927477723173)) (lf 7449665551) (lf 8523800631) (lf 7822230229749414133804))) (node (node (node (lf 1006739467) (lf 1130512367516958732) (lf 1006739467) (lf 1006739467)) (node (lf 134702591025317) (lf 891813892295540772) (lf 134702591025317) (lf 134702591025317)) (lf 680011) (lf 3440927)) (node (node (lf 954848892909928580) (lf 1130531060825522212) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4094009373) (lf 8560226107782356140102) (lf 4094009373) (lf 4094009373)) (lf 843877) (lf 3506553)) (node (node (lf 15033958556) (lf 108862053597252) (lf 15033958556) (lf 15033958556)) (lf 48933166964745) (lf 139104127639725) (lf 1490998)) (node (node (lf 6936768500368374268044) (lf 7969732104954111623176) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 16309215443) (lf 7986913369) (lf 112161863598126)))) (node (node (node (node (lf 4630585349) (lf 138552693194836) (lf 4630585349) (lf 4630585349)) (node (lf 131404458762415) (lf 7674584201973245181964) (lf 131404458762415) (lf 131404458762415)) (lf 48934106488855) (lf 139104664527037)) (node (node (lf 112711552966797) (lf 1130517865209397262) (lf 112711552966797) (lf 112711552966797)) (node (lf 135802505339063) (lf 8560262117887677497380) (lf 135802505339063) (lf 135802505339063)) (lf 8389402717) (lf 3408193)) (node (node (lf 963857191810515078) (lf 1130531060959739942) (lf 963857191810515078) (lf 963857191810515078)) (lf 8523341855) (lf 16443613413) (lf 105563585773596)) (node (node (lf 127005875298439) (lf 1130533262130511942) (lf 127005875298439) (lf 127005875298439)) (lf 1044953874766045382) (lf 1144045712696983726) (lf 123159664394326))) (node (node (node (lf 1543626759) (lf 138001058430984) (lf 1543626759) (lf 1543626759)) (node (lf 4362477613) (lf 9076536752677232869390) (lf 4362477613) (lf 4362477613)) (lf 9076798002144061571222) (lf 139654889996480)) (node (node (lf 95667109314694) (lf 1130531059751780372) (lf 95667109314694) (lf 95667109314694)) (node (lf 12886417590) (lf 9076861025044543668262) (lf 12886417590) (lf 12886417590)) (lf 16980353181) (lf 3178833)) (node (node (lf 1269907) (lf 1130517867491098672) (lf 1269907) (lf 1269907)) (lf 12953575609) (lf 15638257831) (lf 139648580960286)) (node (node (lf 1400875) (lf 1130531064315183192) (lf 1400875) (lf 1400875)) (lf 114912724082829) (lf 134706483601589) (lf 117658213859356))) (node (node (node (lf 7305658333200028598407) (lf 1130537656016338952) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 64324987297813) (lf 9076861016248450646038) (lf 64324987297813) (lf 64324987297813)) (lf 123709622509781) (lf 3178765)) (node (node (lf 3557007381) (lf 101166076878884) (lf 3557007381) (lf 3557007381)) (node (lf 2056371) (lf 9076861030542101807152) (lf 2056371) (lf 2056371)) (lf 12986944728738600517712) (lf 3195235)) (node (node (lf 12819095703) (lf 114361558589520) (lf 12819095703) (lf 12819095703)) (lf 12027736550504451858438) (lf 16040960235) (lf 117659421818926)) (node (node (lf 97318390292645) (lf 1130537662727225452) (lf 97318390292645) (lf 97318390292645)) (lf 6510223433) (lf 140204310421719) (lf 7896107278036934131756))) (node (node (node (lf 11476787339) (lf 1044920335097200652) (lf 11476787339) (lf 11476787339)) (node (lf 9002857885867424759972) (lf 891802890871013412) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 1810635) (lf 3326245)) (node (node (lf 1237015) (lf 1130534359360454692) (lf 1237015) (lf 1237015)) (node (lf 12953559213) (lf 9076861048134287851600) (lf 12953559213) (lf 12953559213)) (lf 1925349) (lf 3375485)) (node (node (lf 55528894341157) (lf 118757658394692) (lf 55528894341157) (lf 55528894341157)) (lf 44535120437257) (lf 130307497500845) (lf 117660629778496)) (node (node (lf 8707709974640019669132) (lf 9002758780282980319240) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 64327403610181) (lf 206716105719896) (lf 9371900848231422787630))))) (node (node (node (node (node (lf 155659) (lf 9298113876334496874550) (lf 155659) (lf 155659)) (node (lf 61026184060943) (lf 972878683709308936) (lf 61026184060943) (lf 61026184060943)) (lf 134704738771155) (lf 2089211)) (node (node (lf 42334217805837) (lf 1098963530625744908) (lf 42334217805837) (lf 42334217805837)) (node (lf 1499191) (lf 8560181053094384680996) (lf 1499191) (lf 1499191)) (lf 2056415) (lf 3391789)) (node (node (lf 5838921751) (lf 101166211096614) (lf 5838921751) (lf 5838921751)) (lf 16980091053) (lf 133056612319460) (lf 3539325)) (node (node (lf 125906229436549) (lf 130852286480452) (lf 125906229436549) (lf 125906229436549)) (lf 57730333745161) (lf 9298226494919463764140) (lf 1638472))) (node (node (node (lf 10000343173) (lf 1130481580922486792) (lf 10000343173) (lf 10000343173)) (node (lf 131404458746023) (lf 6125057700878335901710) (lf 131404458746023) (lf 131404458746023)) (lf 135804250415315) (lf 17114783983)) (node (node (lf 7527046286980775231620) (lf 1130534357884059662) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 135801968418967) (lf 9076870031144286797860) (lf 135801968418967) (lf 135801968418967)) (lf 8389369933) (lf 3178821)) (node (node (lf 5972877333) (lf 1098969578946330662) (lf 5972877333) (lf 5972877333)) (lf 12819292319) (lf 7986815079) (lf 139648446742556)) (node (node (lf 1035927981531652230) (lf 1044949473161969744) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 1044953874766045320) (lf 16577880275) (lf 139653010145376))) (node (node (node (lf 4765048839) (lf 936833943771676680) (lf 4765048839) (lf 4765048839)) (node (lf 12886352046) (lf 828759098391920660) (lf 12886352046) (lf 12886352046)) (lf 53332287348821) (lf 3195139)) (node (node (lf 1543675923) (lf 792718756635082774) (lf 1543675923) (lf 1543675923)) (node (lf 94905178124558540946620442) (lf 1044936280431722544) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 8523604055) (lf 3424599)) (node (node (lf 10478164998020038606868) (lf 1062946279485440048) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 12953559217) (lf 16577781927) (lf 112161729380396)) (node (node (lf 11745452171) (lf 1130538760896692312) (lf 11745452171) (lf 11745452171)) (lf 1062970472097464460) (lf 1135041812513980628) (lf 7379517371482252951582))) (node (node (node (lf 9195012228) (lf 738675560435449868) (lf 9195012228) (lf 9195012228)) (node (lf 134702591025331) (lf 8781397866791225835556) (lf 134702591025331) (lf 134702591025331)) (lf 123159866687688) (lf 3277079)) (node (node (lf 117108525670547) (lf 891802896575283236) (lf 117108525670547) (lf 117108525670547)) (node (lf 4362575925) (lf 1044953873154637912) (lf 4362575925) (lf 4362575925)) (lf 15101321433) (lf 3342701)) (node (node (lf 15100797085) (lf 138004280049768) (lf 15100797085) (lf 15100797085)) (lf 1035945575462789254) (lf 9224444023324234301610) (lf 105565196386356)) (node (node (lf 103915728511141) (lf 1108016360619688046) (lf 103915728511141) (lf 103915728511141)) (lf 15034097868) (lf 135805189939383) (lf 7822239238048180518958)))) (node (node (node (node (lf 1204357) (lf 7822338331533634011208) (lf 1204357) (lf 1204357)) (node (lf 91276186993368266130636814) (lf 7969885227341442498568) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (lf 990910679573217428) (lf 14020088513050675347548)) (node (node (lf 81000834017453136196747268) (lf 1130494775464869902) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 11437512784544503480342) (lf 9076689887159191650340) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 1728667) (lf 3359031)) (node (node (lf 118208171532435) (lf 891803996086911014) (lf 118208171532435) (lf 118208171532435)) (lf 4362592287) (lf 7315693637) (lf 3441023)) (node (node (lf 125356406513796) (lf 936857584546742342) (lf 125356406513796) (lf 125356406513796)) (lf 128107668906183) (lf 140203773485231) (lf 117661435084876))) (node (node (node (lf 11074183301) (lf 738675560167014408) (lf 11074183301) (lf 11074183301)) (node (lf 8781442908838841073806) (lf 7305649321597894688782) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 135804250415303) (lf 17114833121)) (node (node (lf 3154239499) (lf 792718756500865044) (lf 3154239499) (lf 3154239499)) (node (lf 9076653869361651925142) (lf 9002803832771928522790) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 15101305037) (lf 3162439)) (node (node (lf 153937533648916) (lf 101166882185264) (lf 153937533648916) (lf 153937533648916)) (lf 17114325151) (lf 7449927751) (lf 100066161770526)) (node (node (lf 3288653833) (lf 1071971070926241872) (lf 3288653833) (lf 3288653833)) (lf 128656552321162) (lf 8389566579) (lf 7527046286976412385308))) (node (node (node (lf 13355786375) (lf 1044920334828765192) (lf 13355786375) (lf 13355786375)) (node (lf 12282405043) (lf 7674584207470803320854) (lf 12282405043) (lf 12282405043)) (lf 6510288983) (lf 3350935)) (node (node (lf 12013707411) (lf 1130531059885998102) (lf 12013707411) (lf 12013707411)) (node (lf 2056381) (lf 7969885249331675054128) (lf 2056381) (lf 2056381)) (lf 8523603999) (lf 3375457)) (node (node (lf 14832345229) (lf 1098975076504469552) (lf 14832345229) (lf 14832345229)) (lf 1581233) (lf 128108541542600) (lf 138550008840236)) (node (node (lf 26941055082509) (lf 1130534363923857512) (lf 26941055082509) (lf 26941055082509)) (lf 5436399631) (lf 8523800691) (lf 139648580960286))) (node (node (node (lf 13422895238) (lf 1130500272888872972) (lf 13422895238) (lf 13422895238)) (node (lf 103916265447589) (lf 7674638258362913259556) (lf 103916265447589) (lf 103916265447589)) (lf 761931) (lf 3522845)) (node (node (lf 117110136348821) (lf 1130517866685792292) (lf 117110136348821) (lf 117110136348821)) (node (lf 4094074925) (lf 1044949469739221060) (lf 4094074925) (lf 4094074925)) (lf 15101272273) (lf 3309943)) (node (node (lf 15033680028) (lf 138004682702958) (lf 15033680028) (lf 15033680028)) (lf 57729259987013) (lf 13429788191944845590604) (lf 138550545711156)) (node (node (lf 130304812916909) (lf 7969669054559328321544) (lf 130304812916909) (lf 130304812916909)) (lf 14430150867) (lf 1112522164304265398) (lf 7896107279136445759534)))) (node (node (node (node (lf 80273610948740) (lf 9298113888429124780108) (lf 80273610948740) (lf 80273610948740)) (node (lf 105015240155303) (lf 9076861008551869251592) (lf 105015240155303) (lf 105015240155303)) (lf 1098999269854716052) (lf 16980549869)) (node (node (lf 95118293049477) (lf 85221681168398) (lf 95118293049477) (lf 95118293049477)) (node (lf 135802102669491) (lf 8781587017975575740452) (lf 135802102669491) (lf 135802102669491)) (lf 1810525) (lf 3506491)) (node (node (lf 118209782210711) (lf 972868789379727398) (lf 118209782210711) (lf 118209782210711)) (lf 8523341879) (lf 15906709733) (lf 94568469331996)) (node (node (lf 100617059360903) (lf 1044943975603830854) (lf 100617059360903) (lf 100617059360903)) (lf 119311039013001) (lf 131407344877742) (lf 1736788))) (node (node (node (lf 1543577607) (lf 792718755695558664) (lf 1543577607) (lf 1543577607)) (node (lf 1450033) (lf 8707601871202370748430) (lf 1450033) (lf 1450033)) (lf 135804116066455) (lf 17047716064)) (node (node (lf 96217938911367) (lf 1130517865612050452) (lf 96217938911367) (lf 96217938911367)) (node (lf 106115288719541) (lf 7969930279830390702118) (lf 106115288719541) (lf 106115288719541)) (lf 14832803997) (lf 3293511)) (node (node (lf 253979) (lf 891809493645049904) (lf 253979) (lf 253979)) (lf 175926223028272) (lf 16040927463) (lf 117658348077086)) (node (node (lf 7046832165) (lf 1107999867945271376) (lf 7046832165) (lf 7046832165)) (lf 44535388872717) (lf 68727329169461) (lf 7822338307344378200092))) (node (node (node (lf 11208417415) (lf 1071941932593037320) (lf 11208417415) (lf 11208417415)) (node (lf 16308953267) (lf 7969786155846221561878) (lf 16308953267) (lf 16308953267)) (lf 729173) (lf 3514795)) (node (node (lf 1220629) (lf 1130494776941264932) (lf 1220629) (lf 1220629)) (node (lf 2056383) (lf 8707836077074692112432) (lf 2056383) (lf 2056383)) (lf 17114587295) (lf 3514795)) (node (node (lf 10551960982613777399830) (lf 16845832260) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 11953940565910847266820) (lf 15638249672) (lf 105564793733166)) (node (node (lf 59926403915789) (lf 1071986464089030764) (lf 59926403915789) (lf 59926403915789)) (lf 12322920488879407054862) (lf 7986667575) (lf 7896026213243641315372))) (node (node (node (lf 9597722763) (lf 936833944040112140) (lf 9597722763) (lf 9597722763)) (node (lf 134702591025301) (lf 936849888569327652) (lf 134702591025301) (lf 134702591025301)) (lf 104576584825608356753915930) (lf 3473695)) (node (node (lf 954862087519248530) (lf 1062939682415673380) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 8389107757) (lf 9076861042636729712710) (lf 8389107757) (lf 8389107757)) (lf 942181) (lf 3539321)) (node (node (lf 1351717) (lf 138001997414468) (lf 1351717) (lf 1351717)) (lf 57729259986953) (lf 130307900154029) (lf 138550679928886)) (node (node (lf 8707709976289488486564) (lf 9002749773083725561864) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 14430134419) (lf 7986815065) (lf 7896161322331974303790)))) (node (node (node (node (lf 4630618117) (lf 139652204838996) (lf 4630618117) (lf 4630618117)) (node (lf 131403519221903) (lf 7969930265536739541004) (lf 131403519221903) (lf 131403519221903)) (lf 65426915254295) (lf 9335178535360133824700)) (node (node (lf 774704907278172292) (lf 1044920335231418382) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 101717107859607) (lf 8781623046772594769956) (lf 101717107859607) (lf 101717107859607)) (lf 6510321693) (lf 3440961)) (node (node (lf 963870386419851410) (lf 1062940781927301158) (lf 963870386419851410) (lf 963870386419851410)) (lf 12953575607) (lf 15906676901) (lf 109961632350236)) (node (node (lf 100067236438150) (lf 1130534361642156102) (lf 100067236438150) (lf 100067236438150)) (lf 972891882211819656) (lf 1990771) (lf 1753174))) (node (node (node (lf 2617368583) (lf 85221278515208) (lf 2617368583) (lf 2617368583)) (node (lf 106114751783085) (lf 7969930266636251168782) (lf 106114751783085) (lf 106114751783085)) (lf 9076770979996205891734) (lf 17047486656)) (node (node (lf 95668115988618) (lf 1062934734143586324) (lf 95668115988618) (lf 95668115988618)) (node (lf 12886417588) (lf 101166881472560) (lf 12886417588) (lf 12886417588)) (lf 6510338135) (lf 3211601)) (node (node (lf 1269899) (lf 972874286937866288) (lf 1269899) (lf 1269899)) (lf 1581247) (lf 16577847527) (lf 95669054717996)) (node (node (lf 3154485291) (lf 1062968269717995608) (lf 3154485291) (lf 3154485291)) (lf 1062970472298815690) (lf 139104664461525) (lf 138548935098396))) (node (node (node (lf 1122313) (lf 1107970729612066824) (lf 1122313) (lf 1122313)) (node (lf 11363716799950764785684) (lf 828753601907441700) (lf 11363716799950764785684) (lf 11363716799950764785684)) (lf 119311441764553) (lf 3244301)) (node (node (lf 5704491029) (lf 138001058660388) (lf 5704491029) (lf 5704491029)) (node (lf 1400987) (lf 972891881070067792) (lf 1400987) (lf 1400987)) (lf 1585320401457348696) (lf 3309923)) (node (node (lf 14966579351) (lf 138002669437008) (lf 14966579351) (lf 14966579351)) (lf 127008023060679) (lf 15906726059) (lf 123156980039726)) (node (node (lf 97318390292621) (lf 1108015261108060268) (lf 97318390292621) (lf 97318390292621)) (lf 53331750395977) (lf 140204310421687) (lf 7822338316140471222316))) (node (node (node (lf 13624270987) (lf 1130531059214909452) (lf 13624270987) (lf 13624270987)) (node (lf 9002857885867424759956) (lf 936838887815807012) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 2056413) (lf 3162407)) (node (node (lf 2080563219) (lf 1098968479434702884) (lf 2080563219) (lf 2080563219)) (node (lf 12685058221) (lf 9076861052532334362712) (lf 12685058221) (lf 12685058221)) (lf 1990885) (lf 3391869)) (node (node (lf 10773348927599370608644) (lf 138003205521476) (lf 10773348927599370608644) (lf 10773348927599370608644)) (lf 57730333745221) (lf 139104127393965) (lf 123158187999296)) (node (node (lf 8707709976289488437388) (lf 828759097586614280) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 48933972254741) (lf 206715971502168) (lf 7527172400960118521908))))) (node (node (node (node (node (lf 1161938600137375748) (lf 9371900852629469298742) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 25841409253391) (lf 1044936277747367944) (lf 25841409253391) (lf 25841409253391)) (lf 134705007239381) (lf 2056435)) (node (node (lf 9887652997285959254020) (lf 738675560569667598) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 65424633159703) (lf 8707755005684329529380) (lf 65424633159703) (lf 65424633159703)) (lf 1826971) (lf 3359023)) (node (node (lf 47832447049751) (lf 138001058676774) (lf 47832447049751) (lf 47832447049751)) (lf 16980091037) (lf 1876069) (lf 3359103)) (node (node (lf 98967590576260) (lf 138004682096708) (lf 98967590576260) (lf 98967590576260)) (lf 119311039013063) (lf 1957999) (lf 138551887888456))) (node (node (node (lf 11074084997) (lf 698139315229851656) (lf 11074084997) (lf 11074084997)) (node (lf 131403384938639) (lf 6493992582353198022670) (lf 131403384938639) (lf 131403384938639)) (lf 119311441748119) (lf 17114718431)) (node (node (lf 918828892453707908) (lf 1130537656418992142) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 135801968320663) (lf 828759099599880230) (lf 135801968320663) (lf 135801968320663)) (lf 6241755165) (lf 3195205)) (node (node (lf 5972877321) (lf 1130537658029604902) (lf 5972877321) (lf 5972877321)) (lf 17114325175) (lf 7047274567) (lf 94568603549726)) (node (node (lf 3288653861) (lf 1130531063778312272) (lf 3288653861) (lf 3288653861)) (lf 630859) (lf 16577880243) (lf 2064508))) (node (node (node (lf 9597689991) (lf 1130517864806744072) (lf 9597689991) (lf 9597689991)) (node (lf 12886352044) (lf 936849887495585812) (lf 12886352044) (lf 12886352044)) (lf 5973401685) (lf 3219847)) (node (node (lf 3422724115) (lf 101165472858134) (lf 3422724115) (lf 3422724115)) (node (lf 1548467) (lf 1098979475960266800) (lf 1548467) (lf 1548467)) (lf 6376054815) (lf 3359067)) (node (node (lf 10478164998020038606860) (lf 1130533260654116912) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 12953526449) (lf 15503777959) (lf 117659287601196)) (node (node (lf 15772016811) (lf 1062977065811017832) (lf 15772016811) (lf 15772016811)) (lf 1062970472298815628) (lf 1135041812513980596) (lf 7896107270340352737310))) (node (node (node (lf 109960357789828) (lf 1130493675819008012) (lf 109960357789828) (lf 109960357789828)) (node (lf 99517816152213) (lf 9002758795676143108132) (lf 99517816152213) (lf 99517816152213)) (lf 123159866671304) (lf 3424537)) (node (node (lf 117110136283283) (lf 891802894427799588) (lf 117110136283283) (lf 117110136283283)) (node (lf 4362575917) (lf 1108015263054217324) (lf 4362575917) (lf 4362575917)) (lf 15101305049) (lf 3285391)) (node (node (lf 15101075615) (lf 129754721378412) (lf 15101075615) (lf 15101075615)) (lf 126458200121478) (lf 1941613) (lf 109963242962996)) (node (node (lf 97318390243469) (lf 1130538762373087342) (lf 97318390243469) (lf 97318390243469)) (lf 15034097864) (lf 1144050111280365782) (lf 7896026214343152943150)))) (node (node (node (node (lf 1138823) (lf 112163608428616) (lf 1138823) (lf 1138823)) (node (lf 97318524510375) (lf 7969930263337716285448) (lf 97318524510375) (lf 97318524510375)) (lf 9003002018649834406036) (lf 14020088513050675216444)) (node (node (lf 95118293049483) (lf 792718756098211854) (lf 95118293049483) (lf 95118293049483)) (node (lf 93696104730988573316399126) (lf 7969930278730879074340) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 2056395) (lf 3424567)) (node (node (lf 118209782145171) (lf 1130512369261789222) (lf 118209782145171) (lf 118209782145171)) (lf 8523358271) (lf 7315693605) (lf 3506559)) (node (node (lf 1026919682631049348) (lf 1130517868967493702) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 119310502125705) (lf 140203773452463) (lf 123158993305676))) (node (node (node (lf 738671712145571973) (lf 1130493675550572552) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 8781505959783715651726) (lf 7674584203072756809742) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 119311441649815) (lf 17114833089)) (node (node (lf 3154370575) (lf 101165472841748) (lf 3154370575) (lf 3154370575)) (node (lf 9076626847213796245654) (lf 936849888703545382) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 15101304989) (lf 3211591)) (node (node (lf 153937533648904) (lf 138001058758704) (lf 153937533648904) (lf 153937533648904)) (lf 1581121) (lf 7449927719) (lf 105563719991326)) (node (node (lf 7046832167) (lf 1130534362313244752) (lf 7046832167) (lf 7046832167)) (lf 1679437) (lf 8389566549) (lf 9371765730346996776988))) (node (node (node (lf 10134610055) (lf 1130531058946473992) (lf 10134610055) (lf 10134610055)) (node (lf 12148170899) (lf 7969732112650693017622) (lf 12148170899) (lf 12148170899)) (lf 729175) (lf 3416479)) (node (node (lf 12013723795) (lf 1062934734277804054) (lf 12013723795) (lf 12013723795)) (node (lf 1564851) (lf 7969930285327948841008) (lf 1564851) (lf 1564851)) (lf 15101321431) (lf 3408225)) (node (node (lf 8117414155484147122316) (lf 1130537658700693552) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 11953940565911115726917) (lf 15638249700) (lf 139649520484396)) (node (node (lf 59926672416805) (lf 1130537662458789992) (lf 59926672416805) (lf 59926672416805)) (lf 6376005647) (lf 7986896983) (lf 7527055302971760164908))) (node (node (node (lf 13422895236) (lf 85221546950668) (lf 13422895236) (lf 13422895236)) (node (lf 103916265447573) (lf 7969786163542802956324) (lf 103916265447573) (lf 103916265447573)) (lf 1007709) (lf 3359007)) (node (node (lf 117110136283269) (lf 972867689868099620) (lf 117110136283269) (lf 117110136283269)) (node (lf 4094074909) (lf 1108015258624950340) (lf 4094074909) (lf 4094074909)) (lf 1843417) (lf 3424633)) (node (node (lf 123158188507292) (lf 138005085356148) (lf 123158188507292) (lf 123158188507292)) (lf 40136939708425) (lf 13429720636300764741676) (lf 139650057355316)) (node (node (lf 130304007577741) (lf 828752500516749320) (lf 130304007577741) (lf 130304007577741)) (lf 16309199059) (lf 1144050110474928310) (lf 7822338317239982850094)))) (node (node (node (node (lf 1089541) (lf 117661435084876) (lf 1089541) (lf 1089541)) (node (lf 97318524477583) (lf 6051171644292049518604) (lf 97318524477583) (lf 97318524477583)) (lf 1761367) (lf 16980549853)) (node (node (lf 112710479093893) (lf 1130512367651176462) (lf 112710479093893) (lf 112710479093893)) (node (lf 105015777091751) (lf 9002947946860493013028) (lf 105015777091751) (lf 105015777091751)) (lf 6510321749) (lf 3350935)) (node (node (lf 118209782145159) (lf 1130522264866586662) (lf 118209782145159) (lf 118209782145159)) (lf 4228243487) (lf 16443580645) (lf 95667980976156)) (node (node (lf 127005875364007) (lf 1130531063107223622) (lf 127005875364007) (lf 127005875364007)) (lf 128107132035209) (lf 139654017663150) (lf 138552693194836))) (node (node (node (lf 2617319431) (lf 1130500272620437512) (lf 2617319431) (lf 2617319431)) (node (lf 35737416622125) (lf 8781388847497343172622) (lf 35737416622125) (lf 35737416622125)) (lf 9076798002144061571270) (lf 17047716032)) (node (node (lf 783713206178758790) (lf 972862741596012564) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 105565532897460) (lf 8560226090190170095654) (lf 105565532897460) (lf 105565532897460)) (lf 16980353229) (lf 3342663)) (node (node (lf 1286299) (lf 1130512369932877872) (lf 1286299) (lf 1286299)) (lf 175926223011888) (lf 16577798375) (lf 1294366)) (node (node (lf 7046733833) (lf 1130538760359821392) (lf 7046733833) (lf 7046733833)) (lf 59928820162573) (lf 139104664576213) (lf 112160655638556))) (node (node (node (lf 13355901063) (lf 1130534357481406472) (lf 13355901063) (lf 13355901063)) (node (lf 1089971177462849682) (lf 936849887629803542) (lf 1089971177462849682) (lf 1089971177462849682)) (lf 794713) (lf 3547567)) (node (node (lf 1946329107) (lf 792723704772952100) (lf 1946329107) (lf 1946329107)) (node (lf 1466539) (lf 9002983982254581809200) (lf 1466539) (lf 1466539)) (lf 1843297) (lf 3539297)) (node (node (lf 10551960982613777399822) (lf 108864000450630) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 11953940565911115702276) (lf 15638233288) (lf 109962840309806)) (node (node (lf 90671650296583557193433100) (lf 1130534364192292972) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 1712209) (lf 69826975031351) (lf 7527172396562072010796))) (node (node (node (lf 11476770955) (lf 1130517865075179532) (lf 11476770955) (lf 11476770955)) (node (lf 134702322458773) (lf 972878685588357156) (lf 134702322458773) (lf 134702322458773)) (lf 1827037) (lf 3490079)) (node (node (lf 954862087049461892) (lf 1130533259848810532) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 8389107741) (lf 8560262142076933308496) (lf 8389107741) (lf 8389107741)) (lf 1594336947366314084) (lf 3187075)) (node (node (lf 3557138469) (lf 114359611818052) (lf 3557138469) (lf 3557138469)) (lf 48933703852101) (lf 139104127590605) (lf 139650191573046)) (node (node (lf 8707655931444491223180) (lf 828753600028393480) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 1089988771796639890) (lf 7852597337) (lf 116559910174766)))) (node (node (node (node (lf 4630683653) (lf 698134917183275016) (lf 4630683653) (lf 4630683653)) (node (lf 96218744414351) (lf 9076861010750892507148) (lf 96218744414351) (lf 96218744414351)) (lf 65426780905495) (lf 2089087)) (node (node (lf 918820095354028164) (lf 1130531059349127182) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 135802102669479) (lf 9076770951952484466724) (lf 135802102669479) (lf 135802102669479)) (lf 6241820749) (lf 3506497)) (node (node (lf 963870385950048390) (lf 1130533259983028262) (lf 963870385950048390) (lf 963870385950048390)) (lf 12953575599) (lf 16443547813) (lf 123155772080156)) (node (node (lf 126456052433063) (lf 1130537660177088582) (lf 126456052433063) (lf 126456052433063)) (lf 1044949476249747592) (lf 7986913395) (lf 138552827412566))) (node (node (node (lf 4764852231) (lf 137997836648456) (lf 4764852231) (lf 4764852231)) (node (lf 105564995961004) (lf 9076861011850404134926) (lf 105564995961004) (lf 105564995961004)) (lf 9076798002144061472918) (lf 16913268928)) (node (node (lf 95668115988614) (lf 1071941933398343700) (lf 95668115988614) (lf 95668115988614)) (node (lf 516157) (lf 891813893100847152) (lf 516157) (lf 516157)) (lf 794719) (lf 3244369)) (node (node (lf 1286173) (lf 1130522265537675312) (lf 1286173) (lf 1286173)) (lf 106115557171377) (lf 16040911047) (lf 100067101294636)) (node (node (lf 11745468587) (lf 1130533263338471512) (lf 11745468587) (lf 11745468587)) (lf 990906280989769868) (lf 139104664461493) (lf 9372080982320913285148))) (node (node (node (lf 73735) (lf 1130538755527983112) (lf 73735) (lf 73735)) (node (lf 11363716799950764670996) (lf 7305658340891777351716) (lf 11363716799950764670996) (lf 11363716799950764670996)) (lf 123709622509769) (lf 3162383)) (node (node (lf 5704687637) (lf 90170355908644) (lf 5704687637) (lf 5704687637)) (node (lf 2056363) (lf 1044949475108126800) (lf 2056363) (lf 2056363)) (lf 1585320401457348688) (lf 3342691)) (node (node (lf 14966579343) (lf 118759605100632) (lf 14966579343) (lf 14966579343)) (lf 118210990497927) (lf 16040943819) (lf 1425454)) (node (node (lf 130304007577771) (lf 1130538762238869612) (lf 130304007577771) (lf 130304007577771)) (lf 1513262256791060552) (lf 140204310323415) (lf 7896125292435443646508))) (node (node (node (lf 7453250302387237781643) (lf 1062934733606715404) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 9002839869819446395028) (lf 972867685371641892) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 1810587) (lf 3211559)) (node (node (lf 5838659603) (lf 1107975678689460260) (lf 5838659603) (lf 5838659603)) (node (lf 12685058205) (lf 9076861061328427384936) (lf 12685058205) (lf 12685058205)) (lf 1925351) (lf 3416479)) (node (node (lf 99517413499013) (lf 127553751547972) (lf 99517413499013) (lf 99517413499013)) (lf 48933166948361) (lf 1135037413930598604) (lf 1572928)) (node (node (lf 1433647) (lf 7969786148149640167432) (lf 1433647) (lf 1433647)) (lf 64327403610133) (lf 1024123) (lf 7822338320538517733428))))) (node (node (node (node (node (lf 1106053) (lf 117659958689846) (lf 1106053) (lf 1106053)) (node (lf 34637770711055) (lf 936823494653018120) (lf 34637770711055) (lf 34637770711055)) (lf 134704738771093) (lf 2056427)) (node (node (lf 9887797112474035109892) (lf 1130493675953225742) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 11437512784544503578646) (lf 8781541981979301953572) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 1728715) (lf 3391797)) (node (node (lf 84023517546408279781031942) (lf 91269867536422) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 4362592311) (lf 7315726437) (lf 3383707)) (node (node (lf 125356406571173) (lf 138005084799044) (lf 125356406571173) (lf 125356406571173)) (lf 128107132035271) (lf 8523735147) (lf 139651399532616))) (node (node (node (lf 10000375941) (lf 698140414741495816) (lf 10000375941) (lf 10000375941)) (node (lf 7010555477762724118670) (lf 828752500919402510) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 122610110881991) (lf 17114718399)) (node (node (lf 1171471) (lf 1130538755930636302) (lf 1171471) (lf 1171471)) (node (lf 7010591510958326464662) (lf 7674638259462424887334) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 8389369885) (lf 3227973)) (node (node (lf 5972860937) (lf 1107976778201088038) (lf 5972860937) (lf 5972860937)) (lf 12819226783) (lf 7047274535) (lf 95668115193886)) (node (node (lf 2617548809) (lf 1062963871671484496) (lf 2617548809) (lf 2617548809)) (lf 15772262603) (lf 9224480056519836713138) (lf 2080894))) (node (node (node (lf 10134560903) (lf 972862740790706184) (lf 10134560903) (lf 10134560903)) (node (lf 1466419) (lf 9076861015148939018260) (lf 1466419) (lf 1466419)) (lf 5973401685) (lf 3293443)) (node (node (lf 5570207763) (lf 891797948437413910) (lf 5570207763) (lf 5570207763)) (node (lf 1548459) (lf 1107986675215024176) (lf 1548459) (lf 1548459)) (lf 1040479) (lf 3490139)) (node (node (lf 10537312397) (lf 1071953478740197424) (lf 10537312397) (lf 10537312397)) (lf 12953526449) (lf 1908841) (lf 123156845821996)) (node (node (lf 1053937981860438154) (lf 1130533264412213352) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 5436432399) (lf 1103514964915290292) (lf 112160789856286))) (node (node (node (lf 109960357789828) (lf 747682759690207244) (lf 109960357789828) (lf 109960357789828)) (node (lf 134702322573477) (lf 828759099465662500) (lf 134702322573477) (lf 134702322573477)) (lf 778333) (lf 3391773)) (node (node (lf 99516339626117) (lf 1130512369127571492) (lf 99516339626117) (lf 99516339626117)) (node (lf 4362575901) (lf 936857579513495620) (lf 4362575901) (lf 4362575901)) (lf 1843421) (lf 3252619)) (node (node (lf 15101075613) (lf 138004548485228) (lf 15101075613) (lf 15101075613)) (lf 1646665) (lf 68726792478765) (lf 116560312827956)) (node (node (lf 130304007577765) (lf 1130538762775740532) (lf 130304007577765) (lf 130304007577765)) (lf 1728595) (lf 1144050111280365750) (lf 100067235512366)))) (node (node (node (node (lf 1204359) (lf 9298077857433082495048) (lf 1204359) (lf 1204359)) (node (lf 97318524510351) (lf 8560226073697495678984) (lf 97318524510351) (lf 97318524510351)) (lf 1098997070630109332) (lf 14020088513050138345532)) (node (node (lf 112710479093899) (lf 1130500273023090702) (lf 112710479093899) (lf 112710479093899)) (node (lf 101717107957927) (lf 8560226089090658467876) (lf 101717107957927) (lf 101717107957927)) (lf 1663131) (lf 3359035)) (node (node (lf 100615985488007) (lf 936839992360697894) (lf 100615985488007) (lf 100615985488007)) (lf 4228309039) (lf 7852564549) (lf 3539327)) (node (node (lf 1368103) (lf 972886381565771846) (lf 1368103) (lf 1368103)) (lf 128106595147913) (lf 139654017663206) (lf 1671244))) (node (node (node (lf 1105927) (lf 747682759421771784) (lf 1105927) (lf 1105927)) (node (lf 8781505959783715618958) (lf 7969732108252646506510) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 135804250415255) (lf 17114603713)) (node (node (lf 9961448981879698046982) (lf 891797948303196180) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 9076653869361651826838) (lf 972878685722574886) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 14832804045) (lf 3227975)) (node (node (lf 153937533632520) (lf 96767425675312) (lf 153937533632520) (lf 153937533632520)) (lf 175926223028284) (lf 7986798663) (lf 112160789856286)) (node (node (lf 7046750217) (lf 1098992668690514000) (lf 7046750217) (lf 7046750217)) (lf 44535388921925) (lf 8389566517) (lf 7527172387765978988572))) (node (node (node (lf 11208351879) (lf 1062934733338279944) (lf 11208351879) (lf 11208351879)) (node (lf 16308936883) (lf 9076536757075279380502) (lf 16308936883) (lf 16308936883)) (lf 6510288981) (lf 3449251)) (node (node (lf 14161207443) (lf 1130534358420930582) (lf 14161207443) (lf 14161207443)) (node (lf 1564843) (lf 8560226095687728234544) (lf 1564843) (lf 1564843)) (lf 17114587351) (lf 3440993)) (node (node (lf 1302559) (lf 1107982275759226928) (lf 1302559) (lf 1302559)) (lf 11953868503918762827780) (lf 128108541542600) (lf 98967723868206)) (node (node (lf 59926672416781) (lf 1108013062084804712) (lf 59926672416781) (lf 59926672416781)) (lf 7449747471) (lf 8523800663) (lf 7527082324569524437036))) (node (node (node (lf 1138699) (lf 891797947766325260) (lf 1138699) (lf 1138699)) (node (lf 101716973625493) (lf 9002803831672416895012) (lf 101716973625493) (lf 101716973625493)) (lf 761883) (lf 3408159)) (node (node (lf 810733704834072708) (lf 1044925283906158628) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 8389107765) (lf 7969930297422576746566) (lf 8389107765) (lf 8389107765)) (lf 1843409) (lf 3449251)) (node (node (lf 15033958558) (lf 138005219573878) (lf 15033958558) (lf 15033958558)) (lf 44535120453641) (lf 139104127639757) (lf 105565330604086)) (node (node (lf 130303739076749) (lf 7674584199774221926408) (lf 130303739076749) (lf 130303739076749)) (lf 14295916691) (lf 7986913385) (lf 7896125293534955274286)))) (node (node (node (node (lf 872488965) (lf 139651667968076) (lf 872488965) (lf 872488965)) (node (lf 131403519221927) (lf 7305649320498383061004) (lf 131403519221927) (lf 131403519221927)) (lf 65426915254343) (lf 16980484317)) (node (node (lf 112711552835717) (lf 936833944174329870) (lf 112711552835717) (lf 112711552835717)) (node (lf 105015777091735) (lf 9076734923155465437220) (lf 105015777091735) (lf 105015777091735)) (lf 6510321741) (lf 3375425)) (node (node (lf 819742003734659206) (lf 1044926383417786406) (lf 819742003734659206) (lf 819742003734659206)) (lf 8523341871) (lf 15638241445) (lf 100066027552796)) (node (node (lf 127005338427527) (lf 1062958374113345606) (lf 127005338427527) (lf 127005338427527)) (lf 128107668906121) (lf 139654017630382) (lf 139652204838996))) (node (node (node (lf 4764803079) (lf 101165472743432) (lf 4764803079) (lf 4764803079)) (node (lf 4362477615) (lf 9002749776382260445198) (lf 4362477615) (lf 4362477615)) (lf 8191327264458147414166) (lf 139654889996480)) (node (node (lf 86871016292486) (lf 1044920335634071572) (lf 86871016292486) (lf 86871016292486)) (node (lf 12416630964) (lf 8560262118987189125158) (lf 12416630964) (lf 12416630964)) (lf 14832738461) (lf 3457359)) (node (node (lf 1302683) (lf 936845489918836784) (lf 1302683) (lf 1302683)) (lf 106115691389105) (lf 15638257863) (lf 138549069316126)) (node (node (lf 7046832137) (lf 1044953871208480856) (lf 7046832137) (lf 7046832137)) (lf 59928551661581) (lf 139104664576181) (lf 9298113862040845713436))) (node (node (node (lf 13356032135) (lf 1098963530357309448) (lf 13356032135) (lf 13356032135)) (node (lf 1482805) (lf 1044936278686892054) (lf 1482805) (lf 1482805)) (lf 729161) (lf 3383707)) (node (node (lf 29139004465171) (lf 1130500274499485732) (lf 29139004465171) (lf 29139004465171)) (node (lf 1466523) (lf 9076770958549554233392) (lf 1466523) (lf 1466523)) (lf 12986944728738600517712) (lf 3162467)) (node (node (lf 10671546511) (lf 138001998348358) (lf 10671546511) (lf 10671546511)) (lf 1630279) (lf 7449976939) (lf 116559910174766)) (node (node (lf 90673421238059478307651596) (lf 1099008061853302892) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 6510223437) (lf 113039213249465437307715638) (lf 7822320301741961707564))) (node (node (node (lf 13624254603) (lf 972862741059141644) (lf 13624254603) (lf 13624254603)) (node (lf 6936804533563976614036) (lf 1044936279626416164) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 1810643) (lf 3309861)) (node (node (lf 954862087519248516) (lf 1071946881670430756) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 12953559221) (lf 8781623070961850581072) (lf 12953559221) (lf 12953559221)) (lf 1892581) (lf 3219847)) (node (node (lf 29140078338053) (lf 138002668585028) (lf 29140078338053) (lf 29140078338053)) (lf 57729796874309) (lf 139104127590573) (lf 116561118134336)) (node (node (lf 8707709976289488486540) (lf 7969741112153366380552) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 1744981) (lf 206716105818200) (lf 9298113871936450363438)))) (node (node (node (node (lf 4630814725) (lf 1130480481410842632) (lf 4630814725) (lf 4630814725)) (node (lf 131403384971431) (lf 6051198666989325418510) (lf 131403384971431) (lf 131403384971431)) (lf 103367511432038939215151126) (lf 14093884496544902398014)) (node (node (lf 918828891447050372) (lf 1062934733740933134) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 135802102669463) (lf 8781695104366632828964) (lf 135802102669463) (lf 135802102669463)) (lf 8389369941) (lf 3522881)) (node (node (lf 963870386419851398) (lf 1071947981182058534) (lf 963870386419851398) (lf 963870386419851398)) (lf 17114341567) (lf 1892455) (lf 1277980)) (node (node (lf 126455515504774) (lf 1130538759688732742) (lf 126455515504774) (lf 126455515504774)) (lf 1044953874296258696) (lf 16577896691) (lf 1835104))) (node (node (node (lf 2617434119) (lf 891797947497889800) (lf 2617434119) (lf 2617434119)) (node (lf 105564995961004) (lf 7305649324896429572116) (lf 105564995961004) (lf 105564995961004)) (lf 9076798001593970114710) (lf 3162371)) (node (node (lf 783713206178758790) (lf 1130534358286712852) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 499763) (lf 936849889374634032) (lf 499763) (lf 499763)) (lf 8523620447) (lf 3391829)) (node (node (lf 33537050976269) (lf 1044931880975925296) (lf 33537050976269) (lf 33537050976269)) (lf 12953559225) (lf 16040911015) (lf 105564659515436)) (node (node (lf 11611234443) (lf 1071975468972752984) (lf 11611234443) (lf 11611234443)) (lf 1062963875027697804) (lf 139104664330421) (lf 7527046288075924013086))) (node (node (node (lf 73733) (lf 698136016963354636) (lf 73733) (lf 73733)) (node (lf 101716973740197) (lf 7674593222366639472676) (lf 101716973740197) (lf 101716973740197)) (lf 123709622493385) (lf 3211535)) (node (node (lf 46732801187861) (lf 137999715696676) (lf 46732801187861) (lf 46732801187861)) (node (lf 2056347) (lf 1098992670636671056) (lf 2056347) (lf 2056347)) (lf 1585320401457315920) (lf 3244397)) (node (node (lf 8191210140077751713934) (lf 138003206307928) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 127008023044231) (lf 16040943787) (lf 138550143057966)) (node (node (lf 95119232770189) (lf 1099009161364930670) (lf 95119232770189) (lf 95119232770189)) (lf 123709085556937) (lf 140204310323383) (lf 9298077842039919706156))) (node (node (node (lf 1155085) (lf 1130533258238197772) (lf 1155085) (lf 1155085)) (node (lf 9002857884217955877012) (lf 7674737337554715590692) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1827027) (lf 3309863)) (node (node (lf 3691241495) (lf 792724804284579878) (lf 3691241495) (lf 3691241495)) (node (lf 16980091061) (lf 9076870070726705397868) (lf 16980091061) (lf 16980091061)) (lf 1990887) (lf 3441021)) (node (node (lf 125906229502117) (lf 138004279394372) (lf 125906229502117) (lf 125906229502117)) (lf 57729259970569) (lf 1135037413930598572) (lf 138551351017536)) (node (node (lf 26941189316623) (lf 9002803816279254106120) (lf 26941189316623) (lf 26941189316623)) (lf 64327135043605) (lf 1040507) (lf 7896107283534492270646))))))
set_option maxRecDepth 524288 in
private def p20491 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2a4c2ab8535152e14c414180cf0d5a1acc37b86c90db21a9433f84f5032207f453d835307ee2ffc1598242819f14cc29a84fd09fe14c41ac841514f62a4c54b8bcd14960a0c2a985570a620d1c06786a90d4a1b2437b86e10cfe03f40c88a1903fa0edc11f81c90ad9033e47588e917fa0d4422f84e309ca0eb41db80cf0922286403b83aa80df2a440518a5f035601bc53546278be22a52037cbdf15222fc40518a5f0a6200dc141806f152e153427c851514f62a542ce86270d521b2436d867f09ea06442ab86aa8c4f2a5c54a859d0506297c2988a9106a20d4c1db83ff1432290431384f50db21bdc33e80fd03221aae5cd8a928c4f2a4447588e90aae2a4c0138627068e0aec125826d05620b840648075002503f6298867d032207f41048a2d00e602e2037c28317e214c401b88eb11d20a7c1498299149604845208345057609b417081db143229ec1db83510d521a8c36486f50cfe18fc355819106b207f407e8005179201bc05c8a2c83b7009c0a3807503b6026a051c0370a722dac0d0819f14960a7414a8a97179a1ab437b86a5014503de0928a8c81472fc40908a4117f229ec47588e906a20eb41db8a19004e051c07b80f1162e00440514c19869605ba60bc5130a9930562ac8580982714dc5398c11853a0682607c5590b25303629a854c9817144c604c5390a992d7e2178b5e980f167c602c6130b85300e0e282e0980314dc1c5836097ff166c2ce8a950a2a171a5fecbf908c12fee29c8b6a97f30fdc1a98a7a97ef14e40d04bf58a66164a5f9cbdf14d52fc600c8a7a97df14bc20b835897db085c5b44beb85060ae20f4c1e903b60b825f4c4ed08c52f9e59d86ac97cb001c0078be3880e2f8613980f497bf0d1415c4b6186462d82214c429084a12425eec29f152d2f6e2bf85010b8510f628783f906a510ee21d847f08792f6602b8b5097af0fac21c4bd587f60d4a5e9c027028e2e9a5e8c34502d12f3e2fa8a7304e62a525e6c52f055f10741ac42ad855a0b341574bcb8a2a15425e4c03900e200125e3c6e70cc12f1621683629787002c00381169673001c08c42c5872e01aa140c05106c109f614082c504f9047e02b8b38813f0084031800d013d046e08f800f02352f06039809a977f167c2e24bbd86420a9a5ddc0c902312ee656e8adb0bea2b7a5dbc07301692ed6039809e8bdb180c30086368bd317a427f85ec9767150c0d146c3863a1b0a5d8c0b9037e01cc0fc4baf850e2eb6385868d8dde1a325d5c53b0c46179a5d4c5e70bca0a9421b4ba780e602725d2c13b026a02725d1c3ed0b4d2e8603980b6973f06fc0094b9d90ae17c44234b9b83fa164a313c2190c4e16425ccc04306b12e5e12582e0972b14fc28140cf819e10941fa4b938a7e01240cf476797261dac2d68766972716bc2d887949023173c4084b67801e2d9a5c8c5ef13692e3e0de82268b47140c30285a309212e36299854c8df7117c31e460b894e182c326c6fb0c9a1b3426d460b894e182a376c5f70c9f193c3764b8b8dea1aaa5c4c47d091e0ef25c3c04700c9152e299854a970b14241bb83509707164c0de82e0970307741704b7f837a01e405a40a5819203c2050c0a1001202925bec4af07792dee099831101fe054a5bcc133062a02b40aa45b58b7616d42814b7785e615a43074b758da21b4c34e46c3837a08ec11640f3883e1b0c338400381e6002c07b4001800600041d9808680db009428e8271031501ae036800700d5191600286450c852dce2ae83aa96e313743108b6f8e0a1b2a5b6c6ef0cc92dae14d81a096d314e40cf4b67802202da5b2c25305c12d8e12582a896c313b40b74b5f81920472314c6030c512d761f584909143228c450849096b71b243544b5982ae045c00880b496af167c2f54b558a6e0d8233cc02b04ea03d2325c15716a9084e325867880fb04ec03e420d842608341704b498a8a08a2336cb490cd919ce2c2822c8ca31944339460b8bfa182a5aac0b70022045a5a9c603034614fc2a1862896a315141b04b4f8a8606825a6c0cd022d2d2e064811696931c1c3654b4781d2038c0094b45895e102a5a1c54106c92d062a28364895712ac1ef83bc967f0fac2084b3d8d4e196e373865a8dbf1b9c36f4b3b8dee1a9259cc54503412cde36f86e70d4d1b0638386c08d6f199c36646518ca21ada341c6fd0d052cd658886cc8d87193c3614b33896a0f0a598c2f916492cbe09b813b016d1bfe2d782ef0c191a2634486ef0dfd15560de82288aa7154c27b8554965b13fc280858e8e0313dc27c858e866b0cd43804b2b80fe15945924b2986321f0a593c0ed08252c861768b20964b06f40fb4b238c020c0c2bd861a8b2f17f42cb4b218bfa129c2d7860c8cf70c1c33d4b1f8d3e0cba58ec6990ccf1bf433346878dfa1a1a58dc3e9083d2c6606985a908192c5e1258b15837a0bec17046d78262129c0a1469f96221a6232bc6570d82107a33dc249050d165e253860c8b2b1bd433d40bd8b2a13f42cb40bb8176003405e46558caa1a7a320c6410dae13d2342c7070d092c4e1f5840c96231bf437d4b0f8d2e2c36383866c96171c3433ac6d30ce91c163838704961301fc0fb4b0785f607ca334c3310ca71c143838696866b194c3344333866a0af419944e1874e0eea26fc4e108ce137a582c30706652c0e2b182db0921) (ReplayFast.packedGroup 6 0x16419e8695053306b452f410780b229fc6098a4b0cca29040918a8d14e61bbc535834505720aec125810705322d84158429991d223ac53986ef14d60d1415d82b904960a646024107949619945208a73067a1bbc535834505720a0c0918a8d018629fc60086950d622a5c372841d0cc6041c27686aa8ddf292c3328a4102462a3453980c314fe0cf46088a5f18021a543588a970dca107433184ed06920ae414181070d57053c0b746658d5629ac377866515191bbe02c8bcf17e629ca332c6ab14d60cf4539844101a6016c1a2812f0cca1bbc34d86cf09be0ccc276877a982b01240314c1386d629ea355c6ab14be30460d680588d5729cc19e86950d55301e15d8c0584862c541224bf1808e018a5c9c245162f0c8458b46938da61a4a111c049172614fc10f822317e1300619e8695152e012402c8a7f0a4a0d645e6841514960a6c3304695809219f2340c6950d012fe631185e897e70d1c15d4b5f867a008c02c804701922f8c54a85ef152e0a7c5af4b8780462e1a5f8c1a1051e0b825f4c0590a1229ea5d9c059035a2fca5a7c04500c92a4603189ef801202e2354c53b1521198619e811d0016018a152c2a5169d14161d18360867b27bc02c8a730a0a29ac47488eb035e297c33080570a8a2f2419e868f1496048437d8a408cc327bc02c8a730cc229040d78a5f0a0a29ac1a28be9152e1aa4539466193de016453f81af14be29cc2828a6b1766292c14d80530cc2066a5f4c29d05712f962a1819c97bb01e405c4bc98342067c147820c976704844f74b71885a2fa235fc6fd0d7d2a4e2848bd49523188c2f24a8f89fe301250cc053054a2eca330c215042e198451646eb8a32301a36cc14701dd1ace20c83588d572a5c354c0590bde2a54139834905751a3e14d811e8a0b14144f7467d8a86304232ec5590c46163a313c057168114160db805889c7015436c43f9897e2dc2149c14f027a0cb40b442618dea197202cca8f00b208fe1b3855281ef0024355405f8e0e1a3c1614059951e017c02c804b13de015407b8a4a81fb0d1412240f781ee0e2c2a9405980be00bc5478a7f14e6016402380491496297c29880fd058a2a3420c84e306b103f60248a5f008a28b453581ff005e011c5258531000e00341628a8d08320d6435686b30dee1b24352867f03220a0c15b8a7b024629041398a95087a0fe4287801b069a28641d68292819f13f42a64059951e27bc5f8805f14e6033c52f8a7f00b206ac535804d145a00bc47588e9068a0aec15c824b05060a5c07e826d05c20f445498211048503f62988a41047e064433e86f70d4a0f4454985330a9a141453d80fd06a508fe0fe8209152614cc2a6823f0a2a0bec13f405993de292c53981211482033c02c8a7f14be14c401781ab14d60d1415d82b904c20a0c31383590d661b2433f819103fa090a313ca73068a0ae415d8a7f11d623a420e8a970532189a0f4c28303d20acc0c881fd0479189e12180b3041e05a417e82e083bb167c2f240fd8a2a03f453d40cf93de014c52580f7009e28b40298a4b14e614e453f802f000e003c5f8812114822f943548a9505060a7454b8bcd0b3a1ab40ee86f70c3a1a9431380f50566033a354c8eb11d20adc15c819d04c209b418e82e1043e19861e88a928c93144c60a46278d522fe2279c5010b25104e011806480bf017c4f78a8f09e614dc1c78360881f103c23b841289e729fc02f89ef151e29cc5e48a4b17f6297c021853100d60e5c5468a7b00c6002c00a8023004219245208a1906b20fec35686b30d5e1bdc36486e70d4a1bac330843d06a62a54279850b1522189c5e182b9029e055c1a28a2d14d601c40ff80ae8c4f0a0c14f8a970bae18741a48626979301ac1cb8a8d0cbf048c60046438c861aba324c415082e2f7408e46438dce198405741058a62010c03881ff1792192432386430d2a1b2437b86b50cfe197c1ac8191020a02ba600ca4117ff008c0314bfd89f2164a5f7c51518192f7e243848108692f1601080629737008403246a9880e1aa453d4b81867e1bee13682ba83b70d140ed814702d20aec15c832304da098417046e18aae15b2149c147013907a6149829903d11b6629b838b17891aae0ab80b689cb08545b440fd87fe2a52051c147004e027202fca8f00be141429786d9152e1aac52f81ab14d629cc01a84f114fe03f460b84ff09ca06ac5358a7301fa154c2828a7b0a1e2a541a380a28db3141460646ab8a0a3022354c50f1529189e309863481fb2a442858a7a80bf2a3c02f851301fa14be29b854c81fb017c0378a9714fe00dc2978c1709fa14e452f81ab14e629ac07e84e5951a2fbc271c6b30d9219fc5ef845f850606440fe81eb868a090a07ec1ab14d629cc5ef8a7b17e22a5c29780370a2623ac474828301fa07f419081910cfa1a0437b86950d4a1ad41a88bcd075a292c2c0829103d62e020eec52f179a107435985d70d921baa07ec8eb11d20d1c11f82bb03d607741258b6105c1033e276863a8147184c37d85c280df144c606405f80be14dc0378a8d01462a5c2a685150c4d028e5468c1314be06ac5398a6b024a292c14f8bde80df300402fca7f006e2a4453980a314be14c40d58a6b00de14cc29a8a93152e155c02f8bdf019e2a345f781270d5a290437b83450db20aec27a82730b3a2a52067ca910a66)) (q (ReplayFast.packedGroup 6 0x305201ec03f079600f20f0c1e10ab607ea043c543033d00f6000804900d60d9c01f834308820e3451b803d11c6239c22f8695178a2a2c50b80710db6006c1d986a70cb6191c043808909e229a40f583dd150a0f340a085ef0472088c544860b067e186440444f180921b240a0445f80d60d0c1c68a7086870004024834300d510f61298596869b07142814141968205021a1cb41073108660008049168108162af81fb80ea071a0edc205149100f601e8a83072e2a0201ec38d071e2a62000c1db144601ac0008a25007a28bc1cb81fa807b076c511803f00d6000410c8a2b0a6200f45128367035a28c451486d108aa02ac51983b10a160f7435d86b916762e2c1a6844506b10866512838f03f706b451841db807e0f2c0ed41ed89aa05ba0edc00100d60d9c01f81db0dca0e5c5408a79028202ac54283b10a1611541ee86bb1676114c1a641eb8a1601c400d81cf01122cf41a841e981562a120edc38d071e10f435440c38e022e32055c533182d00060358367007e00044428887144607ac515803d0a6207b45178397146228a4513834505760ae40fd8a2101561b4406181db143e00745c286a30b2a2e2c0f48706818728844438885142a0ce420e80c3147102ae1d980ab142907ee1a282b90576092c4438885052e30120f6c06b03d628ac2988887110a0d9c01f8a2711d228a41a18a2108320d643568b3b0246287c01181db00c6285400781fa83d70e341c7804b145e28c42f98b431471030e1a381eb17f22e4c15d40ab875a0ec404f81ed1465000600080ab079600fa055c06b071e00fc47188e714e20d1415c82bb049605041218219180d000601f83cb000100ee22f82b8800300fc0008a5d00962382000c03f00d619fc000803b15060e3454c403b946e00ec354838d11c6239c5248a71068a2fac0558a3f03b6285c27880fb149502ae293803b018600742788a1714822e143518595000a02ac0c846a99502012c51640018b4e000233fc03f0cfe2a0c02587fe8cff00fc2f985f5087a05043548a8a887b012c21e40c187622e12000c00114ba0e345304001946e011c531838d1506285c37e8071003613c433f80c1000204745388023053e2f8c54585ef1511298e5168a80946f29f41c68a78887b0f3c3ff83650be6150429e8aa283f7006c1d9843d069e07ec51b43438a62011c2d38bf1142a002c00a80230766047450f828307f60d3c3518595032207f436885330b26303c12182410abe0d0c0fc4a5f8a2a2e32527c32505c1293626a816a949701c436d801b07661a8c35382610cb602bc04481fd039208f2520c3ad0762027c0f68a8489e300ec278467f8076053c056811902360304141861b0cfe064251acbc5142928b61e783650a7a2a6a475c273081123a6220839891cb051c00148e1879e0d9429e8a628fff0f3c1b2853d153d13c6038801b09e11f1607280d08db7006c36d46a98d522a22383cbcd1471143e28783528dff1bfc3e280ff0ffd1bfe08181010f851bf6293853115051bde20e8a9c8deb293420b8a4e8ddf093406840678092019a374ca7714b606b453344f18dce1b6a1e3c4f106a10ce600d85250db62f9c1ac420780921b22102c41908362a2a0a0c3cf07962a1a09fc4d302bd031e1d4807c818b238c473849080030f2c1e383cd150623844728a1714f228fc52e80710db600ec35186a7000a098432d80c7018a00040578141027e081410383388dcf001435146e5950629740d68a688dbb2c340a946a98b3e1aa236dc3b317091b4e59686a88da30f2c1e48a348d93085c363c53f033d0d8e2a283628d8b150c5d446bd808a0d82355c04d16b1192e026864a8d4b181c58146a1809e019a349c04500c51a462fe8b768d1712bc59341438262050a0aac13302a918462fe8610828b04c40a241538266054a0a8c13302a1187e2ff861e8cd717f437f460d8bfa1832307c5fd0c1d18862ff862085330dec14c46658d4219aa331c6d30da1186e364861a85871bf416144738e0e11ca330c7070d15197e37286e88c8f1b9c35e40058dea001227ac6dd09e918fe36d84f488e71b1423942c38d220b0a002c63f0009186e32380048c2b184c28c8bda8b4f011c5e245978c0a2e8a2b1c4c916f113960298b6a81a304e406843418c0a169a0a6c13502990cf6303856282bf04dc0af42b78c02186a152c2f50b2d041e02982a481ef014c5fd4059809e1392021c4b5164500f601e8043144500fe02c8a7f020e0cf401f8047007a28b407b806280b30cf401f8059151a0e345b84059807e01642f985f514e62a5c54a84330a820a7c5ab41fb87ee2f820fac1f5058e07ea01fc33d007e012415b8a8d0c2a0d040834615867a0adc546803f0092292c0208a7f068315141c68360856f0cf401f80490cbe292a01fca4b14be0adc5468123148200fc083833d0046012c031433988e60b0c34986c6856f0cf401f8107071a01ac19e4299803a2a4a148c53d06c1041e02c8a7f1826041c19e805914e60a4454685f3152e1a5414f8bb314bd0a465398107053229ac1a382bb05720a4414b88eb11d2301214cc0590cc62a5c14c810714e62d7c520833d00b217bc54a8a7b003a2fa402388eb11d2300414d86ad05720adc0cd81a10dee0ce41a0826309fe13dc27e86a505c20d4c1a881c30cc20fdc1d685c307561854214466394e6) (q (ReplayFast.packedGroup 6 0x28c618c84cb0c4128be175817504b928b628d818891d3034c4744a2b84e61712514c29b00a62d2a30cc5a50c311c2e2fb870b0c3d19ce05386728deb147428d82b68d2312fc37a444589461a421f4c3e9088a107a513c1931779285e2618a16944b0c3430f472f8e061cba177c2ef0b661832511c24b04f51bde26586f694432eb430f468985de1a24306419d8a7e067250fc7050c411bce32a86f2943b2c443064a178b9e187a50ac1f10a36062a509c2f5094e159430749dd87d610da474c5a904f51946027801287a719441e948e78892137a470c3190c3e2c2c0aa48878b121882404c0d902851a26344825a8fff2c44335478b85aa07ca399c49f0b5a1832397c5ad05491c2e327870a8e0f0c7411646fd8806124237dc5d50c3d0a1e08182868def0c4c37ac5d10c3d1b961d584908da700ac0c246d181f2172415546c78a2e061a35dc5170d6700940c44619819609520d1c04f0345143e028829089e70ffc28741e9809e07a20ecc4ff09e5041601481888077076457e803b142604140d78ab883b300ec5098105157207640d38aa083b30764147c5171719041601d8a130c322bf457280f714b2041430c8afd15ca0a3c56c803b14260e2c0d88aa0871700ac1c545a18b42095230cc03b14260a3c0db8ad880ef01dc5b942958abe071a147c1d9042e14fc5fe81d9042e14fc0cf8007033a00ec50989dd13b6186457e81b515ca2a8414a828f0d6518665c681d88aa3140427c85c6884f00ac13a86a88843109c210849089c7051c5e0438b8a2e0cf6137818a866f14dc19b42978a2e1532136c3a70679083612582aa83b32bfc0ec820d15fa00ec509826d15b206ac0d88ab915ca2a8407b802b020a2962136c20d15fa001c01d8a1304da2ae40d38aa10056291c14b8af307160f2457c438b8076284c1a2812715f50d161c88552866f0e1c14042998a6e0e2c2a842978076284c090812714b2138c57d426d8a7200ec50989dd13b60a6452c812115ca291c5e483450df50836003803b142606bc0db81b515722b9456c8aa10056291c1368af3052e296414d819b042a083214bc03b0242284a136c03b14262b940d78ab90d1e048452c41d983b22bfa0f1c5390aa1076601d8a1313ba276c0f18afd03b22a840d381b115722b64572853900b203dc51e8a590242291c1a282bb04da2f2402b861883b300ec50989dd13b6145c0c5818905f61aec52c8337157206ac5728ad903b20a5a19bc053067d0a5e35d8a5913ba276c12f82e1066e0a5c15c46bb8076284c0908ae504de291a0f1c03b142627744ed81af036e06d455c8ae515b22a840f18057009e2bcc106c3d11479078e0f18bc909ee062c0c4825f03b2083417082950335078e0f1826b03091ae62a2819e8d67062c0c4826b03b20b82082c121148d00ee082803b0c162be201dc06b020a00ec56c838d072e2bcc57e81ad0d662ae235ac4e907c91ace02483c907962bfc0f48a3c8d5314740c5447984960c84155445f89ee0d821e2c4f703110efe17d8b248687145c0c44105820a00ec56c8343154200945f843438366069457e8ab9053303dc572410585322bcc025810506850a661df8afb00d600ec56c83c515fa0a640d68ab885330d9c52c8419147a00e41e28afd0a4a0d643568b3b00922bb414c8bff148d0f1651e839508bd0efe08283bf1439041652c8afb020a28f41e284788cff00940324479808a11e2321c02503e90f1603f83c515e60e245768af9044616561d9878e878b2bec52c8357083210ec2ca83c515f9165603f839515da2be411183b30f150f1601d8ad903662b942ca8aa0820b296457d807100d60d9c082814f078a2ffc01c803b15b2012c0248af31572106429881ff0c860d621e2c3c514b10cfe29c85170342067c0c58b1703110416035836700762b640388a5900722bec33f8af308761064399812301f6291c3548105067e2ae2354c01b15d919fe03f838f07122bb457e8af90446006c1d986db0e5e1a8c07d800488f3019401183c58246291a01dc03b1572081c57f83c5147a11e430cc3d115e5182e1c9806a88f311e41c4806a88f300ec55c820715fe0f1451e83cf15f100ee1e28a3d00762bf40358395071e11e2278c1e5031100ee2788afb0076291c0d48aa1004a2fc40918a588b2b01b42fa8b0089e30f1451e806b071a0e4c23ccaf308bf0f2c57c43cd86ce01aa01dc3cd15e6012c01d8afb071a104a1e6c06b00762bec1c98af9078a0f2c51e4343978a287201dc02300762fc452c403b8046305455c803b15e6012c032838f06862bf201dc023182a2ae42988ae500d60d9c01e86b50d020d141e28a3d007200ea1e2c04500c60f1455c806b008a00240128aa103522bf41c7839515e62be41e480b904362bfa1e2c045042a2a421dfc0210d250d0e0d48aa1067300940314223877e11e41e242198c461b4a0d1c2250a7e068a0f4c2250d8d050637a84190ded00f602086b2800300f40008219145607a45108339145e0d0c0a08887110a088c0918b81143d0d0e01e8a26867300fc0358001007a086451581e9144201040248367072e28c45148a270d2a28e420e8339146907a601e8001043228ac01f80490da214fc0d0829b144d0506368803e807b00fc1e58001007a01245e2806b071e0d9c01f8a79142e0ecc0a08bed14d207ac0f4433f8046) (ReplayFast.packedGroup 6 0x215c42d85190dd6167c3098a2b0815061e2ac8b94800b0014495401589de05aa002c005002a24fc09c8137030e045c14f85f3129d061e00288c3030e11040f58213827204d423e848b01e223ac0774187800a230c0c3802303d7048c4554187918604944194005802a24fc4348137127629cc0c389330a4a00144198025125e23541b581a910da24ac47f89370d2a1b6c286894f0d46230c5c58041055d00160da81af11aa24ac47f802b115604dc2868004830f29cc00a893f03d620cc0da818711aa00ac45541eb94e624ec00a893f004a0e3446a81a916a223fa0c3c1af125623fc347800482f706d4495833d11a90176276834902d900b660b8002802b000c289854d05b60b4429985390a6e251c114893315060f44446400383d6000c49740058242230a001c1eb10d2250c53982c905b607dc247847d0a160edc1e1800303a62354012802b106622ac00281271275001601588ab026a11f42458005030e14744a5841107fe1ff406c87b2800b00944198183000a0dfc1b6893f053224ca002c02b115600944198015026a0d44351802d0f5e01740408004805b00ac4558025106604e409a81370242230c4958bc302320acc22e816c800711f424783c303d621a44a183b714e60b2416d81f7000600ac495802d115609c41da87ce805b22ac23e848b12961044545400388fa123c1e181eb10d2250c1db850b14e60b2416d81f711aa05ec419802d1256000c07682730fb60adc2d6894a80070edc09b87bf026a000c03081a70faa23fc51488c3020204943ee845b127505ee46a81350f56005401188ab01b204d40bd867716b611441aa41eb94e60b2416d81f7091e11f40f5887d07862604109884f004a29c447983e10fbe21844d3839503662712430c3b30e851f7e35e89970fbe1d041b487e190da26ea3efc9970796269a1f0c1eb05920b6c0fb8a731302084c427802514e211f424783c310fa0f8414883890e860ecc4d343e183d629cc109884f004a0f8447946bd965e227a1f0c2db05a206940d9891b138a14e40cf838f0d7a08b2147c86d134d084e0f58213036e271212cc3850521084e0d888f30a2e06ac604891a83d729cc16482db03ee123c23e8213051e09640e7886103d60f0c1f087e1147a1f7c1ca81b312f90f86245847d0046102c24783c304b2073c1f083b70fb629f445a8877052222ba53ec13508a3036c3d543e1891611f4011840b039e25e41f08a7d0faa11443ed41eb85920b6c0fb8a7304260a3c12c81eb076e20ea0f5c28f042629cc16482db03ee096443081eb052220fc42381cf10ee20ea441c071011121de247847d06d20f0c3ea41eb86ce29cc109828f05920b6c0fb8259165e20840f5883a90c30b2416d81f714e6084c1478259091e11f41e1886110db04d409b829690c3073c3ef47e1839e1f8214bc4eb02d50966247847d103a009401183c314e2218c0d988790a66096414b8a7d10c20e5c5e5486190c221b423e848b10ee102c1fd87da852f14cc1ca8bca84b32184431886d059211f416b848b110609fc2088258851f0a3c10981b710f214cc43c81b1052e218a147c21305920b6c0fb828f150e2a4c0db8b2f11352a4e0db897d06da07aa543ca87039e123c23e83c30fc225c2543c48f08fa14f41b0836707862a1c59781cf0fc2224a543c1eb150d001606a80048fbf29f43a1428f83620a3a2d6c5ad0fbd263e4c7837d12e10ed609a80d90f550a3e1da805b14f60a3c1094a8b87fe1f6a1dac2130a66073c14b83b483d70edc0f543b591b203dc46083b5068a049447643b585920b6c0fb848f08fa0f0401f83b50e852a2616b848b0cfa29a41a047d1816e08b212cc3ff04b21f4251ec83b004a23723f0c3b70e85084e16d82d104261b8e597822c8a1b0a6c5e142139512084c28686e28f9b130451e46e3905629ec0db819f0a7223ba286c213151229ec0d881b3033e14e442542139512084c43181b3034a21e45b48866842711f42478a7307860b2416d81f715122a2c538821311ba0edc3e682010fc22342109c1b3034a084c1db897d16d2241a109c1a50a1a008c2ab8015026a1eac2b686e304261f840bd80d911512a2e47b81b3034a2a2a546c0bf11412a2653980251512214c0d581b71517247c5b489c8951311f424783c314e6009416482db03ee2a2440e81ab10ce067c29c81b710f12a2609d8137039e2a241db87cd0fc202fc54247e18f9a1214168819f0a8618a42c487e0951320ec0d58907033e14e4543c1b712f929c65438a7110f92a1e0e581cf11e52a16542820303fe247a542c48f090a11f4245888904022282541c13b026e02fa535c3cb14d529fe185832e94fb29f41da83b110d929f643983b712e929ee53d81a5036220ba53dc8d1035620aa53cca79036606b44684a7991de069448b4a73827204ec0094a71839a218a535cb2f10bd0546080815094d309c40c34a6381060512346c68d0d352976303855d0921296624d88089497042c088801294930fac22d840a948f16dc2de8502948312fc3488b6f09b5171e27f84f70b8d1a4618986908cdb19b426f4a3f812a053251ec155141f19b426d447195d6283c1b68af0880301dc24841d785ca08d40eb43af8a3a0632117c471075e1002115c22f059e08aa0ebc1bb03ad28e6329861e946f12643354a3587e60342519c04f0335)))) (q (q (ReplayFast.packedGroup 6 0x123c23e802d077a00dc0558005006a0b6c09c82c9027625f41d98013004a07c447781cb0e8500d601b8003006a02ac43c4035800a00b409c813b006a06cc431403783d600b40028139027600dc4d18013004a02060d9803e806f00b401b8005005a00cc0f58081091e11f41de82db059207c4141886103c725f40d988dc810300dc0f184850916096404085450506072c46c868f0cfa0d941b0838d0871096612c828390c606cc43c425983960f2447b41eb80660b6c168813b026e14e43e8819e83c721cc0e5803e80672cbc0194081891e121423e848b10de072c062403385b60204002800305a2089c0198a8501b2078c0d9889b03fe245a0f1c8d103fe221206cc55917e900ce019800503c60b4416d822701b20b2404081f104b20d9c0f5873b039623741bb88ee83d7123c242847d09162d540f54259800a078c16d80d9059202040f8802d091e121423e848b077a29e412c838f03d707ac485425994f2123c242847d09162d541aa81eb834a03120f1c081000a219c0d2886281b300cc59780d90796217a06cc2db165e123c164808103e200cc002847d077a03640f181cb10c1078e1e5888481b30f2c44940d58f021c6c0418740810300b401bc139027600d6012801280672cbc4878873005a001416d813905920b4409d8227112e07fc009802503e200fc0e5873a805b0b6c168813b026e078c12c8033131600d44d5802d045202fc1e88896805b00140f181eb04b2036429c802c806b000c00281eb03c6096405580d8806700cc12c8035076629ac4374035850625c2019c003000a07ac0f1825901b200cc055883f0792214a019c25900660dbc1bc8970806700140f1800303d6096406c8513006606ac6048866806700140d88033000a078c0f5825901b2123c16d82c9090a11f4245803503e2031453d838101ee19f4460843f11fa10745c487dc806b00140f181eb04b2036401a81ab01aa242a01ac1e3000a07ac12c80d90006302c1e483cb0156123c16d848505a211f4245813b026e08a45464033800a078c0f5825901b2020401b80350066242c46380f712a9020600281cb03c607ac12c80d90356020448588e301ab255407b838b118e04844574081879200140e581c903d6078c12c80d90006123c23e83bd0c92260c04088f712d20e2c45e4081802e04d43da808101b60354373834e81b304e409d813710f2212c06c81cb11de004c01588b70356048448b837112c1036643c884b1346264c1da836f091e04e409a847d027606c447783bd073a1ebc3ea8013005605f445b80d90ff50ed61d9897c84b300140f583b5109604ec09c8259002606c4477802b116e105c3478960882f048446443b584b215140164259876a20bc0f18843103a09640018513000a123c16d82d108fa122c53d883707160a641de883b104a102c42383b307f602ac114885304021fb21dac00304b2144c00281ab14f6240c1c582991152049c4894355921e241c46883b303961f5212cc1eb000a114442541e383d600140f1884b04b204e409d801300560abe0d888ee84b300140f581e310960abc16d825905a20ed41aa822d03561ae448b43b5916e0e1409389b6855f07ac0f1825905b60b444c986e3055d0dc628688c8855f07ac0f18259139204ec09b83d1017e226a0f1c259000a000c16d82c90a26078c0f882af0a9a214c16d82d10a7214dc29a8a73105e08a40158201068a209442d883f1076121423e848b108e10d420583fb082e1fca157c005165e096415785390a6e0dc2157c005165e0b6c12c82d1045a000c28982af033e0dc60d5891f12160f4444442af870e153a0f1c25905b60b44371825900060dc41da84ab0a26001454181e3150a1d545aa86b5055d12ae24784ab09c9148e3ae877d046a1d22272c135026e05aa1dac0030a26033e0678580870306c446c4371800a0964001883b10a6144c16d82d108fa122c1b88c09105e08a4100883714d20e2c42b882508220ffc3fa43718a26153429c8a7a84b3000c0558258855f263c1b8836d12f10966001825903d600144258559035606c448b88ef12c214fc28d8a890a05096600181eb000a0b6c16481f10a360abc1da838110f209644db81ab122e258429f84e5024a232212cc2590a7e11460d5891684b309644c98037002e11444e781ab122e25840f4819f09ca226c0fe88c900e22f3435686af178e02bc07d864488a306ac48b867d12c10f86299858e870314cc00182c905b60e040f843b583d6000c16482db03e2212c29983818a361532157c36705220abc2a5884a855f0d9c157836d0a96264a157c3670a9625f20f5c1eb076a0e041b3829107c20e0c1bf8373055d0e060f5838110860ddc41d438186fe0e044ba43e1907e0dac41d43b583d60d9c00282db05a20ed441d836b107e0d5411681ad0d7220ba1dac1b700090d5616d82d1027604dc05f8b49050107ae00281b703d50abe4bc825912e10a0e1e582ae83d70a0c00281eb108e121416881ad09da20bc41b867d0c520d2431d428383d6211c00280030ab206cc0d6882b105e20dc28d853f034207a433e84e50506208442d88270a4600e41aa8259107e10745e686b10b1e197c30e85d70b36140a1aac81d1076123c23e8843077a165219ec53b0cb90abe5978892822f0a7c08b41eb8882001400185f50be606dc23e848b106e) (ReplayFast.packedGroup 6 0x7c00380830d9203dc4b440ef8106000441b80010106035460580ba81ab035441b40d7923e069c47b40d59206069c46c40bb92c206d446c40a192c206bc481402d8a3607bc0c440018002011c09a81370b4e045c0024001805a03bc01180a101de049406a82c500d604d409c802301e200b423e848b072a0e3c20480d70156121416d82d10452122c21b81370176048c0004125826a04dc08bc34b02d103be07782c5022d048e49581a51205045e01688c5115a048c4ae40ef805a03bc012811712c223640d48902822f001c0108005040e2314456896902462574436828301ef25641e7889081df00b4050c961005a028406a892b035a240a06ac04901a9028601680a111b206a460a890281ab2f1400240a1804a007a04dc3970869020e09a813717a100f629d8592803f079c51640038106000c4d380a1109e0e244cb8395138a14941c989bb06ce04e409b801f0d462e2c01e85f3119a276c023811712c9007e0418003134e028442783931376260404d88f30a22007c1b38139026a0d4c5ea83f71176008c07840a1826a04dc05089bb02d6000c27589a681430494041805b014211041cf809b11e6069c48d80f712c9028604d88f30106000c4d3838706c1026e0418003134e02844dd839101360094427802b117604dc14c812112ca143446640a181360094427802b01a9026e04d89c501420e2c4b240a18106026c4e28003134e0e444dd839501aa213a04dc003134e020c050884f072626ec04d80a1109e01b44b240d7827204d413a80ee8143020c00189a7027204ec0508997070a004c4dd805502490286041805b0a8e0d5c050839e81ab049c45d409b8bea275a041c98101060d644a1809b0092014c42788cd036e06c44e2835511e5026e1ac809b1286246c0d5884e8137246c1ac89430136020c00189a705b61214168848b008a012c023886d113e089c4cb88cd137610dc0ff84190fd5026e00189a70136213c1bf837d138a0d144dd409b8106012c4cb83690481020e00189a70aa627144c0808306f61f82041c09b10fa154c4e2898114e62cbc44f80710a12006c23e848f07860b6c16481350106213c06a871b03f200ac0be88bb0eca037c06b835300621b9a041ca73130211f4247809b078621f400189a705b60b2409a848b10da008c01289bb081622ec0fc83fb0f62202c04187d6848326ec050c003051d026e2a989c5026a04ec12082970136079447981b501410a5e00189a7026a04dc0108027109e22ec0938297137509064a18553138a06dc050cb9b109d0166118824080070164001887d07aa0b6c16480a106b304d409b8bd112c9017609a813700b902860f9848f026a11f41dd80a086ab25941c5812111750166001887d00520f5423e848f07762e92001c07f06aa227c02c8003123501661ac884f031e01641aa889f053225941c588bb06de013409088cc86df0d5435e405986b2213c479805906c306d44e24003827604dc0278003042a02d205fc215017d01664798359109e0d5444f81b1128601640d3891a86b30d54141889e86ab04e409d8359109e0dbc48d83cf0796274c4cb853d00960d841c789c5002600941aa436f86b2213c03f80490006081c1b7435980fe0d641c0800500ae0dc2092c12511990e061ac836f042e078c1b8c3cb132d0dbe1e789d286b3246c14c81a711e6145c1e78b8d13a50d560d488f2869f132c0aa4299923606bc4e240bf827604dc02780be850701145974259894e0bd430741eb961e0cba0f1c0570d7100de01b88ff036e245a01bc1ab035e24fa01ac4cb0dee2c2c5bd4033800a001c41980331042013c01a82c905b600dc01a800500662084028804f009a144c417883305b60b4405588530452080460681e2806b00140198821106600d442541e3904e20bc41f848505a20b5c245885b056210fc20e82850fc900d602781ad105d00ce4198005006620fc02b882f006a06b4425403590660014019883f00ae015416d8837104e001c16481e30a2600d40f882990716211c091882483c720cc0028033107e015c16d8007059200de0fb8035868629ea019c033108e04d409b816b09d60f2c4214033800a00cc4178053104e1064220848509160d5c21b881d10660b6c1648137006a07f41018853006e07dc42781cf015a1f0201bc53f181d00d60028033105e014c4138441090a122c1ab8437006a064c01b8419103a20cc16d82c9026e07dc42781cf0fa603fc3e0403785b6029c168822d000a014c40e8833005e001c0f18037039628b4415403790760da44138419088212142458357086e1f6401b8649073d078e16d80a705a208b42ac8005032e014c4138419103a00bc00382c905ae122c0e481f10a362e540c580370afa291c32e8340806f0eb441d801b06d2220c32c865b17161a9c1e38358806b0014029882708321104242848b06ae10dc3ac40338882029c4198005000e0b6c168847d0916063c0ff822714f606b442588370a2e0e2c0c5882504e2215c20683fd0ead00b609a8137005900160028135026e0052016c34902d100160018037006a001405589a2800b00b40198035000a256433e806d136617bc4d74005806a02040024035800a07ac001802d006e02ac01a8139026a04ec09b8013004a09640f183b30db61a9c3238a4d07b9078e01281e284b30ddc0f141eb8006)) (q (ReplayFast.packedGroup 6 0x9ec01582789087051c3ec483f89960c640a9483b85fe16fc25882b680cf0084033434f86320d3a41bc0ed168914ee339802504ed0a7e1b4829f01050f1e29d83c7002520ce0e1808f018d20be28b851504f920ae22d83eb1689209e0878a268aff14642bf4183830609f22cfc59f0c41087e311821e904b064c513804d045520862678628903b0bf41b180eb0fb100ce11680330451202e0da89fa8ce709dc3ea81888ca319cc32848098a3615fa154c6071805087e10f82a8900f0fac22d87fd895e10223fdc10f0212004a3f9c7e500a6089a1c0c60507011fae013802904f91f9611682270a7e06823f0c4af16b90a5603c82948fbf16ac320406586e20192297c4b705fa14ba143c5d3050d19c63388b6d02551f760b0863c8fb31f5408282768b37132c18c8b0d0e0a166a3eac2770a3a09ea1a2c24b068910de13c851b086d1f4e1ee82e08fa31c3433a80ee8f9f1c1409f46d189a2057a34fc69f0549036e06d86d08f831344089815e8c23199430847bf891211ec20546eb8a661baa262cb1d065d03ce26280f28f6312843d847b596da04ba3d9c4a105ce1ec606d81428f5f011402482268f570b5413381f28f0306bc561476597fe008c00780f08b2314fc2c84759801a066a3a1c1b703562ac236bc2f50dad1d06083836880bb017441b473b94aa28040908a448e5f0dac504471b84960a9a1b8c04706e1184638186108df72e342a686eb8a6a18a2373cb7f176e07da371c5d105150b1625982c48dbb0b84246807c8da30bd436b86650e5d1af61ca855287eb0fd424846b9862e285a358c26505c11abe0228a908d5b01345bf40bf82fe02fa33bc22d044e14fc02481a08ce72c2c518433186520cc232fcbc317e119761938b1486c712cc1b1465189962dea324c0070335191e183832e8347134c19581a28c8b093406482768c3f0ba430645f18bc218a2198c58d0b1610620ebc1d705ca1a0c19845eb86521634114846b8a860da20d1c46b03460da22ebc61304f916b626388868b3f0d54387459b827e1b440a94595890e0f0a2c0ca310ce60d3a2b6c60703820b8220bc099082d0cc634c833080bf049c123805e8a9f04e41268b148a23129c17a85110285110e05984428a5f039c51f4511866a0a92200c14b01321002286c053033d13ce2e1827a89e32cdc2b644eb81c2039c00944e9895e0eea261c30b03d603ba255cb0f02a912962ac81f289170bec16a826503e11216075817088d728645a9804f0105068e0d18b5300a6057a228c1030255110e0588012886f09e413d802b0311106e126801288332c541278502882f12dc0a643fd805a09fa1fcc5a904fd0d662ef835887ef08a41c3822c87bb0e9c1d481c6878f070c11843b5869a0b821c7c02906850e1e02781a08703093c170437b89f613dc2f5436f85f60dba1b8c04501050dbe0f9825f84be0b821b4c4d3065618a21b1c0eb02990d862c6850286b3176c28143558caa0cba1a9c301013207da1a2c32305c10bbe01484f085a3121c1dd42c585f603ac04c814c855f051c111429984ca07e214bc1f503f206f4121428f8bfe0fe2117c46b045d033e25d80ce82a313140a8428b89962382144c2ed101107fe17881fe827f132c09f41238626048a050c2f501410a0e28e8a688483127c177401d803a13ca020c0411799084e02b8362840f0c645868705099604fc0a985c901f210e20ffc4a514c505ee24d82ed08aa136c35b8a5882d303a40a6413f8632187a093c2f5094e199c588814311d20a92092c0f90db9048e26186fa822f130c18685cf14720cca07bc4bb0936136a079c0f302a503be262810102a5035e26085ff09ba0fe43658585161a1b0c053815481ab0c4c59440cf88862c6a039c229045a01cc32840bf85f61e2c13c40bb85d21cca050c4a70289020e195813e80df0a2c1608288800b04e409d800480b314f42c7403789d218ca019c04f1741007e2be80970afd00160148012800714241a840018006007c02c80010066146c0168005000e01740c5826f006e014c03781b7082e22da037c059000200dc019802d000a014c0374033806624fc0da88d4806706dc157400180b200040198833109600b40d9882a80df0164461893f036a235428d802d000a001c0bd8121115501764b081b7125501660378059005a00040198c170a72020c02e8c1705a214e424285330c52016401680010066020c29b8553069218ec277839a8107240c0d5892a805b00a401640598002302c53d88ff11aa069c419401f8006000424282d10106302c03780bf0b0a18a400f80d500b2184c1a3863480b301bc05080bb1816007c02c80cf034e248c2f88926819f23f42f888fa80b3244c0d388ec803f01bc05f85851816079c00f800705b60b445978058817f02ac60580bb0a26028406b89bf13c6079c4b48a690be2277a05dc5131812000405d8827105e02844238513090a0b4416b848b181a10e4158885b050a106c40340bb800202ec05f80d50056007a05fc0a10a2604e4242848b026e30341098007023214bc21a40bb814211f4245840b0176144c547854c817700040508513181a2e7442d40838006020c00080bf017620da05fc0010142007c0158837115a049c4ae40a18002123c23e886d010603bc28d801f03ce00a41de80cf014202fc07b40a1814220da07bc86d01de) (q (ReplayFast.packedGroup 6 0x145c35d8949102e203428185350a72279449081ab0b9e215404d88148d77145c31c89d50762142c02a82cb08f60bbc440801b0d021a9c32d86bb10aa0f2c451896b0716053445f8121119e055c5e846bb8a2e0bbc440848d090611ec24486bb039221b444188a08b070a141e48383047e18e44ea83b106ae01542a3880d07960e7443688a2850b0e0c4bb828507922612142c28512fe145c1a3c6070c0a14cc2814285905224c4142898912a60d1c2a4883d035e24220f3c6070c02146c0f38582868f01b44998347123d20a60db81ad12a620f448480490cfa20a2436c0250d2520a614289888f7f17144ad46b58a2e0a0204fc1e5013d1a0600d891a8c73181c300886c8bcf21440db89448bcb012419c45918c02180c319436b8a3a0daa2a4c6050c06150c14e85e68a6f1804301834909de18e21e6c5ef006e0f32293c6070c0613d610b859088bf21444048834879b17144e043838c02180c485436b8c0a180421387bf0b850a0630386010af908fe246847b077a00b41dd40378c02180c01b4055847e0a041e6805512050a0602a83cd122e21041b5883c80ab0d9c02a889f0501061616e82cb030a062c28d81f680ab01541be897f00aa0e0c1bcc6050c0625ec14285e513110a162f789530b8a261a140c055107906462f7885880ab15241bc402f8a3a146c27b85090502117c017805500ae012c41488311092214442c88230a4e016442a85570412064449f885c8323167414284f50d0206421bcc37d06f221341b3889e86fb145c29b437986fa0de41b389a50d6a26e2060c01901812366303860511b124a649d89150b8a249449f85ef125124fe30286030bc924ee303848d05be120c23d85f312520bac28e85f5124924de2e288588bcb150421585e49267261c2fa897a925f26742fa89908b8b181430085c492571814300899f0bde26742e2c2710b89249e1a485ec8a6f181c3028536924700a40f28bb4923f13b42f6491b876e0d42404c6070c02202202cc6070c060162404c1e71011245e1b9837f12e5244e300860309da18ca2ccc6070c0614f42cc490f8be6257a485c4ef0c65241e2f9896e920726544bf836d109919fe024867e8ad31e942b4878e91ff1d2411c877c8663180c19848978642225a47ec0ff0ce22dea47dc2fb162a15b42c945318a622e62209c04908250f6e3c183db0f1d03c600780f091ef03fc188889a91e712a422c8b1286ab0d5436a48ef89aa18ea476c45509bd221e19788870d3923ae196888891d3126c38f48e3916e219a136c56f04d916ee2ba85bb056d2386171832e889312ec22484da8b5b013c5b442ed862e16b216dc2ed14b10b2616d80010aca0b240fb40d78632035a456c1b3034a2ad2454c8a9115902fe28a80be919b12fc46684da91bb014c5dd40a1824e028416a8b088683093c2dc834091b3151428148d591822b02468c2ff056d233650f86ca919308e43a648c796ea0cca462c24f0b2d230e25c82b6851f0c3414747818f0224b2043c04f010d1e2e16a824b07ed0936005824d01ca19ca1b1c2fd06c51bf604e817d0f16214a1f7c3ef0df90d1609b83448f0320e40db89628e871d0c3c0414585ce0512068c2fd09d6106c06840879466021c1064789892e12543c448c1940606dc57148bd8a2a145c13c48bb835606dc55b428d94420a3245bc653144922d659a860c8f570bec3d548af85fe291c15b48ad94da2aa40d389fc8e871d0c45681ad13e922b63a18a0487eb093416c824f07e922ae17e841b09d609ea454c8a913ee06944f848a9836206ac53047c5896e0eea37ec24d0f891ace28d86b2820f041c11540b58012001c05a4405880a1bf23dbc499093612543db489f809619fa44dc4c1141e054a255c30b0955225e1ac862884d700945a7425f84d6097a449c6030496293a448c891112606a40da89f4912727b40d78a5a912329dc55881a71409223616a82c704fd1e06552878113f5222626a81708e370134027871a8fab106c17040bb81760ba458f40d1829a004c23b80d089e71f5427948878cc6137a442c2e505d21d2a334c30d0cd2285a2e2c51d0b8921f6151887c8f8300243e040b78012001c05b487d819a16962d28254882f0c0420b416989660c04049816890f3014c5a6487789a22f5a2c0c3210b01096e171825a90e70cb40b7486f805607c22d1c3f301a20b6424842eb8a82168a161c1bb05d60b0a3e8c3190fa2285a037c6470d1a01ba181c30305c121b628d857c90d301ec1d540b98022003c05c4861895e1042228c44d08a11a26181857b10b6010a2d9c23b063a0be4430459f861a167a24fc5b3093e0374344433585c6219a06fc0df066a0902189c1030625219e186832e8be30c942f845378a6e140a3e0c0070171199619187c0843f0b5410f45d587de0fb412a429584420a52250c66509410c4e18985d5175e048a431c193044d160658687050b360b542c04861837a183c384866f0b01217e28b81f48ccb19943818b208943129c14441438a720e1a06fc2ed0942037c0a1460f85ea129c3338b110c1d160618c85808c1f0284595860e8c23129c17a86110141216e0fb81f300521aa242bc1b303622812429c029004e09da3e7c7cf0d2d213e5708adf0bde2b721b0c58b06c11bb619985c90dda1a6a078c00701e1212e17f8437056d02960528672908f) (ReplayFast.packedGroup 6 0x25040d58918803300b4012837d0036016c0018055005e25fc48c80190a160ec41a886a312c617144e6805913960114296803a808b22741e789ca807725fc28583d500a200ec4e585570c8216744e88541127e141201dc21b0b3100be012801b035e24a4482402d804a0df400183d5047e00b400d805b004a0df400183d5008a0e8c012800307aa08fc01781e712ce171449f803a808b00941be801b00060f5411f802f03ce271c0d78bd9123900be017802506fa006c4a08945035e146c46c8900805f00941be801b00060f5411f81b7005b18e44e340258036000c1ea823f011600944ca802d1332079c142402d811625cc01289950a12000c1ea801b00b60e7411f80550c0e180430183b10182203c35181b7035e24d44ab890d0b8a13d44ce899b0aae14843ef40258036022c4b980190006015428b80251332142c1d883510d4e1b7c01681c90dc22e344cd402d811625cc001802513320ec400d801900aa142c1a886a30a2e181c30286c70a0607944ce827112ad006e001808b0036145c1be8841068e266c4368036804b000c1ea823f0d69006e045802d10822654012808910e2018c045802f13320094022801b1129022604d809e8037000c04589730762180c00d86db00e21a9c32d8089079e07244cd87010311027e0458995126a17940d6890c806f0f3c44a402f80060f5411f8638805b000c1ea823f005e00b401b863910a1026e00183d5047e027a034c53d0a0500de01b800307aa08fc1b580690bea18e44ec40698c0e123416f848308f626f44e0851b0bde0bac4e1403780960094034402d805e000c1ea823f00aa181c16e860505a611ec24489c712fe2134016851b03ce21ec46c850312820ecc48c853d139608a410087e9071a0d6c4dc87ef12c6111c2e284090fd900be017803680d30e340344037806e181c302884d10aa14f4281851d10b217bc2fa885d127e212201bc0030aae00bc426883d0a0e14841d88037106a026c40f86db0d461a9c36f856b0c8220e42d589368137000c1ea823f12460f3c4114037800600bc41e83b1109a16141ea823f05ba0b4c119826b0fe200dc114878100a219f42e2819110b900de119858505ba0b4c11681e30fe2080c2c1402f80960ce2001c02f0136000c0458055006e25cc4ca850b0a2e02f41c585c51162267400e86a30a9a079628f85330a6a266c4cf85570b3a190201bc02f06fa258c29b809a805f026c0178036817b022c4ab40378116255c04585c5006e24ba017c09b0a6e00ba036c5ef13c900be017805912d500be04d802f03ca01b441c81af120a236428e896d0bea2f641c2895e805f079403685c50c0e123416f848308f602f414185f505020bac49f8549122a06bc0178378850721644f381af0a922492140c03713850796036808b1082255c0d7890d0a9224aa036c08b03ca0a041c9899112ae022c03685f513390a06012858500aa0b74169867f169e243444a823104121d52017c849070a00ba135c1fd0402078c418400381160a044b9899905de210435981c9005a21c400d8283132a015430086030c720eb400186a70cb6220c44a826b07be18ca177c283132a2024142c1b712690a0e40489350a36181c30286bd108206ac48685390a050a061be8281138e146c40488d9128224640d581e510990a061408809006e26f42fa836b13b10a0614088d90a362f641c485e685030a0448081af03ca117a140c1ad036e20c40f2c389113d02f62f983cc8137022c4c6837d134a1efc4d885ef0bea26d449f89a081170e0c11f8285013602f44d282811362079404582ef10ea00a40c4895b06ae24e40db81ad050621121abc603124622641e8870113590bbe1c1823f050a026c05e89a5050226c40f2808b1352149402a82ef0da609bc4ad42ef8a121a045ad83b7136211ec3008489116610441ff87db1026159c2d5863e83cb079c177408b83920a141c1809b017a269428480551352022c4d6855703ca21d41db84f10d01079604d8383017a269401481e5127206dc0d68845182a2442045c09b070608fc14280bd134a0a044d8808b10ea0794177c939036e06b4422895b0507244434a8b908117026c1c189a903920a1405e89a50a12015430382dd0596120c169860300fe006c1db868103ee1a9c27a865b122206bc422895b004a21b444c8071011604f45f8815f17a10a0628480550c0e180c28e83571272079c17789a910ea0edc34086a70dbe0a0c0e486e1135a13d448881af05010a0e141895a86af06dc140c84500da256a05ec383047e145c140851701360a141c180550c0e18144d480bd135a14ac2ab85030a6a14e44da891106ae21d41c781e5127206ac422886d07c30f4444c43578a161a043518b8b0c82173429840bd8c0e14cc301858e8137181c301809b07c2026c14280bd07620ecc1ab403b807617bc4ec4357870608fc3018639138e21fc35d870105dd02f604d8383047e0d5c02a8829017a2054406886d073902f63018881043602f2440c3cb113920a61c1835700aa08fc406839d004a026c41486010c0602f43808189047618d2414c09b0d771aec40ac60705ba0b4c301858f017a14fc11346bb83d21aec48081b710da20c235dc1af035a21b441a4583913a223c0d6888a81370f241ab8383050a08fc02a86070c0a120c30184890c7227541d885831396))))) (q (q (q (ReplayFast.packedGroup 6 0x13b427780d501221f543d78057074103565d3800d0fc9027618e82f7037a0e0400c8b17006e00b4583817f0a9e00a4039879f037a0c740b384e709de027411387e5172a1384006409d80d608943a1402d806e0c740de82f707020064000854f03de09f428c809d012e15cc0398419030e00b204ec001006e07bc13e85190b52159403f831d00322c5c0de854f0afa156402a8073014e024c04e81650c5e035430887a90ee61b8c39b40d58e221c8c01a8716813b1e84308871c806f006458b81bd063a00dc3f2813b070e13f41df82f703e2146c06a809d09da05f42a784430002063c0b542658af618ca0c7c417029a12e42be413b863a0bdc0de81f1006e05f400c8b170fca0efc06a809d0a9e110c1ab855904c903560be851b063a0cfc1ab85590a66106204ec2f7037a07c401b833900320c7417b81bd03e205f42a78b17006e1f942218b15077e146c12380010e86063c1c3811f09fa150c04e813b11aa0e84053864b0876115c3c3827901aa131c3e185d10dfe0a3213cc81105150276316862f013a15f201bc2f7037a07c418e8019077e146c1c087af006e15641bf84190a661d0a132c2f700020efc0de81f10a3613b4132857d0c2e05340b5426589da027209dc4ef07c6027620b816a806f1b0c0278356802b30245c68356800306f400c82f7063a000424582c905c1000618e81bd00022c1c17b801904ca0b8409b8147002a00da02bc05100ae089a01bc1bd00022c1c17b831d00320994170847d006e123c1dd4037863a06f40008b0705ee006413282e10276051c37e4001803215940008b17063a051c0de803709ee15e45e98227001a0682034c06906a2202c533406990ae29dc0db89ec806f0c7400c8565000206f417b8381004e153c03981ef0ab210645ca802d8a660d1a00cc2f705b21804302800304f200b417585190b860bdc16c800304ee0c7416e802d03e2214c13c82eb0a32006430386050c02180c20380e500e618cc277850300d214cc1cc402d85ee0b64001827701a609e42d4860705ba1814300831d0b22059c2bf809d0b8603b4072802d006e1c4c288874a813b0b6417b800304f216440b38277117a170404e402d805a01cc5ca8226813b00643008603122618cc2778765074500360068007013907ae0f5815286a715ec1a9426d838a09b21c5c8c711d90e2643382070d2d0dd61f9810b087108562ee85d90a0503de22580f684272dd426d41d3861a285c329836a839f0c1425c80e9147d07360de8227164a0dfc0f841cb8ce2054a0d9c66716221b5c58c860c81930b9c26287b0818b1acc11140698ab201a2040c49509b500b601384e28033244c00c402581921b6200cc081004a006406286050906180c24486c5005903165ec8081804a006400188db03522412012c5530049019e41c80030362236a01bc0030102235c43581d3128900964b180198a6e00dc00c8025000606bc0da88d2806f01ac0128019000620c40d4882c804b154c012806b109900962a98019000623c40d389188033019c2a980190a4e2504012893d0be615244a840198aa62f6400c89a513960f244ca401980ce06cc5ec8003003200fc4c689ad036a21140e583e08033019c0d98bd9003200dc00183c911f206d442a403780061234241847b091221040da80c48033072c00c80371335072e02486a1042a27ba0d9c939129206cc1e489348367015c109848309121a3c33e8025087102060018081039e23d2040c1cd039621fa033c5530006020447881b300ce06c4426406785ba08cc165800303e223c403381a5123106ce2a9808112fe26941ba85530102009400188f1036221340d28919082622e4024897f08f612244dc840b07f61f5c0e58b9b10f50206001808103660ddc3c141b3800606cc46f437586ea00944dc41cf839e21921c2c321037a092c58b854f02760b2442980130e36218a1c1c31f10410b1e16a82c704ed0dfe28d818686fb002c59c437985da2c2c2b1437385ce191a1b5c2e710cd083618d820c86cb0acc5b14357863a08ec2aa412182421a42106c2b304190d461a5834915850d1e37483470366069455842f185e21ec2175c2dd05d50d1e55281a915850bbe26a863c85d7000c0f942df8476027a169c2e30c8d09ae24d826a8557135443942a786e6281a14ec44b0202226a142c08905d20d52141c3d709b900ee01d8adc85031ffc366426f81ba23f2135c4d9047f1adc16d4203825e2db434d832e84030c140a641e585ee07920f3ca6f14ca06ac4f941e584960acc13d419184960acc18d82a6830b07fc35b84de82432dbc26b40c184762cc205ec1b3034a2ada02cc0591595027e18e8b8e8137133c248408b86fe1cba044c45509b501b601083a280b32b5c20e8a5280ab15642ad822c808b14643098bbe807706cc55f402f86b610d2016c90f120e270a012c4ed124d006e26a863280330f2c1e488a28007000c1ea801b00b600941be801903c6151402b88d90a3a00b4364821517b20d941d1842b008a00bc4f083cf114900be01783cf00d900be2f788a6805b009400c811f00ae15141be801b00b6000c1ea82d305b200b45ec8365074610b4215845b11960aac09088b9005609bc4728184805b009400c88d90a3a047c1be801b00b606dc4a68781053a17bc4a84019803600941be8019005a06bc0db8900805b) (ReplayFast.packedGroup 6 0x3e4106428f874e0ea410a821084ff0c942ed862884170da41f584d30106082c21c427989a2292c0af42718a6a09062a6823d8a2a144c1b2423987d612cc2df80eb0821084626783eb0656292c1b4815f10ee082e21f845b0a1d081625c83eb0b7e03ac22d840c83d70fcc08580e10ddd077e24c82790cd5076e08a82ac83ab2c4433386d703b60a920e8c4cd06fd071e2df804283730b8c1c441a5857e0a1a0ccc0eb11e505ce18581ea822f0ba453f40d589a2277205ec2f7172d02560a3886f01e901d605e80d480db0c8c12582fd026a12cc075836302c60584036809503a2148c1f7856d012602340098117009e06640af848300e9045e191824b0a4615b415881170bda01d61a280750b8216e42814117849608f408b409582c6058417e824b01d60d8c11e84b3064604d415485ed068a2c5c03a85c10b72140c08b80950c6d045e2ef8636820b110c0af40fd86c603ac17e881d03be09da03ac0750646092c13f802903be1fec082841107de13e423f8013038e02cc0af409586d20d84102406d80da05843be406d826a0bf4075836302c6092c11e81610742025417e80eb06c6058c03683330d321a0c58882e9049608f40b08075052a1e6408b844d0f4603f413f85a90b8216e40d2860d0b92128c1b4878d0abe0d8404c81c681fb06e403f817303be07543a34095826a0bf4075836302c601b419986990d062c4434e866305d2092c11e807f02c20c8c24c8241089216a4511827f02e6097c0dc81df052a07543a2406d82c60bf412580eb06c608f43d0806d071e01fc22a80950ebe08dc199838b0d2e1a6434d87050d0a1a0c327820b01fa029c04186650f521ae43ce420b82c61e84075841707ae1e4207ec23706121d2c44281bb03aa082c0b981a904fe16a42fd409585fa092c0758363047a0e3c0b187a100da0fbc09a80fd0886024c04a874b0f2208e41eb838a81fb0c8c041866502be1ea43ce8483022e2c5c11c874a80db0c8c0ab839905360d8c1d187fb0126092c07582fd005209fc2e085b903a203f416e8135055208f4138815b02c2058c147806d04220a7a036c3d50a0608ac1d58533080a01b41ed41d1849603ac17e836307461fec014827f0126056c11e816102c612cc09a8523074206e40f081c7040a15840e886a487470d8c17e824b01d608f40b08163026a01d41d0c8930c6d03f607e8226851f0e6414d836304e2055c1c782fd049603ac11e816106461e4424b838b04660a3c3fd808d00ea089c291428f84660bf407583630052024c13f85230b8216e4115858506c20a3c464439986c6092c17e881d10a602343fd42718a5e09c21c7c2fd049603ac1b1823d02c21dfa138c08f0ff508f641d85bf07f907462d4883b06c601fc17e816102c603ac12583eb08061f6411e8271071e1154569839914da1cfc3bc877f03a212ec24c88b509b50e6631b84550dda0da2082c24b020a09fa1c7c75b0ef61d1c3cc8309046a2214334844d065e1e8c34c83690d0617240ea81a502e60fe214ac36300ea03ac25982dd026a134433283eb092215841c782950be218da1c7c41707550e361a48000834f280c0d38a74853f18dc14f82b886ff0fac22c8438856f12d415b43778026070c5cf83c5033d0dd61288a3486cb0c1446140418016001c08e401d80822f9c00e428b85160b6a01dc03b007d087e192821e83af08d40eb435585c6130a1a8c1370cb9022e1bb808a80cf019c496433f89a20dd2013c31b06c90096013802485d712d42dd42cb85960baa198c543078d0c4e09a840086070bf442141d78612075a16bc2d707e90b36166878a817f144c05f425f8006097a14bc305008615ec04c8417084e0a5a16cc35509b50b263008302851b0ca4170428b8cce1b3407b41db8b52076a13dc3690436020a13ccb35089101ce03982c1093d094e2608b7a8483126430f42138d3e0cba100c455148107be22685d30bed079e26084550932136a0edc0d311e506b625f86208103113c04041a58bee1bcc199418f885e118a0c3c4b90401050619786f30bf104ee3e7836a813f079c04f8aab034e27fa06aca61035a2a6204fc1b1034a27e2039c073048102760a081db150101ce381865511c10176109833280af12ac1994037864206f4116813506020b841288253039a007e0468093002500661ec8782802b15a43a4400587860f8a000c0150592006418e854f037a0bdc16b885300e6000413d827714be00143d7805c802b006418e854f037a0bdc58a8b17048e00dc00f8b070f5605fc01480730662005404c809100861f540de831d00ae110c113805302be13443d3877106261e6a02bc7350e3e1e9c2d987a4802b006418e81bd003e2c1c0bf80370a9e00a403983310b0a005458b8057013a0f5c3e388170ca2200204ec1bd00322c5c01b831d162a007c58380290f56005426a800101aa0f8c04688ab0f5e1cec029864b013d015e18e816101a9007e18e82f7000200dc0f7827d0c2606f41c0851900322c5400a84d5005a007c2a78073012e15f427e878a803f07bc13e85190c26153c2ac801f0afa110c04c816a805b08b40c38226802b00dc0008015005a07bc2eb402d863a0bdc00a803700322c5c58a81bd160e1eac15b8029008612e406a4015837a00b4583817f002a00b404e879f006e06f45838029063a006458b82f702ce)) (q (ReplayFast.packedGroup 6 0x8ec361831300a9021e21d8bef073d013e301809a80170f8c021857b0c020cec1a4834b0016031c33281130f821abc0c085ad009e021c03483770d1106061568bef0e85031e19d800b07c613941a4834b018e02d43578a330e860e4419b8bef0875031e0b083490696024c0428111018e03d40fa819b03021d0c0be85c70a99052e375814a82b31bac2a68517015d053e0f185ad0739052e2a681498a26217a097c35b0a6a10ea094c57b0086109c0fa410d899e17c207ac5a70c862fc205ac157016a0be435586ad009a02f43738bb71429039e332864904f103861d8863281b3178c15640238046102a025c0470096277206ac025081d032e26f87b50d9d021604b80848123007c0a3810d06e90216048809901090146060805103e501d603a8a6d155206a456840b989f2062a005c011001602e413c40af834e2aba04ac23b037a0be450a80c080ab0c740de82f9018201ec02a857c812705ac19d86d0810b05ac19d827880fb05ac0ab8876801f0c7417c86c305be003c596870105522e52007c31d037a1f94361800f075901ee0fb851b03e101c62e087fc80cb12d4457405180522e9a002c005111100c61eb878e802f180c0de828c8013280455681ab157d001626a816f09aa23bc0028009002e08e431e40178bc20c0426781350c060fac259849102d213540ac863d056a020c06a807b07c6292400c80650e750026477832b000a04d430184cf07d612cc2488169060208441058369002206fc04683a902260b841b182b50b420fe4004845b0811002626a83e30032152c427400589aa05bc47784cf0c060c0409a84d506561154018878907c600242328017011a024c0a5863d000a17642ee842308560ec42488365075616a42a8856d08360dc41ce854700a1001626a88ef000a00c400480170c7a052c0a3809308ca0f8c3c48455099e180c09a836900ee10842d1801f020a0dc41ce854701b20d942d480518bf61bc433183fa802f13544778005010600c400484650f1211541958301026a0bbc25c8187002e01441e8836880a323bc14f8187097213541f1832b099e180c180813507be124421083f300a20dc41ce853301b20a6447d4051830e039c06984d507c60c0409a8b9f05c20a6406c839d00b60ff40974031852e18f2004c8ef09aa001400485dd0bb211542678603026a0f8c018808d0126052c17783b106ca014400981eb04360eea028c08306e20144027839b00322f2c5598af5035e2832018c4d511de0014004808306560c0409a8401029218f41e88017812a032a004c083099e0c041fa843b08720cfc31e835b06ba0fc400f83b1030e0d94004867904f62ec2004c1f703ea00ac5cf400589aa05bc22a80f911de133c301813509aa0cac085840301a60014232842f084a10b41b4863d097210a452e800901c20a7c3c483e30b261bac1ce805b07fa04a2004c0f500120a5c1d540058806044408983c9021623bc1958455060204d426a8415002e00c400285d90bba01c40738b9f054e07e41d8863c80e30c0409a861901ea0efc2b68215047a18f2002c1130792042c19584cf0c060c0409a836917be10d423b83f1079601f4073802307f20efc1cd836101b20012018c10b099e180c09a843108660d6c1b4863d0972124452e8593052e0a7c1af83aa802f053c09e84d5039200641f28b8714360f2c5068017147600c40388ae9010a19645c58261015e07f40d18ab304122bdc1488aef06da14c2201c3c9080313540c3863c87f313dc1fc43fd96da1b3c1fdc4bd09b50fe627d84f904aa2e0a1fac43b06d2143c041407b8656133c0ab807b07be082c1d585f10c3215b210dc5710aa20d9204ac157026a0cac0de82c9099e0c0404a821b04f617c430c429f83d6133c14f80930792041214fc301026a0cac0de83810c060d4425c818707a20a6414f836887bf157443443d18bb217741d888af053215b2070c1eb065612e426783010132105c2bd80430a5e031c1e885bd01060704070821507bd0f8619584cf0be21784332811303d307a415843df8b2a10fa1edc23706650a6616a82988563092c15843d3893212543ca43cb82ae05ba070c41701c214bc180813507950f462bd80430cf207e21e5c05107962e7c1c043cd8722088a1e5c52f082e026425b8301026a01442758b9f07520a9c0fc85790ae6140c1ad83e507790a9e00186b0811711c404582a715cd01f60888a4b173e01f21e4c08d07910efe011839e820b0c9c0824159860204d4085811102b2055c525887d173e023436e40cb819602e41df435f801203d2063c11102ae292c5cf80c681ab010c3008417096e134409a83eb02d2101c24883a9074e292c5a385b506be03521e4c09314950f1e0118186878703d4009808d030d0efe4f780f4877700441f986e4833b06745f283828197003c00380f4812b04d40de809501960b221d2c5b10bf505e6066822682ef05dc0bc83a4876f020c41987fa8767037409543b18aee15c428143ad965a09521d2c61b0c7d0e8e24c84dd166a1112050c66701410e863028b64873300ac0c5438f84a2110a1c4c4550f990a0624c828103cd0dfe10688dd004d0c8e25f83d7074a158c056858907a50a7e2bb8360819b033414f42dd88aa0b62167c64d0cd50afe3998b3501010a7e029811c85370b3c2cd42958cde1c2409f883f0b92) (q (ReplayFast.packedGroup 6 0x1e6c0448734816b028c07b8497097e112c05a84da81ef028c24b871f01ee1b2c36687050cce048c14487710ed2015435c875c818f1c7c135860f0ed5028e005879a81130c6414e402b862a0a72005c78f006200ac04480a3025e0cb409080fd018e051c0058664828f0b9402883070ee1002e0ab8305026e0434005822111260aea097c0a3024218b43be412181fa022426a87dc81fb001426a80a302e218b43a4845509be1b343338b1103fe111439040f587ce11ca051c03101460224073c16111dd028e0028497014612fc26e80b58d9a199c05a40d5826e199408980bf812e08740c840a181ba16c451740898e6a028426a816f0982001424b80890d9a2c4431680be8143039c06a80a081cf1cd426a816f0d961e9c58684c116f600ac3b8834906961602070c321172d035e5ff853a8143028425f87ca81ab1304050405585660002015c02b0f1d01162c48054805700c402280c700561e92063c0050e9103063668b11017f1e942228748817b2dec3b840b98b8203b40c140b781ca03b400940b58e3e07fc3a4404580620112051c7230e9a11540c24045808a1e9c22a84df0eba1b2c38282ec808b18b402240a1892e0a0a034c34900d1026e16a80fc812f0c6c05e4095854221e2043c0050f35000611d8000810b0b9c1094069869601a203ec2cb06dd01de17d838480cf1264142405588aa2332028c455110d013622a84bf0241011601880050efa148c1c5402b897a0e8a014c4eb030d0086417854c803f06340158029030d003e01083c68017133c2f885e1018d0016002800b04760e3402684d500a218cc2588601000a002c0078045063a08ec0de82f9069213940b583a106a60f8c018801f0c260ec40ca80d906ae01540a34051801e133c2f8800509aa002c026804507d6180c0b5816906260252022c31d037a0be409b81610742011431980e10c0215ec04b404582261784105400f801e01140268005001613540b5816901320252007c0050016011426a804d00a218cc300831d047606f417c84e505c2003c5b3825509fe2cb41fb400f8476003a028c62d099e180c1f582f909ca05ac00b84b30136013c5b383df0b4a0e0a022c04d000a002c11d81bd09aa011402886890c65014618e823b037a17ac028820b0222192c3f24051837a188c1fb4045800a13440268161026e0fac005831d04760be426a80450c661804258849100aa1b0c058818100a1015659683df00ee0732022c005001606f411d85eb09aa013418e8349008a116c1fb806b0c46021410581110341011602a813705f2005c0b086c3070601440228619081d015609b82f9002e18b40b0823b0c46082c19f807d0b42035402a404d800a002c11d838d000a002c11d81bd01421a2405a84d502d600c4002800b016a028431680670c020c740de82f9026a00dc1d080b716ce0f0c1a4801f009a03641d84067897a115411d81bd0146021c1a980310f12019a05ac455000a002c18e823b037a0be426a8137014218b40b080a307421a2407040a391d206a2050c45507a612f426d86cd162202fa04bc0970181019e06b8066813f1d84056873880972c4402540938ebe28dc3a7408b8e5228dc39b40878e721e5c3b6826f0ee9019e520872a808f08043b040258ee223dc39a4023833600fa005c00509aa0d2c00583eb008e078c03386330962022c22d80250092008c031402588b618cc0f1809307c60994021882b1076021c01281288127078c1cd408b89aa154c035801907ca022c3c1404780160fac00283490696135402386330962027c03586af08b6008c0318bf106ba024c21d8205039209c41f18031068e1aa45dc409f89aa18cc002834906960be43a1855308b6021417582651056153441d8129004a04ba042c4d50355011e005800506760d241a582f9099e011c26785530dd6116c2a685170292144c28a81f3081e201c0df80a28097284c05040478e8601ac042845b0095002e26a800506760d2c0e0804700ce18cc0d3800b013e1abc0a7409f8cca1d64073406785f2133c0ce85f10bc214fc286819f0326164c10680070171011e0e08455000a0cec1a4834b09aa019c357809f0c66069c268800b02be011c07a83390af60d1c018839715b5027e033800506960d2419d84cf010a0dc422a862d07a612f426d86cb161a1d742b18734810b0ce45e2814b068d019e0e084d509ca001419d83490696019c3a1809f0c66069c268800b001200c41328043096a02145f78515016a15341ad82d1087d021626a809f000a0d2c1a481c10c66069c0058009006209940428222834f13540b581a70393105c04c8128813f001419d83490696133c316809e817f1da433587a4813f1d0c375854d0a2e02fc28a8767013d070622a84d5000a0d241a5855300d6119446a41ab87c600c400441a98ee229043d341a78e6a1d743d383230f1d064e0c98592833722b455381a9159d064e0e084a48317133c311843e812f025c18e81bd05f21394042816b071e0b820a3c53308522ee200fc00509aa06f417c831d074203840b586330c0200dc164825107c608ec1a480c10066007c0a38ba105461ebc39d403784760b7c0c9803681c30d240b086650226014407080d9832a0362028c23b037a0be402841818c2e15c4372401f869206040b5801f0326076a0c0c6650226031e11282ac8137) (ReplayFast.packedGroup 6 0x62a078c62d01e21264056c315015a0e22078c315098202b40aa8b0d0d96020440c40e781e21c9201dc079008e012c52680e70036001439284cf063e180c0738135000a002c17b80f507d60d8c07587e110c220ac1d383b902fa17042dc8019042a140c131826706960e0c299803a81eb1cdc078c2f3097a0afc3e440e784721cc424a84550c5a12f426d86cb0e0a0bb43e540cf86f2206a023c74f009601e40068a4d008e1c9c0678761006a1f9c18d824b0566166c36581e70ebd033e3938455019e03ac073879b00aa1f9c0f285a901e212643af40f18982136c14e86cd057a2c44306875e80ab040422a805481cf033c07584550e4e039c41587e7003219b412940cf88aa1c9c26080cf11ee136c3f386cb161a039c3cd80ef057a1d7c15f87f481cf04d430180250219033e24c84950fed011e26a816b008e105c04c834b0251011e29782f7008e16fc17580eb013f0d24045c18904f9011e39384c1008e02043ab40478e4e18b409a86010d962c341298047092a1fe43f182b301ea025a023c6cb0e4e115431687610632022c159804681171f34023831b0496166c04f407983da012e025875c808f011c3a8404b80961da2022c8e90089019e243886080bf040c2e9841e8097039c033862d06920d2c02f845502c20bdc3d28087097623a426d86cd00961c7a02fc00d09a618b40b082f70656180c09b81310b920d24474808b095e033c3cd84550976112436586c100be092c04b815102fa12441f3841f01f2020c3e0871b00f2004a067c3e100bd022e0b088e905ee134c301813700be092c1f0812f012e13cc3cd80f10892033c07c808a826318b40b082f70c0604dc1b48349004a017e47487490ee21e9438f845503760bcc18785fd026212f426d86cb00be1b32012c0250abe025a0b6c743068e0dc419c40cf8d961b04067879280cf019c3be40e782da039c38f417d891a1f4a0b6c49b0f4e011618b804482d312d42df8b3e82a304241f7414f8ee2048c3dc406780ce1d72045cbdd0105019e033876880db13441828601026e073c3f082eb051d019e033832d029e0cb429188eb02a21e6c25d805d092a1e4c41d806d06c6159403f81d701161cf20a8c32d0a4608e40a884950f25054625e805c829f23ac14b800c80cf23ac0a780050f3612ec18480670f49053e0a78309097a019a0a7c88506120cb426a874b097a08d4006805105ba0f641e98785090a01b4415877301161e6a0a5c2170e8100765628abb14a2290c55e801d158d0526159824b117a15346048535004d051e22983a482670cf4462836080cb12d446880650b7a163444b40fd89a615bc2ba80fd112e0d84309843c825f076413f412b8aea22ba093c2eb096a162c2c683610b6a0fb420841218c4609b41ac40fd8ade15d41ac401f860a12e437a801e805b0b54127802c81ef184c21b40f585aa0a6a063c4cb026617fc07a820681830bd40d940b58576038415c40ab86b60e7a049c0f903a1022e2e98103089612ec582805d0d2e11a432b408982060b4c346867a80ab015423488f680bb115402e400d801a1e3a02dc4b10b7e212a02ac3110ba603ca01bc455059d00c60e18012801b0224006803700b60154018800b0f36022c196803111fe0e2a045c8e70daa19543658661011603dc3b8408b91ce1b5432a808b0caa02361ed875c81170cac18281350c0606f458b83a1066608cc2f583b110b60d9203ec82509d5016e006832d05dd0156155800c807b0bec1a2403791d60032012c03d0b2614fc013402186920002006c77d01120034051862d0041008e08181010e55008624b844b0976030426d401781a603a4071812b01f20412006c497001600dc00b800d00421e6c3b784bb0896136c36586cf0d822db4327810303de174c22885a907d2107c069877707ce02d2010c037002e2224006c00b001a058424b879b08960092006c089063e0bec30184d5149a04dc01081bd047600042f5835104be01f40f883e300620b34055800d0342008a010c00b0112293424b879b089612ec26d86cf16da0d2c3cd87710206068c269831f025604b4069805b06921d0c3758020802f00dc0448603092e002c02a808b026a0c043cd84bb0896136c36586cf0cc22db43b78763020623dc1d9872d02561ddc26980d3096605340468093061e1d4c00b85d509220c4c1d58369016a13f45ab409384920a1a045c79b0e320a2c3b14055806e0154051808b02c2112c24b80248117028c22584bb04760be404480310c5a125c26d80c70d990156044800b01fa18b43cd849702c2112c25d84db0d9a2c4404940378112180c26a80370496022c02a8b1706a204d40b6408b81161df2053c60305f60d140df8325049604dc2b6817f02fa0d643fd836903d2020a045c0a3014e05840458734814f022401b80a30c5a0bec1598497089612ec26d86cd04961e94093871e8117125c015875c806f022424b800b025e04843be8603006e1e6c05384bb0896136c36586cd161a2c440a881610c5a022a07ec089001603f43cd412f82421df4044849702c2002c3cd844b0976136c3668b110c5a024e045802b01250486044849700161e6c25d844b09b61b3433380fd0e320a243b140fd8c5a125c25d844b09b61b34333876905b6077c39040f7860e069432340b589661042044c8ef0f4e02d40b0800b092e)))) (q (q (ReplayFast.packedGroup 6 0x16f4309825700060c74000816b0a5e0624017802700aa2e3402080690cee0b54181822280ab1c1c11581970699010626a86330b6e16f45d58b8d07ca0d7421d839300d100be26a86330b7a000412b8003063a05ac29781890b6e0bdc3f9865f0c8a0d340178197008201a2026ca1113d610745054049878a0e1a020c22b044e14cc1a6403b83620272017c0310fc900ae0a188a8804f1f9416a81c306060342009c04906721f945ff82c680170f545be40078c4e002c115400180020032002c36107da00aa000c005082a095c0018001000e135431e82ff0c76164409b8027041e02d40094027896a0bfc19380830296009c2df883b05d6071c09980fd04620ae416a884a804f020c0a584d3064e04dc60284b505aa093c16b8231074e16340958360800f1354000863b09a618f417f8591026e095c001800700260ae405a81c5044201942ba8896802702cc05881710a5e0a5c014841b0605001e12b800309aa000431d863d05fe16440028415026e020c00382b9016a042408781c3002614bc0b8400789aa18ec041863d096a0bfc19380070b7e20ec17581c7109603f4066802e800f135431d863d08c2115404184d305fe0c9c0b8852f076e2fc400d802511a900061a5834904ae000c003803b026e13542c880bf00020fbc221832702ba009c03880b90df605b2017c2d5049e0d841144027800e095c001813709aa164401d80bf00020fbc22180ed095e001431985bf0d16019c3f58441077a0f5426f86cb0e0a1e9c091877080030004316802e80030d2422a8257000600040b080268077055c003402b84320d041b040078692001c17b825700060c9c26a80010056020c319834b00b620ec175802c8057095c0018001000e0bdc09b84d50056092c02d86331126087c1a5810706d100ae1a58005082a095c001800105ee001c126811d00a60c9c26a822702b60b5402d863302da009645e86fa800f0d2412b8003000e0584041800100a9001e12b80030002001c17b80250496058403c402584ae000c00284150696000417b832702c20092003c349000a105412b8003064e1354000802b0106057c1f2863308ea1204003824b177a0834425819503b9001e1a5816109aa18cc12b800300020bdc19380070076018c3b287af05aa19ca01dc34b09aa18cc12b8003000a105422a8461064e00ec313804105aa08b4061839e8083000417b8327026e0aa442580f70ce622bc13a853900d100ee12b80030456030c46a4007800e1f9416a80f710a62cca015c00504ae000c1a58001082a115426a846105ee0c9c0b0802504960524413804c804b0104052801b85aa05e2008c8d5018a01d2004c34900550016051879b000a095c00184d50036009400880b1016600bc01d8019016202cc01d863307c201ac038834906960022017c1610155004600d800505ee095c00184d5010e00bc31984af07d60c9c3688137009e0ea413c80ed00222cfc0c785c10b720d841b44087800a0094043825700060c9c36881110cca0bdc0b083490696027a055c7a50f26036c38f409f8fca0b5403cc0a510a6211c30a8222804b006c0028079004900ee22d882b002200ea03cc2570006115426a863307c20f94268807100f20d24193834b02da0e540ac407987220e4c1a4834b0e8501c6112846b070d00be1f583270da2042c08884d1026e116c0788807002201c415485b90a060cc40174025800a006c17b808709aa0d24319834b004a135412b80030c660c9c36881110cca134403c86fb0fca0b5445e407984ae000c22a83270da2044433287e505aa013606b88d4804b13541f2825700060c9c36881110cca0e441c9842f06d216340d087428037095c0018005010e006c01280b101660134316816100ab1154013404d816e05a201dc0e5002500ae3a1811f0739009e3d384bf11d2136c36686670e921e4c178871e804b095c001832709aa0d241a58025004e01ac2a9845511a9009e36884b50c0204dc2148465075205a40768278804b0d2c1a4825700060c9c36881110c02035431682f70056009c012402b864e1b44088842d0fca009c16a80d70739009e0618bf70455009625a87e505aa071442580d70156291a00dc00502c2095c001860101aa0f5431688e90f4e01343b8400b844e2cb4380853d0699001612b800309aa1e6c005800502e100461f58836800b0c9c0f5852f088620cc13c4003800a01e4023804b001a112c17b84150e6a0c5408080ef00562c34234849909361b2c07984df0b92015418d824b0566006c1068027144609dc1be80530006046400881390faa00ec2df8025013e1f443de409f858a033a012c31b004a18a424087bb07aa0d8c0f084e880770acc12582f7007618b4056403b89261edc20b803a80ab1cd40158499001a03d4086862d00aa071c04f4055862a03bc33a870d0056126c20a814f00aa1eb2086c0550ee503d60158495093203d431680550fa2201207ac0551005033e159824b1039027e29780eb05ee16fc175809e80770534279850103f5006e0698315097604040e540058f3600ec03c80470096033c002801a819f13540b58239000a02b60568495019d03c64158269100d0016002800b09aa05ac27284cf063e180c18a84c105ee03c41f587e101d60e9c1ee886110560e045a285c10032110410a850309be0e0c29e86cb024a) (ReplayFast.packedGroup 6 0x2ec08b87930d2e0fac22c8206801b16a4000832d0b7e1e4c229870b0b920ab423c800d03c61d74121843b046e00744fd400f80021da427784ed002e1e9c3e8879b03321e4c229832d0996003c3a4824511fe0b9402b8acd079e167a007c0010ed2003c3d284ef09da005c3d387d10f3606643c984530c02133401a8771026a0cb458b80430eba090c3c783db046e2b2424e86970d322b5456683ff018e1afc117401d88ba01843c14017802e16a4000801d0e3e059c3be801f0016008631587a480170ba408b817300161a6200fc30b000203e407f81010ee21e6c2f0862b03a21e9405d8792803b0004149862f0ef9005e00e80170ef90076000862b0f4a003e185876900020ba4149871f098602ec007879a80370de43ae401980321e9c41f8b0d0d2e132c199823302e6045c17287a50e92180403b808c8033000431587a5002e1df417484c902e5005e317800080230594000400f83321e4a004c61d0f4a000431a800f0f2600243e8879a801f0bd406f87330ed21be45888705052a1bdc3b8400d801e3052005c4671439001e12583210552001c52384ed15a9001e19085e3000d0006000879e80130c6426581d50e1219bc09f81530b92024a001c0130ed10006000876908aa002c25f8003093608fc26d40038e3e000c000876880071154005801b003a058439a80030016000426a80170f3600241f2801909be1b2c5868705069e20fc518813f007203ec29485cb0152161c3d2874902ee007c01f400980220074000800d1056201c22d80e9075e1d241a48008802f1f44005400380060072008c01d0006002c25f801101021e4a008c7490d9a1a1c0508792800700040068003060206f420b8099047607c403d83988007000c25f80110042005a008c01102c20072001c0030ec20086010804500150086008816100160c5c008804b0b1206b43878655066a1df200ec00311dd006e24c84bf006d005e023817b0e29004639a875d06f2002e3d3800380021da401080270046009400e800d052e00a4001806d0f360c1417581cf0656134c11985230016162c2c681270c460d842da80e30b2e10f408284430035002e269826d06d2225c2e480890ee1000e01482e300560074006829700da1e6c25d830505d6115419584d3026e180c199805d0d2e1a6434d846d08d211bc3608b6d00221dc400b874907aa1d7418482c3048e0b84001800b03c21f1200bc0170242049c1b4402b803a003414b806d0f360c14175845509a601441c588e7060e148c3678b6d002e049c13688970ee1009e014879308aa03742d884bd004d00a600e877c804f1254171808105b21b34160868704b5009626a801d0c79008e00e81ec8043222400ec0010ed218b400e816100261e9200ec62d0f4a0a0439a401389421c7a008c44d00bd00260ba8a74800b16243ae4003891e05f2000c00109aa05bc00282570042000a003c1950561001600682570006001c26a800102de13940b5836301d60bdc18e83490696002431980130f36023c29787d901360044127841b0f5e00cc08d8bab000a1704417840f0e86118c08f801d004627a40db8a56803b0d9c00e4013895e0fac0278861074e17042dc821506c20e0a004c52f01d616fc175808a800f000426a8c1909aa00040b5852f02de0bdc1a484e5000e095c001801108aa0022008c24b112619cc0e1821f00f9002600484d5000205ac297816f0692004434988d5068600aa008c001000e13540b783490012004c3cd811b02d614bc12b80030652009c008811f182a065c46a83430a9a2b041bd803b00990046000800709aa05bc1a4800902d614bc17b825700060ca411582270c4a0b541818673004a034c560801111760f54065401389aa00040b5852f02de0d2417b825700060ca426780130d2623543758343070e22a2009c02d0a5e20cc0148012805b01ac2a988d48053133c194811f005a3054013843b11aa065c31182cd0049004e26783290456089c31182d50ce6009427588d506ba197c21d4009800e095c001832909aa00040b5816f0692119423084cf002614bc00486930e8601240344013805e1bea004c00709aa00040b7816b06921184232852f0026305401484c1006200241ea84df0d962c3405e4031981200be1c8882f0a260aba014c4d50002001c0b7862d01ce1cda009c4d5000205ac12b8003099e05bc1a482f70652089c16a8303004a1d0c1a3860b0189001e00084d502de0d2c12b8003000e13542c884e5012e070c125831d05ee0aa4000816b0a5e18cc25a82b3005219cc017803106fe0864115400786960d2426a863300521e6c2f4800102361154230825700060c740b5852f0062009c00380590082004c0cb82411181010612b80030456030c380818900e900b60298095169619ca014c34b005200b4018c257000613542c881350a5e00045b3803108aa0102018c31d05ee0acc38d803101c10106297869300820e1c27b8539031201a2020c52f0d26135431984b504ae000c18e82f70692010411482d501ee212c339830304ea224405783cd0aa501060618742805f03dc33988af032e13aa016c001149900a626a863304ae000c18e82f700520adc2ba802d069210da014c4d50c66164412b8003063a0bdc00085bd0b6e00bc12582b302d613944198303076a00a408a80d8805f0d2426a86330b6e)) (q (ReplayFast.packedGroup 4 0xba418383730d321a6c0ea8b6d0f3611342e98103028204b40d7806e8017180c053888d00790026003877d000a1cd409b813d054a000c0428703061219543ae8333162e23fa003c00500221cd2002c005000e1e6c00483550ef9002600080090c5e1e9a003c005000e1e94005877d0002059c009400b8002133400387a5000a0c2c006877111c201cc34b879307d6116410387a70bc2074407c800a801b001400387a501fe002e2d7800a800f0014003877d000200343c9800f002f18ac3d3400f88a603742d8830b05c60cd434c869b04061a1c327825d036a051a006c001001a1e6c26680070efa00141f58459001e06e43d3400f8c560002006c0070efa0d54002c0050efa005c3d380098002059c38f86310011001e3188000800b005c3d3831909960004002871f05ce04ec0b985c90b9e03e43cd81d101921e4a002c769002e1e9c19684cb000204d417e80350fa21dc43cd800f0b5200743d285bf0f26114c00680190e92091447f82e5000e00142cf40198ed200743d28601002e1e9c01a8771026a2c5c00d400d800212b43b482fd001e0034139814d002e1e9c3e8879b006a1dc426580f9022a05cc04882e50e9100363b4801d0f4a003c00b87a70fa21e6c01a87710632132c00c80f90019007600080170f4e1f443cd84cd0632) (q (ReplayFast.packedGroup 3 0x1cd40b2877d000e00243d3830d065e1a5c3828a170f3600343b885d1098e238a003c001000a1cd40b2877d05ce001a006c001000a1cd40b1871f02ca1df400487a7022607442e4836b098e22da004c00100060082003c1630e3d000e003877d000a1cd400081630e3e000c06d8793001a1dc4004879b07c207543d3800b8d320daa004c00d0ee200040028735000e1df40b1871f01b61e4c254800305d204dc0e987a70c0600242d484ef09da002c34c800e8017129c3048667162203040a286d704b2121c03f80d30aca0f040058014801f0ccc19788ff06122c5c3ae400d8002001439a80070efa058c38f80db0f26) (ReplayFast.packedGroup 1 0x80030f4a005c00080050e6a05943be80070f26058c38f87b30cce002a003c001000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20491 : (runProg 6 (evenMask 217) (s20491,get4 s20491 0) p20491).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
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
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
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
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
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
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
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
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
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
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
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
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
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
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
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
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h12 h28 h56 h60 h64 h72 h76 h80 h84 h98 h103 h120 h124 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4033 u8 8) u56 56) u72 72) u120 120)
  have u81 := (R (R (R (R Z4034 u8 8) u56 56) u72 72) u120 120)
  have u33 := (R (R (R (R Z4035 u8 8) u56 56) u72 72) u120 120)
  have u97 := (R (R (R (R Z4036 u8 8) u56 56) u72 72) u120 120)
  have u20 := (R (R (R (R (R Z4795 u8 8) u56 56) u72 72) u84 84) u120 120)
  have u39 := (R (R (R (R (R Z4879 u8 8) u56 56) u72 72) u103 103) u120 120)
  have good : Claims4 f s20491 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5676 u56 56) u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1155,(R Z6831 u28 28),Z1155,Z1155⟩,Z2158,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z255,Z6088,Z255,Z255⟩,⟨Z1359,Z7532,Z1359,Z1359⟩,(R u109 Z2319 109),Z3506⟩,⟨⟨(R u12 Z519 12),Z6404,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u93 Z1534 93),Z7846,(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u113 Z2515 113),Z3878⟩,⟨⟨Z928,(R Z6550 u98 98),Z928,Z928⟩,Z1837,(R Z2783 u120 120),(R (R Z4859 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5958,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1190,Z7054,Z1190,Z1190⟩,Z2217,(R Z3235 u64 64)⟩,⟨⟨(R Z297 u72 72),Z6154,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1400,Z7559,Z1400,Z1400⟩,(R u45 Z2336 45),Z3620⟩,⟨⟨(R u12 Z567 12),Z6436,(R u12 Z567 12),(R u12 Z567 12)⟩,(R u93 Z1590 93),(R u49 Z2576 49),(R (R Z4766 u8 8) u72 72)⟩,⟨⟨(R (R Z986 u81 81) u84 84),Z6604,(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,Z1869,(R u113 Z2928 113),(R (R Z4896 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5996,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R (R Z1250 u72 72) u84 84) u120 120),Z7207,(R (R (R Z1250 u72 72) u84 84) u120 120),(R (R (R Z1250 u72 72) u84 84) u120 120)⟩,Z2242,Z3318⟩,⟨⟨Z406,Z6238,Z406,Z406⟩,⟨(R u29 Z1473 29),(R Z7636 u28 28),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u45 Z2386 45),Z3716⟩,⟨⟨Z689,Z6472,Z689,Z689⟩,(R u128 Z1645 128),(R u113 Z2615 113),(R (R Z4803 u8 8) u72 72)⟩,⟨⟨(R u93 Z1077 93),Z6644,(R u93 Z1077 93),(R u93 Z1077 93)⟩,Z1974,Z2992,Z5216⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),Z6034,(R u20 (R u12 Z161 12) 20),(R u20 (R u12 Z161 12) 20)⟩,⟨Z1336,Z7494,Z1336,Z1336⟩,(R (R Z2291 u76 76) u124 124),Z3385⟩,⟨⟨Z491,Z6365,Z491,Z491⟩,⟨(R u93 Z1499 93),(R Z7710 u28 28),(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R (R Z2461 u16 16) u64 64),Z3816⟩,⟨⟨(R u80 Z806 80),(R Z6510 u28 28),(R u80 Z806 80),(R u80 Z806 80)⟩,(R (R Z1814 u97 97) u103 103),(R u113 Z2726 113),(R (R Z4825 u8 8) u72 72)⟩,⟨⟨Z1131,Z6692,Z1131,Z1131⟩,(R (R (R Z2079 u72 72) u103 103) u120 120),Z3044,Z5480⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5748 u56 56) u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1167,Z6848,Z1167,Z1167⟩,(R Z2183 u98 98),Z3158⟩,⟨⟨(R Z270 u8 8),Z6118,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R Z1384 u28 28),Z7536,(R Z1384 u28 28),(R Z1384 u28 28)⟩,(R u109 Z2323 109),Z3566⟩,⟨⟨Z550,(R Z6412 u98 98),Z550,Z550⟩,(R u29 Z1555 29),(R u49 Z2525 49),Z3882⟩,⟨⟨(R (R Z932 u81 81) u84 84),(R Z6564 u98 98),(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,Z1851,(R u39 Z2807 39),(R (R Z4869 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5968,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1196,(R Z7085 u98 98),Z1196,Z1196⟩,Z2222,Z3263⟩,⟨⟨(R u39 Z315 39),Z6182,(R u39 Z315 39),(R u39 Z315 39)⟩,⟨Z1408,Z7571,Z1408,Z1408⟩,(R u109 Z2356 109),Z3639⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z6444,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,(R u93 Z1594 93),(R u49 Z2586 49),(R (R Z4771 u8 8) u72 72)⟩,⟨⟨(R u20 Z993 20),Z6612,(R u20 Z993 20),(R u20 Z993 20)⟩,(R u109 Z1906 109),Z2946,(R (R Z4903 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z6004,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u29 Z1255 29),Z7311,(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u60 Z2248 60),Z3327⟩,⟨⟨(R u65 Z434 65),Z6270,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1487 93),(R Z7645 u98 98),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u45 (R u39 Z2397 39) 45),Z3756⟩,⟨⟨(R u80 Z710 80),Z6480,(R u80 Z710 80),(R u80 Z710 80)⟩,(R u128 (R u80 Z1651 80) 128),(R u60 (R u20 Z2648 20) 60),(R (R (R (R Z4809 u8 8) u56 56) u72 72) u120 120)⟩,⟨⟨Z1095,Z6658,Z1095,Z1095⟩,(R u39 Z1983 39),Z2999,(R (R Z5294 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z6054,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1343,Z7503,Z1343,Z1343⟩,(R u45 Z2298 45),Z3456⟩,⟨⟨Z503,Z6370,Z503,Z503⟩,⟨(R u29 Z1504 29),(R Z7741 u98 98),(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u128 Z2478 128),Z3855⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),(R Z6518 u28 28),(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,Z1820,Z2754,(R (R (R (R Z4834 u8 8) u56 56) u72 72) u120 120)⟩,⟨⟨Z1135,(R Z6768 u28 28),Z1135,Z1135⟩,(R u45 Z2084 45),(R Z3048 u124 124),Z5542⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5775 u56 56) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1178,Z6867,Z1178,Z1178⟩,(R Z2187 u98 98),Z3183⟩,⟨⟨Z283,(R Z6126 u28 28),Z283,Z283⟩,⟨Z1389,Z7541,Z1389,Z1389⟩,(R u109 Z2328 109),Z3591⟩,⟨⟨Z556,Z6420,Z556,Z556⟩,(R u29 Z1565 29),(R u49 Z2532 49),(R (R Z4751 u8 8) u72 72)⟩,⟨⟨(R Z962 u17 17),Z6576,(R Z962 u17 17),(R Z962 u17 17)⟩,Z1861,(R Z2835 u120 120),(R (R Z4874 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5980,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1200,Z7089,Z1200,Z1200⟩,Z2230,(R u128 Z3306 128)⟩,⟨⟨Z340,Z6200,Z340,Z340⟩,⟨Z1412,(R Z7582 u28 28),Z1412,Z1412⟩,(R u109 Z2361 109),Z3647⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z6456 u98 98),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,(R (R Z1630 u16 16) u64 64),(R u49 Z2591 49),(R (R Z4777 u8 8) u72 72)⟩,⟨⟨(R u20 Z1001 20),Z6620,(R u20 Z1001 20),(R u20 Z1001 20)⟩,Z1936,(R u60 Z2962 60),Z5150⟩⟩,⟨⟨⟨(R u65 Z127 65),Z6012,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1292 93),(R Z7332 u28 28),(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u12 Z2257 12),Z3335⟩,⟨⟨Z455,Z6350,Z455,Z455⟩,⟨(R u93 Z1491 93),Z7667,(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u109 Z2421 109),Z3762⟩,⟨⟨(R Z746 u16 16),Z6488,(R Z746 u16 16),(R Z746 u16 16)⟩,(R Z1735 u33 33),(R (R Z2678 u84 84) u124 124),(R (R Z4814 u8 8) u72 72)⟩,⟨⟨Z1113,Z6668,Z1113,Z1113⟩,(R u39 Z1996 39),(R u60 Z3006 60),Z5436⟩⟩,⟨⟨⟨(R u1 Z195 1),Z6068,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1348,(R Z7513 u28 28),Z1348,Z1348⟩,(R u45 Z2306 45),Z3463⟩,⟨⟨(R Z507 u76 76),Z6380,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u29 Z1508 29),Z7770,(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u49 Z2490 49),Z3863⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R Z6534 u98 98),(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,Z1827,Z2769,(R (R (R (R Z4845 u8 8) u56 56) u72 72) u120 120)⟩,⟨⟨Z1142,Z6799,Z1142,Z1142⟩,(R u109 Z2121 109),(R u60 Z3055 60),(R (R Z5555 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z5848 u56 56) u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1183,Z6951,Z1183,Z1183⟩,Z2198,Z3202⟩,⟨⟨Z293,Z6140,Z293,Z293⟩,⟨Z1393,Z7546,Z1393,Z1393⟩,(R u45 Z2332 45),Z3615⟩,⟨⟨(R Z560 u76 76),Z6428,(R Z560 u76 76),(R Z560 u76 76)⟩,(R u29 Z1569 29),(R u113 Z2553 113),(R (R Z4757 u8 8) u72 72)⟩,⟨⟨Z982,Z6584,Z982,Z982⟩,(R Z1865 u98 98),(R Z2839 u103 103),(R (R Z4889 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z5988 u28 28),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u20 Z1212 20),Z7093,(R u20 Z1212 20),(R u20 Z1212 20)⟩,Z2238,(R u128 (R Z3314 u120 120) 128)⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z6212,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),Z7625,(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124)⟩,(R u109 Z2365 109),Z3689⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z6464,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,(R u128 Z1639 128),(R u113 Z2605 113),(R (R Z4783 u8 8) u72 72)⟩,⟨⟨Z1042,Z6632,Z1042,Z1042⟩,Z1954,Z2982,(R (R Z5179 u56 56) u120 120)⟩⟩,⟨⟨⟨Z139,Z6020,Z139,Z139⟩,⟨Z1327,Z7390,Z1327,Z1327⟩,Z2269,Z3372⟩,⟨⟨(R u12 Z471 12),(R Z6358 u28 28),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u93 Z1495 93),Z7680,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R Z2457 u16 16),Z3767⟩,⟨⟨(R u80 Z756 80),(R Z6502 u28 28),(R u80 Z756 80),(R u80 Z756 80)⟩,(R Z1789 u33 33),(R u113 Z2708 113),(R (R Z4820 u8 8) u72 72)⟩,⟨⟨Z1122,Z6680,Z1122,Z1122⟩,(R u39 Z2035 39),Z3037,Z5467⟩⟩,⟨⟨⟨(R u65 Z232 65),Z6078,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1355,(R Z7522 u98 98),Z1355,Z1355⟩,(R u109 Z2315 109),Z3496⟩,⟨⟨Z512,Z6388,Z512,Z512⟩,⟨(R u93 Z1528 93),Z7810,(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u113 Z2507 113),Z3873⟩,⟨⟨Z901,(R Z6542 u98 98),Z901,Z901⟩,Z1831,Z2779,(R (R Z4853 u8 8) u72 72)⟩,⟨⟨Z1146,Z6815,Z1146,Z1146⟩,Z2150,(R (R u60 (R Z3077 u28 28) 60) u64 64),Z5571⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z5691,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1158,(R Z6832 u28 28),Z1158,Z1158⟩,Z2165,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z267,Z6090,Z267,Z267⟩,⟨Z1360,Z7533,Z1360,Z1360⟩,(R u109 Z2320 109),Z3528⟩,⟨⟨(R u12 Z522 12),(R Z6406 u28 28),(R u12 Z522 12),(R u12 Z522 12)⟩,(R u93 Z1535 93),(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3879⟩,⟨⟨Z929,(R Z6554 u98 98),Z929,Z929⟩,Z1838,Z2785,(R (R (R (R Z4864 u8 8) u56 56) u72 72) u120 120)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5960,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1192,Z7082,Z1192,Z1192⟩,Z2218,(R u128 Z3242 128)⟩,⟨⟨Z298,Z6156,Z298,Z298⟩,⟨Z1402,Z7562,Z1402,Z1402⟩,(R u45 Z2337 45),Z3632⟩,⟨⟨(R u12 Z569 12),Z6438,(R u12 Z569 12),(R u12 Z569 12)⟩,(R u93 Z1591 93),(R u49 Z2577 49),(R (R Z4767 u8 8) u72 72)⟩,⟨⟨(R Z988 u81 81),Z6606,(R Z988 u81 81),(R Z988 u81 81)⟩,(R Z1870 u98 98),(R u113 Z2933 113),(R (R Z4897 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5998,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R (R Z1252 u72 72) u84 84) u120 120),(R Z7227 u28 28),(R (R (R Z1252 u72 72) u84 84) u120 120),(R (R (R Z1252 u72 72) u84 84) u120 120)⟩,Z2243,Z3319⟩,⟨⟨(R u1 Z408 1),Z6246,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1483 29),(R Z7637 u28 28),(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u45 Z2394 45),Z3719⟩,⟨⟨(R Z694 u16 16),Z6474,(R Z694 u16 16),(R Z694 u16 16)⟩,(R u80 Z1646 80),(R u113 Z2616 113),(R (R Z4804 u8 8) u72 72)⟩,⟨⟨(R u93 Z1082 93),Z6648,(R u93 Z1082 93),(R u93 Z1082 93)⟩,(R Z1975 u98 98),(R Z2993 u124 124),Z5248⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z6046,(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1337,Z7497,Z1337,Z1337⟩,(R (R Z2293 u76 76) u124 124),Z3427⟩,⟨⟨Z492,Z6366,Z492,Z492⟩,⟨(R u29 Z1501 29),(R Z7712 u28 28),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u128 Z2467 128),Z3817⟩,⟨⟨(R u80 Z807 80),(R Z6512 u28 28),(R u80 Z807 80),(R u80 Z807 80)⟩,(R Z1815 u97 97),Z2731,(R (R Z4827 u8 8) u72 72)⟩,⟨⟨Z1132,Z6694,Z1132,Z1132⟩,(R (R (R Z2080 u72 72) u103 103) u120 120),Z3045,Z5525⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5754,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1169,Z6849,Z1169,Z1169⟩,(R Z2184 u98 98),(R Z3179 u64 64)⟩,⟨⟨Z272,Z6120,Z272,Z272⟩,⟨(R Z1385 u28 28),Z7537,(R Z1385 u28 28),(R Z1385 u28 28)⟩,(R u109 Z2324 109),Z3572⟩,⟨⟨Z551,Z6414,Z551,Z551⟩,(R u29 Z1556 29),(R u49 Z2528 49),Z3883⟩,⟨⟨(R (R Z933 u81 81) u84 84),Z6570,(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,Z1852,Z2828,(R (R Z4870 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5974,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1197,Z7086,Z1197,Z1197⟩,Z2223,(R u128 Z3293 128)⟩,⟨⟨(R u39 Z316 39),Z6186,(R u39 Z316 39),(R u39 Z316 39)⟩,⟨Z1409,Z7575,Z1409,Z1409⟩,(R u109 Z2357 109),Z3642⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),(R Z6450 u28 28),(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,(R u93 Z1595 93),(R u49 Z2587 49),(R (R Z4772 u8 8) u72 72)⟩,⟨⟨(R u20 Z995 20),Z6614,(R u20 Z995 20),(R u20 Z995 20)⟩,(R (R Z1920 u97 97) u103 103),(R u60 Z2947 60),Z5093⟩⟩,⟨⟨⟨(R u65 Z118 65),Z6006,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1281 93),Z7312,(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u12 Z2249 12),Z3328⟩,⟨⟨(R u65 Z440 65),Z6272,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1488 93),Z7653,(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u45 Z2398 45),Z3758⟩,⟨⟨(R u80 Z712 80),Z6482,(R u80 Z712 80),(R u80 Z712 80)⟩,(R u128 (R u80 Z1652 80) 128),(R (R Z2675 u120 120) u124 124),(R (R Z4811 u8 8) u72 72)⟩,⟨⟨Z1107,Z6660,Z1107,Z1107⟩,(R u39 Z1984 39),(R u60 Z3000 60),(R (R Z5309 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z6056,(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1344,Z7504,Z1344,Z1344⟩,(R u45 Z2299 45),Z3458⟩,⟨⟨Z504,Z6372,Z504,Z504⟩,⟨(R u29 Z1505 29),(R Z7742 u98 98),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u80 Z2479 80),Z3856⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),(R Z6520 u28 28),(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,Z1821,(R Z2755 u56 56),(R (R Z4836 u8 8) u72 72)⟩,⟨⟨Z1136,Z6772,Z1136,Z1136⟩,(R u109 Z2110 109),(R Z3049 u124 124),Z5545⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z5800,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1179,Z6876,Z1179,Z1179⟩,(R Z2188 u98 98),(R u128 Z3195 128)⟩,⟨⟨Z290,(R Z6130 u98 98),Z290,Z290⟩,⟨Z1390,Z7542,Z1390,Z1390⟩,Z2329,Z3595⟩,⟨⟨Z557,Z6422,Z557,Z557⟩,(R u29 Z1566 29),(R u113 Z2549 113),(R (R Z4753 u8 8) u72 72)⟩,⟨⟨Z979,Z6578,Z979,Z979⟩,Z1862,(R (R Z2836 u103 103) u120 120),(R (R (R (R Z4885 u8 8) u56 56) u72 72) u120 120)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5982,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1201,Z7090,Z1201,Z1201⟩,Z2235,(R u128 (R (R Z3311 u120 120) u124 124) 128)⟩,⟨⟨Z343,Z6204,Z343,Z343⟩,⟨Z1440,Z7605,Z1440,Z1440⟩,(R u109 Z2362 109),Z3649⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z6458,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,(R (R (R Z1631 u16 16) u28 28) u64 64),(R u113 Z2602 113),(R (R Z4778 u8 8) u72 72)⟩,⟨⟨(R u20 Z1002 20),Z6622,(R u20 Z1002 20),(R u20 Z1002 20)⟩,Z1937,Z2965,Z5158⟩⟩,⟨⟨⟨(R u65 Z128 65),Z6014,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1293 93),Z7336,(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u60 (R u12 Z2258 12) 60),Z3337⟩,⟨⟨Z459,Z6352,Z459,Z459⟩,⟨(R u93 Z1492 93),Z7668,(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u109 Z2424 109),Z3763⟩,⟨⟨(R Z747 u16 16),(R (R Z6496 u28 28) u98 98),(R Z747 u16 16),(R Z747 u16 16)⟩,(R Z1736 u33 33),(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R Z4815 u8 8) u72 72)⟩,⟨⟨Z1114,Z6674,Z1114,Z1114⟩,(R u39 Z2001 39),(R u60 Z3009 60),Z5448⟩⟩,⟨⟨⟨(R u65 Z221 65),Z6070,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1349,(R Z7514 u28 28),Z1349,Z1349⟩,(R u45 Z2312 45),Z3464⟩,⟨⟨(R Z508 u76 76),Z6382,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u29 Z1509 29),Z7789,(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u49 Z2492 49),Z3864⟩,⟨⟨Z883,(R Z6536 u98 98),Z883,Z883⟩,Z1828,Z2770,(R (R Z4847 u8 8) u72 72)⟩,⟨⟨Z1143,Z6803,Z1143,Z1143⟩,(R u109 Z2122 109),(R u60 Z3060 60),Z5566⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R Z5849 u56 56) u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1184,Z7009,Z1184,Z1184⟩,Z2199,Z3209⟩,⟨⟨(R Z294 u72 72),Z6146,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1394,Z7548,Z1394,Z1394⟩,(R u45 Z2333 45),Z3616⟩,⟨⟨(R Z561 u76 76),Z6430,(R Z561 u76 76),(R Z561 u76 76)⟩,(R u93 Z1580 93),(R u113 Z2555 113),(R (R Z4758 u8 8) u72 72)⟩,⟨⟨(R (R Z983 u81 81) u84 84),Z6588,(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,(R Z1866 u98 98),Z2893,(R (R (R (R Z4890 u8 8) u56 56) u72 72) u120 120)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5990 u98 98),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1229,Z7145,Z1229,Z1229⟩,Z2239,(R u128 (R (R Z3315 u120 120) u124 124) 128)⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z6214,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R Z7633 u28 28) u98 98),(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124)⟩,(R u45 Z2383 45),Z3690⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z6466,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,(R u128 (R u80 Z1642 80) 128),(R u113 Z2612 113),(R (R Z4799 u8 8) u72 72)⟩,⟨⟨(R u29 Z1044 29),Z6634,(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R Z1971 u98 98),Z2989,(R (R Z5188 u56 56) u120 120)⟩⟩,⟨⟨⟨Z141,Z6022,Z141,Z141⟩,⟨(R Z1330 u28 28),(R Z7490 u28 28),(R Z1330 u28 28),(R Z1330 u28 28)⟩,Z2270,Z3375⟩,⟨⟨(R u12 Z472 12),(R Z6360 u28 28),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u93 Z1496 93),(R Z7705 u28 28),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R (R Z2458 u16 16) u64 64),Z3773⟩,⟨⟨(R u80 Z757 80),(R Z6504 u28 28),(R u80 Z757 80),(R u80 Z757 80)⟩,Z1799,(R u113 Z2714 113),(R (R Z4821 u8 8) u72 72)⟩,⟨⟨Z1124,Z6682,Z1124,Z1124⟩,Z2041,Z3038,Z5474⟩⟩,⟨⟨⟨(R u65 Z233 65),Z6080,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1356,(R Z7523 u98 98),Z1356,Z1356⟩,(R u109 Z2316 109),Z3498⟩,⟨⟨(R u12 Z513 12),Z6390,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u93 Z1531 93),Z7825,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2508 113),Z3874⟩,⟨⟨(R Z908 u17 17),(R Z6544 u98 98),(R Z908 u17 17),(R Z908 u17 17)⟩,Z1832,Z2780,(R (R Z4854 u8 8) u72 72)⟩,⟨⟨Z1147,(R Z6818 u28 28),Z1147,Z1147⟩,Z2151,(R (R u60 (R Z3078 u28 28) 60) u64 64),Z5608⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z5692,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1160,(R Z6833 u28 28),Z1160,Z1160⟩,Z2174,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R Z268 u8 8),Z6114,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1380,Z7534,Z1380,Z1380⟩,(R u109 Z2321 109),Z3536⟩,⟨⟨Z531,(R Z6408 u28 28),Z531,Z531⟩,(R u93 Z1536 93),Z2522,Z3880⟩,⟨⟨(R (R Z930 u81 81) u84 84),(R Z6556 u98 98),(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,Z1849,Z2787,(R (R Z4866 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5962,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1193,Z7083,Z1193,Z1193⟩,Z2219,(R u128 Z3245 128)⟩,⟨⟨(R Z299 u72 72),Z6160,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1406,(R Z7567 u28 28),Z1406,Z1406⟩,(R u45 Z2338 45),Z3633⟩,⟨⟨(R u12 Z574 12),Z6440,(R u12 Z574 12),(R u12 Z574 12)⟩,(R u93 Z1592 93),(R u49 Z2578 49),(R (R Z4769 u8 8) u72 72)⟩,⟨⟨(R u20 Z990 20),Z6608,(R u20 Z990 20),(R u20 Z990 20)⟩,(R u45 (R u39 Z1873 39) 45),(R u113 Z2934 113),(R (R (R (R Z4899 u8 8) u56 56) u72 72) u120 120)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z6000,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R (R Z1253 u72 72) u84 84) u120 120),(R Z7240 u28 28),(R (R (R Z1253 u72 72) u84 84) u120 120),(R (R (R Z1253 u72 72) u84 84) u120 120)⟩,(R u60 Z2245 60),Z3320⟩,⟨⟨(R u1 Z414 1),(R Z6250 u28 28),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u93 Z1485 93),(R Z7640 u28 28),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u45 Z2395 45),Z3733⟩,⟨⟨(R Z695 u16 16),Z6476,(R Z695 u16 16),(R Z695 u16 16)⟩,(R u80 Z1649 80),(R u113 Z2617 113),(R (R Z4807 u8 8) u72 72)⟩,⟨⟨(R u93 Z1083 93),Z6654,(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R Z1976 u98 98),(R Z2994 u124 124),Z5271⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z6048,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1341,Z7498,Z1341,Z1341⟩,(R (R Z2294 u76 76) u124 124),Z3434⟩,⟨⟨Z495,Z6367,Z495,Z495⟩,⟨(R u29 Z1502 29),(R Z7725 u28 28),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u128 Z2473 128),Z3823⟩,⟨⟨(R u80 Z813 80),(R Z6514 u28 28),(R u80 Z813 80),(R u80 Z813 80)⟩,(R (R Z1817 u97 97) u103 103),Z2734,(R (R Z4828 u8 8) u72 72)⟩,⟨⟨Z1133,Z6696,Z1133,Z1133⟩,(R (R (R Z2081 u72 72) u103 103) u120 120),(R Z3046 u124 124),Z5526⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5757 u56 56) u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1175,Z6856,Z1175,Z1175⟩,Z2185,(R Z3181 u64 64)⟩,⟨⟨Z281,Z6122,Z281,Z281⟩,⟨Z1386,Z7539,Z1386,Z1386⟩,(R u109 Z2325 109),Z3575⟩,⟨⟨Z554,Z6416,Z554,Z554⟩,(R u29 Z1557 29),(R u49 Z2529 49),Z3885⟩,⟨⟨(R Z934 u81 81),Z6572,(R Z934 u81 81),(R Z934 u81 81)⟩,Z1853,Z2831,(R (R Z4871 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z87 u98 98),Z5976,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨Z1198,Z7087,Z1198,Z1198⟩,Z2224,(R u128 Z3294 128)⟩,⟨⟨(R u39 Z320 39),(R Z6190 u28 28),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1410,(R Z7580 u28 28),Z1410,Z1410⟩,(R u109 Z2359 109),Z3644⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),(R Z6452 u28 28),(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,Z1606,(R u49 Z2588 49),(R (R Z4773 u8 8) u72 72)⟩,⟨⟨(R u20 Z996 20),Z6616,(R u20 Z996 20),(R u20 Z996 20)⟩,Z1924,(R u60 Z2958 60),Z5137⟩⟩,⟨⟨⟨(R u65 Z125 65),Z6008,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1286 93),Z7313,(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u60 (R u12 Z2252 12) 60),Z3331⟩,⟨⟨(R u65 Z446 65),Z6274,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1489 93),Z7660,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u109 Z2409 109),Z3759⟩,⟨⟨Z722,Z6484,Z722,Z722⟩,(R Z1733 u33 33),(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R Z4812 u8 8) u72 72)⟩,⟨⟨Z1108,Z6664,Z1108,Z1108⟩,(R u39 Z1986 39),(R u60 Z3002 60),Z5422⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(R Z6062 u98 98),(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1345,Z7505,Z1345,Z1345⟩,(R u45 Z2300 45),Z3460⟩,⟨⟨Z505,Z6374,Z505,Z505⟩,⟨(R u29 Z1506 29),(R Z7761 u98 98),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u128 (R u80 Z2480 80) 128),Z3860⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R Z6524 u28 28),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,Z1822,(R Z2757 u56 56),(R (R Z4837 u8 8) u72 72)⟩,⟨⟨Z1137,(R Z6795 u28 28),Z1137,Z1137⟩,(R u109 Z2115 109),(R Z3050 u124 124),Z5552⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5803 u56 56) u120 120),Z35,Z35⟩,⟨Z1180,Z6887,Z1180,Z1180⟩,Z2189,(R u128 Z3196 128)⟩,⟨⟨Z291,Z6136,Z291,Z291⟩,⟨Z1391,Z7543,Z1391,Z1391⟩,(R u45 Z2330 45),Z3613⟩,⟨⟨Z558,Z6424,Z558,Z558⟩,(R u29 Z1567 29),(R u113 Z2550 113),(R (R Z4754 u8 8) u72 72)⟩,⟨⟨Z980,Z6580,Z980,Z980⟩,Z1863,(R (R Z2837 u103 103) u120 120),(R (R Z4887 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5984,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1203,Z7091,Z1203,Z1203⟩,Z2236,(R u128 (R (R Z3312 u120 120) u124 124) 128)⟩,⟨⟨(R Z347 u72 72),Z6206,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R (R Z1462 u76 76) u124 124),Z7606,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,(R u109 Z2363 109),Z3651⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z6460,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,(R (R (R Z1632 u16 16) u28 28) u64 64),(R u113 Z2603 113),(R (R (R (R Z4780 u8 8) u56 56) u72 72) u120 120)⟩,⟨⟨(R u20 Z1005 20),Z6624,(R u20 Z1005 20),(R u20 Z1005 20)⟩,Z1940,Z2978,(R (R Z5161 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z6016,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1304 u81 81),(R Z7345 u28 28),(R Z1304 u81 81),(R Z1304 u81 81)⟩,(R u60 (R u12 Z2261 12) 60),Z3339⟩,⟨⟨(R u12 Z460 12),Z6354,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u93 Z1493 93),Z7670,(R u93 Z1493 93),(R u93 Z1493 93)⟩,Z2435,Z3764⟩,⟨⟨(R Z748 u16 16),(R Z6498 u28 28),(R Z748 u16 16),(R Z748 u16 16)⟩,(R Z1737 u33 33),(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R Z4816 u8 8) u72 72)⟩,⟨⟨Z1116,Z6676,Z1116,Z1116⟩,Z2030,Z3018,Z5464⟩⟩,⟨⟨⟨(R u65 Z226 65),Z6072,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1353,(R Z7515 u28 28),Z1353,Z1353⟩,(R u109 Z2313 109),Z3465⟩,⟨⟨(R Z509 u76 76),Z6384,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u29 Z1510 29),Z7797,(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3866⟩,⟨⟨(R u20 Z894 20),(R Z6538 u98 98),(R u20 Z894 20),(R u20 Z894 20)⟩,Z1829,Z2777,(R (R Z4848 u8 8) u72 72)⟩,⟨⟨Z1144,(R Z6807 u28 28),Z1144,Z1144⟩,(R Z2133 u97 97),(R u60 Z3066 60),(R (R Z5568 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z5954,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1186,Z7029,Z1186,Z1186⟩,Z2209,Z3211⟩,⟨⟨(R Z295 u72 72),Z6148,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1395,Z7550,Z1395,Z1395⟩,(R u45 Z2334 45),Z3618⟩,⟨⟨(R Z562 u76 76),Z6432,(R Z562 u76 76),(R Z562 u76 76)⟩,(R u93 Z1581 93),(R u113 Z2557 113),(R (R Z4763 u8 8) u72 72)⟩,⟨⟨(R (R Z984 u81 81) u84 84),Z6592,(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,(R Z1867 u98 98),(R u49 Z2895 49),(R (R Z4892 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5992 u98 98),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z1248 u72 72) u84 84),Z7165,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,Z2240,(R u128 (R (R Z3316 u120 120) u124 124) 128)⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z6218,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R u29 Z1468 29),(R Z7634 u28 28),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u45 (R u39 Z2384 39) 45),Z3691⟩,⟨⟨Z671,Z6468,Z671,Z671⟩,Z1643,(R u113 Z2613 113),(R (R Z4801 u8 8) u72 72)⟩,⟨⟨(R u93 Z1070 93),Z6636,(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R Z1972 u98 98),Z2990,Z5192⟩⟩,⟨⟨⟨(R u20 (R u12 Z149 12) 20),Z6024,(R u20 (R u12 Z149 12) 20),(R u20 (R u12 Z149 12) 20)⟩,⟨(R Z1333 u28 28),Z7492,(R Z1333 u28 28),(R Z1333 u28 28)⟩,Z2273,Z3382⟩,⟨⟨(R u12 Z475 12),(R Z6362 u98 98),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u93 Z1497 93),(R Z7706 u28 28),(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R (R Z2459 u16 16) u64 64),Z3774⟩,⟨⟨(R u80 Z759 80),(R Z6506 u28 28),(R u80 Z759 80),(R u80 Z759 80)⟩,Z1800,(R u113 Z2719 113),(R (R (R (R Z4822 u8 8) u56 56) u72 72) u120 120)⟩,⟨⟨Z1125,Z6684,Z1125,Z1125⟩,(R (R Z2056 u8 8) u56 56),Z3042,Z5475⟩⟩,⟨⟨⟨Z244,Z6082,Z244,Z244⟩,⟨Z1357,(R Z7524 u98 98),Z1357,Z1357⟩,(R u109 Z2317 109),Z3500⟩,⟨⟨(R u12 Z516 12),Z6394,(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u93 Z1532 93),Z7835,(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u113 Z2511 113),Z3875⟩,⟨⟨Z926,(R Z6546 u98 98),Z926,Z926⟩,Z1833,(R Z2781 u120 120),(R (R (R (R Z4855 u8 8) u56 56) u72 72) u120 120)⟩,⟨⟨Z1148,Z6822,Z1148,Z1148⟩,Z2152,(R u45 (R u29 Z3115 29) 45),Z5618⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5694 u56 56) u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1165,(R Z6840 u98 98),Z1165,Z1165⟩,Z2178,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R Z269 u8 8),Z6116,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R Z1383 u28 28),Z7535,(R Z1383 u28 28),(R Z1383 u28 28)⟩,(R u109 Z2322 109),Z3564⟩,⟨⟨Z538,(R Z6410 u98 98),Z538,Z538⟩,(R u29 Z1554 29),(R u49 Z2523 49),Z3881⟩,⟨⟨(R (R Z931 u81 81) u84 84),(R Z6560 u98 98),(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,Z1850,(R u39 Z2801 39),(R (R Z4867 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5966,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1195,(R Z7084 u28 28),Z1195,Z1195⟩,Z2220,(R u128 Z3246 128)⟩,⟨⟨Z300,Z6164,Z300,Z300⟩,⟨Z1407,Z7570,Z1407,Z1407⟩,(R u45 Z2339 45),Z3635⟩,⟨⟨(R u12 Z580 12),Z6442,(R u12 Z580 12),(R u12 Z580 12)⟩,(R u93 Z1593 93),(R u49 Z2579 49),(R (R Z4770 u8 8) u72 72)⟩,⟨⟨(R u20 Z992 20),Z6610,(R u20 Z992 20),(R u20 Z992 20)⟩,(R u109 Z1905 109),Z2942,(R (R (R (R Z4900 u8 8) u56 56) u72 72) u120 120)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z6002,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1254,Z7285,Z1254,Z1254⟩,(R u12 Z2246 12),Z3325⟩,⟨⟨(R u1 Z415 1),Z6258,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u93 Z1486 93),(R Z7641 u28 28),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u45 (R u39 Z2396 39) 45),Z3739⟩,⟨⟨(R u80 Z708 80),Z6478,(R u80 Z708 80),(R u80 Z708 80)⟩,(R u128 Z1650 128),Z2628,(R (R Z4808 u8 8) u72 72)⟩,⟨⟨(R Z1091 u81 81),Z6656,(R Z1091 u81 81),(R Z1091 u81 81)⟩,(R u39 Z1981 39),(R Z2996 u124 124),(R (R Z5281 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z6050,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1342,(R Z7501 u28 28),Z1342,Z1342⟩,(R u45 Z2297 45),Z3452⟩,⟨⟨Z502,Z6368,Z502,Z502⟩,⟨(R u29 Z1503 29),(R Z7733 u98 98),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u128 (R u80 Z2477 80) 128),Z3854⟩,⟨⟨(R u80 Z819 80),(R Z6516 u28 28),(R u80 Z819 80),(R u80 Z819 80)⟩,Z1818,Z2743,(R (R Z4831 u8 8) u72 72)⟩,⟨⟨Z1134,Z6704,Z1134,Z1134⟩,Z2083,(R Z3047 u124 124),(R (R Z5528 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5759,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1177,Z6857,Z1177,Z1177⟩,(R Z2186 u98 98),(R Z3182 u64 64)⟩,⟨⟨Z282,Z6124,Z282,Z282⟩,⟨Z1388,Z7540,Z1388,Z1388⟩,(R u109 Z2326 109),Z3589⟩,⟨⟨Z555,Z6418,Z555,Z555⟩,(R u29 Z1564 29),(R u49 Z2530 49),Z3886⟩,⟨⟨Z936,Z6574,Z936,Z936⟩,Z1854,(R (R Z2834 u103 103) u120 120),(R (R (R (R Z4872 u8 8) u56 56) u72 72) u120 120)⟩⟩,⟨⟨⟨Z88,Z5978,Z88,Z88⟩,⟨Z1199,Z7088,Z1199,Z1199⟩,Z2225,(R u128 Z3300 128)⟩,⟨⟨(R Z321 u8 8),Z6198,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1411,(R Z7581 u28 28),Z1411,Z1411⟩,(R u109 Z2360 109),Z3645⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),(R Z6454 u98 98),(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,(R (R (R Z1629 u16 16) u28 28) u64 64),(R u49 Z2589 49),(R (R Z4775 u8 8) u72 72)⟩,⟨⟨(R u20 Z999 20),Z6618,(R u20 Z999 20),(R u20 Z999 20)⟩,Z1925,(R u60 Z2959 60),Z5148⟩⟩,⟨⟨⟨(R u65 Z126 65),Z6010,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1287 93),Z7318,(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u12 Z2255 12),Z3333⟩,⟨⟨(R u65 Z447 65),Z6280,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1490 93),Z7661,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u109 Z2420 109),Z3760⟩,⟨⟨Z724,Z6486,Z724,Z724⟩,(R Z1734 u33 33),(R (R Z2677 u84 84) u120 120),(R (R Z4813 u8 8) u72 72)⟩,⟨⟨Z1111,Z6666,Z1111,Z1111⟩,(R u39 Z1987 39),(R u60 Z3005 60),Z5434⟩⟩,⟨⟨⟨Z194,Z6066,Z194,Z194⟩,⟨Z1347,Z7509,Z1347,Z1347⟩,(R u45 Z2301 45),Z3462⟩,⟨⟨(R Z506 u76 76),Z6378,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u29 Z1507 29),Z7769,(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u128 (R u80 Z2481 80) 128),Z3861⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R Z6528 u28 28),(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,Z1825,Z2768,(R (R Z4838 u8 8) u72 72)⟩,⟨⟨Z1140,Z6798,Z1140,Z1140⟩,(R u109 Z2116 109),(R u60 Z3054 60),Z5553⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5813 u56 56) u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1181,Z6950,Z1181,Z1181⟩,Z2197,(R u128 Z3198 128)⟩,⟨⟨Z292,Z6138,Z292,Z292⟩,⟨Z1392,Z7544,Z1392,Z1392⟩,(R u45 Z2331 45),Z3614⟩,⟨⟨(R Z559 u76 76),Z6426,(R Z559 u76 76),(R Z559 u76 76)⟩,(R u29 Z1568 29),(R u113 Z2552 113),(R (R Z4756 u8 8) u72 72)⟩,⟨⟨Z981,Z6582,Z981,Z981⟩,Z1864,(R (R Z2838 u103 103) u120 120),(R (R Z4888 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5986 u28 28),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u20 Z1206 20),Z7092,(R u20 Z1206 20),(R u20 Z1206 20)⟩,Z2237,(R u128 (R Z3313 u124 124) 128)⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z6210,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),Z7612,(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,(R u109 Z2364 109),Z3684⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z6462,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,Z1637,(R u113 Z2604 113),(R (R Z4782 u8 8) u72 72)⟩,⟨⟨(R u20 Z1008 20),Z6630,(R u20 Z1008 20),(R u20 Z1008 20)⟩,Z1943,Z2979,Z5176⟩⟩,⟨⟨⟨(R u65 Z130 65),Z6018,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1307,(R Z7347 u28 28),Z1307,Z1307⟩,(R u60 (R u12 Z2262 12) 60),Z3341⟩,⟨⟨Z465,Z6356,Z465,Z465⟩,⟨(R u93 Z1494 93),Z7671,(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R Z2456 u64 64),Z3765⟩,⟨⟨(R u80 Z755 80),(R Z6500 u28 28),(R u80 Z755 80),(R u80 Z755 80)⟩,Z1765,(R u49 Z2682 49),(R (R Z4819 u8 8) u72 72)⟩,⟨⟨Z1119,Z6678,Z1119,Z1119⟩,(R u39 Z2032 39),Z3025,Z5466⟩⟩,⟨⟨⟨(R u65 Z227 65),Z6074,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1354,(R Z7516 u28 28),Z1354,Z1354⟩,(R u109 Z2314 109),Z3495⟩,⟨⟨(R Z511 u76 76),Z6386,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u93 Z1527 93),Z7799,(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u113 Z2506 113),Z3868⟩,⟨⟨Z900,(R Z6540 u98 98),Z900,Z900⟩,Z1830,Z2778,(R (R Z4852 u8 8) u72 72)⟩,⟨⟨Z1145,Z6811,Z1145,Z1145⟩,Z2136,(R (R u60 (R Z3075 u28 28) 60) u64 64),Z5570⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z5956,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1187,Z7039,Z1187,Z1187⟩,Z2212,(R Z3234 u64 64)⟩,⟨⟨(R Z296 u72 72),Z6150,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1396,Z7553,Z1396,Z1396⟩,(R u45 Z2335 45),Z3619⟩,⟨⟨(R Z563 u76 76),Z6434,(R Z563 u76 76),(R Z563 u76 76)⟩,(R u93 Z1583 93),Z2575,(R (R (R (R Z4764 u8 8) u56 56) u72 72) u120 120)⟩,⟨⟨(R (R Z985 u81 81) u84 84),Z6596,(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,(R Z1868 u98 98),(R u113 Z2921 113),(R (R (R (R Z4894 u8 8) u56 56) u72 72) u120 120)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5994,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R Z1249 u84 84) u120 120),Z7206,(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,Z2241,Z3317⟩,⟨⟨(R Z352 u103 103),Z6220,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u29 Z1469 29),(R Z7635 u28 28),(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u45 Z2385 45),Z3708⟩,⟨⟨Z688,Z6470,Z688,Z688⟩,(R u80 Z1644 80),(R u113 Z2614 113),(R (R Z4802 u8 8) u72 72)⟩,⟨⟨(R u93 Z1076 93),Z6638,(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R Z1973 u98 98),Z2991,Z5213⟩⟩,⟨⟨⟨(R u20 (R u12 Z155 12) 20),Z6030,(R u20 (R u12 Z155 12) 20),(R u20 (R u12 Z155 12) 20)⟩,⟨Z1335,Z7493,Z1335,Z1335⟩,Z2279,Z3384⟩,⟨⟨Z478,(R Z6364 u98 98),Z478,Z478⟩,⟨(R u93 Z1498 93),(R Z7709 u28 28),(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R (R Z2460 u16 16) u64 64),Z3813⟩,⟨⟨Z776,(R Z6508 u28 28),Z776,Z776⟩,Z1811,(R u113 Z2720 113),(R (R Z4824 u8 8) u72 72)⟩,⟨⟨Z1127,Z6690,Z1127,Z1127⟩,Z2067,Z3043,Z5479⟩⟩,⟨⟨⟨Z247,Z6084,Z247,Z247⟩,⟨Z1358,Z7531,Z1358,Z1358⟩,(R u109 Z2318 109),Z3505⟩,⟨⟨(R u12 Z518 12),Z6402,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u93 Z1533 93),Z7844,(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u113 Z2512 113),Z3876⟩,⟨⟨Z927,(R Z6548 u98 98),Z927,Z927⟩,Z1834,(R Z2782 u120 120),(R (R Z4857 u8 8) u72 72)⟩,⟨⟨Z1154,Z6826,Z1154,Z1154⟩,Z2156,(R u45 (R u29 Z3121 29) 45),Z5666⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20491 ok20491)
