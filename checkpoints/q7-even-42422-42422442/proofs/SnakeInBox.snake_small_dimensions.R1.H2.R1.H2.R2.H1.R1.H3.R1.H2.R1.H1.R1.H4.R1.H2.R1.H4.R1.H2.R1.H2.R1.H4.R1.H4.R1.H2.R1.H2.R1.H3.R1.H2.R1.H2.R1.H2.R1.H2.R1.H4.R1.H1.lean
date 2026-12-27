import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1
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
private def s33519 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522881) (lf 57349) (lf 57349)) (node (lf 33538124849165) (lf 1116987273641295902) (lf 33538124849165) (lf 33538124849165)) (node (lf 130306960629957) (lf 1135023662652096576) (lf 130306960629957) (lf 130306960629957)) (node (lf 7449927727) (lf 1130534361642156102) (lf 7449927727) (lf 7449927727))) (node (node (lf 1188989886728839172) (lf 3309941) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 101716973740197) (lf 1144052852273938462) (lf 101716973740197) (lf 101716973740197)) (node (lf 65426781003847) (lf 101165472743432) (lf 65426781003847) (lf 65426781003847)) (node (lf 134705544077493) (lf 140749837500424) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 3422740499) (lf 963864884028997667) (lf 3422740499) (lf 3422740499)) (node (lf 9224227824150015983770) (lf 900814489917128748) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 778327) (lf 101165472841748) (lf 778327) (lf 778327)) (node (lf 1153058410180968632) (lf 882806692101259286) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 352291) (lf 109957605818435) (lf 352291) (lf 352291)) (node (lf 98531217821732469624815622) (lf 900818886352961588) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6912794663) (lf 1071947981182058534) (lf 6912794663) (lf 6912794663)) (node (lf 3293449) (lf 140750777352262) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597587) (lf 3490125) (lf 1597587) (lf 1597587)) (node (lf 8707709976289488486564) (lf 954862082686615582) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12322848423588385046542) (lf 954873078608461896) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 7449976913) (lf 1071984265065775208) (lf 7449976913) (lf 7449976913))) (node (node (lf 3020005381) (lf 3506557) (lf 3020005381) (lf 3020005381)) (node (lf 65424633258007) (lf 6442975272) (lf 65424633258007) (lf 65424633258007)) (node (lf 8120885321) (lf 1107970729612066824) (lf 8120885321) (lf 8120885321)) (node (lf 113039213253971786519593046) (lf 9076861010750892507148) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 14295408773) (lf 963877534721294388) (lf 14295408773) (lf 14295408773)) (node (lf 4362592311) (lf 1116987273641721900) (lf 4362592311) (lf 4362592311)) (node (lf 942147) (lf 738675561106538518) (lf 942147) (lf 942147)) (node (lf 141304224653533) (lf 1071953479344177188) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 125906229502117) (lf 1117004870861127756) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729259986953) (lf 9371864822732938641460) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047028777) (lf 129754184507500) (lf 7047028777) (lf 7047028777)) (node (lf 3440925) (lf 1107993272821661764) (lf 3440925) (lf 3440925)))) (node (node (node (lf 10000375941) (lf 3391835) (lf 10000375941) (lf 10000375941)) (node (lf 97318524477583) (lf 112155286831134) (lf 97318524477583) (lf 97318524477583)) (node (lf 7718215763) (lf 9371900864724097204300) (lf 7718215763) (lf 7718215763)) (node (lf 16309182643) (lf 1099009161364930670) (lf 16309182643) (lf 16309182643))) (node (node (lf 25840603750407) (lf 4496818206) (lf 25840603750407) (lf 25840603750407)) (node (lf 9076653869361651925142) (lf 963886874261880872) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810635) (lf 1044920335097200652) (lf 1810635) (lf 1810635)) (node (lf 135805995245751) (lf 8781587005880947834894) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 14429642887) (lf 109955995140131) (lf 14429642887) (lf 14429642887)) (node (lf 175926223028284) (lf 963865983540789294) (lf 175926223028284) (lf 175926223028284)) (node (lf 8929278100447367282850) (lf 1130538756467507222) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 141304358953151) (lf 8781587017975575740452) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 88859811084653856798556166) (lf 117654187327555) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 128107132035269) (lf 1135007169977516086) (lf 128107132035269) (lf 128107132035269)) (node (lf 9224444023324234301610) (lf 138002669437008) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3260711) (lf 140753864425588) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4764917767) (lf 3211625) (lf 4764917767) (lf 4764917767)) (node (lf 7717969971) (lf 1135019264605519902) (lf 7717969971) (lf 7717969971)) (node (lf 102762974726246480931749908) (lf 1135024762163822678) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 112434676557187076642734132) (lf 1153011673687425032) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 1712271) (lf 100059182333987) (lf 1712271) (lf 1712271)) (node (lf 11585104751533025017898) (lf 7896017206044386557996) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 8389402717) (lf 1130511268139532302) (lf 8389402717) (lf 8389402717)) (node (lf 1693419988264583272) (lf 1062950677062189076) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1269899) (lf 136347495456832) (lf 1269899) (lf 1269899)) (node (lf 97926681079912863791333380) (lf 9371864819434403758126) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443613413) (lf 140748495478820) (lf 16443613413) (lf 16443613413)) (node (lf 3187075) (lf 8781587019075087368230) (lf 3187075) (lf 3187075))) (node (node (lf 1333122667058069512) (lf 139646433230915) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 1679437) (lf 918844280247222336) (lf 1679437) (lf 1679437)) (node (lf 139104127590605) (lf 1062957274601717828) (lf 139104127590605) (lf 139104127590605)) (node (lf 3391797) (lf 1153035867104346182) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 548875) (lf 3227973) (lf 548875) (lf 548875)) (node (lf 11068532857727317475340) (lf 819750793317302302) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 8707800064226900869260) (lf 1135024762163740736) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449960495) (lf 140750776918086) (lf 7449960495) (lf 7449960495))) (node (node (lf 13490004101) (lf 3277175) (lf 13490004101) (lf 13490004101)) (node (lf 101716973625493) (lf 900815587817930792) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804116066455) (lf 891797947497889800) (lf 135804116066455) (lf 135804116066455)) (node (lf 9150688575524852891828) (lf 7674737322161552801800) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 7748434236364146507923) (lf 1144008871808360492) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 532541) (lf 7822338316140471222316) (lf 532541) (lf 532541)) (node (lf 778271) (lf 1130512368053829652) (lf 778271) (lf 778271)) (node (lf 1007723) (lf 9076861016248450646038) (lf 1007723) (lf 1007723))) (node (node (lf 1400995) (lf 1135017070347386952) (lf 1400995) (lf 1400995)) (node (lf 963880284776317062) (lf 98962489475124) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15638257831) (lf 140748629696550) (lf 15638257831) (lf 15638257831)) (node (lf 3244301) (lf 140751448440912) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1409359877) (lf 3457359) (lf 1409359877) (lf 1409359877)) (node (lf 8707709976289488437388) (lf 1135006070465789982) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6510223437) (lf 963880277863219272) (lf 6510223437) (lf 6510223437)) (node (lf 202317522370664) (lf 1108013062084804712) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 11610988683) (lf 3408255) (lf 11610988683) (lf 11610988683)) (node (lf 11437512784544503578646) (lf 954873077803057192) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 12691900407449786155080) (lf 140754333794312) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 113039213249465437307715638) (lf 828752500919402510) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 1237015) (lf 1144013269854748707) (lf 1237015) (lf 1237015)) (node (lf 4228309039) (lf 9372080991117006307372) (lf 4228309039) (lf 4228309039)) (node (lf 1990885) (lf 138001058545686) (lf 1990885) (lf 1990885)) (node (lf 9445872513900345131196) (lf 891813892295540772) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1026915284114751620) (lf 963886874261880867) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7047028805) (lf 963869282746941492) (lf 7047028805) (lf 7047028805)) (node (lf 1117020816129425608) (lf 134152231018612) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3359007) (lf 1107994372333289542) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13221666949) (lf 3375457) (lf 13221666949) (lf 13221666949)) (node (lf 131403384938639) (lf 136347495432222) (lf 131403384938639) (lf 131403384938639)) (node (lf 14295916691) (lf 1144026463994642508) (lf 14295916691) (lf 14295916691)) (node (lf 66528306159701) (lf 140754334629998) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 9961448981879698046982) (lf 116561319460894) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 12416639157) (lf 1117010363385823272) (lf 12416639157) (lf 12416639157)) (node (lf 1827019) (lf 1130534357749841932) (lf 1827019) (lf 1827019)) (node (lf 135805189939383) (lf 828752501322055700) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1237141) (lf 116553870213155) (lf 1237141) (lf 1237141)) (node (lf 565315) (lf 1144009971319963694) (lf 565315) (lf 565315)) (node (lf 7047258181) (lf 96768030367780) (lf 7047258181) (lf 7047258181)) (node (lf 9445881521099734106334) (lf 1153049058962374692) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 127005875364007) (lf 1135024766928781398) (lf 127005875364007) (lf 127005875364007)) (node (lf 1044949476249747652) (lf 9150485880549023481910) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 68726792478797) (lf 138004548485228) (lf 68726792478797) (lf 68726792478797)) (node (lf 3457321) (lf 1153030369411907652) (lf 3457321) (lf 3457321)))) (node (node (node (lf 10134610055) (lf 3285391) (lf 10134610055) (lf 10134610055)) (node (lf 12282388627) (lf 1117009263874179102) (lf 12282388627) (lf 12282388627)) (node (lf 1098999269653364932) (lf 1144050653250650208) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 139104664576213) (lf 101166882029576) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14026907785) (lf 112161125400616) (lf 14026907785) (lf 14026907785)) (node (lf 1548443) (lf 7379517379178834346028) (lf 1548443) (lf 1548443)) (node (lf 8389369933) (lf 1062934733740933134) (lf 8389369933) (lf 8389369933)) (node (lf 141303956300009) (lf 140749837598740) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 156136825651220) (lf 138551552344128) (lf 156136825651220) (lf 156136825651220)) (node (lf 125908377215173) (lf 9298113871936450363438) (lf 125908377215173) (lf 125908377215173)) (node (lf 16443547813) (lf 96768164323366) (lf 16443547813) (lf 16443547813)) (node (lf 3285391) (lf 108864000622662) (lf 3285391) (lf 3285391))) (node (node (lf 7181017131) (lf 1144052856904466556) (lf 7181017131) (lf 7181017131)) (node (lf 59928820162573) (lf 1117002666804314176) (lf 59928820162573) (lf 59928820162573)) (node (lf 1135037413930598604) (lf 1098986071620747332) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3408183) (lf 8781713142954398154832) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1204357) (lf 3162439) (lf 1204357) (lf 1204357)) (node (lf 130303739125925) (lf 954858784151683102) (lf 130303739125925) (lf 130303739125925)) (node (lf 5436432399) (lf 139646433230912) (lf 5436432399) (lf 5436432399)) (node (lf 140203773452463) (lf 1130533262801600592) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 2885787659) (lf 3449251) (lf 2885787659) (lf 2885787659)) (node (lf 134702322458773) (lf 954862082686615592) (lf 134702322458773) (lf 134702322458773)) (node (lf 1108003719927611542) (lf 1044920334828765192) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 69827109511283) (lf 8781587002582412951560) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 3556941829) (lf 918829986595848227) (lf 3556941829) (lf 3556941829)) (node (lf 8389107765) (lf 7896161321232462676012) (lf 8389107765) (lf 8389107765)) (node (lf 843877) (lf 1062934734143586324) (lf 843877) (lf 843877)) (node (lf 2056427) (lf 7674593222366639472676) (lf 2056427) (lf 2056427))) (node (node (lf 24741763391493) (lf 954875276826345507) (lf 24741763391493) (lf 24741763391493)) (node (lf 1646665) (lf 7527172400960118521908) (lf 1646665) (lf 1646665)) (node (lf 16577781959) (lf 107763951951940) (lf 16577781959) (lf 16577781959)) (node (lf 3195157) (lf 1071986465498316908) (lf 3195157) (lf 3195157)))) (node (node (node (lf 2483134469) (lf 3342675) (lf 2483134469) (lf 2483134469)) (node (lf 61026049777679) (lf 918834384642424862) (lf 61026049777679) (lf 61026049777679)) (node (lf 794705) (lf 1117002666804510792) (lf 794705) (lf 794705)) (node (lf 1990771) (lf 1130534364192292972) (lf 1990771) (lf 1990771))) (node (node (lf 13758472325) (lf 3539327) (lf 13758472325) (lf 13758472325)) (node (lf 135802102669479) (lf 1135017065582231592) (lf 135802102669479) (lf 135802102669479)) (node (lf 1549304248956256328) (lf 698140415009931276) (lf 1549304248956256328) (lf 1549304248956256328)) (node (lf 140204444672231) (lf 828753600431046670) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 47830836371463) (lf 107214598045750) (lf 47830836371463) (lf 47830836371463)) (node (lf 8523341871) (lf 7379517380278345973806) (lf 8523341871) (lf 8523341871)) (node (lf 1990887) (lf 1130531059885998102) (lf 1990887) (lf 1990887)) (node (lf 2089087) (lf 1098979475154960420) (lf 2089087) (lf 2089087))) (node (node (lf 30239724216359) (lf 116554675683395) (lf 30239724216359) (lf 30239724216359)) (node (lf 5436416009) (lf 1144013269855109172) (lf 5436416009) (lf 5436416009)) (node (lf 136355080093896) (lf 138005219508342) (lf 136355080093896) (lf 136355080093896)) (node (lf 3490079) (lf 1071984267011932264) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1006706695) (lf 3514795) (lf 1006706695) (lf 1006706695)) (node (lf 8781505959783715651726) (lf 109957605818398) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1744981) (lf 9371909876321398472788) (lf 1744981) (lf 1744981)) (node (lf 68727597867061) (lf 140754334695542) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 9597722761) (lf 10939531294) (lf 9597722761) (lf 9597722761)) (node (lf 136351858475188) (lf 783720897457799212) (lf 136351858475188) (lf 136351858475188)) (node (lf 2056403) (lf 698139315632504846) (lf 2056403) (lf 2056403)) (node (lf 9150697582724241866934) (lf 9002758786880050085908) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1515671) (lf 117653516083264) (lf 1515671) (lf 1515671)) (node (lf 1614019) (lf 9150485876150976970798) (lf 1614019) (lf 1614019)) (node (lf 7315693605) (lf 1130512369127571492) (lf 7315693605) (lf 7315693605)) (node (lf 9408965512754617893054) (lf 140749300875302) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1035923583015338118) (lf 136347495694403) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1044949476249747592) (lf 9150503894947532996662) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 8389501005) (lf 138005219573878) (lf 8389501005) (lf 8389501005)) (node (lf 3457325) (lf 9076734940747651481668) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13355901063) (lf 3482023) (lf 13355901063) (lf 13355901063)) (node (lf 29140480991253) (lf 1117010363385823262) (lf 29140480991253) (lf 29140480991253)) (node (lf 9003002017000365523092) (lf 698136016694919176) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104933028053) (lf 140749300629512) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1450121) (lf 10939531304) (lf 1450121) (lf 1450121)) (node (lf 1564827) (lf 918828887084367916) (lf 1564827) (lf 1564827)) (node (lf 16980353237) (lf 1098963530759962638) (lf 16980353237) (lf 16980353237)) (node (lf 141303956283577) (lf 1153051256911921172) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1288063580368977934) (lf 918844288233209928) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 8412670172896167502018) (lf 9298122879135705120814) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7986815079) (lf 882796796832153638) (lf 7986815079) (lf 7986815079)) (node (lf 3350935) (lf 130854233178222) (lf 3350935) (lf 3350935))) (node (node (lf 11745468587) (lf 783720896249823262) (lf 11745468587) (lf 11745468587)) (node (lf 100344827939109294114947084) (lf 963882476215304256) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9298226494919463764140) (lf 140750642700356) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3506491) (lf 9076861061328427384936) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1597575) (lf 3293511) (lf 1597575) (lf 1597575)) (node (lf 130304007577741) (lf 1135002771930857502) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449698375) (lf 7822338331533634011208) (lf 7449698375) (lf 7449698375)) (node (lf 139654017663150) (lf 140751448006736) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 1155085) (lf 3391869) (lf 1155085) (lf 1155085)) (node (lf 9002839869819446395028) (lf 963870381587218472) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5839167561) (lf 1071941932593037320) (lf 5839167561) (lf 5839167561)) (node (lf 66528440279095) (lf 1153051256106614792) (lf 66528440279095) (lf 66528440279095))) (node (node (lf 12147925139) (lf 95663954616366) (lf 12147925139) (lf 12147925139)) (node (lf 12685058221) (lf 9371900847131911159852) (lf 12685058221) (lf 12685058221)) (node (lf 942183) (lf 1098963531162615828) (lf 942183) (lf 942183)) (node (lf 14020088513050138345532) (lf 891809494249029668) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 88255274378863047984037892) (lf 112161125564492) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5436416071) (lf 9298059832039456702516) (lf 5436416071) (lf 5436416071)) (node (lf 8121032807) (lf 114361021718608) (lf 8121032807) (lf 8121032807)) (node (lf 3277079) (lf 140753864360052) (lf 3277079) (lf 3277079)))) (node (node (node (lf 4630814725) (lf 3211609) (lf 4630814725) (lf 4630814725)) (node (lf 11142328850567594852366) (lf 1116992771199516702) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 14027432137) (lf 9372062992111659581512) (lf 14027432137) (lf 14027432137)) (node (lf 16577896691) (lf 1130538762238869612) (lf 16577896691) (lf 16577896691))) (node (node (lf 1171471) (lf 95660598911006) (lf 1171471) (lf 1171471)) (node (lf 135802505322663) (lf 112156629106728) (lf 135802505322663) (lf 135802505322663)) (node (lf 1007711) (lf 101165472776204) (lf 1007711) (lf 1007711)) (node (lf 136905775440055) (lf 1044936278150021134) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 84023517546408279781031942) (lf 100066497658934) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 17114325167) (lf 9150404811357684154414) (lf 17114325167) (lf 17114325167)) (node (lf 1925315) (lf 1130534358420930582) (lf 1925315) (lf 1925315)) (node (lf 14093884496544365527102) (lf 1153029267752779812) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 30239724199943) (lf 1135023667417153620) (lf 30239724199943) (lf 30239724199943)) (node (lf 128106595147973) (lf 954863182198341686) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040960235) (lf 138001864130628) (lf 16040960235) (lf 16040960235)) (node (lf 3309861) (lf 1099009163311087726) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1543626759) (lf 3260771) (lf 1543626759) (lf 1543626759)) (node (lf 11879694508) (lf 954875276826345502) (lf 11879694508) (lf 11879694508)) (node (lf 7852433477) (lf 9298276022413756923988) (lf 7852433477) (lf 7852433477)) (node (lf 68727329169461) (lf 828744803935240200) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1171593) (lf 138551552344094) (lf 1171593) (lf 1171593)) (node (lf 516147) (lf 7895990184446622285868) (lf 516147) (lf 516147)) (node (lf 9224371956932425629850) (lf 96767426281486) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 66528440393833) (lf 1044931880506163220) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 12416360585) (lf 6442999872) (lf 12416360585) (lf 12416360585)) (node (lf 1613893) (lf 7896125293534955274286) (lf 1613893) (lf 1613893)) (node (lf 15906709733) (lf 1062939682415673380) (lf 15906709733) (lf 15906709733)) (node (lf 17249059068) (lf 1071957877524906022) (lf 17249059068) (lf 17249059068))) (node (node (lf 57727112241189) (lf 138546787385411) (lf 57727112241189) (lf 57727112241189)) (node (lf 15772262603) (lf 9371909859828724056118) (lf 15772262603) (lf 15772262603)) (node (lf 110016824868412175078228012) (lf 936856485035114564) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3457327) (lf 1153051260133146692) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1188989884648439812) (lf 3178869) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 11363464594523139899412) (lf 138546787385374) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 7986667603) (lf 738675560167014408) (lf 7986667603) (lf 7986667603)) (node (lf 136905641074869) (lf 1044936277747367944) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 936845489046913160) (lf 918828892922937388) (lf 936845489046913160) (lf 936845489046913160)) (node (lf 2056371) (lf 1116987273641459756) (lf 2056371) (lf 2056371)) (node (lf 6510338135) (lf 738675560972320788) (lf 6510338135) (lf 6510338135)) (node (lf 9445854497302812360888) (lf 101166882144278) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10551960982613777367054) (lf 963880282359513160) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1630279) (lf 1144009971320225838) (lf 1630279) (lf 1630279)) (node (lf 7449927751) (lf 1044926383417786406) (lf 7449927751) (lf 7449927751)) (node (lf 3547567) (lf 891820490170613828) (lf 3547567) (lf 3547567))) (node (node (lf 15772016811) (lf 918828887084204062) (lf 15772016811) (lf 15772016811)) (node (lf 112713566560397) (lf 1144026463994478656) (lf 112713566560397) (lf 112713566560397)) (node (lf 909419) (lf 1130531063107223622) (lf 909419) (lf 909419)) (node (lf 3408193) (lf 1153056760375722092) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 155653) (lf 3547567) (lf 155653) (lf 155653)) (node (lf 59926403915789) (lf 1135001672419213342) (lf 59926403915789) (lf 59926403915789)) (node (lf 130305886822541) (lf 1144030862041055296) (lf 130305886822541) (lf 130305886822541)) (node (lf 1040495) (lf 1130537660177088582) (lf 1040495) (lf 1040495))) (node (node (lf 1122439) (lf 3342709) (lf 1122439) (lf 1122439)) (node (lf 134702322573477) (lf 900814488306286632) (lf 134702322573477) (lf 134702322573477)) (node (lf 65426780905495) (lf 138001058430984) (lf 65426780905495) (lf 65426780905495)) (node (lf 9298276040563618513108) (lf 7305793433487435923464) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 5570224147) (lf 94564442800163) (lf 5570224147) (lf 5570224147)) (node (lf 1548349) (lf 9150485875051465343020) (lf 1548349) (lf 1548349)) (node (lf 8523604055) (lf 138001058529300) (lf 8523604055) (lf 8523604055)) (node (lf 1024123) (lf 1098979474215436310) (lf 1024123) (lf 1024123))) (node (node (lf 417827) (lf 109964249792584) (lf 417827) (lf 417827)) (node (lf 127008023060679) (lf 918833285130879028) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040927463) (lf 1130534359494672422) (lf 16040927463) (lf 16040927463)) (node (lf 3326217) (lf 1044949474571255888) (lf 3326217) (lf 3326217)))) (node (node (node (lf 7158066364012550996100) (lf 3539277) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8707655931444491223180) (lf 963869282075574302) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12322920488879407054862) (lf 9150539933640156676168) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 7449944145) (lf 1130534363923857512) (lf 7449944145) (lf 7449944145))) (node (node (lf 5167489029) (lf 3539325) (lf 5167489029) (lf 5167489029)) (node (lf 65424633159703) (lf 136347495432232) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510256201) (lf 1130538755527983112) (lf 6510256201) (lf 6510256201)) (node (lf 113039213253971786519461942) (lf 1153051256375050252) (lf 113039213253971786519461942) (lf 113039213253971786519461942))) (node (node (lf 14295670933) (lf 98962489376803) (lf 14295670933) (lf 14295670933)) (node (lf 4362592303) (lf 1135001672419639340) (lf 4362592303) (lf 4362592303)) (node (lf 106994141370981130044981282) (lf 747682760361295894) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141304224653501) (lf 1098975077108449316) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 125905692565637) (lf 1135019269370642508) (lf 125905692565637) (lf 125905692565637)) (node (lf 5436416069) (lf 954862083492184116) (lf 5436416069) (lf 5436416069)) (node (lf 108807751456828358694338600) (lf 138004548419692) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3473693) (lf 140750643200068) (lf 3473693) (lf 3473693)))) (node (node (node (lf 11074117765) (lf 3490139) (lf 11074117765) (lf 11074117765)) (node (lf 131403519221927) (lf 116553870213150) (lf 131403519221927) (lf 131403519221927)) (node (lf 102158438002440724053245970) (lf 963882476886474828) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 9224480056519836713138) (lf 1130537662861443182) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 2080497671) (lf 13086752798) (lf 2080497671) (lf 2080497671)) (node (lf 9076626847213796245654) (lf 116554675683368) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2056413) (lf 1130531059214909452) (lf 2056413) (lf 2056413)) (node (lf 140204310323415) (lf 9076861011850404134926) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 14429905047) (lf 109955995164736) (lf 14429905047) (lf 14429905047)) (node (lf 21475369022) (lf 95663954591790) (lf 21475369022) (lf 21475369022)) (node (lf 1876069) (lf 140747891458070) (lf 1876069) (lf 1876069)) (node (lf 141304358887647) (lf 9002947946860493013028) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 88859811120682653817520134) (lf 117660831187030) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 114912455598217) (lf 1144014369366474806) (lf 114912455598217) (lf 114912455598217)) (node (lf 1941613) (lf 127555698122856) (lf 1941613) (lf 1941613)) (node (lf 3309863) (lf 7674737355146901635140) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4765048839) (lf 3309929) (lf 4765048839) (lf 4765048839)) (node (lf 12282405043) (lf 1144026463994478622) (lf 12282405043) (lf 12282405043)) (node (lf 117112149942421) (lf 1144031961552781398) (lf 117112149942421) (lf 117112149942421)) (node (lf 139104933028083) (lf 792724803009429512) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14027202703) (lf 10939269160) (lf 14027202703) (lf 14027202703)) (node (lf 1564861) (lf 810742497369554988) (lf 1564861) (lf 1564861)) (node (lf 794717) (lf 1130517865209397262) (lf 794717) (lf 794717)) (node (lf 141303956300021) (lf 1071957876316946452) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 6241296397) (lf 136352529055808) (lf 6241296397) (lf 6241296397)) (node (lf 97926681115941660810297348) (lf 7896161322331974303790) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906676933) (lf 140748495216676) (lf 15906676933) (lf 15906676933)) (node (lf 3195139) (lf 1153049059096592422) (lf 3195139) (lf 3195139))) (node (node (lf 1400875) (lf 139651063988320) (lf 1400875) (lf 1400875)) (node (lf 59928551710733) (lf 954873077803057216) (lf 59928551710733) (lf 59928551710733)) (node (lf 139104127590573) (lf 1130533261996294212) (lf 139104127590573) (lf 139104127590573)) (node (lf 3424565) (lf 1153049061244076102) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260741) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11068532865973856059404) (lf 95661806960670) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 8707854109071898132620) (lf 1144031961552699456) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8523735143) (lf 140754334302278) (lf 8523735143) (lf 8523735143))) (node (node (lf 13490004101) (lf 3309943) (lf 13490004101) (lf 13490004101)) (node (lf 134702591025317) (lf 95663954444328) (lf 134702591025317) (lf 134702591025317)) (node (lf 1108007568553951430) (lf 1130512367248523272) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9298262528114529304756) (lf 8560181037701221892104) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1220629) (lf 819750793317302307) (lf 1220629) (lf 1220629)) (node (lf 8389140541) (lf 918828888426643500) (lf 8389140541) (lf 8389140541)) (node (lf 8523603999) (lf 1130517865612050452) (lf 8523603999) (lf 8523603999)) (node (lf 2072827) (lf 1153051257046138902) (lf 2072827) (lf 2072827))) (node (node (lf 1466531) (lf 1144024264971190307) (lf 1466531) (lf 1466531)) (node (lf 1035937878814244998) (lf 1116991671687970868) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16577847527) (lf 140754334040102) (lf 16577847527) (lf 16577847527)) (node (lf 3162383) (lf 1062977067220303976) (lf 3162383) (lf 3162383)))) (node (node (node (lf 2483101701) (lf 3490127) (lf 2483101701) (lf 2483101701)) (node (lf 1433647) (lf 1144013269854748702) (lf 1433647) (lf 1433647)) (node (lf 663629) (lf 9150548940839411433544) (lf 663629) (lf 663629)) (node (lf 202317522370640) (lf 1130538761970434152) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 13758472331) (lf 3441023) (lf 13758472331) (lf 13758472331)) (node (lf 101717107957927) (lf 963880277192015912) (lf 101717107957927) (lf 101717107957927)) (node (lf 1549291054145634376) (lf 698136016963354636) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 140204444672243) (lf 7674584203072756809742) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 30238650327059) (lf 1144013269854871604) (lf 30238650327059) (lf 30238650327059)) (node (lf 4228309023) (lf 810743594733699118) (lf 4228309023) (lf 4228309023)) (node (lf 1876163) (lf 882790749182656534) (lf 1876163) (lf 1876163)) (node (lf 9445872513900345000124) (lf 936849888569327652) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1026919682161262724) (lf 963886874261880899) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 4899512329) (lf 9150548929844295155764) (lf 4899512329) (lf 4899512329)) (node (lf 136355080093924) (lf 138005085290612) (lf 136355080093924) (lf 136355080093924)) (node (lf 3408159) (lf 140750777417798) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13221798021) (lf 3408225) (lf 13221798021) (lf 13221798021)) (node (lf 7010555477762724118670) (lf 138546787123230) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 16309215443) (lf 963886874932985940) (lf 16309215443) (lf 16309215443)) (node (lf 66528306159669) (lf 1130538762775740532) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 11745222795) (lf 117653515821086) (lf 11745222795) (lf 11745222795)) (node (lf 136901614297269) (lf 136347495694376) (lf 136901614297269) (lf 136901614297269)) (node (lf 2056415) (lf 1098963530625744908) (lf 2056415) (lf 2056415)) (node (lf 9372063017957968363734) (lf 7674584206371291693076) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 10134659209) (lf 116553870237760) (lf 10134659209) (lf 10134659209)) (node (lf 581699) (lf 7527172397661583638574) (lf 581699) (lf 581699)) (node (lf 7047258149) (lf 101166076878884) (lf 7047258149) (lf 7047258149)) (node (lf 9445881521099734106302) (lf 9076861023945032040484) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 127005338427527) (lf 1144031961552699427) (lf 127005338427527) (lf 127005338427527)) (node (lf 936859236700815496) (lf 9298059833138968330294) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 8389501029) (lf 130854233006190) (lf 8389501029) (lf 8389501029)) (node (lf 3162411) (lf 8560226106682844512324) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11208351879) (lf 3375473) (lf 11208351879) (lf 11208351879)) (node (lf 16308953267) (lf 1135023662652096542) (lf 16308953267) (lf 16308953267)) (node (lf 990909030104334484) (lf 1144052852273938528) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 139104664576181) (lf 882802293115224072) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1450125) (lf 112163272884264) (lf 1450125) (lf 1450125)) (node (lf 2056381) (lf 7822239236948668891180) (lf 2056381) (lf 2056381)) (node (lf 761933) (lf 1130533258372415502) (lf 761933) (lf 761933)) (node (lf 141303956299961) (lf 1153029266679037972) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 156136825651212) (lf 139648916504640) (lf 156136825651212) (lf 156136825651212)) (node (lf 117111478853765) (lf 9371900848231422787630) (lf 117111478853765) (lf 117111478853765)) (node (lf 15369543845) (lf 138000521805862) (lf 15369543845) (lf 15369543845)) (node (lf 3293443) (lf 114361558761552) (lf 3293443) (lf 3293443))) (node (node (lf 3154468875) (lf 4295295006) (lf 3154468875) (lf 3154468875)) (node (lf 59928551661581) (lf 1135017065582231616) (lf 59928551661581) (lf 59928551661581)) (node (lf 1135037413930598572) (lf 1130537660042870852) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3424567) (lf 9076861048134287851600) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1335429) (lf 3211591) (lf 1335429) (lf 1335429)) (node (lf 103915728511141) (lf 963865983540641822) (lf 103915728511141) (lf 103915728511141)) (node (lf 7449747527) (lf 1135043453861691456) (lf 7449747527) (lf 7449747527)) (node (lf 139654017663206) (lf 1130534362313244752) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 2885804043) (lf 3187075) (lf 2885804043) (lf 2885804043)) (node (lf 6936804533563976614036) (lf 98962489376808) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1108007568553853078) (lf 1130531058946473992) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 66528440377399) (lf 1153035862943596552) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 5704425477) (lf 954858784151683107) (lf 5704425477) (lf 5704425477)) (node (lf 499757) (lf 954857685445673004) (lf 499757) (lf 499757)) (node (lf 942181) (lf 1130533258775068692) (lf 942181) (lf 942181)) (node (lf 2072701) (lf 1153012775078117412) (lf 2072701) (lf 2072701))) (node (node (lf 55528357437477) (lf 954875284275494988) (lf 55528357437477) (lf 55528357437477)) (node (lf 4899528773) (lf 7822320306140008218676) (lf 4899528773) (lf 4899528773)) (node (lf 16577781927) (lf 138001864065092) (lf 16577781927) (lf 16577781927)) (node (lf 3277077) (lf 1108015262517346412) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630618117) (lf 3539285) (lf 4630618117) (lf 4630618117)) (node (lf 11142112669538808283150) (lf 954863182198259742) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 53331750395977) (lf 1135017065582428232) (lf 53331750395977) (lf 53331750395977)) (node (lf 7986913395) (lf 1130537662727225452) (lf 7986913395) (lf 7986913395))) (node (node (lf 13758734477) (lf 10939293736) (lf 13758734477) (lf 13758734477)) (node (lf 135802102669463) (lf 1144024264971190312) (lf 135802102669463) (lf 135802102669463)) (node (lf 778333) (lf 738675560435449868) (lf 778333) (lf 778333)) (node (lf 140204444672215) (lf 8781397854696597929998) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 47832447049751) (lf 963870386754863158) (lf 47832447049751) (lf 47832447049751)) (node (lf 8523341855) (lf 7527091332868290822190) (lf 8523341855) (lf 8523341855)) (node (lf 1892547) (lf 1062934734277804054) (lf 1892547) (lf 1892547)) (node (lf 14093884496544902529118) (lf 1107986674409717796) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 25841275035655) (lf 116561319559252) (lf 25841275035655) (lf 25841275035655)) (node (lf 57729796874249) (lf 9372080995515052818484) (lf 57729796874249) (lf 57729796874249)) (node (lf 136355080077512) (lf 17181311131) (lf 136355080077512) (lf 136355080077512)) (node (lf 3522847) (lf 140753059119208) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1543577607) (lf 3539297) (lf 1543577607) (lf 1543577607)) (node (lf 8781505959783715618958) (lf 1117002666804314142) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5704933445) (lf 1117009263874277460) (lf 5704933445) (lf 5704933445)) (node (lf 66528306044981) (lf 828740405888663560) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 1171597) (lf 6442999838) (lf 1171597) (lf 1171597)) (node (lf 516157) (lf 7379481350381815316524) (lf 516157) (lf 516157)) (node (lf 1728667) (lf 1130485979371716622) (lf 1728667) (lf 1728667)) (node (lf 9372063017957162926262) (lf 9076545763175022510100) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 12416376969) (lf 117660831105088) (lf 12416376969) (lf 12416376969)) (node (lf 1630403) (lf 9298059828740921819182) (lf 1630403) (lf 1630403)) (node (lf 7852564549) (lf 936838892849070116) (lf 7852564549) (lf 7852564549)) (node (lf 141304359002361) (lf 891813892429758502) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 1035927981061849222) (lf 136352529055840) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1044949476249731208) (lf 954863183003811894) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 8389500973) (lf 17181376667) (lf 8389500973) (lf 8389500973)) (node (lf 3506477) (lf 1153035866970128452) (lf 3506477) (lf 3506477)))) (node (node (node (lf 13356032135) (lf 3506545) (lf 13356032135) (lf 13356032135)) (node (lf 64324987412517) (lf 1135024762163740702) (lf 64324987412517) (lf 64324987412517)) (node (lf 1098999269653250196) (lf 698139315229851656) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 139104933028021) (lf 882806691161735176) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1712265) (lf 6442999848) (lf 1712265) (lf 1712265)) (node (lf 2056383) (lf 954857684640202796) (lf 2056383) (lf 2056383)) (node (lf 16980353229) (lf 140747891392526) (lf 16980353229) (lf 16980353229)) (node (lf 136905641238713) (lf 792723704437309462) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1288081172555022350) (lf 954873077803057187) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 8412634141899923931268) (lf 9371909855430677545006) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047274567) (lf 1130511269750145062) (lf 7047274567) (lf 7047274567)) (node (lf 3449251) (lf 134152768061556) (lf 3449251) (lf 3449251))) (node (node (lf 11611234443) (lf 819749693805658142) (lf 11611234443) (lf 11611234443)) (node (lf 100344827939107644646129676) (lf 112156629106752) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1135037413527748780) (lf 140754334285892) (lf 1135037413527748780) (lf 1135037413527748780)) (node (lf 3522875) (lf 9076870070726705397868) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1204363) (lf 3342663) (lf 1204363) (lf 1204363)) (node (lf 130304812884133) (lf 1144009971319816222) (lf 130304812884133) (lf 130304812884133)) (node (lf 7449698319) (lf 7896125307828606435400) (lf 7449698319) (lf 7449698319)) (node (lf 139654017630382) (lf 140754334384208) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 3020005387) (lf 3416479) (lf 3020005387) (lf 3020005387)) (node (lf 9002857884217955877012) (lf 100062001020968) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8120885333) (lf 1130534357481406472) (lf 8120885333) (lf 8120885333)) (node (lf 66528440148023) (lf 7674584201973245181964) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 14295408787) (lf 1116988373152940067) (lf 14295408787) (lf 14295408787)) (node (lf 16980091061) (lf 963864884700430380) (lf 16980091061) (lf 16980091061)) (node (lf 843843) (lf 1130537656821645332) (lf 843843) (lf 843843)) (node (lf 114852565098911132447113276) (lf 936845490522816548) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 88255274414891845003001860) (lf 112156629106755) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 44535120453641) (lf 9371846808334429126708) (lf 44535120453641) (lf 44535120453641)) (node (lf 8121032805) (lf 138002669371472) (lf 8121032805) (lf 8121032805)) (node (lf 3326231) (lf 140753998577782) (lf 3326231) (lf 3326231)))) (node (node (node (lf 10000343173) (lf 3277145) (lf 10000343173) (lf 10000343173)) (node (lf 11142328850567594819598) (lf 1135007169977434142) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14027423944) (lf 9372081006510169096264) (lf 14027423944) (lf 14027423944)) (node (lf 16443662515) (lf 140753327317100) (lf 16443662515) (lf 16443662515))) (node (node (lf 25840603750411) (lf 95668450738206) (lf 25840603750411) (lf 25840603750411)) (node (lf 135801968320663) (lf 1117004865827602472) (lf 135801968320663) (lf 135801968320663)) (node (lf 12765696389844770111562) (lf 138001058463756) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 136905775308983) (lf 1107986672933322766) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 12282159251) (lf 100062001127478) (lf 12282159251) (lf 12282159251)) (node (lf 175926223028284) (lf 900815587818078254) (lf 175926223028284) (lf 175926223028284)) (node (lf 1925283) (lf 1098963531296833558) (lf 1925283) (lf 1925283)) (node (lf 115457101795695841518534718) (lf 7674737337554715590692) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 56628540203047) (lf 1144030866671910996) (lf 56628540203047) (lf 56628540203047)) (node (lf 110514274869385) (lf 963870381587300406) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906726091) (lf 108864000450630) (lf 15906726091) (lf 15906726091)) (node (lf 3326245) (lf 1108016362565845102) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2617368583) (lf 3309923) (lf 2617368583) (lf 2617368583)) (node (lf 1466419) (lf 963882476215304222) (lf 1466419) (lf 1466419)) (node (lf 5704818709) (lf 9372062998708729348180) (lf 5704818709) (lf 5704818709)) (node (lf 112434676557187077582389332) (lf 792723703497785352) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 11879440521) (lf 139648916504606) (lf 11879440521) (lf 11879440521)) (node (lf 516139) (lf 783720899605282860) (lf 516139) (lf 516139)) (node (lf 1810525) (lf 138000521609230) (lf 1810525) (lf 1810525)) (node (lf 8121147509) (lf 140749300727828) (lf 8121147509) (lf 8121147509))) (node (node (lf 1515657) (lf 13087014976) (lf 1515657) (lf 1515657)) (node (lf 46734412161093) (lf 918829987938271278) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443580645) (lf 1071946881670430756) (lf 16443580645) (lf 16443580645)) (node (lf 17249059064) (lf 1098979475289178150) (lf 17249059064) (lf 17249059064))) (node (node (lf 57727112241161) (lf 138551552344160) (lf 57727112241161) (lf 57727112241161)) (node (lf 13758980235) (lf 1116992771199860790) (lf 13758980235) (lf 13758980235)) (node (lf 139104127639757) (lf 1130517868833275972) (lf 139104127639757) (lf 139104127639757)) (node (lf 3506479) (lf 1153055658179723332) (lf 3506479) (lf 3506479)))) (node (node (node (lf 9740205152082650513412) (lf 3195253) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 11363716799950764785700) (lf 139646433230878) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 7986667591) (lf 747682759421771784) (lf 7986667591) (lf 7986667591)) (node (lf 139104664461525) (lf 1071957875511640072) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1204243) (lf 918841537910636588) (lf 1204243) (lf 1204243)) (node (lf 1400987) (lf 1135001672419377196) (lf 1400987) (lf 1400987)) (node (lf 794719) (lf 747682760227078164) (lf 794719) (lf 794719)) (node (lf 1153058410315284664) (lf 891809493309505558) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1335331) (lf 963880277192015939) (lf 1335331) (lf 1335331)) (node (lf 5839069255) (lf 9298276001523035996206) (lf 5839069255) (lf 5839069255)) (node (lf 7449927719) (lf 1130531060959739942) (lf 7449927719) (lf 7449927719)) (node (lf 3178761) (lf 1044942877501489220) (lf 3178761) (lf 3178761))) (node (node (lf 1417261) (lf 954857684640038942) (lf 1417261) (lf 1417261)) (node (lf 130306155323589) (lf 963886874261880896) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449960495) (lf 1062958374113345606) (lf 7449960495) (lf 7449960495)) (lf 3440961))))) (node (node (node (node (node (lf 548869) (lf 3178821) (lf 548869) (lf 548869)) (node (lf 11068316684945203691532) (lf 1144008871808172062) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 8707854109071898132676) (lf 117654187327552) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8523735087) (lf 1130538759688732742) (lf 8523735087) (lf 8523735087))) (node (node (lf 13490004103) (lf 3162487) (lf 13490004103) (lf 13490004103)) (node (lf 103916265447589) (lf 94564442800168) (lf 103916265447589) (lf 103916265447589)) (node (lf 103367511432038389123694614) (lf 882790748243132424) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 9298276040563618513076) (lf 7674728314962298044424) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 14161191059) (lf 94568939520044) (lf 14161191059) (lf 14161191059)) (node (lf 4362575925) (lf 9298059827641410191404) (lf 4362575925) (lf 4362575925)) (node (lf 6376054815) (lf 882790749048438804) (lf 6376054815) (lf 6376054815)) (node (lf 1040507) (lf 140749837615126) (lf 1040507) (lf 1040507))) (node (node (lf 1351843) (lf 1117002666804314179) (lf 1351843) (lf 1351843)) (node (lf 118210990497927) (lf 954862082686713908) (lf 118210990497927) (lf 118210990497927)) (node (lf 16577798375) (lf 1098969578946330662) (lf 16577798375) (lf 16577798375)) (node (lf 3178765) (lf 1062963873080770640) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1089541) (lf 3359055) (lf 1089541) (lf 1089541)) (node (lf 8707709976289488486540) (lf 98962489376798) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12322920488879407022094) (lf 9298113886230101524552) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 7315726417) (lf 1099005862830047336) (lf 7315726417) (lf 7315726417))) (node (node (lf 5167751181) (lf 3359103) (lf 5167751181) (lf 5167751181)) (node (lf 11437260579116744491030) (lf 138546787123240) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 8120967253) (lf 140747891343368) (lf 8120967253) (lf 8120967253)) (node (lf 113038991888536552793096246) (lf 828743704826249230) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 117110136283269) (lf 98962489499700) (lf 117110136283269) (lf 117110136283269)) (node (lf 4362592287) (lf 1144008871808598060) (lf 4362592287) (lf 4362592287)) (node (lf 1892581) (lf 96767426347030) (lf 1892581) (lf 1892581)) (node (lf 139104664527069) (lf 1107982276363206692) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 810742502000967812) (lf 1144026463994478659) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 57729796874309) (lf 9150539922645040398388) (lf 57729796874309) (lf 57729796874309)) (node (lf 136904835915977) (lf 130853696135278) (lf 136904835915977) (lf 136904835915977)) (node (lf 3490077) (lf 1071965575314260038) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13221601413) (lf 3539291) (lf 13221601413) (lf 13221601413)) (node (lf 131404458762415) (lf 117653516058654) (lf 131404458762415) (lf 131404458762415)) (node (lf 14430150867) (lf 1117004865827766348) (lf 14430150867) (lf 14430150867)) (node (lf 2007157) (lf 1108016360619688046) (lf 2007157) (lf 2007157))) (node (node (lf 3154239495) (lf 109964249595934) (lf 3154239495) (lf 3154239495)) (node (lf 9076653869361651826838) (lf 1135023662652096552) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810587) (lf 1062934733606715404) (lf 1810587) (lf 1810587)) (node (lf 140204310323383) (lf 1153051256509267982) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 118209782145159) (lf 109964249595968) (lf 118209782145159) (lf 118209782145159)) (node (lf 21475369020) (lf 1116988373153087534) (lf 21475369020) (lf 21475369020)) (node (lf 7315726437) (lf 140754333909014) (lf 7315726437) (lf 7315726437)) (node (lf 141304358887615) (lf 9076734923155465437220) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 88859811120685952352403462) (lf 1117010363385823299) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 128106595131529) (lf 7896107283534492270646) (lf 128106595131529) (lf 128106595131529)) (node (lf 8389501035) (lf 138004280049768) (lf 8389501035) (lf 8389501035)) (node (lf 3326247) (lf 8560181070686570725444) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11208302727) (lf 3342697) (lf 11208302727) (lf 11208302727)) (node (lf 12148170899) (lf 963886874261880862) (lf 12148170899) (lf 12148170899)) (node (lf 121510330671253) (lf 9298276023513268551766) (lf 121510330671253) (lf 121510330671253)) (node (lf 136905641320661) (lf 828753600028393480) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1155209) (lf 109962102112296) (lf 1155209) (lf 1155209)) (node (lf 1548467) (lf 9297969755648862617644) (lf 1548467) (lf 1548467)) (node (lf 8389369941) (lf 1044920335231418382) (lf 8389369941) (lf 8389369941)) (node (lf 136905775554793) (lf 1098979474081218580) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 156134677839884) (lf 138549404860480) (lf 156134677839884) (lf 156134677839884)) (node (lf 117111747322053) (lf 954858784957300782) (lf 117111747322053) (lf 117111747322053)) (node (lf 15906676901) (lf 140754334023716) (lf 15906676901) (lf 15906676901)) (node (lf 3219847) (lf 9076861025044543668262) (lf 3219847) (lf 3219847))) (node (node (lf 3154485291) (lf 1135043458626453624) (lf 3154485291) (lf 3154485291)) (node (lf 59928820162629) (lf 963880277192015936) (lf 59928820162629) (lf 59928820162629)) (node (lf 130307497500845) (lf 1071964473856475204) (lf 130307497500845) (lf 130307497500845)) (node (lf 3522869) (lf 9076861042636729712710) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1106053) (lf 3293509) (lf 1106053) (lf 1106053)) (node (lf 11068532865973856010252) (lf 900815587817930782) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 8707854107422429315212) (lf 136347495694400) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8523735087) (lf 1130531063778312272) (lf 8523735087) (lf 8523735087))) (node (node (lf 1646729) (lf 3342711) (lf 1646729) (lf 1646729)) (node (lf 134702591025301) (lf 900818886352863272) (lf 134702591025301) (lf 134702591025301)) (node (lf 999917328870719638) (lf 936833943771676680) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 9298276040562678857908) (lf 1153030365385375752) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 3556941843) (lf 95668450885678) (lf 3556941843) (lf 3556941843)) (node (lf 4094074925) (lf 9150503889449974857772) (lf 4094074925) (lf 4094074925)) (node (lf 17114587351) (lf 1044920335634071572) (lf 17114587351) (lf 17114587351)) (node (lf 2089211) (lf 792724804888477732) (lf 2089211) (lf 2089211))) (node (node (lf 1351717) (lf 1144024264971190339) (lf 1351717) (lf 1351717)) (node (lf 8486466154191170060422) (lf 1135006070465888308) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040911047) (lf 12349472923) (lf 16040911047) (lf 16040911047)) (node (lf 3244303) (lf 1071984266475061352) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4630585349) (lf 3539279) (lf 4630585349) (lf 4630585349)) (node (lf 25841409253391) (lf 100059853537310) (lf 25841409253391) (lf 25841409253391)) (node (lf 6510223433) (lf 9298122893429356281928) (lf 6510223433) (lf 6510223433)) (node (lf 202317522337872) (lf 140754334580840) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 112711552835723) (lf 3473791) (lf 112711552835723) (lf 112711552835723)) (node (lf 105015777091751) (lf 109957605818408) (lf 105015777091751) (lf 105015777091751)) (node (lf 1549304248285167688) (lf 698139315498287116) (lf 1549304248285167688) (lf 1549304248285167688)) (node (lf 136905775538391) (lf 8781388847497343172622) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 47830836371475) (lf 100059853537315) (lf 47830836371475) (lf 47830836371475)) (node (lf 8523341879) (lf 810743596881182766) (lf 8523341879) (lf 8523341879)) (node (lf 1876131) (lf 1130511268676403222) (lf 1876131) (lf 1876131)) (node (lf 9445872513899808129212) (lf 1044936279626416164) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 8412526040113556504708) (lf 963886881576763476) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729259970569) (lf 1116991671688233012) (lf 57729259970569) (lf 57729259970569)) (node (lf 128108541542600) (lf 135251742646390) (lf 128108541542600) (lf 128108541542600)) (node (lf 3440927) (lf 1044949475108126800) (lf 3440927) (lf 3440927)))) (node (node (node (lf 7231862348606289805445) (lf 3473761) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8781505959783715651750) (lf 139646432968734) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14430134419) (lf 9150548947436481200212) (lf 14430134419) (lf 14430134419)) (node (lf 68727329415221) (lf 140753863925876) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 11745222791) (lf 117660831105054) (lf 11745222791) (lf 11745222791)) (node (lf 16711622839) (lf 138546787385384) (lf 16711622839) (lf 16711622839)) (node (lf 1826971) (lf 1130537656284774412) (lf 1826971) (lf 1826971)) (node (lf 9372063017957968363702) (lf 828753600833699860) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 12416376981) (lf 116561319460928) (lf 12416376981) (lf 12416376981)) (node (lf 614467) (lf 7896107279136445759534) (lf 614467) (lf 614467)) (node (lf 7852630117) (lf 882795697320525860) (lf 7852630117) (lf 7852630117)) (node (lf 9445881521099733975230) (lf 101166882275366) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 819750800901554310) (lf 1144031966183538774) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8560226109437932765320) (lf 9371846809433940754486) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7315693645) (lf 138004682702958) (lf 7315693645) (lf 7315693645)) (node (lf 3375405) (lf 8707800059272789360708) (lf 3375405) (lf 3375405)))) (node (node (node (lf 13355835527) (lf 3408241) (lf 13355835527) (lf 13355835527)) (node (lf 8929043885775664726162) (lf 1144030862041055262) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1098999269653364884) (lf 11812429947) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 134706483601589) (lf 891809492369981448) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1712269) (lf 116553870016547) (lf 1712269) (lf 1712269)) (node (lf 1564851) (lf 819749696624312364) (lf 1564851) (lf 1564851)) (node (lf 1024093) (lf 1071941932995690510) (lf 1024093) (lf 1024093)) (node (lf 136905775456441) (lf 1153049057888632852) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 34636696838159) (lf 139646432993344) (lf 34636696838159) (lf 34636696838159)) (node (lf 125908377247941) (lf 963865984212058158) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892455) (lf 101166211096614) (lf 1892455) (lf 1892455)) (node (lf 3318163) (lf 127555698294888) (lf 3318163) (lf 3318163))) (node (node (lf 7181033515) (lf 109955994943518) (lf 7181033515) (lf 7181033515)) (node (lf 100344827939109294114947140) (lf 1144024264971190336) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1067481769849749676) (lf 1107993270875504708) (lf 1067481769849749676) (lf 1067481769849749676)) (node (lf 3359035) (lf 1153051260938453072) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1597573) (lf 3227975) (lf 1597573) (lf 1597573)) (node (lf 97318390243469) (lf 95663954444318) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436399631) (lf 1144050653250650176) (lf 5436399631) (lf 5436399631)) (node (lf 1144045712696983726) (lf 1130537660848177232) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 9597722763) (lf 3219847) (lf 9597722763) (lf 9597722763)) (node (lf 9002857885867424759972) (lf 100059853537320) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9076798001593970114710) (lf 1062934733338279944) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 69827109511255) (lf 1153049057083326472) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 5704687637) (lf 95663954444323) (lf 5704687637) (lf 5704687637)) (node (lf 8389107757) (lf 9150539918246993887276) (lf 8389107757) (lf 8389107757)) (node (lf 827459) (lf 1071941933398343700) (lf 827459) (lf 827459)) (node (lf 14020088513050675347516) (lf 101166882258980) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 29139809902597) (lf 963882476215304259) (lf 29139809902597) (lf 29139809902597)) (node (lf 57729259987013) (lf 7896107282434980642868) (lf 57729259987013) (lf 57729259987013)) (node (lf 15503777959) (lf 108863463579718) (lf 15503777959) (lf 15503777959)) (node (lf 3162391) (lf 140753327489132) (lf 3162391) (lf 3162391)))) (node (node (node (lf 2483200005) (lf 3424599) (lf 2483200005) (lf 2483200005)) (node (lf 11142328850567594852390) (lf 963870381587218462) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 6510223437) (lf 1144024264971386952) (lf 6510223437) (lf 6510223437)) (node (lf 7852679251) (lf 1108015261108060268) (lf 7852679251) (lf 7852679251))) (node (node (lf 112711552835717) (lf 116561319460899) (lf 112711552835717) (lf 112711552835717)) (node (lf 100617327796375) (lf 954875276826345512) (lf 100617327796375) (lf 100617327796375)) (node (lf 1007709) (lf 96767426265100) (lf 1007709) (lf 1007709)) (node (lf 140204444672183) (lf 1044931880103510030) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 10256777031044682629126) (lf 963870381587324982) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12819292335) (lf 7822239238048180518958) (lf 12819292335) (lf 12819292335)) (node (lf 1892515) (lf 1130533258909286422) (lf 1892515) (lf 1892515)) (node (lf 14093884496544902529086) (lf 140749837729828) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 56628003282983) (lf 1117009263874179139) (lf 56628003282983) (lf 56628003282983)) (node (lf 7047028745) (lf 900819985864589366) (lf 7047028745) (lf 7047028745)) (node (lf 1925227) (lf 17181925552) (lf 1925227) (lf 1925227)) (node (lf 3178789) (lf 1108015263054217324) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2617319431) (lf 3162467) (lf 2617319431) (lf 2617319431)) (node (lf 8781505959233624260750) (lf 1135017065582231582) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5704933397) (lf 1135023662652194900) (lf 5704933397) (lf 5704933397)) (node (lf 66528305913909) (lf 8781289765007005958152) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 11879440525) (lf 13087014942) (lf 11879440525) (lf 11879440525)) (node (lf 499755) (lf 7527055302971760164908) (lf 499755) (lf 499755)) (node (lf 2056395) (lf 738675560569667598) (lf 2056395) (lf 2056395)) (node (lf 9372058511608756486326) (lf 1153012774004375572) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1220745) (lf 6442975267) (lf 1220745) (lf 1220745)) (node (lf 1663171) (lf 9371846805035894243374) (lf 1663171) (lf 1663171)) (node (lf 7852564517) (lf 1130517866685792292) (lf 7852564517) (lf 7852564517)) (node (lf 141304291885304) (lf 936849888703545382) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 8486322024707295297670) (lf 138546787385379) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1663051) (lf 963870382258569270) (lf 1663051) (lf 1663051)) (node (lf 7315497005) (lf 17181925560) (lf 7315497005) (lf 7315497005)) (node (lf 3359023) (lf 1153049061109858372) (lf 3359023) (lf 3359023)))) (node (node (node (lf 7305658333200028598407) (lf 3359091) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 64324987412501) (lf 1144031961552699422) (lf 64324987412501) (lf 64324987412501)) (node (lf 1761367) (lf 1130484879457419272) (lf 1761367) (lf 1761367)) (node (lf 136905641205973) (lf 891813890416492552) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 14027202697) (lf 94568939257900) (lf 14027202697) (lf 14027202697)) (node (lf 1466539) (lf 963864884029161516) (lf 1466539) (lf 1466539)) (node (lf 138553297895628) (lf 698140415546802196) (lf 138553297895628) (lf 138553297895628)) (node (lf 141303956185273) (lf 828752501456273430) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1288081174635470870) (lf 954873077803057219) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 8412670170696942895236) (lf 1116988373153349678) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047274535) (lf 1130512369261789222) (lf 7047274535) (lf 7047274535)) (node (lf 3482023) (lf 135252279689334) (lf 3482023) (lf 3482023))) (node (node (lf 15772000427) (lf 94562295316510) (lf 15772000427) (lf 15772000427)) (node (lf 114912724082885) (lf 1117004865827602496) (lf 114912724082885) (lf 114912724082885)) (node (lf 1957999) (lf 1130517868967493702) (lf 1957999) (lf 1957999)) (node (lf 3350935) (lf 9076897092324469669996) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1335435) (lf 3391821) (lf 1335435) (lf 1335435)) (node (lf 130303739076749) (lf 98960341893150) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449665551) (lf 9150503904843137646664) (lf 7449665551) (lf 7449665551)) (node (lf 1144045712696983726) (lf 1062977065811017832) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 5167489035) (lf 3441021) (lf 5167489035) (lf 5167489035)) (node (lf 9002857885867424645268) (lf 109955995140136) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6510272585) (lf 1098963530357309448) (lf 6510272585) (lf 6510272585)) (node (lf 69826975260727) (lf 101166882062348) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 117110136283283) (lf 98960543318068) (lf 117110136283283) (lf 117110136283283)) (node (lf 16980091053) (lf 9298122878036193493036) (lf 16980091053) (lf 16980091053)) (node (lf 843811) (lf 1107970730417373204) (lf 843811) (lf 843811)) (node (lf 141304224719085) (lf 1044931881579905060) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 88255274414894044026257412) (lf 112163273048140) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 7047028807) (lf 918833286473154612) (lf 7047028807) (lf 7047028807)) (node (lf 8121032777) (lf 127555161251944) (lf 8121032777) (lf 8121032777)) (node (lf 3375389) (lf 891820490707484740) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11074084997) (lf 3342681) (lf 11074084997) (lf 11074084997)) (node (lf 97318524510375) (lf 1144014369366392862) (lf 97318524510375) (lf 97318524510375)) (node (lf 1728595) (lf 954875277631717452) (lf 1728595) (lf 1728595)) (node (lf 16577880275) (lf 140753327054956) (lf 16577880275) (lf 16577880275))) (node (node (lf 2080497675) (lf 4295254046) (lf 2080497675) (lf 2080497675)) (node (lf 7010591510958326464662) (lf 1135019264605519912) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827037) (lf 882790748511567884) (lf 1827037) (lf 1827037)) (node (lf 140204310421719) (lf 140749837549582) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 14429642899) (lf 107214598307894) (lf 14429642899) (lf 14429642899)) (node (lf 175926223028284) (lf 918829986595995694) (lf 175926223028284) (lf 175926223028284)) (node (lf 1990851) (lf 1130537656955863062) (lf 1990851) (lf 1990851)) (node (lf 141304358953199) (lf 8560226089090658467876) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 56628003266567) (lf 117654187327523) (lf 56628003266567) (lf 56628003266567)) (node (lf 128107132035271) (lf 100062001102902) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040943819) (lf 138001998348358) (lf 16040943819) (lf 16040943819)) (node (lf 3162407) (lf 140753461772398) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4764852231) (lf 3342691) (lf 4764852231) (lf 4764852231)) (node (lf 3691421747) (lf 112156629106718) (lf 3691421747) (lf 3691421747)) (node (lf 7852433429) (lf 9372081013107238862932) (lf 7852433429) (lf 7852433429)) (node (lf 112434676557187077582258228) (lf 828752500516749320) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 14026924169) (lf 139651063988254) (lf 14026924169) (lf 14026924169)) (node (lf 1007679) (lf 9371729710346070769708) (lf 1007679) (lf 1007679)) (node (lf 6510321749) (lf 101165472792590) (lf 6510321749) (lf 6510321749)) (node (lf 8121147497) (lf 882806691967041556) (lf 8121147497) (lf 8121147497))) (node (node (lf 101165137297544) (lf 136347495432227) (lf 101165137297544) (lf 101165137297544)) (node (lf 97926681115943860034904130) (lf 9150503890549486485550) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15638241477) (lf 1098968479434702884) (lf 15638241477) (lf 15638241477)) (node (lf 17249042680) (lf 1107986674543935526) (lf 17249042680) (lf 17249042680))) (node (node (lf 57727112224777) (lf 139646433230883) (lf 57727112224777) (lf 57727112224777)) (node (lf 15772246155) (lf 1135007169977778230) (lf 15772246155) (lf 15772246155)) (node (lf 139104127639725) (lf 1044942876092203076) (lf 139104127639725) (lf 139104127639725)) (node (lf 3522863) (lf 8560226107782356140102) (lf 3522863) (lf 3522863)))) (node (node (node (lf 9740205152082650513412) (lf 3228021) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 11363716799950764785684) (lf 1135043453861691422) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 5839052823) (lf 96767426232328) (lf 5839052823) (lf 5839052823)) (node (lf 139104664461493) (lf 1098979473275912200) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1543675923) (lf 954857684640038947) (lf 1543675923) (lf 1543675923)) (node (lf 2056363) (lf 1144008871808335916) (lf 2056363) (lf 2056363)) (node (lf 8523620447) (lf 96767426330644) (lf 8523620447) (lf 8523620447)) (node (lf 1121531563521933496) (lf 1107982275423682582) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 303139) (lf 963880284506996808) (lf 303139) (lf 303139)) (node (lf 6912794631) (lf 819754092523339828) (lf 6912794631) (lf 6912794631)) (node (lf 7986798663) (lf 1062940781927301158) (lf 7986798663) (lf 7986798663)) (node (lf 3211529) (lf 1044943977013116998) (lf 3211529) (lf 3211529))) (node (node (lf 24741897609229) (lf 963864884028997662) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724033677) (lf 116554675683392) (lf 114912724033677) (lf 114912724033677)) (node (lf 8523735143) (lf 1130533262130511942) (lf 8523735143) (lf 8523735143)) (lf 3473729))))) (node (node (node (node (node (lf 548871) (lf 3195205) (lf 548871) (lf 548871)) (node (lf 11068532865973856059428) (lf 810743593928343582) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 8117504253868195217548) (lf 1117010363385823296) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 909359) (lf 140750777180230) (lf 909359) (lf 909359))) (node (node (lf 1122437) (lf 3252619) (lf 1122437) (lf 1122437)) (node (lf 134702859493557) (lf 95661806960680) (lf 134702859493557) (lf 134702859493557)) (node (lf 135804653068487) (lf 1130511267736879112) (lf 135804653068487) (lf 135804653068487)) (node (lf 9298276040563618382004) (lf 8560172030501967134728) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 14161436819) (lf 94564442988588) (lf 14161436819) (lf 14161436819)) (node (lf 4362575917) (lf 9371846803936382615596) (lf 4362575917) (lf 4362575917)) (node (lf 1040479) (lf 1130511268542185492) (lf 1040479) (lf 1040479)) (node (lf 1007731) (lf 7674728322658879438870) (lf 1007731) (lf 1007731))) (node (node (lf 1368227) (lf 1117002671837872200) (lf 1368227) (lf 1368227)) (node (lf 1035945575462789314) (lf 963869282075672628) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15638257863) (lf 1130537658029604902) (lf 15638257863) (lf 15638257863)) (node (lf 3195149) (lf 1071971072335528016) (lf 3195149) (lf 3195149)))) (node (node (node (lf 872488965) (lf 3408207) (lf 872488965) (lf 872488965)) (node (lf 8707709974640019669132) (lf 1116991671687872542) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1712209) (lf 9371900862525073948744) (lf 1712209) (lf 1712209)) (node (lf 1657385143260479568) (lf 1130537662458789992) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 9887797121270128132100) (lf 3383707) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 11437512784544503578662) (lf 918844280247222312) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 8120967241) (lf 140746616168456) (lf 8120967241) (lf 8120967241)) (node (lf 113039213253971785714155574) (lf 6051207674188580175886) (lf 113039213253971785714155574) (lf 113039213253971785714155574))) (node (node (lf 954862087049461892) (lf 107214464090164) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 8523358271) (lf 9298276000423524368428) (lf 8523358271) (lf 8523358271)) (node (lf 1925349) (lf 138000521674774) (lf 1925349) (lf 1925349)) (node (lf 9445872513900345131228) (lf 140749300858916) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1026919682631049378) (lf 1144026468625399884) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 44535120437257) (lf 9298113875234985246772) (lf 44535120437257) (lf 44535120437257)) (node (lf 136904835899593) (lf 138004682637422) (lf 136904835899593) (lf 136904835899593)) (node (lf 3522845) (lf 1098987173078532166) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11074183301) (lf 3318163) (lf 11074183301) (lf 11074183301)) (node (lf 131403519221903) (lf 6442975262) (lf 131403519221903) (lf 131403519221903)) (node (lf 16309199059) (lf 1135019264605683788) (lf 16309199059) (lf 16309199059)) (node (lf 68727597867123) (lf 1130538762373087342) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 3154370575) (lf 112163272884254) (lf 3154370575) (lf 3154370575)) (node (lf 9076653868811560468630) (lf 117654187327528) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827027) (lf 1130533258238197772) (lf 1827027) (lf 1827027)) (node (lf 140204310192311) (lf 792723704303091732) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 963870385950048390) (lf 112163272884288) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1597507) (lf 1135002771931004974) (lf 1597507) (lf 1597507)) (node (lf 7852597349) (lf 747687708499165220) (lf 7852597349) (lf 7852597349)) (node (lf 140204310388927) (lf 1153035864822644772) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 100617059360903) (lf 1117010368419266646) (lf 100617059360903) (lf 100617059360903)) (node (lf 128107132035209) (lf 900819987475267638) (lf 128107132035209) (lf 128107132035209)) (node (lf 7315742765) (lf 129754721378412) (lf 7315742765) (lf 7315742765)) (node (lf 3408169) (lf 8781541999571487998020) (lf 3408169) (lf 3408169)))) (node (node (node (lf 13355786375) (lf 3244397) (lf 13355786375) (lf 13355786375)) (node (lf 16308936883) (lf 116554675683358) (lf 16308936883) (lf 16308936883)) (node (lf 134704470204565) (lf 1135043453861691488) (lf 134704470204565) (lf 134704470204565)) (node (lf 136905641320629) (lf 1153012773199069192) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 11879424137) (lf 112155286634531) (lf 11879424137) (lf 11879424137)) (node (lf 1548459) (lf 819749694476828716) (lf 1548459) (lf 1548459)) (node (lf 761941) (lf 1130531059349127182) (lf 761941) (lf 761941)) (node (lf 136905775554745) (lf 1107986673335975956) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 156136825323532) (lf 138546787147840) (lf 156136825323532) (lf 156136825323532)) (node (lf 112713432342661) (lf 9150539919346505515054) (lf 112713432342661) (lf 112713432342661)) (node (lf 16443547845) (lf 96768164585510) (lf 16443547845) (lf 16443547845)) (node (lf 3260675) (lf 107764488994884) (lf 3260675) (lf 3260675))) (node (node (lf 3020251147) (lf 1144050653250650179) (lf 3020251147) (lf 3020251147)) (node (lf 44535388872717) (lf 109957605818432) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104127393965) (lf 1130534361507938372) (lf 139104127393965) (lf 139104127393965)) (node (lf 3359031) (lf 1153049061915164752) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1138821) (lf 3342661) (lf 1138821) (lf 1138821)) (node (lf 97318390292645) (lf 918829986595848222) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707854109071898083468) (lf 138546787385408) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 140203773485231) (lf 1062963871671484496) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1006739467) (lf 3424633) (lf 1006739467) (lf 1006739467)) (node (lf 134702859460757) (lf 918833285130780712) (lf 134702859460757) (lf 134702859460757)) (node (lf 1108007568553951382) (lf 1130517864806744072) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2023543) (lf 8560226073697495678984) (lf 2023543) (lf 2023543))) (node (node (lf 5704425491) (lf 95662008434734) (lf 5704425491) (lf 5704425491)) (node (lf 499765) (lf 9371864818334892130348) (lf 499765) (lf 499765)) (node (lf 1585320401457348688) (lf 1130531059751780372) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 2056435) (lf 828753601907441700) (lf 2056435) (lf 2056435))) (node (node (lf 29140078370853) (lf 1144024269602144328) (lf 29140078370853) (lf 29140078370853)) (node (lf 1035945575395639430) (lf 1144013269854847028) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040911015) (lf 16845832368) (lf 16040911015) (lf 16040911015)) (node (lf 3178773) (lf 140753059053672) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1409392645) (lf 3293523) (lf 1409392645) (lf 1409392645)) (node (lf 34637770711055) (lf 900819985864507422) (lf 34637770711055) (lf 34637770711055)) (node (lf 663625) (lf 9371909869724328706120) (lf 663625) (lf 663625)) (node (lf 202317388120144) (lf 1071986464089030764) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 11610988677) (lf 3506559) (lf 11610988677) (lf 11610988677)) (node (lf 101717107859607) (lf 1117002666804314152) (lf 101717107859607) (lf 101717107859607)) (node (lf 1549304248956272712) (lf 1130484879725854732) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 136905775538359) (lf 9076536752677232869390) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 30238650327047) (lf 100060054945846) (lf 30238650327047) (lf 30238650327047)) (node (lf 4228243487) (lf 819750793988456494) (lf 4228243487) (lf 4228243487)) (node (lf 1925351) (lf 1044920335768289302) (lf 1925351) (lf 1925351)) (node (lf 9335178535360133824700) (lf 1071957877390688292) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1368103) (lf 116554675683363) (lf 1368103) (lf 1368103)) (node (lf 7047094345) (lf 1135006070466150452) (lf 7047094345) (lf 7047094345)) (node (lf 1117020816129425608) (lf 135251742384246) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3473695) (lf 140751448506448) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1105927) (lf 3490145) (lf 1105927) (lf 1105927)) (node (lf 8781442908838841073806) (lf 918844280247222302) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8929188018558074372242) (lf 9298122900026426048596) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 68727597867093) (lf 140754334679156) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 95667109314694) (lf 6442737694) (lf 95667109314694) (lf 95667109314694)) (node (lf 16711622837) (lf 139646433230888) (lf 16711622837) (lf 16711622837)) (node (lf 1728715) (lf 1107970729880502284) (lf 1728715) (lf 1728715)) (node (lf 9372063017957968232630) (lf 7231871355800711905300) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 1237129) (lf 117653516058659) (lf 1237129) (lf 1237129)) (node (lf 680003) (lf 900815589428756526) (lf 680003) (lf 680003)) (node (lf 7315693637) (lf 891802896575283236) (lf 7315693637) (lf 7315693637)) (node (lf 9445881521099197104318) (lf 1044931881714122790) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1035927981531652258) (lf 136347495694371) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1044945627757707400) (lf 918834385984782390) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7315693613) (lf 138005085356148) (lf 7315693613) (lf 7315693613)) (node (lf 3391789) (lf 8781587035567761784900) (lf 3391789) (lf 3391789)))) (node (node (node (lf 11208417415) (lf 3457393) (lf 11208417415) (lf 11208417415)) (node (lf 1482805) (lf 117654187327518) (lf 1482805) (lf 1482805)) (node (lf 1098995421161226388) (lf 698134917183275016) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 139104933028069) (lf 1044931879700856840) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14027202701) (lf 116561319460904) (lf 14027202701) (lf 14027202701)) (node (lf 1564843) (lf 900814488306450476) (lf 1564843) (lf 1564843)) (node (lf 14832804045) (lf 1130534357884059662) (lf 14832804045) (lf 14832804045)) (node (lf 141303956283625) (lf 9076861015148939018260) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 52228882882575) (lf 139651063988288) (lf 52228882882575) (lf 52228882882575)) (node (lf 117111747289221) (lf 9150548926545760272430) (lf 117111747289221) (lf 117111747289221)) (node (lf 7449944167) (lf 138001058676774) (lf 7449944167) (lf 7449944167)) (node (lf 3326211) (lf 129754721550444) (lf 3326211) (lf 3326211))) (node (node (lf 90068884478223274941366282) (lf 6442778654) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 100344237589254090412032012) (lf 954875276826345536) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1135037413930401964) (lf 1130538759554515012) (lf 1135037413930401964) (lf 1135037413930401964)) (node (lf 3391803) (lf 1153055658985029712) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1335431) (lf 3260743) (lf 1335431) (lf 1335431)) (node (lf 130304007577765) (lf 1116988373152940062) (lf 130304007577765) (lf 130304007577765)) (node (lf 7449747471) (lf 1144052852273938496) (lf 7449747471) (lf 7449747471)) (node (lf 131407344877742) (lf 1130538760359821392) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 7453250302387237781643) (lf 3375485) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 9002857885867424759956) (lf 918834384642424872) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6510272597) (lf 1130533257969762312) (lf 6510272597) (lf 6510272597)) (node (lf 69827109511223) (lf 9076861008551869251592) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 10182981059645083369476) (lf 95668451147822) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1024061) (lf 9298113870836938735660) (lf 1024061) (lf 1024061)) (node (lf 827427) (lf 1130534358286712852) (lf 827427) (lf 827427)) (node (lf 14020088513050675216444) (lf 882802294994272292) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 55528894341157) (lf 112156629106723) (lf 55528894341157) (lf 55528894341157)) (node (lf 40136939708425) (lf 900818887963639860) (lf 40136939708425) (lf 40136939708425)) (node (lf 1908841) (lf 138001998282822) (lf 1908841) (lf 1908841)) (node (lf 3211543) (lf 140753461706862) (lf 3211543) (lf 3211543)))) (node (node (node (lf 4630683653) (lf 3178841) (lf 4630683653) (lf 4630683653)) (node (lf 11142328842320922066958) (lf 100062001020958) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 6510223433) (lf 9298276015816687157320) (lf 6510223433) (lf 6510223433)) (node (lf 111830139851395719213236274) (lf 1108015258960576620) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 918828891447050372) (lf 10939072542) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 135801968418983) (lf 963882476215304232) (lf 135801968418983) (lf 135801968418983)) (node (lf 778315) (lf 138000521592844) (lf 778315) (lf 778315)) (node (lf 136905775440087) (lf 140749300678670) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 10256777044238822162438) (lf 963877534855512118) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 17114325175) (lf 819750796135940142) (lf 17114325175) (lf 17114325175)) (node (lf 1990891) (lf 1071941933532561430) (lf 1990891) (lf 1990891)) (node (lf 14093884496544902398014) (lf 7674728330355460833316) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 56628540153895) (lf 1117009268907638868) (lf 56628540153895) (lf 56628540153895)) (node (lf 114912455614661) (lf 918834384642506806) (lf 114912455614661) (lf 114912455614661)) (node (lf 7449976939) (lf 107764488822852) (lf 7449976939) (lf 7449976939)) (node (lf 3195173) (lf 140753327554668) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4764803079) (lf 3195235) (lf 4764803079) (lf 4764803079)) (node (lf 11879702701) (lf 1144024264971190302) (lf 11879702701) (lf 11879702701)) (node (lf 64327135158293) (lf 1144030862041153620) (lf 64327135158293) (lf 64327135158293)) (node (lf 68727329300533) (lf 828743704423596040) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 14026924173) (lf 136352529055774) (lf 14026924173) (lf 14026924173)) (node (lf 1007677) (lf 7822203208151649861676) (lf 1007677) (lf 1007677)) (node (lf 1663131) (lf 747682759824424974) (lf 1663131) (lf 1663131)) (node (lf 2039929) (lf 101166882127892) (lf 2039929) (lf 2039929))) (node (node (lf 1515669) (lf 10939531328) (lf 1515669) (lf 1515669)) (node (lf 1728707) (lf 7822338317239982850094) (lf 1728707) (lf 1728707)) (node (lf 6778560549) (lf 1044925283906158628) (lf 6778560549) (lf 6778560549)) (node (lf 141304291885304) (lf 1044936279760633894) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 22542605918217) (lf 138549404860512) (lf 22542605918217) (lf 22542605918217)) (node (lf 630859) (lf 9150548930943806783542) (lf 630859) (lf 630859)) (node (lf 68726792233005) (lf 1130512371275055172) (lf 68726792233005) (lf 68726792233005)) (node (lf 3408175) (lf 9076861041537218084932) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1122313) (lf 3391859) (lf 1122313) (lf 1122313)) (node (lf 64324987297813) (lf 136347495694366) (lf 64324987297813) (lf 64324987297813)) (node (lf 5839151175) (lf 698140414741495816) (lf 5839151175) (lf 5839151175)) (node (lf 136905641205941) (lf 936849886690279432) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1712305) (lf 900814488306475052) (lf 1712305) (lf 1712305)) (node (lf 1466523) (lf 94564442964012) (lf 1466523) (lf 1466523)) (node (lf 1826911) (lf 1130485979774369812) (lf 1826911) (lf 1826911)) (node (lf 1153058410315284712) (lf 7674584207470803320854) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1288081174635470862) (lf 954873085252239432) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 8412670172895966150788) (lf 1135002771931267118) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7986864231) (lf 1130517866820010022) (lf 7986864231) (lf 7986864231)) (node (lf 3514795) (lf 17181376688) (lf 3514795) (lf 3514795))) (node (node (lf 11745452171) (lf 900814488306286622) (lf 11745452171) (lf 11745452171)) (node (lf 130305886871749) (lf 1135019264605519936) (lf 130305886871749) (lf 130305886871749)) (node (lf 8523735147) (lf 1044943975603830854) (lf 8523735147) (lf 8523735147)) (node (lf 3375425) (lf 1153055660864077932) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1597579) (lf 3457357) (lf 1597579) (lf 1597579)) (node (lf 6936768500368374268044) (lf 918833285130780702) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12322920488879407054918) (lf 7896161336625625464904) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 7449976937) (lf 1130533264412213352) (lf 7449976937) (lf 7449976937))) (node (node (lf 42334217674763) (lf 3473789) (lf 42334217674763) (lf 42334217674763)) (node (lf 1499191) (lf 116553870213160) (lf 1499191) (lf 1499191)) (node (lf 8120967255) (lf 1130537656016338952) (lf 8120967255) (lf 8120967255)) (node (lf 69826975031351) (lf 140749837533196) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 12147925125) (lf 954862087988478004) (lf 12147925125) (lf 12147925125)) (node (lf 1564735) (lf 9371909854331165917228) (lf 1564735) (lf 1564735)) (node (lf 942187) (lf 140754333892628) (lf 942187) (lf 942187)) (node (lf 141304224719037) (lf 1062946280089419812) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 99517413499013) (lf 1117004865827602499) (lf 99517413499013) (lf 99517413499013)) (node (lf 4899528713) (lf 9150503893848021368884) (lf 4899528713) (lf 4899528713)) (node (lf 8121032745) (lf 138004279984232) (lf 8121032745) (lf 8121032745)) (node (lf 3391773) (lf 1098986073566904388) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13221568645) (lf 3359067) (lf 13221568645) (lf 13221568645)) (node (lf 105015240155303) (lf 109955995140126) (lf 105015240155303) (lf 105015240155303)) (node (lf 5839167571) (lf 9298113888429124780108) (lf 5839167571) (lf 5839167571)) (node (lf 16577880243) (lf 140754334613612) (lf 16577880243) (lf 16577880243))) (node (node (lf 3154239499) (lf 10939269150) (lf 3154239499) (lf 3154239499)) (node (lf 9076653869361651925158) (lf 1144026463994478632) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810643) (lf 1130517865075179532) (lf 1810643) (lf 1810643)) (node (lf 140204310421687) (lf 7305793436785970806798) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 12282159239) (lf 1135014320695902262) (lf 12282159239) (lf 12282159239)) (node (lf 175926223028284) (lf 954858784151830574) (lf 175926223028284) (lf 175926223028284)) (node (lf 1990819) (lf 1107970730551590934) (lf 1990819) (lf 1990819)) (node (lf 141304358953183) (lf 8707800041680603316260) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 88858040197222780681601030) (lf 117658683703382) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 128106595147913) (lf 1116992771199598646) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040943787) (lf 114361558589520) (lf 16040943787) (lf 16040943787)) (node (lf 3211559) (lf 1108019661100728436) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2617434119) (lf 3178857) (lf 2617434119) (lf 2617434119)) (node (lf 7717953587) (lf 1117004865827602462) (lf 7717953587) (lf 7717953587)) (node (lf 64327135043605) (lf 1117010363385905238) (lf 64327135043605) (lf 64327135043605)) (node (lf 112434528969722038816768052) (lf 7674584199774221926408) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1450127) (lf 94568939094056) (lf 1450127) (lf 1450127)) (node (lf 417835) (lf 810742495222071340) (lf 417835) (lf 417835)) (node (lf 6510321741) (lf 882790748645785614) (lf 6510321741) (lf 6510321741)) (node (lf 8121131113) (lf 891813891221798932) (lf 8121131113) (lf 8121131113))) (node (node (lf 1269907) (lf 136350381572160) (lf 1269907) (lf 1269907)) (node (lf 97926090784102505085681668) (lf 9298077843139431333934) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15638241445) (lf 1107975678689460260) (lf 15638241445) (lf 15638241445)) (node (lf 3162371) (lf 140749837746214) (lf 3162371) (lf 3162371))) (node (node (lf 1333122667058085924) (lf 139648916504672) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 1053954476615417994) (lf 1144014369366736950) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 130307900154029) (lf 1130531062973005892) (lf 130307900154029) (lf 130307900154029)) (node (lf 3375413) (lf 8707800060372300988486) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1188989886728839174) (lf 3277173) (lf 1188989886728839174) (lf 1188989886728839174)) (node (lf 11363716799950764670996) (lf 1144050653250650142) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 7986667543) (lf 138000521560072) (lf 7986667543) (lf 7986667543)) (node (lf 139104664330421) (lf 1107986672530669576) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 5570207763) (lf 954857684640227372) (lf 5570207763) (lf 5570207763)) (node (lf 2056347) (lf 7822320301741961707564) (lf 2056347) (lf 2056347)) (node (lf 6510338079) (lf 138000521658388) (lf 6510338079) (lf 6510338079)) (node (lf 1153058410315186360) (lf 140749300744214) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 319523) (lf 109957605818403) (lf 319523) (lf 319523)) (node (lf 56630687883271) (lf 819754094670823476) (lf 56630687883271) (lf 56630687883271)) (node (lf 7986798631) (lf 1130533259983028262) (lf 7986798631) (lf 7986798631)) (node (lf 3260681) (lf 1107994371796418630) (lf 3260681) (lf 3260681))) (node (node (lf 59926403964941) (lf 94564442800158) (lf 59926403964941) (lf 59926403964941)) (node (lf 130306155323533) (lf 1117009263874179136) (lf 130306155323533) (lf 130306155323533)) (node (lf 909415) (lf 1071965573368102982) (lf 909415) (lf 909415)) (lf 3506497))))))
set_option maxRecDepth 524288 in
private def p33519 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x43128b6c4750da12b261668ac8a2d70d2c2be847b070145a612190bca2cf01240ae516582ae3caa8afc1db0aea1b5c03e8f470f02211c3e1861f22be3d028b1d07f1025458642387c2a2bf05fc0e1914b03820a7c7a2822b22b7162c39e915b223d45762a285a2a2b714dc30e5159a1fa217a8abc41d1e8145562f585370d05440e1a4855308b20d8a249c3530776440a248c491098e124a84cc0732131454e222848ea2a318e42b38540a29f116c1b147bd86a21ef28a6c053026e000c03e514b8546221a8a4c6df1e560a347a151478056009c74d51458afa120c1c05143a252015c8a0c86300fa0b16423878085870b0c17682c4a27f156c37985aea27b0164047800a910f05fc89d478d910e1e3289dc57500be070a89cc6390dce1b421c3c353070d1f063e0913790d21e6214ec06d07150a6614e82e5053144d68068174905301cc4145133878244c62ae85a895cb0c2c182830715c944be26184bd066e1d32346c6b521811a1e0c28043034917ce34685290d0d17be2f985270bdd44b644f87d190e21f42895c6510caa3002894c5730b45449e0f28238835b15ac0d6489988c613623ebc2391132226c3eb51258c721a12891c6390ace1a127c3c33505793e162b184030be51b4e3fa8864833305f4018820303311b3e36785310da53e0e7c28f870c3e3e0a3f9c8b105c2200c3f95121855222ac3f5c8910fd5447e2c5873d0d99447636686cb0576123288dc4470c8521ee409889510f5433e8678f6ca23306240f98022a22f1b6c64e4745802e1502122c2450e8a185288ac34b00c60e0243fc86910fd444e1318300a2230ba417d821ea21f061c2c78540a21b186c3bd510b912a1df2884c61b10bd441e03d91059022224c3bd501f8e06407a881c03f06e918f62a0870f0c7a1362880c5830b5543fe0be90770339223e191833c8ee71dcc447436186920d8287ec893102143ee26284d7080d43e60be81988e2b1c0c38a50f78e060c4438a43a5869215241d28360a1eb15241d485a2a1e719fc39550f189de0d9420350ef8e1a1434363874ca1db0cbc063817690770c8c41d50eb8cf619a42a050e9862a175c38c50e78a1e43961a090e3909e21443ff50e18e1613c4338872ea1bf13a42e8901e906b20d43d650dd88ba05a2396c4f30e59436e385872b0e5a18e42b08540a1b3061401e8569051606aa3b2c00b0eca1d8a868c07121a1435e38686ab0e9a131c32150d58a1e1ce4869d00b109142a60038001215143461a984890b220e3a867c6dd1ee9433619c8750a197157c2d650c9a0f21dfa863c54b033143160c382af03a5430e16686fea1830cdc3a550bf8de21d6a85ec1870b12074285dc6a50a26168a85cc55b0b5542de1358300a16b13bc20550b38cf21bf2858c263057d20ee18583408ed31da441d84aca15f0c1c80247518e1a1d42677c351030a012c0114881888a13623b6c76d110133b66778ced09b142b62b5804b06e51ede44a87b6a15711d425647bb877a1dc62c390a4847f1dc43dd409782c2025a11ec23f047a0c02854c4ad20e20d8a83cc86910751ea683c87a8a14f0d4c1c450a586a60e2a851c58d0b2a093284cc3532131425684a87a8a14317d4128509f884242763ba87aea137209444b50998b2a0e2a84bc59303a542564538848a127046c0908022a12313bc235508f86a60e3a846d07b0a1d422e1a98595071d07560c3859503a942262fa862aa10f1d4c6075085888a11c23c4c8870f1120964538824a107202c3c9c8690f25219e44388668fcb18e434147798ef21f92840c70b0e5941fe44a8806905316540e947758eea20a23e7c89b0f9d41f6424850ea0f7406c4255079914e225a41ac773106941de40688470f7141d62e1862ea0e712b4838c807112a20e2837c7e311221e82803c523200e20123a5c70d0e9541b6403889510c141ae32883110e2d41a62cf818f1e39419e2dc85ea914b229431550658fc6224444e50638b16184a830c1f1049916ce2c285a88b6316c429285b2a0bf14c429b8612a0bb14942938612a0b71ddc45050598132170c82250578b161b32452c8a5114e21aa82ac12506de11ca829d0310ba6227c315886f8eea21ba818c313206141468058896a09f406c81f504d8e0a141c3018732a07f0c3c81f504b858e412617a8254a08f06240c58300a08b07c411250058e0a180c80250438e160c742f3872ea083167c31650258e06409281fc70309da194438b503d8642409a3e5c7f90f3f226c3cf4761a0520cf20f7c7610f9607ba81dc7f90fc3226c3f0503986aa0d5c26c5037850240b280ed01d0c5d40d6085864508d940ce038838aa06313b42e98718a05f098c816c1f106320c02815c4ed02d140a680d87f8a04f0974154502589da1c5a3dec56706e9186e44987bc8c331864297861aa0471fdc19e48018ef220023eec7790fb921563b088550a451f6643887d88fab229c3ea5021888a11b280fc62b0e324076436901b91362262808c705202140661928341202f05dc80ac7f72027229c3d450118a12180c1998739201f05dc806c8af0f6321443d8500b914e2292804c3190441401e4498854a00b0c9c283873920070d043d2c8a5114e1fda3bbc7770f490d16218834389f6143a169c34505a60d0a800c4e3061205a27ffc4ff064a05d27fec6070c593fee2e082fb09b1) (ReplayFast.packedGroup 6 0x14a479591a31e5614a415991e11cbe0e2c5648f3b0b2201c489c90c51e863c442a3857500aa168c28b91d0959300a41c58057228647442a391d71e86450478845299dee3cac5648f1123c2397c02991df0a51478e3e5833aa3bf0e2c2ba87830f021fd442388650f86168c8a585471e8a477c7a14ac99e560e2c2cb8ac91e760f4423e8aaaa3c33cac72f838b0dae1b7436f8f451e863d1c31c91411e2205fc2ba805523c23bdc159911f1e82053476591d10f02211c3e18607038147861c586dd1e8a1b7c7a191411e22015436b91df23a201f4765802d230a3cda8efc38b22823c442ba87830f021fd4423881b0f86221c14f91390b223cec8e7c34b239d45062c982b122713e16016914121e9226610c8f8488cb119444c51d782fe0e2c2b987830f021fd442388650f8645740e08f3f0456475a8eec45f06c70d241b151db82fe070a8ecc31b0601475e3038f410b16460a8eac73d0d9545362b0917ea1770e2c1da8187105246bc14f90bb1dee1fd43c1879b229942ee446886507160a7c1588f450ae21b7485d479580a647443ca91a8a3a7151c36f9128a35f061c8d74ac98716061c41482b11e8a1b7423f8ac8a3a300a403e51cf88fa0e028ddc0552376061c78851c7830e0ac441451bb80aa014c7888ef7235f0abc41451858c7245b62b3916ca067164c8c24f3d8b721cf430946d380e6422a28bc6d30f050e2e8d7851707223cf42c3835320663cac79e838b0de63d0c3768f450c6646ec2bf86d700be11fc15186a5111a1fd43cd91a91d96471c0ac8e5ea38f3cf48d785870a2e0e441d58f370aba16b21c5cf3d235e161c1a985170722471c1c58e5ea06740cc77b51cd86a601c4244838ca3773cf48d7858706a6145c1c891bb1e21472e277846c8717019c1c5437588ce0dd28e3c5171e7a471c2ae83ab1e6d471e8d78f3d0b0e145c1c885a8a37701cc1c550d589fa43528d7cf3b0a2e0e7c8dd518f8aa6117c32f478b91261e2a8c4c01b019d1fb645387ed05c11e563cc88690efd145e79e8517009e1e54039807100ce3c4477b8e5f1e56463c36b86ed0de63d147a182a30afe11fc31986a51112223443487f50efe1e6c8c4518f80ce397c0388ef70b0e463c2d547959e56056c3ca51a181fa116c01b8116a2f7117425647959e7a1e5428b488b8c721b2a3cacf3b0f2a3c442c08e5f1e5645ec36b86ed0de63d147a1919f08f618cc40c884711161a9415191aea2f73cac0a887951e223cac0278ef71e7616041a5847d0702205c434879902ae3b2c07e813705463d142c291a08f2b3cac0378ef71cbe3cec8e386d70dda1bcc7a28f4308fa467c4088893106e12b422e917a826b00a407e813500f114762ac8080826b1dec44987950f061fd440d877d112a1d8c1a58381026a147405e800aa39314dc30b51c78b1246828c7c55d0ab63cdc8c78f42a38b1c747a351c386a6161c1df838aa383061c41444738d760b0a237c46f097e11ca8dfc0fd08b604dc256879b0fea20f28dec6bb0921145e28b91bba36e397a40ac35106e91e363c68814a373149c30b51b781e23c6a8dac2f5049544c61e29130a36700dc22d80fd06c604dc40291b191261e528bcc351008a45e28d7c1511ded46b6403845b112a20e425851ab8b6e401a8d4c0fd026d469e12090bca34b14cc29a8022a2c3458440c51a18b5616c42ae83caa33b015403e519b900e22543be807ca3230d4c2ac8045077245e620183728a53055c03e80291d95145e79e852922f2150c8ce91a123223c4478d8f2b1e763d1402a85430a2e14442d585831e8245ac40c8811108e224c3e1877b23363d1402a82a31dee01e401491a3829a3b2a8d0c543232946462c491908d571aac2a0519f80ae45aa15cc63b06010ade15b82b9060114a62948f3ca32f0ee42d64529a2f214a28c7c053231d14a62948559232e46762c385aaa32f14a48cb8f450ab201dc79d80570afa461c29985890b063c447a08f2b1e3616c41e5916b1032204442388930f861dec8ce82d100f2009401491471d96100c0918376a33b05fc14f919b838a08c48ccc0df1d55215e44a88570a45465e2ac91958b0a16aa8c6c18703a514a68bc8528901b00b422c91030cb61db63b6880c910b224c44245298a52161c8c98f37005a465478880550b56156c8c68f42a32b14a42c39190a327161c1dc9130a323061c0e88f1b04823aac02891730aba156c79b8f43231f00b48c6d10323171a8c03c4529a2f23cec79f8f2b231a3c4429485310a4a160c2c28f410b6e3d142c0817f00ae0d2c8b588131022225444988570ef6148c03c8633005a00a47a18f371d9645b6233828d0d1114a602b9191231a3c442c0918b00ae463c1a587830fea206c294916d0701462e14f805723163bdc15991919e8a45ac40888930ef6463e03c802d1e6e15742d5518b80ae0d2c23e918b070114a629485aaa31b015c1a581870b1243140e98ef7053e0ac47a291450906462e4088817112621a43bd8799231301e40018136a2f345e479551878ab216aa040c5b90bd901fe03f80010101461615881d2a30716e430b51818b06185a8bfc6390e3a1a0a8bec14d1ded45ee0ab8ecaa2f31bd47a3510b8f3e1eaa353c1f906011a8e88588068a331a9c28c86a2a2ef00b4881517584823d0420e8eaaa2e716242d5517182fe16040e1516f8b12)) (q (ReplayFast.packedGroup 6 0xf842f4514d88fa053c77951498c463c828a3c263052545162c981d0a28709ac2a8514183f2150289ec67908d144ee82e9100a273160c8c3512388b612b288ec45b06bd446e2ad858522131b942d550f3a2d611ec40b9079095d43be8d68818a1db04b43af47818c721b8c3c0411d823a0422812c033204943a62a98362a1bf11fc79250dd8b0a1bb42d750c5a18a0952863c5850dca222a862c2f5057942fe27790bb88d6133c20350ad80ca3d1a84bc08f0ec91ef623387bca0d7019c8535055985604cc5e4505380ce3d02825c3db012d35466a78d5109b1410e19a904a9deb3bd41518f32a0670f9c1b050318ab216b2817d1611e7540961f383a49ff7158c1b94f85a0be1e027a3c2431e8b163c0e84f438f26002a1c6c59507193d062c3838c9593138c86e48a78b264472406c3ab1019226e1d09142912b1c0c86f48938e06414a448c7111ff522261a88ac890ef0e748e948758b0616b2438c35122a121a61a5914490bb05f4863485b8e0643a242cc70b21e5214627790548e371c0c38d419d82fa06720cdc17d03350d761a4835c86bf0d241af41c582fe07120dfc17f037d0e061a58380838305fc0e047358e0a1cd239dc7050e751cde38287368e671c14399484f8e0640c2423c70320d51c5e38187168e331c0c38c47398e0a1ce240cc3a91031200e371914c8f67200c3d947a790061e9a417c851105d20ae428884e9043214441547f590a220823b7c7f50edd1e0e3fa87828fdf211c3f7476b908e1daa40fc871103d1f2643887c88fc722443f148439136210a3f8c89b0fe11d9e44d8766903b226c40e4637914e18da418c8a710611f9e45387e6908b21a44444787912a1e1a3afc8930ebd18de43a8636908721dc31b452390ba148a420c85b0a4520fe42c85228977211425d4831907e12ea417c84309751fc642084ba888720c422147ef905e110a170c7f105c11d9e3f782e080171d9c005475f8ebe002a3b5c76b00151dbe3b7800a9e7f1c742b091549e77018c8b84f37873e467a14ec353053906b60c281ac8aa31c3c88d41998aa20662396c70b0e593cae28490ec9e3701bc8624f118b12432a084c15f0211190e38786428e931c343a4474d8e1a1d323a7c70d0e9d07460c381d0839f061c0e743df86aa0f7a0d5c1850355069e0c281a6835306140d441cd830e07321bbc35106ed170638885c08e571c2c39547298e161ca2393c70b0e4d0e361a9838c84db062c136444f86ae113a0d2c18503491cbe385872e9def0c5c812437386a20dca1b8c35106e10aee03782ba9d9716448e64eab80de45ba74dc06b234d397e19b90ee83ab01cc0ea4d5586a242b26a9c4f320852b261fe8372871711142454135a36e04d21bac3a90715070e2ba817f06ea070a114c065030e09040e8422384460b9c114489987764292446d10320e212c23e0c05f02fe46a43e0913a90230ea440848658b2242921c4c35308ea0e22414c0672149206601b8810900f163485247c58ae20dd48a5479b8ac645e23ccc335205d1e5603284888f231fd43e247818b164752294c50d21990e2e01b90f520da20421bad1090b450aee0c382bb212d04d672f8f2b026a015c8dd8f3a850f0f4c85241358a520dd472f838b1e56076c788813500e612247a286dd235e3bdc23f83b51e36061c2ca857110520a7c6a98d5503a646a48df879b1e6e1fd441e888d22f612b43528f4308a218c42b382870d161c7c7a341359e56054409a4763830e0ac42c981ce826b3bdc09a8529a2ca3b2a0e9c18703a60744155823c826b0e2c72f8f3b06ea076c78881871e563c6c294806b1d5604d47a282b10b26073c1219156826b0e2c72f837503b63c440358eab0742120c09a45299cbe03f41c58f3b07420d2c1ba81db1e22061c7958f1b09123d148a28483102e21a43cc8137053e074c0e6858f22e912260c3903286eb397c1c583b506e90e3e03990a486eb397c3ca8f1100aa3cac2448ecb22fa12247658e5f071e3cac1ba87951e221e441c585751e363e1479b85290b4645742a38f3f1e8622648a3807d0f02211c3e1914b1e8a1b9c8c244899cbe0e3c79583750f2a3c443c8838b0aea11d48e887830fea20f4432888d22f6168c7a185130ec63bdc2448f450d421cc485f8f468ec73c6c72f838f1e560dd43ca8f110f220e2c2ba8f851e6e47443c187f510ca168c23a883d22f63d0c8ae8f3f11323a6c0bf85150efa22543b1802901fa44f48cc479188ea0e2c36b86dd0dbe3d147a18f47091218e477b87911d9645248c28f37005a457c79f85610e3a1a123cac3751e560e3c23a90bb1cbd1e4631c838b005247443ca80fd0efa0a7c44a911f100e1e447a088111e6e206430f8f3e9033159c8bf871d08a2448c137811690230d242a4914e86eb3cac1c784751cbe0e2c2cb8f3b07a20d2c2b980570702206440888471126218c3bd91d323a23d0c7658ac9225243d42a18f3706a201241ba4ac9a3a23b2c1c586d70dba3d148c28f370de300b403e45299cbe218c28bc8470f0201fa1c7cf2b0a52053428b8f450a523cac72f8ecb15923cec8d78f1100aa14a472f85171e8a3b2c5648f3b00e20d4c1c5857123c23cac8e88f850f063cdc3fa88650b4645742a185471e7e3d0c1c783890a6214bc7a3871d0de217a41b286829133471444c4ac980ae45ac88291d08a2f) (ReplayFast.packedGroup 6 0x83a109c09f220247ec7da41d3813e090c2c781d31fe2073c1099101059a3ed2109d1b9013d074e04f858f1d8646dc74b81d304260e441d0838f1fc9084e8db8e9700a23fe475082131e9600ac03e4213a36e3a5c10a8043035215ac3788fd683a7027c121858f1c7238d40e98f4b03a2073c00686190c2e0cdc29385bf035206ac1099112871314dc293868883a71df43db91b71d2e00ac42e81fb013e090c12c409f9fe6027c7848f9303a63d948cc8ec31f6a46bc8b841d3a36e3a5c7f981d300aa48549088ea123360e247614ff9804e014403d43899ff23fc43118388a3333fe47f88ff30c463e4c1c4c0e31fd5027e90a91b71d2e4844750802703a6014c03e8ff31ff23fc48cc877b21fa186c04f8f4b236e3a5c02992151fe63fe47f8856f22be3f9490392171fae0edc1c452178efa41fc90a91b71d2e484475080271ff23fc42a491bb22063bbc7fa87df808e0a448f243899ff23fc47f982c510c61dfc83c92150ade074c2b5804b102a0e242d186df1f6a3fd431bc28b03550e2622892151ff23fc42cd8389095904060258814813f48547f98ff91fe215bc3118feb013e3f9408084538ef643f48af410183a648548db8e9724223a84029802700f9027e7fc8ff10a9605f48db8e9700a648549088ea1004e3fcc2b781d31c6e01f43be877b058a41fc3db886310ba066c2d182011f261b7c04f8fd7076e485a04fc34923760d841b1809f08a61d7c080827d0fbe18dc2fc8854a42f46dc74b921524223a8401381d300fa1dec30d9207242a484475081d31fe646dc74b90a50b2a038c7b2919b1d8548567fc8ff1236e0ed474b52079ff23fc47f991b71d2e01cc0368f65240e3b0a908cff91fe23fcc3118f9301de3faa903c23122c948161db88889ff33fe47c952018aba0f0444447bd80921ef2444c045111147f62ae91fca3eb157c8f8c2890355479e0388770a3bb155c1b0429d8b0e0a728cdc57b004e47727fcc1d32402466c7f58ff923ce15747f984132409479e7f58ea1236e3a5c7eb8409074e479a8cdd1b71d2e47d48cd8fd70aba47c4909519ba36e3a5c9008ea1004e481c0e9919b1ff246dc74b92011d42009c8818ff50ab616b48f8c58724213fe67fc8f4b242a47c47f55215872246dc74b92011d42009c90381d31fe601ec3be907f241248547eb52098aae40ca8f8c391242d3fe67f98ff90b0e47c27fcc55f0b5a3fe47f59209242f0ef4908cfe51fe615e48db8e9724023a84013920703a601ec3bd841d0c363b0c74d8f650c0e07027fcd2111fae48242af91b71d2e48047508027240e074c1f3807b0efa41fc2d583610aa63fe43778ff4a423157c7f9921124263fac2d692158772104c7f25213878216b2908c55f009606ac7f985871fca104c7f583c10b620b3c7da520f82460a5a906c3d90b81482e13182c0a40f46dc74b805500a23d9474d8ec2a40746dc74b91f5a40e0eac8fa520181de3fac7f980d5082e3b0a8fcc587077244fa8fac55d1fad47be2bd805523bb08c43ddc07b221a07020e9cff3236e3a5c8f7802503a63fc490587bb1d42011402180411fae3d2c77781d70aae3d947c98e9b1d86014403c877d20fe46ea3ddcf9303a63fc4012800d236e3a5c8fa8f6503ae3d2c02580471fae3bbc3dd8fe523ba104c7f551dda3ea3d943dd8fe5083a477214ec3bd05391eee8db8e9700aa01e43be907f0f763fac1f3911ca3eb3a6c761841d24023f920e9c025001a46dc74b81dd1f263d2c02580471fae3bbc0e991f19fca104c20e8feb23bb038c76141d38a9246dc74b83ad03ba3d2c7c98fb503b63d9471c8e3523ea165476181d300a2084c1428079034e1df42b4907f23ba3fd28f7cff3236e3a5c71c8e3523de3a848f891f91e96482c7f881db07423d947da8f9324063f92905d1f91e9648262af9207872246dc74b839f240b3f948ffc5870b5947e68db8e97072207740eb8ff11eca47e47f280730ee147e68db839f1d2d47c68db8e97004e38e471a91f11fca47e4761805100f21df43c391ff1fe2076c0ee8f651f6a3e4c7a5920380e616540e98213050a06928ffd1b71d2e023c8ff8f4b03ae3d940399201882e1eec7f551ff8b0e46dc74b80270abe06a40fd80a707c247f47eb83e71fd60ef42d651fd87720dca8fcd1b71d2e009c8fa8ff11f263a6c7b281d700aa3d2c03c8fb50abe1df40d5907f05163fd48fc91fb8dea3fe28fcd19323ef440c7eb51f580da46dc74b81db1eca3e4c12091f38b2a07428f8c4131fd610748f88ec2841f06ac0d48285041e0c028f8c0e31f2547be0758f92a3db441403c51eb8ebe47a63c280a6a3cf0f9c55351e58ad206aa8f0c263066a0b028efc4bd091d475e29290a4a3ab0c6482251d3816610228e7c1232041473609e8108a38b157c0d451bf901e08fc0cd51bb88b60d8a8dbc0f11f2546b623e83990701469e2b581aaa3470bbc112519f8ad606a28ccc6231fd5461610a81a8a2ff019c8e1517da2be11f43b4c769102d45e601e81a4a2eb00dc1a480fd1e8646828b8c41d1fc945be0338770a2cb15d40ed81c08fd31df43bd87b70c36066c87c81c123b60c3413881e506521d9c3f482a8881f01540ed91d088131024260840e9f0b1cf47c2511d806e44728b0c2491e89457e03091cea2af198c2a051558c66440c3528845101545463d3816aa29f))) (q (q (ReplayFast.packedGroup 6 0xee46cc8d95082602046d245a98ab236cc2d486f51b190b8626684d303ae36346b384891d5616248c68dad1a4a0a7c029848f08fe46a489b88171e6e36541dc8f4083330bec174822511f2368465a929d1b2200fc63e819907220e7c1da92a0833300fc63e804919fa012c6a48203099a134c0cc81dd03ae4a8c6ce8d8d1ace122475585891b5a123c692918d08fe2c4408a82c915c106661708198a54700fc63e804b1a92012426284d306d611b454181dd03ae36746c68d670b1244fa94eccb51b4223e401284d7098a134c1ac854f07d6103494e82031a9200f40238c7d19fa11ac1d5810108b6203c60c878300f2015c02a80531b2a359c692908b0706050c8c652a1a542367294ec4c509ae0d642068cb51b420fac47c82e905f60894951804725394a9602b8078a53b33f41ac84c509a64a72951c35911f24a7c02681571b194a863b88d94a53f056c6c650ffa1fe0d8294ec46b08b62c223ddc5810f754a6e94d804b007e31e294dcc85007a353294cc05323514a5e0b080ce91f30ba417d822509ae057c26281611b4232d494b8d49040623e4205840d06a2008c0c38d670a6a14b446f81d92426367247ccd490406057c0b088f907d20fac6cc8d9106a2008c0c3852d1ace0dcc1e18c7d03ae237a94bc2e905f608940af8161252d1eee0b080cf04561eea94bc1a9030a14ac01148fb864a0cfa47cc15f02c223e447d802290b313c418d8858a52b11ec3b4916aa5270a2c0d35291814a05aa947c35706a61232946c5630ac211a2945c4e1244d4a2619f87eb8fd61fea943c711250b16f426c5283824a19e4237528189fa1c1427187f0a4ff1114235527d83ee094293dc35106aa101293cc66b0cfa1502344c5310a4a1a227f8c3d30796161c84744c9865a3fc2106c4cf0992123a104c20d05aa082293bc4fd09fe2932417c703105d49d68059232a4e70ce4129c6b30a1a1d32127c25305de093a938c43f106120be4178718a4bf1b1c92f526f8be63e62936c68f0e9949ae19c874e8e2b194418a85d30e2a227444f87e30fa24932934c7a50e6d499e3288655184949962c981cea4c701ac0e6423983ca031c11c52618c0a497292fc14305814976199850b0e71496e2cf8f8e84ff0c340c7827ea4b315940d44fd784723f5c21151c98216472292bc4e90e31428605c90a0a4ab1fb43e68206a49f493c11c52538aca069a928c6b50e99493e3d887daa49b063c10382df04f5492e12e827aa493069c2b485650e5d3fc627e8ff0a48f07941055245a016480a42dc4e910b5419632c906487e30f5c1f852438ce61caa920c1c71f0d48fe3b58840a3f7140c8fd523d8c8a3bda91dc3270e6d480e2839202a0a7228c82952398ca248727d8c29f03623d5c90c8fb0a46f0c4432c8716a46302bc918523583e2095c19c8250a46714241999202a46302a4011522f84c60a5a916c563102920be41788a0a4571d8438b477984fa1de441952298d1e04a41614ff38a163fca913c33d244b40a438c52238ba20f5c38c8f939f260fb2910c3d707d9487e091846ca43b0974832521b835e0a9a832c31120ca1c5a3d6c7eb0f5948662c781cea42f215c40948ab8d2e1cdc45586e0a42b09a4084c449021148460eb8f4ea40f071c066824aa407180c39c51fb8d2a1cda8fbc509018e05e28fac59f0c5d476618b84ed0b861c628e8c445091947263228296a36f0f5c211519980d6008a452c6051149465e0598224a3130a342f948a5914a1ce2896d12d040d45ee199900f0e6d45c62c88386a2cb183439c5065a0ca09f28b0c8a92036211a882c2f5044143a6272864f0e2d41ce25b83f0a0a7193c77b48ab8ee622aa7fac69f0e6d3fce1968ff18d2e1cda7f5c25d0fd93f962c481ce9faf1f744164fb5903e1e8a7c9c7f511413d962b481a687bf0f7c26c4f4b913e207c1f84f09808e0692777c1290d1e0b02761c55f034d3a8603890a69d2f01541cf858100fa44141c04e3988b600dc83983629c6f157c71ac03d035120461df90528de315748cb4105820a008a351c5810381145e344868304c647621c7c0692312051a170c5170f710ab601491d10d462042117c6df22f5084e22f90e8840301ac8b0409f813e037c7c9409f813e055c7da41d3845618620b1c5312391027e04f8fb4820300a41d591ba813f3bbc04f8ff103a63d948db8e97076a103c014877d20fe20447eb8213013e3fc47c980eb1d42074c7b28ec3236e3a5c02883b5081e1dec30d9165045e08b4014877d20fe20447eb82c510c615d40ed8e370b461b7c7fa856702c604047a54163811e15d43be87b702fe21740cd87e9040209c407e87ed05c21d943fb834d069e0cf4460816302de20ba109c5430a96151c7a58ff50203012c31b40bf8ad6040204fc1d31eca46dc74b82131e96075c0148ec300a2027c901807c813f480c04f877b0c361df483f81d31eca46dc74b82131e96075c2c1802902fe3b0c0288e37055a3f941a58581082a07047f5822b017e185c3b2852701fa484c3f485571fad0ab68db8e9700520e3c2a1855d05590e3e04f8583220216b437983b923ee3fd2109c09f0abe084a156d1bb1fad0aae02391f4842747ec88041d383a63e4a107c56b00960dda0e9c1d3013e090c2c791b9013e090c2c781d1001a073c8db8e971c7238d41098ff103ba3ed47a582ad0556) (ReplayFast.packedGroup 6 0x17aa6a5cd6d03ae352a6bccdc303ba352a6a3cd471af2075c6ab4d4783b607746a34e0f9b86076c6b64dfb98f6076463c4de18b1240c26e3c565043a06a26d0c15f02c224cc49b80229afb03c494f4d598dda4652699c55923fd344617484c50bde17b42b0872a99d3162c30b4cc5842e496231bc5690c6d1bc62c386f0833336840cc80f71c1d32560af8161030e01cc0114199833233140758da0833336840cc80df19d12a5e12092ca837f075c03d4199813206fc64a84151bf6019c0788198837f02640df8a97006201cc6884a97952e06fc12191f31a2310546fd48879d56162426684d300e64ae20dfc02700a2023c21384d7098a02642058d7d02fe4b4c69981bf259a075c6e38d590556157c68880fd110e1d943be92d1152f105c717488786924b5c6f041bf87623fe4886808f00a235f420b8e2f25a634cc013842709ae131404c840b05e20bdc7fc877d0ef60b1483f81bf10c610546fd858d1c76476c443857f1c3a027c81982bd0de22a5c1f38de09c7708ac013842709ae131404c840b053e06ec1518dc7013e40cc70e90251bc24b5c6ac854b0b4638ec36b915aa5af1314269804b0ad6083c96ac63703560a2423650338b1a1bb437885ab1bc2150c81952d382a2371a968c5830b5a146e1c88078837f05fc3c5861b038206fc064851b02561d7a967c50b02ed4b366be81db1c394b2e0b0806b019d4b2627683170e314b1e6cc84131b294b166ce83a11b2947ce03991f2a5874afc10352c189da1c6295fc7d10ff94af62769226a577133426980730b2a46bc95cd08f0912123a95bcd5b03ba388295acd6703b63672959c309064a4ac679592afa026408a956cf3d21b54aae00b80190b0646927a1cf43022d470e2dc858f05e20bdc2ac91c32272443c35782c0a5531acc2454e9788fa3a5a953c02902ae32b2170c563007e0f0c17052a3859a050c35d82c0a30316e48c052a18ea61caa883c2fb05e2441a94ec2cf22714a5e6f28d151b96084c9498e409a2b356c6e582ab1a2948263318642a387061c8d2c55905ee134c2dc91390a821bcc3768642a263438c1a25107849a4a5a677c02b004e32ca636c0150a812c4602b91071e6d237e2c1861291671ba465247bb8ac61eea3f4c74d0c251eee1fd808082f7015c1c041258b72443a018c0311b1902262b990f480ff0d441a983ce806300c40448d9d0332049489881511a4a057c0b0815b02ae31f467e805301fa01fc011835106a636541e7847d12f901fe65a8c7d004e367417d82e9030a05ec0c3821f1a92359c0ec840f11be22cc3dd4031996a02246ce8199024a44c40a88d2505f6057c17484cd02c24a3c011818502f6061c10f8d491ace00c40ec805f02b6055c63e8cfd00fe237c45980fd0f771df404d8764824b02246ce8199099a134c0928d67091236b43f48d25091e1eec1c8839d071a36523ddc47f0dba1eec588815b18f92c46318815f02c207746a48cef008e364467e810120e2448a3ddc6310f7626423f4c15f099a134c157c2af028e46bc24541258c6200946368575024a2c446928153029a31f467e83b500aa01fc15682c51b22218c02589910fd23522898c39107520ebc401cd911b321f162b182e0824b04941da83a918fa00fc6c84125962215d431882fb05d2131426987c51b5a1eec2d186d70dbe36a46d985610c721c744018685024a0a2c235821f06de17ba3ddc86110c641fc16287bb00fe31f23e2c6dd0f892c460ec81db1a9200f463e49918ae21b742d147bb807e00ec6c8881919f918c62a4854b1b22012c6a44373833e087a170c3fb06e5022665a819909ae057c2628161011218c401183511b220b846cc840707ce0d446c885390ab213142698db30bd21c746d4846908b2264a170ccb502c2057c044863100460b840cc85590b5a16ac1a98d95078e31f402b83511b220e4c01989908c6318c463e87bb238636523ddc08905c206642ac87bb11d30e442d647bb8c6231f465a81851a9200c404482e1033215643dd88051b1a23a46c89209220636646d483c7227d23a617084c509a644c41e286f3102a056423647bb830e359c031858102be43f48af916b070234946d68475028e0acc6c64631996a06146a48031030e359c17482fb043e0224170819900ee075c02a88df206202941c888e9087203e487d83b90f763652170c15f02c24692044c199004a0b846c8808918fa0eac3188b110b12161c2c28d671b2a36b402a8f41a3da3cda588cc7d1b220eac2ac85ad0b560ef46ca8057132301e447cc3ab0efa1dec83f90fd22ee3cdc6d486e51b59203666c841d1b4918c61708d91011231f41d58025002600540cc8559196a366487d83e711f226442dc91390a8217a436b86310e26198c6d48553101926466c883490ab2131417b84d31b4a16ac6d986ef0dd236a423486431b5a154c22c91030c6615042bb8991100a16d442a48f98b0e2c4447c8d9496230bec17881610b06162412680ce811306641708d91007633f465a84c509a6116c2358b111b3243ec1f383a301123062588c559099a134c1e385ad0b0e16146ca8dad09160e4c23d8c1e95c30f1c2d645a9883a3362170c19905f60ba4025803f0092087c6a48c7d19fa0b842d448f99b32105466c45a9807e31f401288f90b5216242c385851ace36546d6847b1d2d23e62ac83670782)) (q (ReplayFast.packedGroup 6 0x36ca233c0431b8d08be2ac8146843316240b6c5591b1a36cc0a3c6f50b5504060cc8101028e08640b68d61043205b46be8d4b0dea0bc42668467045e17d43a8875a82db0bc42668467045e17d43a882190ab20bec17484c5198a085c0238043055e12240b684d70b561bd412c872b04aa17bc07190fa89af156417484c50a5e17ac39586f50eb512262ac8217034e33141578043091214bc2f585ed0ce643ec21c85b08913156410b81a7198a0abc02190310b5619cc2f7843921f5119e10c85591afa16146ac85ab1a961b94662804702d908be10c8d7d099a0bc411785b90b0644e42338d4b0dea1fa2233c5830b72156417482f7030a331410b8047002a069c2f591a524f20a5a117c219028e15646c08d5b1c8a075c6628217055e372c68a8025034e3794949826f0756390494b86330db638ea10cc4670b6a08bc10c88871b9508be2da84670ab208ba10cc4670b6a37fc6be8de10432135c54b84c5099a134c6768391028e122467785768b6b16247a38243003201bc8e181ce8aef01447a08e44891315642c485ab198a085c00681a722d246341658dca88cf15642c485ab152e12246ac846700e6470435d908e891313342c484d3091201cc8e0908f0286123a244c5590b1216ac54b84670dea381c2ac85890b562a5c23386f5083a33ca10cc161043203bc1e58045080602da233ccdd083a36ea117cd591b95051e2ac8d7d028e16242d584890ab2051c2c485ab0dae37841c88d7d152e1334269822f18ee01bc15d9169231a328464c829f0aee119c23a848b06a60ee464a8c85004a455464e86ef1949119e6388589211e322423d9169193215dc36b8c8900ba45ac40b8845194a1a943778633193908be0a385891afa2a5c638822f2382073c6448243083a3262117cd7d025215640a385890b560bc417b88b30581051e6be8559045e051c0ae8c7718e603f463d805f02fe165c26682f105ee134c6ac848f058e3284151847f026e24d451a879717760c24192833b0ffa1f2406f80eb03c231c46378035212d051e6be822f18ee31ec2ac84cd05e20bdc26985b51a96356424782c7194215fc151847f028e36849558c990ea2180c5ec4147926624dc6be85591ab232840b0800d004a0124642814708ce16ac5eb9117051a424c344422f9afa08bc0a68d4b0b6b011c66244678dae1bcc8aa8c9c845f35f42ac82e9098a0bdc2698c73045e0abc6a58c791ab23284233829b222e3274236845d04ee2e94244c6f51949119e6be86f323f216c489c8c89078232642098c8c855f012c662422f9afa1314269846b190a08bc6408d7d0ab21bcc2d585310d061c74652422f828e35f4639845b006e0d2463d817f0ab232742a99103100a202c43f816d1ab232842bf91170c66463c32d885504ee1c4c2da8d6d18f105b66be82e905ee352c14b82171d85051e6be8391072634cc6444101833235f40af8d0108ce06342b28cc5042e011c949800d004a012c0d3826f02da040494d8c9118e632742a483a92376116c36f880b0f2641e443f91a1231e31dc3198ca1056642ac0a34101820208bc0a88d2e845f076c0a88d22820308bc6868e251bba154c080422f83b60ed467d8d85045e35c20b6c19908ce159410b81a704de34049498cc50096011c2378025001a010c0c68d7d099a0bc426982af152e12247a38751091e1d8c465816d19ca33446788cdf076a08be1179176919734bc6958cf51a7e26a469d416d82da11fc7148ded1a3a1524080c101045f420c8d0416d845e06040c189011196272c189816d0e0a4952117ccad1a3a08bc6674cad80a211bc65e8d0d1a32341465683b50ae21b748bb845922aa0d24047880f14ca04ac3b74cbd845e33046658cbd13530ed436e91770c6638ea117c051011e45d46ee8de9076a08bc86480788ec71334269848f004a4a6c6398c6f18ee31c465083492342116c07e808f00b211fc3c789a90ebd119e6be8d4708ce2a5c63887631e8e326407b841719191d8e6be8d4708ce2a5c03980f7191231c420a8c8c88cf34046be8d47055e370c233876300e637dc0358e2f083a387495b47639a0235f46a382af1b86119c6ab802b00a6133426984891c52123c3b1877b00f20e441cf838d1bed1d8e87e8f37211637da157c15f099a134c03782bb055d119e0ee8d7d1a8e3404233800d1e8e4adc3b192bb1a9d1d8e209841d026a038c66a446780a607746be8d471a021d8c2338cf900520d441da84d7099a13142698c951aa215cc8f6915e88cf158c1a883b5030e135c0af84cd098a134c0b08049192a008c6a8806f0ae6348423e915f102e41e4233922d06ee0fec1e8446788a2119c25686df1ab91d8e0ee8d471a9a1d8c0ab8cf88ec7077426b84cd098a134c40c845b100a202c87e90791af2357c244876300e601ac1218d511c5e107495b4d79876a3cdc36e8d4f095a46bc23f8d209a0335f46808d79190134066be8565198a085c02380250096069c6c480e3190233740288d011bba34341d580790f06203c88e83e11b7e17ba680c051076a34046db918b103136fe17482f7052e1c746e94d899b7e00347a38a971b1136fe7078c809b13372c6df841719b9352e6a58c809ab736040eb8d5a9ac335840eb8d889a8f351c6fd8c909c771db48c74e2f99ca077466a4e1d8b1e090c8c14dc39a5e07746904d6d842e) (q (ReplayFast.packedGroup 6 0x4a2a5d2c3a921dd2c46198916481af155406b4a97866e497a51ac50b22f5103e1da840e9397157490949a980c246b249bc03723751fbe1a787ee88870d3c22148438e0e210a0f7c18103dd24d618987c48f77142c3dd4745865a1d1226bc31b09ad100618b8400926700e48ee46a380c61a8a47cc4e5246d23861d59176842700dc10948cb8ec243da443c04b233d0e36039838c835b012c0d64869a466203686983449007142c3dd81750d1e04a424747e989be10d428747c589d64a423e1c4eb067e1f2c948479b9aaa1e6c10f47bb86661cda3dcc31709da1e7c80d816923923bda3c5c31b024619fc14b47458a063fd2355c307067518c633c846c8b6b023c0178f428b67434c39b45a98cf2487a26bc6730e5102561268251012a4662244c319220a0a52229c30b21d11006276816a87ff1acc37d43f78bce1cb21d9c6b10d550e9601e8cc4855b0fdc20084d884631584092421d805a15242b9807d11361df43bd907f21fa0d8c24d817a84330f148b741998b1a184a06bc277033502de2fb86a0816b19c439540138026135a040c5570101013e2ab8039009d020601c8230809f084c13b91be804b00643a240138026013c0808199004a365404080b51b320ab41d28da5016e00c410c821c816f06640278559016e004c0128d95010204043cd80d71b210e9605a8025258d0ab601383b3196908c61b0907721f1087602b807b0ef6105487e8cd900d2114a05bc0b51b32066400980251b2a0204027807702020f2c05b8cb5004e104c5888da51b5a08662c18f3d1b6502de0cc8013004a36540408057009e156408081610766100c05b81fb043a352403d8b110efa36b43db858521f215548848da8816b066400980251b2a02040278559020202d46c8802d1b2a015c03d8b1111f246546d640d7805a015c03d8b1111f216cc6d640b587821f12040c391072e0e6c40140258026066401283b1075636644598d90804b00940368cd905e20d4c0098c9505f6092c6b38055009e161c0808199016a32d48cd8080816b009417883530026325417d806d0496359c02a804f0b0e066408083b300fa1dec30d82310103460c6d2402586a6004c64a8d6700aa013c080819902be05840188023076646440c28d911a92155c1d5807d0efa41fc3db91dd21f20f842da4013801a00c40228d910756013c0cc8219016a36540068031004a013c08081991ace004c6d291ef01a63362009c587001a00c400980150ab216e404040b5801a00c400980150332013c2ac8d8d01ae02d46d291070b51035e2c48488816b16e42c180818a8202d42dc8013002a0ba42628613255a020205ac5e9016a17aa027c199009e035c1c8879b110d035e6ce804f01ae011402081011b2233f40698cd900a20ab206bc04f07fe18c406b8353192a04043c581990efa41fc1d2463181ae0d4c64a83ff009e04040b080b703f618c442e87b9058a1e2e03d805500a2034c66b46318332058405b821d1a910ffe02783b30331035e027819901ae16e4080819902c2365402b83b300f61df4162907f0f6e218c3c583a5016e011402086311b2233f4894836304261b5c2288da91e7e34421d2c3e107fe100c6cc83a51b211e2e080819903f6087442e8d48876705841d945b583f602da1d9c0250765035e0278d951b4a107406b8cd8876700b40158d911a92100c10e80b681af035c963404f8062013c0358d67009e0ecc3dd803100d204046ca8e971a49114e69288691b59013e1d9804f1b29020626682f105ee134c321871d0e99013e0408031009e04046ce83a10f1601bc229802700f61df43bd878721fa3364018806f0332159400b800d00320bdc269808f083a16d469b85b90b1e443c30981ab035207ec05383e10bd2350c93c873d0c8516d62b9915e88a715cc1d08101195632c422985b519711e2e3c587bb804e32d23c5ccd90742040417882fb0496066420e8da50b7233a45888dac8ec715241b04081876600c417d82f1258a3654040822b0496071c0378d9d069600c4027810119de01ec3bd878b21fa15cc1c0876319aa32cc690808f019204b409988e10ebd1d8e018804f020201ec3bd90fd0ae60e041a5878b0efa05f466c8cb51a4a023c3b2812d019102061d98081101a3652040c077076603e467791110062013c08081990b721eec9628d9d1b2201ec2a4877d20fe0d8430b83e10a4a02021d9c3b3006201cc3f482f100da0bec125800d020206643b188b30f86359a459c3b70f891f0e6d28cef0062013c11887c3058a01ec443cd9d075a3642118c57b038208c466c47e985e200c403682fb00e6092c027810103320ecc3b1816d1b4a36446b38cd91b3a32d41d6919a82db0edc0b647638b72163430b45b580f63fe495343b385e200c403682fb00e6092c03881010332359c66c8d9d196a34946cc8027076647bc7fc8da50ef616e42c6861b229636b430a873d1b6515de846871882db0fec6aa4101833204040b684d7256a15dc233803100e605b426b92b50aee119c018806b0aca00340d481fb1b1a06ac1458289009e006417484c505ee134c9628d9519b233f465a808f083a00a46d280790b72163c887877d0c863cf43c3872b229e029a2bbcd9d03ba352226bcd7d18f905b66c6816d0ab235620b6c16d05e213342c1875109ae1d6c6d944d79b1a1bd46d94489845e) (ReplayFast.packedGroup 6 0x9a418052b58abe06aa956c6650aa108ee809900b1b2a0bd46be423784760b6c11b52aba07e41448fd52a78d76050c23991f309214a861b692128a63156c2d585310d094a7e2af8222a537170c2045289a386133c8785083a106225a81ed28920794a5e33a866519694a4e2c48cd8a52309dc77b528b861e139c08a8168a0cb13b408a9064a2c31fe46805059862e13b43cf901b20b13a760c78e9d0d0e3c526bec3331af932161958c84a0b3100482c87189fe713b48b08ff2a4bf19447e052598b0a1b523d6c04b234d1e863d087e304f10aa6099850505521eb40ba503b867640ec13d525784863eac75e841d1f79494604c8408a26b0c2c89a833aa3cb41bc13e50378cea1502330c09909da0c5c81b84008cbb0894110804323c90a4e1ab835108d1010602180410525144e33085130cb9493e1939202a48b0c1c1034cb58c1e32d2688c31b1a221cba91fc297008e0a5291bc50b066605d2916c31b0cfe13c4397521f86664b3a909c4ef081a133c2385211a0163fca8ffc4151d7947e643787ae9feb15647fa51ef9fea47b62af855b05313e0620a8f80a3bb17d405c824e8a6f14dc29786d0a39311148e1c365212146fe2b085eaa37749ac3a5850d2373164c36851afa0061ce28d6c189030e093239bd00d0e6d46964378628a33f3dbc78a82031d39403e92e83330a16403a8cdc29322de06a28ccc5650bd51a9e38886a6a32b1114277836508d11b6636c82a6a32315642d5918f8a5e17aa8c6d18500de092a8c2c2510496163c8c6517b863619cc950488189de22028bbc5970c5d191e323885498e706bc6394999933226740114d958a160ccc809900b1b2945d619b9250a2df0a4c2b48296a2d30794888471b89d2174438d4d11852a159468851659a96082a88ed11d0e31456e1938340837306ec0dc923e9b430cc46d0514f83ca08128a0c6b5058144d68148ef6a25313bc202511d89661ce288bc5910d9944463038cf0a21b34bc3ce50378f4e40da884c4bd08d5441e26884c308d533be2848cee9ff3160c7fc4e639cc63c749088e6e9cc7398c0ed81dd1e19441622e86e0a1f704fc92050f985ea0a0c11050f79ce23d440eb8f269cc7396c0ec8e62808b0ddc1078045043d43be29985390c2518562c78614a1ab0c6433e85e30e51432686487a7114648f2864c10b21570c5c815466788961ab43338d14a143052c14b508d8a5214343ae926aa1170ccc285913524b933062e18cc0a04b404c8125083865a491283bc32d240535c618b8d70a0a7098c15e4f3d81323cf26bcc31709da35e281bc8a30e3540ce3d58174a04b13b418b83190f3a225c8158401247a1c640858099052e170c17a82249ff316143a84e6785ea087a714ce291ccd3fd62d591010b0a1d2a7a1c5850d993d0618b902b0f4e414a6dfc5f51b7d3cfe28283330e8a04cc89a4f3d8eee1002777c2630d6a0afa74bc0b920213986128824b0b1e0196032918c99e70ce46794e4588ba1c5a720c4591f4538ee2818b109c5f13a41f4871883ab49940ea81cd00de1242714ce6103b23a526f4c2631ada1e643878de89c4b13bc8104da99b522f7270ec30b0e2d383e36387509c0f04a40ba4dff8d1e1eea6fdcf7308b23d9a6fbc4b302d137b627381689bd3098c3cc83350e2231ba6f2c3092009377633c81230531372e28e87009b8f18448664cf38c22183c6794dc38ea61ad4897872a9b7f1a3c3a84dbb8a0a40626dbd03921b536ce33f8c709b5b34bc3fb47c386121f0a6d4cacd03622dda6d2c20d0815368628391649b3b47042484d9982820e142484d958f763bbc0ba4d91897e133c2064d8d831a0a626c4c18b19f1361618590049b030c9c3b04d7da4ba42849674d798e32416c2004d71a0361e7c27684010e3202642e191d49adb0c640d086770529359e18592ae9ac3478c8154d5f834219dc14c4d5d8266356e2828d578676354680a81749a9f057c132902c9a9b13b418b816920b63bda6a5c7d10f4535261b2927e83a301bc0e84d438d060a5a69fc2991a77221c2374d3782520572699c323064a2852697d0131e55326629291b88f73326417a87b8993332641124d2b84c61ee2692c2f505ce0bec6724d2385ea0b9c14a4d218232008a68ec3d107f60f3a68cc4e50e353456133864299eb169c67a4d11852a0a5c686c0470351341649e8d0186420d0267ec5d3161533ee133866721ad14a6359852899f309940114cf58cee1bf2679c319205a411c133854098fb13bc1b28c7d08d133c6795832f249d33be809817699d30c5427485d70e3222843bb87c499671b146594ce5a08e45041804cdf864a0c8451b4cdd8086471266ac32319a93366035918c99af078c1134cd586422cda668c13302e11fd63fa829a999f01141bb4ccb80ca0732660c1f10632004c81b821e997b14240bb428185020c0265cc4e50ba61c6265ac6110a8132ce35f8540996317d43164cad888e11a2655c1f524193296190876099433bdc64ec10b0c8a11ba64cc09908013256282817699230c940bb4c8d8c1e4832644c043230932160998c818a0a05d263ec4cf080931ee085846e98f3174492b4c77824611ba639c5f5046931c61b2846e98df150435c81c9057d1fd617a82268d731abc35c85408fa71fd43e948a586622292455c32d11552f6638290d4843b0e5410e4bbb8616))))) (q (q (q (ReplayFast.packedGroup 6 0x3edc72085d117c62f842778469088a2f941548a3e984330846918ddd17c63f642e885d317c22bbc18c80b3044d43fe7d18fb71e6a17442e9803921fd308614c810b1bba30841908d61861635829d4d1e32001308661084e120024e9e3cf93a590960d126b6cd6d0d761ad46174d6d978a1acc5e64c21978e30841318fd91ada174c5805269864e140c934936c9c8339047e053a18dda1ba42d3855d27414e8e3cf90aaa74316147d18e6d87260eac74088291f551f2e3e5833a9cd739ac1c98e6ca1a713fc28790d30f753fde26784c108d13f667ec8ff68b6713f42d9539f89de11a2446c45911194e7607b80eb08113f6622c8fd891970c142e988caa537212c3cf901b08024b2404c929aa737098c164920ea7330c2c912c5d3244a1aaa9cbc67326e94e5619c874aa72716941e45347860a4d1a906c5db24194e262f0867b0e5d4ce6182833e8fe71c140f287f3162146b60639110875b0c3c0b4406b80d642f21cbc397075a0e847bc4eef85963bba6d9c1231b65087602b821c88930c242244cd1863a4ce2646c32b19a1035e0fc8c8c806b00d406b42fb85f6004c2e182e90449200e1998802812b46b404a482f861620ba7d8c22b1f614936186924ca2ab1b6c8aa51b3869246ca2bbc4e10aed4a0e1849388a27b1aec24541058cf20a4c941913d020a11ba9c8c31302d546f60a191bc9a77048c33c8d3b1bb911261898448a71f4e3c616849718494e3e24e84a3189d25f69c6897d092e25da7abc19f1ead37761678ddca71b127425189aca71724d45735389a3c605aa226c11908994e1e27e84ff09f229d29c2c84b0a1d39e673c850ea70716542a053819802125c6044ccf948a125c52144038806333a1cbcf7b072e3df29bfd37f1552125c555537f89461274560537d8612439a9bdce6f1cd60e547365379899e13042365377862605a29bac31b0e5d16ce2d9850ea47713f491d537385da0b8c14a537189fa0c9c87350e3a1c60b4a140ce630502367c63f81db1ad5112618b8afa823b112408e536f861205aa9b6c30b22b547360948490889b11348e6536b8ab6157c14a53698aba205280ad0150d5529969b4849f094a29929b4ca69092e29c287cc31921f14d9e18d92790e5d4d9618488fa84cb2f942538c06816302c4011411d84ca047271ac5651c69473613291cca6c72fd449a8af8a6c32f046428c08a02f1e7c49a4d218ac60dc2667c563199d00ee01d8d209eaf047c0264e79a12a05d2142c325202d0a0614282809cbb39e472e81d903ba399272ece5d03b63c3a73ccf2d1eae075c73c535f85ea0b9c14d4489863206842ad822109120bd40ab829aa69f3d3473481db1ed92fee9a78c07094a2fea034c06900d6414a9aecb41190a2cba67cd04719f20c029add02905a54d6653e84a514d548ae185922a8ec3114c1858760a6af13fc19293558a1e42540bb5351a6a22ffc2518be8a6a70c841535351894e12945f1534f893e125c5ff534d94924d2e24f8a4494b329642528a5e9a8745bc6a14d7da016404c0f88257066a35f29a4d28b22163212116c32f045940de3329036a68f0c9c80191fa9a9713c46a55345864e0c9453d4271814a17541385343990a2ea28d2d1a511594d060f28234a67f063c76352558ba6495299ec18f1e4d4cee27890eb0e554c1608a87a125154b0618b879f2036100496080992609479632a91e4845b404c3f387ed02e208b4152532da0a21c62983c13f038e0b0a97cc5590ac21be231dd2f90c75419e2ac9066a07b40f49838baea07b19449964eb9864240f2729c50d0e9d31b67548eb903ba394a31bc6370ad231b299cc5e30cde1ca299bc50d24d50aa619582a8a66b13c4234435b86b63f4a999c679241d1d160998744a663076c7a84d379a6e05d211dc33504754cbe7b292530d0e06b47849212a65b193c5d1532b8c8a09ea994c25d23c94c9e2ba857b0c514c961518174a64711fc0ba532186161c6231ec5910c794c7e195833317bd4c760f2830d0ecd4c6e3e7876704e6081a67eccfd188e17545914cfd8ba233f298cca9b190a2b1a1fbc31d07ed18ee31d8cb48fd709741908d010fd60a9a98bc47d1ed14c5618e86630e554c4e80a8d00a5230c74180502ba52240aa988c21f0b724c3e2b285e8a3cb0c3c8f2928aa61b354c2f3873d0d8632ac875530b8d66454a984c6b50ea14c1e32a8c54a60b170c1114feb86523faa981c6c722a54c06320844d04d9197632e8728a5ff09ac15f52fd990a318297dc33520c146be19391aea5f314f4010826ca5ef404c8058d7ca5eb0c241a052f38612360481f52f18ce2354a965d02b1dee042c965503b84ba40ea977c79f25154bb61888c78a5d74a2c82d88f88f971f2c94552e9862e400a973c6191f2d02d627880b4a5cb180c3038b78a3cb04548f252e384d20b028edc57523b54b862ce86e083ff07fc3f652d789e64b5a96fc50518c54b7633886faa5b7170c96cc6450e5d4b5e2f0866f0e4d383e19b8e0ea2af13cc396872b0bb617848ab464b8c96194c29152d38b0e1502968d28b16254b3e17282c0a59b19c43804d4b8ce21c9a3e2d00516f109c69238d4b0f8908161388204a597191481052c7835e02e412552c586461aaa90dc449088e09b2890c68f24351d16196869f22421d1295dc10d02221dba95cc1c704950ad615a824aa56f) (ReplayFast.packedGroup 6 0x387c004854d10f2389a2fed1711b3d05b626a84c3055e17f42054009876a45c401d8ddf1396163471184cb06a60614261871109aa0bfc2b5863d1c56459c6bd856d110e07ec1c880bf1aaa1eb40b688891c3e330c2db88791c4e1b6c004487985163712004c02702fe11441f0826f0c66197c43c887d10aa1e2400480a6a3af378c8ccccf31b2535b601d8c87072245c464983af191e272c2c68c9b110e15ac8b88c9305fa0bac0b688891ada089201dc3a9007503ee0bf86330546148c3c881c4807745c41c883ab1926019c8eb91710756324c033803d06a606148b381ab1af600ec1d18e0c807705fc137834905fa135406e80e919ce330c04b805b004600ec07d8d0f08b616d28b8c1850abe3eba8b4c5651b45459e388870f06a64e0a8aec6231b4d445e387870d0b261b2a1aec5c906b94456387870d222d43fe1ca8212a1eb1b7c87a50ed8dbe37aa865c6eb1c5940be387870d0d961b3423a829f1f913f8634a8e509fb31c2c38687549f9340bc3514fbd8dd232a27d7c7110e1e0d4c9694fab804e00a46574fa39ada326a0e9c56d0e1a33cc6e4861f1b9a162c6e886dd22ba217c30d81d303813c163018b549dd31c348774ebd8c3e3a7e6798dc89d27187c6e64e8d87d60d82679c7110e1633ca736c7111ba71c340cc4d6d8e221c2c30f8c9719e7085c8cc4cd999b2321c1cf8dd699b30e4c1d58c8a98430ea41d78dda8c3b1c44386861c972b36f40318d6e95c335dc0318df48c3b163430e4ac98b1a369a4e5c7110e1e06141a8856b0a81262e2b985751ae9250e2a485471bd524ce41187a7126923a621a85d10aed22ce22c85530cbd223623d857d0d491dc62ba85a28edb1b9489242b585ea0ad239ac60517b11aee19284ff21cd176606391688a3f0c542e98576890f1c34679446589fe13849aa446389fe15da1fcc7f90f3e406c5648ef6871f0e3c1cf83b11fc10e3e74983991d19086610c8fe107463f2214ec2730b0a23a210cc3790732147a0dfc2730dda161437485d9037e0a7474082191f560e6435d429d8b0a0ec444641bf8dd21bb42ec81bf1d0209cc1e2876c837f1ba4376838f1e0a014c0df8e9f004e01e437486ed071e3c1414e8fab08fa17643728fc104e61b5c3bd877f21fa41e4351915f095a3d7c2bc87351f7a0f047d7820123fd06fe37486ed053a3eac2ec92011f5e47fc37486ed0bb20e3c782829d1f5611f402981bf1ebe3a6c7bb41bf8d46206c3c181bf1e6a17f47bb429d8dd21bb42ec8077071e3c141dc916723fa0f8402982730b0a0fe47d7920511660a7474f8fb71d7a009c04780790efa1e1c053820321963cd21fcc6e90b0a1b9437682730bb20e3c1dc807722ce47f42138933102a374c6ea846307f2121c23244638bb209cc1dc86e90dca1bb403b838f22ce20542c291fd1266118c2778dd31baa1dc41568487890e0e1a3b8c2730b0a102c8b8877107b21ab4012493380ee459c40a84ef20420e1a39ac45108ba20540248ee8871f176437686e9071e3eac1dc8eca871f1ba437682bb1ebe176437686e90b0a1cd43bd90fd0dda1ba47bb86a308ea176437486ed0b0a272c7d7841508263af47de82470c321ad41c747358e6a22364e58fae8e6b015c20a8ebd01a63a7c0138078837f00ac0df45fd842a221a2ecc6e90dda3e8c3728fc10bfa3a04470880f0f0600b42ec87351e0a014c03c4867842a337239ac7350bfa09cc3b690d107951db62c285ac8e6b09cc2c285ad0dd21bb47d186e51f8217f42ec83bd1f563a0402b88e1101e1e0c740802d00f117f62ec86e90dca1bb47208fa31f8209cc2c286d70bfa1aee5708fae8bfb17f42568553107241fc1ae910307ca0f9c01c8fb71d3e119c79a46a38b0244522fec47510223eac23e814f1e09176637686e91f4616141c88e6c8a3f3f4c1c98fe08a2708ac35140818102157437686e91d020eac7d14273a7420202077c03903390206040855d0ab2169c37286e901de2ac46a58cd125ae2aa45418273154d03be37486ed0abe3cd436b86e90dca1bb42a1855f0ab21574040851301de06542ae86ed0dca1ba436b8fc1111a3e8a077cfc11f463edc79a8f771c8200e40c783631012202c433887f0cb6147c2ec843507d63ebc0778e9e8a27150c36b8fc11f463cd472080390a261db41b142738baa3f62040c55d0ab2157c2a186ed0dd243fc37485850dca1bb42d3855f0ab2157461089430616150c347808104e63e8c7e08fb71e6a0c9c1a4864d0ba217140be833d12661fdc402900b10aa17f439a40819f463edc79a85d10ba60202139c2730dd2161437286ed0b4e157c2ac855d0a863ddc7d18fc11f6e3cd41a4864d0ba217140be8933100a21544c58f5f036e1aec23a8d6c931733648e0925724c91aee0eb85811d0220447d542738d6a1aec37485850dca1bb42d3855f0ab2157461089430d1e09cc5cd9269172909ce2d386b50d760a7c37485850dca1bb42af85590aba30844a1830b0e061a3c9d58ab31ada26344c58a57064a14141698fa31f823edc79a87f70ff217440ca8273202624cc3b3817502ee2014049813121d94eae19393ab08de4eb29d5c10b27554eb69348c1f09ca196491553ab864e35824a1cb8127561ad4293854317da250c4a08fa31f823edc79a864d0ba21714499880510aa17f43098fbca7572e043478bb504ba)) (q (ReplayFast.packedGroup 6 0x35cc6c989cd19e6379c30f8de281bb0004387870b095a0374323c5690fbe144614591070d15037606e8cf30e161c343ac8db481bb13442618469007600041bc83cf0ae612b41a5800901ba36ac6d1870b08b2308c4b98c2518fe15244708db50b8a201437588550c6636c206ec4d1098611a401d837900020f3c004870d01ba38cc64b845903b6309c6bf89cd0c0638c206ec4d1098611a401d800106f20f3c25685110c8e037464f464780121354261870b08b230942e985d115fe336460c451180760de41e789cd1f46134426184690006002422c861f1846273472486eb184112b66c78c8319e6076c6e48d6f0c3e27346e6400180021f7c86c8511095a340a288c00121b236e2256c009007600043ef856918ea436425491071032116c40290fd095a1b8c6ea44ad86f21c4438784cb0e1a13442458dd108f645ac4d68c51172a443c3018dcc89531b5c6ef8d0f08b6053c698847d22fa144471c40018076130c26884690002377c71382299b8a11642a983790012132c38584d102b2343c49b880b0f2641e40a9848d1a6211f489191a10ca2313a000c0090ae6250c0008deb0452457c69e81530002373a114c009102641fc49b8d1b02b2373a001c61f1c85000626884c308d20de426586df00060004114812908fa123425684a90dd600242b9915f102641fc0ac86e4895b13441bc84cb0252123438782f30e1a0be415e86d50b16373475e8d8e84530004114814f1a5108a6388870d02a6191c30f90631a710006001822900021164696813982a636e2000c003045200ec09c8bab0002054c696400188f61b7c00484ad107220dc83f90fd220600048b54bab82a6350209cc4d10dbe130c23486fd027112b600484ac8453132c1bc84d109161b7c2b984c308d200ec004847d22be205c422822908b2313468b86f6845337bc6b9863305462232001c6df0ae6134426184690012000c114915f102e21145d5845908ba37bc6838633111a0a7c0328db90a4a18c25d5c00922f908a626884c308d2250c00186df001208a40a98d411a5a116443ec47b21524a52254c70b18ca313432c845908ba2eac1448d06845313442618469000600ec37e8229095104e6265837909a2122c6e881391b7112a643e8db0845300ec37e84cb06f2134424586df098611a467990ad1882187c7238de7027311ec66140038ae600242c982bb0006457c69390ad045234e420e8cd28007164c032829f09a20de426582bb091a1a3c36f842700121c2c3868813102e41fc89b90790952018462e91d708b2440c001813898bb1b7c2b9861f22fa11646f390ad1b2512a615d86471a4e187c8568d38827311f462884a9189e04e427090d28c8f349c6798d348c13377c2a986cd1af6018c2c0817f0696130c385870d09a2042c22f821308e2201430d90fd1ada1a8c2c584751c461b3c14f81c50c1a182462d864718b91b36387870d0b260ac43664d6d8e1e1c3436586cd08ea0ac43518d7a951b2ac455486591519345e385870d0eb1336610a840c939b1c44386861584861852444c889192d26ee0a98ca88dcb393c6f990ff1a3d18c602391f0820b387c6798d9e81bb076c6c3403b8abe18c406e8439074a00ec2d281850e1e1c442af8541003e00942618015256a04143868613139a1b9466c8603137533663858de71c6211644c985d113711b9666c86e90dca393a66cce4b0dde39424e6c37909961c34268868f08f6122c6108603139900ee06e855f18ea16ac386870b0eaa10e41d28585188200ec6da487d89a2130c23484cb06f21a3c2458d9310fa36aa661c4591899310626884c308d2132c1bc848b1c66378c43e809e80771344261855f18ea11a43188cf3220216ac2c28c210ada45cc01d834b0b6e31046f58d731bde15340bf8f370c66485a620ccc30e161c3422c86031882174462e4cc38e161c34651c7551c9d31d6387870b0fbe441c3414c218012379c7188e47005a153c79b881320fe440c49b8e430fbe345a4ddc70b0e1a269c4f489bb0ba2378c22d84591a261f7c71940dd81c203dc2af887501b918c60798631111333cc63f48678eaa32a2318c8670c62325a433ce3701d30bf417580e88c63157c1bc84cb09861344643854f0c62327c43385ab0b0a11a42458ca310fb116436d847b1899219e4338fbd1945219e64f8c870abe0de400487110e1e132c26184d1030a1a3c234848b08b211ec60f89ad0b4a1502318cc870abe0024387870b0fbe31d488386830dae1b94651847b1c710e96388870b0bd100ee26a84c319e6219c2064009807600241c883a5017e3362202c4d50986101c2338404874b18c41d2804702464ad2318c3a5072216c401d80090c621eb466c46318986134431843a5874a00ec0048c93073e37e21d2c03b00120ed41ce8c8a81d303a407a822481cf05b46aa40dd9b4e107466d403b81e60e4400484c309a200ec3d680bf0b5216c406e8df5073a383206ec3af073237e201dc03b07460e4c6fa403b9bae0e646ed400987221354261803b001235b443e80dd074a03d4073840b1aaa308206ec391001235b401e806706a60bf426a8185111203a406e80970046330c226906a99870bf417581a5035615941124889872200ec0048d6d10fa0ebc6cd487da2e2377c6aa8d9f01ea05b2004c03b22e20e441da8ddf0f5a35542fe82af02da) (q (ReplayFast.packedGroup 6 0x45c470680371aee01cc30f8e131e8e366a01bc0011bea00dc70a8ddb007a45c4706870d0c3e00ea01ed1711c1a15d40bf854906920d4c004871109aa1c3c17f84cb0986061431e86310a82385c685858d0c66084c8d58e12806f1c3c38585690fbe14446e040018002101401e83a506ba00dc65f80430352366c38680d519c6107401dd05d1c2500de0008405006e00ec01e81391c1a08a41d2835d1c2212a478482891b8112a61f58e1509861c2c2688d0b08e2117c58485d3187d0e9606e8d9a86bb000401e81391c1a38441ae861f1c250d7601e8001074a0d7465f43a5807a000409c8e0d006e1c4417e82eb0e1a026411286151aee076c647815b1b8108a6388870d1b360374708861f1c2618546bb81db191e43646e04139800210142af83a50abe00f401d800106f20024388870f030a384409c85410b0a162470b8ae1045232fc66e835d842a366a114c54f06ba201487e916a827300f40008e110452384c01d855f080a1c3409c8c89197e0fac30189a6827300f409c42298e22160c3868612807b1c44386803d11be00f41148d9f0e1a12a41238618895310546734229807a08a44e68001080a087401b86251afe076c64b80db082a33aa114c001080a08743128da28403105466d403d8826000401d84050402388c6d3855f043a38c41f2854f00123224664803306ba2014404880f21fa1e243c1803d254a326a01ec55f1912332426a84cb0986134471b81fb007a33b404780a6807b00f495a855f00120bac38682f91d36360c2c080630d4611d48b589a91c8e34e46ac90c7214108062098001080a08743128e3081130f9c65b403b80021014388870b0112377c2af803b0112377c0008ddb0e221c3431088df1bcd0376388870b0aca085c2f840898002376c01b8413082a379c67082011ae6076c6dc815b190d00ee2f48de2806f000401b84050e221c2c01d8de30aca17c410b8d928077000401b8ddb007618946ef403b8abe000401b8ddb0e221c3c0c286211bce160c7748540806f0004202834b00121c44387870b0e1a061406e80370076153c044855f04520f945538abd11d6239c55f83610a8220142b685a50b06161455d86210b8a391c3488854845302242af803b01ba042c00084050012061411491070e1e1c2c34186f31b8108a608587110e1e130c38584d108e23854345845f0dca17445624089807603740858001080a130c38584d1011215a423882290c4a385422f86088453383471383e508be2ad2044c03b0a9e037401b8001080a0d2c00487110e1e1c2c3868185011238341f28abd11d6239c55f83610b8a150440286210ada186c7118855221e162c6bd8e2b0d3a3cea044c03b0c4a15cc01d854f000210141a580090e221c3c385870d030a04e46448cbf0c3e0fac1ae8e13157a23ac4738abf100a41fc2e2854110c221542c580890d22385a09cc0011b3500ee00084050e221c2c01d930f1c2100ee06e810b00020de400487110e1e061488381390ad212b422d8aa911de00ea09cc0dd0216441c0008379001204e42cb83c908b62aa209cc0dd0216441c000840506f2002409c879308be2aa41e4821d095104e61f38ab508be045471982291c4e2a3c94e8dce81bb130c26881390fbe11a406e47939c66119c66646e5957a23ac55a85410c9e169455d468b88b22aa206ec0dd02720004202821d1c221f7c70a870b08b2182656285d115690d760198e8c843b1c44385930e81bb04e410e83e507ce0d7406e44a98abe12a4663435d808e157c1ae8467095332246d1435d998e331465b40dd87ce0f9406e8cbb08ce372206ec7df00020de4004870b0c620a242b280dd1c6508760008405043a2ad2114c4131c850876000840511d6002455383790e221c3c26584d1030a0f242af85410b4a161455d848b09362ada09cc001080a0de40048d0b02722a9c8838d03156a0f2c22c90d91a3504e61f283e71a26119c65740dd87922a3201dd3930a810006387870b000203742b9803b0ad21f7c25691070dae1a2c145813906ea340a09cc03b0ad21c3c38587df220e1a2c1458db8807703742b9800100760de400484c30e1613442348943043a43b46f585a310be43f48af8d2d02721174683814b079e2a341448db882731344261846900122aa409c83ce843b1344261846901ba15cc000803b06f2002410e822906ba2aa41e78159095221dc36f885f06ea43f48af815319ed12a62b98d1b1032201487e915f02a634f21aec45908b6327c0ac8d1a845308a422c8dce845303744a184d1098611a4000803b06f20024175870b05f22aa44768ac5079e00f4114814b052e06ac54885651b9e15cc1a588770dbe1934430885f06ea215483f835d1a2508a61bc84cb09a21234560847d1a510376000803b06f2002426184d11bbe03742348e2708b22aa411483ce81bb00ec6ef800106f200243ef84ad220e343c22d8aa909520f3a000c03b0e1e1c2c06e80010ad21f7c88388790d150006304803b01ba377c0008c9306f20f3c00484c309a211a4713845911c2308c40290fd1e6e38ac8658dc48c1300ec06e8ddf06f200041e7800909861c2c26886d7095a11a4713926708b21b6c5c98dc51c560a243048d0e81bb00041bc870f09961c3426880dd0dae1b7c36e84ad193e392c0ed88a71b0d12b62b48c7481bb000406e8c8703b6) (ReplayFast.packedGroup 6 0x11a489484070c8a170c33040e9a0361e7c1a88ef721561914085845d08de25da073c35306a203761d8839f1f8503561e385b081a3111488491d0813f0e5c9bd40898cfe4e6a01ec3150ba6138438c40378dc6158438e91248013002456585a1186100262cf859d1559000e01c83628003000c01b8dc1006e000c00087ad0ad6130c268828b0c6211b401e400380021eb4001828b00121b5c7ec8dd480f711f46a2400980021eb4001828b13960024044807b1b8a45c42c28589078236f46e88b95017e114494a40898002221c17080e880f700043d68003051615ac0048185190601ec6de9167076e35bc05f81db0cf22aba03dc0030fbe00043d6828b1a06320c2b5835100121c44387805700f6374479b9295103611443c1820f081e0fec6b78dc9221e3a4a03dc057000600043d6828b139600242c98d6f03b6074c6c7400380021eb403d856b0c62130c268846d017e0f0c1e0820f07fa0fec07a83b706a2022400182cf0e161c3443340898e161c3436b86df1945000e7d587110e1e02247198e030a8a226c0ed8d87221e000a044c2cf0e1a1c2c3ac8d1f08ba316c62c8d8517fd01ee000807b017e10e4107407b80021eb417582f9241d00f6107816d1b3500ee18b92bc806f00ec01b80011b920abc6c7403b807a00ec000856b0986134486c8088807b00042b5803d084e083c0b6871106a21c3c8878da7000215ac01d8493084e083c0b68104807b109c000820f02da15ac01d8493027200042b58427041e05b401e80d119fe18c46c7403d800215ac01d84931396162c213820f02da00f43d6826f0012027c03d40d1800200ec213820f02da11746d5809fa1b2363a03dcdab0a8e1b7c6cb8d6b1b62018c021c63322d621ec32f403d807600dc000803d078a387c1578d9e807b109c00087ad017e039c01e812305d60be414b86790b62367a01ec001017e355401d856b09a2436406a403b806e000401d8043007a45c42fe82af1c3d010e000803b006e010c6fe82af1b2d010e03d84270002010c04f407b80f600ec06885fd1b2d034603d803b1b2e027e00089cb0b1a457203dc0371d3d00ee01b84270002272c1bc803b01ce0abc03d84131c6101ee2c183d0808705b404f820e807700044e5856b06a21c44387803b0b12443c8ae84131c4500ee63f8057006e00044e587ad00121c346d18d6b08ce32dc01380431b3e457401d807b0ef6186c28986188087160c2098da6806f010c01b8c7f0002221c2e182fd05d6010c11280dd1b2e000444385c305fa0bac021822501a2080206ec001110e0eec0598d54808700dc21380011396039c02183c522e2160c64584131935010e00087ad084e05b4107870b0e1a027c02186790eb21c02021c70b0e1a1d5402140378002272c312803701b904e66d381058826365a06ec6211b3e160c6d3403780ee109c00089cb01ce05b4107809f0c4203741e8858d006d03762c18dcc81ab18c48e5409f800215ac02584c309a24b52044c63108d9010e3128e2c807701dc17e82ff05e60a046c740378c4a18847114001827200ec8b8800100ee00dc21383d3213100ee01b803b027245c402186251b3d010e01d813922e2000403b8037001206140218ddf1af600b42a783e502fe0d844028dc501aa389c06e8e23013e15ec04440dd86a61c44387870d0b1a41742a0409f99ce105c71140899bbe153c1a4842700da022471185b710aa18cc7158591050d0226123861c8087027c01dc13922e20d4c000803700121c443878185007602246f18e1f005a0f9c663804301ba38c42c685410ad238cc0828d7f03b601546d18215034a01ec3be907f0426344c1448dc8820b022409c80dd1c6201cc7a38da281bb022409c91710332387a044c03b006e109c202846701ba02248cc403b800201dc09c9171006e109c1e9813922e2000401b8427080a0024553803b01ba387c0ed90991afd00ee09c9171000206146cf8da303b615948b38d6a8003000401d9171020900ee000803b020b322c07880011b2d00ee01d8105033208743888dd31c6108761a98037084e1014388870f030a159406e8ac90a8106663118036820b00ec01b8427080a387c06e8d9e807700ec04f815b1b89027e3128036807700dc3128c92806f027c01b803b000200240828dd71bf20d242a7855f03320aac06a8d091c06084c402821d028e382a10ec56d0b0616142c48e011c0a35d42db863302fe21520ccc0011b79041604f917101eb1c2c38687591c59027e00080f5013e375c7368de6813f03d401b809f020a04e60008d171c150416388870d01e6066464d409f81ea00040828e01005a00046cb89cd1aea262c0ed8dbd0002002406a809f1c05041607a8e6d0e161c343ac8e4881eb00dc30f803a81ab1c3c38586468077000401d803d9bfa33cc6cb403ba2e20414388870d033200ec6798de31c6215bc07a8c97005a00f46f18009013e38cc3ef84ad1a261b5c1ba409fa20641b487a403d99e603d464b802d00121c4438781851b92076c6bf859523823c6c31b829f056234d4719809f08fe455201dc185007600f48b49166807b35ac0ed80f3111100ee6c9803b0a920d4c004871109aa0bfc26584c3030a369c6d1856f0aca168c31e86dd1b6100ee004886120fe368c2338cb700661d8c1f0821c806f101401b83a51c2100de6e080011bea)))) (q (q (ReplayFast.packedGroup 6 0x115a100c4e1088501fe03f828709c60a0410089ad129a0c2427c839710a620041a083251191080603f828709c6124c140849712a6119c3cf884b04020e5a233c35125164004490845d08b619cc7ed407f81ce0a044e4849701ce0a044e484f9137225a403f898906ae119a249c0e700fe0a041ab8753139225a44c484f9092e26e4233c2d30ff21ffc3cf882b20021fa408591c31345115e18486ba88ab1d4c1fb43e3859a0f8a229c81f1099110e18586ba8833405c42544138bea108a207c1d70269101603f894487e3039c46c43c388560f5c7a54127818e33c200fc42b07e100561e1801512b60c2400f835106ae235419283410ff21e7c0b484eb09ce267484889b2802b256c07389db0612007c00a86730636048c4d984e702d21e743cf87f90042278c6e18d048043402c9274015804200541a88357024e19c499a43fda05223ea1f5c4f322f50f9e339831b052d0f8e131833722810f26327922a878b097434d82a8803f01fc1e2801f13b50f1608583c11366045449383c513a619cc167807f13060d4c1a8808d079603dc6fd43c788de0f0434243c58dae0f0e03f89830a6614ac1a98351011a16ac1e743c186a20d5c1d2c4f108d50e5e4be835306a2143c21383cb011a25f2100c4f709fa13fc27c820086fb0cdc777436382523ffa068c96901a226e425289e5059e12944f2849713920a044f4832709fa1c141a991bd127e13741a883091a021fdc3fc900b0f3e1ce4800845508b620c420c8f9c81a30d4406889e506bb19e463b40d186a60d4424f89c9024603440a1812911b224fc18493131ffd0d561eb9280842b256c073896909e6251c21a84f1129a136c25e835306ae129424b896312a6123410a88c3025208744984347a0364b221a1c82110e50aae07b80ed00610866828845280ff01fc10c83910a6614ac2d682aa84330e44299852b06a60e4c1d483a300fe0862155c35306a20aac7e283af1f850aae1ce83991f950a4e1cf83b507563f12145c393073a3a1a143c67106a20d5c99a42818a1a0a2a123c3a91d15087627f832b1cf108561a98357227903a62fc900681cf03a41a9801f01ce0e440a7815501b214cc295821507460ea41c982198b5a3f7210ac35306a208641c885330a5608547e18f07073a11f47e585af0dde0a742378491271a270a10ac3910a560d4c1a88399075e3afc7e28875082e3f1a073c0e9003e0d4c1a880e703a6083e74183991d09074e1d183931d11039e074801f0756039a082c20f215503fe0c081830ecd01fe07b80f300fd03d62768f93259103a607980f7003e01fe295853307220d4c1a885ad013d007e07f8105003e04e44d9401f820a03d44f180ff043a03a40108019002a007c0e984ef13320a1c436807f002a008400f80191332278c38985390a5603cc87785e90ba2180c7f4407f80fe165c2e886030c4d03d6140810506a60d441ab82150f56074c25e80f51386122c94786c7025224f446a832b02e9074e1a8835703a503d61a8821510da041410e80e90042006400a801f01ea10e44cc85d1011a45dc03f40f5820a0a04228821d062e13b438987030a7214ac1a9824701ea0f5c2f48c790ba2225c7ef847710610a2e1a9835725510a06082850911a9041610e84ed06860a0408280e906a2212c3cf901b08024b2404c85c308721022140c0ff0502212c143c79f203610041f592c885030874276834284030d4c1ab88cd25522372082c21d09da0a4c07f8351109608041b140ff81fe087407484ed06a2041410a884b06860a02082c28b020a087414389b2851703fc21c80e8820b0874276810509f6143c42582898f3e406c855845d1ded0a1e1ae899281ff0a1c10e80e906a60d441ab8fd31f8603fc1e486e91fa211ec4e1848b0a1a278c87786031f9d03fe10e835109da0a2407f84fb2536143a144c21d09da0d4414440ff86a608741a88fc31bb2376c27687130e060d1c27a903909ee143c424884b0f3e406c85584011dee4b24017854d051602742e483e3106203fc31a847708ae1fbc22188b510820df43b7428b9dee42ac22e8992850f08742768105050e0874082828b01320d541558351062e13b427d850f1096406c96490e90b8610241b1c21513250aae276835113420aac2044355843a0d74082428b843a0414074835506c6026421c835d043a0a2a1b1c21d020a13b4143c4010f3e0a1a1aec31709da23a463c85d1096e3e4a1aac21d09da0aae2e192c9114220ac1a1428b851613b4389835109ea0a4c10a884a8527143c27f88c685170d541a8840d13420a2c0858f412156264c3d388a31dee1914149428b86a20d5c252846b13250a2610a828790960d0a082c21d01d20d4c1a8810505030c5c27680210032005400f84392446266210ec21d01d1091e4d980f5133908a64d6849f136d08762138198842b1e7c80d8ca1215506661a88353020b02341e540e9930613b408280e90a1e13fc46240e981d2212a082c98306a60d5c213821511521eac214897101ea06640828977097a129424589870d662314401898e842b109c18b83510f3e406c20092c9013238bc2e1840912e1074e0e98468841f416c96442018f3e406c855845f1ded074e864846a83330d541a8927b080e170c0b6c0991af104e622c845b1a9903d61aa835106ae03d2082c35506a20d5c4be80f589de) (ReplayFast.packedGroup 6 0x37542ae90dd1ca215f40348d1f00023594388870f09961344245847b0102013c4bc88170a8244dc2c48d8b03ae018c65481531a8a0a8c8d44081805638b42ae803500d200947058dd5098613441cf83991952386c01f881508da1bcc06a4035805638b40128e0b1baa132c268803501ce1bb403d848b01020e7c4dd40e7805616c471640819a8a394417982f90452362c16382a3153100e6387870d0b0a1b2a01ac02b1c5a00947058dd50e1a00e423a807b006a362c88b8ab31fc22aba03dc6ed08f6394201ac015005638b403d8e490b0600e423a80251c1637540008d650e221c3c385870d11ca2ac4559913f0a82393c2a1855d1be600d43df8f3b053e1a7c36a8e5080f71c343018ab2807300ac71680251c16375455580391c9215e4027881b0f2201846c5806303821c343068ab280c3132c2688eab0919013e35183811b1601847558d4480730054555802b1c5a00947058dd500023594388870f09961c2c268858311ca2ac489f85411c9e150c2ae8df3009e347c01a88130d46362c7558159092a02043664035807241fc3db80030cb2066a015c0251c16132c38684d1073a03bc724802b1ca2122c23d8603185d00ae6ea80011aca00ac0ec81dd1b161e54654402b804a382c1ce8dd50e1a00d43668d8b205e149401586cf053e0acc03d8fc88057009470580ef1c920e740008d651baa132c2688475091a1a8c0a980e7005632a201ac39d0ae600046b2854b0dae1b9c2d18e4f10c2217c3db90fd006a457c68f814d1a8903be0128e0b073a15cc6ea80011aca1c3c265870d09a203bc6c5858f0386229c15887950dce1b546548e4f08ea07740bd915910ed070e00a870f0e22009470580ef1b16443c2c78187073a165c26584d11ca2122c23d86dd18561bdc81b8567183e37cc22d8d1f00d22aaa077c39d000235942a581d900c603bc728899122b245aa077c063000235940ec839d0ae6152c2c5902f0dae1dc40e1885f053e43f410440e780023594388870b10261edc42e81fb0c3e17ac71f40258002359401280e71c5a07641ab40e7804a01a468f82e11ca237540008d6505d6130c38582f909a2161c89f8e4f053609dc0738df308e2117c5d3891f1f5e156471f86330aaa1b6c4598883047e174c07740e7802a347c0008d651c9e09dc17c82eb05361c4438784c309a215742a0846d08ba247a012c2e11ca2132c17982f909a200946f980e71a8a123c23f838d1b160b1c1518bc507520eac71688111951039e01282e11ca2039c8f38e2c81cf37cc6ea85710dba0dd40a68d1e804b0b8401285950b0e38b407382c5076a0d4a162c2e1004a16542c380e71b160b141a9c3c11951039e7288e2d0dba362c26582f305f213446a2848f058e11fc1518bd70f820d4c37b402585c239440008d65099613440128e2d0a96039c4c8885f0c360f1c6a2848f22960e346c543c785c200940738dd5078232a41628f1b1b150b160008d651ca238b42a589910056218c162919c8783054c6ea40e7804a38b41da83af1952386c03380e6804b1c44387855d004a4292170cdd50e1e1c342c88ecb1a8a0f0471681bf0d9a0b843658d8b08ea017c1e39193053e37540008d651be6155c8d981571a3d0f1e1e08e2d0b222194388870f00ce0094654855d075637ca1e0c591078220a465443c19d9635146ea80011aca00ac0ee8053076a01f43bd861b07821b5c36691151b160a7c8ed43c19d9635140008d6500560ed40ee805300fa0b14431854b0ee20d5e84c8d8a86a71ef468f42e18e1e1c347a14229802a061c388870f073a0e4c7168df30b1215742a042098b161c3c38690570daa11d41c0839d053a38b2073c80705c2392430f8e3e80d3375400a80011aca1c4438784cb098613440ac8ca903ba075c7168d8b030e3aac2c48d450a8244fc2ae8e4f1be611a4068845907563944247847f183d010600a833503e2098c3cc8d4f02c20bec020802300d24ae2025c04b110e47548d340d18b62161404085ac8163063c104407f802a02ac0584021802a159409240198c724bfa00ac015004201fc1a983570032235c24f84a5119a2324286848d07e205241e04019802a008403f857b045213fc00c84e301ce034408590010f3e212c22b850e81a30054010807f078e0f04068457b802a008400c835306ae143424681291ffe404c3fb82d3003115266d0900d1e550d4616491e0804300843fb8019042a0d42010c01900420d4600c801509c60c242a4808d11ba005400c835306a20f2c21386ba8a93263c00c88dd002a101621682808557042c9d44215864e4bd20ccc80105a5006600a854912de01fc4b180190a1a127c4a94019833215244b7870d0032085415590388333066420245698ef601e22a4c8c30e6215a4424900b0a9249722b4c8c30a1615a400a45758eb621622b7c75b07ed15ae0f8825704a1120e2418e508ad3138c2a7c4310a1d1526301896e8a8f14348e8454589c621a229ec4fd162114e619887348a67042c0b4452b9c52075c0ee8f6289eb13d478a43c78a5614f41a883c6845308a42528497138d144e18983310fe5144697b907c89eb3d340ec8f6c89bb0cb45ec44d5a65a4972256c0df01a600c2254c3250d55124e18d924284e30c4c138446789c60d1222bc4310029110e094821c872f0c2c63c4287860a4c4c642428189c6)) (q (ReplayFast.packedGroup 6 0xbcc23189570626061c0c481850862138c1a2884b109a1e7c437816b0c5e18b410185f5026a038c12a44638b2e167c47888ea85e723d44b283150ba6255c2188462848b037c12a418b83160b4c3fb87ff202620ac23388d113ae249c19284ed2732245c12b89048317191c0c3818501e21e540c5875303b623b42eb85970de60b3431b82d3097a14343fb87fd0e4e404c43785c30fbe10c4317418b81be03c429a852d030e06240c581850f2a16ac0ed8d471cba05441798259048a20a2179c70d0a6a14b40c381890a7e062c19c82f304aa0c6c39e82c705a124e61a089318ffe20ac23349279e56234248bc467122d248621884e1203d191e49089571242191c2718869117d24866f2864792d6277c21884e309f60c2432390e6923f0bc4266874e91e31d4c4af48ef8ba200ea3efc7df11a10916122825891db3d7c79a81d71d0123ae0c3818501e2076a2ebc5350a5a06140c381db037e16aa295c31510b6175c89641db8a5638a478981db1e911eee809900b246e48a43dd468b830e061434548e7910e011c23748e589e61cba46fc19f0765237607e80590ebd236e039880691b31abc13582c091af13a41eb84ba882702e4209429d8df60a7438048d58ab6156439348cda2c6084a464c31526b61c620afc15f03ba0bea463cd671ffd23162e88d7891870cd412b870f0e1a15ac38881f1049641740e14581866a07c412581c70e160c742c081dd02be4ada2c0c31d0e160cd40f882fb216e160245dc50d0d661d4c19c874c82a712440a983ce916f0b3c1f348b38a1a22ca45ac30b09c610c435d47eb860a1faa43dc30510f50846000821085170e7c14541d38756074a15ac2ed056922ce0a193028c6313c4318408986360222453c4f327111db62ad876c85d70bbc175489b8bbe32aa44cc30d263506e60bf81b891131c2c6db42b1866a0ac231dc18b0c750e361c683f690f70c8481d4879861e40aa43bc339237512262ac848890e70c1475c42e185960b8217ec2cf26650bae17e82ea90cf1cf48a948658a1a43340fc85ae90c714342d7874c90c31d4c05a423b84761fda42fcd2f1091211e18e85e7232d20a6385929090430ce4180480981a6087a330c3090cc11d1612e8744900713ac94141478a6a14b40a347f389c61fbe18493708fbf24e464289be8faf0c249d447c1830e061487b87bf82b63dda3dbd0e30fd1103e0c381850f6d091606f82570a7614d412280f101ee103a3dbce551d66075c756440f830e06143db87bf117622dc468860708623d842078e908f7f1efc3c989168f7f0c7c79580c720261fdc1a082d522211ede48688bf12ae031c30384311d811e5645b88f10f2710c41404789859a4a9a3bec30909d605a23b8c43505011d9e8d2925c88e70b34239476386120c943aac3f90681114e27683090682114c915473586124aba374c32327311b9e19293988dcb079430387d7109d1b8e9ad884e88a719143fc845305311b561858ca50e2d0ff6270830b07fa211a368c4e11c391b3618486cc8d9f487c8ee925c8d9b13fc271833f25061fdc3ff8099202620ac0bb850f0172109c07c46cb89fa1ce235cc7f70d551a8e7ba8ef905463d32348c7390c42143a345cf151cd2075c7a646378a7614d43a686370e911a0e76884591d9d198696091608c8f0c9419388da8c7b097483246378672185a239c14308e518c633890208c3b1434985461b8eb64202142c28505a5185616290c08c271b0c2bc4609885646da2fec67f239d049612881250495010e2a680428bef0a4c0e985f185163a0a2f5c1330d360cac81345c986ba35546ee429784c60b2414b45b586f610920fcc1f9241916be36186bd01dd168e1859226804307c4010458183e215ac12b802184964114010821e8af71e7c80d92ca88a7042c9d143ed88a60fb22bcc50d0e9115ce3cf901b215640d438b42118422086c180408b88562252042c08b010a008a2b8c72b097a13143a690470565155e4438e350811152e03f92a08a830a64443921289970c7498a8cd12102177407741598b1642042dc81588987160c81840038aae116c001406d80da429a243c5b90b1a03ba241c409035a04d222fc6b52185115e18588fa87e342ac2da8400878f04ec09f807e878318e437186d0802b00549b343b3802a36221cec01519f10e6600a933a8727005481b438d802a4c321bac01522ad0d5e00a8cb486a7005494b42f9802a121a179c01519c90bae00a8d2485c300546f442c5802a32ca04ac01501290ace00a83b2824b00540924231802a08c2158c01518dd08fe00a86b8845300548494209802a49e20eec0152461076600a91188387005488741c1802a43aa0acc01521b503be00a85408047005401140e78a1a1acc3a4406780ce226206ad14505820732040c4fd112e2284805882b0e72188c287407b90023402034c58900c9018602b839f21e5009668b8024809f17dc42b4039a63a1fe201ac6f50b6100ae3038f04804b00046b28dd5004a382c0158e2d006a01a468f804f1be6155c1c98937100a43f40308d8b00c61a8c8b5847500f600e472840619baa0094705802b1c5a00d40348d1f000235940278df30aae0e4c49b880521fa0204654845b09a2130c2358eab00c21e546a28483183d02060008d6503ae3cdc6c58e51037e1b32027c015004a382c0158e2d006a) (q (ReplayFast.packedGroup 6 0x487a352c18b00460dbc2354637818e18da350c5f524691a2e185842b0d151a4630191ae8d17181c44a4683a6b640fa323c3651a924654085871d24a205920b6c26305922a5a05bc365016e191463e8ff70b8605b4878463786960d34284909f02ed005e12b80168c6717442d146158d8e12422d7c79f0ff24d922aac4ed069e0d3438185090976152e40084568a5b042c1fdc08d02b9084e2e892c88403174407a41c5863619cc6e140678b22019a0bec33905ca0b9c163873d04a905ee62b8c6b25d62ec20a4c34d069e1fc2074d1e302c9036e18b8576816f13bc6a68ef70216228479e90ba80c713bc3388ff708d244a422385db01dd013e81e8bad18a61964633404387f6348201fc4fd09fe29b2015c32321cd000e0a4802b01d20d2c37786f50a9616942c285890b0614942b686d700863b947ad8fbf00c611ec8b58813102e41fc42280b71e62000c0278f9f007e20542288212816f018c94a845108b602fc7cf4043829200ac07486f50a9616942c285890b061b5c0bd80b701b63b347738e5700c6075c76487ad055e02fc1378ee108a2010a06dc0db1dc6107475240b782f600ac074834b0dde1bd42c285890b0615b436b817d02fe018c7738ee31dba11ec319916b0aa602da0bec6831da605f4767417b81d205ec03186d708ba052437a85850b06071494a86d70b06161437a80e90292084c2a58fbb04021552109c06304250716031845d038a084e94a8fbb083a036c75d41c580c611740e28029252a3e848c58212838b39fc73988cd22d505ee0a480e90dea1b5c2c485851eba11ec22e87690b0616247ac856d02f6107473280db1d61052637a85891e9a1bd42c28f7501d200ac37786f50dae018c76b8f7308ba4a52015c02b01d205240e2402b80561bd42c28f74838b00ac37a85891e9905f62a9887c805703a41a586ef0dea16142c485830ada1b5c0aa802b1eb207147ae8f5b1cca3c3c23d817c838b160c2c486f5005618547ac402b82aa03a437786f50a9616142c185250ada1b5c2d78d0d038a00ac7dd41c581d2052603186ef0dea160c2b686d722d611ec40b881b108a1e440a486a50a32071431986051f71052607486d70ada160c2c285a50a961bd437781550b5e14b403182a30292048c94a8f03017e116478045af80c60d2c2aa916b08f6204c40b8845009e3cc4319888d029216ba2aace7f03ae3cca027c17f03ae39ec73e86330aaa013c35045af9dea075c73f82a31cb105f63198f3702fa155405bc813102e215c42280b68a5b011c95a40e98dea16bc29685870a961bd47b480e90b063e940eb8f290c2b011c01591c48a5b161c37a852d1ce903a637a85890b0e3d4c2c385830b0a16942a586f50a5a3e940bf86ef0ada39d47d38fa91dbe075c319845d1e5208042378f9d12ea154c07489368403221c015c5a504ae08043a9802a8baf0bb4824452d81e214b22d7c5870b123d4a296c6f50b0e3da2243c7ff10561fdc805832709fa13843488bba840308046f282010b4a16242c18597090e2fac3018a3f2466404445680b910de093c12b86290ba62bba243c5a51676152451f42018b4a16242c185d704022fb45f58be709c228fc27f851f0a1e2bbc4249013063e3cac59d431f86721852100c5d70b4a16242c186370b5e13ec243830b09c2080428f90e713ee0c7c19186151419121e2d784fb0b4a165c52a848716a63ff48fc8f2a890f16942c2858314aa0c942c493950dea14b4243837d05862e6409483051aad18de2eb85a518760c2c2c48583186a138427d851f21ce2c1c18f832316aa185612b90608baf16942188be7186a16be2d285850b12160c6198a5108ae0c94284801d0fee2d3c809939502ea1bd429681290b5d152e2d28583155a2a742eb8ab313da152c27184ff064a2ac46b3939902ee2a0c05c92351e562a222ebc5a5155a10c42d28aad0fe62a7229ec80d0a7916be16184868b0321ac436900b203644722a5c5a50b0a16242c187530af21d243a59395097a0b8c05a872b21021bcc2a5937f1559152e7bb8259042e03c4476453f81c23e22296c5a50b0a161c29687531bca30d429dc93105a506660cc88b08a5b14b452a852d06420c2c1a087ff1056294429ac4e1068914b619082d30fee404c64285090a5a05d48e68c2c8a5b0c2c2848d570252124445a8c28890f16942c28583176a121c5e68a2f25662cc49ca8753179622d45e344cb886a4072243c5a51bca2ed2231c5610b7603ba00bc0170b01057e00b815e881f005c43143c7802e21921ccc0170c29021600b80848727005c1e3438d802e121a1bac0170b5d056600b815886af005c2654353802e152a020c017008101fe00b807e802b005c00a42f3802e0e62170c01707250b1600b838c8573005c1ba42b3802e0d5a158c01706a508fe00b82e08453005c1624209802e22220eec0170565070600b82b08353005c11f418b802e08a20c4c0170411061e00b81dc830b005c4384147802e0702077c01701dd008e00b802281c708440d440cf85721caa00bc017030e033c0c280e309ea14d42968147011a16b20a3c0cf002e1a2a071c0e3019e06140c3801702b6051c73140e3819e005c3e040cf8f2a238a00ecdad1075005e0c588bf01c6062c29d8535002e007430b890d019e031c30380f1081e238a071c18b0c8e095c19c88e311ea) (ReplayFast.packedGroup 6 0x95228ac21512d90dc6184830f05af13c42fe891c800f089c27f84e3000e0dc41a582d686e3085411387c110ad0d2e429880126c90d26094852c800f089c27f8007044e0526271814910960b5e315850e80870c741fb83711a42159c3944007844e13fc271834906960b5c6f88e090c56143c70c884b076e1e7c02180bf02d638f46b18203000e0c741fb87290ace0dc2003c22711fe128c47b4005844e00143ef8227000e12ee271862b0d75019e3398832800f089c00283090fbd00163b4822709fe138c1a7834d000a12ec003810b00ce05a225dc30912c1001e0028769044e13fc271834f069a001c04c816b00cf1e743cf88310ff2019a181c17502520fea003c0050ed2089c4e2849d130a13fc1818853000d0c0e0028769044e271424e898509fe138c1a7834d1002001c424883100cf0b743ca4007844e138c2878427251210a44cf4005844e13fc10a84e3069e0d3400284bb10021e9c003936512d9001e33884f1044e138c3a988611a960b8c1818169021611bc2368563098e1d343a785b903b900163b482270fe6127416b82dd0ce2089c27f8215000a25b44c68007134a0aac6384007842a089c1f685d50b86242418e90e0800b19c422887130a420d2400380050a2a0d2c3a988611a9637c47048e4d05ca0b8c2b1865b21ae220c1c687830e9601e40338ca68fe7089c3c989508ed3089c36b87690fe520ce18d82968ed3089c27f84e30ed225441848325067e4a0c3fc87ff0132129c3cf882b12f605a4287810b084e4a243f489948ed3127c1134215844e0d3c1a692810ff2085411384fd09c60d3c1a692811096143c3d588a90ed22302411c64527351de627881470e4d1ab608583ac846308c4161462b8862089a2ddc26b2411155635b86ad01dd12160858630844f25641138de513c1089e4ac85bb1362089c4e0848509362742242c8d3064a089c4e085050b7626c42aa89d90ea6121449d81c5124a4a2c3ce879f20261fe40ba8f2b10da2462242c4850aaa27643a982271382234c2dd89b12692249433982cf0df5121611389c111a614141a7834b0d1e1ad4242893a8b7715544ec85bb13a22564430831d120e1d4c33884f122f6249411389c111a60c94143893b0bb2246439688888b77234c4ac822713820c942dd83f3127516ee2aa89d90b76022449245bb8aaa276427885bb0c8a2564187862b02520cdc19282271382141419f87f70ff21ff4809879f0f923cac0bb89190172005c483893513361cb43bc817d0e5e229c2ed82290feb410c16387d384d60aca3bcc1af11e61d1e2cf818f03bd1cb6278872b0e4e0b942f085db04520e642a882b28c57089c4e083251ab516ee4ac8309044e270428088d3064a355c47d847f10f91306046836508c310e41e943f3861235721f7c4eb014a0c9494142278a1a089c4ac830907de43341f943ef8aaa27641f78645098219ec33e846089830fbc260895906120acc1f944c18c8a15544ec86690cd611864d8892509ce118441987a725150fbe46984c10bea15544ec89590612089c19288fb0fee1fe4809879f07de26c4273928b2506249404c85bf0b76241c3e1899b11ca178415988348b7715544ec85bb106916fe2258d148b77095c82282fb0bc60be21f7c7fd10de15544ec83ef0ea62744278872f0b8618ac314859d13024654215899a898317d42aa89d912b20d2c1a6831b063a249448388d3064a12a43e187f70ff2266c412879f251626c48ca89810a1210bc20f43f39232223c3fb90131e56234a1f7c2270a1a1d344ac88d306724acc48c42098e1a1d3c48f82e3041213642dd9080844f1b1c49d86b313a21af4361855513b20d241a688711362139c260911f044e0dd41f78925063643540c48863120e1ca427983130b86266c05283f322a2208a1f7c4e7061e097432a81150ef21182113d11f1362139c49d89d1044e2494141c25d23c9089e30789190b7e16e43a3855513b21c341a4834d0636218c394872d098a266c180842b044e241c18980a50baa0fbc3e99246844f0a0c11380eb21f1130643889b109ce1b1c49d855513b225641848321111a1304279899b05a64a0c3e187f90132241c3cf928b02d2249408587f503ea17742e047f5863a1b0c1ba81890bc606843fa488d8aaa27644ac86b313a221c44d886c712761b0c34788b106ea0c8416987f90f3e4a2c49280150bc2178c44648b1864215544ec82d30ff21e7c9458925063621f4322872f0bba176c446c90711131f0c4cd487d8ff61dcc370859f11e521c6363893b0aaa2764286895906421acc27884450d7a1b0c469887110c6447c174831d250e241c0a383750f861c9c2f0899a90e31a3c363893b0aaa27644ac830911f61fdc809832109e214247958177123202e419c85fd246a249448387eb0f8606bc4cd8255078e0b9c453455591a615544ac486d867204a41928253138204cc49d83e32672249211cc607065e08e238bc6db0e2d11861a4834f022a1182432c439251120d67958918890b04cc64288350909218e39e815890af2584252894a87db0d241a684df086a0fb43f4440786ca10e47fb84069053174c46448158ca21b52406c4bd0e991fce3f989c5094a26aa3f9c49f092e26d23efc951092e252a379c6f30e711f063a9896c8f2b0cfc4b0479182524b3a31bc32f0c6d1da692e86f3882e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x225c809923705ae487a1a6c4f1251a0d324c5c5d513152636871834493170c1c3e182db0b1d26268669121049d1b3e8059013246e1b3c0948d9c930f0cd488949858196033401149838596010249ec2e320b1197619c850d24d61d3435e86110e1607c412b831d11e6215432e48f3863a0ce412b81f11a9e23cc262801305f6170c05790090e5e02540d0866b056523ce19c825703e224f48ea9009015e068447947c181721f020acc31709be05621b4c36908dd26062e880da92a70ca40d893408b1f24d405291648917221c784846a85bb209480983d7083e0de42458491087a04a441882dd02e907462c781d0926f061c42a8225044607d40ec81a301dd235e27f834e8f7b13ec3f4404980921ef21f9c32b07e5101e277840681f71c0c46b40e38aca038a02fc05f01f51f0621489528d631d4c358412182421f02357c325126d16ee35785ba8af70c5c2bd45718ea615c24bec3251aad03ee2bf80fa87f30c5c1fc4041863201024bdc437183925e61918327064a286a3d2c7a5099125de214842d17c125d618d81890e5525ce2e8932092e31d4c0734947865e251a4b7c5d1177525b618c87b892d70c6c33e87288cef199c33b80ee8f73406c3dc4969a39216c24b3c31711d125963c481d48f7347643dc494589be25124b1c4e30a791e6e6aa879b04412586277836d08d5254e27d91b6892b143439e84948e4307244a943df8e4217741ef4615a3e607540a18614874b11141d2495f8ab24a7a4adc50d1c1d25661e883cb0aba44024abcd91273d254e36482c28f7b3fec3de872e8bd308944a885e883af04d473b81d71ea9134626984d082a70e0c0a986fe92a308942b2821e89a313449808300929b4434945494b876a0ea47424947818e23d24a2c4350a71225618b88949287300c2528c1490bf217c1a245fd89e217f249fc855272d24f628685dd0bc60be41ba90cc9277048c8e442ab86120aaa497c73d125d01c6222848b00e2454a49bc327064228f2498c4f3002924be44d837492574e9c9454927a0f60d12492c2b3078d24763ae8e5e9233465486491c8922f15e4515490f8ebe1e12486ca4325162872403c48f09160504403490998064a2c5c7490797c64a2c5c0454b8a96214a482cc03171e4bac60b48ff86464ce2464c8c9015a008a410c70d03e2208247bc3252671011e1128223008e076247ac4ff26a923ce17c809491e32d142528b3e91d723ac5c58c130cb22ffa475d12b171a193c5c248e7a37a426423948e3864e43922f2c4bf23bd177e2f285df01dd2326464802291bb19cc6a948d3812e08341ee855491a316942d380ee919b0db49cf48c983b2412a225c44b0c8523060a183509107050444148bf860a439a458cbf717de23e45c1488d948612945244889888a13bc2d44883827a008a43fc4a51801210e6a592dd0bb606a205ac31d01691ac666881dc8c9307749ca42058f9e0c1419181e5040a4c72220c10f0ede148c32484410d26210a1abc75319a20d5c98a82b30d624e5243ec75306ad21c609b886da26e002a42bc607224d21562f185dd01dd210627e86128b9b166c2e6862e907f181c304483590a601ee182807a856f0adc31f91b890670c3c0b547df8b8636423e0c36f08dd0a9e0dc82a68ed71dac3ef47b98f3e1ee23d4d03f0f523caa32fc65f10fe1f023f9c70f216d001600288dc87e300141f840fb800a03ea325c0050c951fbe00292ba837300140dc400b800a002a3b7c0050edd1d7e002875e8fbf00144204523800a148a3e0c005107d1e5600288548ed700143b54765800a1d921eac3d508151cce18a8cb88c170c2c191833b0ff21c0c2e981e51132232a2bec60b0e6615f420f4769884e02da3a0c31111d11b9e82c884a8d77402c6ff465b909e40a435546378a12181c0638f2b213a1822315c2cf1abd184e19390031621160621785a11ff902062c080810c5115e621887ee8aef10c487345358ff2115a296c0bd07de212a290c05901760fbe3cf901b07dd11961978431018e119228ac5d3062a10c42bb44bb864a4054795448789da1b9a20cc84f114220ac29a43ef800a0c5c27690ab02d631e407e802f23d50fb60d28f6511cd0dc6243936c869f10643f442d7800a194402c903f1a9a228407e81110eee04dc20090970f2d089e2ce842f1ff908561b38ff0841313bc03f836f217505663ce8849112e1004717850e800b001446082d31262089a0a4c4fb11d1001600281490e061454429880105a6259a0a4c22709fe0522003c84b0a9d00160028007088a13c416b82150a1a0d34946834f0e5619a40ac85790c2608220acc159071a122a1a7c50d05c60ba43a79287081d0d36286844509e21c2c39390810cf60b8c174840f250a1d3a10ac00705ae13c4002822709fe08541b889e7094e26341a6810b1a9226941a7908112da0c741f78908869f089c2e183ec869b085442c892b061e089c271834f069a05a43ce879f10621fe416e833f12d90dc610a800710b224ac1878005044e18c44b6810b064a4ea216bc2d7000a001c1b884ba8a2b119c11344bb8976089a16bc005000e0dc4113851505ae22cc497825d0862001400384f1116624bc195850d088a089c27f84e30a1e0874424884b0252404c3f3879f22a605dc0b4868f0e821cf435e86c30172042c153846d035e18dc33d890f05d6) (ReplayFast.packedGroup 6 0x1974051879d202605d40bb80b5825202e4247873d2469028e278830f063a0eb40b5810b013211b438e9044801f003c53d93450a1218dc4df8b79164a02d40ce8bdf137e2c941ef831d0c6e2de412b89bf164a18dc5bc842b13ba0c24275833f100625f43fc809901460274097812b0f3e2074822875f0efa170c3c791a124410f7e1f989c518c5067612b8017047e02e45d8817720261fdc99c40b5937e2c9418e8a7b0c6e2de412b81f1085627749a2830909d61d6c63480b517be27641698c63100625f43fc809901460274097812b0f3e1f8440e9045043e1d7c3be85c3031a1e3c085922106b24684141924b18ae19142789084816b095c29f8016801f1664184800f033a1d4c05a8a6706ae2894945879f0ff206ac4e543578ea6135c33982cf0bba1ac437d419d88560f5c18e830909d61c2c53b819d142a0ce40f88257095a337c51b833f10061fdc3fc8099104a1f9c3cf881d208a087c17d877d0422042c12d835714de23cc2688a25251619744c18a6686af095c0f883390a021a6c9a981af063e104c125419d88560c24303832306821ff4437904113dd003e2cc800f0ea606740d5c33906ae12f4935874d0c1e1ac20cec753016a13ac0ce81ab12e2143412986b30bea0bb431b842b0a122d9416e879d0efa4a2c08588b7165906ae3a980b50c6e2db459b8b65190a4d243d58b2d0f3e15c4167877d05da042c1f3419d8ea645d435a868d059a12f443e85830dfd003e2cc800f033a095c28481f106720c9418e870b10064d9404c87f7208a087c4a882fb202608440bb80b9024a18fc40680ce833b003c192859903f60c240ce8e5f0cdd003e1928599063a1c2c2e681f104ae12b44018099208a0bec10f895110421c9428688f326020f7c00781aa8e4b10ac28483d704ae07c419c8325063a0c24275880326ca25f404c87f70ff2411417d8951202620943cf881d104205dc3be80b9021648d409285f505f2190420f898308fa1752256c25703e20ce418e801701a60334256904512a21fcc42a82b303920c7a2e6c3250b3207ec1848725033b1d9428686370856142448a8b75166e0b4c3fc87fd0ff6200c4be879f0f9221bc3b980a3013a04a4097812b0efa1d7c085878f0f6a204c08b8a8b0b3e1734882819d10bb0a8c0ef481396ea0b4c3fd87730ff21f84184826f137213c4222915308da1a3c32286e12496167c42e47658c6e276c5b647258cde22cc0b68725137119be31b8b6d0c6e2dd448a850908560c94184880326ca25f4051809d0ff21ff43fd8131025a1d7c3b7879f10de1dcc3c7877d0cde126c08b466f96ea24543378a8a869b11141a6459993ca16644e1881324e61d924e1c9bf13fd20e6159926a902726fc31b8ada8ecb262c4ff8b1b0c6e2b6c2dd89d28b33279418489e31316270c4ff8509120611d472f850d064a0f5c31b842b15da2b6c1698339266e1fdc3fc87fb100625f43a685f5104a1e7c3b980a3013a04a4097812b0d1e107c3be87650216204c41c8599220a27a24f1c9bf1641270e4c589ff1642278c5718859138527963a9830909d6262c4ff850912062c84192863715b6279428689e715da0b4c3fb87f90ff6200c4be879f0ee6028c04e8129025e04ac3be8765021620e44f489ed0d1e44142cf8a8493db143421590cd0bea0b724f4c475162613c4222915308da1a3c32286e10b3a12aa4f3c8b302da2c4c4db8ae293cb262c4ff875316422c6c4eb89e315c602244e1c3251386200a4f1c98b163610ac19289030a120c24401936512fa028c04e87fd0ff604c4096886f0ee61dbc542866f8b3e060c31685ff0bf2192a2ddd1750d6a1a3416684c7097a184430785bb01de19bc97c872693c30c5c32c928b20b61c6a4e2c2d30ff21e7c3be928b021618c462b49b9942a2d9459689b78b5e4a2a392c95b0bea05b4459830906460d043fc87fd0f3e21bc4dc877d138a1c94549928b15851c962cf89b6897f12fc2ee88550e4a1ac432149df86120a1c3e58a6693b72cdc1f98a1493b329ec1f98bde93af27fc4e9c3f315d927460528af6939b23ec4e5c33f064628524e4cff9136616aa4e3cf6d01ee3eb24e2cbad022a314a0c1c47f0dc106060c081830fd91756625928b1751163e49a87a30fa20c4c38585d513162a8408080b10b1e261e5c481e30636261a4e1c0a516422c6c24d8b129383180c26a4219864e08648fd45738a0249c21c3c3170ae501b6036838680730c8c12e8039258926fe27585d5014a24d47da801e9377095c82249b989d64dba4dbc62907d241024dac379083d26ce18e85e30ab61cba127cfcb07563a3a036c06d049d26c638e8cad10a917c614985f08b1b39bc1d58f7a849f163484c824e935b0f4c2c383ca9357167c65845998b3216741c049a981fa0fc24d3c31904ae269682c85349347194489a49a18a12381a4cfc3370ea231cc16348a5886222924cecda11679266e0fb802285970b2c6954999926a2bba4cad10b26c5211621a8845069d260e27885c30e3a48841ac8470928f23a457d48458baa41ca2b8c3190e1a1d4c33984d719a217742b844298852251a17fc1f7130d0b7e182818f248a0b7c13c400b908a002a11fc23f05fe260a38bc30b064e4db481187f92016406c38b923a93270c9c1928a628f4b1e94680499186420c94518498f97ee106457842d7a07e)) (q (ReplayFast.packedGroup 6 0x62c03f904a84d717645b24119864a1aac007810b064a0c243fb87f920261e7c6fb8175025209ac19b84f30246046416490532416164c35f88630d76113c84080150e7e0f6444846cf97522eb4549859f04424b6c0c142c18bb22db2135c00f04d61fdc80983250612042c3fc879f1bee05dc05c817502523c24279815704621f8419b86cf05824c1c12d82f504d201fc825818b0e361c766f68ba28e3709f413c818f1596195456146cf864a13cc18486c510c61aec0fc872f030a4e740748099233d09ae19287f720260c2408587f90f3e37dc0ba812902ae05dc3f0826b0c6908c619b87530d6a370c46c868d04624202135c3370216003c36782c10586096c135827904fa063c32288e51b86176c2f080ef0b1209648678aca8d9f0cdc08584f310c61aec397864504fa096c15e86d304b23dc420e8f688d77176c2f082288d630c1c8028bb08cdf0c1c3e2464b8bb22cda31fc5d916e918d62ec8b2c8c671784498458f885e18ba2a9c3e1001d150e0f292c5257e4912274d0af14f50d361a68b3689b70d345b6448f90c61d32246d1b5058d1216994928b221a2cda1b0cb79129a315a1a6cdad13990be617682d585ea099c09242a784de3a7213dcbc7026630a211dc23b067d003e007820b14ba311c13d8bf3064a0c2c153825709da0d044d3922b0ff22e7432286590f3e4b0461e81690f5a31ea153cbf3003a2d6a13dcbf3064a311c32d8b0a8417003c52e800f17e6082c0f68c4884bf142c348420b801e082c5f983250e160c2412f84ad0342095c5e78c450a1234041f9897d0fee310c09490130fce19744798177173a02e413d425fa5662d6a105c00f17e62c2c1838325132e12a43fb87f90ffa1fec809879f10de1dcc105833904be14240bb8175017a0a9c5e78c85188622ec2869337188a1d34307868f081e150c1a68c3d09ce4a2c0b58169173a0284882800512d6167c2ce87b5100a15942b1819b06c23ce2153c3070b76397c6228c431572167c11081830b86191439384db09e244bc0b48c3d0d1e441212fc20b001e2fcc58584a90ff61dcc3fe886f0f921fe43cf87f720260c1c19289970ea6311412f8bcf190a310c55c859f0a1205dc0ba80c3017a08842e381b7173a17f461e84e702d605a4101848e836f1ff43e487f90fc20c1c0c7825d03be21ec13c81b70fde192a13dc50d0506097461e88671311097e3a98c4509521fec3b987fd10de1f243fb9013064a2ae42cf850902ee05d405c82210b86097c5ce816d0112310c24d8c3c84bf04a43a98c450206063c61e81df09e222cc0d78c4302fa4b640c142218b3e47d420b86288417003c5f98b0b09762d6a0dac7ef0a46192c12f827a83670c9401c825d021a1fbc38382a70d32148a007c221148e003c0d98221181e0c5c2e884e9138102c6080870b0162261c10541b3801e088452382d50aa60be412b84eb0a161c140da8bbd1e7e30140d9879d090a2e243339233115222b445787750f6248dc09483d70856180c3f8841f087a0de4248848d0d6e12f449f4485a5160eb42428bfc8aa7291c550850b0e621d6c606859f0aa60c740f88257036a2ef445586450e561ca427885e317fa011422e84591c82055c7754553981a13ac5238af713a24e442c7879d24222ef217cc9bf15ed0b561108a470c6e2d0a110cde5001d07b628583090d2106d674b801683671aec367410386121f2a019c3090c25007e303842b07ae174427487030a120cbc3048fd7104e20b416a81eb03da207480d87f10f661f7400f92210e3605e411b80330aa618d408181b3036a1daa0d5c83f21364bb20d0c7530355025618e81f10442411419c870d1a9e068404a86110c1e0be426280148b771d4c2dd45cd866e4c222ccc04f24dd14fe0418022833b0c940ce438d892217941c69080891f217488244138a120f9e063883e83a30cdc858920b03a21d42154c59f2209008608c811f0045003e0078021181e291c60884ed0c6e26fc215850916862bdc12b82a9177a0cac18b85d118f2225c44f901310de05dc05c908924690aa660789bf15ee1744009870d0f322e244f08bfd1166301421583d7062e1c0c63c80f5112e2274450835910621dcc3bb843d21562a8408582a907bf1ad4237846b056212f486642a9981a19442cf84790dc1008600782a909d6008453c935b12e5008627583250c6e0f7c010863318d50086284802107ce104c12b8325061213ac19f88030fee1fe404c90130f3e406c17d81770efa25cc05c810b175e48d431582f888270c9418484eb067e25f43fb87f90252404c3cf901b251625cc62a8bdd0c3a4bf21f3c33904ae07c4192830909d61d7419f88030fee1fe404c9013203605dc4b980b917ba48d412583f30c1e06bc630850d081e1d344a8868f06321fac5d7402187ce0b3428486b50672095c1928309067e200c4be87f7013204a480988d9058205dc17280b9004248d21f3c325061213ac1a0850908560c943fb87f90ffa404c80d886f02ee25cc05c8acd18ce26ac91a43df864a13ac3198b76855333f427589c3064a26fc2d18b22801f003c5238c1109d618dc4df850916862bdc256831d177a0aa4606875310c20d5c9398bfd17124d2460242a9863a1c2c1ef8b8911e6301424d869b17fa48b42e18aa10202208412d82a887bf0cac12b8283078a2ff460284450a1a) (q (ReplayFast.packedGroup 6 0x1fe4809879f032600e465e41938a1a11140cb810b02d212cc0ba81290325065e22284f308da2584334892480730c9419d87f90f3e00e438d8bac80730c9419d80bd01861ff4437803917462f4c4d78ac30b3e08842e381b680730c9419d87f7202614240ba80bd01861fec3b987fd10de1fe43cf928b09ce00e449181690226065c5494193a2a61af449281898cf6233200ac4f312b61b1c30786110326098c0c48015089617844924193864a1aac3fb9013197a0c9472f86ab0fee404c36388bb08ea22cc0a18509018602f40ba86ab0ffa21bc3e487f90fc21e7c14f803917462b0c629818f01720ce42cf822103be170c0d782c702fa096c99588e480734a2c2738923250605a4050810f10e1002e03c8325001e13cc184800b00721d4c8bd863504a60b8c19d88610ff24bbc1354039864a00e43558cef0fed00e601c863f0bfa09ac27383250d561fe43cf816902261fec3b987fd10de1f243fb80bd0b260d340c98509018625f454581978b3e088488285c70b9e1a641508440832717f413584e70f3e05a408781130faa404c05e859301821dbc0cb8175097208b4130852f0b3e254c0d885fb0c02077c0c98522832f139c3cf816902261f542c9852f0b3e254c0d891050bf618040ef82a10326110201cc32506761fdc8098cbd064a0cec3fd87730ff21f843cf87f70fce1434279863f0b2618d405e928b069a09ac12e844502e2042c08891c908da191492581fd032e030401c8709036507f6284897d0252454c34792e1169d05c63f0879f02d2059413c827d096a080c0fe8898801701e4184816d064a1aac3fb87d52026256c2fa86c70a1a002c0b891270252454c4dc400b864a1aac3fc879f0fee1f544ad85f50d8e0a7c28684750e6222cc0a189b903ca08d405d80c1133e05fc12d87ed097212d4383825912fa05a40b58daf01fa02842bf800b0d5108c63358649056642c40fc81c903110646396812902fa08c4453904322860aca08cc33702161c7413f82e505ce191412a87271f0a05f40a682be80f3003c2798309023201e40c8917b04f50a8e80a8176852f40540ba427b8a120c6c192800f09e60cec3fb87f90ffa1fec809879f0f9221bc3b986bf197a05d413d864b09ce05a40b593190b3e088488285c304061cbc0ef86450546060c5ea427b9b6648b416084f704f50646192800f06761fdc3fc90130f3e1ca4945844f0572192c284897d02520b4416083fb04f616c421789c681ab229c279870b0c1e184443182b305e6051c22385510e86239423882f7055901e608c800f061201e418d832506761fdc80980d50a1205d4094829706a219f432440d58fee404c19282c91342098c18d83372336414c00680d480f31424192830906763544192800f00f20c2419d87f7202632f405c87fb0ee61ff443787c90ff21e7c15c811909e604a402c858f0baa2ea45d68923152604b405e82210b3e170c0c186450e4e05f40d781df0322080c3af939102ca1e3c27381168bab02e41728129001e0ae419b86cf0cc6175456382c10442063c0ef85c3035e035c0be82c70d8a1de2367c2e705ca0ae419b8acb2516063c62982c103be06bc0be82c704aa1cb4362860f028d198e05c82e50252003c19b84f30cc6167c0c7818303be19140d7817d058e1aec39346638572126c56182c10306191463884a11559163e192800f00f20c2419d87f7202632f405c87fb0ee61ff443782b909e61b3c094832506120cec3fd87730ffa21bc3e487f90fc21f3c3cf87f72026003c03c82b9053e046427986630b1e26f42ea8ac70582142438e818f03c205dc088810d00a64a6405e886c8cc70ae419b8acb2516063c62988a70582077c0d787f50c9313cc43181f90451163e09482b9066e126c118858f0b3e063c0c181df0c8a06bc4729043058e17843e9458f95860b040c1864518e2239455684f78b86163a160c59709820022118c4f30d8a218c35d81f90e5e19140a381830b3e2b0a03cc337064a003c279830906761fdc80980790ea61ad48ba84f7059a05d409492cf046101e631a832506120cec3fb901300f205d428282c080f30c94184833b0fee404c160863f192a0c94184833b017a01642c982c10ffa1f2408c8649022200143bd852f0b3e063c0f084a100f1192612c852f0b3e4cfc7618ed88b27176448a452f8bb22a2a08cc325061204642c986ab02161fe43cf816909ce048c32542b986721d4c96b852f05720b9432482b303f203ba324c7530cc6435a2c9c1190612003c2c9810b064a0cec3fb87f920261e7c6fb81750e521c943a992d70a5e0594945809902ae4b5c39e86490ba91cf696b813317a6192633892cd080e16b2297c52f0c221922392c32506120cec3fb90130e52042c3fc879f1bee05dc0ba87fd10de1f84007816909ce192c0ab86bf0e4a167c110818f04fe3c242e18f151e5a191407b8c7d0b611ca69a18b7e8e4b2b1c0998a9a8e3b0b7c96d827e8d7f2f6c6428c5e8c972f4c1f98c4a8b270c9419d87f7089f404c1608c850c95046619286ab0b260c24085800f02320c6c3fc879f0fee404c1928df702ee05d417380b90b7604a43fe87c905ca055c08583091f0e49040d7844f0e3a1afc38dd28b18a51afe94587471585164e08c82e5064a1aac19282c10a0a1fdc809817502520cdc0ab82bd0da6096498b444f8236) (ReplayFast.packedGroup 6 0x304405882e502ca1c8c38f81b324ea06940d38f090f3a0044006835325162ff20b2c2cd066a0ae4608850b0666059496b8bfd25161e748098175025223647c381c1048607e20d9c00f05723044391871f24ea1e749458bfd0336065e5f380f7032710bc09a40b1857230445c49275059a0cd4550818f061a1e743e6928b17fa19c487088a70b86176c0588207035202640f186fd080e37842618244831311140c4850d078e249435e8669002906460058c0d17122a840c7819717fa064c0058aa1171230342cf818f0322003c0ad815703662f9c2d89069035a16320d9c43906ca31c44d683d30cf616aa0c9c00b0325066e21c8c7c83273034550859f001e03ac07b8195026a064c217815725122f9a0cbc655022a4a2c837827e832b06b4929939c832703dc06f8ea9026a3cb420b84150b623cbc794913907724e720c8cf6d1d863c52096c43901f103a600585d91685017e2ec8a468017002c02f81970aa62c2c18489ff01d2097c59240e993fe2bb419089d71a022c6c3fb87f90072404c3cf8ae303264b4202fc00b0612017c8028b2480bf002c0cb8553161603a402f8ae281d3002c2a98b0b032e0ae4590830913fe0c9419f87f90f3e4a2c58985090fee404c0bb80bd018602e43fd87730ffa1f244be890313ce2c6c54282c1025a060c3228191035e077c0ca82770ebe47a40744197801605f656d832306124ac44ff4119831e27ba06ac31b272e186a069c42f0b69017e27982c904c6344418d83390cfa08c202dc43906ca3fc2005c05b001613a202dc00b001e0c2402d82b914ee017c069803904f229ba069c2b914ee337c35587f9146e289412e828302e2299c08580d3032e29ba069ca25146e29dc34d8873094204a4528807985a20fea02fc00b001e016c15c8a7700be00e44598a2514ce479416c810280bf002c007805b057229dc537805f0112095202fc05b0612002c537800f057229dc2798a2509360b4c53387f90ffa1f3c3f087c910de017c06580cd031601e41c9813b0046021c1b7804d24a603840d94079819a032c0c582b914ee233c27989ef0582063c0ef81e100aa01e42e180d301c248540d94079831e4c9c922924d05be07a40f386530369017e005800f00b60ae453b8a2505a61ff443787c90ff21f843e78a6f0936299c27989ef0582063c0ef805f072604ec09f8079036610e45288ea10b620dec07b8f7c80f3170c929822102a23aa202fc1af057208ac279805f023201e40be88a701aa1924821407981ae1cb43bc867b0c220e6202fc18f0b861aec9299245044249340f48ea71d5e194c02f405b8016003c2798309036e233c50a832303ca01e4137917b02da17f453b8a3714ce340430384e725061fdc04d87d50336215c02d823480f306dc1018cd50016003c1848a25146e097419d87f90ffa1e7c0b8886f2516042c533863100f1066e19186ab0fee1f540f282350376254c3fe886f0ff21f3c3cf84e7250605a4050810f0ebe1ed40cd85c70b9e06e4130844083374914314859b033506de005800f09e606dc8bd8a6f14ee09e62508a511b660952135cd8d2489095624d8a66836f002c0078309040633540db822d14de28944ef8a36845b1d4c96b88610ce2352c17282e321ae176c0ee80ef0e96160c37b41b799aa06dc19d42038016003c2798337142a289419181e504061d4c35a868d059a05942fa8a6725161e743ea8235035e0afc172908123021bfa101c00b142a0c2400792c5036f1fe43fe886f00f31e7c50a8a2514ee01e4945860714ce06dc0fec42708723ff42ce8a50836f02640db85c3040610242418365085e29420dbc2c10c5106ce204840b06de0f6c011400b8a120c248028325001e002c0db86ab0fee404c0ba81290ff21e7c0d983090bfa315c273816902d6042c04c81fd059e19cc0ae829901e6155a0fec325001e13cc35587f7202605dc3fe886f06361d6c63490810b86088456741b78a120c2480281b30016003c1848bb103fa06dc5ef41fd93ba0c94279825d06761fdc3fc87fd0ff6404c3cf817110de1dcc0bb81752516042c02c8c570c6247242228c69186a11b4217859d017a1914316862f0fde1b842ff85f90b9e1a4c29141b797620c942798309136e315c56784452672063c24587f90f3e06dc47381650872191a0dbc75b05823cd47a4815712d106ce0d9800b064a003c279830903fa06dc35587f7202605d4094900518c632145ef83350592098c1a890531a220724339888a83fb142c96f41b78366002c192800f036e02e415141b7861240143588325061208b419a89b718ae06dc16686ab03fa1fdc3fe84270872404c3e4886f186a05d40948acf031e16840ef862d035e17d486241b7845a0cd419286ab0ffa1fec4be87c90ee606da0fec22d066a0c9435587f70ff21ff43fd90130f3e1f24437877302ea4a2c62b8acf031e06dc166867103fa101c61a842f0b4241d424141b78eb60b040db422d98c62ec4102c28717bd07f604c80eb054d06de09484f318c631a45678183031e19140ef81e10e4e1cac0d780770bc2494c17282bd058e35640ed41b3801617643374165859a4b5c42140798f3e4e440b284b5040900568ca8806801701e4007800b002a00e601c85db0bc224941ba866b0b7d00e6279937501ae24c433e8611078d00561848015117611d4192833b0fee)))) (q (q (ReplayFast.packedGroup 6 0x2b645698ad712762b52136c26111e209ac49d8b3a84d3023c1f7423189c2282c50b8717143608c424f84a7142628340b689191412283c190896e846308c450b425589fe404c80586f2848b091412a826916f6127c5b8426989fe09b424f849d092e2d445b38db301122d741348b3884db09ac5b784a7094a2d345b18db30f6e2d62135cb45093e2d02134c4df044f10d41134255942e127c5094245848a13fc12a8b7b168e129c2528b5316d224ec3db8b5e84cb0b240a186c9058616542484261967a0d3c568425f90d22d2212ac5fd049f10c412782811689093e2528281167d091650b8a190bfa08c62528a10844f04cc10e4221862614ca0dec1bd046d082e320826c8407100496480990fbd07fe132849f093a2fa20fed01b0f3e0c5c20090ab0e32026408585c30a8107e6216938483eb10e405b41e98f9e09aa0f3c307229d07860f9904a83bf10c401541d186460c2449c41c3859e19e417e939b0e021bec133925883770c1c30941b98cf238920dbc4f30925065e0fd8f9524a64cf200ac50d0a521acc1588014832b0cbc8fb418389da1c0c35c803b03fe4a0a093c4ef0d49046609a92530905003e08c818304ae2d0c523800b181e003c2e18194801f060c07b800f23a61eb408c82571686291c5c4800b181e3cac3d5879f2036049c43c8365032d065679583470f55060e08c8b8915ee2a840c7800f01d603dc0ca8135085e060c5f341b5866e1ad416681b382764b8a0c1c00b181e2bdc2e98b89062206445fe812720b6060a0c9c50502cb0c9441d87f70ff2404c0bb852102e9046608c800b03262b8c12b81648327046451283250016196c5d74119801604641828a79064a0cf43fb90130326095c7958b76834b0b340ae41938232002c53c800b060a0c9419e8b23159a063c3fc879f25163154005800f032a03ac07b8135085e30cc0c8d0f106ca0f6420491bf080d03fe16987f90fee404c381830501fe196c0d289fe8233046412b8d330232003c12b830506821fe480d88f90ffa21bc3cf87f70faa07ec38183e101fe4b2477b8401215617142e5864d005e043413a87ed0122029c3c2875f0f2a07bc0de8601046e03040c889ee8233064c18282db064a27fc08c82d30ba64b0a0c9c30506821fe480d88f90fc21f3c00781ad13fe27bc08c8a670ba6232c16f8645021631c40ca80f7032629420d6c3050e06069e1a087f901fe1fdc80986e3034b14240ba8177033b02f402c83ee8323285453392c91dee170c322819b0b0229420c1c6591a3105c60b8894b049d05c61d183af07623a1a08cc11913fd017e57b805f168505965d78b2d17120074512404f809e3f02089c2ef03ea103a084c70b04ae005c3cc80cd02bd040e26284cd091e247a005c1090226082c005831d0bce438446e800b063a02cc2f389bb02ca15245a18b2d02062d920b2ca47144a299c081c3270205049e5fe928b1711044e0848731001615bc10541098212044c60841098212044c0058713210e0fdc10541098416044c608800b1aa613cc05985e7063a26ec1fb8c0d168604245de8127245a19f45fe8aa1148e06c419486070a12031c24d8237180a1f6c3ea892f0f6221ac0bc90410252109c6d2412780160c742f380b313762d0c08484f30c0e2ef4606800b05a22a840d8859f1f6226cc88091731eb1042600583f7063a179c05989bb168613cc3038c0d1aa61c2c0848337148e059404482c90cd619f4550859f02e2145c0f1812682e30cdc26689c903a23e14710416580160c742f380b313762d0c5238165108e078c8d6416580160c742f380b313762d0c52380b3273a46b43d68cd682270594005831d0226082c46e80b30bce354c1fb90e1137619143a98c5714f612145d8411382ca082c005831d0166179c4dd83f71aa613cc3ad8309022629dc50a888f0ffa21bc11381fd14a2474c205856706ce0d941ed8a67093629bc49788830419044e184800b07ee1d6c18e80b30bce26ec1f08cdf03f64acc48a89db0a120b4c26d897d0fee1fe409490130f3e05dc05e817116ca139c9b78169022600148f441718a1a0b148a9416582ca002c18e820b11ba179c1fb90e10ea629ec5d88509033a0d820b2c1650612002c6348a77095a0c949588b7482cb002c36b81650416354c1fb800b0eb612b4084c95b02da22cc08441658416002c1fb86d70eb612b42f3830902ca29bc50a832306821ff4437822703fa29448e9836504a9059600583f70dae1d6c2568d530c8a4acc5b681650112126c5b2416596da142436b8309137227344be87fb0ee60b040c141098d120e2430b40e98a923042058c5bd0385027e134811b0211002e0058af7013e002c523409f813e002c074800f09e60594167867305724e5c6888c110b86176c2f08263177a3cfc60285550dfa165c058416580162a840078c0d0b3e059401c8c0509362ff46d984a117cd05962798c1101aa170c058c6030ecd027e0058a47032203a4005800f17120ae41868c110666142c550818f013e2ef412e8745180a4c145fe86710c6246540858be702e2180c2d088a90f561f1c39d932503bd027e005800f066a02c40d982e5254605940d69179034a069c92986871d86102400685250872423c04f8be682cb0b345c48165154106ce55084f3171249241668165831e3c52058c00b17122a840c7800f0572) (ReplayFast.packedGroup 6 0x42bc540430d89c61064186833b0f260d1e4348c168677106416782ff092e128c3c98c0905ee2faa194c87f18250c3620c82ff094a1e4c60942ff8f26300217ec6af06810bde33386b30a5233d415942f5892e127c58a41fda03648f40fe4295852a0004177c26321f600840b082fe85cf2bcc2528af885bf3bfc23f8f9a80eb055403a8020858b1c3419c8d4f0632095c05982c505f62082162c31903e2095c05980ab048a08944a882c500450b6630184dc8187030c29642d58a1e212c3cf937685971abc35541cb935a0f4c2d5855b0ab231f203ac1cb00e902ae0fb80cb07b602ac04b42c7887243c2162c0cd05a90a4e29285270c650a2e18d8860848f17c4149828b048d019603280f885831d4c26b42ad9ce24cc47c74085810a0e0c68e42ab9f023ada13dc99b230909c618984e302d1091612b81f106320dca11acd230495083601e89fa83d338ec60141dd849e05d20e1c0870a7d06ee18484ff06464b1435c87f907f2404c3cf827b1ffd04e65f684a71829043e58b84a5164d03d660984a717d5031650084a513f500be017820d023a031407a810f027213fc5f889671811043e0878139859e0cbc18482810fae0d0421a843702161fdc1228c1a821f138c5f88435059e09c429c8af503ba302a07aca4514b60c8c07a896f14e503d6167843509be0c8c138937d13fa07749c340c5805e083408e80c5065e03d408782cf02720c6418482810fae0d0421b810b0fee1fe48098fff0252057404680f10f7230b209cc4e309fe0c241a090e70fae1fdc3fc8427086e042c809879f1ffe05ac094809902ba02342ab84531859043e19784ff063619cc46e83eb11ca170c18487d70c260d040858b1f0ff20b3c0f281e881eb070c27f831b0ce60fac4728c0b0b862292062c0c514e6138452291311075031652288dd07d627f49c381bb14e900be08e81d1023a083413c82ab14960c5c0178a41086a174447484b701ea0d641ae8139148500be1558a4b07c2138c45e84fb0862147c287860713ea212442583190faa1e7c16589eb2156100451681b1021600bc1948235046e06e40f580c51486029c087890e8557138c1558a41059e10d4138853913ea077452642ab89c60fac29e8a4c803f031c00f42a78166088a150c48702c90a0e13c811c841b047413c820c84ff26645f0427989c6217a106c11d041a0744522420d823a08340e88a4914960c5c44684a70246111451f91c304db0524520420d823a0744106426786122102130ca6d007e00ca106c5fd1119070e2328c08823b020c08e8b2a833f02f41f7411d81061e4c5034083833e098413f811d041a25e4133808304da13fc18583190e261d6413c81c306e22daa13cc789166a22244748b328107067c130827f023a08344bc826704da13fc185828304f2020a141c261033e047410687130eb20c2c1678d810da2191437d81bf0e0109e65b588e911122d82133c11d033e098413f820d12f20c2c18c84e10dae22e450d84fd04f22844091867905fa4de4315939b05ea099c5048bbb0daa456c8d785c30b6e15343fb85f50b82402c077923b0ada1a7432f427986160fe48ad420d8506282a08ec19f04c209fc150820d064a0c2c27f84e1054e1d8c08e890b0257359c7ff827902ed04760cf826104fe0a8410687630256020e192830b09fe0b3c4748d671ffe05dc642812901722d8c5ac811d024619e4428808302b904ae0cf826104fe0a841068763064a13fc6b38fff02ee04a4095812f0c3a244c13b83f0854f0c941f18129118d0a8e6b38c84841b0a8418b84ff11d22cf41068b3f024619e44448c711682127459d420d841a125c5a0420d89fe0c5c4748b3d01661384333816d0d662cbc2518b3b0872083409484310439083610685e50922102c1c185de8543282c185831909c20a845088679273628248988d008543282c150849714250a860b68a09064209b2141cb4909c221a213fc26104fe22d420c8ad084ff10644f84261833e098413f8b470f26286213fc2cf03ba2374271827f050615e43b88b6083bb19cc3a9917b0ae2135c66884bd05da177425f81dd0df2160c3a4428389fe237459e87e91092404c12f8673059e1d4c0e283ff26b909fe46e84e31416283c184843506ae4dc450d4261833e34ec0cf827f04c21e4c5a3426184c20a0c15382a305420c2427f82ab15aa2b7447187e885570c94254898b0fee0a0412a8b60854319cc18d88e50bc2176c15042a7864a125c5b58f3f166a0aac03342a3864a2dcc56c84a9050209543fb42a1864a0b3c33385550dfa03bc2c3849102521cd47ff42838ce60b3c3a983eb07fe0a0c24b8ad713162d5a141cad913162d62130c4ff09c609841f5825e8007000c37e427f89c6282c50c89f11316283c1f5827d8af2286a13dc24f02ed0916809836307f508c6216850e833f0914270823109fe067c48d8b45064a0c2c6b38fff02ee09b413cc24f04ef1e7c29a426d86161d52127c059135205a20cfc245046213fc270849f094e1294136831904ee0c941858d6702ea05dc47481290172093c091811d04f20b248a383fb02ba067c5a580838106232213cc27b04f207d45a6427b80b20c2c59989111a0204ac3fc879f07e109e622281231276472c59886450da909de478826b16760c5c48c88e9167909b627f84e104da0c94185939911d2)) (q (ReplayFast.packedGroup 6 0x20c01c803f092e0b3c06a80c50112019c08593770f3a1e7c80587f9258a07a206ac67306361d4c1f5917b05821c0425e851d0e9e0bb49b9923f2389031601f826f000600bc0418039092e34ec25d80c5177100fe1378003005e00e427c8475010600fc04481c504aa00cc132403f84de000c017849d007203541f5803f1b662ba479f8b0681ab09bc001802f092e00e423a808501aa0a2c3b88b0881ab00e41378003005e34ec01fc4750596099201cc039007e09bc001808309c6035408b8a7d0dd2292208bc26f000603f624f802e807300e433f803f04de048c001802f09f2035424f849d08de294c1b2834f14bd0356137803f000600bc23a8226807f138c1378003005e127c01f8083065e00e423a80d503761c0c18a811701f906ee24f84bb1825045e96287f7030206ea07ec1ff19d207d45fa40d584de000c017849d093e00fc041832f0072048c22884f901aa2c0c3228c7108522c3206acb27062e026c77b40878136213a01fc26f0006020c1978039005e022424f849d007e021c96287f7202632145e487c31b662f42043c49f011211d40ff8bbf1b662654642403f84de000c017849d093e00e423a803f160636cc06a403da58a4afc0f3403984de000c017847514ca09bc0018083005e11d401c84bb17f500e6137800305ea00ba001c0031a76000c01c84e3007a045c07e82c9010e093c53e8a7119d213e452f81fd10961274287876914a5093e00180fd010e045c01e8039049d07e624f8a7281fb045c01e80fd09c600e40fc824f147229f41909398849f127c20c8a7283f3045c01e84e30072000c0918445049e29f46748a5f09de47241c384fb03f2294a127c117007a03f401c824f0dc628ea127c03d01fa1d740018445022e0c2401c812306420b4c3d287c30ff2406c12791cb0dc62982127c6450d0219b477b82d91501045e01e80fd000600e40918a031402093c0438116849f13ec18484e313e6089c68086d5088a1ffc32291cb10561fa44fc403d800602242fe922d10b219fc18d84f10e16048c01e42279402045e24f89fc81fb00e400189f501fa106452540fd949217f49a54039800634ec01c40a189fe089c2a7409b912e22848098777061900e63c98038807b1d6c19c846f08da221c2b184c709a6111c9af829b05661d4429b82b70bda175c0558851019a0eca01cc4ff09c6153c001824f0136098c04482c9066a00fc3ae81231092212c6ca901b007247bc01e875d18262a9492d859f08620d3204dc24f000613fc01f84e30136089c28782e7084e07fc67480b717ea127c5f8409b8006093c01f84ff0a9e2134437884b0f3e2124809922d0b8613fc228826f062624d40b581690142026c07e832b152a2efc5db91f51b6610dc5da40fd82ee05d402c80fd022e1e3c3af892d0266253a127c793052503663fb87f90f3e093a043c44d0246098c164833521f6050c46087211a7e0574360868101ca021c07880d905d603bc01182510b7a025a149c0030bfa13fc091829308320bba186c175049f404c38181770302093a177c34f17ee472407a429389fe2be457d8317128e129c14942e79812127c60942279096089c80d803d181204cc5e042d98a1a20e2149caef23922bc2113c4ff1092212c809901b1ffe05d41958bc1109e2b9a110c3211475043e5e180c59e7e125c601408595ce2bc41138af4807300f460b4003844200e40018a05021e0c340624003807208844fd84e3021e0214167829313e6125c25189fd000627e421a82d88443043c042830d0072138c110886904c90b2e24b8f3f15d5099658c8497163d0956579849715e90886271810f010a13fc01c835306960884184832504a908861678b190946000c3f48b0e81ab1dc4586408589c6263401c82e6807f2be424f8af480730214271810f062600e4186829301aa1abc01f8221270e0a4c35783130aed08861678003131642bc531403f894600fc21b90e681ab00e41678085021e088406a8cce8443043c0428039061a49dc1a78a4081ab088452184a3147d00e604284e3021e0bbc532898b14b200e4279875b01aa176c4ba826522620b2a177c08511190a4e167831b0e160bbc0334255a04604ae27f84e311c6143c1928254810b1e4c095808509c621a460142218cce19cc18d829311ca176c2aa81b791a21bf2042c10f02560884251849709c613fc1a788690109000e3338673063606dc14988e50bb603bc2aa8002810b19cc18d8bf918162fb414980ab11ca113433385db01de23440424221825612942718869182904ae3c9810f061a04ac110430d86721d4c167867322f60ae416084bd1b961d3a110c4ff17f60d3c01c8bee8257138c19c84ff021e04ac3a982cf0ce645ec1608cfb097a10c43a7850f0566212c2b2879f04420a62095c10f09fe12945fd834f00722fd2087c4e3061a043c4fd8a03068a0d84425410f8256043c18683670ec60dc458c436782560c341b1c4e306a721a457e412b821e13fc18684e304de0c5c1a983250ec623f40954361862e1e7c80d8e4502d10d4e18682e715e60b3c24b84a315ea0bdc577410f861a138c57d810f0af22ca2087c30d162e043c167849709462c7417b8b04821f0c34087434d81ee3f9a19dc2cf0cce1acc29486110c1e0acc33b91ed0df90c36186841926b229ac16784970946292c5398a5505ee) (q (ReplayFast.packedGroup 6 0x9843ad81e9187216c492d8ab283d30984271886909c615e451f403384c200cc5f681d116a900ce13084fd03d22d440198be883d309843ad800303fa127c01781e907ee07b44a08b81041a2faa0f6c4fd09c60c2438b861316a507a6271849f005e13f40f4830f03da14e4309897683db07b459d41fd8eb60984271800303fa0fdc128426184d60982138c4fd09c61442135c4fd09c6129c21b850f1092402c919826589c615e4524404989e211b4024846884c3129c60a8437050229fa12ac43312f5094651f871714a904ae00181f125ee0b8c82c8c13061204aa127ca7d1ae2289a122ca811ae228aa116c99d17f10256164804080271c3412b83390416353c04a89850b86178c17c801320590506386850d088a187409e814100cf019c09341538b4a054a069c50101a50046006801082730c9409c420b815e0912081c2e90205082608e8b2c83c307ec001402f84de00ba083c107041502b605681e08023004410442278a0e15f2067c70f019d08367f982d6839710e41b281ca83ff45fc24841fd949e295c4a28a0c83d32e4408e89451735075e2b0868482a71adc0a9410f821e302a0d9d1c11cc506465c5849f170d06265c284a51715058650e8a4325d6292a09cc333065e2d2207ac4e31255035608e928b167d027e09d809e80b7023402d40a186420352044cbf708522d1a042cb47022e2faa041c549167501e65a4811717d900fe3de8a1e800700fc00180890a7601e4578863715a101e627f834f0bb22cf201fc003011214ec01f827915a100fe00180890a76020c03c803f045a10642ec8b46807f021408d803e810b176459d84a7168901e627185d904bd00fe2ec826a8007138c04484ff0a76020c001803f014203d45788adf086a1fa43a0830f10962bec3cf808502d24d8c085849f094e2bd413f88b327160874094807881eb028427f834f02722fc44598bb70006138c27f843101ea143c10e8bf5109604a4253879f17c209c40858078827313fc1a784e3093e2fd407ac4ff0862263c287909502c10286271835309c613fc1a7886917f100fe27180890a76020c001803f15be0c3c1b1834510961e7c0b581690132042c4328aef093a129c57a801515f100fe04484ff0a76020c01f813901ea02840c4841918110626001849f093a0624046836503ea10e41e58c1303222a9434386d308620b340eb418988322faa050c4e3014103d608d80150862147c07a413989c608b40c481ff06ca10e41a2884b0f3e09c40d99390807f138c01f84ff0862147c1a3403f815613bc01f875b027207fc046836508720f4c4d688d50b5504e60f48545027100fe27184ff007e19c410681fd093a21a45f6420d89de138c810843102160b520fec5451815021645d85bb0109058645d85bb17e232145db413f859a04fc0ae412190d22f0a044c53b010627d42718121148224cc04441218242282c4b18a4d09c613ec28a83451496212c116879f149209c424f84a702160582090c12109f6145452582b903124d32090c0ab149a49dc27184310a2a0d1430184dd149621244258a2d20161e7c82682710d1e042c0908a49093e129c0b0ca45239228fa090c0810ce2048208dc08d08720d941e5870d088a14348e481e9070a046c033c16100cd0056222801483d302341b2843923920f2c1c2818a83cf074450b41c5868a06ee4298801267106ce0858099217d045e19780c7085a23d2052cf2b1681020e041853b09c6045c0528a42822f000c08b84e31256021a052c85f167d021e42f811c810714ec041808714862bcc46b8bee810f138c00180870f461e7c40f884b011213fc2a7408993ea29040528844810f021c04440838a76138c0d98af300062e145218419068a21a421882ff1096300c3cf82b910664d4404c8082836714ec2718003022e000c9d284a50f3e0d849458b8d17160ae40c1c869171d046627193a7120d045e27193a712190356184825d030503160e8811c81134a2c56f4087926a09c45f781151705020e21c8af3153e063c08c4081859a4c1c19a81b30045019e27784d907b6049a031c4310b6500fe338808d03360d9421c89ad0bc2018a01ec32d0c061b2a01cc2130ba2132a001c4e3007e09bc001802f0106019c0408497010e09bc001802f093a0204041806703ca00fc01c84f9024619e46ee9379031a0224191830721ce150c01e84270b8602641f490b527322982044ca4b147e14ac6388a40810f29ac3748a428103020401c82cf01a902061378003005e020c01f8067010e00e469d8080810f09bc001802f092e019c01f8039059e13e404180871bba48b43c5818d0b86096c2a185131499021e1308a428103125c5368a6b041a174c3028331062a0202033c03f007209bc001802f09f2020c4fa806714060c2c04389fb024619e4474802b13f210dc63889f6810f09bc0018497005d019e1378003007e00e4062802f0636218424b89fa807f138c033826f000600bc24b803f010600e416784f908ea112469d832f010e0cbc9c0938f258a1f5c04687f70216404c69b406784de000c041832f007200bc27c847500ce03141f1812902ea404c3fb92f5011103161378003010600e401784f908ea02241848d3b0c260992044cd3b04a9019e01f826f0006020c1978039005e34ec24b847504aa2c5c1518aea807f138c1378003005e) (ReplayFast.packedGroup 6 0x129441983ad0132042c17d821f137620840c685c304b6041c020832b249623d405c9235049617d40d786d90c4d01065db8bb9244213c41ac846a807f00fc020803309fe138c02c84310a1e212480581210992250a02cc0030056095c0198025011a01b201fc041007e00cc001802b04ae0094046810900da0622020c03f000600cc0158257004a0234271857500da060a01fc0030056095c0198025011a138c036803f10d2250a01fc025011a000c0158257006601b40f8831d09e21d6c840872b0bba1914179803f061e13fc27184310a1e212c3cf87e102d6026410f818d2496048201fc1f104ae023419a80170392428c0708959049900ce001802b04ae138c019803f008209bc12793a4808300cc01f8a7d09f629241848025144e4bac53481f511d2297a01fc033000600ac01f8a4909c6004c2568a27068a20d451c403f806629fc1328033800600ac019803f143a0164525831700820b141364041800600ac01f8059149600cc50e831904ae1d5c5268041145a132482c88a88083095c1648db500810166001802b006600fc50e80130aea04da01fc033000600ac12b803f00ca016418c82d30ff241649ac40c5863207c412b82c90082000440488c280cb00cc001802b03e2095c42380cf007e0c2401980030056019418484e3018a1e942528a6c818b15e451e406582124014515403f8066000c01581f104ae009404680c500ca1c3419c8103007e082c0918d4f130a48d4125918d238205744ac80ed1982475201fca2903ea00fa081c065000622cc081849f14450196001825709c6019418c810305a61fdc3fc900b20b209142648a3a8207082c12b809f059226144618040818b00cc001802b03e2095c2718847018a033e009803fa1c600fa062c75b10b2245a019c26f006603140b08033018a292c81f88a1105600940fa87bd14810316019826f000600ac0f8825709c60c744238a41018a12b427d84a5148613c406787e910961e7c05184d324362082067c4ad06720c740f8810321021cac41080cf0bc618ec43b831e818b00cc0628137894a290a062c003005600cc526927703e2095c4238a41063a009404684f10eb642042f185dd05e61fa4424900b099228b419a81c913d6093488082ac8067138c25280c500661d7409b814914d620545194149818a00cc3ae8137004a05240dd81cb811a072a0a4c149005603143ae800304ae10d47c44149818a00cc3ae8137004a10e40a481bb9322268c530414980560314019875d026e0ce4001830f03e2095c070824b035e06ec286874d0d1e1fac0a48a3a83770c3c24f81ba838b4cdc307840e837713ec4748a72826f397c34181f8806703142528025011a138c09b81cb006504e607c824b038e061a019c4e309f610c4019850f132606ea09bca6d0e2e29aa07ec0cd019602340c5809f130a0dac7f8846f07a6050c93f876d0bc90316001802b03e2095c2718847018a12b4218803309f6264445f40c5800600ac0f88257108e138c019857914c500ce27d87b6805700cc271885f006600ac3c98b44806700ac01981d1149100ce50b802b80560a0c0194059894a2882019c02b018a00ca015c05904f20164252802b0f262cfa015c0250056016413784e3093e1e4c2188b41068a22cc4258b2f05a21e7c10e8349075901b619286cc80b3138c02c81d10862181c1a2884d10de41044f5405989c62634505402b89c6000c0f0875b00da016408e849f005e060c27f84e306121524494802b02ca10d45d983f717410166036813909c6127c02c80fd022f217c5a440fd80da04e424f80590272138c043c43117b2183412f4059861e09bc27f8025011a138c0f088f7010e1ffc4be9283011e20ac09480590fae042c088810d02ba0b4414f81370f2e1e1c3f480a680db01b408e80fd143a099c515406d80da25e45268331141501b6271806d09f610c428788492016293439c860d141501b627181c480cb28a438b8a2a8067287424f802e804b138c012806d14a600cc61b83450a962fa2019c00300ca00940368a5300660ce40f8825709c60c742568013179210c4195821d11ea04a40f3905480db00940328033022e01b2061d059274901b6061800304ae138c036879317d62e041a283190dcd01b606184e300da2fac493903e80db12941878003067207c412b8325010e01b436680b91cc1045e019802500ca030c27f800303e2095c271831d0026211c3cd84310a1e212c429879f1002138c9b2811917020eb424f810b074a2f92061c4e3068a214c40082d3147d021e27f901880cb0194271808700ca0094271885f09c62cec89888f680db0ff424f8c25116630b2032c025147e0744506402583da129c0f0802500ca10140fe84e312ba304c5df8437068a087406188f480cb129c0f6802503fa000c08b803309f60ce40f8825709c6004c4238255087608c447a884b01721e7c91a824b0c22019404c936f10662e2a032c25700c900960f68003022e00cc25384fb04ae0094256875d1cbe01b40f48437050202545c541e98b621d7427184370a1e08345518c070b4207a2106c853100223da0fec32b064a2efa0f6c4a709f6138c216850f10a620041698a4883d30dec7f141e78172197426892350496426424a411783ce129c27181e9022e2d120f4c40503cf129c52484a703cd00ce001803304ae))))) (q (q (q (ReplayFast.packedGroup 6 0xd641ae846f0d5a2e3a019c025000600ac0d0801709fe138c2878849201614ec017cd7d007a0482003c0030056095c00b84ff09c600bc01980b5000d00ce001802b03e2095c0178847004a14ec00b84e317d60d1c0a08044805f000c01582570a76005c27f84e312ee143c425879f203600cc00b84ff09c614ec4bb850f10961e7c01280030056095c01788690092239c01c404997d6011624e8c08805f17240f884e30342028c08583ad030500ae0178003005602cc012803f0006009400b802b25e213bc29d84e3010a011403c84671092012402c9013190a018a02cc6b5059a13bc425879f20360e1c77b84c7040619142e6836d10ea1bf2022c4e300064bc404284ef09fe1cc404186190eb2226c02281211e7e08c4024c8491096404c2bd80a4808b0b3414e86450cea0b8477b81a9112e1bfc2c487ba805700ac017c4310a76005c27f84e30a1e212442590130f3e00ba015c02b0a76005c01284e300060114024808908620094046853b002e13fc27180030a1e212442590130f3e406c85584011dee042c04c864526f211bc1b5811700b2018c10e8c8502521874052406388ca2cba02cc09f034a04fc094802303b205cc05c809680930c744308116808b14ec00b84e306661cc404340438946300201ccc171782110c30e4033a58201cc855402b8a76005c27f84e312ee143c424884b20261e7c015802f9e560352015c01709fe138c29d89770a1e21248098025000600bc795802a805f13fc27189770a1e2124805884b063a19c4430804900f208b421e835480572d1c59e8a871676168401c40178006005c12b802509c600ac29d8a0b0c0e00cc22a8a4b062e24842e1806d147e10e48e983651486125c0178a45143a1e2432c8115243a28b2019c003002e095c019403f811a10e41b28407058e10244d6866508c500ae001801704ae0094015843114162904303803f112a292a01fca4113d6282c2188003063a00fc526835710c21d4c50e8a4319a2010c08a8059092e28b452281b10d6625944b88f5f1daa058c0a6838c807f2514505402b8006005c12b803f0055005e2718003008a07c429d843109f6005c05988471496143c06d884b0b861e7c8ea80b51219005e29d84fb1482018c29d8003008a290427d8431004a138c0d08a4d0c06143c26e8849145a20943e08016816b13bc059879f2036416496083870436012c10140a3863a19c43cd846e80e73bdc6aa8c9c808b00942718003006614ec21884fb008a1154525806d147e143c0fa884b00e60582036c06d0946290a039c2cf12d901b60a0849d1489011629d84fb14820114031c96714950116019853b08620094001831d0ea621846688a430086125c52286b312e2044c6cc8163008a0e340a9813d126d010e5218a41087628fc021835a807f13ec184802509c6000c0ef803e80b31d4c35a845f225e169443e403f89c604742188a0f0a1e1d044258a190f3e0c749458861142100ce271802b0862282c29c8a4c8057138c0e8827c804b00fc01980030056095c012808d00c601640598439058a072c07c80b900e5016602c803f006613fc001802b04ae138c218850f109601b418c90590502304a036c03f0066018c218806d03fa016427f80030056095c012808d0d9a2fd45c58741016901b602c803f006613fc0158003018a01b45fa8b8b0e82304a036c2810065018e01f8033000600ac12b8025011a138c03180b3087202ac0e580f901720334039820b004611340368bfa80e7138c0368b8b01ea2ffa036c43126ad018e019879300b200fc01984ff000600ac12b8bf5182630540ac87bd0256212a02cc003005607c412b8847007e00cc27f8025011a138c02c81fd00c60ce400984310a1e23d4425885301721e7c40e8801246a183c308806d00e61b345c54073a5160b4c5ff406d863a07c427882f3028e1cbc2e185e3136204941ac8447014648845cf406380b200fc01981fd09fe138c218850f1092402c03192031829018e01980030056095c012808d0d990166001802b03e2095c01f803309c612b419a8017086202e41389357182900fe01984ff000600ac0f8825709c600fc031870d0672016403680b70632082c6a78431130a09ec287824b231a01cc425905905ce14348e88328816f00fc3ae806d00b2018c0198025016a030c21c80b70be623ac2188fee818713fc27184310a1e212c80d903f259217445c140b58eba00ac19c803309fe00942718bc105ce0ca41a284310a1a394c08d8849043a17d45fb882502520f5c4da91d080db0164015800300c600fc0198257004a03143ae8e5f00da072c2f988eb1f3101b627f843100da2e344c08b8280db138c27f84310a1e212c80d903f093e3022032cc1712ce2fe2031c00300ca0c6401f80590056095c27180630186305a032c03f00b200cc27f8025093e018c5c78c17120a302c18788e912322fe2031c03309c6019402c812106561a5c0314065807e00cc001802b03e2095c012808d066a0314036843109fe138c287827110962e3c8278c1680830cd40f88257011a027c07e8138807f00cc001802b03e2138c18e803f0672004c2568059086201045be819106560874286865d09a202d447a40418066138c27f802b000600fc12b81f1108e0164218850f109a21bc425881d0fc21e7c42487e7095a004c19c831d061e) (ReplayFast.packedGroup 6 0xc607404f8e1e1c4407740418abe16aa01cc2e32345002e001801700be000c5a18a470072000c5c4800b181e1ea4606403980062d0c6028a471712000c30380c70c6e3cac5f987ab0f5e1e7c3ba928b01a62ff401c8be6807b000c6088c0f2556303200bc0030082002c0278017175e318453c803d050e2f7201ec003064a14140058baf001e0b3435a93391eea1fdc8099322802f000c0398017175228941f98b7e807704cc80987e70079005e001801700e6003c001809103f613b466f830b00f228dc12e906514ce0cfc01d87f90ba202d452e40918006337c00180fe80f313b4185870326ca4a0c89a803b0fee1fe432686570b8a17443ea81810f3e42ac086811104ea1fb404880a70f0a1d7c0f78795018218040de4017800601e40fd807319be003c00b808980061424185870326ca1fdc0c0816501262db200bc00325d613b451b8a6704ba198436a8645002d01ce001807312462ea45128505064a121c044407d833a05d203cc0031a6613b49cc89ff16362b6c481819280e7000c020800f059a013c35a807300fa0cdc97582cd0616027c2848078813f000c2768a6f14ce14041698f750ff2200423c80b501f6297203ec6e300060c2c4ff8b1b0a0201f2039c04f008201cc00181fb1a660cdc35a82cd053e0c2c3818731001e1b5c276809f1076168c91587f70ff2170c2e285d10b9619340c0879f080242ac7ba8099021a044413a87ed03c607ac11280a705ca1e1415f88850ebe1e54369851906fe3da204fc0031a6628545b6891501271414044c30b12fa4d9409887f70ff20fbc80980bd192901ce0018d3309da4e640be404f8006003c0058041009e2ebc6308c6b060a0c9c2818a790c2601cc5bb82cd0475013e00180410112024c0278bb08127000c9a292e9010a480c001820518c50226001800f00060b3400580878eb23dda042c003240629ea041c00325ca4b9a03ecf7508fe25f203cc97d0f222692039c003175e1d145ee404f80062ea45128f3f16fd01060018041009e002c633848714ed013e00180730016013c5d440738082000c005807300fa1a0c03c407d8006002c039868314f2000c192800f001607ec3e18c47159a4cbc0c7875d1e4d01e624d8c5480e7000c5128487175d01966df86288083000c0208c5f0006010403283050092319c4e78a770a0a4d944be82850ff204c40cf4041800601940248041009f01cc63040418006019402780490082003c4ea8b2318d61d7453c832507e64d945ee87f70ffa0cdc809886f192a02e403c8b7703e248d41258acd0bea1b4c2cf82ab0c5901e619293650fee404c64a8505060a25f409880bb1eee055c0ad8edb1ce2128408880050ad101d604685b0808301940278049000613b481f889711462094400849b094223fc9b28a5113fe29ec50a85010082109c21c8a5d0ba20f5c41784770842107c05c86a08083000c81f88a310024d9447f8a1513fe2944533804119be4ce2039d03f114620049b28a6e80cb000c5d6800300922ebc0018ba90006289419285050ec2018e19284ed06124d9406c897c809f000c024804f00c6317c024804f00c60194036c00318cd0196001850314ee2c844e7828702ca2f6c5ba8d7d0fee4d92031c003268e4bcc630404f809e01660018bac809f000c02483271752248c5d786950a0647ec10c88a9115e1e7c3d88a25062e13b419381dd14690126001800a808b000c2f9804e8087000c2cc403f80062d0c0748a46807b323496382a48067000c5de8c0d078a291a017c39100f900ae05c80e107aa108a012c3250441005e187826f031a1eb463d87a10759001e1f3909d0329000e21880170a76001c001802b04ae00bc0f88847004a10e401982c5007a13fc271850f10964b0482c821b0f5a474a01ecc0101ea2e32019c43100650096001802b03e2095c0178847004a02ac003853b002e13fc27181e10862143c425879f203600cc162811900864b0482c8ef7017e0b9410d86450406035c01e828909fe138c287884b20363bdc3cf90ab062e1c0c4248949170a2ee413a832b043a04bc3f688f501260fba01ec2cd0d6a020432181a3038100ce27f84e30a1e212c1a380331ae22412019c1f109fe138c2878271127a212a017c007000600ac12b853b002e13fc01284e30862143c424884b2026406c019803d005e00fc0018c0101ea2e3411f82cf05ee4d82017c03d0a76005c27f802f00c900f60128033011a005c27f84e30a7610c4287884b0f3e001c001802b03e2095c18e81a1005e2424105823f059e0484087821d0cce1134094898502ba042c0b3809912a226ec4698855070601d2019c01709fe138c29d84310a1e212c80d8007000600ac12b80250066068401e803fa0b20c6410988b0807b30042518bea806714ec003802f17da128c601402f802e13fc271853b0862143c424900b000600bc0154007804a000c0038033007302cc01f4033800600ac12b801709fe138c01984310a1e212c3cf901b20b24b048558ef70632042c32287ad08dd00ce003802b0a76005c27f802509c6000c218850f1092212c809879f00660d1c434803d00724d8201ec08d04ae0b3411f86b5171a01041d6810b02ba038491a82b50c1e0ac495681b68067005c27f84e30a7610c4287884b103a1e7c015802500060c740d090e10ce2170c0198bf92442)) (q (ReplayFast.packedGroup 6 0x29e192865b0fee1fe4052d01300fb1424192807d1921028e0b28049018a00740528049018a0594192865b014600ac03c80a706322692054c505064a0c2c3818dbb06821fdc3fc901303021e7c0ba8401026209a2048c0d703f2121c0fa40898d06035a012c3110e0607940c792548027082c38683391a9e26140f8802b00260b1418c80a9015a08dc2b5809101320094276815f0112058a012c05f004a200c0f4415f89da02244d28146815b057c05641938326017a125c30b062a04320fbc30f06120472058c13302cd025e0fb927d012e092c82e905f0161099e8a48f1c84cb167c370412f825e216c095425f9f1618847c64257855a3b0c87b4237866a481a116c3350919085e945819c841f1c1438180bc83e7116c11641d3823a068c975805e835f1d6404141a18c32097a0c1c4390435052630292612116403c29088a881ff16b4818855d273903c630381f481a701240f9401f803e03d2068c68b02c5007e0a4805f01ae007c0a940898ba20f0c109402b801e0124044802b04ae034406b81ef03ea068400185091ac21d8422b810b01aa1fdc16790130605034601580d102a606a402480cf10760a243fc40d184ae003c03180490056034402f81a3062e034c09c90e901bb225c809824481a7031c2848607048a1ebc3d887d9115e08dc58881af0362030c1be81bc81a3012412b801d016d01ae8f9806b07a1022612b804904ca095c07880f70092034c007802b03f603fc04480bf0abe16b42c381d301ba083a044c0f103f6095c01580f7001e012406980ff01a2018c16781830eb21bbc04493730a1a1d440e5cc9910e9060e1c791f311d903fe0b880bf059e018c72e89650111034e3ae80090b623a5413283b11fcd02de13580ce8127086406b832f02a5007e00f81468113012405b80630b42022406b817d02a6181c21780c70c5a0d0c06940898006024c0f7808903e9024e95981a90932060a031c0fb01ea4acc07f402b8056048c007403f88de26b485c83d2805703ac007826f005621942288257009207cc0c4850900c6051c31b80d6805700fc01580f104ae012400781cb01ee0dbc133403f81e2095c27884ef001e10ec133402b81e2095c024800f01d603dc13390bf007e1d74015403f8b52377426782af081500ae12b80f1001e03dc1338265071e4264378825701ee003c137826d012603ac078825701ea00fc015821703b509b607d85a1085e3f9a049c09304d74acc0f7409388a2024a132c165027e099406242678b9216c43ae80091d2a3f9c1d881f3031204fc132c01d014907ce06781e90c6e07ba054c1f30152025c1ee85e884c341dc0de425f8eb23e5a12dce6b07560e7c7bc425592da1fe2128d083109d093e0248112849b098c14a922e824b04643998124848f14948c742318226193c0834193828e33a408640af80921d72056c31906020e7446f80af01590626067815302c613b42e880030b4502de0628165016e062409f81930149072e0578f56808b1d7402240f381ae06c40de40ad85ca399a015c0d702a613bc1b28245027e142430380c70f5e10bc3ba80d3084a00ac0be8379015a143444191d0807308c401c80f3048e0c9402481e90612478c3be40f38092017c0a390ab0f4e228c10940398462012401c875d01e6017c03683090b5e05a4273819d049a072c2d8424d86b2012412780c50b3a0932127c08d08c103ce1ac8231007203ca126ceed02aa0eac74a40f381e6091e13b90aa81e704e46a681051e82191432885c30ba6068c08e810d024602cc909403986b2093412790ab020a1e742e185d320264e7408680b323a60a9c01c80f301c210e4122813f03e215ac1258f1111b6091a127c32506b23584126c04900be0c2428485af02d2139c0ce835d002e050434880bc848b3cac06b423b82fa32140de42318092033c855879f0ff20b4c0a9422d8752206483881e08007000c699400f8006003a0bdc00302f5018600180608013000c004422180064d1210ec003263d086e0018cfc8433000c66f420d800636a2102c0031749080e0018bd483fb000c48141f980062b6a0fac003142907be0018b7683db000c48a41eb800627720f4c003188d079e0018c4483c3000c25541df800612ba0eec003096107660018b3683a3000c5bf41c180062f3a0dec003177906ee0018bdc836f000c61e41a98006299a0d1c00317f906860018b64833f000c629419d800631520c8c003163506260018c288307000c537417d800630120b3c00318c105960018a5082c7000c52e4161800628da0acc0031449054e0018a46829b000c53b4149800625520a3c00317e504fe0018be68273000c60641378006248a097c00315c504ae0018b9c824b000c5d1412180062ea208ec003171104660018bae822f000c5d8411580062bb2089c0031645044600189fe821f000c585410d80062bda084c0031625041e0018b208207000c54940ff80062a2a07ec003150903ee00189ee81eb000c55040ef80062b32076c003158503a60018ab881b7000c56540d980062d6a06bc003168503560018b74819f000c53c40c5800630ca061c003182103060018a7a817b000c63540bb80062de205cc003164902de001897e814f000c5cb40a580062d3a051c0031601027e3b080938a12018a048c1f126224112003c509000d01ce3618dc680bf) (q (ReplayFast.packedGroup 6 0xc940b1408f809207a200cc263063200ac17d81f10416475419a80e3043d003e192830b090e0d0405487f70ff2240405240058092006400780cf000a139c01581130626017c47d808f064a1fdc3fc87fb03de404c3cf877302d203bc05c81bb04c60cd41648d95017a01ec0b38c8102520d441f1868f055201b205cc8fb0ff61dcc3fb9013190a059c05c9005017902e619c850d000201b43ae926d0551023e01580490032044c25d805e803300ac04780190ba6043200cc08f0056043400c800509ca0c5c38c88970faa023c11c8152811f006400284e5009200ac1919399064613940fe811102920a8491580b90a0a057c1184019800a1394015801900cb04444148152803300ac18b800509ca006419288fb273207f40534019800a00ac18b810d109e227c43787d1113a1dcc44b900b2026012406b80fb0ba61394381800f020a042c284923300a20064061808d05ca0b8c03282c900f605f42b9807102ee05cc16d8129040e0f8c15e818d0482072414c90b918d901c620d8411112500662e981050216213c44f886f113a1dcc44b900b2026040422885092466030c386833900ca098c03882c90d4e08f48b780191a8608a405d40658ba606f4642817d0002143409c864f00c90146092812d0c5d007612580510e32174c086801d022101464518801112e404c115883b008d00160158005021201240ce85d301da06140cf859f0352068c19286ab0b461ff4259886f0c5e18a420b8284800b0614002403f821a04540c883f30221009e08681911b760442002c00f009200ac3ae80fb01fa0b24091815b01ee03ac06f8151000a00fc2d88009019a3f9a002c193043617bc18482d3043238f47518ec51de23a647f68f0b0fee0604013808f00a20464002877b0a35033674a811f019a3f547f188872382076a01fc365087200fa07ec02b0092003c3ae812301fa03dc0759289043617bc7db40fd80921d742d880091f6503ee07e80ef01ea121c07d4185801e012401581851a7606560ce8109090e06a20c2cd3b034505862c5818482bf00040c84145872207820a0c39103bd04f61c8835e826f0e440ee412f87220e02051c3ab014504b62d080a2824b10bc051411f874e028a08cc3b1014503fe25080a281cf0e8405140dd873e028a066c39b014502861ca80a281370ed4051408b8b3a028a03dc001123901c6164824c80831624020406780560a9a012c26f032d007e2768386802b003410a4001803e005402480011166074a00fc6b30002003c00f801500ce07dc01285290bea01c4045816308e606d447380ab00fe09240e1812c80e300040128071064a06b2038c159026e04fa00ac01f0092000403d801503a6026c00f807b002a01c204dc00103ee00940ac81d1026e01f60538d0080f700040fb8025003e14a42fa850d0d6613b403e845107160de4068821900f6056409583970a12026a03dc21909da01ec0e08163014201e203dc397112e228c03d80cc81a3054c08e81470a1210ac1eb92ed2136107a03ec025000207dc00f85290bea01f40458146819b0584284842b05b901f610c8025000201f4038c219004a196c03c807080fb23bc095407180e20582039c11d037a18f40d14067828a03340e3822c804b0124067850900be000408c830511f625f43fc81290f3e187410b401f8092007c05b805e803f000400f8073004a000c0fd806700f20822039c789004a07d40b0807102820342038c00102b2097483281a880cf0074012c0010a1a1acc386802502a5011e1228152804b047406b8509018e06ac0a380670346037447c401f809200043c48093003e2b9401281ef09da48940fc40258002012400f8ae50f12024c28686b30e1a0cf43fc901b02be009408c812f00ce0492012c1e50f12024c000833d0fee1854024800f0c1608340dd8d691fd5007e3c480930092000402f81bd01ea035c086811d04ba0092000c2cf008e05b4000833b0d6606f406b804900be054c0ea80710d4604a400f819503721eac14481a2808f000419d816d0126012405b830b0e06196c1a080ad0fee1fe4809818100f9000602486b30216000417b816d089a366404980471ac202da023c04902a6017c06b80c70dca091408687ab063200ac0c3901b23b2011a000c50d000201cc294860f0cee199c15986b301ce426412186fd014615740ff825a81cf0004009850d00e614a430786770cce0acc359833901ce113408f86fd130a157c11a40e78216012437e90670aba028c07b80ff007210bc10d8fcc8003143435980e700020b8c147875103961bf2073c11f024605b405186b301ce01c49b4813c83ff052c0ff413d9ece0e8c7b5400182da1acc00080e78dfa0a440ea807109ea018a000c0e70146143435986ef03961d4417682f126e64dac00080710b5a161c248814b04b5039e12982e305da039c35986ff0b064dac2d6407180560962033c44500e2454c09e806680cb167c03286e082eb11f423d8efc82e33bec23f8f7e82cb3e0c12f8f830c4618947c840bf82e20f4c05140018002355405f83f51101057e08881fd049e04fe05384568177098c02482bf06fa0cd405e81eb01860a8405d4131849e17640f740c5879a17dc05140ad8222054c16780ad061201240158013019e08fc12a82fc815b04440a982cf03ea012401580cf04aa20ea051c0a3027d) (ReplayFast.packedGroup 6 0x2c40dd402780921124032801f0002002c04180ad004e07e408681fd02de0a82032c01f0002002c1678093006e020c056806503f204340fe81910a0a0a82032c00512da14248194037809200dc02f4003800a3dd477c86a308fe000a007c01f001e0194009806b01030184041803e80d7004c0578005009201ac2af90f701f5019600780af003e0014019806b0abe015487b80648067005c019400f803e012400080610106020400b8153037a05f40e98c85001e1eaa041c84f112e404c041823b02a5020e10c865a8103007c0098001007d018600f8049019e017c0dd8167002e1414099801300c2093a03fc049026101ee37a80ae80d70ce40e2406581b602bc02480ef020614c492f405b8092464200fc077003e016c0328199010901961858049041e069a016c04900c9007e0de8153003e05f4099805b1902007c0be802d0186141c02d8736803f030c03b801f034601dc276831702a6030c0de800500921d64035860304a2017445484d5021a051c80d85c3016623e408e91d50105007e222807b09de01ac00f88a880f701740a340778092017c6f280bc80df48cc0614033806605f2035d24f04c1019600281ae806b1d6401a403191ce02bc00288e70061017618b8c79113e21bc40f8897104a402c2e8870309d60f5c919842b0c06141c462904d044e368430492211062189c20f809d0142120402e80c90f1a04ba030c325052d000e00180010405016e10e822102a500be0f7802f0411015e07c80c50806059202ac01105a1014e0ba817080a30fb4014404d9ed239a40738f6c806316c40048f8e80230014024801100061d7403d801705923dda008c04900be000c09c8011023a1944002807b0eba40fc0be800b113a1dcc24d81a3006204340f8823701ea099434780ff08f64e5402d85f501a100c6024813900be1c5407a40118092017c002800302720cdc0088013021a03d43ae85d324b63fd47ca401182a6035c197816d02fa012402f80c700221b940864011859200148128c94800f012402f8213112e209420940038006054c00883e3025200c406b804d000e051a026c03107c60df40378005036a01fc02680d71e8a03d485e812d0c0e3e32026c08d087201ac07c4031800a012402f86b5036a000411f80f5021a174c4278ce9113e051c43780ab00a202040e184390029004600186b50002002c0be81530a0a0014024805f09da1c0c0da833703a600440a38213085617441eb8201112e04141ac8831021610f41ef4011859a4c1c03f80ab09de00c4040818b0386049c1b78011034a0134267840d01c20ad4108932e801f00142768317203631e44278147016a0432001c00f00920004166800b07c604a401b80030016001401c865b015900e618488fb090e1fe4054896d032100de0018309019e356c0b3400f861201240008005002e08fc69d83e3032a04a4273800f019e0c942848d56801f003c0324019800a012400c81a0806b17bc10d8f948057051c01581e68053063c014403380660472017c08901a900b6061869f037900a603b8e5b006a1b5c014809b023203740518f1d026a3c6478b8587226500a6014803500ee396c029805500ae3bcc7868f191e2a3aac78e86dd01c500a60148f1d00ee396c0308f1907723c5c0168035005e3c9436d8f231e2a00dc36b80490a361dfc83c814501b211448c48ec6805f01dc72d80e900523c7401a803700ee396c1dc8f17005e3c8c4708459101641e40a2402f8052446c78e4029806a01dc2cb86dd1e2a3c9404780a5006a3c54047803700520edc78b81f3017500a601a86df1e461b747928f150c72165c01b86d700ee396c05f916d0ace3b1c014802f0efe41e401c8144806b00d478a408f80ee03a472d403988a202e201ac0771cb600e404d8f1d006a3c9a01cc1571d8e01dc72d802901be3c64047858707720ef478b813508b600e41f28f1f045e3c9a047c0771cb6055c763802901be3c640668ef300a63c741028f17076e04d407590df014a00bc3bf9079026e117431282671e46023c78f40eb80ee396c0ab8ec70052037c78c80cd1de6014c0a08837107a46c43c19299005e0a7c0d940e980c23c62071d0d11e49037e03b80611cb5036622d8144807304dc838813c806f1b5c01c803680ef056c78a403981fe00e41df914d1e3100e601c90df01b100e607f80371cb6018478c83b91e2e01dc0858038806f03fc78e86dd006e3c92052d1c71cc500de0528ef308fa3c642c88f1d08ea037c36f8f271e461e0478a83c11e420b2401b861f1e3d037e0528ef308fa3c6478e80df07763c5c10281551d8d037e779847d1e3211d43698e6301b502960a780df1cb501de06f8ef300a6018478c83b91e2e00b42c3807702ba038c79180a511c1038e37690b881bf018478c80df1d95018603080dc81bf01848688f1881b33bcc066c1511e29018678a8f2700c21bac05740bb82ae3b1a05cc0490fc9018602b8f2508f63cdc030881710361b5c36d90790f063c54791814508a2012428d85f300520a3476340a5901e1e0c28d408f8b720582015c10f011e02940e080b906320c84185833f0fee1fe401587d50f3e406c276816b2642416404c85c301b2089407481e3036208cc063816281730c8405d40a5811e029405c80bb934604aa05cc10f011e0c6427680a50ec248ac41181b6814b)))) (q (q (ReplayFast.packedGroup 5 0x2cc01440078016018438184ed001a001c69d802f0346054c0de817d021a10fc19581330a0a213c44b9013106201c40bc400d8016007c19c8061000a005c08e81bd01ea05f4039825d001a014401f400d82a60cac00281f10076225c10992c91dee051c2e186450166019c025895680170034167800a801b0014024801503f6002c03180ad001a009c106803901e5003600191c1039e332c93181cd24324994292800d00420f441e790b308720dda010c00500063da40968eb5083a3e3200ac003000a012401080150436002c69d8023004e470466592632432015c21c804c804f000c002934f1e9e023409640238092009c1064021809203ea00ac005009200540e782471edd0056001800509ea4d3c0468e35025a3e2a000c001003d001e002823f0026007a001c0030b1200140038015008216c42d590b9230e0084164802303f6257c0338055013200ac4628076804702bc002804900863e540cd821a8043005400dc0af000a3dda00ac007002200b4003800f059a000c2c480150b5a09cc2ad86fa802b001c00181c7066a00440028049002a006c05580cb006a061c04b4015800616242d3804f000e071c0088077062e0b34024801507f600840c581d3200a05ea00ac1c7002201dc00782cd000a01240a1813b05761b4c01186fb0c8a3bdc44b900b002a10e401a8095002e01bc0a94015811a00440028049079600541b58035012a005c0e94007800e007c0018069000a01247f291c10102000484685b100b602bc4ac81831f2900be10c865b007d001e00f80030b120014003807b1e363f940098055000206fc00b82df02f9001e00f8003000a012400381f10672004c94991c1231a00bc0008547008900be002801702a606f40be81331df100a64628146800f3f94001c005000e000c072895f011a056c0a785ad22fe161424882c30051000e003800300e900a600286a300a6080a007c04900221d62001c04901f6001c007801f0002204471b8005037e00fc014802f0dea1bbc7ba8f69000611ec0a58299024100be00287be801f001c002804900221d643df4007801e001c00ec00500920b340088086801f001c0028011001e00b489d92fa801f02bc0038005009203ec7bb82c904ad001e023800f0126007c0248033003a07ec03285b1005e00dc08d818901a600ac4778006806f02bc002804900850076007803709da00740484037809201fc0674033808e003c0198065007e020c035803680cb001402380af001e3d440bf80490912018c880820d01e63e5c16980a701e1011e0078093003e0014000800b059e01940358317004e25b43d587f90682011a035c049019e) (ReplayFast.packedGroup 3 0x75c1b4808a8013007c0578013001204e4001800524b6018a004c01f002607ec02480b709da024c0578003000a00340a681f50d160f247c7802b03521304004400d86124acc0f6807d03b1001e000801100ee001c00680c3018207ac09f400d801a07ec008807700ba180c01580b3003100360088049001a005c0a9817d01860474199803c801b07ec03b80af00620034015821300ba228c06181171002088499c400d800a000c024800e800f004400080af00060014024800d000e00c401a800f8982010a006c2c90036000600e8000800f004403b800f000a012400b811d021a03ec2e9802480030004003400b8132)) (q (ReplayFast.packedGroup 2 0xc0028f8e801b001c0008009001601242cf80ef043207ec00689a302b1003603c809e801700240fb801f015e0014024805f02a606f409c811d001601cc38184ed0656194481f825d2472225c44e87ed02161f9c3f1877303c617ac925817d031a1434111821f05c61d343a7868f0d861af48c186e10566) (q (ReplayFast.packedGroup 1 0x1b40a68139090e041a001c0af000600140248f8f0b3e03ea003c00103f6001c004800b04320044006800e80230124036814d00f20162007c001015e) (ReplayFast.packedGroup 0 0x402480070006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33519 : (runProg 6 (evenMask 217) (s33519,get4 s33519 0) p33519).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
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
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3911 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4393 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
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
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [60] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 58] [60] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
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
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6687 := (m.poolC false [53, 63] [60] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6707 := (m.poolC false [57, 63] [60] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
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
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h28 h39 h44 h56 h64 h72 h76 h80 h84 h103 h108 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u79 := (R u80 (R u76 (R u72 Z808 72) 76) 80)
  have u96 := (R u80 (R u76 (R u72 Z820 72) 76) 80)
  have u112 := (R u80 (R u76 (R u72 Z821 72) 76) 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s33519 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3619,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1112,(R Z5219 u79 79),Z1112,Z1112⟩,⟨Z1967,(R Z5736 u96 96),Z1967,Z1967⟩,⟨(R u56 Z2794 56),Z6588,(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨(R (R Z167 u8 8) u12 12),Z3848,(R (R Z167 u8 8) u12 12),(R (R Z167 u8 8) u12 12)⟩,⟨Z1335,(R Z5312 u79 79),Z1335,Z1335⟩,⟨Z2203,(R Z5986 u28 28),Z2203,Z2203⟩,⟨Z2992,(R (R Z6838 u28 28) u64 64),Z2992,Z2992⟩⟩,⟨⟨(R u1 Z420 1),Z4345,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u93 Z1499 93),(R Z5468 u112 112),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R Z6190 u28 28),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨(R Z3104 u108 108),(R Z7343 u28 28),(R Z3104 u108 108),(R Z3104 u108 108)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4571 u112 112),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1789,(R Z5598 u96 96),Z1789,Z1789⟩,⟨(R u49 Z2591 49),Z6434,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3357,(R (R Z7659 u24 24) u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3677,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1143,(R Z5240 u79 79),Z1143,Z1143⟩,⟨(R u39 Z1999 39),(R Z5769 u112 112),(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u56 Z2843 56),Z6658,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u14 Z264 14),Z3878,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨Z1376,(R (R (R Z5368 u84 84) u96 96) u112 112),Z1376,Z1376⟩,⟨(R u44 Z2250 44),Z6022,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3020,Z7029,Z3020,Z3020⟩⟩,⟨⟨(R u76 Z500 76),Z4448,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u29 Z1554 29),(R Z5500 u112 112),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2502 49),Z6238,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3198,(R Z7508 u24 24),Z3198,Z3198⟩⟩,⟨⟨Z927,Z4612,Z927,Z927⟩,⟨Z1828,Z5624,Z1828,Z1828⟩,⟨(R u56 Z2647 56),(R Z6474 u24 24),(R u56 Z2647 56),(R u56 Z2647 56)⟩,⟨Z3454,(R Z7695 u28 28),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3735,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1180,(R (R Z5259 u79 79) u96 96),Z1180,Z1180⟩,⟨(R u45 Z2089 45),Z5801,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u113 Z2939 113),Z6690,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z317,(R (R Z4211 u79 79) u96 96),Z317,Z317⟩,⟨Z1409,(R Z5397 u84 84),Z1409,Z1409⟩,⟨(R u109 Z2315 109),Z6078,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3041,Z7148,Z3041,Z3041⟩⟩,⟨⟨(R u76 Z547 76),(R Z4513 u96 96),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z5536 u96 96),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2521 113),Z6288,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3244,Z7542,Z3244,Z3244⟩⟩,⟨⟨Z959,(R Z4675 u112 112),Z959,Z959⟩,⟨Z1856,(R Z5661 u96 96),Z1856,Z1856⟩,⟨Z2731,(R Z6504 u28 28),Z2731,Z2731⟩,⟨Z3503,(R (R Z7731 u28 28) u64 64),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3794,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u29 Z1267 29),(R Z5283 u79 79),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2161,(R Z5855 u112 112),Z2161,Z2161⟩,⟨Z2972,(R Z6805 u64 64),Z2972,Z2972⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),(R Z4265 u84 84),(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5437,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u45 Z2332 45),Z6132,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R (R Z3074 u28 28) u64 64),(R Z7243 u28 28),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4543 u96 96),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1735,Z5558,Z1735,Z1735⟩,⟨(R u113 Z2553 113),(R Z6398 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3318,Z7608,Z3318,Z3318⟩⟩,⟨⟨(R (R Z1015 u24 24) u28 28),(R Z4707 u112 112),(R (R Z1015 u24 24) u28 28),(R (R Z1015 u24 24) u28 28)⟩,⟨Z1924,(R Z5708 u96 96),Z1924,Z1924⟩,⟨Z2777,Z6550,Z2777,Z2777⟩,⟨Z3564,(R Z7775 u64 64),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3635,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1118 u24 24),(R Z5223 u79 79),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1973,(R Z5741 u96 96),Z1973,Z1973⟩,⟨(R u39 Z2803 39),(R Z6599 u64 64),(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨(R u72 Z180 72),Z3855,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1347,(R Z5330 u84 84),Z1347,Z1347⟩,⟨Z2235,Z5994,Z2235,Z2235⟩,⟨Z2996,Z6848,Z2996,Z2996⟩⟩,⟨⟨Z455,Z4367,Z455,Z455⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5474,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z6200,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7390,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4584,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1813 u103 103),(R (R Z5603 u96 96) u112 112),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2605 113),(R Z6446 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3375,(R (R Z7666 u24 24) u64 64),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3684,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1147,(R Z5245 u79 79),Z1147,Z1147⟩,⟨(R u39 Z2032 39),(R Z5774 u112 112),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R (R u56 (R Z2862 u24 24) 56) u64 64),Z6666,(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u72 Z276 72),Z3882,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R Z1383 u28 28),(R Z5375 u84 84),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u44 Z2263 44),(R Z6028 u64 64),(R u44 Z2263 44),(R u44 Z2263 44)⟩,⟨Z3025,(R Z7084 u28 28),Z3025,Z3025⟩⟩,⟨⟨Z512,Z4465,Z512,Z512⟩,⟨(R u29 Z1564 29),Z5508,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2508 113),(R Z6252 u28 28),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3206,(R Z7513 u28 28),Z3206,Z3206⟩⟩,⟨⟨(R Z932 u84 84),Z4649,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u44 Z1832 44),(R Z5638 u112 112),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R Z2675 u120 120),(R Z6482 u24 24),(R Z2675 u120 120),(R Z2675 u120 120)⟩,⟨Z3460,(R Z7703 u28 28),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3758,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1193,(R (R Z5265 u79 79) u96 96),Z1193,Z1193⟩,⟨(R u109 Z2116 109),(R Z5810 u112 112),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2949,(R Z6700 u64 64),Z2949,Z2949⟩⟩,⟨⟨(R Z321 u8 8),(R Z4228 u79 79),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u76 Z1442 76),(R Z5405 u84 84),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u109 Z2319 109),Z6088,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3045,(R Z7204 u28 28),Z3045,Z3045⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R Z4525 u96 96),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5541 u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2525 49),(R Z6354 u24 24),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3258,(R Z7556 u64 64),Z3258,Z3258⟩⟩,⟨⟨Z980,Z4688,Z980,Z980⟩,⟨(R Z1865 u108 108),Z5669,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2742,(R Z6516 u28 28),Z2742,Z2742⟩,⟨Z3512,(R Z7740 u64 64),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3823,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1292 93),(R Z5295 u79 79),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2183 u108 108),(R Z5867 u112 112),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2978,(R (R Z6818 u24 24) u28 28),Z2978,Z2978⟩⟩,⟨⟨(R u72 Z392 72),(R Z4278 u84 84),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u93 Z1487 93),Z5444,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2337 45),Z6150,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3083,(R (R Z7247 u28 28) u64 64),Z3083,Z3083⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),(R Z4548 u96 96),(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨Z1752,Z5570,Z1752,Z1752⟩,⟨(R u113 Z2557 113),(R Z6403 u24 24),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3324,(R (R Z7634 u24 24) u28 28),Z3324,Z3324⟩⟩,⟨⟨(R u29 Z1051 29),Z4732,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1940,(R Z5714 u96 96),Z1940,Z1940⟩,⟨(R Z2781 u120 120),Z6558,(R Z2781 u120 120),(R Z2781 u120 120)⟩,⟨Z3574,Z7808,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3642,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1128,(R Z5228 u79 79),Z1128,Z1128⟩,⟨(R u39 Z1981 39),(R (R Z5746 u96 96) u112 112),(R u39 Z1981 39),(R u39 Z1981 39)⟩,⟨Z2831,Z6612,Z2831,Z2831⟩⟩,⟨⟨(R u1 Z200 1),Z3861,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1353,(R Z5345 u84 84),Z1353,Z1353⟩,⟨(R Z2239 u108 108),Z6006,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3000,Z6859,Z3000,Z3000⟩⟩,⟨⟨(R u14 Z476 14),Z4385,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u29 Z1507 29),Z5488,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2490 49),Z6214,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7493,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z895,Z4593,Z895,Z895⟩,⟨Z1818,Z5608,Z1818,Z1818⟩,⟨(R u113 Z2615 113),(R Z6454 u24 24),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3413,(R Z7678 u24 24),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3706,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1167,(R Z5249 u79 79),Z1167,Z1167⟩,⟨(R u56 (R u39 Z2038 39) 56),(R Z5780 u112 112),(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨Z2893,Z6676,Z2893,Z2893⟩⟩,⟨⟨(R u72 Z286 72),Z3886,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1395,(R Z5380 u84 84),Z1395,Z1395⟩,⟨(R u44 (R Z2268 u12 12) 44),Z6038,(R u44 (R Z2268 u12 12) 44),(R u44 (R Z2268 u12 12) 44)⟩,⟨Z3030,(R Z7096 u28 28),Z3030,Z3030⟩⟩,⟨⟨Z530,(R Z4472 u96 96),Z530,Z530⟩,⟨(R u29 Z1568 29),Z5522,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2512 113),Z6272,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3211,(R Z7519 u28 28),Z3211,Z3211⟩⟩,⟨⟨Z941,(R Z4655 u112 112),Z941,Z941⟩,⟨(R u44 Z1836 44),(R Z5646 u112 112),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R (R Z2679 u84 84) u120 120),(R Z6488 u24 24),(R (R Z2679 u84 84) u120 120),(R (R Z2679 u84 84) u120 120)⟩,⟨Z3465,(R Z7719 u28 28),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3763,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1198,(R (R Z5272 u79 79) u112 112),Z1198,Z1198⟩,⟨Z2136,Z5842,Z2136,Z2136⟩,⟨Z2959,(R Z6712 u64 64),Z2959,Z2959⟩⟩,⟨⟨(R u72 Z380 72),(R (R Z4234 u79 79) u112 112),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R (R Z1461 u84 84) u96 96),(R Z5420 u96 96),(R (R Z1461 u84 84) u96 96),(R (R Z1461 u84 84) u96 96)⟩,⟨(R u109 Z2323 109),Z6102,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3049,Z7224,Z3049,Z3049⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R Z4531 u96 96),(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5548,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2529 49),Z6368,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3263,(R (R Z7577 u24 24) u64 64),Z3263,Z3263⟩⟩,⟨⟨(R Z985 u84 84),(R Z4699 u112 112),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R Z1869 u108 108),Z5677,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u56 Z2748 56),(R Z6528 u28 28),(R u56 Z2748 56),(R u56 Z2748 56)⟩,⟨Z3531,Z7746,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3830,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1315,(R Z5300 u79 79),Z1315,Z1315⟩,⟨Z2187,Z5958,Z2187,Z2187⟩,⟨Z2984,(R (R Z6828 u24 24) u64 64),Z2984,Z2984⟩⟩,⟨⟨(R u80 (R u72 Z396 72) 80),(R (R Z4294 u84 84) u112 112),(R u80 (R u72 Z396 72) 80),(R u80 (R u72 Z396 72) 80)⟩,⟨(R u93 Z1491 93),(R Z5455 u96 96),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2361 109),Z6158,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3091,(R Z7286 u64 64),Z3091,Z3091⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z4556,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨Z1759,Z5575,Z1759,Z1759⟩,⟨(R u49 Z2577 49),Z6410,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3328,(R (R Z7639 u24 24) u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u93 Z1070 93),(R Z5208 u79 79),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1948,(R Z5719 u96 96),Z1948,Z1948⟩,⟨Z2785,(R Z6567 u64 64),Z2785,Z2785⟩,⟨Z3595,Z7835,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3649,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1137,(R Z5233 u79 79),Z1137,Z1137⟩,⟨(R u39 Z1989 39),Z5754,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R (R Z2837 u103 103) u120 120),(R Z6627 u64 64),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z247,Z3874,Z247,Z247⟩,⟨Z1357,(R Z5357 u84 84),Z1357,Z1357⟩,⟨(R u44 Z2244 44),Z6014,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3008,(R Z6877 u64 64),Z3008,Z3008⟩⟩,⟨⟨(R u76 Z488 76),(R Z4403 u112 112),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u93 Z1531 93),Z5493,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2496 49),Z6222,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R Z3182 u64 64),(R Z7503 u24 24),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z906,(R Z4602 u112 112),Z906,Z906⟩,⟨(R u44 Z1823 44),Z5615,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u56 Z2633 56),(R Z6462 u24 24),(R u56 Z2633 56),(R u56 Z2633 56)⟩,⟨Z3427,(R (R Z7686 u24 24) u64 64),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3726,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1172 u24 24),(R Z5255 u79 79),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u72 Z2069 72),Z5787,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R u113 Z2921 113),Z6684,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z300,(R Z4197 u79 79),Z300,Z300⟩,⟨Z1404,(R (R Z5385 u84 84) u112 112),Z1404,Z1404⟩,⟨(R u45 Z2304 45),(R Z6058 u28 28),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3034,(R Z7122 u28 28),Z3034,Z3034⟩⟩,⟨⟨Z538,(R Z4494 u112 112),Z538,Z538⟩,⟨(R u93 Z1594 93),Z5529,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2516 113),Z6280,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R Z3235 u64 64),(R Z7530 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z953,Z4668,Z953,Z953⟩,⟨Z1847,(R Z5656 u96 96),Z1847,Z1847⟩,⟨(R u113 Z2708 113),(R Z6496 u28 28),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3495,(R Z7727 u28 28),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3771,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R (R Z1249 u84 84) u96 96) u120 120),(R Z5278 u79 79),(R (R (R Z1249 u84 84) u96 96) u120 120),(R (R (R Z1249 u84 84) u96 96) u120 120)⟩,⟨(R u44 Z2150 44),Z5850,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2965,(R Z6768 u28 28),Z2965,Z2965⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R Z4248 u79 79),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u29 Z1473 29),Z5425,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2328 109),(R Z6122 u24 24),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3054,(R Z7232 u24 24),Z3054,Z3054⟩⟩,⟨⟨(R u76 Z605 76),(R (R Z4535 u96 96) u112 112),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1712,Z5553,Z1712,Z1712⟩,⟨(R u113 Z2549 113),Z6382,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R (R (R Z3314 u96 96) u112 112) u120 120),(R Z7584 u28 28),(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩,⟨⟨Z993,(R Z4703 u112 112),Z993,Z993⟩,⟨(R u109 Z1905 109),Z5697,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2759,Z6538,Z2759,Z2759⟩,⟨Z3540,(R Z7762 u64 64),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z3842,(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨(R Z1328 u28 28),(R (R Z5305 u79 79) u112 112),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u44 Z2192 44),Z5974,(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨Z2988,(R Z6833 u28 28),Z2988,Z2988⟩⟩,⟨⟨(R u72 Z402 72),Z4334,(R u72 Z402 72),(R u72 Z402 72)⟩,⟨(R u93 Z1495 93),(R Z5461 u96 96),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2383 45),Z6178,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3100,(R (R Z7332 u24 24) u28 28),Z3100,Z3100⟩⟩,⟨⟨(R Z750 u13 13),Z4566,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨Z1765,(R Z5580 u112 112),Z1765,Z1765⟩,⟨(R u49 Z2587 49),Z6426,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3339,(R Z7643 u24 24),Z3339,Z3339⟩⟩,⟨⟨(R u93 Z1083 93),(R Z5213 u79 79),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1957,(R Z5724 u96 96),Z1957,Z1957⟩,⟨(R u56 (R u39 Z2790 39) 56),Z6580,(R u56 (R u39 Z2790 39) 56),(R u56 (R u39 Z2790 39) 56)⟩,⟨Z3615,(R Z7848 u64 64),Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3620,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1114,(R Z5220 u79 79),Z1114,Z1114⟩,⟨Z1969,(R Z5737 u96 96),Z1969,Z1969⟩,⟨(R u56 (R u39 Z2795 39) 56),Z6592,(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨(R u76 (R u72 Z172 72) 76),Z3849,(R u76 (R u72 Z172 72) 76),(R u76 (R u72 Z172 72) 76)⟩,⟨Z1342,(R Z5317 u84 84),Z1342,Z1342⟩,⟨Z2209,(R Z5988 u28 28),Z2209,Z2209⟩,⟨Z2993,Z6839,Z2993,Z2993⟩⟩,⟨⟨(R u1 Z421 1),(R Z4349 u112 112),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1500,Z5470,Z1500,Z1500⟩,⟨(R u45 Z2394 45),(R Z6192 u28 28),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7350 u28 28),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4572 u112 112),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1799,(R Z5599 u96 96),Z1799,Z1799⟩,⟨(R u113 Z2602 113),Z6436,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3359,(R Z7661 u24 24),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3679,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1144,(R Z5241 u79 79),Z1144,Z1144⟩,⟨(R u39 Z2001 39),Z5771,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u56 Z2846 56),Z6660,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u14 Z265 14),Z3879,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨Z1380,(R (R Z5370 u84 84) u96 96),Z1380,Z1380⟩,⟨(R u44 Z2253 44),Z6024,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3022,(R Z7030 u64 64),Z3022,Z3022⟩⟩,⟨⟨(R u76 Z501 76),(R Z4449 u112 112),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u29 Z1555 29),(R Z5501 u112 112),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2505 49),Z6242,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3199,(R Z7509 u24 24),Z3199,Z3199⟩⟩,⟨⟨Z928,Z4616,Z928,Z928⟩,⟨(R u44 Z1829 44),(R Z5633 u112 112),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2652,(R Z6476 u24 24),Z2652,Z2652⟩,⟨Z3455,(R (R Z7696 u28 28) u64 64),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3739,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1181,(R (R Z5261 u79 79) u96 96),Z1181,Z1181⟩,⟨Z2107,(R Z5802 u112 112),Z2107,Z2107⟩,⟨Z2942,Z6692,Z2942,Z2942⟩⟩,⟨⟨(R u39 Z318 39),(R (R Z4212 u79 79) u96 96),(R u39 Z318 39),(R u39 Z318 39)⟩,⟨Z1410,(R (R Z5398 u84 84) u112 112),Z1410,Z1410⟩,⟨(R u109 Z2316 109),Z6080,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3042,Z7165,Z3042,Z3042⟩⟩,⟨⟨(R u76 Z548 76),(R Z4515 u96 96),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R (R Z5537 u96 96) u112 112),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64)⟩,⟨Z2522,(R Z6290 u64 64),Z2522,Z2522⟩,⟨Z3245,Z7543,Z3245,Z3245⟩⟩,⟨⟨Z960,(R Z4676 u112 112),Z960,Z960⟩,⟨Z1857,(R Z5662 u96 96),Z1857,Z1857⟩,⟨Z2734,(R Z6510 u28 28),Z2734,Z2734⟩,⟨Z3505,Z7733,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3799,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1281 93),(R Z5284 u79 79),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2171,(R Z5856 u112 112),Z2171,Z2171⟩,⟨Z2973,(R Z6806 u24 24),Z2973,Z2973⟩⟩,⟨⟨(R u72 Z389 72),(R (R Z4270 u84 84) u96 96),(R u72 Z389 72),(R u72 Z389 72)⟩,⟨(R u93 Z1484 93),(R Z5438 u112 112),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6140,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3079,(R Z7244 u28 28),Z3079,Z3079⟩⟩,⟨⟨(R u14 Z689 14),(R Z4544 u96 96),(R u14 Z689 14),(R u14 Z689 14)⟩,⟨Z1736,Z5566,Z1736,Z1736⟩,⟨(R u113 Z2554 113),(R Z6399 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3319,(R Z7622 u64 64),Z3319,Z3319⟩⟩,⟨⟨Z1042,(R Z4708 u112 112),Z1042,Z1042⟩,⟨Z1934,(R Z5710 u96 96),Z1934,Z1934⟩,⟨Z2778,Z6552,Z2778,Z2778⟩,⟨Z3566,(R Z7786 u64 64),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3637,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1119 u24 24),(R (R Z5224 u79 79) u96 96),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1974,(R Z5742 u96 96),Z1974,Z1974⟩,⟨(R u39 Z2804 39),(R Z6600 u64 64),(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨(R u76 Z182 76),Z3856,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1348,(R (R Z5335 u84 84) u112 112),Z1348,Z1348⟩,⟨(R Z2236 u108 108),Z5996,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2997,Z6850,Z2997,Z2997⟩⟩,⟨⟨Z459,Z4373,Z459,Z459⟩,⟨(R u29 Z1504 29),(R Z5476 u112 112),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2398 45),Z6204,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7391 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4585,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1814 u103 103),(R Z5605 u96 96),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2612 113),(R Z6448 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3382,(R Z7673 u24 24),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3686,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1148,(R Z5246 u79 79),Z1148,Z1148⟩,⟨(R u56 (R u39 Z2033 39) 56),Z5776,(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨(R (R u56 (R Z2864 u24 24) 56) u64 64),Z6668,(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u72 Z277 72),Z3883,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1388,(R Z5376 u84 84),Z1388,Z1388⟩,⟨(R u44 (R Z2264 u12 12) 44),Z6030,(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,⟨Z3026,Z7087,Z3026,Z3026⟩⟩,⟨⟨Z524,Z4467,Z524,Z524⟩,⟨(R u29 Z1565 29),(R Z5510 u96 96),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2509 113),Z6254,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3207,(R Z7514 u28 28),Z3207,Z3207⟩⟩,⟨⟨(R Z933 u84 84),Z4651,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u44 Z1833 44),Z5640,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R (R Z2676 u84 84) u120 120),(R Z6484 u24 24),(R (R Z2676 u84 84) u120 120),(R (R Z2676 u84 84) u120 120)⟩,⟨Z3462,(R (R Z7704 u28 28) u64 64),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3759,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1195,(R (R Z5266 u79 79) u96 96),Z1195,Z1195⟩,⟨(R u109 Z2121 109),(R Z5838 u112 112),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2950,Z6704,Z2950,Z2950⟩⟩,⟨⟨(R u72 Z329 72),(R Z4229 u79 79),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1443,(R (R Z5409 u84 84) u112 112),Z1443,Z1443⟩,⟨(R u109 Z2320 109),Z6090,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3046,Z7207,Z3046,Z3046⟩⟩,⟨⟨(R u76 Z593 76),(R Z4527 u96 96),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5542,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2526 49),(R Z6358 u28 28),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3259,Z7559,Z3259,Z3259⟩⟩,⟨⟨Z981,Z4689,Z981,Z981⟩,⟨(R Z1866 u108 108),Z5670,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u56 Z2745 56),(R Z6518 u28 28),(R u56 Z2745 56),(R u56 Z2745 56)⟩,⟨Z3517,Z7742,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3826,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1293 93),(R Z5296 u79 79),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2184 u108 108),(R Z5868 u112 112),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2979,(R Z6819 u24 24),Z2979,Z2979⟩⟩,⟨⟨(R u80 (R u72 Z393 72) 80),(R Z4280 u84 84),(R u80 (R u72 Z393 72) 80),(R u80 (R u72 Z393 72) 80)⟩,⟨(R u93 Z1488 93),Z5447,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6152,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3085,(R Z7256 u64 64),Z3085,Z3085⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),(R Z4550 u96 96),(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨Z1753,Z5571,Z1753,Z1753⟩,⟨(R u113 Z2558 113),(R Z6404 u24 24),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3325,(R (R Z7635 u24 24) u28 28),Z3325,Z3325⟩⟩,⟨⟨(R u29 Z1056 29),(R (R (R Z5197 u79 79) u84 84) u96 96),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1943,(R Z5715 u96 96),Z1943,Z1943⟩,⟨(R Z2782 u120 120),Z6560,(R Z2782 u120 120),(R Z2782 u120 120)⟩,⟨Z3575,Z7810,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3644,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1132,(R Z5229 u79 79),Z1132,Z1132⟩,⟨(R u39 Z1983 39),(R Z5750 u96 96),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R (R Z2834 u103 103) u120 120),Z6616,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R u1 Z206 1),Z3866,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1354,(R (R Z5347 u84 84) u112 112),Z1354,Z1354⟩,⟨(R Z2240 u108 108),Z6008,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3003,(R Z6862 u64 64),Z3003,Z3003⟩⟩,⟨⟨(R u14 Z477 14),Z4393,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R Z5489 u112 112),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u49 Z2492 49),Z6216,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3158,(R Z7500 u64 64),Z3158,Z3158⟩⟩,⟨⟨Z896,Z4596,Z896,Z896⟩,⟨(R u44 Z1820 44),Z5610,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u113 Z2616 113),(R Z6456 u24 24),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3417,(R Z7680 u24 24),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3715,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1169 u24 24),(R Z5251 u79 79),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2041,(R Z5781 u112 112),Z2041,Z2041⟩,⟨(R u49 Z2895 49),Z6680,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u72 Z289 72),(R Z3911 u84 84),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1396,(R Z5381 u84 84),Z1396,Z1396⟩,⟨(R u45 Z2297 45),Z6046,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3031,Z7103,Z3031,Z3031⟩⟩,⟨⟨Z531,Z4490,Z531,Z531⟩,⟨(R u29 Z1569 29),Z5523,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2513 113),Z6274,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3232 u64 64),(R Z7520 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z942,(R Z4656 u112 112),Z942,Z942⟩,⟨Z1837,Z5652,Z1837,Z1837⟩,⟨(R (R Z2680 u84 84) u120 120),(R (R Z6490 u24 24) u64 64),(R (R Z2680 u84 84) u120 120),(R (R Z2680 u84 84) u120 120)⟩,⟨Z3467,(R (R Z7722 u28 28) u64 64),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3764,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1199,(R Z5274 u79 79),Z1199,Z1199⟩,⟨(R u44 Z2138 44),(R Z5844 u112 112),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z2961,(R Z6737 u28 28),Z2961,Z2961⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R (R Z4235 u79 79) u112 112),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u29 Z1468 29),Z5421,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2324 109),Z6108,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3050,Z7225,Z3050,Z3050⟩⟩,⟨⟨(R u76 Z599 76),(R Z4532 u96 96),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5549,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2530 49),Z6370,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3291,(R Z7579 u28 28),Z3291,Z3291⟩⟩,⟨⟨(R Z986 u84 84),(R Z4700 u112 112),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R Z1870 u108 108),(R Z5688 u112 112),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u56 Z2749 56),(R (R Z6530 u28 28) u64 64),(R u56 Z2749 56),(R u56 Z2749 56)⟩,⟨Z3533,(R Z7747 u64 64),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3831,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1316,(R Z5301 u79 79),Z1316,Z1316⟩,⟨(R Z2188 u108 108),Z5962,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2985,(R Z6829 u28 28),Z2985,Z2985⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),(R (R Z4295 u84 84) u112 112),(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨(R u93 Z1492 93),(R Z5457 u96 96),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2363 109),(R Z6166 u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3093,(R Z7308 u24 24),Z3093,Z3093⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z4561,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨Z1761,Z5576,Z1761,Z1761⟩,⟨(R u49 Z2578 49),Z6412,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3333,(R (R Z7640 u24 24) u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u93 Z1076 93),(R Z5210 u79 79),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1949,(R (R Z5720 u96 96) u112 112),Z1949,Z1949⟩,⟨(R Z2786 u120 120),(R Z6568 u64 64),(R Z2786 u120 120),(R Z2786 u120 120)⟩,⟨Z3596,Z7844,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3651,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1139,(R Z5234 u79 79),Z1139,Z1139⟩,⟨(R u39 Z1993 39),Z5755,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R (R Z2838 u103 103) u120 120),(R Z6628 u64 64),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R u14 Z255 14),Z3875,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1358,(R (R Z5358 u84 84) u112 112),Z1358,Z1358⟩,⟨(R u44 Z2245 44),Z6016,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3009,Z6951,Z3009,Z3009⟩⟩,⟨⟨(R u76 Z489 76),Z4409,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u93 Z1533 93),(R Z5494 u112 112),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2497 49),Z6224,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3183,(R Z7504 u24 24),Z3183,Z3183⟩⟩,⟨⟨Z907,(R Z4603 u112 112),Z907,Z907⟩,⟨Z1825,Z5616,Z1825,Z1825⟩,⟨(R u56 Z2639 56),(R Z6464 u24 24),(R u56 Z2639 56),(R u56 Z2639 56)⟩,⟨Z3430,(R (R Z7687 u24 24) u64 64),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3729,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1173 u24 24),(R Z5256 u79 79),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R (R (R Z2077 u103 103) u112 112) u120 120),Z5788,(R (R (R Z2077 u103 103) u112 112) u120 120),(R (R (R Z2077 u103 103) u112 112) u120 120)⟩,⟨(R u113 Z2928 113),(R Z6686 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z314,(R Z4198 u79 79),Z314,Z314⟩,⟨Z1406,(R Z5387 u84 84),Z1406,Z1406⟩,⟨(R u45 (R Z2312 u13 13) 45),(R Z6060 u28 28),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z3035,(R Z7126 u28 28),Z3035,Z3035⟩⟩,⟨⟨(R u76 Z541 76),(R Z4495 u112 112),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R (R (R Z1627 u16 16) u24 24) u28 28),(R Z5532 u96 96),(R (R (R Z1627 u16 16) u24 24) u28 28),(R (R (R Z1627 u16 16) u24 24) u28 28)⟩,⟨(R u113 Z2517 113),Z6282,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3237,Z7531,Z3237,Z3237⟩⟩,⟨⟨Z954,Z4672,Z954,Z954⟩,⟨Z1848,(R Z5657 u96 96),Z1848,Z1848⟩,⟨(R u113 Z2713 113),(R Z6498 u28 28),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3496,(R Z7728 u28 28),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3773,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1254,(R Z5279 u79 79),Z1254,Z1254⟩,⟨(R u44 Z2151 44),Z5851,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2967,(R Z6794 u24 24),Z2967,Z2967⟩⟩,⟨⟨(R u72 Z385 72),(R Z4250 u79 79),(R u72 Z385 72),(R u72 Z385 72)⟩,⟨(R u29 Z1474 29),(R Z5426 u112 112),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2329,(R Z6124 u24 24),Z2329,Z2329⟩,⟨(R u44 Z3055 44),(R (R Z7237 u24 24) u64 64),(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R (R Z4536 u96 96) u112 112),(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨Z1723,(R Z5554 u112 112),Z1723,Z1723⟩,⟨(R u113 Z2550 113),Z6386,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨(R (R (R Z3315 u96 96) u112 112) u120 120),(R Z7585 u28 28),(R (R (R Z3315 u96 96) u112 112) u120 120),(R (R (R Z3315 u96 96) u112 112) u120 120)⟩⟩,⟨⟨Z999,(R Z4704 u112 112),Z999,Z999⟩,⟨(R u109 Z1906 109),(R Z5699 u112 112),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2768,Z6540,Z2768,Z2768⟩,⟨Z3542,(R Z7767 u64 64),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3843,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R Z1329 u28 28),(R (R Z5306 u79 79) u112 112),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R u44 Z2197 44),Z5978,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z2989,(R Z6835 u28 28),Z2989,Z2989⟩⟩,⟨⟨Z406,Z4336,Z406,Z406⟩,⟨(R u93 Z1496 93),(R Z5462 u96 96),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6182,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨(R Z3101 u108 108),(R Z7334 u24 24),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z830,Z4567,Z830,Z830⟩,⟨(R u39 Z1770 39),Z5584,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2588 49),Z6428,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3351,(R Z7646 u24 24),Z3351,Z3351⟩⟩,⟨⟨Z1095,(R Z5215 u79 79),Z1095,Z1095⟩,⟨Z1962,(R Z5732 u96 96),Z1962,Z1962⟩,⟨(R u56 Z2791 56),Z6582,(R u56 Z2791 56),(R u56 Z2791 56)⟩,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3632,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1116 u24 24),(R Z5221 u79 79),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1971,(R (R Z5738 u96 96) u112 112),Z1971,Z1971⟩,⟨(R u56 Z2796 56),Z6596,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u76 Z176 76),Z3850,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1344,(R (R Z5322 u84 84) u112 112),Z1344,Z1344⟩,⟨Z2215,Z5990,Z2215,Z2215⟩,⟨Z2994,Z6840,Z2994,Z2994⟩⟩,⟨⟨(R u65 Z441 65),(R Z4350 u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1501 29),Z5471,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2395 45),Z6194,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7352 u28 28) u64 64),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4579,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1800,(R Z5601 u96 96),Z1800,Z1800⟩,⟨(R u113 Z2603 113),Z6438,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3372,(R Z7662 u24 24),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z35,Z3680,Z35,Z35⟩,⟨Z1145,(R (R Z5242 u79 79) u112 112),Z1145,Z1145⟩,⟨(R u39 Z2002 39),Z5772,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R u56 Z2852 56),Z6662,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u14 Z267 14),Z3880,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R Z1381 u28 28),(R (R Z5371 u84 84) u96 96),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u44 Z2254 44),(R Z6026 u64 64),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3023,(R Z7042 u28 28),Z3023,Z3023⟩⟩,⟨⟨Z505,(R Z4451 u112 112),Z505,Z505⟩,⟨(R u29 Z1556 29),(R Z5502 u112 112),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2506 113),(R Z6246 u24 24),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3201,(R Z7510 u24 24),Z3201,Z3201⟩⟩,⟨⟨(R Z930 u84 84),Z4619,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1830,Z5635,Z1830,Z1830⟩,⟨Z2662,(R Z6478 u24 24),Z2662,Z2662⟩,⟨Z3456,(R Z7701 u28 28),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3741,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1183,(R (R Z5262 u79 79) u96 96),Z1183,Z1183⟩,⟨(R u109 Z2110 109),(R Z5808 u112 112),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2946,Z6694,Z2946,Z2946⟩⟩,⟨⟨(R u39 Z319 39),(R Z4216 u79 79),(R u39 Z319 39),(R u39 Z319 39)⟩,⟨Z1411,(R Z5401 u84 84),Z1411,Z1411⟩,⟨(R u109 Z2317 109),Z6082,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3043,(R Z7166 u64 64),Z3043,Z3043⟩⟩,⟨⟨Z558,(R Z4516 u96 96),Z558,Z558⟩,⟨(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R Z5539 u96 96),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u49 Z2523 49),(R Z6292 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3246,Z7544,Z3246,Z3246⟩⟩,⟨⟨Z962,Z4683,Z962,Z962⟩,⟨Z1860,Z5666,Z1860,Z1860⟩,⟨(R u56 Z2736 56),(R Z6512 u28 28),(R u56 Z2736 56),(R u56 Z2736 56)⟩,⟨Z3506,Z7735,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3800,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1286 93),(R Z5292 u79 79),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2180,Z5860,Z2180,Z2180⟩,⟨Z2975,(R Z6807 u28 28),Z2975,Z2975⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R Z4274 u84 84),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u93 Z1485 93),Z5441,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2335 45),Z6146,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3080,(R Z7245 u28 28),Z3080,Z3080⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),(R Z4546 u96 96),(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨Z1749,(R Z5567 u112 112),Z1749,Z1749⟩,⟨(R u113 Z2555 113),(R Z6400 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3320,Z7625,Z3320,Z3320⟩⟩,⟨⟨(R u29 Z1044 29),Z4724,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1936,(R Z5711 u96 96),Z1936,Z1936⟩,⟨Z2779,Z6554,Z2779,Z2779⟩,⟨Z3570,Z7789,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3639,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1121 u24 24),(R Z5225 u79 79),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1975,(R (R Z5744 u96 96) u112 112),Z1975,Z1975⟩,⟨(R u39 Z2807 39),Z6608,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R u76 (R u72 Z185 72) 76),Z3857,(R u76 (R u72 Z185 72) 76),(R u76 (R u72 Z185 72) 76)⟩,⟨Z1349,(R Z5342 u84 84),Z1349,Z1349⟩,⟨(R Z2237 u108 108),Z5998,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z2998,(R Z6855 u64 64),Z2998,Z2998⟩⟩,⟨⟨(R u14 Z465 14),(R Z4378 u96 96),(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u29 Z1505 29),Z5478,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2420 109),Z6210,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7489 u24 24),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z883,Z4587,Z883,Z883⟩,⟨Z1815,(R Z5606 u96 96),Z1815,Z1815⟩,⟨(R u113 Z2613 113),(R (R Z6450 u24 24) u28 28),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3385,(R Z7674 u24 24),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3688,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1160,(R (R Z5247 u79 79) u96 96),Z1160,Z1160⟩,⟨(R u39 Z2035 39),Z5777,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R (R u56 (R Z2865 u24 24) 56) u64 64),(R Z6672 u64 64),(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩⟩,⟨⟨Z283,Z3884,Z283,Z283⟩,⟨Z1391,(R (R Z5377 u84 84) u112 112),Z1391,Z1391⟩,⟨(R u44 (R Z2266 u12 12) 44),Z6034,(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,⟨Z3028,Z7091,Z3028,Z3028⟩⟩,⟨⟨Z525,(R Z4469 u96 96),Z525,Z525⟩,⟨(R u29 Z1566 29),(R Z5516 u112 112),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2510 113),Z6256,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3208,(R Z7516 u28 28),Z3208,Z3208⟩⟩,⟨⟨Z934,Z4652,Z934,Z934⟩,⟨Z1834,(R Z5644 u112 112),Z1834,Z1834⟩,⟨(R (R Z2677 u84 84) u120 120),(R Z6486 u24 24),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩,⟨Z3463,(R Z7706 u28 28),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z87,Z3761,Z87,Z87⟩,⟨Z1196,(R (R Z5267 u79 79) u96 96),Z1196,Z1196⟩,⟨(R u109 Z2122 109),Z5840,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2953,(R Z6707 u64 64),Z2953,Z2953⟩⟩,⟨⟨(R u72 Z332 72),(R Z4232 u79 79),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u76 Z1449 76),(R (R Z5410 u84 84) u112 112),(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R u109 Z2321 109),Z6092,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3047,(R Z7216 u28 28),Z3047,Z3047⟩⟩,⟨⟨(R u76 Z594 76),(R Z4528 u96 96),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5545,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2527 49),Z6362,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3260,(R (R Z7567 u24 24) u28 28),Z3260,Z3260⟩⟩,⟨⟨(R Z983 u84 84),Z4692,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1867,Z5671,Z1867,Z1867⟩,⟨(R u56 Z2746 56),(R Z6520 u28 28),(R u56 Z2746 56),(R u56 Z2746 56)⟩,⟨Z3527,Z7743,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3827,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1304,(R Z5297 u79 79),Z1304,Z1304⟩,⟨(R Z2185 u108 108),(R Z5907 u24 24),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2982,(R Z6820 u24 24),Z2982,Z2982⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),(R Z4285 u84 84),(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨(R u93 Z1489 93),(R Z5449 u112 112),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6154,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3087,(R Z7282 u64 64),Z3087,Z3087⟩⟩,⟨⟨Z741,(R Z4551 u96 96),Z741,Z741⟩,⟨Z1755,(R Z5572 u112 112),Z1755,Z1755⟩,⟨Z2575,(R Z6406 u28 28),Z2575,Z2575⟩,⟨Z3326,(R (R Z7637 u24 24) u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u29 Z1057 29),(R (R Z5198 u79 79) u84 84),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1945,(R Z5716 u96 96),Z1945,Z1945⟩,⟨(R Z2783 u120 120),Z6562,(R Z2783 u120 120),(R Z2783 u120 120)⟩,⟨Z3589,(R Z7811 u64 64),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3645,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1133,(R (R Z5230 u79 79) u112 112),Z1133,Z1133⟩,⟨(R u39 Z1984 39),(R Z5751 u96 96),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R Z2835 u120 120),Z6620,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u65 Z221 65),Z3868,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1355,(R (R Z5352 u84 84) u96 96),Z1355,Z1355⟩,⟨Z2241,Z6010,Z2241,Z2241⟩,⟨Z3005,(R Z6873 u64 64),Z3005,Z3005⟩⟩,⟨⟨(R u14 Z478 14),(R Z4401 u112 112),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u29 Z1509 29),Z5491,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2493 49),Z6218,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R Z3180 u64 64),(R (R Z7501 u24 24) u28 28),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z897,Z4599,Z897,Z897⟩,⟨Z1821,Z5611,Z1821,Z1821⟩,⟨(R u113 Z2617 113),(R Z6458 u24 24),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3422,(R (R Z7681 u24 24) u64 64),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3719,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1170 u24 24),(R Z5252 u79 79),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u56 Z2044 56),(R Z5782 u112 112),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u49 Z2901 49),Z6682,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z292,Z3946,Z292,Z292⟩,⟨Z1400,(R Z5383 u84 84),Z1400,Z1400⟩,⟨(R u45 Z2300 45),(R Z6054 u24 24),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3032,(R Z7112 u24 24),Z3032,Z3032⟩⟩,⟨⟨(R Z534 u12 12),Z4491,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u93 Z1590 93),Z5525,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2514 113),Z6276,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R Z3233 u64 64),(R (R Z7521 u28 28) u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z943,Z4663,Z943,Z943⟩,⟨(R u44 Z1838 44),(R Z5653 u96 96),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2681,(R (R Z6492 u24 24) u64 64),Z2681,Z2681⟩,⟨Z3488,(R Z7725 u28 28),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3765,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1200,(R Z5275 u79 79),Z1200,Z1200⟩,⟨(R u44 Z2140 44),(R Z5845 u112 112),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z2962,Z6744,Z2962,Z2962⟩⟩,⟨⟨(R u72 Z382 72),(R (R Z4236 u79 79) u112 112),(R u72 Z382 72),(R u72 Z382 72)⟩,⟨(R u29 Z1470 29),Z5422,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2325 109),Z6114,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3051,(R Z7226 u64 64),Z3051,Z3051⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R (R Z4533 u96 96) u112 112),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5550,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2531 49),Z6372,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R (R Z3311 u112 112) u120 120),(R Z7580 u28 28),(R (R Z3311 u112 112) u120 120),(R (R Z3311 u112 112) u120 120)⟩⟩,⟨⟨Z988,(R Z4701 u112 112),Z988,Z988⟩,⟨Z1871,(R Z5693 u112 112),Z1871,Z1871⟩,⟨(R u56 Z2750 56),(R (R Z6532 u28 28) u64 64),(R u56 Z2750 56),(R u56 Z2750 56)⟩,⟨Z3536,(R Z7758 u64 64),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z139,Z3833,Z139,Z139⟩,⟨Z1317,(R Z5302 u79 79),Z1317,Z1317⟩,⟨Z2189,Z5964,Z2189,Z2189⟩,⟨Z2986,(R Z6830 u28 28),Z2986,Z2986⟩⟩,⟨⟨(R u72 Z398 72),(R Z4326 u96 96),(R u72 Z398 72),(R u72 Z398 72)⟩,⟨(R u93 Z1493 93),(R Z5458 u96 96),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R Z2381 u78 78) u112 112),Z6170,(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,⟨Z3096,(R Z7309 u28 28),Z3096,Z3096⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4563,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨Z1762,(R Z5578 u112 112),Z1762,Z1762⟩,⟨(R u49 Z2579 49),Z6416,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3335,(R (R Z7641 u24 24) u28 28),Z3335,Z3335⟩⟩,⟨⟨(R u93 Z1077 93),(R (R Z5211 u79 79) u96 96),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1951,(R Z5722 u96 96),Z1951,Z1951⟩,⟨Z2787,Z6572,Z2787,Z2787⟩,⟨Z3613,Z7846,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3672,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1140,(R (R Z5236 u79 79) u96 96),Z1140,Z1140⟩,⟨(R u39 Z1996 39),Z5758,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R Z2839 u103 103),Z6654,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u14 Z256 14),Z3876,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨Z1359,(R (R Z5363 u84 84) u96 96),Z1359,Z1359⟩,⟨(R u44 Z2247 44),Z6018,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3012,(R (R Z6971 u24 24) u28 28),Z3012,Z3012⟩⟩,⟨⟨Z495,(R Z4427 u96 96),Z495,Z495⟩,⟨(R u93 Z1535 93),Z5497,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2498 49),Z6226,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3195,(R Z7506 u24 24),Z3195,Z3195⟩⟩,⟨⟨Z908,(R Z4604 u112 112),Z908,Z908⟩,⟨(R u44 Z1826 44),(R Z5620 u112 112),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u56 Z2645 56),(R Z6470 u24 24),(R u56 Z2645 56),(R u56 Z2645 56)⟩,⟨Z3451,(R Z7688 u28 28),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3732,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1175,(R Z5257 u79 79),Z1175,Z1175⟩,⟨Z2083,(R Z5797 u112 112),Z2083,Z2083⟩,⟨(R u113 Z2933 113),(R Z6687 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u39 Z315 39),(R (R Z4209 u79 79) u96 96),(R u39 Z315 39),(R u39 Z315 39)⟩,⟨Z1407,(R Z5388 u84 84),Z1407,Z1407⟩,⟨(R u109 Z2313 109),Z6062,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3037,(R (R Z7127 u28 28) u64 64),Z3037,Z3037⟩⟩,⟨⟨(R u76 Z542 76),(R Z4496 u112 112),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R (R (R Z1628 u24 24) u28 28) u64 64),(R Z5533 u96 96),(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R (R Z1628 u24 24) u28 28) u64 64)⟩,⟨(R u113 Z2518 113),Z6284,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3242,Z7540,Z3242,Z3242⟩⟩,⟨⟨Z955,(R Z4673 u112 112),Z955,Z955⟩,⟨Z1850,(R (R Z5658 u96 96) u112 112),Z1850,Z1850⟩,⟨(R u113 Z2719 113),(R Z6500 u28 28),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3498,(R (R Z7729 u28 28) u64 64),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3774,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u29 Z1255 29),(R (R Z5280 u79 79) u112 112),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u44 Z2152 44),Z5852,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2969,(R Z6795 u28 28),Z2969,Z2969⟩⟩,⟨⟨(R u72 Z386 72),(R Z4252 u79 79),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u29 Z1476 29),Z5430,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2330 45),(R Z6126 u28 28),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u44 Z3060 44),(R Z7238 u28 28),(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R Z4541 u96 96),(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨Z1733,Z5556,Z1733,Z1733⟩,⟨(R u113 Z2551 113),Z6390,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨(R (R (R Z3316 u96 96) u112 112) u120 120),(R Z7586 u28 28),(R (R (R Z3316 u96 96) u112 112) u120 120),(R (R (R Z3316 u96 96) u112 112) u120 120)⟩⟩,⟨⟨Z1005,(R Z4705 u112 112),Z1005,Z1005⟩,⟨(R u109 Z1917 109),(R Z5700 u112 112),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2769,Z6546,Z2769,Z2769⟩,⟨Z3543,Z7770,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3845,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R Z1330 u28 28),(R Z5310 u79 79),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u44 Z2198 44),(R Z5982 u24 24),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z2990,(R Z6836 u28 28),Z2990,Z2990⟩⟩,⟨⟨(R u1 Z408 1),Z4341,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1497 93),(R Z5463 u96 96),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2385 45),(R Z6186 u24 24),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R Z3102 u108 108),(R Z7341 u24 24),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4568,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u39 Z1784 39),(R Z5587 u96 96),(R u39 Z1784 39),(R u39 Z1784 39)⟩,⟨(R u49 Z2589 49),Z6430,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3352,(R Z7654 u24 24),Z3352,Z3352⟩⟩,⟨⟨Z1101,(R Z5216 u79 79),Z1101,Z1101⟩,⟨Z1963,(R (R Z5733 u96 96) u112 112),Z1963,Z1963⟩,⟨(R u56 Z2792 56),Z6584,(R u56 Z2792 56),(R u56 Z2792 56)⟩,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3633,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1117 u24 24),(R Z5222 u79 79),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1972,(R Z5740 u96 96),Z1972,Z1972⟩,⟨(R u56 (R u39 Z2797 39) 56),(R Z6598 u64 64),(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨(R u76 (R u72 Z178 72) 76),Z3854,(R u76 (R u72 Z178 72) 76),(R u76 (R u72 Z178 72) 76)⟩,⟨Z1346,(R (R Z5329 u84 84) u96 96),Z1346,Z1346⟩,⟨Z2232,Z5992,Z2232,Z2232⟩,⟨Z2995,Z6842,Z2995,Z2995⟩⟩,⟨⟨(R u65 Z452 65),(R Z4351 u112 112),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u29 Z1502 29),Z5472,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6196,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z7354,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4580,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1812 u103 103),(R Z5602 u96 96),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2604 113),Z6440,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3373,(R Z7663 u24 24),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3682,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1146,(R Z5244 u79 79),Z1146,Z1146⟩,⟨Z2030,Z5773,Z2030,Z2030⟩,⟨(R (R u56 Z2861 56) u64 64),Z6664,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R Z270 u8 8),Z3881,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R Z1382 u28 28),(R Z5373 u84 84),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u44 Z2259 44),(R Z6027 u64 64),(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3024,Z7054,Z3024,Z3024⟩⟩,⟨⟨(R Z510 u78 78),(R Z4452 u112 112),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u29 Z1557 29),Z5506,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2507 113),(R Z6248 u24 24),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3205,(R (R Z7511 u24 24) u64 64),Z3205,Z3205⟩⟩,⟨⟨(R Z931 u84 84),Z4620,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1831,Z5636,Z1831,Z1831⟩,⟨Z2668,(R Z6480 u24 24),Z2668,Z2668⟩,⟨Z3458,(R Z7702 u28 28),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3756,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1184,(R (R (R Z5263 u79 79) u96 96) u112 112),Z1184,Z1184⟩,⟨(R u109 Z2115 109),(R Z5809 u112 112),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2947,Z6696,Z2947,Z2947⟩⟩,⟨⟨(R u39 Z320 39),(R Z4220 u79 79),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1412,(R (R Z5403 u84 84) u112 112),Z1412,Z1412⟩,⟨(R u109 Z2318 109),Z6084,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3044,(R Z7203 u24 24),Z3044,Z3044⟩⟩,⟨⟨(R Z564 u79 79),(R Z4520 u96 96),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨Z1659,(R Z5540 u96 96),Z1659,Z1659⟩,⟨(R u49 Z2524 49),Z6350,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3255,(R Z7545 u64 64),Z3255,Z3255⟩⟩,⟨⟨Z979,Z4684,Z979,Z979⟩,⟨Z1863,(R Z5667 u112 112),Z1863,Z1863⟩,⟨(R u56 Z2738 56),(R Z6514 u28 28),(R u56 Z2738 56),(R u56 Z2738 56)⟩,⟨Z3509,Z7737,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3813,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1287 93),(R (R Z5293 u79 79) u112 112),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2182,(R Z5866 u112 112),Z2182,Z2182⟩,⟨Z2976,(R Z6817 u64 64),Z2976,Z2976⟩⟩,⟨⟨(R u72 Z391 72),(R Z4277 u84 84),(R u72 Z391 72),(R u72 Z391 72)⟩,⟨(R u93 Z1486 93),(R Z5443 u96 96),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6148,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3082,(R Z7246 u28 28),Z3082,Z3082⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),(R Z4547 u96 96),(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨Z1751,Z5569,Z1751,Z1751⟩,⟨(R u113 Z2556 113),(R Z6402 u24 24),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3323,(R (R Z7633 u24 24) u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u29 Z1050 29),Z4727,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1937,(R (R Z5712 u96 96) u112 112),Z1937,Z1937⟩,⟨Z2780,Z6556,Z2780,Z2780⟩,⟨Z3572,(R Z7807 u64 64),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3641,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1122,(R Z5226 u79 79),Z1122,Z1122⟩,⟨Z1976,(R (R Z5745 u96 96) u112 112),Z1976,Z1976⟩,⟨Z2828,Z6610,Z2828,Z2828⟩⟩,⟨⟨(R u1 Z195 1),Z3860,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1352,(R Z5343 u84 84),Z1352,Z1352⟩,⟨(R Z2238 u108 108),Z6000,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z2999,Z6857,Z2999,Z2999⟩⟩,⟨⟨(R u14 Z466 14),(R Z4379 u96 96),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5480,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6212,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7490 u28 28),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z894,Z4588,Z894,Z894⟩,⟨(R Z1817 u103 103),(R Z5607 u96 96),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2614 113),(R (R Z6452 u24 24) u28 28),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3412,(R (R Z7677 u24 24) u64 64),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3704,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1165,(R Z5248 u79 79),Z1165,Z1165⟩,⟨(R u56 (R u39 Z2036 39) 56),Z5778,(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨(R (R u56 (R Z2866 u24 24) 56) u64 64),Z6674,(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u72 Z285 72),Z3885,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1394,(R Z5379 u84 84),Z1394,Z1394⟩,⟨(R u44 (R Z2267 u12 12) 44),Z6036,(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,⟨Z3029,Z7093,Z3029,Z3029⟩⟩,⟨⟨Z529,(R Z4471 u96 96),Z529,Z529⟩,⟨(R u29 Z1567 29),(R Z5521 u96 96),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2511 113),Z6270,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3209,(R Z7518 u28 28),Z3209,Z3209⟩⟩,⟨⟨Z936,(R Z4653 u112 112),Z936,Z936⟩,⟨(R u44 Z1835 44),(R Z5645 u112 112),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R Z2678 u84 84),(R Z6487 u24 24),(R Z2678 u84 84),(R Z2678 u84 84)⟩,⟨Z3464,(R (R Z7711 u28 28) u64 64),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z88,Z3762,Z88,Z88⟩,⟨Z1197,(R Z5268 u79 79),Z1197,Z1197⟩,⟨Z2133,Z5841,Z2133,Z2133⟩,⟨Z2958,(R Z6708 u64 64),Z2958,Z2958⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R (R Z4233 u79 79) u112 112),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨(R u76 Z1455 76),(R (R Z5411 u84 84) u112 112),(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u109 Z2322 109),Z6094,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3048,Z7217,Z3048,Z3048⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R Z4529 u96 96),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5546 u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2528 49),Z6366,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3261,(R Z7572 u24 24),Z3261,Z3261⟩⟩,⟨⟨(R Z984 u84 84),(R Z4697 u112 112),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R Z1868 u108 108),(R Z5675 u112 112),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u56 Z2747 56),(R Z6524 u28 28),(R u56 Z2747 56),(R u56 Z2747 56)⟩,⟨Z3528,Z7744,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3829,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1307,(R (R Z5298 u79 79) u112 112),Z1307,Z1307⟩,⟨(R Z2186 u108 108),Z5954,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2983,(R Z6823 u24 24),Z2983,Z2983⟩⟩,⟨⟨(R u72 Z395 72),(R Z4288 u84 84),(R u72 Z395 72),(R u72 Z395 72)⟩,⟨(R u93 Z1490 93),(R Z5454 u96 96),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2360 109),Z6156,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3089,Z7285,Z3089,Z3089⟩⟩,⟨⟨Z742,(R Z4552 u96 96),Z742,Z742⟩,⟨Z1756,Z5574,Z1756,Z1756⟩,⟨(R u49 Z2576 49),(R Z6408 u28 28),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3327,(R (R Z7638 u24 24) u28 28),Z3327,Z3327⟩⟩,⟨⟨Z1065,(R (R (R Z5203 u79 79) u84 84) u112 112),Z1065,Z1065⟩,⟨Z1946,(R Z5718 u96 96),Z1946,Z1946⟩,⟨(R Z2784 u120 120),Z6564,(R Z2784 u120 120),(R Z2784 u120 120)⟩,⟨Z3591,(R Z7816 u64 64),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3647,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1134,(R Z5232 u79 79),Z1134,Z1134⟩,⟨(R u39 Z1987 39),(R Z5752 u96 96),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R (R Z2836 u103 103) u120 120),Z6624,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z244,Z3873,Z244,Z244⟩,⟨Z1356,(R Z5354 u84 84),Z1356,Z1356⟩,⟨(R u44 Z2243 44),Z6012,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3006,Z6876,Z3006,Z3006⟩⟩,⟨⟨(R Z483 u12 12),(R Z4402 u112 112),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5492,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u49 Z2494 49),Z6220,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨(R Z3181 u64 64),(R Z7502 u24 24),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z901,(R Z4601 u112 112),Z901,Z901⟩,⟨Z1822,(R Z5612 u112 112),Z1822,Z1822⟩,⟨Z2628,(R Z6460 u24 24),Z2628,Z2628⟩,⟨Z3424,(R (R Z7684 u24 24) u64 64),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3725,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1171 u24 24),(R (R Z5253 u79 79) u112 112),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u56 Z2047 56),Z5786,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z2916,Z6683,Z2916,Z2916⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4190 u79 79) u84 84),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1401,(R Z5384 u84 84),Z1401,Z1401⟩,⟨(R u45 Z2303 45),(R Z6056 u24 24),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3033,(R (R Z7117 u24 24) u64 64),Z3033,Z3033⟩⟩,⟨⟨(R Z536 u12 12),Z4492,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1592 93),(R Z5527 u112 112),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2515 113),Z6278,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R Z3234 u64 64),Z7523,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z945,Z4664,Z945,Z945⟩,⟨Z1845,(R Z5654 u96 96),Z1845,Z1845⟩,⟨(R u49 Z2682 49),(R Z6494 u28 28),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3489,(R (R Z7726 u28 28) u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3767,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u72 Z1230 72),(R Z5276 u79 79),(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨Z2146,(R Z5846 u112 112),Z2146,Z2146⟩,⟨Z2964,(R Z6753 u28 28),Z2964,Z2964⟩⟩,⟨⟨(R u72 Z383 72),(R Z4244 u79 79),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u29 Z1472 29),Z5424,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2326 109),Z6118,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3052,(R (R Z7227 u24 24) u28 28),Z3052,Z3052⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R (R Z4534 u96 96) u112 112),(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5552,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2532 49),Z6378,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R (R Z3313 u96 96) u112 112),(R Z7582 u28 28),(R (R Z3313 u96 96) u112 112),(R (R Z3313 u96 96) u112 112)⟩⟩,⟨⟨Z992,(R Z4702 u112 112),Z992,Z992⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5695,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2754,Z6536,Z2754,Z2754⟩,⟨Z3538,Z7761,Z3538,Z3538⟩⟩⟩,⟨⟨⟨Z141,Z3835,Z141,Z141⟩,⟨Z1327,(R (R Z5304 u79 79) u112 112),Z1327,Z1327⟩,⟨(R u44 Z2191 44),Z5966,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z2987,(R Z6831 u28 28),Z2987,Z2987⟩⟩,⟨⟨(R u80 (R u72 Z399 72) 80),Z4331,(R u80 (R u72 Z399 72) 80),(R u80 (R u72 Z399 72) 80)⟩,⟨(R u93 Z1494 93),(R (R Z5459 u96 96) u112 112),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2382,Z6172,Z2382,Z2382⟩,⟨(R Z3099 u108 108),Z7312,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4564,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨Z1763,(R Z5579 u112 112),Z1763,Z1763⟩,⟨(R u49 Z2586 49),Z6420,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3337,(R (R (R Z7642 u24 24) u28 28) u64 64),Z3337,Z3337⟩⟩,⟨⟨(R u93 Z1082 93),(R Z5212 u79 79),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1956,(R Z5723 u96 96),Z1956,Z1956⟩,⟨(R u56 Z2789 56),Z6578,(R u56 Z2789 56),(R u56 Z2789 56)⟩,⟨Z3614,(R Z7847 u64 64),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3675,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1142,(R Z5238 u79 79),Z1142,Z1142⟩,⟨(R u39 Z1998 39),Z5768,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u56 Z2841 56),Z6656,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z257,Z3877,Z257,Z257⟩,⟨Z1360,(R (R Z5366 u84 84) u96 96),Z1360,Z1360⟩,⟨(R u44 Z2248 44),Z6020,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3018,(R (R Z6991 u28 28) u64 64),Z3018,Z3018⟩⟩,⟨⟨(R u76 Z499 76),Z4442,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1553,Z5498,Z1553,Z1553⟩,⟨(R u49 Z2499 49),(R Z6232 u64 64),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3197,(R Z7507 u24 24),Z3197,Z3197⟩⟩,⟨⟨Z926,Z4611,Z926,Z926⟩,⟨(R u44 Z1827 44),Z5622,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u56 Z2646 56),(R Z6472 u24 24),(R u56 Z2646 56),(R u56 Z2646 56)⟩,⟨Z3452,(R Z7694 u28 28),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3733,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1179,(R (R Z5258 u79 79) u96 96),Z1179,Z1179⟩,⟨(R u45 Z2084 45),Z5800,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2934 113),(R Z6688 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u39 Z316 39),(R (R Z4210 u79 79) u96 96),(R u39 Z316 39),(R u39 Z316 39)⟩,⟨Z1408,(R Z5389 u84 84),Z1408,Z1408⟩,⟨(R u109 Z2314 109),Z6072,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3038,Z7128,Z3038,Z3038⟩⟩,⟨⟨(R u76 Z546 76),Z4508,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z5535 u96 96),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2519 113),Z6286,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3243,Z7541,Z3243,Z3243⟩⟩,⟨⟨Z957,(R Z4674 u112 112),Z957,Z957⟩,⟨Z1854,(R Z5660 u96 96),Z1854,Z1854⟩,⟨(R u113 Z2720 113),(R Z6502 u28 28),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3500,(R Z7730 u28 28),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3793,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u29 Z1261 29),(R Z5282 u79 79),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2156,(R Z5854 u112 112),Z2156,Z2156⟩,⟨Z2970,Z6798,Z2970,Z2970⟩⟩,⟨⟨(R u80 (R u72 Z387 72) 80),(R Z4254 u84 84),(R u80 (R u72 Z387 72) 80),(R u80 (R u72 Z387 72) 80)⟩,⟨(R u29 Z1477 29),(R Z5432 u96 96),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2331 45),Z6130,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u44 Z3066 44),(R Z7239 u28 28),(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4542 u96 96),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1734,Z5557,Z1734,Z1734⟩,⟨(R u113 Z2552 113),Z6394,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3317,(R (R Z7587 u28 28) u64 64),Z3317,Z3317⟩⟩,⟨⟨(R (R Z1011 u24 24) u28 28),(R Z4706 u112 112),(R (R Z1011 u24 24) u28 28),(R (R Z1011 u24 24) u28 28)⟩,⟨(R Z1920 u103 103),(R Z5701 u112 112),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2770,Z6548,Z2770,Z2770⟩,⟨Z3563,Z7771,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u12 12),Z3847,(R (R Z166 u8 8) u12 12),(R (R Z166 u8 8) u12 12)⟩,⟨(R Z1333 u28 28),(R Z5311 u79 79),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u44 Z2199 44),(R Z5984 u24 24),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z2991,(R Z6837 u28 28),Z2991,Z2991⟩⟩,⟨⟨(R u1 Z415 1),Z4343,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u93 Z1498 93),Z5466,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2386 45),(R Z6188 u24 24),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R Z3103 u108 108),(R (R Z7342 u24 24) u64 64),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4569 u112 112),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1785,(R Z5593 u112 112),Z1785,Z1785⟩,⟨(R u49 Z2590 49),Z6432,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3355,(R Z7658 u24 24),Z3355,Z3355⟩⟩,⟨⟨Z1105,(R (R Z5217 u79 79) u112 112),Z1105,Z1105⟩,⟨Z1966,(R Z5735 u96 96),Z1966,Z1966⟩,⟨(R u56 (R u39 Z2793 39) 56),Z6586,(R u56 (R u39 Z2793 39) 56),(R u56 (R u39 Z2793 39) 56)⟩,Z3618⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33519 ok33519)
