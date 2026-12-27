import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s37667 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293463) (lf 1153056760375722092) (lf 57349)) (node (lf 8412526040113757855906) (lf 6420223621556246741008) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1441187619047702584) (lf 9150548926545760272430) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16577781927) (lf 140748495216676) (lf 16577781927) (lf 16577781927))) (node (node (lf 9740061023700435124228) (lf 3211601) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 59926403915789) (lf 7822176178857304195102) (lf 59926403915789) (lf 59926403915789)) (node (lf 14832672909) (lf 136351656640566) (lf 14832672909) (lf 14832672909)) (node (lf 16980484269) (lf 1130538762775740532) (lf 16980484269) (lf 16980484269))) (node (node (lf 1225023080250851336) (lf 3506557) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 7717953587) (lf 6641602578033813061672) (lf 7717953587) (lf 7717953587)) (node (lf 1098999269653250196) (lf 138552827412566) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 136905641320661) (lf 7674593210272011567118) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 118209782145171) (lf 11677491246) (lf 118209782145171) (lf 118209782145171)) (node (lf 11511056563710617616424) (lf 8264961094718503436332) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 1585320401457348688) (lf 85221681070094) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 14020088513050675347516) (lf 9002947946860493013028) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1335435) (lf 3326245) (lf 1335435) (lf 1335435)) (node (lf 88859811120685952352403462) (lf 6715398548333900709904) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 11953940559313576148996) (lf 7822284277342989189172) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 132506789404841) (lf 107762541953080) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1006739467) (lf 3318163) (lf 1006739467) (lf 1006739467)) (node (lf 1433647) (lf 8264925058224903012382) (lf 1433647) (lf 1433647)) (node (lf 62128917192777) (lf 9150548936441364922432) (lf 62128917192777) (lf 62128917192777)) (node (lf 1974385) (lf 8560036922513145774088) (lf 1974385) (lf 1974385))) (node (node (lf 14026940553) (lf 756694358199435294) (lf 14026940553) (lf 14026940553)) (node (lf 64325255864341) (lf 7379517376979811090472) (lf 64325255864341) (lf 64325255864341)) (node (lf 8120967255) (lf 1130484879457419272) (lf 8120967255) (lf 8120967255)) (node (lf 9298276040563618513076) (lf 8781587005880947834894) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1279072875734794252) (lf 1116992771199623222) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 1548459) (lf 109962706092076) (lf 1548459) (lf 1548459)) (node (lf 1892581) (lf 738675560972320788) (lf 1892581) (lf 1892581)) (node (lf 141304224686273) (lf 8781587019075087368230) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 11074084997) (lf 3408175) (lf 11074084997) (lf 11074084997)) (node (lf 57728185999399) (lf 9297978747454954586128) (lf 57728185999399) (lf 57728185999399)) (node (lf 1761415) (lf 8855401024664405458996) (lf 1761415) (lf 1761415)) (node (lf 9150634525732254580904) (lf 1130531062973005892) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 11610988683) (lf 3342697) (lf 11610988683) (lf 11610988683)) (node (lf 12819226767) (lf 7822284265248361283614) (lf 12819226767) (lf 12819226767)) (node (lf 15101206729) (lf 116561655005256) (lf 15101206729) (lf 15101206729)) (node (lf 132507057856721) (lf 1153051256106614792) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 5704425491) (lf 1008898686447255592) (lf 5704425491) (lf 5704425491)) (node (lf 1098981675319459988) (lf 9298113868637915480104) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1810643) (lf 1130533257969762312) (lf 1810643) (lf 1810643)) (node (lf 1117028513516142774) (lf 9076734914359372414996) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 15100797073) (lf 1135017068199903304) (lf 15100797073) (lf 15100797073)) (node (lf 4362575917) (lf 9298276000423524368428) (lf 4362575917) (lf 4362575917)) (node (lf 7852630117) (lf 140747421474836) (lf 7852630117) (lf 7852630117)) (node (lf 3260675) (lf 1107999865461932088) (lf 3260675) (lf 3260675)))) (node (node (node (lf 9666265043505212620807) (lf 3375425) (lf 9666265043505212620807) (lf 9666265043505212620807)) (node (lf 128104447385737) (lf 9298113855443775946768) (lf 128104447385737) (lf 128104447385737)) (node (lf 13490495625) (lf 8265042165009354391606) (lf 13490495625) (lf 13490495625)) (node (lf 13429788191944845590572) (lf 1130533264412213352) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 11745239183) (lf 3342709) (lf 11745239183) (lf 11745239183)) (node (lf 12953428113) (lf 9298113863140357341214) (lf 12953428113) (lf 12953428113)) (node (lf 1744981) (lf 9298122900026426048596) (lf 1744981) (lf 1744981)) (node (lf 16309182643) (lf 7674512145478718750734) (lf 16309182643) (lf 16309182643))) (node (node (lf 47830836371463) (lf 1116987276527599660) (lf 47830836371463) (lf 47830836371463)) (node (lf 855784546461073558) (lf 7822203208151649861676) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 15101305045) (lf 936833944040112140) (lf 15101305045) (lf 15101305045)) (node (lf 13872496543863466164280) (lf 9076734915458884042774) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 29140078370853) (lf 1135030262339436640) (lf 29140078370853) (lf 29140078370853)) (node (lf 1564735) (lf 9150449847353957941294) (lf 1564735) (lf 1564735)) (node (lf 9003074085041038983332) (lf 747687708499165220) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3326217) (lf 8707908152260916215888) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 286727) (lf 3440925) (lf 286727) (lf 286727)) (node (lf 1368103) (lf 9150341744470226436112) (lf 1368103) (lf 1368103)) (node (lf 175926223011896) (lf 9150593962542034059310) (lf 175926223011896) (lf 175926223011896)) (node (lf 66527500738633) (lf 1130511269750145062) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 9740205152083120300038) (lf 3424597) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 11068532865973856059404) (lf 92369580261406) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 129756332327052) (lf 8265042170506912530496) (lf 129756332327052) (lf 129756332327052)) (node (lf 62129856897071) (lf 140754334695542) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 9731956877) (lf 783715955024183312) (lf 9731956877) (lf 9731956877)) (node (lf 12282388627) (lf 9297933724652820332584) (lf 12282388627) (lf 12282388627)) (node (lf 12618104422856248672278) (lf 136354475212896) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 134706483601589) (lf 9002758783581515202574) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1237141) (lf 954862087988478004) (lf 1237141) (lf 1237141)) (node (lf 11511308769138242388008) (lf 7379562415175108132908) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 17248821457) (lf 936833944174329870) (lf 17248821457) (lf 17248821457)) (node (lf 141304224719085) (lf 9076861023945032040484) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 872488965) (lf 3260711) (lf 872488965) (lf 872488965)) (node (lf 127005875364007) (lf 95667175669776) (lf 127005875364007) (lf 127005875364007)) (node (lf 15369576645) (lf 105565196386356) (lf 15369576645) (lf 15369576645)) (node (lf 136905372803301) (lf 138004279394360) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 11476770955) (lf 3514795) (lf 11476770955) (lf 11476770955)) (node (lf 61027123585063) (lf 7084360459103108497438) (lf 61027123585063) (lf 61027123585063)) (node (lf 1513271052884049936) (lf 9150593972437638709312) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 62129722695761) (lf 1098953083654176776) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1543675923) (lf 900809546275553310) (lf 1543675923) (lf 1543675923)) (node (lf 99517816152213) (lf 100066832859176) (lf 99517816152213) (lf 99517816152213)) (node (lf 8120868937) (lf 1130493675550572552) (lf 8120868937) (lf 8120868937)) (node (lf 9298276040562678857908) (lf 9076897040647423164430) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1288063580368977934) (lf 954868685058244672) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 1564843) (lf 9150539918246993887276) (lf 1564843) (lf 1564843)) (node (lf 1925351) (lf 85222083723284) (lf 1925351) (lf 1925351)) (node (lf 141303956119745) (lf 1153049059096592422) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 13221601413) (lf 3359031) (lf 13221601413) (lf 13221601413)) (node (lf 57727112224777) (lf 8265006115321614434320) (lf 57727112224777) (lf 57727112224777)) (node (lf 5436416069) (lf 9298167918430513791028) (lf 5436416069) (lf 5436416069)) (node (lf 7449976939) (lf 1130537660042870852) (lf 7449976939) (lf 7449976939))) (node (node (lf 774698310208405636) (lf 3309933) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11745468585) (lf 9298023791147809767454) (lf 11745468585) (lf 11745468585)) (node (lf 15101206673) (lf 117661166649416) (lf 15101206673) (lf 15101206673)) (node (lf 17248952553) (lf 1153003977374351372) (lf 17248952553) (lf 17248952553))) (node (node (lf 10182981059645083369476) (lf 1116985077504344104) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 65424767508519) (lf 8855446054063609479208) (lf 65424767508519) (lf 65424767508519)) (node (lf 2056415) (lf 1130537656016338952) (lf 2056415) (lf 2056415)) (node (lf 1112522164304265398) (lf 7674584207470803320854) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1843393) (lf 963886879429279828) (lf 1843393) (lf 1843393)) (node (lf 499765) (lf 9297969756748374245422) (lf 499765) (lf 499765)) (node (lf 7852564517) (lf 1130494776001740822) (lf 7852564517) (lf 7852564517)) (node (lf 3326211) (lf 140753058463800) (lf 3326211) (lf 3326211)))) (node (node (node (lf 10134610055) (lf 3506497) (lf 10134610055) (lf 10134610055)) (node (lf 3154485291) (lf 117657408552976) (lf 3154485291) (lf 3154485291)) (node (lf 128107132035269) (lf 109963377180726) (lf 128107132035269) (lf 128107132035269)) (node (lf 16980484331) (lf 140754334580840) (lf 16980484331) (lf 16980484331))) (node (node (lf 96217938911367) (lf 3277175) (lf 96217938911367) (lf 96217938911367)) (node (lf 16174817449) (lf 9298122870339612098590) (lf 16174817449) (lf 16174817449)) (node (lf 64327135043605) (lf 123159530176596) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727329415221) (lf 7231799294908138962958) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 10256777044238822162438) (lf 810743601377476654) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1107989974220062870) (lf 95669054717996) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 16980353237) (lf 1130533258238197772) (lf 16980353237) (lf 16980353237)) (node (lf 141303956283625) (lf 7674593222366639472676) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 88253503491431971867082756) (lf 16107462768) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4228309039) (lf 7896107279136445759534) (lf 4228309039) (lf 4228309039)) (node (lf 7047274535) (lf 882795697320525860) (lf 7047274535) (lf 7047274535)) (node (lf 3162383) (lf 1153049061915164752) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1106053) (lf 3359007) (lf 1106053) (lf 1106053)) (node (lf 56628540153895) (lf 7084324422609508073488) (lf 56628540153895) (lf 56628540153895)) (node (lf 17248559293) (lf 131953073193006) (lf 17248559293) (lf 17248559293)) (node (lf 62129453998121) (lf 1130531060959739942) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 13490004103) (lf 3277145) (lf 13490004103) (lf 13490004103)) (node (lf 12684992677) (lf 7895981169550786134046) (lf 12684992677) (lf 12684992677)) (node (lf 1958097) (lf 109964048269376) (lf 1958097) (lf 1958097)) (node (lf 16175194347) (lf 1152999579059339272) (lf 16175194347) (lf 16175194347))) (node (node (lf 14026940559) (lf 900799095143686160) (lf 14026940559) (lf 14026940559)) (node (lf 1482805) (lf 8264925063722461151272) (lf 1482805) (lf 1482805)) (node (lf 16577716439) (lf 138554572243056) (lf 16577716439) (lf 16577716439)) (node (lf 136905641205973) (lf 936826793187803150) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10067542152) (lf 1116991671687995444) (lf 10067542152) (lf 10067542152)) (node (lf 1007677) (lf 9150449846254446313516) (lf 1007677) (lf 1007677)) (node (lf 827459) (lf 1062934733740933134) (lf 827459) (lf 827459)) (node (lf 9445872513900345131196) (lf 936839987327336486) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1409392645) (lf 3162411) (lf 1409392645) (lf 1409392645)) (node (lf 8486285992611741450374) (lf 8264952072126085890064) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15369543813) (lf 9150485879449511854132) (lf 15369543813) (lf 15369543813)) (node (lf 128108474212521) (lf 138005084799032) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1140957195) (lf 3228003) (lf 1140957195) (lf 1140957195)) (node (lf 11142328842320922066958) (lf 8264952079822667284510) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 1843409) (lf 131954281152576) (lf 1843409) (lf 1843409)) (node (lf 1657386792527921232) (lf 1153029265873731592) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 12013707411) (lf 774711505823563816) (lf 12013707411) (lf 12013707411)) (node (lf 134702859460773) (lf 7822320299542938452008) (lf 134702859460773) (lf 134702859460773)) (node (lf 1549304248956272712) (lf 137997836550152) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 136905775538391) (lf 747678905762365460) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 10671546511) (lf 1135012670153392192) (lf 10671546511) (lf 10671546511)) (node (lf 1466523) (lf 9150548925446248644652) (lf 1466523) (lf 1466523)) (node (lf 1925283) (lf 1044920335634071572) (lf 1925283) (lf 1925283)) (node (lf 1157563658807279808) (lf 1153056755678101542) (lf 1157563658807279808) (lf 1157563658807279808)))) (node (node (node (lf 7231862348606289805445) (lf 3277113) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10920940896786378424328) (lf 105562780467216) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 4899512329) (lf 9298276004821570879540) (lf 4899512329) (lf 4899512329)) (node (lf 16040943787) (lf 1044949473161969744) (lf 16040943787) (lf 16040943787))) (node (node (lf 25840603766799) (lf 3285391) (lf 25840603766799) (lf 25840603766799)) (node (lf 12953444521) (lf 8855337962174994251806) (lf 12953444521) (lf 12953444521)) (node (lf 5839151123) (lf 123158724870216) (lf 5839151123) (lf 5839151123)) (node (lf 1990771) (lf 140746884055052) (lf 1990771) (lf 1990771))) (node (node (lf 12147925125) (lf 810742501865848876) (lf 12147925125) (lf 12147925125)) (node (lf 93694038668630720082395158) (lf 9150666016837537234984) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1126021967398977690) (lf 140754333794312) (lf 1126021967398977690) (lf 1126021967398977690)) (node (lf 66528440393785) (lf 936831191234314262) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 319523) (lf 1135023665269669972) (lf 319523) (lf 319523)) (node (lf 1024061) (lf 8264961095818015064110) (lf 1024061) (lf 1024061)) (node (lf 15638241477) (lf 1130517865746268182) (lf 15638241477) (lf 15638241477)) (node (lf 3514795) (lf 1108019656671526968) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1237127) (lf 3195205) (lf 1237127) (lf 1237127)) (node (lf 11611234443) (lf 123154966773776) (lf 11611234443) (lf 11611234443)) (node (lf 1486246156182241290) (lf 117659958689846) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 16175177957) (lf 1130537662727225452) (lf 16175177957) (lf 16175177957))) (node (node (lf 6420178585566483398790) (lf 3449251) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1080969475363537064) (lf 9298167906335885885470) (lf 1080969475363537064) (lf 1080969475363537064)) (node (lf 134705007206597) (lf 136353669906516) (lf 134705007206597) (lf 134705007206597)) (node (lf 68727329300533) (lf 8781325797102559870990) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 10671546503) (lf 954858789453594670) (lf 10671546503) (lf 10671546503)) (node (lf 66524279136309) (lf 7896017206044386557996) (lf 66524279136309) (lf 66524279136309)) (node (lf 6510338079) (lf 140754333827084) (lf 6510338079) (lf 6510338079)) (node (lf 140754200461544) (lf 1044925280483213348) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 99517413531813) (lf 16643981379) (lf 99517413531813) (lf 99517413531813)) (node (lf 12953575599) (lf 109962840309806) (lf 12953575599) (lf 12953575599)) (node (lf 16040927463) (lf 1044925283906158628) (lf 16040927463) (lf 16040927463)) (node (lf 3457297) (lf 9076897076931306881104) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1138823) (lf 3178789) (lf 1138823) (lf 1138823)) (node (lf 88858040197222780681601030) (lf 9150359758868735950864) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 680003) (lf 7379517383576880857140) (lf 680003) (lf 680003)) (node (lf 108807456308923179341512744) (lf 1130537658029604902) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 11342585993) (lf 3391835) (lf 11342585993) (lf 11342585993)) (node (lf 15906349229) (lf 9297933719155262193694) (lf 15906349229) (lf 15906349229)) (node (lf 1826959) (lf 9150539929242110165056) (lf 1826959) (lf 1826959)) (node (lf 16175194287) (lf 7674584199774221926408) (lf 16175194287) (lf 16175194287))) (node (node (lf 1187981) (lf 1134996725959720976) (lf 1187981) (lf 1187981)) (node (lf 64324987412517) (lf 7379508369780556333096) (lf 64324987412517) (lf 64324987412517)) (node (lf 6510272597) (lf 1130480481410842632) (lf 6510272597) (lf 6510272597)) (node (lf 139104664461493) (lf 7674728318260832927758) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 4093812749) (lf 864791194952532022) (lf 4093812749) (lf 4093812749)) (node (lf 417835) (lf 8265042159511796252716) (lf 417835) (lf 417835)) (node (lf 843811) (lf 140747891392526) (lf 843811) (lf 843811)) (node (lf 141304224751857) (lf 7674728331454972461094) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 4630683653) (lf 3391789) (lf 4630683653) (lf 4630683653)) (node (lf 31338833174565) (lf 98965710602256) (lf 31338833174565) (lf 31338833174565)) (node (lf 1646727) (lf 8855392017465150701620) (lf 1646727) (lf 1646727)) (node (lf 136904835670185) (lf 17181925432) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 3020005381) (lf 3211625) (lf 3020005381) (lf 3020005381)) (node (lf 11745452175) (lf 98966650126366) (lf 11745452175) (lf 11745452175)) (node (lf 16174948553) (lf 8265096218100487585864) (lf 16174948553) (lf 16174948553)) (node (lf 16175194345) (lf 1153035862943596552) (lf 16175194345) (lf 16175194345))) (node (node (lf 14161436819) (lf 864783498371137576) (lf 14161436819) (lf 14161436819)) (node (lf 1098981675319574692) (lf 9298059825442386935848) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 778323) (lf 1130517864806744072) (lf 778323) (lf 778323)) (node (lf 136905775308983) (lf 140747420925972) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 8191210140077751713934) (lf 954873077803057187) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 2056347) (lf 9298167914032467279916) (lf 2056347) (lf 2056347)) (node (lf 7315726437) (lf 1130534358286712852) (lf 7315726437) (lf 7315726437)) (node (lf 3187075) (lf 1044949469739221048) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2617319431) (lf 3473723) (lf 2617319431) (lf 2617319431)) (node (lf 15637749927) (lf 109960827043856) (lf 15637749927) (lf 15637749927)) (node (lf 57729796874249) (lf 8855301946572114755638) (lf 57729796874249) (lf 57729796874249)) (node (lf 68726792478765) (lf 1130537660848177232) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 9961448974183116652550) (lf 3482023) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 16174669969) (lf 7896161313535881281566) (lf 16174669969) (lf 16174669969)) (node (lf 16309215443) (lf 9298276015816687157320) (lf 16309215443) (lf 16309215443)) (node (lf 16443662547) (lf 1153055654421626892) (lf 16443662547) (lf 16443662547))) (node (node (lf 954862087049461892) (lf 1008900880973791267) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 135801968418967) (lf 136350717116456) (lf 135801968418967) (lf 135801968418967)) (node (lf 794717) (lf 747682759690207244) (lf 794717) (lf 794717)) (node (lf 8121131113) (lf 8560226081394077073430) (lf 8121131113) (lf 8121131113))) (node (node (lf 1368227) (lf 1080981565829988387) (lf 1368227) (lf 1368227)) (node (lf 12685058221) (lf 7822284274044454305838) (lf 12685058221) (lf 12685058221)) (node (lf 15906676901) (lf 1130537656955863062) (lf 15906676901) (lf 15906676901)) (node (lf 3178761) (lf 1153049061109858372) (lf 3178761) (lf 3178761)))) (node (node (node (lf 40133315338247) (lf 3342661) (lf 40133315338247) (lf 40133315338247)) (node (lf 15771984011) (lf 9298275985030361579536) (lf 15771984011) (lf 15771984011)) (node (lf 15906611409) (lf 123157516910646) (lf 15906611409) (lf 15906611409)) (node (lf 16175177901) (lf 140754334613612) (lf 16175177901) (lf 16175177901))) (node (node (lf 44531361898505) (lf 3391869) (lf 44531361898505) (lf 44531361898505)) (node (lf 1080969475229286544) (lf 131951999451166) (lf 1080969475229286544) (lf 1080969475229286544)) (node (lf 990909030104334484) (lf 9298239994716249522262) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 112434676557187077582258228) (lf 7674584203072756809742) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 14429642887) (lf 1116988373152940067) (lf 14429642887) (lf 14429642887)) (node (lf 35737953542185) (lf 9297969755648862617644) (lf 35737953542185) (lf 35737953542185)) (node (lf 1827031) (lf 738675560569667598) (lf 1827031) (lf 1827031)) (node (lf 2056427) (lf 1153029267752779812) (lf 2056427) (lf 2056427))) (node (node (lf 125906229469349) (lf 7822131135164449013776) (lf 125906229469349) (lf 125906229469349)) (node (lf 12819226783) (lf 9150539919346505515054) (lf 12819226783) (lf 12819226783)) (node (lf 16577847527) (lf 1130534359360454692) (lf 16577847527) (lf 16577847527)) (node (lf 3277077) (lf 9076897090125446414440) (lf 3277077) (lf 3277077)))))) (node (node (node (node (node (lf 90117) (lf 3326231) (lf 90117) (lf 90117)) (node (lf 8412490009117514285188) (lf 7379454313390888255504) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1441187619047702584) (lf 9298122879135705120814) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1892519) (lf 140754334023716) (lf 1892519) (lf 1892519))) (node (node (lf 9740205138888510980100) (lf 3244369) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11068316684945203691532) (lf 8264898036627138740254) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 15906414733) (lf 138550679928886) (lf 15906414733) (lf 15906414733)) (node (lf 9298240007368016167084) (lf 140753864188020) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1225023080250834952) (lf 3539325) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 12282405043) (lf 7822194198753371848744) (lf 12282405043) (lf 12282405043)) (node (lf 1761367) (lf 9150666047623862812768) (lf 1761367) (lf 1761367)) (node (lf 136905641320629) (lf 8560036925811680657422) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 100615985488007) (lf 819754099167117364) (lf 100615985488007) (lf 100615985488007)) (node (lf 11511308769138242404404) (lf 9150404810258172526636) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 17248821471) (lf 137998239203342) (lf 17248821471) (lf 17248821471)) (node (lf 14020088513050675216444) (lf 9076734923155465437220) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 1335443) (lf 3162407) (lf 1335443) (lf 1335443)) (node (lf 100617059377319) (lf 7379481334988652527632) (lf 100617059377319) (lf 100617059377319)) (node (lf 97926681115941660810297348) (lf 7896071253637961613364) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 136904835915977) (lf 138001863180344) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 2885787659) (lf 3375457) (lf 2885787659) (lf 2885787659)) (node (lf 25841409253391) (lf 8855220868584682405918) (lf 25841409253391) (lf 25841409253391)) (node (lf 53331750363153) (lf 9298122889031309770816) (lf 53331750363153) (lf 53331750363153)) (node (lf 62129856946281) (lf 1153012773199069192) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14026940553) (lf 774708756708950046) (lf 14026940553) (lf 14026940553)) (node (lf 64324987297813) (lf 8264961092519480180776) (lf 64324987297813) (lf 64324987297813)) (node (lf 8120885321) (lf 698140414741495816) (lf 8120885321) (lf 8120885321)) (node (lf 9298276040563618382004) (lf 9076734911060837531662) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 1302559) (lf 12215148598) (lf 1302559) (lf 1302559)) (node (lf 1548443) (lf 7896161321232462676012) (lf 1548443) (lf 1548443)) (node (lf 1925349) (lf 1130493676355878932) (lf 1925349) (lf 1925349)) (node (lf 141304224555201) (lf 9002947947960004640806) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 13221568645) (lf 3457327) (lf 13221568645) (lf 13221568645)) (node (lf 57727112241161) (lf 100065222246416) (lf 57727112241161) (lf 57727112241161)) (node (lf 1892487) (lf 117659824472116) (lf 1892487) (lf 1892487)) (node (lf 9150666052579047833768) (lf 1062957274601717828) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 9731940485) (lf 3178861) (lf 9731940485) (lf 9731940485)) (node (lf 16040583343) (lf 7896071241543333707806) (lf 16040583343) (lf 16040583343)) (node (lf 16174948553) (lf 8855401035659521736776) (lf 16174948553) (lf 16174948553)) (node (lf 16175177961) (lf 1153052355618258952) (lf 16175177961) (lf 16175177961))) (node (node (lf 3556941829) (lf 1080956277062172707) (lf 3556941829) (lf 3556941829)) (node (lf 1499191) (lf 116559507521576) (lf 1499191) (lf 1499191)) (node (lf 2056413) (lf 1071941932593037320) (lf 2056413) (lf 2056413)) (node (lf 1117028513516011702) (lf 1153035863748902932) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 15101075615) (lf 13422362659) (lf 15101075615) (lf 15101075615)) (node (lf 532541) (lf 136350985551916) (lf 532541) (lf 532541)) (node (lf 7315693637) (lf 140754333892628) (lf 7315693637) (lf 7315693637)) (node (lf 3285391) (lf 140751447654456) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9597689991) (lf 3408193) (lf 9597689991) (lf 9597689991)) (node (lf 15637749897) (lf 116557896908816) (lf 15637749897) (lf 15637749897)) (node (lf 15638077641) (lf 8855337975369133785142) (lf 15638077641) (lf 15638077641)) (node (lf 139104396091627) (lf 1130534363923857512) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 96217938911371) (lf 3162487) (lf 96217938911371) (lf 96217938911371)) (node (lf 16174817453) (lf 116558836432926) (lf 16174817453) (lf 16174817453)) (node (lf 7852433477) (lf 117661971955796) (lf 7852433477) (lf 7852433477)) (node (lf 9224480056519836713138) (lf 6051207674188580175886) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 47832447049751) (lf 1135001672419213347) (lf 47832447049751) (lf 47832447049751)) (node (lf 1107989974220161190) (lf 7895990184446622285868) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1843421) (lf 1044920335097200652) (lf 1843421) (lf 1843421)) (node (lf 141303956300021) (lf 1153035863883120662) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 29139809902597) (lf 15033172003) (lf 29139809902597) (lf 29139809902597)) (node (lf 4362592311) (lf 9298023799943902789678) (lf 4362592311) (lf 4362592311)) (node (lf 1892455) (lf 1130494776941264932) (lf 1892455) (lf 1892455)) (node (lf 3178765) (lf 8781695128555888640080) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 548871) (lf 3473693) (lf 548871) (lf 548871)) (node (lf 30239724216359) (lf 9297915697060171284496) (lf 30239724216359) (lf 30239724216359)) (node (lf 1581247) (lf 9298167915131978907694) (lf 1581247) (lf 1581247)) (node (lf 57731139051561) (lf 936839992360697894) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 9740205152083120300036) (lf 3424599) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 11068532865973856010252) (lf 6420241643651337650206) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 129757137731724) (lf 8855337980866691924032) (lf 129757137731724) (lf 129757137731724)) (node (lf 1648379043718709350) (lf 5534653800828964536328) (lf 1648379043718709350) (lf 1648379043718709350))) (node (node (lf 9731956873) (lf 810737552788455440) (lf 9731956873) (lf 9731956873)) (node (lf 16308953267) (lf 94569274638376) (lf 16308953267) (lf 16308953267)) (node (lf 16577650899) (lf 138553498501216) (lf 16577650899) (lf 16577650899)) (node (lf 139104933028069) (lf 9076545759876487626766) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10134659209) (lf 1008905283517022260) (lf 10134659209) (lf 10134659209)) (node (lf 516157) (lf 7822284272944942678060) (lf 516157) (lf 516157)) (node (lf 1153045214564942032) (lf 1130517865209397262) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 141304224653501) (lf 1153051257985663012) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 1409359877) (lf 3309863) (lf 1409359877) (lf 1409359877)) (node (lf 127005338427527) (lf 7084360451406527102992) (lf 127005338427527) (lf 127005338427527)) (node (lf 13490495621) (lf 7822320306140008218676) (lf 13490495621) (lf 13490495621)) (node (lf 132506789388457) (lf 129752774836280) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 11476787339) (lf 3539297) (lf 11476787339) (lf 11476787339)) (node (lf 61026049777679) (lf 7379508364282998194206) (lf 61026049777679) (lf 61026049777679)) (node (lf 1513271053890756624) (lf 9298167925027583557696) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 1657386792662171752) (lf 140746615619592) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 3422740499) (lf 954852741804097566) (lf 3422740499) (lf 3422740499)) (node (lf 134702322573477) (lf 8265006128515753967656) (lf 134702322573477) (lf 134702322573477)) (node (lf 8120967241) (lf 747682759421771784) (lf 8120967241) (lf 8120967241)) (node (lf 2023543) (lf 7674521155976508391444) (lf 2023543) (lf 2023543))) (node (node (lf 1288081172555022350) (lf 1008911880586788928) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 1564827) (lf 9298113870836938735660) (lf 1564827) (lf 1564827)) (node (lf 1990887) (lf 137998641856532) (lf 1990887) (lf 1990887)) (node (lf 1157563659344281824) (lf 9076861025044543668262) (lf 1157563659344281824) (lf 1157563659344281824)))) (node (node (node (lf 11074183301) (lf 3424567) (lf 11074183301) (lf 11074183301)) (node (lf 57728185999369) (lf 8855301925681393827856) (lf 57728185999369) (lf 57728185999369)) (node (lf 57729796874309) (lf 123157382692916) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315742795) (lf 1130538759554515012) (lf 7315742795) (lf 7315742795))) (node (node (lf 1171471) (lf 3342701) (lf 1171471) (lf 1171471)) (node (lf 12953444525) (lf 105563719991326) (lf 12953444525) (lf 12953444525)) (node (lf 16174948497) (lf 8855446071655795523656) (lf 16174948497) (lf 16174948497)) (node (lf 16175145169) (lf 7674584201973245181964) (lf 16175145169) (lf 16175145169))) (node (node (lf 12147925139) (lf 1134999476013858856) (lf 12147925139) (lf 12147925139)) (node (lf 65424767508503) (lf 9150593959243499175976) (lf 65424767508503) (lf 65424767508503)) (node (lf 1826971) (lf 1107970729612066824) (lf 1826971) (lf 1826971)) (node (lf 2039929) (lf 1153011674626949142) (lf 2039929) (lf 2039929))) (node (node (lf 123158188507280) (lf 1008922875703066708) (lf 123158188507280) (lf 123158188507280)) (node (lf 8389107765) (lf 98967723868206) (lf 8389107765) (lf 8389107765)) (node (lf 6778560549) (lf 85222217941014) (lf 6778560549) (lf 6778560549)) (node (lf 3350935) (lf 1108015258624950328) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208351879) (lf 3522881) (lf 11208351879) (lf 11208351879)) (node (lf 7181033515) (lf 8855446040869469945872) (lf 7181033515) (lf 7181033515)) (node (lf 114912455598217) (lf 8265096208204882935862) (lf 114912455598217) (lf 114912455598217)) (node (lf 139104127639725) (lf 1071986464089030764) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10671480967) (lf 3309943) (lf 10671480967) (lf 10671480967)) (node (lf 16174620817) (lf 117658348077086) (lf 16174620817) (lf 16174620817)) (node (lf 102762974726246480931749908) (lf 9150666041026793046100) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 68727597867093) (lf 7674521152677973508110) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10671546515) (lf 819750800632234030) (lf 10671546515) (lf 10671546515)) (node (lf 9076653868811560468630) (lf 7084360466799689891884) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2072797) (lf 1107970729880502284) (lf 2072797) (lf 2072797)) (node (lf 140754200477940) (lf 8560036937906308562980) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 88255274378863047984037892) (lf 16107044931) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4228309023) (lf 8855337970971087274030) (lf 4228309023) (lf 4228309023)) (node (lf 7986864231) (lf 1130511269615927332) (lf 7986864231) (lf 7986864231)) (node (lf 3244303) (lf 9076861048134287851600) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1138821) (lf 3408159) (lf 1138821) (lf 1138821)) (node (lf 30239724199943) (lf 7822194185559232315408) (lf 30239724199943) (lf 30239724199943)) (node (lf 2105537) (lf 9298276001523035996206) (lf 2105537) (lf 2105537)) (node (lf 66527500509225) (lf 1062940781927301158) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 9731907717) (lf 3293529) (lf 9731907717) (lf 9731907717)) (node (lf 11611185293) (lf 8264916051025648255006) (lf 11611185293) (lf 11611185293)) (node (lf 1712271) (lf 7896161332227578953792) (lf 1712271) (lf 1712271)) (node (lf 132507192090799) (lf 1153003977105915912) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 9731940489) (lf 954852740864573456) (lf 9731940489) (lf 9731940489)) (node (lf 31339638579237) (lf 9297942731852075089960) (lf 31339638579237) (lf 31339638579237)) (node (lf 14967038103) (lf 138555109113976) (lf 14967038103) (lf 14967038103)) (node (lf 136905641205941) (lf 1098956382189060110) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1302683) (lf 1135006073083625524) (lf 1302683) (lf 1302683)) (node (lf 516147) (lf 9298023798844391161900) (lf 516147) (lf 516147)) (node (lf 827427) (lf 1130533258372415502) (lf 827427) (lf 827427)) (node (lf 9445872513900345000124) (lf 1044926379994841126) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 2483134469) (lf 3244331) (lf 2483134469) (lf 2483134469)) (node (lf 8486322021408760414342) (lf 8855247882485865283600) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1026937276696404100) (lf 9298059832039456702516) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 136905372803273) (lf 138005219033144) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 3020005387) (lf 3309923) (lf 3020005387) (lf 3020005387)) (node (lf 11142328850567594852366) (lf 8855247890182446678046) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1974481) (lf 9298276011418640646208) (lf 1974481) (lf 1974481)) (node (lf 132507192107241) (lf 8560226073697495678984) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14161191059) (lf 783718705078321192) (lf 14161191059) (lf 14161191059)) (node (lf 134702859460757) (lf 8265042157312772997160) (lf 134702859460757) (lf 134702859460757)) (node (lf 1549304248956256328) (lf 882790748243132424) (lf 1549304248956256328) (lf 1549304248956256328)) (node (lf 136905775538359) (lf 7674593213570546450452) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 14966579351) (lf 12885426211) (lf 14966579351) (lf 14966579351)) (node (lf 2056371) (lf 9298122878036193493036) (lf 2056371) (lf 2056371)) (node (lf 1990819) (lf 1130531059751780372) (lf 1990819) (lf 1990819)) (node (lf 1157561459784024256) (lf 936856480001851448) (lf 1157561459784024256) (lf 1157561459784024256)))) (node (node (node (lf 1105927) (lf 3309881) (lf 1105927) (lf 1105927)) (node (lf 11342766245) (lf 7822320286348798918672) (lf 11342766245) (lf 11342766245)) (node (lf 57729259970569) (lf 136351522422836) (lf 57729259970569) (lf 57729259970569)) (node (lf 1126030764565946538) (lf 1130531063778312272) (lf 1126030764565946538) (lf 1126030764565946538))) (node (node (lf 25840603750411) (lf 3309935) (lf 25840603750411) (lf 25840603750411)) (node (lf 11745435793) (lf 9150485867354883948574) (lf 11745435793) (lf 11745435793)) (node (lf 14430150867) (lf 9150666034429723279432) (lf 14430150867) (lf 14430150867)) (node (lf 7986913395) (lf 1153035863212032012) (lf 7986913395) (lf 7986913395))) (node (node (lf 14295408773) (lf 819749701120606252) (lf 14295408773) (lf 14295408773)) (node (lf 93696104730989123407855654) (lf 9298239969427482083368) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1810525) (lf 698136016963354636) (lf 1810525) (lf 1810525)) (node (lf 8121147497) (lf 140747555143702) (lf 8121147497) (lf 8121147497))) (node (node (lf 352291) (lf 14227767331) (lf 352291) (lf 352291)) (node (lf 12953559221) (lf 9150404811357684154414) (lf 12953559221) (lf 12953559221)) (node (lf 15638241445) (lf 1044920335768289302) (lf 15638241445) (lf 15638241445)) (node (lf 3547567) (lf 140753863868472) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1368199) (lf 3227973) (lf 1368199) (lf 1368199)) (node (lf 15772000427) (lf 9150666003643397701648) (lf 15772000427) (lf 15772000427)) (node (lf 14832771269) (lf 8855446061760190873654) (lf 14832771269) (lf 14832771269)) (node (lf 132507057823917) (lf 1108015261108060268) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1187857) (lf 3187075) (lf 1187857) (lf 1187857)) (node (lf 1080959579624636560) (lf 123155906297886) (lf 1080959579624636560) (lf 1080959579624636560)) (node (lf 121510330671253) (lf 138552693194836) (lf 121510330671253) (lf 121510330671253)) (node (lf 68727329169461) (lf 9002686725987477143566) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12282224791) (lf 1008901984982138926) (lf 12282224791) (lf 12282224791)) (node (lf 35737953558569) (lf 8264952087519248678956) (lf 35737953558569) (lf 35737953558569)) (node (lf 6376054815) (lf 698139315632504846) (lf 6376054815) (lf 6376054815)) (node (lf 1024123) (lf 1098968476816965668) (lf 1024123) (lf 1024123))) (node (node (lf 95119098552453) (lf 16912769148) (lf 95119098552453) (lf 95119098552453)) (node (lf 12953575583) (lf 7896161322331974303790) (lf 12953575583) (lf 12953575583)) (node (lf 16577798375) (lf 1130531060825522212) (lf 16577798375) (lf 16577798375)) (node (lf 3178773) (lf 1153055658985029712) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1204359) (lf 3195173) (lf 1204359) (lf 1204359)) (node (lf 88859811120685952419553314) (lf 9297933711458680799248) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1613893) (lf 8264961099116549947444) (lf 1613893) (lf 1613893)) (node (lf 108807751456828358694338600) (lf 1130538757541249062) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 13490069641) (lf 3440987) (lf 13490069641) (lf 13490069641)) (node (lf 15906218125) (lf 94568603549726) (lf 15906218125) (lf 15906218125)) (node (lf 1958031) (lf 9298113881832055013440) (lf 1958031) (lf 1958031)) (node (lf 16040943791) (lf 8560027915313891016712) (lf 16040943791) (lf 16040943791))) (node (node (lf 14026940557) (lf 9663963152) (lf 14026940557) (lf 14026940557)) (node (lf 64324987412501) (lf 7822230227550390878248) (lf 64324987412501) (lf 64324987412501)) (node (lf 5839167561) (lf 698136016694919176) (lf 5839167561) (lf 5839167561)) (node (lf 139104664330421) (lf 8560172033800502018062) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 156134677839884) (lf 900819991971561526) (lf 156134677839884) (lf 156134677839884)) (node (lf 11585104751533025017898) (lf 8855337969871575646252) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 942187) (lf 140754333843470) (lf 942187) (lf 942187)) (node (lf 141304224751841) (lf 1153029267886997542) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 4630814725) (lf 3457325) (lf 4630814725) (lf 4630814725)) (node (lf 22542605918217) (lf 7379517363785671557136) (lf 22542605918217) (lf 22542605918217)) (node (lf 15503909065) (lf 9150539922645040398388) (lf 15503909065) (lf 15503909065)) (node (lf 9150666052579048063176) (lf 936856485035114564) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 9887652990688889487364) (lf 3228009) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12819226791) (lf 8264961087021922041886) (lf 12819226791) (lf 12819226791)) (node (lf 14027399313) (lf 8855392028460266979400) (lf 14027399313) (lf 14027399313)) (node (lf 17248952559) (lf 9003056017858387312648) (lf 17248952559) (lf 17248952559))) (node (node (lf 7748434236364146507923) (lf 900812295390167080) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1098981675319574676) (lf 109962437656616) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1007711) (lf 1044920334828765192) (lf 1007711) (lf 1007711)) (node (lf 135805995245751) (lf 8560226080294565445652) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1302673) (lf 954873083104755784) (lf 1302673) (lf 1302673)) (node (lf 9224227824150015983770) (lf 123156845821996) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 7852597349) (lf 1130537656821645332) (lf 7852597349) (lf 7852597349)) (node (lf 3195139) (lf 1062963868517138488) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1543626759) (lf 3506491) (lf 1543626759) (lf 1543626759)) (node (lf 128104447402121) (lf 8265096187314162008080) (lf 128104447402121) (lf 128104447402121)) (node (lf 7047028745) (lf 9298023804341949300790) (lf 7047028745) (lf 7047028745)) (node (lf 68727060930605) (lf 140751448268880) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 9961448981879698046982) (lf 3539313) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 12953428137) (lf 8265096195010743402526) (lf 12953428137) (lf 12953428137)) (node (lf 14430134419) (lf 136352864600136) (lf 14430134419) (lf 14430134419)) (node (lf 16443662515) (lf 5534689832924518449166) (lf 16443662515) (lf 16443662515))) (node (node (lf 1237015) (lf 1008900885470511148) (lf 1237015) (lf 1237015)) (node (lf 105015642742935) (lf 138549740404776) (lf 105015642742935) (lf 105015642742935)) (node (lf 8389369941) (lf 1130494775330652172) (lf 8389369941) (lf 8389369941)) (node (lf 66528306077753) (lf 8707800033984021921814) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1400995) (lf 1135024762163740707) (lf 1400995) (lf 1400995)) (node (lf 16980091061) (lf 7896071250339426730030) (lf 16980091061) (lf 16980091061)) (node (lf 16443547845) (lf 1130538756467507222) (lf 16443547845) (lf 16443547845)) (node (lf 3211529) (lf 9076861041537218084932) (lf 3211529) (lf 3211529)))) (node (node (node (lf 22541129293829) (lf 3162443) (lf 22541129293829) (lf 22541129293829)) (node (lf 1417261) (lf 136349106503696) (lf 1417261) (lf 1417261)) (node (lf 14832771213) (lf 9150666024534118629430) (lf 14832771213) (lf 14832771213)) (node (lf 16980484325) (lf 1130537662861443182) (lf 16980484325) (lf 16980484325))) (node (node (lf 44531361882121) (lf 3416479) (lf 44531361882121) (lf 44531361882121)) (node (lf 1466419) (lf 9298275992726942973982) (lf 1466419) (lf 1466419)) (node (lf 1098999269653364884) (lf 131955757547606) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 112434528969722038816768052) (lf 1153011674090078222) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 14429905047) (lf 1135002771930857507) (lf 14429905047) (lf 14429905047)) (node (lf 66524816023605) (lf 98967589650476) (lf 66524816023605) (lf 66524816023605)) (node (lf 14967038111) (lf 1130493675953225742) (lf 14967038111) (lf 14967038111)) (node (lf 2072701) (lf 8560226089090658467876) (lf 2072701) (lf 2072701))) (node (node (lf 99517413499013) (lf 9150296708473952649232) (lf 99517413499013) (lf 99517413499013)) (node (lf 864796144030826654) (lf 9298113871936450363438) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1958119) (lf 1130537657895387172) (lf 1958119) (lf 1958119)) (node (lf 3293461) (lf 9076870070726705397868) (lf 3293461) (lf 3293461)))))) (node (node (node (node (node (lf 155653) (lf 3375389) (lf 155653) (lf 155653)) (node (lf 8412526037914533249156) (lf 7895963147455695224848) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 175926223028284) (lf 117659421818926) (lf 175926223028284) (lf 175926223028284)) (node (lf 1908841) (lf 91269867438118) (lf 1908841) (lf 1908841))) (node (node (lf 79791760605864921497911300) (lf 3293521) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11068532865973856059428) (lf 9150341752166807830558) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 129757137731780) (lf 7822320312737077985344) (lf 129757137731780) (lf 129757137731780)) (node (lf 1957999) (lf 140754334679156) (lf 1957999) (lf 1957999))) (node (node (lf 79724190736521) (lf 3383707) (lf 79724190736521) (lf 79724190736521)) (node (lf 12148170899) (lf 8264916056523206393896) (lf 12148170899) (lf 12148170899)) (node (lf 5839151127) (lf 131956428636256) (lf 5839151127) (lf 5839151127)) (node (lf 139104664576213) (lf 8707610878401625505806) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 118209782210711) (lf 864790095440904244) (lf 118209782210711) (lf 118209782210711)) (node (lf 11511308765289750364200) (lf 9297978762848117375020) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 15101305041) (lf 882790748645785614) (lf 15101305041) (lf 15101305041)) (node (lf 14020088513050138345532) (lf 1153035864822644772) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 729663413244969092) (lf 3211559) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 127005875314855) (lf 7822203192758487072784) (lf 127005875314855) (lf 127005875314855)) (node (lf 11953940565910645915652) (lf 8265006135112823734324) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 136904835915945) (lf 138002668585016) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 2885804043) (lf 3408225) (lf 2885804043) (lf 2885804043)) (node (lf 61026049810471) (lf 9150368773764572102686) (lf 61026049810471) (lf 61026049810471)) (node (lf 62127843385361) (lf 117660629778496) (lf 62127843385361) (lf 62127843385361)) (node (lf 62129856946257) (lf 936823494652919816) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1712273) (lf 810737553727979550) (lf 1712273) (lf 1712273)) (node (lf 93091568025198314593337380) (lf 8855256902879259574312) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6510256201) (lf 1130485978969063432) (lf 6510256201) (lf 6510256201)) (node (lf 9150688575524852891828) (lf 1153049057485979662) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 34636696838159) (lf 900825489529700416) (lf 34636696838159) (lf 34636696838159)) (node (lf 2056381) (lf 8265096202707324796972) (lf 2056381) (lf 2056381)) (node (lf 1990885) (lf 747682760227078164) (lf 1990885) (lf 1990885)) (node (lf 141303956250849) (lf 9076734924254977064998) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 10000375941) (lf 3391797) (lf 10000375941) (lf 10000375941)) (node (lf 31338833158153) (lf 7379562399781945344016) (lf 31338833158153) (lf 31338833158153)) (node (lf 126458200129670) (lf 8855446060660679245876) (lf 126458200129670) (lf 126458200129670)) (node (lf 9150666052578913616040) (lf 1130533261996294212) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 11611021453) (lf 3244397) (lf 11611021453) (lf 11611021453)) (node (lf 16040452239) (lf 8265006123018195828766) (lf 16040452239) (lf 16040452239)) (node (lf 14027399313) (lf 9150548940839411433544) (lf 14027399313) (lf 14027399313)) (node (lf 17248952557) (lf 1153055654153191432) (lf 17248952557) (lf 17248952557))) (node (node (lf 5704425477) (lf 1080956280485314600) (lf 5704425477) (lf 5704425477)) (node (lf 31339772796967) (lf 8855401018067335692328) (lf 31339772796967) (lf 31339772796967)) (node (lf 1810587) (lf 1130534357481406472) (lf 1810587) (lf 1810587)) (node (lf 9150697582724241866934) (lf 9076861015148939018260) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1581201) (lf 13422362691) (lf 1581201) (lf 1581201)) (node (lf 8389140541) (lf 138550008840236) (lf 8389140541) (lf 8389140541)) (node (lf 7315693605) (lf 738675561106538518) (lf 7315693605) (lf 7315693605)) (node (lf 3293443) (lf 1099005860212703288) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11208302727) (lf 3440961) (lf 11208302727) (lf 11208302727)) (node (lf 1044928033423917192) (lf 9150548910053085855760) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 14027399305) (lf 9150485880549023481910) (lf 14027399305) (lf 14027399305)) (node (lf 16175177963) (lf 1130537662458789992) (lf 16175177963) (lf 16175177963))) (node (node (lf 10671480971) (lf 3211639) (lf 10671480971) (lf 10671480971)) (node (lf 16174653585) (lf 8855401012569777553438) (lf 16174653585) (lf 16174653585)) (node (lf 5704818709) (lf 9150593983432754987092) (lf 5704818709) (lf 5704818709)) (node (lf 2007157) (lf 6124994650483552600078) (lf 2007157) (lf 2007157))) (node (node (lf 10256632915856606773254) (lf 1135001675037114412) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1107989974220161174) (lf 8264925065921484406828) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 16980386013) (lf 1130531059214909452) (lf 16980386013) (lf 16980386013)) (node (lf 136905775554793) (lf 9076861016248450646038) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 29140078338053) (lf 15033720928) (lf 29140078338053) (lf 29140078338053)) (node (lf 4362592303) (lf 105564793733166) (lf 4362592303) (lf 4362592303)) (node (lf 7449944167) (lf 90170355810340) (lf 7449944167) (lf 7449944167)) (node (lf 3195149) (lf 9003056057440805912656) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 155659) (lf 3490077) (lf 155659) (lf 155659)) (node (lf 56628003282983) (lf 92368640737296) (lf 56628003282983) (lf 56628003282983)) (node (lf 1581245) (lf 123156980039726) (lf 1581245) (lf 1581245)) (node (lf 66528037642313) (lf 1130517866820010022) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 9731907719) (lf 3178841) (lf 9731907719) (lf 9731907719)) (node (lf 11611234469) (lf 7379472335485979164702) (lf 11611234469) (lf 11611234469)) (node (lf 129757137633420) (lf 9150485886046581620800) (lf 129757137633420) (lf 129757137633420)) (node (lf 13503521126143666995246) (lf 9076428662987640897544) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 9731956873) (lf 864780748316999696) (lf 9731956873) (lf 9731956873)) (node (lf 16308920467) (lf 7379481348182792060968) (lf 16308920467) (lf 16308920467)) (node (lf 14430134423) (lf 9298276037806919712880) (lf 14430134423) (lf 14430134423)) (node (lf 139104933028053) (lf 1153012773601722382) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1237129) (lf 1080962877555081268) (lf 1237129) (lf 1237129)) (node (lf 499763) (lf 7896071249239915102252) (lf 499763) (lf 499763)) (node (lf 843877) (lf 1044920335231418382) (lf 843877) (lf 843877)) (node (lf 141304224522429) (lf 1153052357497307172) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 2483101701) (lf 3326247) (lf 2483101701) (lf 2483101701)) (node (lf 6715398561535624495238) (lf 7379508356586416799760) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 15369674949) (lf 8265042163909842763828) (lf 15369674949) (lf 15369674949)) (node (lf 136904835899593) (lf 138004547862584) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 765696608578928779) (lf 3162467) (lf 765696608578928779) (lf 765696608578928779)) (node (lf 11142112669538808283150) (lf 7822230222052832739358) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 12396716473473078722576) (lf 123158187999296) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 1657386792662171728) (lf 7674728314962298044424) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 5570224147) (lf 10940039198) (lf 5570224147) (lf 5570224147)) (node (lf 134702322573461) (lf 8855301938875533361192) (lf 134702322573461) (lf 134702322573461)) (node (lf 1549304248956272724) (lf 1130494775062216712) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 13798705064518622036022) (lf 7674584206371291693076) (lf 13798705064518622036022) (lf 13798705064518622036022))) (node (node (lf 1288081174635470870) (lf 1080969474624847936) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 2056383) (lf 116559775957036) (lf 2056383) (lf 2056383)) (node (lf 1892515) (lf 1130511268542185492) (lf 1892515) (lf 1892515)) (node (lf 1157563659344281792) (lf 1153051258119880742) (lf 1157563659344281792) (lf 1157563659344281792)))) (node (node (node (lf 13221666949) (lf 3178809) (lf 13221666949) (lf 13221666949)) (node (lf 10920724715757726105608) (lf 9150449830861283524624) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 44535120437257) (lf 9150666023434607001652) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315742763) (lf 140750642700356) (lf 7315742763) (lf 7315742763))) (node (node (lf 17043571204107) (lf 3162479) (lf 17043571204107) (lf 17043571204107)) (node (lf 11745468561) (lf 7822320294045380313118) (lf 11745468561) (lf 11745468561)) (node (lf 1728595) (lf 9150593976835685220424) (lf 1728595) (lf 1728595)) (node (lf 17248952529) (lf 1153011673955860492) (lf 17248952529) (lf 17248952529))) (node (node (lf 14295408787) (lf 11275624488) (lf 14295408787) (lf 14295408787)) (node (lf 30239992635415) (lf 9298167911833444024360) (lf 30239992635415) (lf 30239992635415)) (node (lf 2056403) (lf 1130538755527983112) (lf 2056403) (lf 2056403)) (node (lf 66528440393833) (lf 7674593214670058078230) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1335331) (lf 1117009266760155220) (lf 1335331) (lf 1335331)) (node (lf 499757) (lf 7379517380278345973806) (lf 499757) (lf 499757)) (node (lf 15906709733) (lf 137998776074262) (lf 15906709733) (lf 15906709733)) (node (lf 3449251) (lf 140753326932024) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1171591) (lf 3547567) (lf 1171591) (lf 1171591)) (node (lf 90068884478223274941366282) (lf 9150593946049359642640) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 128106595131529) (lf 9298113876334496874550) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906726061) (lf 1130534364192292972) (lf 15906726061) (lf 15906726061))) (node (node (lf 11745222791) (lf 3342711) (lf 11745222791) (lf 11745222791)) (node (lf 16174817425) (lf 8855446048566051340318) (lf 16174817425) (lf 16174817425)) (node (lf 134704470319301) (lf 131955623329876) (lf 134704470319301) (lf 134704470319301)) (node (lf 68727597867061) (lf 8559964868217642598414) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 12282159251) (lf 819750794189783086) (lf 12282159251) (lf 12282159251)) (node (lf 35737953558581) (lf 7379508371979579588652) (lf 35737953558581) (lf 35737953558581)) (node (lf 1826911) (lf 1130538755796418572) (lf 1826911) (lf 1826911)) (node (lf 136905708437736) (lf 1153012775078117412) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 88255274414891845003001860) (lf 1135043456478969976) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4228243487) (lf 9150485876150976970798) (lf 4228243487) (lf 4228243487)) (node (lf 7449927719) (lf 936838892849070116) (lf 7449927719) (lf 7449927719)) (node (lf 3260687) (lf 1153051260938453072) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 1204357) (lf 3473695) (lf 1204357) (lf 1204357)) (node (lf 56628540203047) (lf 7895981161854204739600) (lf 56628540203047) (lf 56628540203047)) (node (lf 565315) (lf 136351119769646) (lf 565315) (lf 565315)) (node (lf 108807751488355205487820872) (lf 1130533259983028262) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 11342520453) (lf 3342681) (lf 11342520453) (lf 11342520453)) (node (lf 15906218149) (lf 8855211861385427648542) (lf 15906218149) (lf 15906218149)) (node (lf 16040730767) (lf 8265096213702441074752) (lf 16040730767) (lf 16040730767)) (node (lf 16175194343) (lf 6125057697579801018376) (lf 16175194343) (lf 16175194343))) (node (node (lf 9731940489) (lf 1008895936393117712) (lf 9731940489) (lf 9731940489)) (node (lf 31339638579221) (lf 95668786282536) (lf 31339638579221) (lf 31339638579221)) (node (lf 16577650839) (lf 129752774959212) (lf 16577650839) (lf 16577650839)) (node (lf 136905641074869) (lf 1107963581578018830) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1269907) (lf 12080930868) (lf 1269907) (lf 1269907)) (node (lf 516139) (lf 105564659515436) (lf 516139) (lf 516139)) (node (lf 942183) (lf 1098963530759962638) (lf 942183) (lf 942183)) (node (lf 9445872513899808129212) (lf 1098969576328593446) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 4630618117) (lf 3326251) (lf 4630618117) (lf 4630618117)) (node (lf 8486322024707295297670) (lf 9150395787665754980368) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1761481) (lf 109963242962996) (lf 1761481) (lf 1761481)) (node (lf 136905372803241) (lf 17181139000) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1140957189) (lf 3342691) (lf 1140957189) (lf 1140957189)) (node (lf 11142328850567594819598) (lf 9150395795362336374814) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1712273) (lf 136352327729216) (lf 1712273) (lf 1712273)) (node (lf 141303419363565) (lf 8707800026287440527368) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 12013723795) (lf 810740302842593320) (lf 12013723795) (lf 12013723795)) (node (lf 134702322458773) (lf 8855337967672552390696) (lf 134702322458773) (lf 134702322458773)) (node (lf 778333) (lf 1130511267736879112) (lf 778333) (lf 778333)) (node (lf 136905775440087) (lf 1153012774004375572) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 12819095695) (lf 12886237248) (lf 12819095695) (lf 12819095695)) (node (lf 1400987) (lf 117659287601196) (lf 1400987) (lf 1400987)) (node (lf 1089999768121016482) (lf 1062934734143586324) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 9482761497348356702400) (lf 1098986069003108408) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 1006706695) (lf 3359035) (lf 1006706695) (lf 1006706695)) (node (lf 128104447402149) (lf 9150485859658302554128) (lf 128104447402149) (lf 128104447402149)) (node (lf 7047094345) (lf 138550545711156) (lf 7047094345) (lf 7047094345)) (node (lf 1941613) (lf 1062963871671484496) (lf 1941613) (lf 1941613))) (node (node (lf 25840603750407) (lf 3408241) (lf 25840603750407) (lf 25840603750407)) (node (lf 16174669993) (lf 9298059819944828796958) (lf 16174669993) (lf 16174669993)) (node (lf 16309199059) (lf 9298239987019668127816) (lf 16309199059) (lf 16309199059)) (node (lf 7852679251) (lf 9076861010750892507148) (lf 7852679251) (lf 7852679251))) (node (node (lf 14295670933) (lf 864785697394393132) (lf 14295670933) (lf 14295670933)) (node (lf 100617327796375) (lf 131952670539816) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510321749) (lf 698139315498287116) (lf 6510321749) (lf 6510321749)) (node (lf 66528440295481) (lf 7674728322658879438870) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 417827) (lf 14228414548) (lf 417827) (lf 417827)) (node (lf 12953559213) (lf 100067235512366) (lf 12953559213) (lf 12953559213)) (node (lf 16443613413) (lf 1130531059885998102) (lf 16443613413) (lf 16443613413)) (node (lf 3383707) (lf 8560226106682844512324) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1122313) (lf 3260741) (lf 1122313) (lf 1122313)) (node (lf 11745452171) (lf 9298239956233342550032) (lf 11745452171) (lf 11745452171)) (node (lf 15906513093) (lf 9150593966940080570422) (lf 15906513093) (lf 15906513093)) (node (lf 16980517101) (lf 1108015258960576620) (lf 16980517101) (lf 16980517101))) (node (node (lf 9346855575561) (lf 3219847) (lf 9346855575561) (lf 9346855575561)) (node (lf 1080969475363537040) (lf 9150666011339979096094) (lf 1080969475363537040) (lf 1080969475363537040)) (node (lf 134704470204565) (lf 123159664394326) (lf 134704470204565) (lf 134704470204565)) (node (lf 112434676557187077582389332) (lf 6125057700878335901710) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 14429708439) (lf 1080959575597105187) (lf 14429708439) (lf 14429708439)) (node (lf 66524816023607) (lf 8855247897879028072492) (lf 66524816023607) (lf 66524816023607)) (node (lf 15101321431) (lf 698140415144149006) (lf 15101321431) (lf 15101321431)) (node (lf 2072827) (lf 140748494667812) (lf 2072827) (lf 2072827))) (node (node (lf 125905692598437) (lf 16912449603) (lf 125905692598437) (lf 125905692598437)) (node (lf 12819292335) (lf 8265096203806836424750) (lf 12819292335) (lf 12819292335)) (node (lf 1908967) (lf 1062939682415673380) (lf 1908967) (lf 1908967)) (node (lf 3195157) (lf 9076861061328427384936) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1335431) (lf 3260709) (lf 1335431) (lf 1335431)) (node (lf 88859811084653856798556166) (lf 94567664025616) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 11953940565910847266882) (lf 9150404814656219037748) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 108807751488355205487591464) (lf 140748629696550) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 13490266249) (lf 3490139) (lf 13490266249) (lf 13490266249)) (node (lf 130303739076749) (lf 6715398556030482104350) (lf 130303739076749) (lf 130303739076749)) (node (lf 130856783577230) (lf 116561118134336) (lf 130856783577230) (lf 130856783577230)) (node (lf 16040911023) (lf 1153011673687425032) (lf 16040911023) (lf 16040911023))) (node (node (lf 14026940557) (lf 10939924496) (lf 14026940557) (lf 14026940557)) (node (lf 31339638464533) (lf 8264952085320225423400) (lf 31339638464533) (lf 31339638464533)) (node (lf 8120885333) (lf 1130481580922486792) (lf 8120885333) (lf 8120885333)) (node (lf 134705544077493) (lf 8781532962685419290638) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 156136825651220) (lf 900819985864613942) (lf 156136825651220) (lf 156136825651220)) (node (lf 1564861) (lf 9150485875051465343020) (lf 1564861) (lf 1564861)) (node (lf 876579) (lf 698140415546802196) (lf 876579) (lf 876579)) (node (lf 141304224751809) (lf 8560226090190170095654) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 9463472261) (lf 3506477) (lf 9463472261) (lf 9463472261)) (node (lf 57727112241189) (lf 8855256889685120040976) (lf 57727112241189) (lf 57727112241189)) (node (lf 14430052487) (lf 9298113875234985246772) (lf 14430052487) (lf 14430052487)) (node (lf 9150666052579048063144) (lf 1130517868833275972) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 95117487743115) (lf 3260777) (lf 95117487743115) (lf 95117487743115)) (node (lf 11745419407) (lf 9150404802561591132190) (lf 11745419407) (lf 11745419407)) (node (lf 16175079633) (lf 9150539933640156676168) (lf 16175079633) (lf 16175079633)) (node (lf 16175194321) (lf 1153049057083326472) (lf 16175194321) (lf 16175194321))) (node (node (lf 1220629) (lf 954855490918711336) (lf 1220629) (lf 1220629)) (node (lf 1098977826827436180) (lf 8265096200508301541416) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 12765696389844770111562) (lf 1130531058946473992) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 135805189939383) (lf 8707800032884510294036) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1581215) (lf 1080973872671359048) (lf 1581215) (lf 1581215)) (node (lf 1548349) (lf 9150666019036560490540) (lf 1548349) (lf 1548349)) (node (lf 7047258181) (lf 1130538756333289492) (lf 7047258181) (lf 7047258181)) (node (lf 3219847) (lf 1071971067906097208) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2617368583) (lf 3522875) (lf 2617368583) (lf 2617368583)) (node (lf 11342749833) (lf 8855391997673941401616) (lf 11342749833) (lf 11342749833)) (node (lf 14027399365) (lf 105565330604086) (lf 14027399365) (lf 14027399365)) (node (lf 68726792429613) (lf 140754334384208) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 9731956875) (lf 3195253) (lf 9731956875) (lf 9731956875)) (node (lf 11611218065) (lf 8855392005370522796062) (lf 11611218065) (lf 11611218065)) (node (lf 16309182611) (lf 138551887888456) (lf 16309182611) (lf 16309182611)) (node (lf 16577880275) (lf 6124985643284297842702) (lf 16577880275) (lf 16577880275))) (node (node (lf 30238650327059) (lf 1080958479508570156) (lf 30238650327059) (lf 30238650327059)) (node (lf 135802505322663) (lf 6641611587432091074604) (lf 135802505322663) (lf 135802505322663)) (node (lf 761941) (lf 85221546852364) (lf 761941) (lf 761941)) (node (lf 8121131065) (lf 8781587010278994346006) (lf 8121131065) (lf 8121131065))) (node (node (lf 1466531) (lf 14362632278) (lf 1466531) (lf 1466531)) (node (lf 16980091053) (lf 8265006131814288850990) (lf 16980091053) (lf 16980091053)) (node (lf 16443547813) (lf 140747891458070) (lf 16443547813) (lf 16443547813)) (node (lf 3260681) (lf 1153051260133146692) (lf 3260681) (lf 3260681)))) (node (node (node (lf 40133315338245) (lf 3244363) (lf 40133315338245) (lf 40133315338245)) (node (lf 59926403964941) (lf 138548129792016) (lf 59926403964941) (lf 59926403964941)) (node (lf 15906513037) (lf 131953610063926) (lf 15906513037) (lf 15906513037)) (node (lf 139104127590573) (lf 1130538762373087342) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1224988445433233416) (lf 3441021) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 3691421747) (lf 136350046027806) (lf 3691421747) (lf 3691421747)) (node (lf 1098995421161226388) (lf 9298276023513268551766) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 112434676557187076642734132) (lf 747675607227482126) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 100615985488019) (lf 1135002774548742190) (lf 100615985488019) (lf 100615985488019)) (node (lf 66524279119913) (lf 7084369473998944649260) (lf 66524279119913) (lf 66524279119913)) (node (lf 1826975) (lf 747682759824424974) (lf 1826975) (lf 1826975)) (node (lf 68727329366109) (lf 8707800041680603316260) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 125906229502117) (lf 9297870661063897497616) (lf 125906229502117) (lf 125906229502117)) (node (lf 1581121) (lf 116559910174766) (lf 1581121) (lf 1581121)) (node (lf 16040911015) (lf 1130538757407031332) (lf 16040911015) (lf 16040911015)) (node (lf 3162391) (lf 9076897092324469669996) (lf 3162391) (lf 3162391)))))) (node (node (node (node (node (lf 155655) (lf 3391773) (lf 155655) (lf 155655)) (node (lf 8412526040113556504708) (lf 8264898028930557345808) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 175926223028280) (lf 8855446057362144362542) (lf 175926223028280) (lf 175926223028280)) (node (lf 62129454227529) (lf 137999849816102) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 9740205152082650513412) (lf 3342673) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 11068532857727317475340) (lf 9297915704756752678942) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 120960239304844) (lf 7896107289032050409536) (lf 120960239304844) (lf 120960239304844)) (node (lf 62129856929839) (lf 140753998405750) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 9731956877) (lf 116559171977283) (lf 9731956877) (lf 9731956877)) (node (lf 16308936883) (lf 9150359772062875484200) (lf 16308936883) (lf 16308936883)) (node (lf 7986667543) (lf 9298276029010826690656) (lf 7986667543) (lf 7986667543)) (node (lf 139104664576181) (lf 8781397854696597929998) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 7896026205551422750854) (lf 900818892459933748) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 11511308769138242404392) (lf 100067101294636) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 17248821469) (lf 1130511268139532302) (lf 17248821469) (lf 17248821469)) (node (lf 114852565098911132447113276) (lf 1153049058962374692) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1089541) (lf 3227943) (lf 1089541) (lf 1089541)) (node (lf 100617059360903) (lf 9150368766067990708240) (lf 100617059360903) (lf 100617059360903)) (node (lf 14295834821) (lf 9298023803242437673012) (lf 14295834821) (lf 14295834821)) (node (lf 128108608430249) (lf 127553751547960) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 9597722763) (lf 3490145) (lf 9597722763) (lf 9597722763)) (node (lf 34637770711055) (lf 95668115193886) (lf 34637770711055) (lf 34637770711055)) (node (lf 62128917192721) (lf 8855446067257749012544) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129856913489) (lf 1044909887320424456) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1204243) (lf 819744752982736926) (lf 1204243) (lf 1204243)) (node (lf 93091568025198314593337364) (lf 9150404808059149271080) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8120967253) (lf 738675560167014408) (lf 8120967253) (lf 8120967253)) (node (lf 9298262528114529304756) (lf 9076861011850404134926) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 52228882882575) (lf 954868679756480547) (lf 52228882882575) (lf 52228882882575)) (node (lf 1564851) (lf 8855392013067104190508) (lf 1564851) (lf 1564851)) (node (lf 1876131) (lf 1130494775867523092) (lf 1876131) (lf 1876131)) (node (lf 141303956250817) (lf 1153035864956862502) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 11074117765) (lf 3424565) (lf 11074117765) (lf 11074117765)) (node (lf 57728185999397) (lf 7822284257551779889168) (lf 57728185999397) (lf 57728185999397)) (node (lf 1646665) (lf 9150593965840568942644) (lf 1646665) (lf 1646665)) (node (lf 1925227) (lf 1130534361507938372) (lf 1925227) (lf 1925227))) (node (node (lf 11610988677) (lf 3260781) (lf 11610988677) (lf 11610988677)) (node (lf 8781505959233624260750) (lf 9150449838557864919070) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16175079633) (lf 9298122893429356281928) (lf 16175079633) (lf 16175079633)) (node (lf 16175177937) (lf 8559955859918876213260) (lf 16175177937) (lf 16175177937))) (node (node (lf 5704687637) (lf 1080956277062393896) (lf 5704687637) (lf 5704687637)) (node (lf 31339772698647) (lf 117659019165736) (lf 31339772698647) (lf 31339772698647)) (node (lf 1827027) (lf 1098963530357309448) (lf 1827027) (lf 1827027)) (node (lf 1117028512710705334) (lf 1153055654958497812) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1843345) (lf 963886874261880867) (lf 1843345) (lf 1843345)) (node (lf 4094074925) (lf 8264952088618760306734) (lf 4094074925) (lf 4094074925)) (node (lf 7852564549) (lf 1130493676490096662) (lf 7852564549) (lf 7852564549)) (node (lf 3318163) (lf 1108013059601662008) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1122439) (lf 3473729) (lf 1122439) (lf 1122439)) (node (lf 1400875) (lf 9298122862643030704144) (lf 1400875) (lf 1400875)) (node (lf 15638012041) (lf 9298059833138968330294) (lf 15638012041) (lf 15638012041)) (node (lf 132507057873069) (lf 1130538761970434152) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 11745222795) (lf 3252619) (lf 11745222795) (lf 11745222795)) (node (lf 12953395345) (lf 9150548917749667250206) (lf 12953395345) (lf 12953395345)) (node (lf 7852433429) (lf 9298167936022699835476) (lf 7852433429) (lf 7852433429)) (node (lf 68727329415253) (lf 675618013189423118) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10256777031044682629126) (lf 11544059948) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1107986125593821334) (lf 9297942734051098345516) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1810645) (lf 1062934733606715404) (lf 1810645) (lf 1810645)) (node (lf 141303956300009) (lf 747687701855387684) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 55528894341157) (lf 15033172035) (lf 55528894341157) (lf 55528894341157)) (node (lf 4362592287) (lf 7822320302841473335342) (lf 4362592287) (lf 4362592287)) (node (lf 7986815079) (lf 137999715598372) (lf 7986815079) (lf 7986815079)) (node (lf 3244301) (lf 9076843033735778336848) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522845) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 30239321546759) (lf 6641602564839673528336) (lf 30239321546759) (lf 30239321546759)) (node (lf 17248559293) (lf 9150666020136072118318) (lf 17248559293) (lf 17248559293)) (node (lf 66528037642281) (lf 1044926383417786406) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 11342520455) (lf 3211609) (lf 11342520455) (lf 11342520455)) (node (lf 11611234445) (lf 7822194193255813709854) (lf 11611234445) (lf 11611234445)) (node (lf 1827025) (lf 9298059838636526469184) (lf 1827025) (lf 1827025)) (node (lf 13503521126143666995246) (lf 1152998479547695112) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1187983) (lf 900809545336029200) (lf 1187983) (lf 1187983)) (node (lf 8929043885775664726162) (lf 7822203205952626606120) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 135804116164759) (lf 136355548954736) (lf 135804116164759) (lf 135804116164759)) (node (lf 139104933028021) (lf 882783596854050830) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1220745) (lf 1116991674574110772) (lf 1220745) (lf 1220745)) (node (lf 499755) (lf 8265006130714777223212) (lf 499755) (lf 499755)) (node (lf 942181) (lf 1130531059349127182) (lf 942181) (lf 942181)) (node (lf 9445872513900345131228) (lf 1153055656032239652) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 4630585349) (lf 3457321) (lf 4630585349) (lf 4630585349)) (node (lf 8486322024707362447522) (lf 7822230214356251344912) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 14295801989) (lf 8855337974269622157364) (lf 14295801989) (lf 14295801989)) (node (lf 136904835899561) (lf 138004682096696) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1155085) (lf 3195235) (lf 1155085) (lf 1155085)) (node (lf 11142328850567594852390) (lf 7896017198347805163550) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1712329) (lf 9150666030031676768320) (lf 1712329) (lf 1712329)) (node (lf 1657386792662138960) (lf 8560172030501967134728) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 10134659219) (lf 10603749406) (lf 10134659219) (lf 10134659219)) (node (lf 103915996881045) (lf 105564391079976) (lf 103915996881045) (lf 103915996881045)) (node (lf 1549304248285167688) (lf 85221278416904) (lf 1549304248285167688) (lf 1549304248285167688)) (node (lf 113038991888536552793096246) (lf 1153011674492731412) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 1288081174635470862) (lf 1116998271643877440) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 1466539) (lf 8265105209906579554348) (lf 1466539) (lf 1466539)) (node (lf 1990891) (lf 1130517865612050452) (lf 1990891) (lf 1990891)) (node (lf 1157563659344150720) (lf 1153055656166457382) (lf 1157563659344150720) (lf 1157563659344150720)))) (node (node (node (lf 13221798021) (lf 3211577) (lf 13221798021) (lf 13221798021)) (node (lf 10920940896786378440740) (lf 9298023783451228373008) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 7047028805) (lf 131953475846196) (lf 7047028805) (lf 7047028805)) (node (lf 16040960235) (lf 140754334285892) (lf 16040960235) (lf 16040960235))) (node (node (lf 17043571204103) (lf 3211631) (lf 17043571204103) (lf 17043571204103)) (node (lf 16174669997) (lf 7896107270340352737310) (lf 16174669997) (lf 16174669997)) (node (lf 5839167571) (lf 9298167929425630068808) (lf 5839167571) (lf 5839167571)) (node (lf 9445818464107210014928) (lf 1153012773467504652) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 117110136283283) (lf 783720904101576748) (lf 117110136283283) (lf 117110136283283)) (node (lf 65424633159703) (lf 123156577386536) (lf 65424633159703) (lf 65424633159703)) (node (lf 1728667) (lf 140747891343368) (lf 1728667) (lf 1728667)) (node (lf 8121147509) (lf 1153012774138593302) (lf 8121147509) (lf 8121147509))) (node (node (lf 303139) (lf 1135023662652096547) (lf 303139) (lf 303139)) (node (lf 8389107757) (lf 7896026214343152943150) (lf 8389107757) (lf 8389107757)) (node (lf 16443580645) (lf 1130511268676403222) (lf 16443580645) (lf 16443580645)) (node (lf 3482023) (lf 140753461166136) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11208417415) (lf 3178821) (lf 11208417415) (lf 11208417415)) (node (lf 11745468587) (lf 9298167898639304491024) (lf 11745468587) (lf 11745468587)) (node (lf 1044949476249731208) (lf 116560447045686) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 139104396091621) (lf 1099008061853302892) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 11745353871) (lf 3424633) (lf 11745353871) (lf 11745353871)) (node (lf 864786797510852752) (lf 9150593953745941037086) (lf 864786797510852752) (lf 864786797510852752)) (node (lf 117112149942421) (lf 9298276022413756923988) (lf 117112149942421) (lf 117112149942421)) (node (lf 66528305913909) (lf 8707538820807587446798) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 14429642899) (lf 900815593925050414) (lf 14429642899) (lf 14429642899)) (node (lf 31339772813353) (lf 7822230229749414133804) (lf 31339772813353) (lf 31339772813353)) (node (lf 6510338135) (lf 140747891376140) (lf 6510338135) (lf 6510338135)) (node (lf 140754200477928) (lf 936838887815708708) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 88255274414894044026257412) (lf 16644333688) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953575607) (lf 9298059828740921819182) (lf 12953575607) (lf 12953575607)) (node (lf 7986798631) (lf 1130517866685792292) (lf 7986798631) (lf 7986798631)) (node (lf 3408145) (lf 9076870055333542608976) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1335429) (lf 3522847) (lf 1335429) (lf 1335429)) (node (lf 56628003266567) (lf 8264916043329066860560) (lf 56628003266567) (lf 56628003266567)) (node (lf 614467) (lf 138550143057966) (lf 614467) (lf 614467)) (node (lf 108807751488355205487820840) (lf 1130534359494672422) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 13490004101) (lf 3359067) (lf 13490004101) (lf 13490004101)) (node (lf 12684992653) (lf 9150359766565317345310) (lf 12684992653) (lf 12684992653)) (node (lf 1958111) (lf 8855392024062220468288) (lf 1958111) (lf 1958111)) (node (lf 132507192058031) (lf 738665109437841416) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 114908697043081) (lf 1134986279256350736) (lf 114908697043081) (lf 114908697043081)) (node (lf 29140480991253) (lf 6715425583125804515368) (lf 29140480991253) (lf 29140480991253)) (node (lf 1108007568553951382) (lf 698134917183275016) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 139104664461525) (lf 140747018272782) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1269899) (lf 12080144436) (lf 1269899) (lf 1269899)) (node (lf 1007679) (lf 7896107278036934131756) (lf 1007679) (lf 1007679)) (node (lf 843843) (lf 1130538755930636302) (lf 843843) (lf 843843)) (node (lf 9335178535360133824700) (lf 140748628885542) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 2483200005) (lf 3375405) (lf 2483200005) (lf 2483200005)) (node (lf 1384489) (lf 9297969740255699828752) (lf 1384489) (lf 1384489)) (node (lf 1892553) (lf 8265096207105371308084) (lf 1892553) (lf 1892553)) (node (lf 132506789159081) (lf 17180876856) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 3020038157) (lf 3178857) (lf 3020038157) (lf 3020038157)) (node (lf 11745452199) (lf 9297969747952281223198) (lf 11745452199) (lf 11745452199)) (node (lf 15101206729) (lf 138551351017536) (lf 15101206729) (lf 15101206729)) (node (lf 141303419363561) (lf 9002947931467330224136) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 14161207443) (lf 819747502097350696) (lf 14161207443) (lf 14161207443)) (node (lf 846776247694688404) (lf 9150485872852442087464) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1007709) (lf 936833943771676680) (lf 1007709) (lf 1007709)) (node (lf 136905775440055) (lf 936830091722686484) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 14966841503) (lf 12885450816) (lf 14966841503) (lf 14966841503)) (node (lf 2056363) (lf 9150593961442522431532) (lf 2056363) (lf 2056363)) (node (lf 1876069) (lf 1130533258775068692) (lf 1876069) (lf 1876069)) (node (lf 3162371) (lf 140750642249784) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1543577607) (lf 3391803) (lf 1543577607) (lf 1543577607)) (node (lf 11342766217) (lf 9298059812248247402512) (lf 11342766217) (lf 11342766217)) (node (lf 5436416009) (lf 8265006136212335362102) (lf 5436416009) (lf 5436416009)) (node (lf 68727060930667) (lf 1130533262801600592) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 81604190059559036492267526) (lf 3457393) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 16174817455) (lf 109961766567966) (lf 16174817455) (lf 16174817455)) (node (lf 14295916691) (lf 131954818023496) (lf 14295916691) (lf 14295916691)) (node (lf 16577896691) (lf 1153051256375050252) (lf 16577896691) (lf 16577896691))) (node (node (lf 117110136283269) (lf 954857689941966892) (lf 117110136283269) (lf 117110136283269)) (node (lf 135801968418983) (lf 9298275998224501112872) (lf 135801968418983) (lf 135801968418983)) (node (lf 8389402717) (lf 738675560435449868) (lf 8389402717) (lf 8389402717)) (node (lf 8121147449) (lf 1153029266813255702) (lf 8121147449) (lf 8121147449))) (node (node (lf 1351843) (lf 14227767363) (lf 1351843) (lf 1351843)) (node (lf 16980123837) (lf 7379562416274619760686) (lf 16980123837) (lf 16980123837)) (node (lf 15906676933) (lf 1062934734277804054) (lf 15906676933) (lf 15906676933)) (node (lf 3490055) (lf 1153035866970128452) (lf 3490055) (lf 3490055)))) (node (node (node (lf 22541129293831) (lf 3293509) (lf 22541129293831) (lf 22541129293831)) (node (lf 15772016811) (lf 131951059927056) (lf 15772016811) (lf 15772016811)) (node (lf 14027366541) (lf 9298167919530025418806) (lf 14027366541) (lf 14027366541)) (node (lf 139104396091565) (lf 1130538762238869612) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 44531361898509) (lf 3375485) (lf 44531361898509) (lf 44531361898509)) (node (lf 1080969475363504272) (lf 9298239963929923944478) (lf 1080969475363504272) (lf 1080969475363504272)) (node (lf 1098999269653364932) (lf 9150666042126304673878) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 112434676557187077582389300) (lf 7231862345302922264590) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 12282159239) (lf 1080959579020197934) (lf 12282159239) (lf 12282159239)) (node (lf 66524279136297) (lf 9150395803058917769260) (lf 66524279136297) (lf 66524279136297)) (node (lf 1843423) (lf 1130485979371716622) (lf 1843423) (lf 1843423)) (node (lf 2056435) (lf 7674728330355460833316) (lf 2056435) (lf 2056435))) (node (node (lf 99517145063557) (lf 6198817656675055681552) (lf 99517145063557) (lf 99517145063557)) (node (lf 12819292319) (lf 8855392014166615818286) (lf 12819292319) (lf 12819292319)) (node (lf 15638257831) (lf 1130533259848810532) (lf 15638257831) (lf 15638257831)) (node (lf 3227925) (lf 1153051262549065832) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 1204363) (lf 3309861) (lf 1204363) (lf 1204363)) (node (lf 88859811120682653817520134) (lf 6641611572038928285712) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 11953868501719538221060) (lf 100067638165556) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 108807751488355205353373736) (lf 140754334040102) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 7379454313395251101828) (lf 3539291) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8707709974640019669132) (lf 7895990176750040891422) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1712209) (lf 8855401031261475225664) (lf 1712209) (lf 1712209)) (node (lf 1080995317913796782) (lf 747672308692598792) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1187977) (lf 9664225296) (lf 1187977) (lf 1187977)) (node (lf 64325255864357) (lf 9297969753449839362088) (lf 64325255864357) (lf 64325255864357)) (node (lf 6510272585) (lf 698139315229851656) (lf 6510272585) (lf 6510272585)) (node (lf 9298276040563618513108) (lf 8560226076996030562318) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 156136825651212) (lf 954863187500105782) (lf 156136825651212) (lf 156136825651212)) (node (lf 1548467) (lf 9298059827641410191404) (lf 1548467) (lf 1548467)) (node (lf 106994141370981130044981282) (lf 1130485979774369812) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141304224686305) (lf 8707800042780114944038) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 10000343173) (lf 3359023) (lf 10000343173) (lf 10000343173)) (node (lf 31338833174537) (lf 9150404794865009737744) (lf 31338833174537) (lf 31338833174537)) (node (lf 1892567) (lf 116560312827956) (lf 1892567) (lf 1892567)) (node (lf 8855486620552901755048) (lf 1044942876092203076) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 9731940491) (lf 3309929) (lf 9731940491) (lf 9731940491)) (node (lf 16040452263) (lf 100066161770526) (lf 16040452263) (lf 16040452263)) (node (lf 16174948497) (lf 9298113886230101524552) (lf 16174948497) (lf 16174948497)) (node (lf 141303419347177) (lf 9076861008551869251592) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 3556941843) (lf 1008898681950502947) (lf 3556941843) (lf 3556941843)) (node (lf 9002857884217955877012) (lf 8855392010868080934952) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1827037) (lf 1062934733338279944) (lf 1827037) (lf 1827037)) (node (lf 1117028513516142806) (lf 8781587009179482718228) (lf 1117028513516142806) (lf 1117028513516142806))) (node (node (lf 1843359) (lf 1135017065582231587) (lf 1843359) (lf 1843359)) (node (lf 4362575925) (lf 131952938975276) (lf 4362575925) (lf 4362575925)) (node (lf 7047258149) (lf 140747891441684) (lf 7047258149) (lf 7047258149)) (node (lf 3227907) (lf 1098992666072973368) (lf 3227907) (lf 3227907)))) (node (node (node (lf 2617434119) (lf 3350935) (lf 2617434119) (lf 2617434119)) (node (lf 15637749925) (lf 9150539902853831098384) (lf 15637749925) (lf 15637749925)) (node (lf 15638012101) (lf 7822320307239519846454) (lf 15638012101) (lf 15638012101)) (node (lf 13429734148749317144620) (lf 1062977065811017832) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 9731956871) (lf 3277173) (lf 9731956871) (lf 9731956871)) (node (lf 16174653609) (lf 9150539910550412492830) (lf 16174653609) (lf 16174653609)) (node (lf 1089988771796639890) (lf 8855401042256591503444) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 16577880243) (lf 7231790287708884205582) (lf 16577880243) (lf 16577880243))) (node (node (lf 47830836371475) (lf 1116987273641295907) (lf 47830836371475) (lf 47830836371475)) (node (lf 135801968320663) (lf 7379481350381815316524) (lf 135801968320663) (lf 135801968320663)) (node (lf 1024093) (lf 137998104985612) (lf 1024093) (lf 1024093)) (node (lf 8121032761) (lf 9002947939163911618582) (lf 8121032761) (lf 8121032761))) (node (node (lf 1351717) (lf 14362001475) (lf 1351717) (lf 1351717)) (node (lf 1135012671898681516) (lf 8855301942174068244526) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 15369543845) (lf 140754333909014) (lf 15369543845) (lf 15369543845)) (node (lf 3293449) (lf 1153055658179723332) (lf 3293449) (lf 3293449)))) (node (node (node (lf 40134926016521) (lf 3178833) (lf 40134926016521) (lf 40134926016521)) (node (lf 33538124849165) (lf 6346436652957855711262) (lf 33538124849165) (lf 33538124849165)) (node (lf 15906611397) (lf 9298276005921082507318) (lf 15906611397) (lf 15906611397)) (node (lf 15906676909) (lf 140754334629998) (lf 15906676909) (lf 15906676909))) (node (node (lf 1225023080250851340) (lf 3473789) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 3557187603) (lf 138549069316126) (lf 3557187603) (lf 3557187603)) (node (lf 9003002017000365523092) (lf 136353804124246) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104933028083) (lf 7231871352502177021966) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 118208171532435) (lf 11678277678) (lf 118208171532435) (lf 118208171532435)) (node (lf 66524816023593) (lf 7379517379178834346028) (lf 66524816023593) (lf 66524816023593)) (node (lf 1843297) (lf 1130494775464869902) (lf 1843297) (lf 1843297)) (node (lf 68727329366077) (lf 8781587017975575740452) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 6641602578041397330052) (lf 86871082516496) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1441187619047702584) (lf 8855401021365870575662) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 2023655) (lf 140748495478820) (lf 2023655) (lf 2023655)) (node (lf 3277079) (lf 1153055660864077932) (lf 3277079) (lf 3277079)))))))
set_option maxRecDepth 524288 in
private def p37667 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5ec8394051886a05ec028482191a22142346c0fb015e2084346834300ae016402a80531db63d3484790729db70d0c03b807900ae016402a8ee514ff015c02a805303b2180c8398233210a117422284930922123c6bb8d751de20adc12c8253015a3bb47718ee708e6154426d8025009a29fc18e8eda8b0b15442068585039542960eb804f0049428e2698550a0eb12bc2194f05863a29fa3fac1490fea213a53fc009000217943af85bf21491a36410834301f601dc03c80f300b2015403a80530d1a41cc53f8f991c163c0470681b101e212640c48013003e3ccc7c881870a06145428684351f4a15443ab90970866176c2e885df0eda099459b4a7f868641cc2498eff1afe35f4247845d1dfa1ee422285ab0bfe17d4785875708e6154409b84df09da1db466d468da15620841a180fb01e6016402a80531e0a382c7808e0d03620b0415c84990d1a061c09a81370776154420690a28d1b016407d8055215620847828f0101e601e403b82a11f3206247998f9103620b147d084991c1a382c83a80570a06145428684351f4a15443ab909708fe3e7c3468f9d0ba210cc02785631ed2072c1408a7ea12f1384278909706423e8a782c2a100ee01e402c805500a6124c77f8efd08ba12442478f070f7211142ff85f51e163c0c3ab868d08ea3c123dccd7d1afe1ee2857c5670aa142ae1a1805303b2180c11980fb00ee01e402a80090002062485582bd1dc23c4415f825904a63c8478f8ef90ebe17948535097800e000484b47f591ea1fd2466c8f3119942b61e981caa157015405780f31042180c1a1805300ea422c8558444a1170764301823305a20af40c484b708ba3614845816b039542ae0ec860304660b440ba90a98962072a853c5bf063a429630d81ed2143425445c47b98a1a11cc2a8468d8bd616e435186490c3622dc3dc88cd0d19424e4508876904320841a180fb00ae01640299093214241cc7a650a1831203ec03c80f300b2015402990731e023ccc7c881b101e2007c0c385030a2a415c3ab8fa4a1270d0c410909300ae016402a805320e63b962498ee4a1270624849505789ca415a84bc14920a214ba84ac8f51035424e03b807900b2015402990730926124476e8efd1e0e139484a8f0308c64282843c5030a5d2086843834301f601dc03c805700b201540299093211e124c2488ee51de20764301823304b23bb4773875f20dd1f2e3e58820a127062484b90a501f601dc03c805900aa014c8538f011e663e4416284e51f4242547ce85f5088a140c28a90931f49429e02981d9057e0af43018f211dc23c4411984e504b2425478f50a5883603ec079805900aa01d4029846f086a42347058f011c1a06c424c8187026e1544851c1cb0b0e3e9a84bc0af212e01460c4841b00ee01e402c805500ea014c249849100a23bf476e8f0709ca425478190a18bea1114281851521263c2a028c1d9056e180c119844504a605bc0288025213b065c0565097831202bc84b819301de05ac20d807700f2016402a807500a61244231909d2117076415b908b015a094c0288024a13f03cc0e5509d9dfa3b747818f072137139484a509985760adc1dd506d8b960c748368422a12b002c00085bd0bca1d7c84a509781e612dc0e550958c36412c21150938eae415a848c8d11121417e1908c3a9023417c408508f9dd60af47a6508d84b2422e0ec9064a10f41d407d8077037a02dc84350898ac612c4243508780aa015c0e48a7ea107007c0c3507da0fa204253fc2cb14fe0b4458281a90ab215c43eac8110faa228c2c0507580ee41d41f483e32105421615e8ee8a10702dc83bd07717c942063008232a0ff02b4012507d920a228a83dc14d02a6009283ac3eb07d241d283cc56709f141868308580a0ef2e541648b2e94ff0b2c1688a7ea0eb41d40de8aa6a0eb06f41688a88a0e707643018234a0e321c447a884e8fcf239c3f3506f8bca4132836c14910ea1fe646887f8918b239c462506b8dae1c7a828d0510fe941a63ba8794a0cf23d443850658c0608ca831c807114920e647d8838a0c323e4452505f920a23da82ec8771142207a82dc56b0919416631c846ea0af002c000841f20ab14bc829c87120a323d4447504f908e23c4404504d801600042de84210c36412e43888f51171412636c84dea08f1bb41e58782a08b193c34148fd908e23c447e50438be618ea322c5a10e81190e32185a10c8941063e88900a07f17e43a048d782ae10bc28047cf8f9e235a816c3cd205940de1e4903686d70dac1d782c6a07b076c0ee83baa077208c479886ea0731dd41ee86810f2d40863b99020a06f1dcc2af86ed0f0540d6431880791f6201a819d025080120c63dc883104d940c6431884591f62112487c90f0049235606381fb053d1ac646a86b0a05f04f437284faa05b157c32d8784a0570c0c814c26f07b20eea813c55f0339409647c8862a04707c417b50218abe1e0a80fc5db0865407640c901b91e6208a435c4010fa71f4c43548ad8f7222b42cf484391b2210a41fc905107d406626984faa02f07dc13248d591aa23e647d88f8a02b0f9c2029013835e4046430900f920a2042806c8b711e622b2805c3e520130f0c20280b7200f21a40cf87d18fa22032204c0b7033e03fc40388fb0fdd101e204838b080d40162ac83c30339400e2b883e70359) (ReplayFast.packedGroup 6 0x23be1e184028f9b1f344774781878a1e02774c41508413b9e2a284869dcb0d245904ee3839e07aa3c0c7730f013b6e3bb8eda9dbb10542de844b08413b6e36c85509c170c742df803703d9361e2de844f0c3535de1c28d75904623cc4264c5f8e361e4a3fdc1750af606e23e3c567084e121a1adc3e506b51f0e38b87050b691ef61e285570ade1eee2c08405114e22a443447958eea15a438687968d1b139c0ce45858ad61e5212ac00f0f7a1eea056c5d304aa18fa03cc5bf03d5002620986cd05ed001e003868d01f601dc03c805700b2015402980ad1dd63d3484781d90c0641cc02882311eb2094c7a48f510ebe002424d8f5c89e31f1c3fd40099eb217942df8f5101e60024000906f0c363d5445c88bd0f7a1f0c40d885103da07ac1c38311063a0c7c13d828107fa3cac7af8f5b05ea13d42ed86c50cea1ca439387330edd02b6003805700b2015477280ad000e015c02a849309223bc2056c00700ae015402980ad00a2161424984f08b0b014c0ec8603015a08c41298051000e1a3403b807901e6015c02a80090002124c7768ee31dce17942df861b117222f43de87c3103621440f5838704f60a041fe82f50d8e3bba056c00700ae015402982bd015a1d2c2c2822309e229fe36587b988c6190a2c2c60303b208cc12c84f19dda1d7c77340ad857a13c4111800700aa015c6ba8d77056e0aec30181d900ee01e407980af00ea014c24780ad037206442c287b9004a3bb402681530d96118c7748b310c7e138c2e78ef28f73001c02a8057057a35d415d81b9015e0adc0568d7703b201dc03c80f300a61614012804d20de3ba22c2c3090266161484c44f18c060764003807700f202bc02b805500a629fc119825920de3bb2198c4ed09e2154215cc57f039502ae2fb823280a307642fb82590461002e397858f0c35001e028868d01f601dc03c805900aa014c0058007000206243dc8f011e663e44055874b0eae1d7c3ae8fa51f3a3e9c7d185150bfe1b242e784450c7a117c12f8f991ed2139483640ab83623e440c48f331c1a382c07980af00a6317c24d80ab1f3a17d4222845f1f323b6c2728f690fea075c12f85d3062208141008013002a0a34148829501e2061c32982c10b6a0c2c1dd40ab89363e847068e0b00a63c1484d8f691f32075c02785df015603c485282c105720cc409a8f3d077502ae24d8fa121363e647828f690bbe013c0eb8499003e02ac76e8d87086e10cc770c56709153b762ef804f03ae38347058295040e0c443fa84e109ce11fc7d190490aa1361e7d08e0d1f3e194c78743318bbe013c0eb8e0d1c16014c16082b901ce0b248528207026a0c441dd87f50662139c7d14c5f83623e440c48f331c1a382c07980530a06144c286817b20ae3e6421a8b210aa2425c62f84e71f46176c21980130ac603c416881ca8f73014402c805500a6124c77e87b90eae1d7c7858f030a2a3b7a3dcc05100aa01642498efd03123b74346807700f2014c3dc84911e0e3b7c7818d871e0a426c77a8eff03ae117402785df088a2cdc83a82050bfe1c543b64edf88c6362e2fa84449b0f015402c84911e0e123c77e8d7d1afe01d4781826521363bfc02785df20ea11cc27085510fea13b41908f088f73014402a80590926062476e80790a06144c82b87b91dfd2dfe181836286b70f1420243318bb6013c1488331040d01466c3835506b60d7c028860303b21a3407d807700f2015403a8053001200040c4817b02e6111476f8f111e463b843ab8b7f046209641298f1f1e3a3be25bfc05506be3c8c788875703123b846c58d890c06014c0bd844506aa076415f822321323c845bf845f1e323b6c2728ef90fea174c148831104012dfe02a80751e3e11bc5bf8ef90bbe013c79ec29104053b7e30181d901e6014c0048001057a126c11880f104b2094c0cb80ab08de3bdc76f8fef1efe3cfc7de8fe31e3b179c8534edf9dee03cc00480011dbe1a8478e8f6f1f7216fc2f2861d11721ef440d80b703d53c7677b800900023c7479d8f7b063a0e1442787bd103602dc0f44f1d8d423bdc2f2861d117a1f0c42883850bca3bdc350861d11721ef440d800900023c742df8f0503d60a0479e86c51e853c7677b8f2d1bde0c847c085db1f0a1b143298f7d1e1f16d43688f0e9def3bdc7dc87531f813bde3af87571fcd3b7e00480011dee3dbc7128fb90b7e0eec2f2861b081a22e417a87bd04f63b7a77bcef71b5e37bc7828e529def002400083bb081a0bd413d82990ca63bdc79d8f7b1fc20c742e2838503da3c6e84a884e9def179477b85b50da23c3c79e8f051ef93c3e2f2800b0012192435185b90b3e403430e4ef7801200042db85db0c3622e445e87bd0f86206c42881eb070a3cb41908f809b0f014430181d901f601dc03c805500a641cc11982bd057e09641298f111e423c7c77c8b7f83123c1477047f5800e00043fa838480a3180c0ec807700f20154029849300a22dfc839823104b2094c6c34edf903607aa6c3c053031205ec222849108ba3c747878f1b1dee3c1476f4b7f80a203cc02a805316fe0d54249860302f605cc22284b708ba361c6c29099081a072a5bfc60300a6076411982c900a203cc3468079015e015403a908b016e2dfa028c60300a6014425784449db7172c005800109ca0c74211907107090146057805300a2)) (q (ReplayFast.packedGroup 6 0x4436043825922123ddc862c415218a1f6a882c2bd00a143ce2d68024a1e30164043508d80ae021a3a3d08d1ed21d1c2f98def1bda00bc8428f7708be11142858511090215423a3cf6f00b2021c3ed87df11ea2284438882b10a643cc878805903a217cc10f83850b2e17b41888f7f0e8e1ae47bb90e18ba2438286ec50b0aa1435e2bc8550a11b17cc6f78ded03b20964118823322120d5c1af8f771e9210540178057010e1f6c47a88710e8e42e42118f8109c2173c36b871f07b64262093c8f510e242e2044cf7b024e42340448f6f047e44347b4508d8112440486b80898b26163488e8f83011244147be90dd211a17dc2db82590c7e117c88fcf851eee1da42e38f80a23b435486e5105a1ba170487b50dd8b26163486e8f83220a02267b4805901121f7c450882b222943762c68593220a3da402c80890fb61f7c47a88a110e220ac10f834321ba3dbc28a8f031e9144162fa91050b6e446e12c86c30c7944661ab835d0775445e18883fd070144162c9858d1efa170c7bb9109220a3e0c88b805904b23da288bc0890fbe228441582591ed2445610f83491edd44162fa845f088a442428a8f4900ae09647b48f031edd049e7bd9105024d444e22f863ea223217c47648af91ea22bc2cf510f83b208ca882d101220a44362fa81d9046e08c415e8ef900aa443c7bb845f0ba24432887c02f01061f6c47a8871217243da886c5f521f618fa885c5f5046e37bc7b7823f1ed20764119823121a61ce439982b7088a18b432985b4a20b17d411b91091eee00bc86b8f6900b243ec31e85cf220a3e0286bc5f521ad44262fa845f220f174432050d783b208dc11882bd1df2015486b85d10b9e3ddc7c0802f220b42e4881cef50105435e86b8f84a2033da411f8f6ea1ff000c06c50fd8ba23dda87dc6c91f0943e6022811901520a3c06450b7800a05a2843c5f51dda117c7bb8415005e42da776c4451dda421a87bcf8121eb1da47c24eed89c23bb2872c1d100b23c762f78f1c81170224000808aa1c3117c31d50db882a00bc211508d8d7e3e12093cf7b211a3da47b780590bea02243ed87df11ea2284438882b024e436c1a383491e923e0c28a90e0a1b7074410f89a18bde43547c14127a1b6016404487db11ea21c43ef88a1105643cc42981271e9226841a48f830a2a43724d0c05903a2087c4d0838518ca17bc188845f1f061d1c7bb412780b202243ed88f510e21f7c450882b21e61f6447987fd10a61f8442f8895068e049a86dc05901121f6c47a88710fbe228441590f310a607442fa834321ca087c1c28f490b2e17bc1888f8321c643a43a390daa1e701643a587570eba3e147c18f810dae173c87690f186860d1c86e90ef8a2a3d22876c1d10bea087c2f68f7f0d6e18ec21a873ea11b42347b74eed89c6139c7bb8eed1e5943064038812a11b430484650eb84ee0eea86ec5f5088a1d1422f86d71eee437c7c050c18bea43748728f4921823ddc22f90e8a18300bc860808b1deb3bd443850e982f61112873c31102b143961a1805701121f6c3f087df0fb223d442f88a111e621c444a88530ffa049e1c28311024d1cb67c287691f021b4c39650e38bea1ce4870c765088a3e0422f8f7721bf00bc85c412780ae01d40938f7721831054860412782b617d422f84450a0606442978169009a138409381588e8f00bc21190b909c23e042e78746a1bb1d2c3ae8f851f02173c86b50db88be3dda86cc5cf0e49435e2fb82590d9218f2781c1d1068e3c0c04450d58ece3e12869c2bf00a143460268190a19f0c441c250cd84963dba845d08b1059432e1a3875b064241266bb9048a19317a41a3875f20923bcc85f50c7852e0a3c1dd50c591ea21c421050c38b5e1a7a860c02f084142fe2dc861aa17b00ac0c48f2ca1771a0c2d7871ea17310542e390b789c6108a85ac57703953bc62308ef0a167134c28b50b18dae176c2da50ab831e3cb2853c4e50845426e02b8169000a021a84bc02f010d423e1a79048a117217c4608616a10b00b40148ecaa0e322fc043906f91421f7a1b4c5ff00ce11121b3c367074e0da2836c4d309f9382e0e78e0aa0cb1c7c1838722a09307447e0500d83a20d24120821f1de618727f7c8270fd7239c3f54fe783a208fc10e8fe39e02021a7f0c5b30b560af403582309f8317a402f821e9f7b07440948347043e05a47dcc829068323443ff415783ee055c19ec341073e0cf27d2c07320c93e8e0ba857b0a2d3e863948c27079e2daa394c3c5077e0f045bc41ff83ae011c0ff47238e521694391483b91b220ea7cfc7631f093e7613482b29f33177c1034f9189de15427afc0a701913d7636b87209eb70fd41b04f558b6600927a8c5a10b461a7a7a6c85f11813cfe2eb904483d7073c019828103d53cf605380f09e671dd43d747478dae1c923a1c7430b561d1a795c1d91e47180411a485d873621b442e484b91e2212a790c4d50dc5237647a88dc9e3f076c13880249e3b0d2410f4f19803a16d2788c2c30d3d3c3e3ac875f1fa13c2e162810d05ed3c2640e88df91a2237a783c30307753c160ec85fd0b693c0e10f8f01a0361f6277fc3a30aa1206e40d8ef591ea1f6a779d01b116d221645088849b7738c418e8dba911323c44444ef1808610ca777c5b50eee1b742a84eed809a10ca775c1cf20ba07ba200c3e50801) (q (ReplayFast.packedGroup 6 0x18fa836c3210ea235da82fd0d51ef535de11f83491aee3c7265ec0d9134323cc3f4499d9f7a42aa42ac90510aa0e6a03bcf7b00ee01cc7b4806d1df2019c74c80711e92014c00880191ede26744d08cbca0af18bc2da4cbd8e960d1c11f81d11e06087c07980f5104620a476588f311a21f6442687ff010e0e1c84d8005005e0ff428381651eee3e0c0d184810ece08cc0e5499d9ed23dbc11f8f49068e26742f785ed1f063dfc35c8a3b1eee00bc04387db0fbe23d44508871105642e47c08f850b9e1b5c8764a3b8bea43824cec23f068e07442fa8f03043e03cc07a88231d9623cc3ec8087005e3ddc2e8910908be18ec16f80c891d704a4471c4e500720522396c4e70a5d0aee1ec833e846715dc2c540ab8dae1cfa044c3db066d01de7bd80771d3208cc0c685f508ce11142818f4904c63dbc079809f0156010c01f8f771e5a105404490570e9619042e782ba811302243a5872c8b273ddc79684e51ede3e0419e84fd20bd02ae1a183470155022639680890b6e170c2c98f7c85773cb47b78f81067a1d7415d423380ee3a647bd85f508ce111465e85151f0623ac7b782330e9615e4281818b02f605bc7968eed1ed221dc2f78a3b1336267447180931eee00942e880dd0c7e1ae424e4eed83b23e9265ec8eb046617d4233818f088a3dbc65e8f6906aa21dc08f8a3a997b111479685791bda07641188fa507ea1ce41b28517075e0c242698cbd013e294c02184e51eed32f60498113021641fa475cf6f046617d4233844504b63da443b818d04b60d5404c8a3a8a033c74369872f222220b21aac73906cd08ce7b785f508ce111411985151f061d5c13191090c823ddc2e78f8109c632f40c5906c84673dbc7a4846704663da41a3826306a908ce7b785f508ce111412d82330c823ddc2e78f810eba138c65e818f20d902ae7b481d9015513f627e85410a01238e27280390a5e223c44988f5114221c447584230b1e1cba446d0ab0e5b04a427281690a5e200c42f88948b271d5c7c28f830d7e17cc31e43559ede047c04f8a0314aa28ec01f837d06fe28b4522830307a60cda15dc321186108ce2fb825b08da441a044c03909ca04a4211816910de01ee47987fc80ef3dec04490ef00f6164c2c680f31ede01dc765800701ea448477c8f69047e3f9c04382a10fbe228441590fd043e3d241a188770362420c07840779ede1cb43a585f500f603cc6f78ded046608dc03b823f1ed20764874910521a601447d282bb06aa421c7a4435586863e0c2c7858d02b6141c1b2872f06060c2447188ed11e6217c44688030a5e05a427081291e5a01140ac42338e5a43bc2fa807b0b2616341198f6900b2021c3ef88a110563c7410f8f8310ee1d942228f8108be171c7bb42338e5a43bc03d85b70b1e16340ec8eed1e9208cc043805522163be2119d1011f0607643a585f50b1e16340798def1bda1f843ef885f114223b4429825900a208cc15d834306aa431c39783870a060ff4222863305f1442e6f78ded014e1264891911ea20307642fa851506be44042224eed8e9643bc02b80870fc2217c4768eed1f060d2c871c5070e5d3bb63f0885f112a1f6c47a887103b21d2c2fa87651f02438c77691018c723e92396c07b220208fc3965101a21a01ec8808f4922163e0c87780870fbe22844158f1d0e59442e87785f50b26163428a844508be3ddc2e38f810dae1d141a1835f1ed20164893510180f643bc02b80870fbe228441590fd0e5b3da42fa85b704b2446c884872ca1fb164c2c690f7868e087a396c72d1ef91d1e150868e8e5b170c7bb407b8e5a08dc3a380f31bde37b47b7823f1ed207642fb912100a2434c88282331d960aec03d908786aa4264863840d05f218cc2228513093901ee3968f6f047e3da48698f7f01e61d1c8908ecb046e01ec8748f830bd617dc0ec823306861d2c7a4850721ee1b4c39788e511c623d44798871111a421a874c051056e0aec2fb823703b208cc6f78ded06ae446488590c7081a1b0c17c472da21a3dbc8778747010e1f7c450882b21fa3e0c78e8f6922421cb47654f1d83a23c72396c74721de021c87e8f830fbe228442987e110be23b42fa91010e9603cc6f78ded03b208cc028834307ea0e1c1fe872d1e920d5486382f90c6643a2396c74b0a0e1cb287ec7e110be22543ed88f510e243bc3a587651f02421e84390b921f944063a3874b0c5e18e431282591ed2074402c844510ee43bc04387db0fc21f7c47a885f114221c444a882b043e17bc7c18765210e3e02877d125210921de1a4834721de3e0a3a3c74710ee3b2c8909100a22b192432f48778e8e21dc88050d9825205a243bc74700f608dc0798def1bda07642fb823104660fd486982b71efe44247bb911d10ee0d5488a83ba90ef3e0c2f58f491f06141c1a18f6f06ca1d5c181830b225221dc43888a111ea23ac447872f0a5e1b4c86c5129882a42e421190d99f02138486c511d8bee076411b8231056e08cc6f78ded2232445614b840d21f60be23a3c747221b016402a911d1ed11d1e3a38f83221a3da48949085222944a68868f690e8e3e0c89291159fc617bc0e89114a24f3f8c10f510da2423b2c88691258bea37bc6f68027005e00ac7bb8f2d0ba2117c2198481088a13bc86b51238ba2012422f84330902009426b8550a24303d488ed1051df1) (ReplayFast.packedGroup 6 0x3bce281850706d23e0a207c00500ce0764301825704620afc15e840f111b1114438c5790939103e03b81d9000a095c7d283431e923dbc3af809b08c23ddc44680770b7a0764301800500ce095c11882bf1efe179415b8fa50ebe37bc6f69119081e185443888b8881f01dc35086a31efa3e1414c840f05f122367c18507111921c647a88711d3242aa765c0a101b13a6601c800a9293179c328908e91370bdc81482f891230fd4815480d901a0e6c42dc8a910b521de0d880f090a3217c4164823848243da210c0350841200e2fc873e8ffb3bcc30c47f58072361c825800a8fbf0904865474584821d5478e86519de6186a1afc1d906be4202002c0771d324334002435d8af2145a1abc0d901423b2a11ac2a101b1001674c807708b600120b3c10f01e1002e20a85bd214d00161ab85031d3201dc7b7875f000a014c02c805700aa3da47a48ef903b2180c28a82bd1f0608d41a181850016217c3f0808b01e6001c79e8eca800b1fd40c48f6f00ee1d7c1ab8e990c0a3d241ae8f83000a10f40398f6904ca21dc59b8739164100161ab80771ede1d7c74c8f4906ba3e0c40185ff0a1614443fa8def1bda00140b3858d0bca17a430f8f7f1ed21a8415f82350e721a7c32891190aa23e14206878d0f59059e03b874522023dda002c0771d323d241ae8f830bfe1d7c1ab8503116e22f445f88f311a222843fe882311221f7c87b8531010e022c84d8f690afe001407983431dda08d40b382d10346072a401cf6f00ee18140ec8f6904ca21dc4a48739126d1fd67b78e9900ee1d7c1ab85031e5a43743f087df10be228444a88c110561cb42988f810afe064428a80711f06179c78e800b217e18747b483431efa1a840ec8eed0c0608d41688f850f121ec224cd03507fd0d5e1ab818909311d1601790711b0d126674c84991ed2016403b85e91ede1d7c79690dd0fbe22844158f1d1f0617fc3a2449986ae01c474c8f6f00ee1d7c3028def1bda0764301844508de200c7c185e71136015477c84990fea3cb4097804d1f22009484280a7117e3b2c45080070fbe022a3fac3570c0601c40ec8e991136015477c82bd046a0d0c24c807710063e0c2f38605088a11bc7b7875f1bde37b43fa9085117a22fc46888a110a21f7c1c2808b0642001c7c08ecb09023e7a842c0771bde37b430d90bf0b763df47c0847f1f3d1fd66f78ded09c21fd419083311f01226e1ab8e99113601dc401860506ae01c4301844508de3dbc3af87e110be01dc7c185e71182186c2dd8f810c3a1a8485f8f7d1bde37b47c284130f12109c3d885770b0e3e7e76d85511e4704dc26f480380ee0d5c3018e991ede1d7c86790f5057a3dfc77c85e500aa1d1444d43579d323dbc03b875f0c0a3d2402b835d1f060d5c7b482650bd23c0c1a390f7219203cc41688231efa217c47988c10fb2213430e8087070e1a8484283fd0fd30a6c17c435d8a0e200a1abc0770c0a01cc301844508de076474c8f4900ae3dbc3af8def1bda3e7c86e808701163cb484280f321f21fa4880858d0bca187c7bf86a1057e3c8c1ae83572232431c20682f48fd322f44688851116e23cc3f48e991ede3e7c04580f31e92015c04390850006009c86e8f2d00ee18140398603088a11bc0ec875f1bde37b48858427220a3bb479182a1057a0b4477c80db034642d424e510b80e6076415f84971e463e44882c34306ba0d5c1c290c70622032400f815891db04cc2a847458fbe228442987e110be230403b861b217e16dc2dd8f7d1f021b5c7c287630f121d1447687209f3f1f7c45088530fc2217c46080770c0a01cc301844508de07647b7875f1bde37b40c8804d220216342f2861f1efe1a8415f84971e460d0c1c2838706220ff47cf8f91220a1dc40ac81330aa2158c883c56b0f614416861873e9f2313cc7c84f9f8dae13d42ed8f9f0e49440603b861b217e16dc2dd8f7d1f021b5c27a90b10cd23e7c38f48038eaa0d2c401800b8bce002a87fc1d105560872211c415084543ee0e8821ea1ef07442f490f6a1eb0afc86750ef81ea0212867c06f03b20d7c79148ed8686433a005c8c111da002a401c85f0fc2200c84d50dd8056021a85ec0e70049226e85e8086911714f444588f111353d363f08f4d0c3143567a687e0a10f3bd4043505f8a2243727bdc4990aa1239603885150889164e87f808080ef3dec2fa8077088e3dbc8438f6921aa019c222850310ee164c3a590ef0b6e17442e7862f1eee3e0420a84e320be3e0c36990f50bde1cbc47288f510e2109287ac027006a027c08a8ecaa1df3dec2fa8077088e43547c282630d9218fa7dec05f1f7943a62b384faa0bf417c2c950e184c641fa2c9cf6f21d23e043ae8f7b21aa43842e88592a1c33dec2fa8077088e438486a50e99ef617d403b844721aa173c870c2630c8143568438f691ede01dc2238f7b1d32016411f90e9002201c47a4834721aa3e0c2f7850708a214047de8f771f023cb42e884f5086543567bd90d521c143a674c90871ed23dbc7bd85f500ee111c6f78ded088a140c43b857921d23e042808f830a2a142c2288f770ba20644876c04d086613cc2a850e99ef643d4870ce991ef601dc2288f7721f628ea280c23f00b217bc3a88500a10f3dec03990d31ef617d403b844700e611142bc849d1ef6420e03991048b27063c2c9507f8d72)))) (q (q (ReplayFast.packedGroup 6 0x3eac1ab8f451f32062c7fe8f65063e017c0f6901d10450d5e89b8fcb04c63fd412e8f8906ae37bc84a88b9224e115489dc4931fd544e63fc881ca26f0434031818f1e8a44dc7fa846d1fb600e489c80411f12172c7e5831d03da20743fc88eb225d44e60868063013e111c892446d808611b404f51379f960d5c0c78f450ebe1fb47ed8063021a010c89ac461013d44960868063224a3fd4131912988ce027a892d12506af178c2f483571f5544967858ed522523fac89290392096449a894c10d00c6119404f825704ba3e247d58fcb22523d146f7881f212621b2894c18b1eca017c1a390709e1700f42498feb225244dc785825704ba3eac7c485e922723f6c2259134a27311542df85e91f96186445c88bd212a20846f78f4508c23e647fe8f0f03160c7c1c283471ec93c2e01e810d00c6027c78584611fb53c2e89c8f8900c600f4086809f088e44dc2498feb22523c2c89a8fab0bc60d5a89cc063007a043404f8447226e124c7f582930406168421483571fb63c2c7d55137814e00f408691371f120a4c0645137848e3f2a89ac03b0b7e44ce30c91319172419c774512f831a3d92896c75f1f9544ae1208fcaa2531a9c24d8ffaa24f09747e58f890ebe16fc30d4f0b8bd2449c7858f68a24f22e445b9067203621b47a2818b1f9642ac7b251259daa3ddc785c6a10d4e3fec80084131e154486020803f007a3e247a28ed5207221e43e5911f9bde3f2a88ec5e90486087288dc05904864372532ca6514da146452f5119804a05f40784f779eee40e2888c4dd0dbe04ea0b2c12902c9443637f85b4a217104c0e5510590760e6a880c303066d43f63008230a1f30c2c70550f784ee16d287ac54709394386825861ca19f15f40dc50cd8ebe1852865c5f10b9a1acc31e50c98b9a18f230fc61f0951107e01c84e5083d42ee4039004a16b424429850ab80be208a44ac85910090d3e1a78507112925262de894890071b7440150a782be1eda842c6d70ec6200a840c5b90d521862829d053083941ce2b18484a0e316f43af821ea0db053c09d50478b761d6c30d5039806a3b72816c5c7084540ae2be83f703713f067e080d89edf13947b750218d6e18ea806c5f30eca02aa7f3c30902753f063f587be9f73095c03289048c3f220c439461d8c3e163430e4f2d80ca3cb22c8c1d1068e208c120821f104a164412a4fa58bae122a7ccc4f5203d3e16662816318c9239e3aa88e69f07019c6c54f81831e13ea7bfc341001d0dae1fa836a9eef412c7b44f6f9ed216f401c88b920ce108a7b4c5bd0c313d262fd84449e071dc436b876e9d330b6431f4d778556317e06c8fef0439241615f88fb8bfa08c247ac7f9001d23ce301844491e3034c12a48e98ab21a32473c5e92019236602c8fe691af08fc7814409879a1022210c41508411d162f4874491a301646bb48b58be24382280c3490a0122ce02c906c9163017c87e48a98b9a446a453c6bb1e2101e60e7807891431dd462f4009824a002244fc56711ad1e1e3b9878683df073c0f741e9839e07a20f6c1cf03d9107620a841c883f105420f4425882a1092110c1d1044108660e88218843b074410e421b83a2086a44ec773205922663b990468f071dcc3c147858ee61e12436c44f1d31205e4368816901f21b440748579152215a030c8a900c1217e45488a68f83217c3e047c990be1f223f0c85f0fc11f1645087c491272284449482f91b220ba3f8c8d90fe1211e4788846906b23ec41a47d791f61f5a42cc90510b121264828848912f2344474447191ce11c2136c8e704d9220e47388828fcb23d43f2483391e620ca3dbc8f30f6d167e45a859e90fb22cc2cf487b9162167a29ec89f0a79216644b853c90af227429e4835913214f2238c87d08e120ce43d8470873721641cd47d790ae0e6a136c83304d91f0641a826c80c31f5c030400f8f82003a3dfc7bf001d1ede3db800e8f8b1f1400747c98f92003a790c7890baa42ea77cc5af0d053bce0eb8f989c171ddc79041eb8b8a07aa3fdc1930ff516163ba85849bdf091c70540ad8bee02b209dc19502751b8e3bb86e284630764118422f83b208ba103c1d7040d08160eb82048403075c100420383ae080a116c1d90459194e3bc86528f271dd43c947918eea1e423c7c7750f1d0c3e0ee830e8373064c0dc47978eea1e5a6f6c3d120410d7e037835e91cb17fc472485380e641ca416c56b207120062f487ec8fff0ebc1d483628feb05ac01247ed889e1fd203bc7b30e1a1ec2002c005031a01da10fc5e903a2194410f432d865a0eea03bc005105a3d2403b805b1df2103e301835780ca076412b82bd046101de00290ab1bde00146f6840f088e20b43018065088a15e403b844f1eee3df47c08f691df23bcc0218f6f0ebe140c7a490d906421ffc40088d111421fb44298357046e0e127bec5db06623bc21abc603000a01940ec8231013e0a84079811306ad3da603b882d000a01942078447089e3ddc021810b1e5b095c04f4ef3905a00141a182571dd9267685c90530a652306351861490b714f41cd885b1139225602f81d121b23ee47e0400b889e002a416c0051e923da402f80770bd23dbc2078241088e26747798004881f3d2400280771ede1d7c2078f6903a217a412083471f8220b442f88951182361c30d8f770b6e118477884e10a5e) (ReplayFast.packedGroup 6 0x21dc7ed91658ba217d4234487782d23afc2c98ed5005244e48a9908710ee3e242e5859308423b5265ec8771f1232f48aec44702d23afc2c98ed5005244e48a980fb010a1f6c833915108be3f6a8a8c5cb1dd121de2fa85d310ee3fac365863f10ee32f62318fea90ef21dc2c9849f091121de65e88770ba6164c76a915302d23afc2fa84691fd603ec22f863f05ca280a234c6cb08d218fa74cc155067532f62e9916494ff17d431f48778ba605a475f85931daa00a4101801110ee3eac8b28cbc91b30c0c1b248778ba6080c0278ffb0bda3f6c2c98ed52272454c43b87d92036087415082ab1e4e1224365811182220bca43bc1691d7e00a40438081089a03d48b08fea8b2705a475f8e990b26009c01691511f11164e2c98e990d9644e48a98ffb02d23afc53f8fab0bda23643ec8087088e17d4249863f1e4e174c1558f8910ee087246ccffb0bda164c89c91532036236253fcfcb0b263a64365913922a605a475f85f722ba021c3ee882108c629fc77680ad0c7e1d2c1a18f890b9e0e1418f8ffca2bb17dc2238643015a18fc3a58f890b6e173c7768ffd06860c7c0f68f1b9e360e1289cc1691d7e016402a8fab21063c9a891d16508a245727bfd13902913a667fd82591f5617b40b48ebf00b2097c7c4859322a621dc46cc21d0556458243bc1691d7e00b4415906f010e11447bf459382d23afc7f584571ff6164c12c8fab0bda05a475f805904be3e240168fcb1fd6454c8ac8f270212029c46c80870fb2406c8a58f6500d221da46cc16922e23afa2c9cfeb22a605a475f85931f5617dc8418f2700aa03e48b6808b0fb61f6483389a100e6014415080d900063a647fe90b91fb6174422f88d89d3345542e7863d0ed2400246cce991405164e8a98ffb02d23afc02c85ed11b23c9c07c82ab043a209c41587eb20de164a46ccffb0bda05a475f80591f96454c08480a722da448c036845f1fb600bc04388d90fb20a8480d80f1229606c47b251239f9624ec8b781b1014e05a475f8e771ce601b46c5857922463f6c01780f122e30a8446c516f84123f2c7b28367068e2c828b6c16908ae3afa8b3c1691d7e009c01682031f1145762e88fdaa2b317b402c80f922af0aac0428f010439454e0b48ebf22a645747fa915722ce3b540239158a2d7047436582f8a2d33f6c0b484511d7d459e8ae8ff5004e004465e915b9f5605a48ad8ebea2c3124c793515f81420aac06c4cbd82d23afc84180511e4e0a8402a80a101ea020c65e87d8a2bb05a48af8ebea2a705a475f91531daa45748b09157a2ae3e242e9823722cb111c0b48ebf08ae3fac2fa861ea2af05a48ab8ebea2bb05a475f802922ba3c9c02a80f501061f6c3ec87e5134245840b48ebf01ea028402a91651f1208ec7d58073046a01428b2c1691d7e00a411b85d3040609ec05d515d82d23afc8b2915d1fe94596036823702d23afc1218fab057a458e3018230a2c33fd48afc24b1f9545768418fab22b708fc7e5515382d23afc8a991599f12455e1228fcaa2ab1b2480051539f9608dc0b48ebf04963fd48a8c2932279453e3db87e30175453601c831d03d9452e02f834721f545262ee8204a28f0c0c1fa8364a28b14fc28b5143818a12228a0c155203144fe0b7813aa27b174c101512ba12a22e430c512989a6435a893c03b0b96449418e88790f9607b2892c4e50845447e18e8def20433c6c1c44f7f88ee3f6a475c5f1204111b62e58ee320ba108a1abc5df040905a61ab8f27031e3d142368fab00ca095c0b484471efe048c235809f1fb6010401e8f891daa073c0508eed11e605ec7b28fcb00b60c744754f7f9fd644940b4461f8d9618fa235c04308d6027a30ac5df040505a62368fab1f723fec12b8065031e3d140b48ed5007a045404f846108ce11947ed8ff51fd6179435385bd10da419c45c912d0c2905a62368fab04ae3bb41a18065031e3d141ab8f27014200c430f812308ca23cc04f8503008601040bd8fdb1f123d9420a81cf00b604a47bf81688c3f11b47d58fb91ff6063c7a283571e4e3fac07b911f08c2119c7ed8ff510da1a9c30f511f80ca21c4479446d823e11b22c8c293040511b60c685911fea449c894818f1e8a019c2fa846708da111404f8fdb0af2010427285171f12134c59882391f95164689585e9224e44a41ab8f2700ba063c7a2911f1f1201047e5875f0fda3f6c2ef820305263b540508031031a3d940948590a23f16fc88f85e9212a22e489bd12d0c35449e894818f1e8a08dc131825d1fea3f2c7c485e91bde4284893512f83da3e22894d1251fd6048c22383571e4e01740c78f4522523fd42f4844f1fb6019c021809f046e09747e58f891bde206480d821d055612447fd5129a24a3fac091844706ae3c9c02e81d1031e3d1413186cb22523f6c03385f5013e18fc020803d0b9e3e2476a8ffd0646028489788eb8072105409488f511d544a68928feb04c6048c033846ca24b111c1ab849f08aa11247fa8fdb00ce362c2e888b510e1448620990009e171aec800482380ce44a21abcfcb06ae208c7fa8241081e3eaa411c46706ae08dc0868063013e01047c48fcb048e08e47fa90831f550d5e89b82631fea0d5c7ed8823089644ea411c3571fb644dc1318ff5224a448489d435788c2010c89b825d1f12098c7fa8f0b1daa00cc2df8fcb04ae)) (q (ReplayFast.packedGroup 6 0x1f6480d805503d343ec7e5827f1f5605941a381891ec906660b285d1009a117c21984f3000602bc248848a82cb09fc7d581691d7e3c9c02a80031cee39cc7a2802b1f9608fc0f480f301021f6c3ec87dd02ca419c4d088211eca06642c685e30bd23fd403883891fb6174422f8f49092e14342a884811daa028435c80d9147618fc10a874b04be0e1418e8f88871300ac228912483333c9c0b48ebf00aa09fc7d58f4500563f2c11f81e901e602043ed906703323f6c0928feb089a107a1a2c047040506667a2827f1f5605a475f802b1e4e3f2c11f81e900aa03cc04081991fea0d147c487db212a000c35c82a91ffa17c47fd43458ba2000c35c85f104be444a0ccc27f1f563f2c0b48ebf1e4e01547a2802b047e07a407980810fba20843ed90951bde3e244788fdb009e177c0928feb03321d7c1c48311225a081a0ccc1e902323c9c7a28fcb04fe3eac0b48ebf047e07a402a802b01e602043ec901b21f60d1410e82a7054639d476a819910aa4462478c1e911e204947f548f19f9605a475f8f45005609fc7d5823f1e4e01540f480f301021f6c833903902323b520b2c7d900f6406c3ed81d122960d1c0948597043223c40b241e9a2423d140b48ebf1f9609fc7d5823f00563c9c02a90d30b1a40047f580f901021f6c3ec9095203608741508f0b05ea09ec89681e91f113c2e7858002a25b05a475f8f45005609fc7d58fcb047e3c9c02a80f901021f6c3f2827b05263b5405080baa233218420241e9863a07a2869d0d321df40047f550d39e8a05a475f8fcb04fe3eac11f802b1e4e015400180f9010241bc45f90d30d421ae47fa85e908b21862869c1691d7e115c7e5827f1f5605a475f823f1e8a00ac793805501f202043ec901b0fb642548698ff521de0a8410c80030be2419c8928fdb0ba2117c31f8a4504be0db489750ef85ee0bd412f827b1dc63e22869c1691d7e3d14015827f1f563f2c11f8f2700aa03e4040906f117e1f6480d87db212a17a46f78459223a43ec7c4861b05420bdc17a837106ea07c451550018922000a7bfc5df1efd1b6e36d830e9ff7117c15290009fdf20841c24f4d8096177419a82049aef05a40458ebe90ef218c201427f90ee000c15f85fd046e09fa43bc00310ee3fd403990d290ef000c79381691d7e21dc6bb81691d7e01548768ed51e9a3e2401680869e9b05a475f82530526011c10185df212e3f6a43bc003057e17f443b8f8904a609fa6bbc45909223faa43bc0031e16000c15f81691d7e17f42df802d0fb642540f683111f960aa47fe8def1e8a01cc34f85a30b5e000c24b84910c0a05a473b8e7310ee3d242378f910e4e15ac2a8813309bd21de00184911fd61f6c83384351dba164c7ed427f80e608c2001c0031e4e43bc7e5400384fe3fd47fd915310ee35dc7c485bf0bca000c7f78618800721dc0018ed522a605a475f88bf20de001c0b48ebf22a6000c76a8877117e41bc8768f271ff609fc7fa8d771f1216fc7a6913aa1df09fc7fa8d771f1216fc43b80031daa3fec2f2915302d23afc876906f117e1d7c30d4111857a0442876c02900aa43ba7f7c6a7227535de7f7906f117e21dc13f8ff522a63fec7e5875f0c3a1a9c6bb8feaa143043c20982f69fdf21dc0018ed522a605a475f8fef000f001c0454fef90ee05a475f80031daa00a48a980869aef3fbc7ed845d1aed3fbe83788bf1ff609fc7fa85e522a644b46c34d7784fe3fd47fd906f117e21dc2f291530bbe013c2398433226e09fc7fa8e771ce616ec7fe84ed1aed3dfe02784329e9b00a42f280fb0d4e3d340424d77891e154243bc1691d7e09fc22d8ff4800709fc7fa81691d7e116c001485d9efe07b2001cfcb02d23afc00180551e4e029c02c8fab03b2015c7b2805304fe3fd442e8f890b7e3fec2f2915302120af44299119092601240228feb1fb63d143538f6921424532001c27f1fea21747c485bf00063fec2f2915302d23afc043906f117e44da42ec00322a605a475f885d1e4e0154043885d10ee3c9a42ec107008e217243bc1691d7e0154023827f1fea3fec3ec906f203622fc43b8fab197b0aac88e400384fe3fd47fd81691d7e39dc7398001004e000c016802f00563e247ed8f450bbe11dc7f58cbd1aee43b4793829322ce094c7d582ab01b23fbc88e50ed814e01b4852813309023dea6bbc1691d7e03e442e8f26997b05a475f802f1fb611dc7f5827f1fea009c0b48ebf005a3e240178fdb00563d1465e8ffd0b7603cc7fd85e522a61a9c30c88bf20de022a65ec5df066a031410348779ff609fc7fa85e522a60a4c12982030b6e17747e5861b0eb63ff242ec2931ebd164e0268f988a27041c7af42a9863e45ba152c5cf0ed218ea13fd1531ff605a475f91390b263b5443b82591f5617b413f82a51e4e028407a8d76854b05a475f849308ae3faa13fcffb10ee09647d581691d7e164c76a913922a609fc7f591610bda00a407a915684ff3fec43b82591f5617b47e5825f1f1205a475f85931daa00a489c91531cee39cc73a80fb22ba456404288d71e4e1f6c3ec8f6500da419c84a901b1b16454410e90fb0a2614347ed82a505520d142a885d10aa643b47a2831d03d207b413f85c910ba240c3c3856b021e295a43bc59310ee32f424485d10bea455431f516f8b9207b2891c31d163121de0b48ebf2246) (q (ReplayFast.packedGroup 6 0x3954021804d1a7e36d4124842f0926364422d805501ea028401981cf21da244452987db0282095208dc1091caa046c1c48e5f0212395423b8e4309d2009c01e8047008a34fc6fa8db50492002c0848e5508ee390c43c87cb0b2e38aa274c3891cbe042472a84911cd6179423b8e430b7a06540cb80c9236a0094249827b1c26075c6c88df500ba0aac01d823d128911a608481251ca90e260848e5508d20e2469f8263022d0e26234838909d2384c27f81091caa11dc72183b50756124c2488d911cd60b1c1558451161913fe11d917d1be913a61c481091caa11a423b8e43074615141d8854f0bee46d4365811d008e011431f8df51b6a173c737833f09fe0c8c2748c2b145e01fc58d438988d208dc0848e5508ee390c0178193023a097c6fa8e2b0b2e207c849838905b642a21c4c1091caa11dc72185cb032e0e2406445978b96065c771914d04f636d402280c888d3042472a8d67092612446c88e6b014211a469f80f500aa22d411b82590b2e384a45ac1091caa17d4365854509e61232234c26302461b2c1da819507460eac2a28197091a42942e88469053e17c42fb82c705e5045e08b82a7807a027a084c8d72366317c6b38049054e11840cb819500ce00942d3849f0212152c24e88b508aa397a46bc197032a317c6b391b300920a9c033802508c204246c8849f032624a408991b1121e027c06882c912dd0a9e62f8d67236601240848d9111ae37d468a8d3f005a03e402a901d236a384c71591ad010a45643ed87d9054e39ac84a901b1cbe1ae41548f1d147639bc3b28e72a36b06540cb81d900e600928d9c49f0a8a12121c4c045071236d280ec2370212235c6fa849f0a9608ec7098073120a1272084c49f0a8a04242424945a03a3b8a084cc5f1ace012424f81092362235c6fa8195032e064c03680f1004a43cc16282bd059e0b247358e1309e6397c11e86a7128946c62a281970192012424248d7893e06542a28197236201c403680671a7e014c62f8d67093e235c14991b491af364407c8dd7236e46cc709825f1cbe17a446b8e2aa36f46b40338c5f1ace45f6023917ca36701cc8d951b5808e151430a8484a367065c24f8545032a46c68528484a35f0af48d251ad88ae34fa62fc49f0a8a02bc2454597855617b462f40d783a2268480d821d0432035c2cb815d0f6d46ae70982431cbd46a62dc82430c31469e2af83d10f09469603991629b1320ec4334d619b12358407a80f71a6d358668b80f91ac1362668d8d5301f636228d1c1930395432e1fe81ca91eb23d40a44f058c9e0eac1d885cd21963c143998364a343173431f512b8b7e44aa8cfc17b0e720d928cec195032e010c012519b91ca06428ccc17b0321407680e821c8cdf012c3375197a32e114c22c8e3aa32f34dc2258d32a32b1f6c04040078052001a8c9c33502b1464621784f8a31f179c3a9861a9eab06540cb8f54a31b03cc254518b848a021a8c4c23f010d43ce0ca819721e5461e3e5859ea30b0d2458b51839dd63ba28c0c4931b2145fe2298ee89bd337a402780431a4d37a669980411bd145f60ca819703ae00928bdc3e7080522862b483db114145e60aa81908ce314942938a548ccb199433885b490970f8c1a88403109621928bbc7790aa145d62619173885611ba8b8c427090945be26984f88cdf0cd48a946638cde198c2da516d8e0e1c642da51698ade32928b3c55922b90e3e2ac915d0517418c2c0428785160e3c1435161896612728aec3cd016e067a8adc3f30f65455e226844b1d793f667eb8eb108b23f62832d065066d45561e0902ca2a71774103416f8af205bc28b513b80da111289cc601045d44de26d813aa25f0f5c834512d80d608b2890c8e511e60d8a88ec31310a944664238324a22717641014f0b827a3c2a861c5ab218543be09990d58dba137a869c5d9040141561cc8324a05b09a414448fd8de623f2800c79b1ffb1c3c3c94ffb81ba4272113c2271eb519ce3e2887c8ccf19cc33385b49feb1b946f64feb87961bcc3c14fdb83e20c1419b4fcb83e20cda7d5c30306753e662eb84329f1340943c24f8382aa13ea47ec3cb11fa1e0a7b2c4d702753d161e8855f1e4f19543c24f1b83e20ce2785c6e506753bd6105835291fb23f41934ed589a613da75fc55b0dd61e0a73bc6eb1bd939d62ee82009aef174c10048158fe22052478c4e50a66424401c88752249210e272803920aa108a3eec041040516362338f8289e71744889441f85520c7c78d416580760aa482e90b8800f001c043400382ca126c001439b90860e6a13fc02f210e42e20f4c02b21ba3bd4005419989d240b20b2c1e902c905a62f4875f1b0d05967e5841f02d23afc793805503323f6c01784f3010a1f6480d87db20ce09fc7d581651eca22c4774416583120592279c1691d7e3c9c07c90ee883f45a40ccc1e903310a9e2df802d0bd201543ed87d9212a406c03c81ed223a43ec17e83c705460a9c42a8837051107a613f915a8333066476a8f2702d23afc23b8feb01f245b46bb841f03d23fd220fc165009a000c73b8e730ba2117c21984971f2107a63ec901b04fe3eac0b48ebf1e4e01542f481e883330594026827f1f563c9c0b48ebf03323fd412185e9083e3e647fe85bb08b61d6487690d50c35107e13f8fab02d23afc0cc8ff50bd23c9c121844721da) (ReplayFast.packedGroup 6 0x126c6918d1b00b6353c3a581671a76002c06b84670ec60afc2488d2f1a8e34ac69b84550b76235e1a3821e8e5f1c343c9421b80d2061a0b3c0d70a96059c12c88d682cf0ed41d581670926251406b816708c634bc2e685f50d8618ec3a58d2b0926346c02e800b0922350c2f682ab043a20a444b821b00e2239476f8d4b0a060d2439786d31a9e1da46a3421b9a56002c0b384931a3612446a182ab00ba17b410e8825212a118c69785f509d2349c1d583b11a460d841a381251442002c06b847508fa34cc68b80b712dd059e69b8d2b0bea035c36185cd001615140cb819311c601b424d8d430bda059c0d3863b088a097c3a585031a4e34bc08780f1054223c4699890f10863ef440c8d232036239410d83491a9523c66978d270bea111428188f11a3e0c747de8d2311ca352c1a483851aea086a478cd2f1a4e06541d183b1032e01342c980251a8e0ce418f890b131a12944c3416780da065c0c9844708be059c699800b0a8a0384478825f1a4e34bc893890f9a3e121c234c0d7008a11a2478cd3301ae002c7738469022201146938d1f224e34ba471cd2b1a36017406b854b093a243c15088f11a4e2c6c0058d2f11c6086478e83471a96239469148e39a3634dc06b8825104e1fac4718d331857120c6b08ecb1a2d238e22488e29637002c223845f087210d46998b1b11c62092478c25f11e12c6e0ca819304320d0c0c38d23068e34ba471c03b11c5243e2fa80d70c9e243a488c5cb12212c360c6851694ff065c14e80c8922300ec4884a01807645424b7c03b0b963b8a488cee920ba3b8a487c6b30d3d238e83391509087172c8a647b988fa120c71d46b58b7a3ba2233c64f0d6a1a7a100d0610f09044602384668017035c08888e30402002c484420191c608dc084804b1086173414a82010212216c02386c3121e16a4341870f0f723b9a487c10910b6011c36191a1095e3b9a478c5f10c9e1b0c2e683a30762075c084829500960804341916d0675238e11b854b11af46bc2cb88d70bee241415f806f1e0a08ba46bc46309392176025810890b7013c0844843801608dc1d183b112120cec14a8d768223035c0058111046b08d442d88e2846b34bc42e8d3a8223002c45a82370326077c08482950096011c0088027009e235c3638111046a37a46978d1f1a7616f43af844f108623c4281857f11e6353c25d910a846b002c45a8237121e01544888d631c7e114405080f501061f644d082352349244602a845b049636a46ae8e2110da03d488148d7916a08dc008890511ad22d645a8d3b1a560904697490f9b1a092c6c049099212349c69582391a5d11a60cb846891af152c8d7849c916b22d446b49099212091411f8de09213381411d8de491c7389c1248de490b7092c42d48d79c4e090c70248b5849608fc707485d848e092c693485b9a7609146f845978d8617dc8d0446985360322233c5d9053a080a005c18d031e002c233823708d2047c278c067013d11a611b8097034d002e2348041001613c47138df10472383a278c4f1048e09046f044f19bca08f4702400b807a047c0208043004e08dc278885b1b9636a400880431c42009c005886f00f6458c7768597057a0d0c2818d8100b6436242dc011008201d411b82471b4237a42de875f089e210c281859689e30e8c1d883371ba636c47138df11ac604a418e8e3f0b9636c42a2854f09f2238c27284f1145e207c05b81ee88d308dc0ca819710ba389c2348df10472216c707485d846e06540cb846910ba091c11e885b1c0921760ca81971bca09046f0885b83b2019401245979f72152c8b188f3057a119424e4469808204220f4c11f05f1069e36185cd14fd046e0ca81970b620092084c2952225035e06b81091caa11a408d8e4303d237d401d80d7088e042472a84631cbe09242cb808703d237d406b811b1c86172c01d8447218906960d281a710b5165e0848e5500aa46020f4c1e9008e151408d848c83d3035c0848e5503d2118c72f41e981ae042472a81e908d3119469f41e98236390c2de860503ae035c2238195032e00bc8da80252356014c0f48db5010e1f6c833842321be13848c98e6e8237042472a845d01af046c06b891087131724191885c81af046c45a85971c86042472a80d7071234fc014896e81af165c721811b0212395406b84771ace03d448440d788d2046c04781091caa165c72184771ace0284234823711ae384c08d80531a7e28043ec890f01ad280608d8053010111a608d89090b2e390c0848e5508d203d44b7c4771acd11a646b85971c86042472a846922ca46aa494c6cb09e511a646b80cb1c26042472a83b5075611a44948a01128b1244163492982123954487c2ab121d24460368d90921f124473545978236165c484c0671a7d165e2cb8e1311af01cc08d45978236165c45ac0711bad165e0ad8597116a082408d805307560ec47158361047e0d1c590907104be397a45ac597023637d411d85cb005e014c0088195010e1f6c8339095084644940f684e121ce36d22cbc38908a234fa274c5d30d96097c31f438980ce046e08d83890a8a12321c4c4690236359c0848e55076a06541d18197214a0a7c1c4802509d212446c881d91c260ed41d58e6b058e0aac48484ff816e253a274c109092639521c4c11b1ace065c0ca90a51bea11a41c48e5f0212))))) (q (q (q (ReplayFast.packedGroup 6 0x202c4038c0d1076218c20283950506077c19c85e1074238ac34986529c1f0c0c1e283d91ace0ce443181fd080a390c1f3819315e51a5e31983c50e261c0c70789030fa60d6c2028c0d07c20f9c1f1869715e631e43b18ecb860605cc1b245e188521782739c42709f914c66858cad0f6234142988e5f911e397c737cbbb1cd722742af904122b9397e6568655078a1dc43b585cd0c722d3c0058e4318f2345c4318e5591f2157c3c24e4387b227941818e2b1ace1de4431889111370d6c606488f878a279438a87130e06383c674890112061f443e9835b080a30341f083e707c62bcc63c81930606223c3bc88911a5e2eea447c5b51c5608a41b14647875e0a7a298ce5f195a111c3b886390c4618b45a786470a620e7c1ce83a3074a226a323ccad07c20f941f383e31caa3032298c76b0e561d2c1e289e713c62794202886110c621244038d6705f60c1c18185b518f21d241b983530a06084429886471c863f347e9888f19d21704373c6e7115d397e65683c50e26383c48187d306b6101460683e107ce0f8c72acaf318f2064c0b9830313ca352c1b28e2b0ef2226a721c4d309f638fe09e90269c1f1b9438a8e0f0f0538ee0ef82869c571ccc39b85b49c271a4434a85b48d2f279434986969c1f156c674469789721b3a349c6930d2e16d26fac04f019136462b58d909be317a48d44de980b246226f2c44b1eed059e2278166895b179425642c5a36a0b12093c5bb024d046e2e4811a82df136c0b74169848205a26ebc3d91e35374e22d911a997b016465e446d807611b201cc03922491f060e987c09063074c418426d83a609b2238c41708e120ce20b88329a8715dc6a1498d8aee26325cdc3db173529fe1e88a7e9443158c510411780ce045a2cbc2590b2d372e2ad8fea89e717d42794db588a2437a454c5f7115136c63a98f0e9a5715f4695429d8bb20a7230ac04f0c2923ce03988f29b43013c7794d918eea11d477f90689b1b41541414d6787a2157c40388f9033a3c2c6f64d6387b6055438d833a9a97088c7ad4d478e661cdc3324d438962127269fc56311c534ce1e083fe9a5f15748ae4d2b87f203bc0dc4d278bfe142c2224d238e2a13ea68fcfa5090d346e0c2902a931b158c4c64d1786e6101a40ac1af102a040247ac0a1006223d268ac53f0a8e317e38a8f82985705cc1fb836097371c3c3c84b1b878a3afa53fc55f033d2886258848a931b12c42c54945833e243e40789030f09238e25e858a8ca3194424e48c18d02161245dc7d5035d209e33c87eb8966122a328c06d1e790426020825d02110a76023829d040d11fe23f8550822f119408b44ad8b722302233c58d0af2174477883ab8ace428a162c5d108be01cc2198d8b0333159c8944167848241c2093c5e70e9a186a08dc32303d9035e06b811b0d8a353a08dc11b02ce34ec00583ab0762180c2ff85fb1a56352c6a1844321e634bc1b18349024e124c69b86a7164a099402780471dcd049e2ff8d4b0c0634ac697834907560ec41b185fb1a860ed468d82c705562f5208dc11b02ce049c69d844f1a65049e08d80d702ce34ec23a84668237059c69d82c51a86179400580d7032a065c3288d370d4e12b408d8d470b76186445c88bb212a220c0938d330332349c41387eb004a25742418d17016e12a2413c6a70bca186445b901b0022014c8da806d1a5643fc68d419982ce34ec00586a70bca186445b901b01ae06540cb885b214a094c6978d2b229601c4691412782ce34ec00586a70bca16ec30c88bb110622e483380d7024e3ddc6938d170332463453f44ad82ce34ec00580d7052a209c8958d268237353c06b85d51a86059c69d8d370d4e1794005878911c6187445c88bb212a220c4138683121e1d8c6a58d2f023634cc77387ed1a3e0464234411b81ae34dc0b384831a2e046c5cd80b7082612b42bf87b0823734ec215811b236a014c4738d2a921f334c79088f1884e11ba471c1671a761d7c6974199804e012c0cc465181ae0b146a181671a76238c32847eb804e01340f683231a3d19460b38d3b0bca002c06b88b91a5e1d7c6c384751a65049e01d8126858b059c69d800b01ae193c1628d4b0bce353c32887eb11e2351c3a685bb0c3622e4471d06708ea238a478c00b01ae17543c4868304f60a5423a8d27122234ca3f5c6511a9e059c69d82c51a96035c327800b0fd617543c48683052a209c69390950b7e22e48c747eb9a6e19440b38d3b058a352c2f380d70c9e002c0ca83b10a9e065c6a386e30e9a16ec369861b1172425446e88270fd611bc2eb8f190b6a1a0c8528017084e1dec69386f706220c8c0ac8d1e8333066468f47eb82ce34ec1628d4b0bce351c3a68651001616ec30d88b9212a209c46e90670da6153c1d886e301ae193c0cb87eb1a6640e468b81190192009c77447eb8bae16d434180170ef63e6427086f48ca3059c69d849108cf115469b42c59a9e1fac22381671a76002c06b846705420afc16284351a56346c84285e900ba351c10e85bb0eb219423fec7fd0439238e699847d0d6a00d468b482782ce34ec00580d704f60a6c14a8d171a4e00cc03c47eb8922353c47181671a76002c06b846705420afc1628d2b1a3617a402e821d104e406c3f588b711e230ac8cb48f182ce34ec00580d708261eb43c48d470b761d6430d48e391ca) (ReplayFast.packedGroup 6 0x481e63c83751a1138ee3cb833d0caa38ea902c71b1ce547e68f8824d07b2342c3d988c08d0f09ac34382b2a3e309348f891f8a4071dd468551fd849a342a8f8d1f1060609347998d09078647f44488d0b1ac62eec6748d2f100e218c202840707ce0dfc5798b4f2403088c615489181e622428fec24d060647f46858d6323ff30345dd8ce90aba402a8fec24d07860c0c07983d91a16358c6068ce907ca15742028863100e067409e882d066e1c1c38c81f10396064c0b98c2b07ee0eec1b2860104e63c6411851fb82a20cda8fccd0b23ef0f6c8fac6750b0947c66848c79049a0dd48f8840710c6201c6858bbb07b619d4697856b19d21c6c3cb51f3969a082c60551f1849a0dd42038863100e0f0c6858677105a15ac259871b091633a405791ef8aba067a8f6cb1101a22a0a8f5c1870321478e7358d04a3b718e43b84e3f9dda0b1a68bc57d0d3238fa298c5410919093612680f31a2e14c4181822322cb30ac0e545318a620f1463c91651c85472e0aa8305239545f60ef833ca2cb0f8c8d64d178a6209341e28d171c86201c431840507ce46ac579501d87ce46b2793c8630809345e5a78c791c8640d468b4e3f81de4582603c1dd21fd1f060ba8d2a8a6309343e08d0501e61dec188853119a2129413783d90abe46bc63c82c9169e184403f83c51a2e0dcc4318867203a23e479347c18d42093415087c107ce0f8c57991ab18f122468d18890849b38fc126917d22ca301a8bec35b10c6201c1268e42a2a323e440390271bda04f43729150849b30341ad886311f2201c1ec83c522fa157c6b3902714fe1e141d7813d015e19548ed824c9c7f38fc60691e306b538fe606917d1c7d47a63bc82730775479e1ec81fd0e260ce28bec3e522f90d36807883f069a21528f2c57922c138fe5e88e3f078a10148f1c863100e390a8e3c0d115e53fd61e291a88feb05c43fa47c1878a1f02126c35b10ce20bc43188f90ef60c440798531049938fe5e886a1078a38fc3e0c4050abe0f6413d8863238e201c47c8a7f1bda1e1405185c10f8138fe1e2835b10c6201c71f835b10ce20bc43188f923c60b7c126cff5067a077c12651e18afa4782126cc7919a22d3c1b9820b00fe09328f1c77b062203cc29851e1a2e212728efc65b04d20a12576caed180d47768d69026a3b707c414f51d9831e0cf28ebc3d907760cdc0fd8f1ea3ab1c4c3148770a3a707f4389833ca3a3383c54951cf9c1e2d928e6ce0f1701472e0b58f64a2e303ac8b851c987fe40440d648cb815e3b823e0c64d0f82232c32f51c790c621843b98d6705f621528e2c3ed035d42f607690bca05306541829028a3870cdc372813d01d3157c1e891bb0339038e07480e2a38307ec0a8833ca37f3e9c7b183471f8546f606883ed0d2d46ee8208deca36320ec4054c7598ea46c45a54c7586fe0dcc63a516f884e45ba8bec303078a45f28dccd67102546de2af900aa3671c7c19d51b186ea2c8a8d7d1ab039546b681a8404a35705cc69551a9a02210128d0c863080d465e19e861509f9464e32985b4a31f02740ad8190a31b0f941f38aa0a31305d40e551819caa37b2576c0d115d945f6202886307b2359a8b8c0e5004945967358b64a2c73fd43b651598606359a8a8d02306790ed61d783a1076a4212071c0e30049453618386e2a2570ce419d804b040544961f18404a2371e14349c6931205444e13780ef1a560b241af82c6a207409468b50ff860a009287bc3d9205240f418385b4869b0ab41a681a8921f0f3c2af890f1c1d43b61dd82670511439e057880714fd431607781caa15315148d8848aa10b40f487b83baa0e3011c89e4bd187ca2f42830d035080d2f461f18bd091a70c1c1dd4885910a234a604cc0901a22bba82ac647067d40e636e85b4a0570194116501d8fe220bc08182511f4b02bc0ef829e9dff1c547394e6f8ace45c272fc4d509ed39563728e729a8f0f8c819488f815e29fa34bc573035d1a3625787c68bc312bc2454531995a342c62583c50a6217846848fa511f23afc2b38ce88bc3342c2988553195a0f142f086550f0a240c3e9868d111e351a346c5e11a1632b43d88e5f1a09178668585310a8a150c65683c50d1a178477f46938fa610122f0ccad0d2e18cc1e28e5505be10145a7886110c621242f0876d18f21cac1b986928d1b32b46858d051cde154c2a28543078a39542028863100e23e43c185670d1a33a27f5c3f707753c3e13986529cab0f941f18c0d112231e2298cd0b195a14c46848f0f1caa3e964318fea9cab195465683c51ca93c3e6568d09078a3c3c7d28fea8b23011c2c84feb878a101c1ad840506fe0dd460683e7169e31e41118af3060630aa7d2c86311f23afc6748f83898645c27bbc1631e3715cc0d64f0f9a123c3c37286eb1e0a33a2787cd05195a39ac6f68bbb12061f4c203835b06fe3034785c2c9169d3c162138ef382aa13f2298cd0b195a0f142988ef30caa223c2af878512061f4c6a3cd47169e0d6c16a8c0c9a8f18cc4f28d1718f2351c3b64ef3995a0f1477982df1dff2eec2f08c7907c6101443188071c1d3bce6568b4f0d2e18cc3b6872b0bc231e41f18d1706e621844318849100e1a4c721cbbb1c1f157c8ae469387b2359c17d835304160b3c60645e18d2e18cc3b683c513ca0c0c399855f1c1e2eec05b915d2016)) (q (ReplayFast.packedGroup 6 0x49241a28336a4930cdc2ee833a836706cc7cf46918966127434892489fd70c0c7f5512b8672176489548918ad619d43cb42b391220f6c1598c0d249e0f3405b826924ce494417d830324a6215429b915d101620ec816926b8caa49a62b58796a45f46c4144520b82a2482a448d22f112119ce32a821589663b82109c215042619ca933c3cd100a20dc0cd917da2fa0a0a928c3cd06720cec0ef813d24a1499605b926384d20a0a928d251033545f609e917ca4c3122c91dc485241301247af4891856601444488cab17ba2e3c3b983cf1c1e02dc1348805101620ec14181df067a05440a5920906720e744d580f32475482617d830310aa0fa462b4e438c661dc2448c3d3181a06f41598051249a493c1e682691c860c0c4484e43816e0f3402883390676077c92892089123342c7218af311222012159c2b32465497e79e80111ebd49768128deca4b7159c24252598afa458292bc5ff0e810ace0de82b2a4a70fa463c42b3a4a6493c606871b07a6493491a8af301a209a41e680b71a0a33a42ae8d2f08122014405883f10760acc35282889123224463c52558dca46ea929c6e5249e342c8ddd1bb1c1d49468d88282a49f01445dd452d901e14b2926c3ed15e5492e2ea85cf0d9d3a8605b8bb89d3f02dc5dd4e959d3e3a541238ea0a49312cc24e86950b6a19942ed8484a48f15342a184f8a483202c41d8286a3a3034457891d115260f4491ec80b016e09a441d8282a47748ec0e551ef878647ba115d09d0d3a009411582c6a0a3077c828523b831208d2908c177044d014602892328bfb17f434f40518826484402852398bee18f291ac7a123e948a609e91ed87a2409a028d22f00a232b28ebc6cd23271aec24e514d89b21cc4381914c8ccf199c8c9426d84da1efa028c40b00a248ca8dcc0ef058d43ce16787b080a30b2c0284c0986060d824a2c3d10abe2512576d1bb14fd14b64818786846b45c4867421b8e3e0ce20fec15b248101ae9148ea280a348d491982e3043607642968303169e4924209805106ca1804118806b00ca0c0c1ec823515da18f40fe85cf06712bb611a830307b2475c3b291e906720a4c45ad0f31b3108d618183d9046a47a48eb91b9116a0eec5768c09051a183c75e8fc9048a3e1a8ebc303247108d611a8293116a43ce6a780f51add01469198413246a086c2968b4f060601bc0288231031a43ca8e3ce391cd2091c70150f387b2062419b81fb051a43cc1dd91b99c7239a4748c24b1aa114b691a821b045e40ac89685f71d222d3c296900d981a471c45a4e91843648d491d48b59d223c941258f16843748cc10d91b9116a104c8065125a24a3b42806c30306c20d8c1ec817702da05ec0c6818906760cdc36b81fb0e7e43cc8eb900d1c7122d6181836323ce0d841ec818d03120cec19b876503ae22d48f48e2aa373086c181836102b6492491a8d0b07b22c448f68a8307da46e40d44f4f84163e5a10dd24d043614b47a78c78a0a304f419b4f4f9e9e30327d8c5f30e813d3e9258f9706ee342279ac063013e004c078452d882648ca24ac4df0aa1086e92492330826493410d8503092a14b46064f0d89ce23d2296c3d918f2492c7a78e1f1f2e38741a58fb10a5a063c923923e8a5b387470f874b07b20c4479a923d02520a4c1468ecf077600c41958faf09ce0524828852c892b086c0c6818923a612549258c0c892b0f6470f8e1d1d4648fc81e8293051a0a5476783bb01ea03ec183832b1e1a3e9c3b584950e6a464a10dc21b181a31e49258f4f1f2e38741a58fb1249e48fc80683290321493e70e8e1f07b2063c91e828d07760c1c19587490be61dc210dc18d043535f66bf8d7d0775086e1ec8c0d24963a8c70f923f1c3a0a4c1468ecf077603d4182821b1e19493691a8b4ea497082c63c500d87b2492c1dd828d067248fc8068241047e3af2925cd51047e387a924c1bd2465491e146924586520eea921d171060a0eea920c13d032148fe7cb8ea3048a3db291ecf971eda0cf412387651f5148ee116912d00de433a91cd1e71c5548de31c8264a2a30f448a8523585b648ce9178caca3af0f641dd91d702a23c7a918c065221d38ee71d8eaaa45f0ff4126522d89c63eda915c739030a0d92914ce9d047a3af2913c5672031489678486faa3e747cc63b5223878a1e0a910c253058d487e0c48d2aa43b40d4200521b8af223ca90cc715232d485e30a833ca42b1c54909c155067917e62fc87488c8f0f643238336a3fb01d40c8512581ea3aaa71dd02b1f2d093612691fd24262eec1e083db0e1e02dc71d8863224a31e4181833b067248240ef880b10760a0c1ca8404a24b1c3c5dd8e3b10c60f048924e3b816e0f041ed8807107215ac9048e3aa427093490391fca35b0f0c1f2855d235a0672903c70f1059480e2b587928e271c4c0fc833ca2ab45541e088391e4d47e6221802484ef09dc32951f19e2e44b47cb4891a01e03441a6853b035d0936126920301e6481c18191f907ea342c1ed8d6323e222445dd8ce9078602dc69791a310160eec41d8267051247fe32a8584a3e347c43d951f9a40e0c0c8fe8d6323f247fa908c3db1181483e2b99014a41b012406443538e560d4a903d207049a47c48fc87b31a16228463c8bbb19d20f8c1e183ff206a34ba905c1f70679482609e8155033a066c2ae80b71749) (q (ReplayFast.packedGroup 6 0x159c813902f1bd9002611783a507460ef41ce839f00a203cc6228aed07be00246248c0b18ee32ac1f483ff10c6201c17b90c705320c9410a8ce6970315f48594009845e014462283df15da03cc1d283a3077a0e741cf8b8105ee0024863829905221b248958ef518ae2f441ff8863100e23e481383251bda12246358323084e00147b8845518c1413e1ff9025206d3bd60288aed05fa1ebc60683e9195a0ffc4308863109223e477a872b22c538ee326826c970308bc0288c4507be2bb41de8291170238ec62b8bd107fe218c40388f92063409c7ba900d864637b271dc22f188a0e7402883df074a0e8c1cf90c715da3b4471d820b181938ee8f880f51c752e060288aed184a306c5e38bd104162e02622c40d045f08bc5a74325879215740a3819c845f311407981cb064a08bc8798fa491fb157c0a388fc9eef0fac7bb48478dda46ea192cd0b00a2311457680f3045e1dcc17b82ef0d8a211c60d8c5707962f44201886110c6201c47c902714fe372c6f6831b015e31ac42a929d04ce0c92423c0f305ee1b24177805115da44ac1e582fd108e0fa4656840310c2218c42488f91dea1cac8b187ae988b104c1174325853e10bc2168204845f2d3c62280f3039608bc1928fa59a2e0be2192c051188a2bb4117832501e6072c0288fd318963a860778d2b1e2e06340c48eab1e7203d41918ed105263dd2622c22f00a20b2c6228c4918ee2ee4750836f03c23b440ff8f749e9f17cc3a44c45845e0b2c16b91e2904f02dc9208e0e873701445b98e6b188908be685805107362bb4079822f1836315c1e58bd107fe218c40391cd204e29fc0a380af18d6159c41382f6845f0e6c07982ef00a20e6c57680f305ee211c105839b00a22bb41178f969e630c8c798422f95da08bc11685f70b4200441028f751c7631ce1248fc89703014461283c507fe218c8f88e3b100e03d453f48478ee601445e38bdd05fa0f2c5e883ff10c2218c42a880704ce409c53f8679028e02bc14f8bf5253a0d5e027835687370e6c63c452d900e23e481383211bd90e6e0de8fa5181a082c71d8f9700ea08bc896900c864b1b941cd92711e9e0e6c3728051064a306c5c08c77239a0f2c0f080b710162024296883b108e196c6c68c7305ae2bb2192c051073639d47a786e5209e2bb48818c49177232ac17e81e1078e0f8c1ff90310649440e0288aed0dca44ac1e582fd22322e3c8818deca09f1b9416b904f06de473c8f98bb8a39f1b9416b91cea3e707847ba51cfa09e0f2c1b782fd177644660f091191c1d413e0288c49188a2dcc05b865b0a593d3e1cd8f4f00a22c745828b11169a2c8c17e8269079e383c1f4877310193d3e8278f4ea1db078491e4f4f8736014463c90ed2256342c17e86e51e9e0f2c5b291cf03c2446688c8808a09f31e47d2c05106de312a1cdc6e500a203cc1cd81cb1f4a413c58e8b2b169a2c8c1e5836d07c635f2827c05115da0fe413781931c720eec36d81351a553e961cd86e500a203cc17b904f163a2cac5a68b2307962f441b683ff0ee60bf4430886310aa201c422826714fe0c9433c8fa4a09f01441cd90ed0dca413a8a4c0af0911413e0288aed23e601445768c4b0796413c9299148a09f2f745e8904ea3e747cc7cb51499e9e35f462b50eda27208bc2fb85ab0b421dbc390504f9afa2f7277ec3c51afb49741ff4aed95da306c1bc8c5695db0dbc1b98c2487370b2c0de839a8dfb413c193439b8dfa2d3c1338d0b18f23034926820b15e61dcc068912b055a0f2c17e839a8dfb102c37e8aed053e2d3c32a800b00a203cc63c8d7d045a303410590ed01a244ac1b78e071dfa0eec078801f0db544ae0288c4a9afb31e4028801b0db60eec8958d7d0416018c896923ea2572f1c1b78e38a0571c442da4aed815e1b945768d0a9afb31e4028801b0db635f4815822f201b17dc80646fd80a203cc14991490082004c00a8011045a03c436d8b4f00a231e437e8d7d841643b40688d7ca1db2ac41b78f968dfb2f1c1b78e39116a0eea296c55f07a214b453f46f98dfa163c37c42b387820a12028c051246509361ed912b0f2d07de026833680a30acc168805081fb07dc8fd405185660fc412683db0eea014407e83031ac62eec5a78e9f19d20f34697880b10764a9c32a800b21d94a9e12683db0826161207ec41301f94a961ed871b0ad21e5a07ec24d07b603f42b585850cf619a43c9870713ca2d3c2da807f086e3342144c23f247d03f612688a100a20acc1f883db177627946748e9f1a5e0f342b585850cd2202c3c9865522da1fc441d869d01fa0a2406582671c7d4a8e0c7929aa54300f4796529f87b61c3c3ce9202a53b159c246529ba4fe010419b5299a06a34ca94bc06f058d4a5634c9160a527196c73c529184823a8a947c49d095e2392946c3e307fd4a2e2e985cf06790936028824d1a160acc16b805123c7478c5dd52898c2a1222943c4d3250b109c83c52838baa1a0a940c275213949fe19b9249040549f62ec8682849b03cc1268b8f19560acc0e58e6b1a2e329a875c77921d549ee34d869d0b6949e61d98198a4ef134c2b3842709ed060e2d4868282fb060c0be8024a4eb17dc3b652738ce61e12469c77711a549c658291bb169949be26d8550a4db0f04202526784120d82928c4af11e5493e0eb81dd067148ae1fb922a868b) (ReplayFast.packedGroup 6 0x4afc5a781bd062a4aa4397c051189632b41bc83bf1a0a342c203904110c6219c674880711f220bc813900d1bda04f43728e7319a2184403f8250862b4afc07981bd05f10a2674f805118962eec1e388ef10c620e4422856b050e47346c641ffa1a607fc6d0929c82631bac61b4009a57e002402881e105221dd41eb872f0e6e37fc144840b1eea06f41b78abb18d64ae405b8315028e3b341338f2f077601140988158851300240f0805107ae1cdc07982f305123dd239bce7521a61e42144c3d707de1dd46ff903d0e6e3bd40c6822905123a7239bc3d70e6e3bd41148366a5870bf437e52c187ae1cba95fc23700110c9e1df8326a57b218493652bb877e1012777c5ff1ddd4ae61f58c78a56f09a41e387d68f0f0f2c3c352b590721f5c18c8284a567404494652b187ba0eea806d00d204d4ab62ed87248dfb0f2437e8324a4cf008400e80f0a4cb0e6417d926705593c2e0b9836686a71bbc673400986a63c2c0044299900e23e414c524d86160d8a29fc53f09391b8e26e86e2a1970db48d0504f8c7223c21a9c353169d23061e1840486a70d4c07990cb00120b6c6564353969e06f40048353209e0f7446082df0f65428e2bd90a2a25b1dd42b484d31ef5413e1a981bd181a01448968c4b1a1232b49268d0b0786413a1a9c353181944ae386882c8ce7409c6f6813d0ce50d4e932912b037a00240288c791896278c65689e707860bf41b683ff10c2218c424880711f24ab468587730abe29fc8138855016202d409f826b25621ec46f687850c6a0d4a958c3c322560ffc4318807204e23e46f686e506461dc412f8f74a55f201c1925041864a41046e543538b821b94374821306a61db2932c1bd001201449328c0d189632b489692ad87860f74340879519d2101481a8324a55701dc41652a987ba2302953c173219d21ae296886aa4f31ce43b752718a5a218a932c1bd0012014416f87b11a1630346258cad07960d6c431880711f214b48138ded027a0c8c0b98f7504ba0642397c5690e5d1bf60a386fca47b064c3ba857d0ad61544416868109ae13b482d80c7018205f411a523386120d9288ec37b08051fbe33a878e80132eec91980f303960144625923d24ca1fbc05b83cd109610144318807033604f41fc8d2b01de056c004484b87c631e2004c3cd001210144318807223a34bc2b58267073249c444d884aa4e31fbc00482c70d3a1a6c4f28ce90f8613f427d842d09aa16d2425c3cd0412212c63c5265a46632b2930c09d0321497613e8854a21b15ac8864315816e0c52929c2bf24a21272926ccad06f63422920c57319e948f691980f3039646ac3f751cd8dca473239bc7371de948ce3f782d1169d47ee32a912e8fdf1fbc5dd510587ae1e4a3f7d10501e61fbc0e5510d8cf61c2c3c74ef58ad616143c986690cf6443218acef506291fbe00483d7246a014462587ef181947ce2fa85b48fdf09a405b9105249a44743f7881315e6341406891bd01fe33d4252843519a147c631b88f0a20b44145dd51e38ad619d43f551d18ad619d493051cf8e1a1e3a8e6c6550f1d447605b8807223a14dc8ae5163807a01140c84315816e0f348ae819b0a6e0c52882c051189606f460680b7078e09a4896916322ba14dc88e9104a2c744b4403910590c610146564315863a0c5488282829deb0f1c77a512d87ca32b2895d253181944761e6880710721f5c0cd8317862e0a0a88cd0111eed00260048d0a8ce71b9480c40098ce60024879c0f32195002665691e305d20022339cd0b037a00248f180510ce6312a44dc36d18f114b61e8852c8ce7226c1e8855f100e23e47078a7f064a1e145d280af0ce543b61848d4a9137218c16a889b19593bd6402880b10aa20ec189c39906260a0a1a8c20906a11f2609f81430f91002607980090522072a004c009169a157c582915d100e218c405883b100a02dc3b98051163a0f240de8b2b23562c441f2826907fe4474141429185222d3a102c0470ba60812413c30b0e02382a3ffc0af0f8d0a461488d0a87370adc3ff42b5835a04f40ad91fc85230ad414882cb07362eec0f088270cb63412622c3b124f10ad616b8290845f08bc6254291837a0a4468542b1856a0e54158429180123114209912b0522303477a8af30abe43b41928e351c7234246749037033223dc67a900f237943b640789031132342277ac55f079643cc8138a7f064a02bc579924d1dea33a4409856711f20f2c3c287830caa1b9419185e1091a1dac3b88f750bbe1cdc31f4291801244ac60690ed0521440e0bd91a506a943ce9268805101e403c4818dcb15e63bd60688ef4a1db493457983d101a243b48138325064237b447b900f1deb46f40d78ef5035143b60688805101e403c48191bd035e06a46e58ef599ea15b40ad8ce90e7242ca622c05105c63bd46248c0b17720f240f08c45106e20f480787d122ba14d40de8af123a2471277ac2e322560f446068bbb21da383a750c6e50ed531160f09264983705ec576c57921650a46895822f86fa3422004cb4f1a1608bc0288c4507be2bb400483bd1d42306c62b82cf0522101c431880711f2409c6f683230f623dd2750c22f001231140288aed07be0b3c89587b100a20f7c14880f303960ef47ba8ea1204e0c8c6f689030fa64a346564ea1901e240c7508dec874701040c8429989a6)))) (q (q (ReplayFast.packedGroup 6 0x159c27b5323899241ca775c65b00fe3ac474e8eab1d8a00ec271831f1dd54c7e98f845126433de41228fb6a63f3a747558239234a3a8a98ec0051fae3fcc7d6803b09c63bae77584249f5b00147f9831f1f853e2e7e68f8b04723eb298ccf8b048a3f32831c8f320431ce4776499d89c626725adc62f0be62d1e032910f0e721632333c767131a199a503c4511f6d199e3b387650c5a174c31485cd0ba218bc5ad93190e960ff4810865b140e155c98e80af0cce159c27e84f7027a134c92d849f168e15bc2c083d120c6068298ec48d0ace199a503c009160a0b8450353198eca18b431485d10c5e2cd498c8b48a63700ec154905da0ba109298cc5250a3e2cfc76a8b44a0433ffc7e68f8b1fba0c7c01d902105514c5e2718fdca62b3c2437c4b5b8c5e1d942e6876726262d6a76ac5671da938fe1d0839d0c5e18b42498e3f058e1ce4479531387ae1e42988c561203141561ec81f120a94c3e3d38e42a61b0c0c74c4f89878a196c7c4926ca6171c3c96f53098cea39d291ac3d724694b063ce92c09ceb1e6473a47178cf61c5c3cb530787920672902c1552409444e1fc911299c30f0c67046df87ba1b7a950c1152541046e01b811a8dc7039c940430d861a1b8a13bc69b04ed4c1601680048403155c100512180e2448297ac3c325e94c0e1f283e317a94c0619c8593066d4bfe1e78782a5fb0f340cf46378d7618da97dcc910a3e329290cc15524314bde2b88a88a5ab0e741b246378c6e043c31b86c5097e14fc97b4ce1879a4b52663cce1198e146465f4ce18a3e149467052f983f60cda97bc1190fd54bd624c819ea0fb052c83e52f38ae215bc57552f181a24712977c54909394bb603884448033006400880c89d373a6c2c052eb8c0616d231bc63725d315fc88552e79936146465152e587ce49b213cc2790ca5199e59d8525168509ce2da82730ccd4b8e2d084448c6f18dc2be91d6a5c30f0c3dd52df87b61e5a96ec3c32177101485d8862a57f32442928c9ca54f0fdc9534f71874e0e7419c46378c6e1e9c7b882b88c6f18dc2bf92bea5ab0f445c952cb802a0c140a7927e9ee33dc431b52bf8d8a104c95287aea0db135c8364335860e0cd27f5c1931fd5252e2ac84088e333dfc14984888c6f18dc3d3857f039618dc3cc87a725aa0f642bf819301de03ac25986790ab21b2416f91a5257e4b2c00b85431296121231bd2d505c64b541ec86370afe1ebc33b84b30ad62244964848b0e32012421952db815e47ea96ad2d50f4e1b2415c80ef05de328495f52d99efe122283ec4db20f94b5e1f2926ca5ab15fc8e884130f5d4b4e7bf833ca3a312cc8e852d182f63022967c45102c94b362e785d306714b1e2e88432a48706bc603d01124d918de60382d505d218dc2bf924310a609940eb81cb257f4b14963524383960c0c9638c2b03b24b128bad15d1535431686285210a4e2b62862cadf0a322b9a852d0a50a42149c67150a599fe14646784f3387b645b43cb4c07a18a0b3c8d283d922ea3ccc3cc85590f4e1b2403684b90afe11bc4a5c1cb01ca4b1c603814b258a429419c8e950dca252a8bad1751e65431679987a70afe43141774f338d921b1421b806d097215fc20981cb0f5e3ccc0c981b501de03941ed903d05de4b1492192bf21fe301c139916d067d4afe1ed903d08de0f6c02492bf053e09cc8b652cb839606d4963903d25894b262b58484892b0c1424a51758c6645d224ac3b3060e125295cc3c322f532860eb81d904c9321e643852b19413e1628f85211f09252e499894b257224e289fc0c3004941b6182906c8fbb17643ee507d860a44fa442c8850951401e1e18e0b87ce101219ac7091c1503c630a84f9066a13da009c013002203c27c9c33d06760f641014f7182aa4b1a7b5d00708093a9e0338041013d3a6e83e81ac9d2f017c46b4e959d363a9c74b823d04923a52753ce9b0496090474a4e979d2e090c7b34e9b9d363a9c11c82451d293a9e7c9823b1d4d3a6e7b88f6b047e3a6a963c1b103214b160a892c4a487064c1ec903d051a07ec92152c5829645c295fc3d90092013482a52b987ca1a4a8fdc3c3033d41168228ca10a4e324a8e7c305029604ea8e6c557244543fe81e90ff0775297e81284068ce319c452f852b14a5086e2d585a10e3d01a60eb81dd0435018e0348063032146ce57d852715c11a4e1e286932445086e2d985a70435449658d83c5206532662b89014990b321464c8525191943b61f2835b24da2a62642c52b0a4e3212869c7d3080d2816502852114114116290851919311b5e19d86d7207349248d94a1b87820f1450d502ba1823dda813c7012055403606284b51dc13c9624e855109aa49ea74fd03524d939d62b491ce9c030f9c5794135832604d40dc400b8a8a47ec0054d8d896a121a635c6ef0df930de00481c514e12aee2e6904486a71774390413182620d4c62441318dda04c2477cf250ebe3c5a1acd2670b6904d61dd835902691cde8928f168e5f40e42a8437d86f20df465446df8cfa1c2c3c84135826a1b7c187431582da43b2148c3c506da372c812840085131c5474c4009a57e2d3c18a8af3001232b41f38291255201446258379177607841444291801208be95f872f169d002614892a905220f5c95f8b4f00a2312c5dd873703c238047ba8009045d0a4695f8290862b) (q (ReplayFast.packedGroup 6 0x1d942db862d0ba617342e880a5026a0de47e98fb71f9a3dd4520803b03c2108c4398875118a237c37a859b0cc104d609a910d186504d65cd8cdc814b0e0c153862f0ba217342e9862d0b6e1d943b3851b1922029409a8b1914260dcc60c4135814a1d9c31685d30b9a174431782a70706324409a8b2106da3edc7e68f750cb6244209ac0a507061d9c3b2862d0ba617342e8862f054e32442db83791f6e3f4c7e68f75082a1ba432b81cf140221bc4568eed1f2e084409a8503140d04d611d858d1d5502961c187670eca18b42e986290b9a174431782a70a3632442d380a507ee30d459d83791fa63f3471c8f751482196c1918cc117423ce42b3848d023a13dc022828f052e0bdc2a3813301c604d2052c3830ece1d9431685d30b9a1744153851b186a18b41a187670eca174c2e8862f054e32441e287731676281c4e289c315ae0de41f38573080e3edc7e98f7510c2218c0f18319201e28043eb81ad035e21bc0528161214d146e28d8c9094273edc7e68f750cb600ec8c1451b867a04f490a851b07c60f148ee451b931a284c28d4a678606479a509ccc10a32281e63487391991146e6308cb906063bac8f3865b17310e0e314862d19ae1d9c3b285d30c521744317862d0706281c50991d91f7629ac5a2851b14cd29ae39c8b2511ca3bb47ab83471f35284e50987650ba60e0c19e876708a2138c9934a67a42a2cfa509c5d30c520e0c90a8cec940f284c3b387650ba218b43148a07197629069168fd294270e0c3b285d3067a1d9c2e8862f02a23edc22484511f863aac25a8822940f174c90a83838c520e0c6274815900e47b21c1c62d0c52335c3b387650c5a174c31485cd0ba218bc1538383102a281c53387670ba61744316862f14d629043b38629054e0dbc18f8c590e72284a535cfb7063e3de2533c4fd14ce0dbc62c873914d6063c7dd4a6b89fa11440c78b5a94cf3ed4228856724b63aa408b848c940f20543b3876506f23f4c3b385cd0c5a174c2e8862f102a0de47db8ed5140d29062248a0788a2281a509c5d10ba63de4228858d1d392056317862916a90e0e3b386290c5e0a9c8868383102a2cb459f86f314822c941b68a1294831ce428d8b44902b1d9c31482a7102a325c292898d194d20563b387650c521744153862d0ba618bc8868383102a0de42248451140e284e3b387651fa5281e7558fc31eea0c8c0338f39007e12d404f4815902a325c1bc8fb6902b1bcc7da851b06f20dbc64f873918b1199e1ce839f11ca23cc1b043838c523442153c2a70c521d942e68767262634443338a130ece1d942db862d0ba617342e8862f054e0e0c0e29313039229bc2508a071029199e50987670eca18b42e985cd0cce0a9c1c181c5262629040e48a6e9483149428f8a6114ce485439c8a3706de2902509c1c90ece16dc31685d30c5217342e8862f054e1d94333838300fe129400488152626149428f8cf31a02485439c8c5506de320a40acfcd1d563f0c7db8f750a4a00ec2128117092221cc7688fcf118a0a04324866087074c4c66e42a7838a284c3b3862907060a9c292881494271d9c3b2862d0ba618a42e685d10cce0e0c1538bf7142629ac8ec86f3185d284e0908a1294d71d9c3b2862d0ba618a42e8866707060a9c5fb91d9185e0724535851919863f4c39c836f18c52fde7dd84e31d8a3e3c1228fd2854f0e0c33385d10c52174c31687650ece0a9c0e28bf69f774c847584bf799da2fdc66b4ed5893e496a5fbcbf700fe29da5fbced516b72d6c74e82391d552d6e479923e854f0e0c3148767054e071440ac1c914d50a9e0e283830cce18bc31485d30c5a1d943b391d9102a2d6c61c82cb14ba2e9c15381e1016e3b3240ac62d00ea18a40de8b5b19762fdc52e8add09460fb4068857110293cbe2b084f71e1b151c2c54eb5800a3eec1228eb49dd74c5c7ff4a6b801229aa5adc5d10eca28560c784fc854f00641534a13822612221c1c7670ba61734333838326323b045ad8f8a870728543b385d30b9a17cc3b285b70c5a18a42e8862f0cce196c0e28a1305960ff43a58eeb1e1a4c7c1c18f751d5600ec500823b10f23cbc7cb4383a4523d1c5008245227221d4762834310420c7c1c152299d3a3e3c6da802f047e21e47b68f2f8fc208c402980829e1b1d9c3b285b70c5a174c31485cd0ba218bc333865b038a284c7758a15059647645ad8f0d1e8e3db47c784e31e5e109401388229e5f0ff43a58875104248a4190818f1e5d48a650f820b07053d1e01d82391e8e3ebc40f84e321261092786cf751fa600ec271842510f21f2c0f78323031e3ce250ac7670c521d942db862d0ba617342e8862f0cce196c0e28a1303920b2c0048a150942149498f8eeb263a2d6c20a818f031a124c08b8823004e109443c87cb1e1a3dd47e98f39064607ba786cf471e963bec7b68ecd1f1e3cbc02f81d1064204a47864f4783de08e418f8fae942b1d9c31687650b6e174c31485d10cce1d2c50a8eeb2452138c2728f8f1fa63d1c1229327831e3b12914d0530a5d3bae33385d10ba61d9c7bc8fb7047209147cd8b5b1d6128560048519001215bc2538cc10012155c2c088a5100e48a427e4a138cb607245d0865b264e147c2928a131dd62eb42b384fd02a6123400c809e9427284c76a8a14a64f002450b411d8ace496c08e848ca64b) (ReplayFast.packedGroup 6 0x208c01a8135021617cc223863f097e163428891610d66122209ac035088e1d9421985670b1a063c80c412d926e24e41b68934810b045441140838ace43a480c85470a9a13543978653075e0ea41b08748801b1d9c71c8e35001a020c09681610be6115c042412d810600343b38237088e17cc1318eab08ae3f0c23b847509263b440968fcd1e2e00a402a80810fb642540f5813481071d9c71c800d1c6a020c0b0c4671d5502164948fc281071d9c0428075001a38d471c80350be6117c8688433010604b423b8fc301f23c5c0368199088904b603a8ed10e6e03ec2498fc281071d9c71c800d00ea02147a9845f21a20b147cb80570be604b47e1847708ea124c7688fcd1e2e00a405080830fb61f9405d8281026b13a47ba412d8ece17cc01a800d010a117c03a90d1093e47f42198e351c7204b42418fcd1f221444222806d092e3c5c7e785ed0d4a192415588850d1d04b6006803508be1d9c03a80851ea6434421985f323fa13bc2b380571c6a38e4768848b005211fc04185110fb211144d0806d092e3c5c8af8fce810b003422f88e480970a4c30a400d8ece3edc3b28fd3026a3aac6da88790fc200bc09681611f8600347a98057010e020c11b80f901f63c5c76890831f2e08ec7ba829320e100363b381611f863edc3b28fd3026a3aac6da88790fc200bc09680350be61cac3a5815b11ca18cc31c835f1f2e01640068fcf09363c5c07c8082801b01647db8fd31b6a21e43f0887511be42443fc886f203600bc2e38a411c6e38d434285ed010a3dd40eb81a506221bec2cd86d10daa16d40068f3910ba012c19783290ca6080c1d491e8801b1cb40a485330ab200342b78833111614220d2cd77040a0a5424441618ece3edc3b28fd3026a3aac6da88790fc200bc09680350be61b2c231863f046e09648788f96810b00bc11d846d043a021413d82a101e60bca09ac12d0ece1d945208fb71fa61d2c09a85030b1904d629785c720a504b63b38fb7006a17cc223845108923aac7e182630c3d00d606d8035014a0e0c31785d10b9a174c31687650be61d9c3a588e50b1a04b439c9231026a1124002803b02c246fc20f8ff282c302943b385cd0ba218bc1c180350c5a239409680db0b1a1ce42f99231026a11247e141359eae3e6c09a83471f6d04d67eb84a120e62c8a096c0db054e18bc314812305ee084417c412b9f6e3f7c7bc8f571f360d1c18f8384823b1bec2ca914a81b700d405283830c5e17442e685d30c5a16dc3b287670e96036c08e812b1d8a3a74755803b09c60c7c98a82a882571d9c3b285b70c5a174c2e8862f0706029401a85cd01b63ac408ec4511ef23f7c7db874b005a0c7c0f6841f103220741a1901b11be1bdc2ca88e51dda3e6c8a58f56822f3c240f640db81b63b042288fdc81b71d2c06d84511f6e3f7c7bc88e5005a3d5c20f8343068e3bb47cd40db8cb63a747628eb109c625bc01d905c806b029431785d10ba618b42f9876701b600d47dd845116b63a7439c8239247e01cc887403581b618bc2e885d30be61d9c01a8f7904722d1c7cd4035823a0e0c095865b01b6029431785d10ba618b42db87650be61d9c224931d0b1a1ce49188f471eda239408b84930922078c7668efb1e96017c7c68035068e0aac2f6842520760882095c62f0b9a174c2f98767168e3e2a06dc11d014a17443b38fb708a23aac05287670eca17342e88fb7089210543b983830c5e174c31685b714823f0c7ba8fcd1fa6124c472858d022e073c01d86570cb61dfc3be8f171ea6124439c8ed1084a016c0508fcf1dda21bc3db8f97134220cc096812b0556036c41881a4823b04d40528383054e17442e68767023a07a40b0828f0a36129414b8a4e851f3aac03f8125149d058608e8135014a0a9c2e98767051e058214bc4a1264632aa0f4c135023a07a2147c5250a3e326c65192150e72309c1b78c5a83d30a9c05285d10eca1d9c0f48a15193507a62928161931a32aa08ec11d026a02941c182a70c5e17442e686290ba616dc3b287670e96058414b828f03d2108c28d84a520e6450c537451b9f661144752442386f20dcc2118f2f17ee30f45338c6c83d314940f4428f823e0a3a211cc4914ce31da147c297026a02941c185d10ba61d94147818f251613f461e837909fa298425280051f7e0c8c79b428f8ece18a42e685d1014a04d414b852520e60a3a14bc7670eca174c31485d10c5e0a9c1c180a5026a04740b08423052e2fda211c7670eca174c2e880a5023a16dc3a581e90ece1d942e986290ba218bc1538383014a04d408e8161052f048c10882f6851f0024537421184de18bc2e685d3022e124471f829e83df00ec0f741e99f76114474e8eab1d8a00ec1bc86f91e1207ba0b0c2f9024a05845d58525038e2ee20b0cf2f177212847d6921516f104761c18135014a0a9c31785d10b9a18a42e9876704f605840f482f904220a04991811d09420a3c12282970246045476942979d7245ac747428f9f8645ac7684211823e049475a84a12646047608e8ce683d30be47bc844908a200140918e9c82c317442e987650ece05840f1cf7909c63e3a0b0c2a70c5e174431485d30eca1d9c520824502c209ec0f441619f76138c76241358ece4432052c2a70c5a1d9c0528135221a323a09ac0a50c5e18b43b38135221a2ce209ac74b0ece))) (q (ReplayFast.packedGroup 6 0x3734847882520ce09746988295052638b46af804708b616e47038dcd211e406c45b85e90c320a3c03dc6a31c5d011e01485b922fd00ae12f823700560e0c03d8e1100b24394412882b20de118c7208415005e021c040844d1ca60e041888047089617bc0e89153040e39942db85d90da6398445786490922398a023c0471aca03d42498d8e87034394414882106921dd446883810e960ff473486cd0f59118e11b825f1c224394415906f08963684188875711a1112e12f8e1100b208dc1498d650052020407a80fb1b1e124c729407b80560e0c11b844b08c610742368e150b721a8c22d807a88db118c20e87550bce0e0c11b805921ca20ac80d906f116e0b14468831108da0d7c722446d883a08dc6d082931ad200a4003808108b203d472b84931b25118e3aa85e7070608dc35082df08da187430b845908a616e424b84631c7a1b34727446388c6368224bce0d1c1211d470a446d8eaa22dc45e88bf2036208483790e51b92015c1a5838506be0c446d08e08889700ac1c18237089611b470b86bb1c3d11b6236848f80b2116c473446386222342225c46d083a118c2dc844b1c29118e3aa85e70c2e22dc80d807b08b243942318e1680f7179c3aa861700f611ce02c874480f722fc83788b700f637241a58507213511b63aa85e70d4210742258e151b92385c2dc86a900ae118c30d88bf20de0d7c147446388a60a3a20ec7790eea1072225c0591e3a406c45b882b20de1d542f388d10622116c3a28087000e42fc2db8027040e0a541498d68851f17ec110828e8707097c12e8d3d1a5a34943aa83830896108c2fd8d44889708dc847901b116e20a444b83490eaa17a430b858f21c5108e3bc87750d421a8c6a0841d852a49f21c1c237211e406c45b85e904ba1de43bb81d7044234d42de89490c2e112c69c85b50bb23504351832989223512015c25f07660eb41b0825d046e1ddc0158d3d1a5a34946a685e9215617fc80d82210e8222dc69a874b1b0d00ae3bc83b90a92150c0eb802b1c22372470d80570bfe3bbc11085dd1c1238641c1835e8057016419485e30bfe399c6ed90ab1056406c83788b708b600aa1afc453212d0ca602c87790eee075c11085b50b6e1774194841d08460d7c3a444239bb63a043ad88d686bf17a402c87770a92153428b87410e96235c30d8dcf1bb20d7c45c441d8652390413f8e6487071f6c1afd0671b690ca622d84511c8100ae0038087208e35b40158e81052619bc6de42c58b721a8c30b42a7889e115471e42979c721d54744428f892238f2130c7530ebe38ca12dc5ff0a2a1d22110c7790eee075c2ef85b48423138c20e420589c6171c37d42038bd2186a0f4c5e90ff904ae25380d10255078e1f385710f7505861e7865b040104ae2b885571175029632180a50be618fa08ec3db0aca4002086c863010b201c47c88e91bd9020e00687650ece021411b8083021a0474130825b1f363ebc7b685c709c64c6a08ec76701060434042811d04b21144751411d84b23e6a086c74b0ece1d9400680850106043411b84470be604747ef8fd704c613a47588f79005a239420f83471ead047622388e5010a04ac12f811c82571d9c3b2808508a2098c762411d8e961d9c006808509c6114411b812b063e04741318e9282571d9c04282631d39043611b8447093e0584130825b0b1a2394281810d08923f7c7bc812b1eae21341a3805f00f642dc20f410d88923e6a041c0850ece020c08681e303d2111c472820304b63874233420388ae3a8c86882c483d309647d341e3821a020c04287650ece07a40f182031cb637fc22b82611a9d080e3b38765010604340f481e3010a080c22b825f0009080e08684670ece1d9404181e903c6021412f8e9c823b0d1c1c2884d023a406c45841e99fe63a0c22b84671d89078e00687670106043422388e503d20d1c0428237006a1d2c18f85c903c610cc2708385023b213c42688dd203604720f4cf631bba115c2338e9283c7009c20f410d8106111c00680350eca17cc3b383a50eee1de47428e5d0b6a115c0eb81d9249e35447018e1f0b1a239418f87391bbe0d1c4c14083806a17cc3b384770926043404183ad074a1ddc1db87791b3612442da8e7f03ae076423a829f1c06387c1638e7905020aac4a74083821a111c4728085046e00343b285f30ece1d2c0418e831bba06941628e1d03c6098c6a741e3868e00a420f84e91bfd069602680430321020e22381a5058a020a0d2c467088e2394868410d88ee02143b3810d04b23b3a086c4770ece003422388e51d9235bc3b28ed91ae2021411b874b04120d1c0418027009e107c7664083891e239401a87650be610cc23a84731f22406476f801d0922020a042c085021a01340218447233504d691f823f04723a72086c085002e00d42f984470c7e1d9c09a81610b1a1cc42888e1304e612742da810d0d8609dc00981bd05dd04d601a85f3088e187a042c0350be6111c31f8767010a04d4365816182c23ac42248eb882c3115c2288fd6826b111c042813508ae00d421985670be618fc00687650ece1d2c49486c31cba3fcc24588e5058a012c8df8fa7260a001411f841e826b00d421985670be618fc00687650ece1d2c7628d51058a23947518e9300be0d1c49481a70d72122c761804b0bda3a7418f8239070a35d487d4085810a) (q (ReplayFast.packedGroup 6 0x42400080291ce23d3412d8db70e961fb2014d0b9209600a21c0c21d00020e04090c46502423a9a12dc5dd04b511361c18e2e8897250c3738b3e88471af41c1441d96722cc43798b1887071de415f85fc870338b41258d4086bf0874730435388261ec214bc23f21c9096e00087770eea3d34923871e8443393c86f8e84822300042a18487022212120b4c0010a8605a430a84870d8212320d8c5430a9a348a0b4c5430cf21b2c2454109888e00042a1816903623a9c0848123022b0454245421980023a9c0978e410246087a0b4c169025e116c7208219043f00042a1885b0096122a10cc45b025e05a4720854903ae150c3bc83b90bbe3bbc73381271c2200041ab83111c5208fc1c0420786922c9a0d8c169025e111c0008d3d1a6a18541ab8f7f0362182c2dc85bb0c0e18246a08d490cf21c545a841b183ae05a469a85df024e34b42a485430ef20ee47778d4d00020d5c188812f1a7a115469c81b1118e2084698875504820d241c241b1844217ec6a280010c2a09ec0978d3d08ea3504211911482d3113c09784470002114469e8ea702461124729412f83ae174c00141278ef21ddc975400184a6000202ec7770c021cfa023c77724ad00ae22a8d3880531d646c340018056011c000805d04be3844093874b025e399c103804f005206c40b48db2805308dc73390e5105641bc2a182df052a0b6c1498d65005208647bf848b0eda1dbc2c480768433111c6f44207825e390401782371cce4394415906f00b2114404341b18cde1db20b4c8b311a239941889152825f152409781d70a861de41dc8eee825f16842ee85df1c82016411b87790eee239428a84470e920d0c09790fb043217b41508e630d3e1aec8ed412f805e3f8a093c25f00ba0004023802b046e1de43bb81d7024e088472084150b6a16dc2ec85dd03ea3984732812f0a2a1cfa097ce1103a20eb43ba83b306c6399c2f7834921ca1d44369885118fe2e0c32c859e824f17fc000825f1c220174023802b046e15241d683b306c6399c1a490e51052208409382d505d639a436686bb1ca6398c3ab8bd3147e0aac07d8d8f1aca06c43284127846e1ddc3ba841d1cc2049c3a88e691cca1eb488b8352824f1dd463d8c7f0cb62e0c73482db0f59022e3d581c90f590176000825d04be34f2001c7790eee47ca000c0470056097411b8003011634b469a85e90b7a049c000805d1a3a04bc6a6875502d2185c211849b1a8905a645c906704ba124c76e8d38825f08dc3bb85150bfe239439f84470e964132093c25d0bd208dc3bb8169116e406c78e90fb1a9a0d0c12d408b825e000c023802b046e075c0458e0900b217a409390e5203622dc10384591c7a124472382c51c8a0876363841c840f17a447390bf0d42107472241278eee392c03d85150bfe23942db8749088e0d0c10f408b825e08dc2de84530116419c45c861d0c36080c35085e5083a385c70a84910d523832045c237025e049c22985bd011641bc45f8203040d022e11b812f024e022c103cdb51c31049e22985bd005e08dc09385e703d344c430d41278bba114c2de87790eee0ee42a4854303ae16d477785e30c3622fc8378126825f1d7c02341279c36022e02c835e80f71de41dc85490a863bbc7254007a10e436a001c2210bbe09740238779077215241d685430766075c0018d2d1dde17ec1b18d4d1a8a1d541a484231aa231f411085e304ba08dc16f86c51b42350418882c51fde22f2001c007046e011c03d85df0ef20ee42a4854303ae3bbc0018295083a36843628311052e387c4688e88800738542478002800f08dc023807b005608842fd85490bbe075c2a1877907723bbc03885b90bc604bc3aa81270c2e385c45b88bf0c92116c466906f000e022c6ad80f308ee383407c8d7f03621d1c79e412f8b7208842f18e1b1cfa016422d8261217e07a445f82ab20de365c003808b1ada03cc14980a71be9049e3aa908b21c901ee350841d0442177c3bc83b90a92150c0eb8eef0bf601ec73e86a3000501ee11085fb00f639b470b85b900b2116c3a2407b88361a8c35384971cae439423b882b1ad241bc014845b1bd1011e015825d046e34c470380471c4608842fa85fb1c5238bc09382210bf638bc2fa8e2900e2013c0eb807b116e22fc80d906f197a360c22d8dd31b5604bc01280a7000e357a03dc2210bea38a422d8df11c5a10743628e38808f1de43bb81d7008e38a42e991f2808f381c0eb802b04ba34c402c80471c6617bc11b845300f617ec717844d1ed2049e35086a3083a38b203dc5bd0bde0974698802f082a01640e882370ef21ddc0eb85b50bb217740fc8e2d1c62081c36988b9116e22bc833901b0c923b7410e8e2f1c4a0a8435e869e808f08dc3bc8777077215242a188e50a2a17fc77784470e921cfc2db862f06861d2c10f8e288057097411b83ad07660d8412f802b1a62381c71480590bd2011c7198383024e388c22585bd0eee3da430d86a10e96107481f807b1c59113602c844b917e41bc1af438388a6388c093c5ff0441011e12e802b1a62381c02c8dcd04be38a411b908f1056406c83788b7008e116c0938e310cde43746d5404784be00ac7148e07046e3734847901b116e17a412e8d31052a011c71684592101081e3bb87750b7a114c30d81270e960d4c718404784be00ac7148e07046e) (ReplayFast.packedGroup 6 0x387c72785d1024d05a62e7800302463a240328d511c72020408480011c06076470f834911a2266c18e84511b86164c7274123810238e40008e030ef21ddc1d283b30be6045401a8765010616d47428339063e261a084ce390e96088408a87571d110206091822100ca35440918e690102076409380011c0638e401682450686042474285db1c9e114c47983ad076605ec1b2873919b5048e04081d9024e38e40008e0300ca3544122802d0b9e17447428e4f0552207c8498db481030eb41d9836311ca0d82023c3ad0766011c039807106c1011e0398053003a38e43bc83b90a92150c70f80811d1201c40238eef1bbe00d43b885db068e39a40b38e4e810301c471c80011c0601946a88245005a387c0298f1d105641bc1a480810882377c70f80530002380c01681cf076e15241d6806d1b3606e407c8e5d092239fc16382ab12da2a745e7815f019a1f1208ac7771f61019671c80011c0604542f385ef00ca387c09182631cd217a43af844f1c9e124423a8e7f1cf21834162412380ce17bc08a81231c72000470183a50eea0ecc0b4809e80cb17bc08a81231c72000470183a50eea0ecc03282571e5a05a62358027007e393c6e183370b96210c18e881f163e424c0b484248bdf04540918e39000217bc70145e7822a048c71c80011c06179c2f7c237238e08e470f92a100ca165c23585fc8bcf04540918e390002380c1d283b30bce387c12b8f2d007e370c19b91228bcf045471c82090bce39a413186cb0c12029474445e78c1e38e208ace390002045430391c71cd217bc74485e70c1517be72e87790eee183c70f81d925423ee430085b51ae217bc73f85d70bca1a9c6f28e4e8c1f000470185bf0bd21d7c30d860d917222dc84a901b1bde42ac6e1818b1bbd182e0008e030b7e1d7c30d88b9212a37bc0c78dc28c0f045471c80011c061de43bb83a50a861dd41d9854d04c6181c70f82391276182474485f30b6a173c96685d11d0a13dc20e4609875a0ecc39583631dc9181e95085970bdd045672e81150892393a08ace5d0c0e098c2a180431046069c08a460788aa39a22fec543091917be2a1848a8bdb0f9c2f1c3c30ab23daa2efc4a70f7517763ba87a100160eea06dc6430be6036c31f428783c20a1a2ecc0bf227d171e24192ad0f2d12ee25d846e8b870dfc20345b980d608ec1248fa88b3f092c1238e9c8b371e9c319876e8b2b00046f584e31bf516461e1858f87ca10122c6c0c5211114ce8ab8fd88a370f6c7fe4515890e12242b586828a230db41df92b31eed078e2ac83c303c514261ba840689d30fdc76544e587ba19dc3c84497860611b2247c5690f4219dc89744738f422282236c70f07b60cea232c7b30011118e1e590331b9511762b484f888b30fbc1b0444b82b6400a210c7151de50e061e1901486bf1c9c3b8432985fa23f2147c57107d63a6a12dc30307b23f2a10fc1d303aa1f5a095c3ed0255087637280e8836302bc4a2416989c6139407441178b9200ec08b8204825f015c016918a82431c6c9864111879e196c2ab878482131d6c20f407b80f62d2c6818611199901ee03d8b490c1a2cca03dc60f0c26332a01cc5ff2161000603d800100720d5c2ef87770eea08747a684b102121d2c38f811108ee087c11081690361042608481118072177c027842720e90426090811104b612c410e800100720d5c0848f7f0e2a2cdc10f8e908223044412d800100720d5c18885df0ef20ee42a4854303ae04bc0938eef1a7a38444688e6684b7048412d812f1c51096e000803906ae08742ef810903ae34c4093845d1c0e3dfc1218715166d088671c875f1cd1087e3ba86cd0f55087601c821d009e177c83a421d800200e41ab83a507663a6210cc3d12066469a0d8c1b10c85044601c841b08c2086203dc21f007300e424f811080ab0af49774039822201ec01c812f024234f201cc07b022204bc72080391c5208fc708812f03ae049c2ee8e651c5204246da84e30eba21d4848852f0a06494201cc07b025e3904088821d005e170c0978109000238a402a8e1100b237a413f87db1cca419c2ee8f4d084200e42c88ec680ab04bc084800103ae469409382bd0bba363c732805504fd01ee03d8221051e391a110c07b022208840908328844301ec088821d0b7204243bc87770a8615340eb84911c5e096c2da85dd09ee092c0848e2f005e1d7c0eb87770ef216e412d85b50bba39ec4ce857f09c600043ba82210d4239fc0148b410bd2196c70b87b116060b2c8d2425b8c0617fc70b84731cf9088608480010ef21ddc0eb82210bba3d342da8db90bc63dba110ce2f1cf636d43af90e084231d643af8e3080f7044409085e5043a1a8c108825b20ce088410e85b90212075c1af824b0c3222dc80d83811c921774093807b052e38221c0c109005e1ad21afc0011c4638c44368f4d1b550886088821d0d461794090821104b6419c3248109000208846da8e2284431b942dc86050eea092c3ad822116a62d5c366877084431b942a6854309ee419c11086cd128e112a12dc5e50d4619242dc8109000222e446786191be2092c12d8e06842308742dc81091a62084445c90cc842334d410e85b90212000483384211a3216442ee82111a91096e3a391a482430004090421d825e0d7c2488001043a391473685e50242350401783811c8a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c5a040c0030c0a000402b82650101015e023854300ae1b14366808705be0bac06d848b021300f47af40db808e015c2a491d6810f015c02386cd0006021c153811f008613c2043c00301032cec02cc001010201646f340818002091c1208de280af000c0238081031a021c02c80571c0e37243af80db031e369a06dc7751bde0c7488f881d07fa20843d683850ec6088202bc3b3010e01640008777074a1dd42f480db1b9a063c19b8dab00ae176c3908763069e38ca02bcdab00020ecc1d283370a861dd42a68e2309f2015c3f640db81b604240c78d9e82131d7c3ba8def063a447c40e83fd10421eb41c287630692376a06dc75f0b7e1dd41a3805f2156235c412882908aa42544108def070e0ff43d880db0b2612c46d740db8eea048c153408780020e941d98de71bc61d7c1208087066e164c0c58deb1b8e16f42278e96810f00046f18de7010e06346e340878bd2090400087770eea0d1c02f81671bd6164c2ed8da30e423ef43b185071bf902060018001022e02046f38de30ebe09042f4808706a6062c6e3834700be42ac0b388d7203637ac22a88b7000a185c24884751bf21a8c6fb40878002379c6f182410ebe021c6e383472091021e0008de70ebe37ec1d983a5067218142a1854d031613ec6d184e7187623943b64081831a000c023808100b2045c10880871c62381c10188b9212a046c0c78daa810f08440b485490102016408b800107660e9419c86050ef20ee42a1877508261eb43d8876d0afe0da428180871c32383418f8165130e30bc7048eef0d52175c70a4087840642d445e40818eea048c084818f08aa39647128dd10fbe36ba02cc247047a381a001c04703de1b2400182630c861da402c818f06a501660f780470d92000c13186430ed2150c2a680590ba2010c7c0843280b30ecc0f780470d92000c13186430ece1da402c8001074a0ce42a1854d09ee30fc1d983ad06c600041d283390b2a02042718e311c32021c740408187660eb41b18e231c12021c725405984c6150c2fb92a10b2e18fc2e8848c800707bc02386c900020e942a18775076615340018d311a52016432180db0ed2353419c8d49063e04542fb85970c7e35042e884f71a6a138c0408c3c822b35340008d291a620eb41d98d2d06c6021e11c918480b31b2412c80591a9217d415240599a5a00046948d310ef21ddc1d283ad07661b943ae831f0672016408a8d4c80b31cac1a483631306081460e400383de011c0d38259046e00040438003084601646fd40038002378c6f383b7075a0ecc22b8451000a37ac24984910ba204540018d7b058e37e41b18dfd05560d244b540598002378c02c827f1bd617440008de31bce0eb41d9811500060d8c6fe83491335021e0f78047034e096411b802d083a108c08a8297010e38cc1548e1a810f00b408a82970bea00041d983a50672021c3ab8207063e234214bce311c323a046f48f01052d04561d683b311ca0d8408a42079c320c7c0b289871c1217440014087805a1b247188e0700b2081c3ed8086840f17243bc87770eea419c84a90b91dc6388c13d85d1040e16d471689bd0cb62702154c2a9103637a2211c1ef008e1b243ba8769011510760f780470d921dd404586c90bea0a940d382590ef21ddc2a485430a9a1d9c31780031e32005c6c585030a2e1074219818909f5107621184511c92392c2808e08834f1b2420e849f0a8613cc0d38484883b00043ba841d0246001220ec6c909e610743ba82450246389220ec6c90c861da400083b3074a0ce43ba841d024639649678e3c883b15342a184f70eea38c420e84239c461144698435380020d4c6f38dfb0642368a1a9cdbb063e0c8c6d542078b9a081a1a5ccdd186a410466042bfa0822b32110c34b1c35081e35f8682840b189482b41158ece04520f7c0011be638a402383ad076607bc69e8245040a099470882071cce0d8c1a48b28840f38440008df3005a38a41228777075a0ecc47285ff1baa0d841a387410e961d8c20f8e64840b00046f98d3d005a38a412281d9040a3754103812f0fb6419c84a82a91cca049c0008df30bb6280472042079a7a05a422b8e52840b07640008df31a7a00b47148245039e0e941d988e5024e399c2db8757040a114422b8e411ca6176c2eb8423067239943b68e611cc60c7c15486d3132217ac3249186840b399c7148757000237cc1d283b3040a39042ed83391cca1db418f8c30840b00046f98245224e06246d941ef800237cc7148047074a0ecc0b4818f031a0cdc6d9831d03de015612b8fb900a907be6ea8e29075a0ecc1b08e11068e307a0b4c77502471b342c48352822f00042df85bb1bf500ae22d802a80ab01548d2410988aa3832040c6d30b921d3c1028c3b11c218a43e58c390cb607ba032c5db024d015e3a58722808f00047018e3900ca354412280470102042408b8e690b7e048c4728ddf08b6015c09788d720de387c45f8f2b0c36179415f8e7e8247045c744876f022e39a4040810900ca3544091816903b2049c77688530baa0afc16a845b1cf239fc3518cd282d3042471c80011c0635441228e1f04ca081a091c1171cd202040848e390002380c0328d51074a0ecc7428339063e116c61841178102042471c80011c0601946a88245074a0ecc0918e8902d23a1419c876b063e1b4c4c788d1022e) (ReplayFast.packedGroup 6 0x7640e681dd10c2218c40388f9200a29fc8e691a7028604fc37886e906360a8c0dd8c2b1226267c8b380b107c6255c42a864d0592084c4b8420f86f209b410790612009083e1bc9041120e1dcc1e181d9039a07740eb8143027e18347b9831b080e2184431880711f229fc8d382a3037630ac489899f22ce02c41f188550c9a083a151d00f120e073449583e70ae218240d7885500be0a8c050827d1c7518361bc832314be4732136c1d903ae3d9c7988f94841f082c107826c8c0f01a44f0898b0bfb41044e545ef815e42222dfc6e50bdd16ee6358807072621da280c9ed131e41044e640698c1a16fc03489f30b760f9c28045bb8abe169c2d987210786101434988630b76201c2fe45bf93e60764034860d0b7e0e7496881bf0c0e18760eb81eb8abe0f0c20281eb0d25186e2ae90088c330f0c8d445bd87b216f230bca5f11390aee0ee81d7057507ae372886303d60cf2034c0690c1b0b144f981bf089a138c2af89e91f1216f41ec8966867f383c4b341c193e6268c4b3891d07c64a647074069867e16cc2d6873f13e627bc0e089ef03b207740eb837b06c601a44ca41c18abe076c0eb81c112ce185c40388f914fe469c44c80af0caa18344ca46178786218c8bd85008383157c1e18117123a185c431917b038224b230bc55f03ae201c47c91ed1bda226409e86e5067a265219fc3c303ba075c4f989dd134627bc30783e30a1235f443088630dca1bb48078807132a3ddc8f6892d027a0cfc1ec89671c1e070448e4611815e2882307c9a306ea27ba306c3d9053d182e1e28d470f0518262b891c880d30e74034460787ce0f8c49345fda3da17be09e93108bd710d426f45e98aae1a4a2f3c80722cd17261e7865b094208022dfc1dd03ae01a619b815500d116f60ee81d723860ce22ddc5bb13da264c37789d08b7716ec4c486eb131d0dbe1b78f748b771bb437989cc87e70fcc1eb903c8b6f051c49a44258aee1092256c36d080d0b160e482c513e612b40df892d136a0f9c1e58597880a1656431852f900e23e402c451391f2201c1e5852d206114060df892c89e31e9469f44e38f4a2632256c2c5132607240df8985124a0f0c2af83e7095a29fc0578a210caa0812256d01d124911660ec81dd08b111ae2bb88e2889b0f9c49644258f4a238a211c01700424aa4064441d813a48da1c3cd55063a355a1c2c9b506da268a1a7c36f06f226621a4c17b06a90d1e3869018858b1e6c4c642ab9c7240f2154c1d903ae0aa418e8dc5068e3782154cda5068e3672153c92501a225a2152c7b320d10a5e05b8930850302dc4b0427f86da4b0a130c71b228109661118b7e84930f9c8d492f0846712d4245422d8eea06620bfc4db02fe145a110d2b50f0d08462b892f0840f02dc9179166840b0f1488d42038ad61c5c3ba81930afa42bc26a849d0406045427687968407127408a925a83df201c47c867283d704f440a41e9a01e400a0d3c565031712dc1194169900e23e48f6902f0f0505960048914825f025c0488024824718543ee848882370cf430a929c822f41848ae41158c9e17ec2da40db891236840024087878a382a040d1ed11ea29fa032c80511ee016653f91a7015e1954510405787661dd41d28001066e1c9a02ac16d02ee1762023c6c30fd100b60338461088a0664778402b808a144a014c2d105aa1ec2001c0030ef2015c0ec80290056098401c8210805700b411b802900ae000c302802b008e418c3b6404783b20192015c02b19b500ee87e8365045900b6014805703b2049c2ed802b0006084400083b3074a0ce4302802d0eda30c41a9854d11e615240c48516805b000c014805703b2049c2ed821100020ecc1d283390056011c61a88e511e6076409385db0bae00ec02a88bf20de00b46ec831f1b9900b61a9802d00b20c7c0c78d4880b30d4c0c78d30805b00b4846405583b2049c2db861b0c3a17943508055063e113202ac6a1070639ea01dc0010a061dd46f38df71bf600ec2978893117e12b430e8df90d420e0a01dc6f319b21ce4633841306da323a014c02b00ae000c0238001007637ac0008de70ebe076409385b7010234a4125802f005244c430e402980021a841c18df90bca1a8c0148df70baa37ea01dc05703b2049c0158003008e1dd4040805500b21a841c1803b1c8e1a9c0918e3c8077091c3af803b02ca16dc04385d51cf617940f440878a86021c2498484810f15243ba8123093901660ec812701020154123875f0b6e187445c88bf20ce42548378def00b200ec77440599a6a36b409781891b9d01562db8e231a6200ec1248055010e1aec02c4087807601542db838300b338bc2f2913280ab1a841c18e2f0bca1a8c0148e2d0baa38c2015c0570006011c015845b089e020469a402b808e000c02b845b00b2021c02a802a810f12440408d4480b3076409385d708b601640408d4080b3179422d808700b21b941088001010200ac6948247058a22e484a81eb08ee3462043c0810229016622d805901031dd4091805480b307646a4844f00ca34d202bc0030c0a00041db83a50766016402b8265010200ac06d8115010e116c6948d49089e34d42c9847508ee0cdc6908d411a320a7c18e82811601045622d8d3081b7116c696408780020ecc1d286e5067218141328059075a116c694831f022a23941b08d25068e)) (q (ReplayFast.packedGroup 6 0xaec4d18023039a0bdc15d802d03861ec48d18165136a27cc2f781dd0aae1a4c3728dd70bde0f142ab897f123a27a44ca85df070a0a442b78e39036d070e01181c285770d6415d81d903ba45921acc02d0826102c20682db08b207640c681d703120a8c1ac903d12120e1c49a435983b2075c2a680031c72370c94281350b6e275215dc1bf0b6216b42c181cd805a0b8c01189b512fe27cc1ad8863100e23e453f91ed1bda469c057813d0dca195415d82150399083e2a18545207900b648e820f081a102c2098023002e00840168359207a032427f8d6e86b3253c4be85b10b4e076470f86291c7208e449982e90d064a4c4bb402d805a16cc2d385b10b5a0d6410784130816103426381d901a21874155903d0a92000c70f8629095e08e424e892105d21a7a30ec923002e008406480b71add131e6cc8d9b2079083e01680230396070e03489b4805b005c010820f0d6a00b40e182f5121a25544d580c90ac6131c48786550915070e0c980170042104c205840d038640f406489150c3a256a016c20f005a1ad60c98023002e008448c89b112ca104c205840d207a032430ec0b71ae100b62bf801700420324016820f0c3a005c01080c90b4e06f417782f512aa46ec48786e50caa12cc10a8489086626a48ed86eb135d18760de890c841f24744bf820f0ab2402c4b3420f804601a4280891512e646dc4ad402da216104c17a86cd0d8a1aec8d180230d6a083c0168918841f008c20982f50d761b1436686b50bde083c30e82151225083e011841305ea1aec36286cd0d6a468c016c5ad0b4e122c24482150a8600b410781cc8d6b15f48d185ad0b4e24348b0848b091206d42a1802d207a083c1ef42ab8826102c20682aa8d67129c0b046a9a01e084214bc931052e196c76b461d878a101443188f91b96187448546a78aae0812011c02312390bce1fc82f28d4b408485946a3a3762b52347c79d07ae3bd2339c12900b61eda050c05b01423f022f8c309226d0e262fa819925d90d96094838886171ccc185836481071354857402f8ed6020c3b84007805e001a2e9c5f10ba6097c83f46618e72306a1a7c5671f05015e3bb8056825b0d3c09646538d662aea1a3c569068d05fe2bd817e8c9f0fbc5bf412187b60482326c56b0e2d0ed61d483b4824f076409346498cda3c3a314c0011c05187e1e392b4869b0fa41a6439387264992115c5ad0455183e2818f848c1b0fdc91e460787ca4552139ce1304e512561d884948bfb0a5438c438d857a494a189c38d062517762d691f88a970f3c8ef43b5876e0ed225dc427013612ea211c4b50332065c0ca84410bb200942178ee687e712d443843638946129c59a4327861205b47ad42f38eea4ac2140c36d05fa0c9a0dbc60d13b903d61e183e70ae2078c20280f7202502261e181472175008e1b180f30eea008c1ee8089207a468c20992a88113102c01183dd03b6075c303860f036a0fe42d885ad07c206dc179869f050217f401183dd06c603cc05783f30ad61a0407a879505ee328403a809d02061fc443388c101110fce1b180f30f66108a179c02307ba03cc0ed81d70cee0a7c8eb8422854f0efc2ef402381e6005c01080c90045083e31b805081eb16143cb87690f65008e01189b501ea083c15382a987c6268a153c02306c6478c3ba80f323460a9c81e83bd050203d42028863100e0aa417c82f307e6063469543f3894e101443387cf03b2076c0eb82650c0a1abc34291b885e7459c4ae42a9804603cc8f182f4854f008c8f180f507f203cc17a428186c6279207ac0230c1d02264d485251349008e3ba83d70816104c81e800b00460b4414b8d6e804703cc1f9840b08261dd41eb903d001615ac3c992350bba169c0ec801705e6008c0c7818d04c60274044845901ea0a043a592c108663b9c24f854b0c3e0aa44a882a71295187e7028da91c4e2004710454b816e254a1c3cdbf1bfe0c7471a4281811203cc933854b0a9e169c2d9872520f2364414088ef01ee396a07ac0f324ce075c6ae8d53070e0a9a011c0f3246a0bcc1f9926707ae161432a800b0ad61e4c06b8d61194211d425785ad0b4e005c01181d70c761d2c960870f0eca056430f80f51af236146b98d8108a2449a30fc1d903ae35746ac8d6b070e2342307c363213d18262ac900a8bbb0d8c07981db03ba104c1eb840b02ca0ba42ee8940869f0d3c4c28373130502260ee81d7011117be1f2897e86c726343d189b5037e1e7c07985b10b5a0d8c2c1c69f24ce350a1b1c1bf089a160c2c486090b5a169c00b85b3125a401c1e1886110c6403c40383630e82268c3078f7713ba187c85989d5086a157421985ef033d187e0ad818d035a06a429a819f01ee03d475243638b5a07642d981dd07ea187c0bd873f06c5187e0ec81dd1eb518360cc89d48c13047416243f383261dd41f946078d020a7a2fec49f0939140603489e087ab07641ea84130816387c70e903c854707740eb83d9066d07364ca81cd00d20a8c2fe89e08547140429389d4839b169c2d987270c0e27cc0e6899484db0f0c1f38213821a10120e6c023002e05640e6420f83b2077461541cda08207640ee820f127a0734296836d1026267c1a48c2b139224ac28f9003231e26ea0e6d041041e24f41e181d903ba09b40e6917b251a24ac615899e839b410448387730786) (q (ReplayFast.packedGroup 6 0x1dcc1e8853d10ae14044078901114a067c6f687850b0202bc4748655093e3b844eb412d8d8216dc2b4812d00b215c439689f10a56271439588a1132e0f242b480590ab2105420c8417033a2014403885910c60e5c7268dc1223a13d488289b68e5b1b044508997079204b402c92c1068e26dc09e83e7217516de360812d0eea01642b885590e5a16dc4f883470f3204f44f5819d0e7e0a2a2dbc12d00b214ac2db473f80b2129c1c2891e8e5b15a41e48261132d1c6602c871913e11b06096805913ae16f629285b7886a2712096c12d07231b0402c412d8e5a27c402c85710ab2106420b92c1025a14f42808817101e22942c089b713be16f41e183e7200a147c0ad85b7027a27142d8891e825b01644ef851f07220e5c38692c100b226dc4e2812d1ce51cde24f87c68e5f148402c472d80b214844ef472b827a45ba392c71524ed1c8602c856f13bd1c6629389d683af45345cd870f03ae1cd43b547178e6a1cc401b46fb815e1be632a823284771dd40c9910d0966478c2b586750aa2121426c84db009208e411d46a5815e478a1aac17b06aa486c352469f8832105c34f405980b2279a1b8c2fd06e231aa37bc67d0f2d1bd62b386908dcf025418a808f00491b5626287c68da712bc73746cb90263dda360c9df0a32275a35ec43703991ae632a86a68d6b42bc26b820a8b5b019c9718ef080b301642d6469fa3da157c44a40d1837a24ba02cc0d100b227122dfc8f9100e47b42df8dec80b30164068856300061a7c348852913ad1a7e02c852313bd1a4689484d3032e0654220868f83b2464401246838e3620b2332c0030709198e024901e8c531594212461d8f3e34fa306c0030aa117be3cd92a880b306fc4f88059200e24ba02cc86311f2201c4c6879b00b227d22f0d03706f6297a2dac3032455034606881bf125d06c6737865503621f1a068c5b501a215944db87a30315034606885d9086a277a2ecc573070103460e3891f01a2260406585b50aca062c3cd89f1096e10d46a189df086e1a6c2ec851d13ad17662138e6f024a19ec72f81148b970f148bd45bd835a0f9c4db45b58b6a27d22dcc6eb0d2516de20c84170a7a205c40781af01ee067a2dac5ad0b67165480345b1813606422d6c1c9136d169e1e98f06800f172c22880068b070c0c92481dd11b115262fb80368373038c0dc453380a229ba28ad06d046908fe7e48ebd047e3ea2289cce91a1641046254501882e106441a44ff9ce613f48748f49085a135478c44c787a2080225fc5670e1a13dc92d84d508b319a401b445380da362a226cf71181104c60988c4719ca1bcc68344238ae22b8a206c5810ae22bf42938ae2881720b43d843d5894e0e3a0f6c323244a07b21c3c5410915005e00b868e870b005c2114203802e080a097c017025d015600b8054822b005c08a4365802e176201cc017007109ce00b827286b3005c799433f802e1cba162c01725890aee00b8f248557005c81342a9802e3bba0bec01702f90a8e00b87f4852f005c3064291802e49ea11ec0170d2108ee00b91e08473005c7094235802e08d2107c0172179082e00b917081c7005c07141dd802e38aa0edc0172339076600b907a83af005c33141cd802e19920e0c01722d9049600b87c2806f005c2da4025802e0092016c6330865008e2b587ee803b139c01b8364802f005c2d885a70046049408c802d05ba145400b802d023e070400b802d0b62008c169810f024a16b400e869f1119070e7ec85331fd2114c75c41c188be3282016c02d129906de2af8204825b04f485d402d802e047c00b8125002e043c011812d005a08dc2d885ad03b2075c0db88a70a7e121c2798e94836f008c0968017005a104c0db81c70f621dd481e878d0f1608ca0dbc1d903ae2422096c1d703b204b409ac1351f2e3dd411d8eaa82cb14fc28d412d823e005a035c2391f5101a67e48f97047a3dd2011c023005b046400b402380d601a40168017097e07640eb811f0046008411986b90a7d01ae00b84bf005a1aec29f86c5023208ca034c01705d62532016c10f002d008e0ec81d70d8a1b0c010c5b900d63db41218f86802f00b400b82d7136a00b400b86990046113448e8021078a0b3c2028863100e0cfa011c1d903b60fe48dc4021804627ca00bc02313e624740db80690afe072c09689e902ca008c01685b10b4e076400b801d03ae0084209840b081a0b2c0e1820f0d06032414b81350bc2027a0dbc1bd025a26d20b2c02d05a226d2096c06907fa15fc016802303ba072c09682f92402075c0b28995055207aa0b2c3fd070a0702096c02300d215fc1fe81cb005a075c16487b1235616f44ca812d0a264682034c02300d2104c3d880690826008c0b28501136105962098023036e104c01187ad0b7a0b12034c02302ca072401681cd05920a4410582a30556075c6ff85b10b5a169c2d990f700d20b143908995136226bc3768f8e855700b42d885ad1e220b046a1420b805a0b2401181c904150a8e0b281c9005a073416481d903ba075c1558f97026a06340c78f5b054604b2155c02d039a0b2411c823b047a16b42d38fc91d5618f40c782a305890a4601181d90c52387c10582391c71082e0348938839b008c0e481b780d225544d6890d1cd626c2016c02d036e0b6c15d83d512fe253410589a28387104c71a82aa836f) (ReplayFast.packedGroup 6 0x416c7be90d08e1715fc8c446f787ba1c2c37b432986da0ca2411cc35028e33023f2c7e501820092305c3750c1520862b888ba903f0a4c002481d97c2149c5ec481b94f6149c53148178a82451240aca5114fa29ec58d8a62900327e429389fa8cff19fc33680368fcb1f94012424b849608fa3fec44f1fd11fd600092448fdf082c26d8f7a8c5b188c316803683730fe40dc47ed89a60aac38b842d26491f9678f909c8fc305ec8a347a199da149466b477d9582149c563474789a6159c62f47458a4e326a304c5dd255204aa2fdc1bd04fd1776209827e8b77088c92644ff8cd20772204c37b0b7634ba13fca6904fe3294204812b0bba1d143a3872d15d62ed41e19009200e182429a8863202a201c065819b1a8604f42fd869b024a13fa3a2c0b71769177639684b10aee15943ba882d0d02288424280af018e03042ed87470e0a0cc40ca83c3080a218c403874504ee177401b474595d61d1429a91fa8e8f1cb41e1840510c6338c40391ee8c1302dc1e18747180a402493686070a6e218c32a8807254a066c18b8c428bc7006c2224409837e09fe13f8cf4847b3b6c11e427f83961024652827f14d2345c60286091769102613f812b194a0b3c3a386750ad61fac05785e284ff09fc67a431790720efc1f28269062e4ada13fccfb025629a4253877d04fe2ed4253855901ea10248048aeb01964a9c3d0427f87ba1f842b592a90d0220b43d9879526161b946718c4301ea09fc57591ab18e11f861ee874725521a0441687b30f2a1c3c62183bf080a218c403832519c51df60958a6922d215641c78581171a22941ee880725521a0441687b30f2a1c3c64983251845079e0f281e70ef91f7e1c682c68fb7032c95347d98dba3c8a33ec67d0cd600da3e5c4a70ab21eda3acc6010e9108ae1e4819e8257340409581c904551d462d28ef88e57176c83240a58ed600bc05287708b2f1954298422b825632941e281bf0e5a165a095c22b07fa04aa115ccf5039632943958a6904560b3c3a891ab0f4108ae652872b14d21ec41158bb51cd633ea115c26f0f960fe41e280ef235634ac3d0818902d61a9c2f484050caa1b94431875904ee201c87484fd14fe1354217842d015e08ac01b47cb94d20f148d587a10bd2101437288670ed61dc43e791130c0a1a1467d84a70d5d1cae67a812b0e56072c53487cb0e8e1d423e5c7470f960f142028863100e29fc05786a70caa0854671904118851f2e1e2840510c6201c53f80af0d4e19542f487cb042a1d623e5c6a70caa0f142028863217604f42f486e507b2201c53f80af23a647046b38305060e1fac11c820b096614fa395c12b14d21cac3a883e517fe39ac5b147518aae40245da472b82561d443958c430bc233fa3a8c12b0f621d44431880711f247b48e6813d0dca139c6718e730f9300bc664472b980a0f141ad83e510c617a435390bb0dca195409e872a8d5319fc38f412b8256329416b8cf514d20b2c0de86a90aae4bcc2c088a5100e383c5da477d8eb61df2354c4a719f5179e68b81ca825704ac65287c9037a33d453482e30bce2a7c6008b630ae2149c5f9890f071e1954295849f1cde2fa22f3c55725e61aa424f84a30f96149c3ec82111026179c5da47d995b206c456747cb95ce1f2c5d847d58966223c77047c999ea29a40de87c88f971efc10847c985c64bcc3e48b6323760e3c37284a3261e2fa23e4c5570f92128c35447c987a2155c3e482111026201c47c91670f062e5c372930e8f932b3c5489255261d1aa62c0838f11461aa454847c589460e3a2c1c3d903260c0c0b983f7254e47a41628582825729a465281bd02551f0e97887bfa182459a125c24b25211ede2b887d5042104ae67a812b15d51e8e21484848f430f8c638472d87ce2baa339c72d0865016602c867281430164050408180b202023c6c0590f911e1e02c87be801f0164007478180b21eda3bfc05910f51df602c887c8ebf0164456475b80b21f1212ac05904a91d6667f86eb19c51d565108f9921111d4e87a84d7041d187e47c87730c3e1e023a8c35b18091d1e1f28c048a5b2294455852d21a517b624f81b081eb03d42f64745980a0924652412b9a0230140958cfa86df07841b7473f913a40946994737900e47ec057872f8ad620b434085510db214c424583310bb641d4396c01509bd1cae4038a7f015e415417b47218e360f6c44f820b04051c6695592a88d830f943dd469f8cee15f43ba8193105a15ac8f184b325923b6c2ed8331018e09cc21b84328b7b218c04345958b2a0d6a27ac05b01a6201c27a45b790c223dc20185018eba473227ac05907a2157c8f6819f025200c48a744178ace0d941c8c42f090d0a66057868c825b064c0cc405980b21c64096819305321dd42b483912146277a1c8c0590e5e27c214cc41713e9034637290e880b3016406889d70b7a0e42068c0d1136e0f0c02c855909ea26041f284052176218c09e8807033e02bc14c872113be1eec28f849f0f8e271214cc0d1136e0f0c1a3829913e913d60968d2b082e27d43868775025a064c02c819913be147c4e281891ce5105e0968193082e10660cc8435000504b6096892e81a304b4068441793be1c8402c85590832105c3b9869f10ae04f41c8851f120246044e24415895e06c21cbc0af0e6d04b609680590ae2156420c841713ea)))) (q (q (ReplayFast.packedGroup 6 0x3dc224cc3c3093121e6046802486fb0df41bd8b4a8503051c140487784aa465243ac14b02a20092140c6ef050121ce44d8c4a902320447bb486f8abe3e22436c2711ff503f607e802490bb4874192485ba2324b92429c37f16391d86283876088bb11740a441d583a6075442a48518ae6490a427c1fb004905a61e8816889330c941bc8498909b3f542288eb290870374012408182520202376c6ed06f63bf2415c655050d1ff613a87fc90532e1c96b8bd490430ebc1d0833a86a30d44163481781720282406c5d70bb64c4a3fec3f51e0d1fd6406915c8fdf475411c47ed886a2b4a121d0c304850cbe19787f48b770fd42dd45a787b23f6a0ebc79903ad0fbe1f785a681071ddc041451787ce145a304c0270c1116b623085ac84b30fd412c41ef87a207ba3b2c3e7239104361e8810c840f0f34103475b87ca0f9c552473587ca0f9c553472787ca0f9c551470b87ca28a223cc3db03821e4a22ec7f9001d092e1e0840084873d4408a418587923e820b7cce1033d009e1908435004e05ba035c4a11041009e01382cb086a1c2c8d280270e16090c12580030dea06f4171806b0c8606149548479093e1174753806888bb156420688a511f22a245ac87b708b9090e013818500d61c2c0de82e3234a190c12146458b3e3af22f8c62b006d13e606780cd0eb5091e114824688bb2c4c73b8b0e889f134c22e42db8b4a1912125c1bd1e69091e39e8366807f010c01f84f88483064422081d8830306042f8406b804e0b2c21a806b004e0b8c16d8185014a1d94227406b886a009c16d81850ede1ce4429873505c6092c753872700d301a40358241048e3db2125c2e305b6090e393823f847e092c75582431f2d01ae0358f868e6b06f40134731837a442a042c08510251c9e1b1855915121edc58a44798dea21c47a890c300ce3bc408a8479013d1c2e16d8026889f1dac3b785cf089d18fe38b876e889f1dbc21a843f0c7d061620980268073116c2278eac804f0614013857f00711b7e2538cb0830b10d40c292be8da332742938cb484c315a413046a9a07e0b0e16188d28d230f6446a46778a821212324c155250d171653d852b14b105be0b78a58830b009c2bf81850073159c26981cb032615ec8bb84d302aa3e8c83c803921d106162bf81850395145e1f18abe830b145c16780270b8a192468d82c5030919261e19303080906161ec830307ee061489b92f9046917164318807200a04f42ac91fb015e145c01386790966122421a8f7f0c8d145e3e085c5004e145c98183c3080a15fc3d992a90cee192228bc5171a3519de4318807200a23e429384e7239a344a324ccf10a5610d466045c5804e16d498183c3080a218c4039005027a15648fd80af004e453421f867f2046191a28bc0e501d60f6483e82c5004a07ec06391c1066e191c18386810d5113962b583588903218c2c7447f97021cd43f6447b885e11e60638488886332741928c28883f31541928cf286bf314c1928cf085e71e6495441f3a20618d493c403584de0bca013c4350afe072c01a8026806729342958a44804f0ae421a81f3004e1a7c01941f383e60c862b3843500061a420fac6771ce907ce0fa80270642059c01381f5064210d42598679059e07b40f9852506950c8636f84e50dfe10fc13941f5857207d40c9841884bf28ac5239041149d07d6013879902ce009c3cc81f503db07b464e41f5886a1e641a584b30cf20b3c29281f38696128c2ac8c3f17fa33cc1f292dd0d260c8419192f5000a02bc96c41ed9852410465b416782ce298a096c0030de9009e01384350afe072c01ac0030259009e21a8027006a19c20b3ca39208229f201ac435006a4aa4013816702df149453140358afe00d40e5416794a628b48208a56806b05d42bf816e80670d2c295852519e1009e2bf81cb086a110421f80350e161fbc9548027104a05fc01985a5222218ec219834b02ce124c0c781c282cf04f43fd83e125ba3212019c441004e20940bf843500061f040c9843f0fde4aa401a87230cfe059c249874106960fdc18484a31fe614ac863834309123dfc17b80051da608dc019841f1f85059e68d8740804f1f040c98435000610fc01a870b0fde4aa42bc80c70a2e142c82f81670b4a1b4439d90c30c76214c0f98493004e11fc1a584a30ffa3f5a013c0270e4612247bf8043009a00841a584a31fda3d0c0028ff30a5614942e281ec83e7031c0f984790a7d059e063843f0cfe10c40f940358afe072c2bf87ef0e16205c21a8003088210fc95485790f8220940bf840b0e721cc479581f508f6120412f92a90936192401b80350696128c7b18fa7237e3f0c7eb8fe900be059a12fc17f0e621f0429f8f510e4e00bc1a541f5887e1104412817f0e6219fc3e084352552097c244849303ea1fea12fd01f086600d43b841f5873a0ea414f82f704be07d41af482584161f9240bc43f018e145c398867f0862072c0f9c7c103e61fea218c67f018e124c24d84890c9210c401b41f3873a0ea414f81f305ed145e0638579102e145c41484d9086219fc01b848b092219223f7c57f0e1605bc3d9440b832a49ba0b7c43f0af2102c28b84d90cfe153c40b816f086a110400188250fca083c24987ef1e7a122a412c8250395102e3b1840a9053205c28b848d09b219fa412c0c70af2064c3d88681105a) (ReplayFast.packedGroup 6 0x1a84288c3fd05e90c065e2916714f90bfe17f8bcb0602160c275c6092606305c1e285570ade1eec353851f0a32127c32a8bf11cde2ff2180cc111452305c180812b16d2243c28f85190caa2fc41a78bfc8603155c2da930320122da217fc2ff0c120c042758a3889eb1ccc41344eb87ca31543de86a7093e128c32a8519187e39bc61a44d18e2a0a2498687710ed60c1c7a7430186020bfc2ac860914fa0fcc1e286090ade0f943dd84ab8a3e127c0d88a5886030bfc30483d904f60c042558d1086030f6413d830109570d6c43188070aae0f942b783c50a321a4c35385c110d221843b992dd1ace47ec17d80b501622154135865f1186231c41987f910ae13440a443018cf2147c28c8cdd069e33ca139c57d032605548e58715113e020c8e98825088609ca17fc2ff14720bfc1808a7687e71464531430194fa0f9435386550ab2286c2028863100e0ff425991fb03d602bc10a848914c63dfc28c843504fd0bfe17f83fd1f42163c431880722ce2dea17fc2ff0786163c43188071a22383c5df42ff8786163c431880705fe04ac28c85592016401428f8bad027a3bfc5d042ff8786163c431880707ca1d1c2ac900b23f62f1405786a703d612cc21a865525b10ab63cc856b0a350a962b381ee8443157c3b992bd0432497497a41e78ace1a3a0d4c055029a0d9206dc2a501b632b202fc3ed04d2196c1e587730abe22744a280b3044223dc47f88131082215441d81a91f3a0ab4343830105fe152c02f868903cd0de62b38ee11e7e121a110c3cb0ee623e4110424f87ce0d6c4308863201e06bc27a81ac83cb0f9c43740db989602ac68581bb1c02036c1bc83bf059a07944318463018a23e41278ce881b7036c700837881b7036c6828e01077e101443188f91b96201c25a873f234e29fc5d2865511950de61df8318849f159c37c91a681b7312c0dd8cad05b20bac17280ab0e52380406d8b05169a093c18cd2710809093e588826901562d343b9846303ca2cf443088630ace215441c88f904120c646f640db8156342c1bc82d901560b9439481e510c623e44038e0108c6036c5d2820d9e8a1f5206dc3791c021dcc16c80ab05ca1ca40f28867105e218c41c8861107e132c35080f303c20fcc13492630c3e02bc32a86590cba036c106821f256e0c0425588830efd083610682af0bca093a25dc0150022061a24cc3df07750a9617682a48073126401c884c8933112422a84571d5d04c60988fd2807700ec1b040ab8156106e06286810ad608ca055c0ab1775089e8f1844106c9030e84e8024815706ec06180ab0cea4a94674855d246a32b42b5930b1a1238041138c7906ea1a9497a4227818602ac33a92a519d2157491a8cad0ad64c2c68483030a3a33d483e817b23c602bc1b291fb044e201c606824b90c64b5a061c0ab049600b633a87990ad61e3c37f9309221a132c8f184850472030c01686ce84972eec62581c501560b64684824b18190fce16c8c0c829b0c240a68f6484970f1c0558cad06f6092c1f98862880314a464443f38d4a0c5a1bec56b096a12121b5c303259a18f491c85f30c9d0d662628e6e815707140558cac854b104c61b40ab81562eea129c3db26160a92104c2b30df60a0a0f2c401181902ae05581bb15e502ae0f283e707fa15ac1e180ab041249b4431880704a614d425a80e107e6067c34d869d015e11e41ac8d1f0f66453408a425387ce08249368861201e06bc0d68863100e02ac0f282a1078603cc4f1826119d215740ce819f049b04a40a280a0841302ac0f28c4b0eea0dac12940ab83ca0f9c2b59241041249b4430900f035a056c67a8f7718f20fd4181914705a6302412682290e1e02aa1b5c3e709320b4c5a7420987ce490c06581e5041233d4625851118f1082610483e724da2184431900f100e06b40ad8c4b07ea0c2c25a856b064a33a408c8d1f09fe1a3414888f306d508261f383fd0f6649b4430886310ce21948078807105e1f340d682d306fa312c16983f5064a33a425d815b0ad633d46848b4f0ec20784372824f0f2608241cf8360869b102c2a441e583ca0f9c2b583c30eea12d42bc840b0a92032c06e80df004a0d9424584870caa106c217804d09d6013c62583db24da218480781af181a14ec134834d220231e2275c3e70c0e14d429c8c0d19d209a4192814710162024403883b1112218c15984eb063e0ffa303c3e7035e204c403832504a5152625a83f30486110444242538dea33a20f2c3e719ea216c63c8851078633d41f3856b03ca0f6c090830304a61c3c24b930b067204f432a81df24da218c4038839033a0acc2ae826917e9094e684851d19d107961e18cf50ae60f9c62581e504a649b460684b50e1a0f9c2b5886110c6403c0d6815b062e02bc2458d1f09fe19a41b390f90a921db218bc80725fa066c29b831689ff15ac2458d1f09fd094e1f38ce91d3e0c920f2cd0919ea0f9c2b9926d10c2403c0d6815f00b6056c6258863100e0c941fe87b306f6303467480d30c0e079411b82f083cb278c0798b4f01320d9c755825310ee07947ba4607981a0ff43d9856b0bfe02ac3c9878f0caa181c057868d0ccd0df61fe837c8977181425d807a9117301c0d6485386364ada1bec37d10a6311a442c3650915139633d84e490fb09a496b8d89056521ee13a82a28b4f052c2d340ad815a)) (q (ReplayFast.packedGroup 6 0x1852126c1fb049a481c60b424d8e6607ec139824d0842485430a809922f2056c5538be507ce17ca126c27303f62a9c399873717f615640798be307ce25ec2b886f910c2218c807880725ba400c0d7824d23f51cde3908c050e531c3c1ed8619a4d219ec33486188e4314645fe4619a29a1c5c3b685f5006d17ce30c900283f730540fd81c50be609cc3948aa70ef61c8439b85210a5604ac3248b5e8e6f2a9c390877b0a4214ac09584d30e6e1924511473782aa03448dd47218e42149c5b047218ae2149c512838f09461c82305c081035d07ee13981fb154e182c5f0872901ea289c265826d17f206c40018bed0a3e1bd4600460b84e61ca4553860b07ce0f142db8527201e400c0ad852b17fa1ccc0aa85b117e1182e295873683f71ca42ab8273154e15c40fd897917c20f9c1e28ff5200606bc2e580810b7b201c2de45cb878a084a0fdc2730e522a9c2b8855703f625d45ef83e7078a14062db8527201e400c0d78081100e203c43189030a02172a040c05b010206720fdc2730e520ae455385710aae148429585270e7e0f643b083e71fea06b40d7815b01961dac0aa906d0c1644040c881fb0eff02343f2460b8c16146c5f4460b89a6055432490e9179a1b94305476b97e610d45f34761903a10545eb473f8aae1cdc1f38f8916c62d7c3248b608e6f207439b864917ad1ca639f8c130a4214ac293872918051cfe39f8c150a42301239fcc1504c2149c5fe473d981e14845ff473797c214845ed473384e60ae2394cbef0c922fea301c17b0e7a180c1b3472197fa10545f846ff914a0f4c8ac46fb8062028237ccbe325ca2d9a159ca2916d230443598c1684e709cc15986eb837a2f92158c21705611b860de8c288d9f148462646c18dc20c3a139c1bd04e60acc61446a78aae129c26385810caa229487385308d4b129c4a5459794fe469c057859684e706ec1394695990e148428f8c8c84e70acc13981bd14a232d42f98cb5172a459c40587f1016e148413f81750d1e040c03a852722f23272347c4a3058b10d46484273837a0acc1398a511962129c2ac82c5172a009c8b48581114a45449038cb6858b39ac2da8cb70caa0f6c387926884e70acc162860904e61a1e28c8c9c858b29445ca83cd04d2459c05b880b10760a0c0ef9215193a294428c827f03ae32dc8dd86e5067a3dc416287fa823723e440383d114fe47b43c280af027a195408d4667898606c2159c1bb056514e61ed85388c3f0f64268414fa0da053c09b90e884731a540418239039a10b492d45e597523e24675451b898a06c228ac56b0d02094a180c3c124c509c6138909c85670c045e5830114520c0415985150cce15f40c9851b094e187c6084515860217942f9855916d2305c804811723760f84981837f0dca1bac0b98b15241614545fe45e585663054180c5e5060228e22f2c68705660c0434785f303261dd41f283fd0ab2402c2f285490ade09fc0cc852716dd1a3e0c9857d146a1dd42ac83c32016163c5bb8863004e1cda343c30114720c0415986870c1214841f28c5106b61a9c3de810d0caa127c2518c3b1cde30c2343c3010ab2402c5bd465da40a2952180c65d06020acc333c69f0afe009c2be8775032615ac34092a90e5e4a948ad8495218d197618081930afa187c28846598a56149c660461f8ad60f6c8fa91e3112218dc084823c8a731c6c45088910f650c06159830114fa0f9429c8609004e15fc2f486e50a42147c5328f0514a914e653e83c507fa0f9420285e910c61b9447c861f0a4209fc29c88148c3f0ff41e2840510c623e440386a70caa156450c91fb1f1202bc5398215102917ce290860886030acc1808609004e17cc1f2855706b6218c40387bd093e1a9c32a91fb015e3b8485245f38be6148428c8cee8be714842b783e50ab20f0c2a487bb0a3e343424f86791cde3362180c2b30602155c2f9812b0a42402c5e145f387ca0c042f486e50aae0f0c2028863100e14e42f985b91c1e2eb22f9ccf11a5e2f0a29cc155244d0cee8b38bc086030f941e1840510c60bfe403830085670bfc159833b240e28e219dc2b305fe0cec9038bca867718242b783e50a92481c1798c4e85670bfc19d8a2914721c3c1ed83e507864b74202813d10c60cf441c81df143a09a493582b2867714e417f833b0be5181e2b7838e8be7129c28dc55916d240244a587db26050cee1f2833b0ab240245bd433b8e1e0f6c1f283fd0a924b742b7813d04fe0cf419d907d02ea0e9c28d45398a720bfc2f98a330f320ff42be823b261209fc28c8a2e8be729dc1fe879903ae22841f9827e8a730bfc29c8bcb055a304229cc2ff0a7217962ac83c32016163c5ba8863100e1a948fd45b584d2081a29cc3e507fa15641e192dd201604f423683050a7209fc2b785190f76127c1568721174d14e62368305074e1c3c19e81750a370644020823485ff0bfc28d85b50c1215bc29c8a37143e155c1e286c10a3e146424f8a2d036228ba29cc539179516d617f851b0b6a283c51b8a1f0222409496b45b585fe146c2da8bc91cd62d722dac3e50b6a155c7c48b7a8b6b0ff47d0858f10c6201c8b38b788a37146c304802707b2160c2da45398ade14e22a4c5590a9116d62b786a107fa15fc3d8930309a215642da83c50bbe0fca2daca7d0a930f0c2ef4539894e0f0c2ac86c08a37) (q (ReplayFast.packedGroup 6 0x1e6434c8164874715ec0ba907d037205441d1833c8367345c0d946598d9a1b1c3c841b3837a15fc3d987c111420f6c3ba81b28c9345d44ff4627894e128452b460b8ae21acc52145a38a2e49b2272c5a10b4613922e5d281004916d63ac876e836715ac3c981b31a5504d611f913d026916463138631006d117638e8709052106ce0c981b28723159c06f80dd06ca0e44012414f95ba04445474031829e004c01892350b21053e01885cb04e607ec0188013029e11742c8c1c50255117694f8591038a29a42ee845d1142337a2c8c559056607145344501879a09a41f68773113a23dc47f890110aa20ec3e882fb0a9641440ce414f87a60714534812b0bba182454891ff0b69004e01881c5029e00c41398321004e004c113414f806207140a7444b8a4e1494669424d810206b20a7c1fb029e112c32480270ae2164412685590a0116462ac859114ee15c497880851a2116461598525086a2962225c031029e07ec94f82610ab2009c2b8844b049a14061598a628897009c2258a7708bb15c497888130a4e201c8b38bbc88970acc40d424d94ba1f0c5d3414f806207ec139814f038a09321bec09310f10936013837d00271e9c8ea8747229a12cc21a824d0026497c219843f039a12221bed29f004e0c0657f8af913fe39ac54d414f838a053c01383d306021dcc1908801089646ec8b380b704d20f3c3728805101620ec14181df06720bec181885507d22afa180d23515fd07ae57a852715b9053e0138af913fe2a6c25385591cd6459c57f880704c204b6452840c82470f0c2b883e525ae4af4431810d201e201c3059002806300c40fd812d08ba0df4652827f0996048c38a8567113e053c68a8c5f0a9e08e48b0806d1085048e28082e50ae20fb426581230c6e07f48e686e51c861f22091c3c5013210140f58863021a077c091883906022e8a280c2ad1a01083640388f9041902161e8808486fb1174018827f09960df48528d01036233fc2958cc886fb09fc2bf91f70cea14e431b85ad06f91176018865903f604b42c8845d086a140437c8ba10a4a2eb237cc3ed0ae24b5c430900f035e032c8f286bb049916460188659086a4afc22ec4b3229a117420c843f004e164232cc321044f10d432c8cf10a4a336a10accb30a56323a096c03103f609cc096822715860ab457483c50aae0f941ad82050d26218c32a880723f602bc10a88e915b1089e13981fb006204b43a382268b2307348544227806209cc0fd812d159612cc21a8501055a43b43ea8863100e23e457f900523f6469c8e6813d015e195437292d3091104b60968ac307ca15fc862855907861014431880711f247ec057853924e62ba2096c321025a0f9411387d50df11406172860888972a5c2938a8e825b089c564877d082a04b2113cacb0ab241f411380270e4900c6018827f03f609cc57583ed194a0f0c96e8405027a2184807900302b6047c0c84213a01e112c0c8403184e607ec0188213196214043a385911a2204346764301815e0c02109c03103f609cc37f87e70ae210d428087470ab20acc3b083e50a4a0f0c1098cdc8ec31d843f7c4a103c51f9e3a3843515c6149456b47db953202dc4fe45018afe14040e547d58aae1554570472593fe402c54d46ff80621ccc22e8435257d140683e84b50e1e15ac1a680df01ba21d41b28025067a013c243445d8e4a19920fec8f71202403c3e881ad03fa47b2159c4a70f6d00c60fd86ff0ae20fb41598ca5006233dc4ec8559078611742808cf888bb33dc293852b19be4814661403183f61ccc37f82b3194a0fb42b880f308ba0f0c202886110c6403c4038839035e400c06980d50ab24b748fd812900621f340a487f30fee1e043f381cf13b6152c05d47cd8a4e043467e445d83f61ccc37f82b3194a0fb42b880f30ab20f0c0f192dd080a12844308863201e201c41c81af200647ec06980d502b604a4018845d09c215a40a487f30fee1e043f381d3039e082405d445d827a117429385b1198911764e3845c8eff06c434a4737a40a1a52159c1fb0dfe1ccc15987370efe1f34324c64902591f361e183ed0f1e34341098cea8f1f149c295843519751dfe1f6857101e60f0c0f18405094210d4001876b070a1d823b5c527021a33623b0ccbf13721cfe0f2824e8e6f1cdc1dcc41907720e121a6c5790eea15ac1a64737886a321237fc27315d609cc0fd82b315960c842ac83e50df30f0c202886311f24b748d9869309ce2b7c295843515aa2c6c56644eb886a2b52159c57f0ad61ecc1298669087e11e20fdcbcb005f07ec139802f05660b8c27582b3154e30440e285710aae182451484a70b02228c37f900f1eee2f522e5c1c50c11108690a842105d21852159cb6909d60acc5538571038a28a41c791bb09461b949878bf0856713ac55381c50ef615c415944eba53e305a126c4b3229a1fbc438402f83f609cc126802f07b22f9439a85cb09d62f54181828917f913ae0fd824d04e600bc5f287350df213ac2e587370e8e2ff2275c5cb07b21dec2758303051203d4512473787ce15c47fa9003035e3ddc0ad80cb17e641b40aa8715113e1dfc0c8402f849a155c0fd82730afe1be45f283e70e6e485421087150c2a00bc17582b8805f1dec3d891db005e2d7c7c48bea8e6f1be41268be504da2ff237cc273154d17ce90a842105d6) (ReplayFast.packedGroup 6 0x52406c80f505b2206a0a4c0d905ae327408680d905ae146436881d7194903660e1816501b104a61ed87750c6e125a06cc3e707fa15fc93692dd10c204f4807900302b6064408f81ca817303d42ac83e70ae249b496e886110c6403c4039003035e4bf402d8129017202cc0a480d913421fca111c5271a1d070e08681c3044609b494f8c9684db15c41ea826d253e291a111cced0ae20f541118a6284db071464e41c3821a070c28c8525051e0adc13681c5193e322c8a6870f07b6139493486690e2e18b43b642b78ae20e3c94f86de851f04340e185250a3215c41ea828f038a1c3c1ed8ca519221394934914d0cd210ec01b428f8e1e0f6c30c8a6884db4a7c52541c38a4e343c2b883d50386088e0e286d08387149c53d414f87ea03c2086c10d0366070c086814f04da2eb20a7c10d0446053c0868a1c844707145ca41c3978a04360e18165021a2b8428c852509d62ba2086c1c302ca2b8c0b2814f0386146429289ff038a04340f3c43515ad0436561810d0e5a49b20e1c1c305b20e8a0e1c571029e156415081c303ce088c64d89cf07ce4b94430886325ba403c4039003035e4bf40948816844715c415085190a4a088c1f392e510c2218c96e900f100e04f40a28141200606bc97e815b0142064448b809b137d088e6518435191d079e0f38ced03ca32720f3c5190a4a079c0f281fd858a32920f3c10d0a32079c9728c9e8387053c2ac81c3038a07f453085190a4a29a421a8a5683fb071453185710a321494534907d026a29dc44e865b0c1625141f580af03fa1b8c0978a58838700cc0e1822307ce0a3c677926d0a3214943e684350ed50a3e2938cf284471d1465941c38066088c0e19044844700cc36883e703ca1e3c2f28435089500ce0e282d10065070e0f281c319d6146467b41c38a4e148466f414f829e15640e18222847f14645d6422384462f142b88bbf094e1604452880711f247b46f684e71759088e07a82d71729070e0a781c305ae15c41c784a701e6088c095851919d9088e0a781c305ae15c41c784a703cf10d43d041c38ae20e3c25180f501e61a1c162812a829f059454d816515fe15648ae880f120603cc0e182d702ca39ac0a785190a4a04ac21a8ad0838703cc19a41c18a2e101209ac7390fc103c611192d08017002c01981c302aa4a9438d87dd067900ce00581c302aa03c40e08135025600cc1e98c45253500ce9438032826b070c0e0855901e2059428f852114f227ec5268a55026a28fc0d88163093e0a3a0e0c1c302aa002c0f3823f066a0f4c09a919725361b941d981c10a4246ec19d902b18fd08fe0f381c302aa05948cb86e5047e1484295812b086a1a8a11fd1bb15f5079e0e181550016079c19a83d3026a465c94d86e50762089c20c812a844f14845e08b83102237b20f3c165152e1484295812b086a2a320e1c227214904d61e981350015070637a812a8367059454d411b91f237b4372811a82f30bfc45241518672000431b413586064a8a078c3fd066901be372919680c7058c3b2400b82ca15fc85680630eea03c4037815103960fc40e0800b026a0adc197832d048a22a43c8406f83220e8c07880630afe059485681cb03660704005806f02f2079c3ba910f0bee4264122832b240507062bf8165221506ce3ba830306d6104c00581b281e3018c2bf8165074603c40aa81510396429497481c1038610d4406843283834bdc506838f161503c60b2855900c60e8c0c880f10382098411f815b06662d542538a0c86670a3c594423f9502149c54241c185f2104c45090a481e306443ba857f215a0fd418181211f5644040bd9249068a1c1c30a81cb06d6448423780f10382421424982771e4222d450240f1845217fc32740638afe03c41d187ab00c608fc0a88eed026908fe078857f07461eac031819102ca42b40378eed03cf08fc21a864280df12ec93f8135060a01bc0c34063866a0fc42bf8165215a0e8c07892f700c605548528eed0882052c0a8820f02aa21d40cb8275058e1aa421a86430ce212441b1838f1dee2c1a031c16503220ccc96591970e3a1c2422e806302f23bb40f382c7087e0ed20f3c4d301ce079a031c4bb030e49fc1d7806286674bdc2ac857f0f5642941cd81c30b02229440383330a4e2d0a0e1c4350c86070a1cdc6150e560cf20e1c49f038611bc1b18a02848b09143228eaa848b09146398f74848b09142cf8f8681e315fc0b290ad06060cd41d180f1031218dc8a38f5b000610d402e40f187ea15fc3d583031f5644040c89249068a00040bd80f10dae40e45bf8fe121323a1c45a8e350eae2992078c00106060fd438480f107de42142ff839a81e3153c2a280f08c6f0c0c90885b510e9018e031929686670ccc58345d3a59a19022dac1970ff90e8e16b83358afe072c0b2c1bb02c90cce8b38a0882cb46ac0b2432d86660cb2132c57f0c6e1ec20d9d099047d05960b281bd0afe06cc695921f1a2e06343d88fa50e260e8c14887031e060cf48ed85d28053099401485b4836706cc69587c1243e06343a183a30cb20cf40fc8291066a429232cc7c108ba42921d1cd2b02e21f042be80ef07f2127425788f31b16405c43d82c6836706f47d2416583661c3c1d183f902ca482c0778d2b0afa487c151846d0e2609d418382910fbd05960d9870f07b606f407782f90cb2))))) (q (q (q (ReplayFast.packedGroup 6 0x4b5c96e8861027a403c0d6815b0322026c66e40d98622002c018851f010200cc28192e7191e1c5490c809b04ca476a061c3110016024c3994099a5ae40d40fc4093810e0c44019800b006200bc04c8519038a0f4c18182890125026604380330622002c018802f0a32026421081c50127024c53140998622002c018851907a6021c0408033005e026490a828903be0bec0e2826907da030c3b983cf0fae215440988371eee46f42a58a3c8187024c53e409987a633cc0498501038a2972043c0330622002c01882730afe021c04c823f24320bac0e54099810e02041888033001600c42bf87b1047e1c5490c851f23b62e82043c311001600cc0188087084208fa043c311001600bc0e28a1d05662efa040c099079a0c440058031005e00cc02a8269010e1c3c1f6856f0186485490c92a50102077c32a815b035a204c41c828481870f3413483ed0d0e4b5c96e8863027a20e419e856b01b10266188800b0062147c11f92051741021e188800b0e66015694f8033825a01540438311001600c4139802f0ab2048c0198afb0132071456383e50185034618880d0825b021c38d805506220554005803104e6148428f84fd084e2b4a091c31100aa03460058273153501562ac8311001600c428f8521029e04b401783ed010e0554281814900aa1dcc1e7812302ad0156068851f0a4233640ab85b100aa1a32068c51f0a420fb4281815701a21dcc1e7812382ba4b5c43081d50245057628d869481a332cc0688c7e82930c4400580310a3e1484096802f07da021c0aa84e10ade05240ae414f838a04b40438311001600c429085590a3e0f4c01783ed02aa13842b7814f261a1b940ab815d97820f440378dec829f14842ac851f029e055e1f684e10ade024c1e68a7914aa01bc3c2889d0caa0d3c539414f8a42147c11381499caa2e72096c311001600bc0438031024204b4290851f0292053c96b8861201e3ddc9028c64829f140c39b41498622002c018851f0a42021c9028b9c825b0714188808702421c6c005802f07da0554018856f0a42147c8cb81eb035a204c80788071146156404384730622002c018856f0252459c32e411b82922e1a06cc1df041103467bb901125ad024e3df91bc810f0c4400580310a064292019c31100161484018400b81b2002c15b921880170364005803302ca156404980d105a6021c0968afb15ce15bc08d88a50a3e16042f68ad2825b036400580d1010e00cc0b2814e81a304b404980d10ab20364019816503ae053c55e8afb15ce0f8c061cf8901862bd20a7c52115d504b601981b281a300cc0b2800b038a2b2a04cc0990187148428f8afb0cce2b4a04cc56f0a4227ec1ea8af480670364096803305a64862049c12d038a03642bf8538810f053c0494081813245e2037c8f71202403c3e882c6806704b416c80d906220adc04380330102048403784e1054202e2037c55907860f9c2b8831102aa13848cb86e501861e0c03781e911ed030e0e18bb2810300cc18880d909c20a8405c80330622036409680d107860f9c15b80f30ae213841508559018609b480181af00de0f9c2b882c5010216dc4af40d181b204b40e2857f051d00ce04380d9025a07142b880d1024215640ae80d9025a07140688121172a229447c803281a3021c06c812d038a15c4156855901a2055c0aec58102c6127c3bf40d1825a071406c8737010f0adc18880d9025a03cc1508261012603440ae808683f3155c1f38571257a07a616281e880df0554407890300de47320aec4e10171021e1e183e70ab209b480180c30ae20f9c27080870217218443188070589030e2b883e704da06bc8018559170a258c584837302ba4bd437d92dc812741f40aa8303242205ec3f08247232e064439d871d0226024c08583b50185034606c812d038a09842ac84d302aa13840fc8215079e034447b89010fa20c440e285590ae2403c12982c7835a0b168078773035e07540404215a50e085215bc2d30259058e65185211965055e45188a502ae403c47c8163022231647bb8c9e82c7328c0b18c5a855b2e442908b8c851f1ecc450426da01e21847fa8bc10a122e12129c3eb18b907e65c8852b250e2e220abc5711146229480788f9200606b41f58c5918b622745be412d8afe059406c800b2432072c90a81f902aa1c54410815707a60fc41448307060a04b20f5c15b24c2183a068c0d125fd075e19080d8838714845e041298b0214845de84a7143100ce01981288017002c0b2857f0066072a005c0d902ca15fc00592c10395002e06c871b02aa002c0ab8d63242620841d38307060a07e4096414998fa0f54521412d8522083c91041299962044465b410d8606352a06cc0d9021a2eb428c8bb4821b043439480d9175a149c5e140f18786070206cc12901b2156408683db01e21c3c3cc87910d861dc2078c165025a4314078851720120b6440040f187ea03c416c800a825b0b5c565412982ca03642ac810d025a052439483db0e1e49a433484e50252145c80492dd027a11b441083a7060e00dc2fa876d0bf21d6416380e113fd052609680d9021a059494f8aca825b059406c8559021a15fc09683fd218a07ac2b587b304a619a423c86030b4621a442f840d09422b8c29387ec825b03640b28af902ca156456581c50c9227fc40384a70259036606c810d055a) (ReplayFast.packedGroup 6 0x2ed425a80a10a3e053a059c2a101421dd41c28bb50a42147c5e18093174102861e185590ace0f9c2b884e101e602e497292dd10c2218c0a1813f201e201c41c9003035e47ec05081d3039e082204cd287087a0762044c00f0052002c044809915662a543938aa3077e156420292dd10c604f40598af70ee6214c34940b381662b94943834715a214ac57a40998052159c04c80d315162a64876851b10c62a340f7851f1521034e2ac87351f122bfa04cc029069a2bac1e180290016148428f809901a62ad43ad8aa515a649b43468863015e0c5a044c00f005202240a08af70a36000c568851f025905063ba80b3025b1bd457240b38a42147c57a809315a1022600780290166022409684b515fe06c41dc8ad70a3e1cb2096c0290eea0e1439685210a3e2bf4069c09315ad02ce0148a9a8133148428f8a9701262a32044c3c30ab249b47c492dd10c604f440391fb015e2bfc3ba80890dea4bcc3dd849f09421f1c567852115a502262b387750e1a0d1c87484fd25e6151c2a7842d0f76127c15d405ba50a10e40ec400f801e327400785250a3207f2007c12d0292003c0ab800b16de149428c8b6d086a2dc2007c05b01120f0c1f3857101e60b645fe92d710c2218c0f192dd201e0c5c80181af015e02cc06a813f02861a844e9878d001e478c443834119e612a404c851f21b102661e182fd0131016e0058c3f0d420f9c2b880f30a4a054c96b826910c2078c96e84a9201e20fc0a08145110221fc80181af119a016c069825503a216742cc868b055d054e16c81fa80c70db40314149825a05240a9815781122eb20a9c12d02920224676812d07ce002c972886103c64b7480784a1027a400c0ad85b1104502261f380888293002c61f83e70016146429292dd104610d4621412d805204b45718029064a1464292880710c64aec0f3872c825b002c55685190a4a2abc21a8aaa82471cd496e814715c5046e0ac819511d901562989078805300a40dd8055032610642fd41178ace064c2bd8175216611fc3bc905e805300a402a811b022e04b424f84a3024606f41e48153029219d41a78ba082a706c45c48d17041a12045af4149832605245cf414f978a06c45d0412d837a15642b7858111561f4c08b800b025a2dec1e48029172a2f0c2e1858f16160b545b4412d8ab215bc08d8581114a23e440388a3022e01542b380290d42002c984818502de02c45e28773234e1e0c0b485c1099a2164325865f1066230a08bc1bd0052046c09681230946127c02a8521022e4c2433a834f19b5045e02a8117196e06c46484117a2ce202c41d80b70ab20f1c02a9009022e0e541418207063a0c7c32a80e9069e33720a4c57d01061af41a7412d8c0e046e0dd811b1439048e68b8272823706f40dd85590052015408d849f0a3e29640d8834f0cea29f208dca510ade160445587d325ae345c51440efa5ae083443140d989561602014c1bd005215bc0dd811b037646ac17a40d1949e196c0b085c9128a127c3ff8a44805315bc0dd81bd005202940688521195e0f545c840d18ab215bc1f190090a9214845de40a58a4229ea014c0a5037606f402a83430a06002c2bf802905e902960c981bb0afa015404183430ade140c005857f04e634ac0b5830f014a28e436783d516f50296695818d07f2064c2be8083037a02941ef87b121d6034421384af0c5a11ba068cd2b01de0fe40c9857d0106000c1dd82750546030c3888291251e0362052c1930afa020c3ba870d01861ad406890cf073a0ea4326879504060294334847d09fa00dc84e844303b103463ba857d03261c3406186b502e206241518e7309fa02941d0909d08ee3d2424e40a58f2a11d41014029832615f404181bd07f203bc695921f02d60c3c06887b107be43ac052871100524a0c148842f0da64a3c92380d987121dba052ce7309fa0d4c3b880a5085a189484240d1a43e34ac077857d0ace064c3ba870d018613f4151842d0dc611dc15d4029a2a61c041fc81bd032605ac0c686db21d60be415586250051030e0a9842f09f902661b6822081270d6421384c5086e19ec25f405580aa024c0de8c9c8127156402a809901262eb48058bfc813301540498559175a40241f191ab18dd024e02a81bb14c501560dd80550016020440587f10a32024c04c85fb037a346c5288b95019602dc34780fe8133002c04085190dc241041e488050bf615ec0de8be514a22e5465b8c5d04d20dc417e83e9196a215429d83d500de32c2049c7c10a3217ea02ac1bb00aa0ff41398325100e146413f857b10c612b48208147078620a468d80cb0126163c5b48c170d4a1024608806f1829024e38592dc80ab06ec1fe851900a902061928a391a5e2dea037c799047501563e0827e80670f544ff400b812601bc1888033001600c413980550be6021a02ac311001600c4139806f00aa020428f80330afe1ec404387152432476c56b40818622002c018851900aa0204037803304e600bc5719215254a077c32a887d1595024e188800b04e60ae402ac1c500a9021e28c8ae280ab0c44005806f006609cc02a808708420c02043c311001600c428c806f04e62b8a040c0d100df1564043809301860c4400580310a32147c017808107da15bc67080d900de37b43728099193a3c1464840d98622002c018851f010200bc1f6856f01b2)) (q (ReplayFast.packedGroup 6 0x3a068c4b3047100560088014806715f401940bf87ce03ba009c503002500d60c98034817b07ec5e3402d84f600b2018c3110061028609c86c081330304138402f862200ba042c0bd10d902060218461203e13b403381db215d01be2ad85b8802b005420b40698af201ba019c1930d69005e3ba872e801f003c0198017005a2e84257814e805306c4213849f0b02229440388f90101003e00b802d0eea1bd45da8029001e005c3ba86f525e648d49608033010a1564016800b025222944038b7b1742017e14c822a8067147c2238003002e00b437a8bb4805b021402f80170066003c0169235098606c4190812b0a42344a016c017010a00b42ac805f006615c4007800b086a1a3436980af0caa4bf4402880b201e20ec03483d504221cf4687852118820b441438b4480d30294534405f802e00cc0168571001e156402f930f0dca01a497f890110be17b42c04069801e017c00b92c1005a01a48b38805201e084416b8c168103165c0b4405f802e00b4019800f2582021420a8571014229f2019c033005a003c02f9167100a403c108808105ae2fc2040c57107aa335a02fc08514b200ce016808500be00cc0168085001e0204174800f00661dec042802d002e002c04087a70a3e04ac2b887c503fe0d5451c8a0d06de290a040c5710b921f1453b4033805a15c43e2808514fa02640194069810a005c00792c114f900ce019802d010a017e29585710f8a29ea019c02d0ae21f1400b800f258200b42ac8571010a29d431381790b0100b6016800f05d200b40428033010202fc014855900be01a444c89010fa2459c4ff4069810200a457f405f810200a457e8029001e005c01680850066002c0ff805f0f4e4c3c319859b0dca37b448087d122ce27dc03482450c02024416b823080bf1f6c57d8a8700be1e9c3198ecd0b3601a400c82d721f902fe00b80290016199c55b403380522b5c04280330103003c91a802c8067005c28f8321025500b60148af90052021401680d3006500b6042802915ae2be405f802d0102459c2e489fc805b203c481802c817f003c014801715ae4b042958afc810314d43244017802e2eb400b8081017e41045e24081813201ae00781c5002e01ac2b88a1d0aaa002c5df8081094e0a2a05fc00b16f501ae0148a9b002f01ac00b800f001602fc06f923522ce203c4818c3f19e240dc679406b802e02140078029001604440b3806b0ae203748b3838f100a128c807821119e646ec372930f05ae2f9a035c559155a2b8406891672376201c37288a5261e108c2c084a300d50446007923501bf005c05f802901a203762b883d519d9034656e842307a902fe00b808514c5005e05f8017010a146421a812a81430f546884017801e48d400b822301a2028401480bf002e10d486240d1810a206c00bc0bf010a003c06880dd01be028408880170aaa45744028519201e08445ff41118142003c16883d70f3a005c2aa80b722ba202c28c883b168a20ac2c240178f3a0f5c00b910d0b0a19a4311863e81bf02fc00580df0a3210d462040df81ba15c404280bf07aa034206ec085017e03440148af9017e00a41ea80d3886a4bca068c519086a29a205fc52500160d2c0078029010a48d42928a5915ae15c41ea87a0814315c41ea4099a46a003a044d2af114902160e2800e80d70afc56a405f956e0784543405b84721d4c328402d95f2044457f400f80520ae4007808900b6032c07080850ae200b4190809901de06bc40980a1041a328a016c00b03da00b4368400f811232c4007808900b6032c014805f010a15c403580bf1726284425380d2817f1a94068406b810a00a402d8089001e017c2ac80cb01c202fc077806b1921021601480891595017e00580dd00be2dac5c990411715017e06586a500be038412f405f8ae2021406f8c9b134e017c5ec40df864a41044028be3201e4712042c5711842309c0fd8085238903765548ac120822b22007c089196202245ca805b01961a94007808914a202663ba86f501be037425a80bf03b20e4426b80990d29003e0448b950112016c06586a5001e2942077c3ed17c9034e0b08b94817f12d406e80df0722076421384d720f10226014857f03960f0c02d80cb19320222049c16d0299022602d8029153603842ac802900161cd49368863100e47ec0578ab902461b5400186f502a5016e014857f0396024c044800f028a034c34686d3086e02fc0e684d500b5034e0ab8003064203bc0ae80d30a5633fa0aec51f0a42336a077c3212612057428f8d0101de2ed20aecba101de33720abc32117e2147c602415395d6052628f8ad6828b0b640444141848643d2044c0890127003c04983b9194a028665b851b0141024e3ba80930dea3294096c5211969024e3ba809301671bd497d40a18a3e324204cc70d21d1022600780b30112159c0508cfb025a026421384c5017e121a096c0a10cca33ea050c51f096a335c34686d3017e090c87a805a8113022400780a1025a050421a8bb482831fbc5d0412d8a3e2e8405cc68d087202fc1b284d700b5028600780890ab24b94431880723f602bc430900f10720f9c96e81e30942127c0f283c3001602843e380030172034e37a8cc881731f1c80185211eee141c1348567186a336c6348cdd04121c3427f831d06463f42059c2a10112003c05080b30772) (q (ReplayFast.packedGroup 6 0x131c2c08655114a1a444038a7f015e0a7c000902901c602641518d2a806b01842b780130ab200d41e1805507c6014c007800b002e0b2c2bf851480ab003c005801704de004c013802907f200b4165857f0a2a320a029ca7d0bbe344201ac00f0016005c165857f0a2a32da016c3d90b063fac0b984e900ba3022014c00f0026002c00b82cb0571003e0098029002e0b3c0074029806a01842b78029002e28e46278c2901ea152455c83e32356307a014c013001e005c165802d00a6018428f856f002e003c02a8029192204ac1678cd68053159c2ac80610ade00a202ac02d00a6018428c856f001e005c64e812b059e01aa016c0530ab2018428f856f005a059c52c85670051014e2ac80610a3e14642b7800f00a600b46798cdd14fa109c0968d11094e160445288ab100e1f4c1159307015e04f473980550e221c04336862d00be15fc3d880dd00c5014e01a8017001e0b3c03085210ade00b465a8d0f14f604ac689402d805a00d600b82cb001d00b6009806100a6148428c802d0a3214842b780530ab2005c0078087059e029401a80a1011215a4386921f09f502262b783f3005e327467683e3054d021e2ac8c81196a29ec1f182a7059e343a016c559002e021c00782cf22560fcc0168c9c80a704a402985190112005c00791ab014b44ac57140898a42014c00b91ab15f9014e00b800f00c2146404480f500a6298a044c01700a63272043ccb501ea29ea031ccb7095a320a02fc2cb002d014e167805e805f1464637402d87ce15bc1df82a700c631f200bc02d002e00bc2be819300a6003a016c061005a1c82030c0130251005e0168c11005a00bc2ac857d04e6064c00780130c12009c514856f094e16044528807045602bc00b8c1702561baa019c4850da610bc019405f8afe1c62029c4b30cf20344369847b24b200ce0018032805b00bc0de8013001e1824016802f04e6017c02983e500c2004c00786090ade155c3bd831102ce03bc06c405380be004c00786090a32009c64e80530cf21b4c97d4053805e09cc009800f0c12146464e8567136629442b783cb0aae1dcc65884a70b0208044528657100e05a453f91ed099a1a9c26b80b5016204fc41a842f104a11c4029878680bf00bc139800f002618242b7805f07ca0efc044858f10c6201c28f808719ba156497083970455021e1fe802f0afe021a044c3bf07ca18242b78027062215641f9858f054e218c403806b214a0bcc20f405f805e017c0de800f005e15fc65b8087a55220b434f807680bf017c009800f0d0e182202fc1bd005f004c043800f0c12017c01789ff017e2b8c04482e31595022639a85e90f7a4b7437284a3027a39cc56b4087801e182402f802f15fe0bcc043405f805e048c02f800f05c6029202fc123001e1824044805f005e084428f8813001e083466e812d8cf21b4a091c05f005e003c30486790da6147c52c40a581ea2f92044c00f00be00bc304848f03ea029407a812c80bf017c0918089005e02fc1088813100e03d48b38c9d05c62eb205fc5190251022602f808902cd017e017857f006348d40e5402f805e2be4094856f00be00c4253802f017e2ae4005868315fe15642c088a511f237b43728f05029102fe017856f00be00c425385590b02229440388f9260e04f405f8aff1bda1b947398148817f00bc02f800f2256021e2908afc80bf04a40178086806327fc017c05f005e00c405f814d0422204c40388f90a32147c0058ced19ae05543418427250a165c688414d94ee02fe02f802f0f9602240aa80310a42147c53d8eff14b102261f9803080bf017c0a685711822022430483d516d1022602f814d182202245fe80bf182e07ec60884a70aae15c42c083cb114a23e43c186e5100e47b409e8e730a3e2fc205fc55900be0534608808917fa02fc9608521182902260fd84a70ae21554044858080bf05340a78c4f0ab2084440988070f6e128c66b805f00d733b403585190c11053e3e5814d829a29f4094851914c6147c20a8a58829b04a400786810a32298c89586d30b8902fe0fd8571017e0a9c5f2414587b216d431b830322024844427412b8aae129c296858081f70e8484e40618ade0f2c2ab877307ca0d6c2ef886110c621a410286930f7a201c37886e925ba067c0ea8143027e0c6c05880fb01ee1f5c135865f118620cc3af878110b2085c28280608253182400741118bee0d9a06fc56b0afa474411e40dd83ba1dba069c2690fe902ce1cf92d48027071400782cd0026003c059841b01a502ce00780c500261b5400180b281a7327408881ec8027003c16680d30026026c1f380de802704ac007841b01a60f9c1e18571005a03cc0a280130ee604a400985710ab207ec06e90410b0212845f3401387ce1fbc96e8cbf198e051c0098c32828b04ac00782e50f4104ae00782e50836031406983e70ab21a3480686550772078c09584a1040a3372095c3e70ab2081466a851f19f104a6127835b043e218a091c1fb17fa410460b40dd914a201c80281fb01ba051c5fd40dd914a201c80288a3201e400c47c83e7078615c42ac80ef1bda139c16240d383762b2c0dd800f059a034c09180dc81a7003c16681bb01a61cd457f86b92019037606e80870061044628c803081df0f24452886b1155037e1e1840525ba218409e821281bb06ec55c40d38836) (ReplayFast.packedGroup 6 0x159405540278ac6009a096c3e3095a0db417e92f510c214dc42a40df805a09fa028c6210be1013e08583e5013100d63b980ee805f02f419281de805b06fc096802f031e06f402781bb006a07d410a817d025a00bc072802d02ea15ec0bf80df030204bc0284035806a04b60be805f025a1fec1f0817d037a013c0dd809b0f82064c03081e90dda08b4077412d8ff60eb495381bd009e05f42bd81930756037a017c175005e064201ac02f0f8202641f283c302fa06f402781bb013600b40ba857b0326100c431880711f200d40988185206e0c94096403587ca0f0c2018863100e08540bf84b3006a02bc97a8a7f0aa61574242867503ad00d61f283c30806218c01a91e301b105fe859844f09fa3d74249849b0f5e492a01ad1e30966122433c8034805f06d407580e5037a013c0be81d9005e05fc06f402f837a013c0be81bb0136039407581d901961f040ba817f025605e401781e30dfa0c94402883f072507a61e1809900be21740e9417f827a039407581d90f8202648d681d282fb06ec046412d825a44b40f440df82f207bc0f18371035d00b621a81bd009e06ec0df809b02ea069406f87fb074e0e741d686f5203e3dfc11e83390059037e0de804f037606fc04d8175034a0394105907d02fe037c120802d0eea0912016c7af0059037e0ba81a50416136c21f817f009e063c7f391110e8101a634f80de809f06ec3e081bd009e01a417b41178cf61162034c19302ea091c0de81bf009e0864116877503761f042bd84350ad6435c2058069022e02540c880450a621a0417a411782ea091c0de81bf009e08640c9822d0f8206ec00987750af615ac205811b0322023c41282f480d3069411e839d0469013e0df8247002605d43e0806907ee346c39c81f32206198421a80e501d6124c3cc863502fa013c0d28095007101a608b806884a705e40f190410365093e220809e80d306fc1238013037a01a4051810a849b06ec0714247837606fc0714245832615ac82f424387b20c1c381833883ef3dfc0fb823c847f071c010423d9f32407c934400d801a1dc211dc573049905f60be9233004908e626080ba82df05ac055816e82a30c0c0a88faa834f1e7c0d342138132104c16b82128467099c1cc835084630f5c934422f8d62469a115c6d30bd5089e25885770486127210ec4b10ac648ec510418380323d220b6c5a10305055e209800882a70b8c0854123867a02bc94440d9900e0f0c05b8e0f062e05c2062c84702c5026e085808d00c20dec02f408d8026038a043c1ef06ee06ba042c4370c79013e091808701b1008606284b5009e008414a8233021e14fa010c04f05c20b3417282dd018a06ec13d91a5096a02ac079810f023e127429f856d1b1a1ec42798020809f0b3416e91a500d60b9406284b5010a02ac046809b091213cc02783d9053e0ebc3238e95067204f410e8142809f06ec16682e1010a01ac25a80c5013608cc2a285430a82122480683d90bfa013c146843921fe00948e7816d07f5026e16682e5048500860108149029a055c0a1824f02a5023604d808d06fa41f47a44223829e0dfc0ae42218b7a47b2005c00b2319087e00588728157002c0554219801608ba10bc00b0a250856005846480f7002c03d4213801630da004c00b001108460058e008413002c4254207801631d2101c00b17a10806005895883ff002c5b241fd80162a820fdc00b181507e60058d0683eb002c52441ef8016315a0f5c00b18f107a60058a5a83cf002c56d41e3801632520efc00b17e9075e0058ce683a7002c67441d180162eba0e7c00b156107360058ac48387002c57741b3801632aa0d7c00b195106860058b72830b002c5184179801630920b8c00b189105be0058a1682d7002c5dc416580162a4a0b1c00b171d05860058ba482bb002c5db4157801624fa0a9c00b1621053e0058b04829b002c541414980162caa0a1c00b169904fe0058b4e8263002c536412d801629ba095c00b17b904a60058af08247002c667410b801632b207ac00b1a0903be0058d0a81c7002c53840dd80162eea06dc00b19a103660058c2c81ab1db43d640d1a2fa0682026c04d0ea902fe00581c7195502ee2b2879b0b1502c63bb8779006d00360068ea1244502960ee8f0a8147002c6858c7918960ca4674409980163032044c55f078a1dcc95c92f51dfa086443088630dd21bc432b883f03aa201c8f6813f02860c6c42a80a301761f8c3c088310ebe035434482b0810f002c8208cb880d7002c06d4063841a3c9a030c00b1a11017e0058c4a80bb0f9c2af83c32572042c3b24055884e39bc3c484f680a7014c6d88fc50eae3fe2029c6e50e9e36c43ae8fc680a3002c6548401192900d60058b731772118c5d2402f801632a461286ef192900b60058723026100a62ad8f88804f15dc2a84017801614ca009c00b00a1003e2b982488017005c007800b059e003c030856f0016004c0138017059615fc01a877b0aae1ec402983c500aa00a41f185df0a4201ac30f8d0e805300d42bf800f0016005c165877b0f62014c02a855704de004c013802907f200b4030856f07b231f4253858111561f4c164840716520dfc64084d1005d0156007800b0026009c03085190a42298c30f8a7a80a700d42ab800f0016005c137801300520fe4030856f05960f645288cb1094e)))) (q (q (ReplayFast.packedGroup 6 0xb60b981910afa127c147802d20b200ee0d2811a805b03ac8d5802d07ee05cc185819300760c2426f8f7a80eb01d4080828f013a04bc184803a81bf013c01887f110ce101408540bd837a021c0dd910704d9028e04381bb04da46ac0de80e3254e08542d085a9014a08948504087849a03cc0de802f81c61a84011877b02ea1a8401780230ef60234051402f839602f4017808701bd00be0e5808d01c600c48d780bd00be026c02783ff10c6201c01783250302041434f8160817b46bc04680e3048a04142ae80fb02f202f48058021034104160eb81e303be157c805802102c103ee8d7804f011a00c4192880710c61014071824502e900ce019806911d503861df83cb0365036e0a280dc80d3038431580db096201a2070c2630ba2036c31880c881b7036c2c485cd0ba241cc06dc5cd0b9e18ac31787ab04621eca068c5890071002e0e3800a819303247eb828d1d61032613980db1d7100ce35b8642804300840be81bb01c608642598679254e00cc10b402184be09240108211043203bc1e184050442218c1068146804308441e18129039e41040108ae301c6018c10c40c58bc2057205cc105017102fe09e825a802f005c0ab407f80fe09ac12840b989061afc01c40ab81561d5c3a78f1281573ca43ae8f14810f06bc28e81e280f709d413780c880d703140d74069801212d4071401785da005c0e480e2802f072400ac015002e084c03583cb00d20b8c06e406b85d204fc171801703c20372034c0b724c646c4707401785da023402f4015a46a0bb400b82e3246a05ac1e382e90286078410980b724c620f43e88837201e4bf429a92f10369002e00580ab01dd002e11f807b01ea0bb403484cb05b20bac00a806b010e04ac0dd81ff0ab607f40058221040a101409e8863100e02e413e91fa810f01ec07a82ed047e021c09e810b00d20f948ee408780f603d4176810b047e01ac00a855b00f603d417584cb05da01a4043826905b2013c05cc205080a1a4c32a88630dca048c0684087847e037203dc07b038a042a03dc07b002a156c11f83e51f12037203dc0150ab608fc109807b0376059432d81cd0422081203dc23f07a200542ad806b00f60f9c70582051f121a4c431865503fe1b9440382d3044247ec09e80af096a485c244407b8426042a00ac0ab047e005417582e701ea06ec0f380ab01de0054173810b002a0bac07a81bb05a6002c11f82e7046a21bc0dd80f30402058c0b781650e7e15cc1dc81d0802b074c08f82a7002a01ec17680ab0f5d0056153807b09960bb4035823f02aa02e404383030126064400a8119021e05dc93f80fb004902e67e18eab02321b54146407b847e01ac156821304e202e405580f5037605243da80f30c8601ec7e48087060648440a680bf02c6196c1178ff7093e05b40d480e106f222320a6c37f044607e40f281c28293053c0a1814903ca0532043c207010e0522156c2a1038a09c20f3c1e303ae05840f281e6854f01ac11f921903a5021e10380868547065c0ca812e81b7114406d407f80fe036a03ec07d01b50a6629480da851f129406d428d88ae036a145c52301b50a2622d80da850f115406d426b8c26036a019c567006507de1ed81f6821315a41354105820a042205fc0bf149d0a1628787d8826304c496f411d823a09920b4c55f02d10a0e058833e84e7112406d427185e208fc17b426d8012038a135c7051cbd00e601c846f01b5099e06d8643007105060a0829121e90996055808c826304c42b2808c826b04d4881425f8042038a124c0210119034641c880701a1051609f81e100bd036e06d825f192104962ba861c81b7036c0e3814517e2036c092859519b9049652c814517e2049406d802d15ae0f0c803824910c614d4403883923f6184432a8a59028a2fc43408ba1078202dc816423b880a21843b981d50abe17844318807201e08ec907425783ca29da0a2c26719ba1dd409286f51982095c52c826507ce186c0a2426784ca0f9c0a280db0abe4024136426581b606fc56b41459742099406d812515ae051461a826b07ba401c954868110c616244038325198211ec133426b986a0f9c09280db19ba0d2c37685bf19b6218c256866118d105161328ad707ce036c092826f000641f40a28c6904d6337408e826119b633041ba855d25521a0427292f50b121a44219914884db071c52c426b8b66036a0c1c4b1043a122c0c18d4284cf158c2428321047909960df80da84af071c06d412581b606fc12f8c911992036c56b8573038e0f0c52c85630006092480a900717e2032c43188070aee12c42978d4319ba1a6c34e8f490022049466082570ea904960338125105a006468f8d610575097e0e480da84af157496d42558a823c32129ce8d0a0e3a2a0a3c05f028e074a123c39d073e095c0c68360848b1dec350862900450286050849884833dfc9804235815607ec109823f05d604ac0ff80f5037607940fe41f583ea0714398422d841e1f920fac1f505c600220fac1c501c506162b584af00a901a61e283cf02c500c61e483c302f1008e077818501ea00c40c980f30d3e15f403491d122c21aec01141f38132060406e4031830a03cc07a803101dd07be40390ca802f005c0b841e9898602748f841b5837a04a20c2c0ef0156038a0c0c3bf016e0c5a0bfc02d039505d600982528263) (q (ReplayFast.packedGroup 6 0x10e005804300ce44d2027c04f00ef022407a404f8112027403480ad00ee000c04781db08ce028401d8095031e024c04d8321013202047bf850b067a1db402987ad009e0ef465a81c110c6201c1af40a1813a00ec0478095031e024c04d80ad01d603640468321007a000c07a84331efe076c80f82db067a2c3426d8387004a02a406080a105aa0fea07ac03d01a1026605681130132435a045c18f007100f6045803d09b210fc08b408b815a01a403b803101ea022a089c0690223065c2a8410f85920d5a009c43f0025042e2348ee6820b17d40094101886a00f4049832115c60414080803101ea002c01d84d9087e142c009867f00a62af44fd8a9707c6186a01ec069006203d40568441086a000c2a8840b032e009421f801300ba076c01e8014820b175401880f5015a01a405e87890642086c835871f09b23b6c21a8b0d00260172080c09301362b2a018c093015a02ec0828aff015a02ec082809b196e0f0c07a8d110202024c803832110c633cc403855d083e043c0184105820a040404d86550216243c8d38b9512021f4404d83210862043e8a6843f0cfd042e1f381b6820b040405680bb01ea024c04d865515f22b2c2af802f040a0f8428b873502f60d2418582290cfd040605680bb0126026c005865501f729f41e891a712061f4c5288e0b13fd03d605686c5018503ce00582f88013069c00440ef83060022075c1250011009e013800881cb087400440e38bde0022070c2390011037e2c6800881bb089c00440bb8176002206dc46b00110366278800881a71094004406580ca0022068d073001103166a18008818734fc00440bd931a0022059ca21001102b62ba8008814f15dc00440a58ac2002204fc7a50011026e0e48008812706fc004408d897a0022044c4b10011021e3cd800880ff1ea400440778b16002203ac587001101ae2b2800880d3158c004406380121324089803880c33d847a080871fe1017e00484b10ac619ec3d140518a5e0022018c009005e382c1f38863201214bc5e2402f953639ac57f40238b9a17543b64021896e002200bc18b0011005684480088027190c034863a8013002400580e28013002400a8013005e05e400b80090d42008c01082df00d500be01080f3002e026c00486a10046101c431880705be0142010c10b213e00c400486a10042008c1678203005d014670780c5034100c607980090bce0bba00bc10b002e08440108208802f002412280ef0012091401880e1002e042a018c10b002600241228171005f0f14004801781e6018c017400980a2018402880090f5600c420881f501e6005c190864d0bba0a2c25786d3084e06143468789021205040158e72802f002407980170bba14740e94051806200243ce81f501ea03bc73580dc8063042c00483fd0f620024879857d04ca0ff4018802104121014431880710c221243d981930eea15ac2a881eb00be087c19281d300ee44ac04184d70186037403a820b037202dc1fc921f02b604b427e8233085a0a42026cedb08723d5201dc017096205ec01d9163002e05ec01d81a5211100fe75d82871d6d00ee2208017011a095401f817b01260c0c026805106921ce48cf80b3007609040c780d10ed202b2028c01704aa07240bd807f0f5a02241ed818f00750136049804d002e023426d802504aa13642a0842500a202240c7824700750226181801704aa00fc0bd80d10a1602cc120404d802e024c3018303011a136c0128255007e0724044857902f6027c09a8191014a013401c85d30a1602ca026c04d0b263dfc053844d1a864a5447d40a58f5a07dc1334093807e02342a0854d0af2046c044817b0a1606447968366811b1104049808d0147065c04cc1950049024e4c68016811b005c2c3800321ad00fe60d817b002e134c22085610126000c82f8197004a076401f81908113071c00bc00b01c6005c0bf407f8c8601a403f81110c75021e00e800480a300cc35f827900a101fe32180692085017602e8e51051234da02ec28d050e34ea027c0430479010608b81308077466488081c700820974127403587ce222a006c3c3001a00d418c8a38806b0f0c07181bf13fe00d450e83d922b2218c705403581c606fc4ff81e509c629da006c55f078a038c2018efd006a218c37286f311f228e48ac81bf001a0f644ff87a504ae287201ac0e314c615842af83c508063bf443186e511f216fc0b48a690a8e00d413d81bf13fe00342b987a500ba022453b403581c6287430b84f114ed00b652187750a12218c422802d147209845318435053100b614086f514c500860de81bb0042026c0718215005a042c030808d080e017c43188670bc220bc0778675006a01d41a782d5027e036c03f40358376042c016802100c2023402f85e1052e03ba010c1bd006a00ec122802102a500d68d581bb011a00c4071803b048a00d4043804f016e0372043d1ab0376038c046803b048a05ac0d981fb01b2092a027ca7f100e218c405883b0abe013c02f810b013203741ff831301a500ee8d5802d09ea06ec071821904da01dc2b4803b02160234018804f080a218c03ac1f300bd00ee37b83dd0f2e19ac33e80a503ba49d2016c0bd01460fdc04380f50376038c0b981bd011a08548d592a701ca03ac065826d01be01d42be87b10eea0c2c0c8802d01fe02bc08b803b0919) (ReplayFast.packedGroup 6 0x4a017c02f001901ee005807a81f30a3c006407d80fa0032072c00b01c903de053811a81eb029c20540f380161772023c00b008d03be004838281d7029c15440e9814e0e32071c00b21510386697800c81bb002c053865081ab002486140cf801228ea066c0a71f21030e0538f9e8183029c76d40bb819a003205bc0cf0019026607b800c811700246764087814e1272041c103001901fe07f800c80cb03e4006405b8012313a02ac00900160bd2028c0090f5900de01a80370112029c05d805500120144431805a80ab0024688404b80122be201bc0091a1d00d604d8035001232c201ac09b196a029c01a8089017500d65658cb7001a39ac01a801101120c8401e80b3011e01245ca8b2f03da03042d380f4806b002c0068e6b04fe15cc0088065201e4bc483b402b813a012a014c021006e19fc2148676801b00a4044800d005610b42ea85cd011613f2006c00b00521b4c006832114d20a2c53d402b817a00a40158087006a002c05e802b010e195407583fd00aa064c07d4055814e002400580eb07fa000c05e802b010e022401480690332020c3068a690282032c04980988057002401480eb07fa02f43d6803b0eea02243c4802b004e43a40c7810500b900ae004800b01d60ff405e87ad0d0228741e087890052022426a84d7028200ac217820f01b900ae00a802b09f900ee00480bd01121a3402f86d3084e02e402a8789021213f40158140806b00d4005801100521054505400d8052000c37a800b017a021c07583fd14d2024c06189ff14fa003402886cb1485008e00480a7017a021c0b687510112008c148913b093900d604e80d4805b14340c84029812600240058a63006a03ac1fe8a77018602dc50e802914fa00ec53d926d005a218c03f817b100e004419280ef141900ee053800b01d604740708a3900760c940f78a42816f00d405b882d0d02023c05984350cc502de00580eb14fa00440288a0d10c60d6c1648a28806b029c0058a6301d60ff45348093018627fc01a8011141a022403480b707b212540f88dd701c61b9409e80e914fa02ec28e8a7a806b002c5348573123603ac50e83c124da00d4907886302be201c03f91ef0542205a026c0a7011201a424e804d052103be0868a3881d7002c04d8a50801b002c0068a7c80ff00240058510803f029c0058009004202cc013808f0ca201fc861801f04550376004800b012600f42ee80dd0196483c4ff40e3814e125419b40c78136031a052c10f1b410156052805481b701ac2e340d9804223c206ac021209d006e285801a8097002402540d38112122a039c19500e5034600480f28193002413840c780120352042c0090109030e00580c307ce2942061c00b13fd02e634086d2816f002c53181670a3a038c53d40b58dce0642058c0a7017501fe005920c80ef0a2475b401780d2005a039c77709ba009a036c1a5258d018e76d85db0aa20cc4339404b882603ca008c237014e018c021807f00ee00440368439018a02c402585d70229012e0318237014e01fc0218073011201a4025848a8163022405385a5086601740414077846e029c03180bd00d201dc21b842908560024005841304e20be405685af1eaa0a0c76d830d045902b601b867f04ed01fe88480d909e501de05e8003046e018c021808900d20024279805d004e01dc2458d1f007a11147a485ab018a19cc2178753214101de03182370086002427980730097012c74a4063811201a411b808f090e01dc031800901361fa203bc237011201a4243808f017a029c2fa86bf219202ec03f8077008d02a60588429000501ce11b91a500e60224053838d120a0af4438409f8ec600647c9401b9a4e006c86a405ba00e2be2012c0b7178500668778026801f029c2a84009804a016c007809f0032026c0048cb6813f006404d84b9013e06c4037c51d1939016e007809b1969003e00c8009016a0f9c04f805b003212e435083c3001e344c0d880a8801f027c05a806f013e016c007920f019602b2037c3e700de08ea05ac093003212e41e180b515122bf457f837f080e218c47c8ebf03622b8a05ac09f00b6024c16f82d515fe2a9c8db8a9a815b029c05640a987861014430900f1e36057c90785730152133c11d8cf0815b4a5460b40a98786101443188f9100e1f4c43087730abe1a4c7078a7f234e075429e85c1016a13e432588c90cbd027e056808d81360206005827e80b7002c02d8025003207a40548a7a80b7026c528805b003201a404984b913fe28341f380d314f606c41bf912514c5016e53e80090033023400c80690fd61b1405e403380e2362a012c09f0179006605680690032034c012401980d2002c00c8f4901de02f405c80c4804b024c00580ad00d219e406080c7014e036c001805b032a0094033806d00ba00cc24e405b81a2029c040805b215d02b60568435019201a400180c301d60124060840b01eb110401240eb811a00f403487ea818703240468069007a1fac05680c3011a002c904919281bf013c01c40c9809e023421a80c900ea023406d804f0d9200e2054c51d14c50286033804f1b16076c2d683690eda029c0018330813327fc53e8a5107ce1a5c807806480ef023c00a80df020e01da04ad2c7009202ca047c06901121212040c0b3004e012421985a50b42178c26f40778ca60312027c04f00ee))) (q (ReplayFast.packedGroup 5 0x172a00fc001001a068c00c805f00421dd407280e3011e031421a801f004e10ac0678803009a014a00cc00d0136014405e4013817a026c000806900260064340882d011e034c3318321051603ca00cc00d00a1004e0068051001a02e40098019019610d407985d900de000200dc381165d006600680690d02034c047842b0172017c41683dd018a10d402684390b5a035405187e501b6030c0a58190801b1d2c000c093003200d40348001001a008c7058863100e006c36980d3015e47bc678401b803200d401b80231c16219c3e78861201e00341fe8001017a004c04483e70caa00f400d8081241e3c6c06580650132056c06286850d561814014802b01ae00e401384831006094a014c68100a1008e1e18034801b00d41e1803701f2006401a8e0b10ce1f3c3f880690036034c057807f0196031434286af0112020c03e80bb10c6201c430900f00220f9c006827b033e066c29a8537035a075402c881900f2207a00dce0b10ce1f3c04483fd0caa00f435680810d0a483c06580c4801b006401a80371c16218c43387f1100e21841f38001001a403c07c819f0336020c29a82b48033000457e40138eea0142000c089017a00043b38769002600c400c8189244e10d404a808e803300c41ae8aed0cee117c0364013806a00dc05e80010ece00641fe801b0026181422988f3018a0d9c34286af11b61f4c078401b806a000401983fd002500661fe80f90027117c31c8015008e023a000c0bd011200040018013009e02841b48067002a023c7a480dd0536008a009c07500ba00e400c80130eda006c47284ef0321004e2c9802d0025006602e8026800302f403a8089016200040c6818908de01c421a917301b210a400c80a3004e1de402b80eb0ed9006609b828509be1b64063400f80e60562000c03507fa000421a8080800300d41fe8089005211bc0d28191017a01d428180430872003c074846f0592064420e8001014a19bc8bc88750eda065c00c400f88de0154031841d236a003c1d283b7024e03bc2eb80dd053d003e066800f01ee04cc12184de80c70a5414980b2808711bc0d2819107fa0324068850308de01d421c843701b202a421480f7015a1c0c1838f55013e1db2014c09d008600d402780bd005601d4044809d07fa032415180970122063c0148063001e0ecc09d87e4805310dc043809d07fa032415180970162153401490f5041e0b0409c90c7002900a604e83fd01920a8c34d802905562852043c40f010d00a605380c7018200a2053c6dd21aa0c9c3a440879f72021a031c20f1ef60ecc09d4025814e0442009c0a700c50036012800c8017002c08540098012) (q (ReplayFast.packedGroup 4 0x218c403800515d6002455c800b15c6001c8f7400b80060a941308afe8013000c000800515d6218c403832506422b8a003c0af0006022408080b28003230400080030b860e2c28b87351512101c18a837b15720c0c12c810d242200245718285000e203c4818b1b15fe01ac3ba83db004a03f2004c00300960554090825b005d001e001855d01c2067405f8a9a800b003404d800300020a2c00b8051007614745714003800e000404d800305160202001c00d000202f40018011011201a419080f500120144027805d007a037c01380b31efe10fc286905f09b2198c024804102b2001407c828d00b600fc377808a800b0004002806100161d3403b400b9e763d6400e8fe4800f004c04d80bd005601540068001017a006400f87890cd21e2c32a805f002200840358023007600f4046801b018a021421c80cf022a00540398029016e002c2dd815101d60a7406b8065000a1ee428e80068017068c0c38191008a002c007807b058500a6006800100521d0c0554029800216ec0758d810eba365200dc021007a02342b98011019603b4073801b0b2201cc107842b241600540228029016a056c0d58813201e201c4309007086100a60d191ea8047006400f805f0042008c0628437022e01cc8b9820e80470a440398021007210e424d842b0906) (ReplayFast.packedGroup 0 0x24c000809b00062b2a000c0030002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37667 : (runProg 6 (evenMask 217) (s37667,get4 s37667 0) p37667).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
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
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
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
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3947 := (m.poolC true [41] [16, 32] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4581 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4585 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4665 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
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
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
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
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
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
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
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
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [60] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h44 h63 h64 h76 h80 h88 h92 h99 h102 h103 h108 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u35 := (R u99 Z1765 99)
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s37667 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3428,(R Z7848 u64 64),(R u1 Z3 1)⟩,⟨Z931,Z4785,Z931,Z931⟩,⟨(R (R Z1628 u24 24) u64 64),Z5574,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2616 113),(R Z6399 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z162 u12 12),Z3690,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1114,Z5201,Z1114,Z1114⟩,⟨(R u102 Z1968 102),(R (R Z5706 u63 63) u127 127),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u102 Z2780 102),Z6704,(R u102 Z2780 102),(R u102 Z2780 102)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3878,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u29 Z1261 29),Z5314,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R Z2188 u108 108),(R (R Z5862 u63 63) u127 127),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2975,Z7099,Z2975,Z2975⟩⟩,⟨⟨Z554,(R (R Z4419 u63 63) u127 127),Z554,Z554⟩,⟨(R Z1434 u12 12),Z5449,(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6126 u92 92),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R Z3180 u64 64),Z7543,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3496,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z962,Z4814,Z962,Z962⟩,⟨(R Z1735 u38 38),Z5601,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2661,(R Z6494 u92 92),Z2661,Z2661⟩⟩,⟨⟨(R u1 Z195 1),Z3756,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1148,Z5230,Z1148,Z1148⟩,⟨Z2047,Z5740,Z2047,Z2047⟩,⟨Z2840,Z6812,Z2840,Z2840⟩⟩,⟨⟨(R u80 Z397 80),Z4190,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨Z1323,Z5353,Z1323,Z1323⟩,⟨(R u44 Z2248 44),Z5964,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z2994,Z7148,Z2994,Z2994⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4503,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u93 Z1486 93),(R (R Z5472 u63 63) u127 127),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2506 113),Z6178,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3305,Z7608,Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3538,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z998,Z4847,Z998,Z998⟩,⟨(R u103 (R u99 Z1809 99) 103),Z5639,(R u103 (R u99 Z1809 99) 103),(R u103 (R u99 Z1809 99) 103)⟩,⟨Z2678,Z6548,Z2678,Z2678⟩⟩,⟨⟨(R u102 Z283 102),Z3800,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R u88 Z1182 88),Z5261,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨(R u102 Z2067 102),(R (R Z5773 u63 63) u127 127),(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨Z2878,(R Z6877 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R u14 Z466 14),Z4294,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R Z1359 u92 92),Z5401,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u109 Z2314 109),Z6012,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3047 u127 127),Z7270,(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨(R u80 Z812 80),Z4582,(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R u29 Z1502 29),Z5506,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2527 49),(R Z6231 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3323,(R Z7710 u92 92),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R Z113 u35 35),Z3614,(R Z113 u35 35),(R Z113 u35 35)⟩,⟨Z1031,Z4887,Z1031,Z1031⟩,⟨(R u99 Z1848 99),Z5667,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R Z2759 u38 38),Z6656,(R Z2759 u38 38),(R Z2759 u38 38)⟩⟩,⟨⟨(R u103 Z336 103),Z3849,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u88 Z1241 88),Z5296,(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨Z2136,Z5841,Z2136,Z2136⟩,⟨(R u113 Z2939 113),Z7045,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z530,Z4358,Z530,Z530⟩,⟨(R Z1407 u92 92),Z5424,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2356 109),Z6070,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3074 u64 64),Z7375,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z894,Z4702,Z894,Z894⟩,⟨Z1553,Z5539,Z1553,Z1553⟩,⟨Z2574,Z6350,Z2574,Z2574⟩,⟨Z3359,Z7803,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3454,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z936,Z4796,Z936,Z936⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5578,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨Z2642,Z6412,Z2642,Z2642⟩⟩,⟨⟨(R Z166 u12 12),Z3710,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R Z1119 u24 24),(R (R Z5207 u63 63) u127 127),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u102 (R Z1973 u101 101) 102),Z5712,(R u102 (R Z1973 u101 101) 102),(R u102 (R Z1973 u101 101) 102)⟩,⟨Z2794,(R Z6712 u64 64),Z2794,Z2794⟩⟩,⟨⟨(R u88 Z382 88),Z3994,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u93 Z1292 93),Z5325,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2215 u35 35),(R (R Z5867 u63 63) u127 127),(R Z2215 u35 35),(R Z2215 u35 35)⟩,⟨Z2982,Z7104,Z2982,Z2982⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4442,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R Z1439 u12 12),Z5454,(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨(R u80 Z2481 80),Z6138,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3195,Z7559,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3503,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z980,(R (R Z4825 u63 63) u127 127),Z980,Z980⟩,⟨(R u102 Z1750 102),(R (R Z5607 u63 63) u127 127),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2665,(R Z6512 u92 92),Z2665,Z2665⟩⟩,⟨⟨(R u65 Z226 65),Z3763,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1166,Z5236,Z1166,Z1166⟩,⟨(R (R Z2053 u38 38) u39 39),Z5744,(R (R Z2053 u38 38) u39 39),(R (R Z2053 u38 38) u39 39)⟩,⟨Z2852,(R Z6836 u92 92),Z2852,Z2852⟩⟩,⟨⟨(R u1 Z408 1),Z4214,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1341,(R (R Z5362 u63 63) u127 127),Z1341,Z1341⟩,⟨(R u44 Z2256 44),Z5976,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z2998,Z7170,Z2998,Z2998⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z4526,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u93 Z1490 93),Z5491,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2511 113),(R Z6190 u92 92),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3309,(R Z7622 u64 64),Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3572,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1005,Z4854,Z1005,Z1005⟩,⟨(R u44 Z1829 44),Z5645,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u49 Z2682 49),Z6560,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z294 u78 78),Z3816,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u88 Z1228 88),Z5266,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u102 Z2071 102),(R (R Z5778 u63 63) u127 127),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u88 Z2884 88),(R Z6931 u64 64),(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨(R Z483 u12 12),Z4302,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1369,Z5408,Z1369,Z1369⟩,⟨(R u109 Z2320 109),Z6020,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3051 u127 127),Z7312,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4650,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5519,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u49 Z2531 49),Z6244,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3327,(R (R Z7722 u64 64) u92 92),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3618,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u29 Z1044 29),(R (R Z4893 u63 63) u127 127),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1856,(R (R Z5671 u63 63) u127 127),Z1856,Z1856⟩,⟨(R u102 Z2768 102),(R Z6672 u64 64),(R u102 Z2768 102),(R u102 Z2768 102)⟩⟩,⟨⟨Z343,Z3855,Z343,Z343⟩,⟨(R u88 Z1245 88),Z5301,(R u88 Z1245 88),(R u88 Z1245 88)⟩,⟨Z2156,(R (R Z5846 u63 63) u127 127),Z2156,Z2156⟩,⟨Z2953,Z7058,Z2953,Z2953⟩⟩,⟨⟨(R Z536 u12 12),Z4370,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R Z1411 u92 92),(R (R Z5430 u63 63) u127 127),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2361 109),Z6084,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3089,Z7493,Z3089,Z3089⟩⟩,⟨⟨Z904,(R (R Z4718 u63 63) u127 127),Z904,Z904⟩,⟨(R u29 Z1564 29),Z5545,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2579 49),Z6362,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3382,(R Z7807 u64 64),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3460,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z945,Z4802,Z945,Z945⟩,⟨(R u80 Z1648 80),(R (R Z5583 u63 63) u127 127),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨Z2647,Z6428,Z2647,Z2647⟩⟩,⟨⟨(R u76 Z176 76),Z3729,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u88 Z1132 88),Z5216,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u103 (R u99 Z2009 99) 103),(R (R Z5716 u63 63) u127 127),(R u103 (R u99 Z2009 99) 103),(R u103 (R u99 Z2009 99) 103)⟩,⟨(R u103 Z2816 103),(R Z6747 u64 64),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u88 Z389 88),Z4011,(R u88 Z389 88),(R u88 Z389 88)⟩,⟨Z1307,Z5335,Z1307,Z1307⟩,⟨(R u99 Z2232 99),(R (R Z5871 u63 63) u127 127),(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨Z2986,(R Z7120 u92 92),Z2986,Z2986⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z4459,(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R u29 Z1472 29),Z5461,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u49 Z2493 49),Z6150,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3206,(R Z7580 u92 92),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3517,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z985,Z4833,Z985,Z985⟩,⟨(R u102 Z1757 102),Z5614,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2670,(R Z6524 u92 92),Z2670,Z2670⟩⟩,⟨⟨(R u14 Z249 14),Z3769,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R Z1171 u24 24),Z5242,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u103 (R u102 Z2058 102) 103),(R (R Z5749 u63 63) u127 127),(R u103 (R u102 Z2058 102) 103),(R u103 (R u102 Z2058 102) 103)⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z6847 u64 64),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u65 Z440 65),Z4254,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1351,Z5375,Z1351,Z1351⟩,⟨(R u44 (R Z2267 u12 12) 44),(R Z5988 u92 92),(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,⟨Z3028,(R Z7216 u92 92),Z3028,Z3028⟩⟩,⟨⟨(R u80 Z755 80),Z4546,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1494 93),Z5496,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2517 113),Z6210,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R Z3314 u127 127),(R Z7632 u64 64),(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩⟩,⟨⟨⟨Z87,Z3585,Z87,Z87⟩,⟨(R Z1015 u24 24),(R (R Z4858 u63 63) u127 127),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u44 Z1833 44),Z5650,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u113 Z2720 113),Z6606,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z308,Z3823,Z308,Z308⟩,⟨(R u88 Z1232 88),Z5273,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨(R u45 Z2096 45),(R (R Z5782 u63 63) u127 127),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2893,(R (R Z6991 u64 64) u92 92),Z2893,Z2893⟩⟩,⟨⟨(R u76 Z499 76),Z4318,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1381,Z5412,Z1381,Z1381⟩,⟨(R u109 (R Z2328 u101 101) 109),(R Z6028 u64 64),(R u109 (R Z2328 u101 101) 109),(R u109 (R Z2328 u101 101) 109)⟩,⟨Z3056,(R Z7345 u92 92),Z3056,Z3056⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4666,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5527,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u113 Z2551 113),Z6264,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3337,(R Z7730 u92 92),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3633,(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨(R u93 Z1076 93),(R (R Z4897 u63 63) u127 127),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R Z1894 u38 38) u39 39),(R (R Z5697 u63 63) u127 127),(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,⟨(R u102 Z2772 102),Z6680,(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨Z347,Z3861,Z347,Z347⟩,⟨(R u88 Z1249 88),Z5305,(R u88 Z1249 88),(R u88 Z1249 88)⟩,⟨Z2179,(R (R Z5851 u63 63) u127 127),Z2179,Z2179⟩,⟨Z2964,Z7064,Z2964,Z2964⟩⟩,⟨⟨(R u76 Z543 76),Z4394,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨Z1417,Z5437,Z1417,Z1417⟩,⟨(R u45 Z2386 45),(R Z6100 u64 64),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R (R Z3104 u92 92) u108 108),(R Z7516 u92 92),(R (R Z3104 u92 92) u108 108),(R (R Z3104 u92 92) u108 108)⟩⟩,⟨⟨Z920,(R (R Z4727 u63 63) u127 127),Z920,Z920⟩,⟨(R u93 Z1581 93),(R (R Z5550 u63 63) u127 127),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2602 113),Z6378,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3395,Z7815,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3488,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z957,Z4810,Z957,Z957⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5588,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2651,Z6440,Z2651,Z2651⟩⟩,⟨⟨(R u76 Z184 76),Z3735,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R u88 Z1136 88),Z5220,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R u103 (R u99 Z2021 99) 103),Z5735,(R u103 (R u99 Z2021 99) 103),(R u103 (R u99 Z2021 99) 103)⟩,⟨(R u103 Z2823 103),Z6798,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u88 (R u80 Z393 80) 88),Z4042,(R u88 (R u80 Z393 80) 88),(R u88 (R u80 Z393 80) 88)⟩,⟨Z1316,Z5342,Z1316,Z1316⟩,⟨(R u44 Z2243 44),Z5956,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z2990,Z7129,Z2990,Z2990⟩⟩,⟨⟨(R u14 Z688 14),Z4470,(R u14 Z688 14),(R u14 Z688 14)⟩,⟨(R u29 Z1477 29),Z5468,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2498 49),(R Z6166 u64 64),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3301,Z7589,Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3528,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z991,(R (R Z4837 u63 63) u127 127),Z991,Z991⟩,⟨(R u103 (R u99 Z1798 99) 103),Z5634,(R u103 (R u99 Z1798 99) 103),(R u103 (R u99 Z1798 99) 103)⟩,⟨Z2674,(R (R Z6532 u64 64) u92 92),Z2674,Z2674⟩⟩,⟨⟨(R u14 Z264 14),Z3794,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨(R u88 Z1177 88),(R (R Z5246 u63 63) u127 127),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨(R u103 Z2062 103),Z5769,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u88 Z2873 88),(R Z6862 u64 64),(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R u65 Z452 65),Z4270,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1355 u92 92),Z5380,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u45 Z2302 45),Z6000,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3035,(R (R Z7247 u64 64) u92 92),Z3035,Z3035⟩⟩,⟨⟨Z776,Z4561,Z776,Z776⟩,⟨(R u93 Z1498 93),Z5501,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2523 49),Z6220,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3318,(R Z7706 u92 92),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3594,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 Z1022 88),(R (R Z4867 u63 63) u127 127),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1837,Z5659,Z1837,Z1837⟩,⟨Z2743,Z6620,Z2743,Z2743⟩⟩,⟨⟨(R Z323 u39 39),Z3830,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u88 Z1237 88),Z5292,(R u88 Z1237 88),(R u88 Z1237 88)⟩,⟨(R u109 Z2121 109),Z5786,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2927 113),(R Z7035 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z510 u78 78),Z4349,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1402,(R (R Z5416 u63 63) u127 127),Z1402,Z1402⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6050,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨(R u44 Z3066 44),Z7371,(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4677,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1531 93),Z5535,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2555 113),Z6284,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3351,(R Z7758 u64 64),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z148,Z3641,Z148,Z148⟩,⟨(R u93 Z1088 93),Z4901,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u102 Z1964 102),(R (R Z5701 u63 63) u127 127),(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨(R u102 Z2776 102),(R Z6688 u64 64),(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨Z360,Z3874,Z360,Z360⟩,⟨(R u88 Z1253 88),(R (R Z5309 u63 63) u127 127),(R u88 Z1253 88),(R u88 Z1253 88)⟩,⟨(R Z2184 u108 108),Z5858,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2969,Z7087,Z2969,Z2969⟩⟩,⟨⟨(R u76 Z547 76),Z4409,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨Z1424,Z5441,Z1424,Z1424⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6114,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7530 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z924,Z4777,Z924,Z924⟩,⟨(R u93 Z1593 93),Z5569,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2612 113),Z6388,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3417,Z7840,Z3417,Z3417⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3430,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z932,Z4789,Z932,Z932⟩,⟨(R (R Z1629 u16 16) u64 64),Z5575,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 (R u99 Z2617 99) 113),(R Z6400 u64 64),(R u113 (R u99 Z2617 99) 113),(R u113 (R u99 Z2617 99) 113)⟩⟩,⟨⟨(R Z163 u12 12),Z3691,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1116 u24 24),Z5203,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u102 Z1969 102),(R (R Z5707 u63 63) u127 127),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2782,(R Z6706 u64 64),Z2782,Z2782⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3879,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u93 Z1281 93),Z5320,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2189,Z5863,Z2189,Z2189⟩,⟨Z2976,Z7101,Z2976,Z2976⟩⟩,⟨⟨Z555,Z4422,Z555,Z555⟩,⟨(R Z1436 u12 12),Z5451,(R Z1436 u12 12),(R Z1436 u12 12)⟩,⟨(R u80 Z2471 80),(R Z6128 u92 92),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨(R Z3181 u64 64),Z7544,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3498,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z967,Z4816,Z967,Z967⟩,⟨Z1736,Z5602,Z1736,Z1736⟩,⟨Z2662,(R Z6496 u92 92),Z2662,Z2662⟩⟩,⟨⟨(R u1 Z200 1),Z3758,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1160,Z5231,Z1160,Z1160⟩,⟨Z2048,Z5741,Z2048,Z2048⟩,⟨Z2841,(R Z6817 u64 64),Z2841,Z2841⟩⟩,⟨⟨(R u88 Z398 88),Z4194,(R u88 Z398 88),(R u88 Z398 88)⟩,⟨Z1327,Z5358,Z1327,Z1327⟩,⟨(R u44 Z2250 44),Z5966,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z2995,Z7150,Z2995,Z2995⟩⟩,⟨⟨Z724,(R (R Z4510 u63 63) u127 127),Z724,Z724⟩,⟨(R u93 Z1487 93),Z5488,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2507 113),Z6180,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3306,Z7609,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3540,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z999,(R (R Z4848 u63 63) u127 127),Z999,Z999⟩,⟨(R u103 (R u99 Z1810 99) 103),(R (R Z5642 u63 63) u127 127),(R u103 (R u99 Z1810 99) 103),(R u103 (R u99 Z1810 99) 103)⟩,⟨Z2679,Z6550,Z2679,Z2679⟩⟩,⟨⟨(R u102 Z286 102),Z3810,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u88 Z1183 88),Z5262,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R u102 Z2068 102),Z5775,(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨(R u88 Z2879 88),(R Z6880 u64 64),(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R u14 Z476 14),Z4297,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1360,(R (R Z5402 u63 63) u127 127),Z1360,Z1360⟩,⟨(R u109 Z2316 109),Z6014,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3048 u127 127),(R Z7271 u64 64),(R Z3048 u127 127),(R Z3048 u127 127)⟩⟩,⟨⟨(R u80 Z813 80),(R (R Z4585 u63 63) u127 127),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R (R Z5507 u63 63) u127 127),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u49 Z2528 49),(R Z6232 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3324,(R (R Z7711 u64 64) u92 92),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3615,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 Z1034 88),(R (R Z4888 u63 63) u127 127),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨(R u99 Z1850 99),Z5668,(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨Z2762,Z6660,Z2762,Z2762⟩⟩,⟨⟨Z340,Z3850,Z340,Z340⟩,⟨(R u88 Z1242 88),(R (R Z5297 u63 63) u127 127),(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨(R u44 Z2150 44),(R (R Z5842 u63 63) u127 127),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2942,Z7054,Z2942,Z2942⟩⟩,⟨⟨Z531,Z4361,Z531,Z531⟩,⟨(R Z1408 u92 92),Z5425,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 (R u102 Z2357 102) 109),Z6078,(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨Z3079,(R Z7376 u64 64),Z3079,Z3079⟩⟩,⟨⟨Z897,(R (R Z4705 u63 63) u127 127),Z897,Z897⟩,⟨(R u29 Z1554 29),Z5540,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2575,Z6352,Z2575,Z2575⟩,⟨Z3372,Z7804,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3455,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z941,Z4797,Z941,Z941⟩,⟨(R u88 (R u80 Z1640 80) 88),Z5579,(R u88 (R u80 Z1640 80) 88),(R u88 (R u80 Z1640 80) 88)⟩,⟨Z2644,Z6418,Z2644,Z2644⟩⟩,⟨⟨(R Z167 u12 12),Z3719,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R Z1121 u24 24),Z5208,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u102 (R Z1974 u101 101) 102),Z5713,(R u102 (R Z1974 u101 101) 102),(R u102 (R Z1974 u101 101) 102)⟩,⟨(R (R Z2808 u39 39) u63 63),Z6715,(R (R Z2808 u39 39) u63 63),(R (R Z2808 u39 39) u63 63)⟩⟩,⟨⟨(R u80 Z384 80),Z3998,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨(R u93 Z1293 93),(R (R Z5326 u63 63) u127 127),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u99 Z2229 99),(R (R Z5868 u63 63) u127 127),(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨Z2983,Z7105,Z2983,Z2983⟩⟩,⟨⟨(R u76 Z593 76),Z4450,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u29 Z1468 29),Z5457,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R Z2482 u108 108),Z6140,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3199,(R Z7560 u64 64),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3505,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z981,Z4827,Z981,Z981⟩,⟨(R u102 Z1751 102),Z5610,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2667,(R Z6514 u92 92),Z2667,Z2667⟩⟩,⟨⟨(R u65 Z232 65),Z3764,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1167,Z5237,Z1167,Z1167⟩,⟨(R (R Z2054 u38 38) u39 39),Z5745,(R (R Z2054 u38 38) u39 39),(R (R Z2054 u38 38) u39 39)⟩,⟨(R (R Z2862 u24 24) u64 64),(R (R Z6838 u64 64) u92 92),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R u1 Z420 1),Z4226,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1342,Z5368,Z1342,Z1342⟩,⟨(R u44 Z2259 44),Z5978,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z2999,Z7180,Z2999,Z2999⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z4534,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u93 Z1491 93),Z5492,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2512 113),(R Z6192 u92 92),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3311 u127 127),Z7625,(R Z3311 u127 127),(R Z3311 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3575,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1009,Z4855,Z1009,Z1009⟩,⟨Z1830,(R (R Z5646 u63 63) u127 127),Z1830,Z1830⟩,⟨(R u49 Z2687 49),Z6564,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z300,Z3817,Z300,Z300⟩,⟨(R u88 Z1229 88),(R (R Z5267 u63 63) u127 127),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R u102 Z2072 102),Z5779,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u88 Z2885 88),Z6951,(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨(R u76 Z488 76),Z4306,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1370,Z5409,Z1370,Z1370⟩,⟨(R u109 Z2321 109),Z6022,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3052,(R Z7319 u64 64),Z3052,Z3052⟩⟩,⟨⟨(R u80 (R Z827 u78 78) 80),Z4654,(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨(R u29 Z1507 29),(R (R Z5520 u63 63) u127 127),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2532 49),(R Z6250 u92 92),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3328,(R Z7725 u92 92),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3619,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u29 Z1057 29),Z4894,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1857,Z5688,Z1857,Z1857⟩,⟨Z2769,Z6674,Z2769,Z2769⟩⟩,⟨⟨(R u103 Z344 103),Z3856,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u88 Z1246 88),(R (R Z5302 u63 63) u127 127),(R u88 Z1246 88),(R u88 Z1246 88)⟩,⟨Z2161,Z5847,Z2161,Z2161⟩,⟨Z2958,Z7060,Z2958,Z2958⟩⟩,⟨⟨(R u76 Z539 76),Z4374,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨Z1412,Z5432,Z1412,Z1412⟩,⟨(R u109 (R u102 Z2363 102) 109),Z6094,(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,⟨(R (R Z3101 u92 92) u108 108),Z7495,(R (R Z3101 u92 92) u108 108),(R (R Z3101 u92 92) u108 108)⟩⟩,⟨⟨Z906,(R (R Z4719 u63 63) u127 127),Z906,Z906⟩,⟨(R u29 Z1565 29),Z5547,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2586 49),Z6364,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3385,Z7810,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3462,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z953,Z4806,Z953,Z953⟩,⟨(R u88 (R u80 Z1652 80) 88),Z5584,(R u88 (R u80 Z1652 80) 88),(R u88 (R u80 Z1652 80) 88)⟩,⟨Z2648,Z6430,Z2648,Z2648⟩⟩,⟨⟨(R u76 Z178 76),Z3730,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u88 Z1133 88),Z5217,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u103 (R u99 Z2010 99) 103),Z5732,(R u103 (R u99 Z2010 99) 103),(R u103 (R u99 Z2010 99) 103)⟩,⟨Z2817,(R Z6778 u64 64),Z2817,Z2817⟩⟩,⟨⟨(R u80 Z390 80),Z4022,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1309,Z5338,Z1309,Z1309⟩,⟨(R u99 Z2233 99),(R (R Z5872 u63 63) u127 127),(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨Z2987,(R Z7125 u92 92),Z2987,Z2987⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4462,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1473 29),Z5462,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2494 49),Z6152,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3207,(R Z7582 u92 92),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3521,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z986,Z4834,Z986,Z986⟩,⟨(R Z1762 u97 97),Z5615,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨Z2671,(R Z6528 u92 92),Z2671,Z2671⟩⟩,⟨⟨(R u14 Z255 14),Z3773,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R Z1172 u24 24),Z5243,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u103 (R u102 Z2059 102) 103),Z5750,(R u103 (R u102 Z2059 102) 103),(R u103 (R u102 Z2059 102) 103)⟩,⟨Z2867,Z6857,Z2867,Z2867⟩⟩,⟨⟨(R u65 Z441 65),Z4258,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1352,Z5377,Z1352,Z1352⟩,⟨(R u44 (R Z2268 u12 12) 44),Z5990,(R u44 (R Z2268 u12 12) 44),(R u44 (R Z2268 u12 12) 44)⟩,⟨Z3029,Z7219,Z3029,Z3029⟩⟩,⟨⟨(R u80 Z757 80),(R (R Z4549 u63 63) u127 127),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1495 93),Z5497,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2519 113),Z6212,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R Z3315 u127 127),(R Z7689 u92 92),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩⟩,⟨⟨⟨Z88,Z3586,Z88,Z88⟩,⟨(R u88 Z1016 88),Z4861,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1834,(R (R Z5651 u63 63) u127 127),Z1834,Z1834⟩,⟨(R Z2731 u101 101),Z6608,(R Z2731 u101 101),(R Z2731 u101 101)⟩⟩,⟨⟨Z314,Z3824,Z314,Z314⟩,⟨(R u88 Z1233 88),Z5274,(R u88 Z1233 88),(R u88 Z1233 88)⟩,⟨(R u109 Z2110 109),Z5783,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u49 Z2895 49),(R Z7015 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u76 Z500 76),Z4322,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1382,Z5413,Z1382,Z1382⟩,⟨Z2329,Z6030,Z2329,Z2329⟩,⟨(R u44 Z3060 44),(R (R Z7352 u64 64) u92 92),(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4669 u63 63) u127 127),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1527 93),Z5529,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2552 113),Z6270,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3339,(R (R Z7731 u64 64) u92 92),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3635,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨(R u93 Z1077 93),Z4898,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u102 Z1961 102),Z5698,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨Z2773,Z6682,Z2773,Z2773⟩⟩,⟨⟨Z353,Z3866,Z353,Z353⟩,⟨(R u88 Z1250 88),(R (R Z5306 u63 63) u127 127),(R u88 Z1250 88),(R u88 Z1250 88)⟩,⟨Z2180,(R (R Z5852 u63 63) u127 127),Z2180,Z2180⟩,⟨Z2965,Z7065,Z2965,Z2965⟩⟩,⟨⟨(R u76 Z544 76),Z4402,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨Z1418,Z5438,Z1418,Z1418⟩,⟨(R u45 Z2395 45),Z6102,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7519 u92 92),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z921,(R (R Z4730 u63 63) u127 127),Z921,Z921⟩,⟨(R u93 Z1582 93),Z5566,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2603 113),Z6380,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3412,(R Z7816 u64 64),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3489,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z958,Z4811,Z958,Z958⟩,⟨Z1712,Z5593,Z1712,Z1712⟩,⟨Z2652,Z6444,Z2652,Z2652⟩⟩,⟨⟨(R u76 Z185 76),Z3737,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u88 Z1137 88),(R (R Z5221 u63 63) u127 127),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u103 (R u99 Z2022 99) 103),Z5736,(R u103 (R u99 Z2022 99) 103),(R u103 (R u99 Z2022 99) 103)⟩,⟨(R u103 Z2829 103),Z6800,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u80 Z394 80),(R (R Z4045 u63 63) u127 127),(R u80 Z394 80),(R u80 Z394 80)⟩,⟨Z1317,Z5345,Z1317,Z1317⟩,⟨(R u44 Z2244 44),Z5958,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z2991,Z7131,Z2991,Z2991⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4474,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5469,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u49 Z2499 49),(R Z6168 u64 64),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3302,(R Z7596 u64 64),Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3531,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z992,Z4839,Z992,Z992⟩,⟨(R u99 Z1799 99),Z5635,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨Z2675,Z6538,Z2675,Z2675⟩⟩,⟨⟨(R Z270 u38 38),Z3795,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u88 Z1179 88),Z5253,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨(R u103 Z2063 103),Z5770,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨(R u88 Z2875 88),Z6871,(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨Z455,Z4274,Z455,Z455⟩,⟨(R Z1356 u92 92),(R (R Z5381 u63 63) u127 127),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u45 Z2304 45),Z6006,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3041,Z7266,Z3041,Z3041⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),Z4562,(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R u93 Z1499 93),(R (R Z5502 u63 63) u127 127),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2524 49),Z6224,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3319,(R Z7707 u92 92),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3595,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1025,Z4884,Z1025,Z1025⟩,⟨(R u44 Z1838 44),Z5661,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2749,(R Z6626 u64 64),Z2749,Z2749⟩⟩,⟨⟨(R Z326 u39 39),Z3832,(R Z326 u39 39),(R Z326 u39 39)⟩,⟨(R u88 Z1238 88),Z5293,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨(R u109 Z2122 109),(R (R Z5787 u63 63) u127 127),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2928 113),Z7037,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z512,Z4350,Z512,Z512⟩,⟨Z1403,(R (R Z5417 u63 63) u127 127),Z1403,Z1403⟩,⟨(R u45 Z2335 45),Z6052,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3067,Z7372,Z3067,Z3067⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4685,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1533 93),Z5536,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2556 113),Z6288,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3352,Z7761,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z153,Z3661,Z153,Z153⟩,⟨Z1095,(R (R Z4902 u63 63) u127 127),Z1095,Z1095⟩,⟨(R u102 Z1965 102),Z5702,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u102 Z2777 102),Z6692,(R u102 Z2777 102),(R u102 Z2777 102)⟩⟩,⟨⟨Z366,Z3875,Z366,Z366⟩,⟨Z1254,Z5310,Z1254,Z1254⟩,⟨(R Z2185 u108 108),(R (R Z5859 u63 63) u127 127),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2970,(R Z7094 u64 64),Z2970,Z2970⟩⟩,⟨⟨(R u76 Z548 76),Z4413,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨Z1426,(R (R Z5442 u63 63) u127 127),Z1426,Z1426⟩,⟨(R u109 Z2421 109),Z6116,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3158,Z7540,Z3158,Z3158⟩⟩,⟨⟨Z926,Z4781,Z926,Z926⟩,⟨(R Z1604 u127 127),Z5570,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 (R u99 Z2613 99) 113),Z6392,(R u113 (R u99 Z2613 99) 113),(R u113 (R u99 Z2613 99) 113)⟩,⟨Z3418,Z7844,Z3418,Z3418⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3451,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z933,Z4793,Z933,Z933⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z5576 u63 63) u127 127),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨Z2628,(R Z6406 u92 92),Z2628,Z2628⟩⟩,⟨⟨Z164,Z3694,Z164,Z164⟩,⟨(R Z1117 u24 24),Z5205,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u102 (R Z1971 u101 101) 102),Z5710,(R u102 (R Z1971 u101 101) 102),(R u102 (R Z1971 u101 101) 102)⟩,⟨Z2787,(R Z6708 u64 64),Z2787,Z2787⟩⟩,⟨⟨Z380,Z3881,Z380,Z380⟩,⟨(R u93 Z1286 93),Z5322,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u44 Z2193 44),(R (R Z5865 u63 63) u127 127),(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨Z2978,Z7102,Z2978,Z2978⟩⟩,⟨⟨Z557,Z4426,Z557,Z557⟩,⟨(R Z1437 u12 12),Z5452,(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u80 Z2476 80),Z6130,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R Z3182 u64 64),(R Z7545 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3500,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z971,Z4819,Z971,Z971⟩,⟨(R Z1737 u38 38),Z5603,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2663,(R Z6504 u92 92),Z2663,Z2663⟩⟩,⟨⟨(R u1 Z206 1),Z3759,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1161,Z5232,Z1161,Z1161⟩,⟨Z2049,(R (R Z5742 u63 63) u127 127),Z2049,Z2049⟩,⟨Z2843,(R Z6831 u92 92),Z2843,Z2843⟩⟩,⟨⟨(R u88 (R u80 Z399 80) 88),Z4202,(R u88 (R u80 Z399 80) 88),(R u88 (R u80 Z399 80) 88)⟩,⟨Z1329,Z5359,Z1329,Z1329⟩,⟨(R u44 Z2253 44),Z5968,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z2996,(R Z7162 u64 64),Z2996,Z2996⟩⟩,⟨⟨Z741,Z4514,Z741,Z741⟩,⟨(R u93 Z1488 93),Z5489,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2508 113),Z6182,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3307,Z7610,Z3307,Z3307⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3564,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1003,Z4849,Z1003,Z1003⟩,⟨(R u99 (R Z1815 u97 97) 99),Z5643,(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨Z2680,Z6552,Z2680,Z2680⟩⟩,⟨⟨(R u102 Z289 102),Z3813,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u88 Z1184 88),Z5263,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R u102 Z2069 102),Z5776,(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨(R u88 Z2881 88),(R Z6882 u64 64),(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨(R u14 Z477 14),Z4298,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨Z1362,Z5404,Z1362,Z1362⟩,⟨(R u109 Z2317 109),Z6016,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3049,Z7285,Z3049,Z3049⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),(R (R Z4587 u63 63) u127 127),(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R u29 Z1504 29),(R (R Z5508 u63 63) u127 127),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2529 49),Z6238,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3325,(R Z7720 u92 92),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3616,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1039 u92 92),Z4891,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u99 Z1851 99),Z5669,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R u102 Z2763 102),Z6664,(R u102 Z2763 102),(R u102 Z2763 102)⟩⟩,⟨⟨(R u103 Z341 103),Z3852,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u88 Z1243 88),Z5299,(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨(R u44 Z2151 44),Z5844,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2946,Z7055,Z2946,Z2946⟩⟩,⟨⟨(R Z533 u12 12),Z4362,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R Z1409 u92 92),Z5426,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2358 109),Z6080,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3080,Z7390,Z3080,Z3080⟩⟩,⟨⟨Z900,(R (R Z4706 u63 63) u127 127),Z900,Z900⟩,⟨(R u29 Z1555 29),(R (R Z5541 u63 63) u127 127),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2576 49),(R Z6358 u92 92),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3373,Z7805,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3456,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z943,(R (R Z4798 u63 63) u127 127),Z943,Z943⟩,⟨(R u88 (R u80 Z1646 80) 88),(R (R Z5580 u63 63) u127 127),(R u88 (R u80 Z1646 80) 88),(R u88 (R u80 Z1646 80) 88)⟩,⟨Z2645,Z6420,Z2645,Z2645⟩⟩,⟨⟨(R u76 Z172 76),Z3725,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R u88 Z1122 88),Z5212,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R u102 (R Z1975 u101 101) 102),Z5714,(R u102 (R Z1975 u101 101) 102),(R u102 (R Z1975 u101 101) 102)⟩,⟨(R Z2809 u63 63),Z6729,(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨(R u88 Z385 88),Z4006,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u93 Z1299 93),Z5330,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u99 Z2230 99),Z5869,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z2984,(R Z7106 u64 64),Z2984,Z2984⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4454,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u29 Z1469 29),Z5458,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u49 Z2490 49),Z6146,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3200,(R Z7563 u64 64),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3506,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z983,Z4828,Z983,Z983⟩,⟨(R u102 Z1755 102),Z5612,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2668,(R Z6516 u92 92),Z2668,Z2668⟩⟩,⟨⟨(R Z244 u101 101),Z3765,(R Z244 u101 101),(R Z244 u101 101)⟩,⟨(R Z1169 u24 24),Z5240,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R Z2056 u38 38),(R (R Z5746 u63 63) u127 127),(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R (R Z2864 u24 24) u64 64),Z6840,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4250 u63 63) u127 127),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1343,Z5369,Z1343,Z1343⟩,⟨(R u44 (R Z2265 u12 12) 44),Z5980,(R u44 (R Z2265 u12 12) 44),(R u44 (R Z2265 u12 12) 44)⟩,⟨(R Z3022 u63 63),Z7207,(R Z3022 u63 63),(R Z3022 u63 63)⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4538,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u93 Z1492 93),(R (R Z5493 u63 63) u127 127),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2514 113),Z6196,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R Z3312 u127 127),(R Z7626 u64 64),(R Z3312 u127 127),(R Z3312 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3581,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1010 u24 24),Z4856,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1831,Z5647,Z1831,Z1831⟩,⟨(R u49 Z2688 49),(R Z6567 u64 64),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z302,Z3818,Z302,Z302⟩,⟨(R u88 Z1230 88),Z5270,(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨Z2083,Z5780,Z2083,Z2083⟩,⟨(R u88 Z2886 88),(R Z6958 u64 64),(R u88 Z2886 88),(R u88 Z2886 88)⟩⟩,⟨⟨(R u76 Z489 76),(R (R Z4310 u63 63) u127 127),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1374,Z5410,Z1374,Z1374⟩,⟨(R u109 Z2323 109),Z6024,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3054,Z7324,Z3054,Z3054⟩⟩,⟨⟨Z830,Z4662,Z830,Z830⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5522,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u113 Z2549 113),(R Z6252 u92 92),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3333,(R (R Z7726 u64 64) u92 92),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3620,(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨Z1065,Z4895,Z1065,Z1065⟩,⟨Z1860,Z5691,Z1860,Z1860⟩,⟨(R u102 Z2770 102),Z6676,(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨(R u103 Z345 103),Z3857,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u88 Z1247 88),Z5303,(R u88 Z1247 88),(R u88 Z1247 88)⟩,⟨Z2170,(R (R Z5849 u63 63) u127 127),Z2170,Z2170⟩,⟨Z2959,Z7062,Z2959,Z2959⟩⟩,⟨⟨(R u76 Z541 76),Z4375,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨Z1414,Z5433,Z1414,Z1414⟩,⟨Z2382,Z6096,Z2382,Z2382⟩,⟨(R (R Z3102 u92 92) u108 108),(R Z7500 u64 64),(R (R Z3102 u92 92) u108 108),(R (R Z3102 u92 92) u108 108)⟩⟩,⟨⟨Z907,Z4722,Z907,Z907⟩,⟨(R u29 Z1567 29),Z5548,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2588 49),Z6370,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3386,(R Z7811 u64 64),Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3464,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z954,Z4807,Z954,Z954⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5585 u63 63) u127 127),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2649,Z6432,Z2649,Z2649⟩⟩,⟨⟨(R u76 Z181 76),Z3732,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u88 Z1134 88),Z5218,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u103 Z2013 103),Z5733,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u103 Z2819 103),Z6793,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u88 Z391 88),Z4030,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1310,(R (R Z5339 u63 63) u127 127),Z1310,Z1310⟩,⟨(R u99 Z2235 99),Z5935,(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨Z2988,(R Z7126 u92 92),Z2988,Z2988⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4466 u63 63) u127 127),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1474 29),(R (R Z5463 u63 63) u127 127),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u49 Z2496 49),Z6158,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3208,(R Z7585 u92 92),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3525,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z988,Z4835,Z988,Z988⟩,⟨(R u103 (R u99 Z1796 99) 103),(R (R Z5616 u63 63) u127 127),(R u103 (R u99 Z1796 99) 103),(R u103 (R u99 Z1796 99) 103)⟩,⟨Z2672,(R (R Z6530 u64 64) u92 92),Z2672,Z2672⟩⟩,⟨⟨(R u14 Z258 14),Z3774,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨(R Z1173 u24 24),Z5244,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u103 (R u102 Z2060 102) 103),(R (R Z5751 u63 63) u127 127),(R u103 (R u102 Z2060 102) 103),(R u103 (R u102 Z2060 102) 103)⟩,⟨Z2868,Z6858,Z2868,Z2868⟩⟩,⟨⟨(R u65 Z446 65),Z4262,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1353,Z5378,Z1353,Z1353⟩,⟨(R u45 Z2297 45),Z5992,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3033,(R Z7226 u64 64),Z3033,Z3033⟩⟩,⟨⟨(R u80 Z758 80),(R (R Z4550 u63 63) u127 127),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1496 93),(R (R Z5498 u63 63) u127 127),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 (R Z2521 u97 97) 113),Z6214,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,⟨Z3316,(R Z7694 u92 92),Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3589,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1019,Z4865,Z1019,Z1019⟩,⟨(R u44 Z1835 44),(R (R Z5652 u63 63) u127 127),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2734,Z6610,Z2734,Z2734⟩⟩,⟨⟨Z317,Z3827,Z317,Z317⟩,⟨(R u88 Z1234 88),Z5275,(R u88 Z1234 88),(R u88 Z1234 88)⟩,⟨(R u109 Z2115 109),Z5784,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u49 Z2901 49),Z7029,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u76 Z501 76),Z4326,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1400,(R (R Z5414 u63 63) u127 127),Z1400,Z1400⟩,⟨(R u45 Z2330 45),Z6034,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3061,Z7354,Z3061,Z3061⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4670 u63 63) u127 127),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1528 93),(R (R Z5531 u63 63) u127 127),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2553 113),Z6272,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3341,Z7742,Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z141,Z3637,Z141,Z141⟩,⟨(R u93 Z1082 93),Z4899,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u102 Z1962 102),Z5699,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u102 Z2774 102),Z6683,(R u102 Z2774 102),(R u102 Z2774 102)⟩⟩,⟨⟨Z354,Z3868,Z354,Z354⟩,⟨(R u88 Z1251 88),Z5307,(R u88 Z1251 88),(R u88 Z1251 88)⟩,⟨Z2182,(R (R Z5856 u63 63) u127 127),Z2182,Z2182⟩,⟨Z2967,Z7082,Z2967,Z2967⟩⟩,⟨⟨(R u76 Z545 76),Z4405,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨Z1420,Z5439,Z1420,Z1420⟩,⟨(R u109 Z2409 109),Z6106,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7521 u64 64) u92 92),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z922,(R (R Z4731 u63 63) u127 127),Z922,Z922⟩,⟨(R u93 Z1590 93),Z5567,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 (R u99 Z2604 99) 113),Z6382,(R u113 (R u99 Z2604 99) 113),(R u113 (R u99 Z2604 99) 113)⟩,⟨Z3413,Z7835,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3493,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z959,(R (R Z4812 u63 63) u127 127),Z959,Z959⟩,⟨(R Z1733 u38 38),Z5595,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2653,(R Z6446 u64 64),Z2653,Z2653⟩⟩,⟨⟨(R u76 Z187 76),Z3739,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1140,Z5223,Z1140,Z1140⟩,⟨(R u103 (R Z2027 u101 101) 103),(R (R Z5737 u63 63) u127 127),(R u103 (R Z2027 u101 101) 103),(R u103 (R Z2027 u101 101) 103)⟩,⟨(R u103 Z2832 103),(R Z6805 u64 64),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u88 Z395 88),(R (R Z4046 u63 63) u127 127),(R u88 Z395 88),(R u88 Z395 88)⟩,⟨Z1321,Z5347,Z1321,Z1321⟩,⟨(R u44 Z2245 44),Z5960,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z2992,Z7133,Z2992,Z2992⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4475,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u93 Z1484 93),Z5470,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2501 49),Z6170,(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨Z3303,Z7606,Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3533,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z993,Z4845,Z993,Z993⟩,⟨(R u99 Z1800 99),Z5636,(R u99 Z1800 99),(R u99 Z1800 99)⟩,⟨Z2676,Z6540,Z2676,Z2676⟩⟩,⟨⟨Z276,Z3797,Z276,Z276⟩,⟨(R u88 Z1180 88),Z5255,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R u103 Z2064 103),Z5771,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u88 Z2876 88),(R Z6873 u64 64),(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨Z459,Z4286,Z459,Z459⟩,⟨(R Z1357 u92 92),Z5398,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u45 (R Z2312 u13 13) 45),Z6008,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z3045,Z7267,Z3045,Z3045⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4574,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨Z1500,Z5503,Z1500,Z1500⟩,⟨(R u49 Z2525 49),Z6228,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3320,(R Z7708 u92 92),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3596,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u88 Z1027 88),Z4885,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R u99 Z1845 99),(R (R Z5662 u63 63) u127 127),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨Z2752,(R Z6628 u64 64),Z2752,Z2752⟩⟩,⟨⟨(R u103 Z330 103),Z3843,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u88 Z1239 88),Z5294,(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨(R u109 Z2128 109),(R (R Z5788 u63 63) u127 127),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u113 Z2933 113),Z7040,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z524,Z4354,Z524,Z524⟩,⟨Z1404,Z5418,Z1404,Z1404⟩,⟨(R u45 (R u14 Z2336 14) 45),(R Z6058 u92 92),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨(R u44 Z3068 44),Z7373,(R u44 Z3068 44),(R u44 Z3068 44)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4690 u63 63) u127 127),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1535 93),Z5537,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2557 113),(R Z6290 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3355,(R Z7762 u64 64),Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z154,Z3665,Z154,Z154⟩,⟨Z1105,(R (R Z4903 u63 63) u127 127),Z1105,Z1105⟩,⟨(R u102 Z1966 102),(R (R Z5704 u63 63) u127 127),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z2778,Z6696,Z2778,Z2778⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3876,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u29 Z1255 29),(R (R Z5311 u63 63) u127 127),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2186 u108 108),Z5860,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2972,(R Z7096 u92 92),Z2972,Z2972⟩⟩,⟨⟨Z550,Z4414,Z550,Z550⟩,⟨Z1428,Z5443,Z1428,Z1428⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6118,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3175,Z7541,Z3175,Z3175⟩⟩,⟨⟨Z927,Z4782,Z927,Z927⟩,⟨Z1606,(R (R Z5571 u63 63) u127 127),Z1606,Z1606⟩,⟨(R u113 Z2614 113),Z6396,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3422,Z7846,Z3422,Z3422⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3452,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z934,Z4794,Z934,Z934⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5577,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨Z2640,(R Z6408 u92 92),Z2640,Z2640⟩⟩,⟨⟨(R Z165 u12 12),Z3696,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R Z1118 u24 24),Z5206,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u102 (R Z1972 u101 101) 102),Z5711,(R u102 (R Z1972 u101 101) 102),(R u102 (R Z1972 u101 101) 102)⟩,⟨Z2791,(R Z6710 u64 64),Z2791,Z2791⟩⟩,⟨⟨(R u80 Z381 80),Z3947,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R u93 Z1287 93),Z5324,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u44 Z2199 44),Z5866,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z2979,Z7103,Z2979,Z2979⟩⟩,⟨⟨Z564,Z4430,Z564,Z564⟩,⟨(R Z1438 u12 12),(R (R Z5453 u63 63) u127 127),(R Z1438 u12 12),(R Z1438 u12 12)⟩,⟨(R u80 Z2477 80),Z6132,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3183,(R Z7556 u64 64),Z3183,Z3183⟩⟩⟩,⟨⟨⟨Z35,Z3501,Z35,Z35⟩,⟨Z979,Z4823,Z979,Z979⟩,⟨(R u102 Z1749 102),Z5606,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨Z2664,(R Z6510 u92 92),Z2664,Z2664⟩⟩,⟨⟨(R u65 Z221 65),Z3762,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1165,(R (R Z5234 u63 63) u127 127),Z1165,Z1165⟩,⟨Z2050,Z5743,Z2050,Z2050⟩,⟨Z2846,(R Z6833 u92 92),Z2846,Z2846⟩⟩,⟨⟨Z406,Z4206,Z406,Z406⟩,⟨Z1330,Z5360,Z1330,Z1330⟩,⟨(R u44 Z2254 44),Z5974,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z2997,Z7165,Z2997,Z2997⟩⟩,⟨⟨Z742,Z4525,Z742,Z742⟩,⟨(R u93 Z1489 93),Z5490,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2510 113),Z6184,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3308,(R Z7611 u64 64),Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3566,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1004,Z4852,Z1004,Z1004⟩,⟨Z1818,Z5644,Z1818,Z1818⟩,⟨Z2681,Z6556,Z2681,Z2681⟩⟩,⟨⟨(R u102 Z292 102),Z3814,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1200,Z5265,Z1200,Z1200⟩,⟨(R u102 Z2070 102),Z5777,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u88 Z2882 88),Z6911,(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨(R u14 Z478 14),Z4299,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1368,(R (R Z5407 u63 63) u127 127),Z1368,Z1368⟩,⟨(R u109 Z2318 109),Z6018,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3050 u127 127),(R Z7291 u64 64),(R Z3050 u127 127),(R Z3050 u127 127)⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z4649,(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R u29 Z1505 29),Z5516,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2530 49),Z6240,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3326,(R Z7721 u92 92),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3617,(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨Z1042,Z4892,Z1042,Z1042⟩,⟨(R u99 Z1854 99),Z5670,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨Z2764,Z6668,Z2764,Z2764⟩⟩,⟨⟨(R u103 Z342 103),Z3854,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u88 Z1244 88),Z5300,(R u88 Z1244 88),(R u88 Z1244 88)⟩,⟨(R u44 Z2152 44),Z5845,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2952,(R Z7057 u92 92),Z2952,Z2952⟩⟩,⟨⟨(R Z534 u12 12),(R (R Z4366 u63 63) u127 127),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R Z1410 u92 92),Z5429,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 (R u102 Z2360 102) 109),Z6082,(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,⟨Z3083,(R Z7490 u92 92),Z3083,Z3083⟩⟩,⟨⟨Z901,(R (R Z4707 u63 63) u127 127),Z901,Z901⟩,⟨(R u29 Z1556 29),Z5544,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2577 49),(R Z6360 u92 92),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3375,Z7806,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3458,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z944,Z4800,Z944,Z944⟩,⟨(R u88 Z1647 88),Z5581,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨Z2646,Z6426,Z2646,Z2646⟩⟩,⟨⟨(R u76 Z175 76),Z3726,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R u88 Z1124 88),Z5215,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R u103 (R u99 Z2008 99) 103),Z5715,(R u103 (R u99 Z2008 99) 103),(R u103 (R u99 Z2008 99) 103)⟩,⟨(R Z2810 u39 39),(R Z6730 u64 64),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u88 (R u80 Z387 80) 88),Z4010,(R u88 (R u80 Z387 80) 88),(R u88 (R u80 Z387 80) 88)⟩,⟨Z1304,Z5333,Z1304,Z1304⟩,⟨Z2231,(R (R Z5870 u63 63) u127 127),Z2231,Z2231⟩,⟨Z2985,(R Z7118 u92 92),Z2985,Z2985⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4458,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u29 Z1470 29),Z5459,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u49 Z2492 49),Z6148,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3205,(R Z7565 u64 64),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3512,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z984,Z4831,Z984,Z984⟩,⟨(R u102 Z1756 102),Z5613,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2669,(R Z6520 u92 92),Z2669,Z2669⟩⟩,⟨⟨Z247,Z3767,Z247,Z247⟩,⟨(R Z1170 u24 24),Z5241,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u103 (R u102 Z2057 102) 103),Z5747,(R u103 (R u102 Z2057 102) 103),(R u103 (R u102 Z2057 102) 103)⟩,⟨(R (R Z2865 u24 24) u64 64),Z6842,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4251 u63 63) u127 127),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1350,(R (R Z5372 u63 63) u127 127),Z1350,Z1350⟩,⟨(R u44 (R Z2266 u12 12) 44),(R Z5986 u92 92),(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,⟨Z3023,(R Z7214 u64 64),Z3023,Z3023⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4542,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u93 Z1493 93),Z5494,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2515 113),Z6204,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R Z3313 u127 127),(R Z7631 u64 64),(R Z3313 u127 127),(R Z3313 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3582,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1011 u24 24),Z4857,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R u44 Z1832 44),(R (R Z5649 u63 63) u127 127),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u113 Z2708 113),(R Z6568 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z305,Z3820,Z305,Z305⟩,⟨(R u88 Z1231 88),Z5271,(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨(R u45 Z2084 45),Z5781,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2887,(R Z6970 u64 64),Z2887,Z2887⟩⟩,⟨⟨Z495,Z4314,Z495,Z495⟩,⟨Z1380,(R (R Z5411 u63 63) u127 127),Z1380,Z1380⟩,⟨(R u109 Z2324 109),(R Z6026 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u44 Z3055 44),(R Z7331 u64 64),(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4665,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1509 29),Z5526,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2550 113),Z6256,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3335,(R (R Z7729 u64 64) u92 92),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3632,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1070 93),Z4896,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1870 u108 108),(R (R Z5692 u63 63) u127 127),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2771,Z6678,Z2771,Z2771⟩⟩,⟨⟨(R u103 Z346 103),Z3860,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u88 Z1248 88),Z5304,(R u88 Z1248 88),(R u88 Z1248 88)⟩,⟨Z2171,Z5850,Z2171,Z2171⟩,⟨Z2962,Z7063,Z2962,Z2962⟩⟩,⟨⟨(R u76 Z542 76),Z4382,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨Z1415,Z5436,Z1415,Z1415⟩,⟨(R u45 Z2383 45),(R Z6098 u64 64),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R (R Z3103 u92 92) u108 108),(R Z7514 u92 92),(R (R Z3103 u92 92) u108 108),(R (R Z3103 u92 92) u108 108)⟩⟩,⟨⟨Z908,(R (R Z4726 u63 63) u127 127),Z908,Z908⟩,⟨(R u93 Z1580 93),Z5549,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2590 49),Z6372,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3393,Z7813,Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3467,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z955,Z4808,Z955,Z955⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5586 u63 63) u127 127),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2650,Z6436,Z2650,Z2650⟩⟩,⟨⟨(R u76 Z182 76),Z3733,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u88 Z1135 88),Z5219,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R u103 (R u99 Z2020 99) 103),Z5734,(R u103 (R u99 Z2020 99) 103),(R u103 (R u99 Z2020 99) 103)⟩,⟨Z2820,(R Z6795 u92 92),Z2820,Z2820⟩⟩,⟨⟨Z392,Z4041,Z392,Z392⟩,⟨Z1315,Z5340,Z1315,Z1315⟩,⟨(R Z2238 u108 108),Z5954,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z2989,(R (R Z7127 u64 64) u92 92),Z2989,Z2989⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4467 u63 63) u127 127),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1476 29),Z5467,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u49 Z2497 49),Z6164,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3209,(R (R Z7587 u64 64) u92 92),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3527,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z989,Z4836,Z989,Z989⟩,⟨(R u103 (R u99 Z1797 99) 103),Z5633,(R u103 (R u99 Z1797 99) 103),(R u103 (R u99 Z1797 99) 103)⟩,⟨Z2673,(R (R Z6531 u64 64) u92 92),Z2673,Z2673⟩⟩,⟨⟨(R u14 Z261 14),Z3793,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R u88 Z1175 88),Z5245,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R u103 Z2061 103),(R (R Z5752 u63 63) u127 127),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2871,Z6860,Z2871,Z2871⟩⟩,⟨⟨(R u65 Z447 65),Z4266,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1354 u92 92),Z5379,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u45 Z2300 45),Z5998,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3034,(R Z7240 u92 92),Z3034,Z3034⟩⟩,⟨⟨(R u80 Z760 80),(R (R Z4551 u63 63) u127 127),(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u93 Z1497 93),Z5500,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2522,Z6216,Z2522,Z2522⟩,⟨Z3317,(R (R Z7696 u64 64) u92 92),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3591,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u88 Z1021 88),Z4866,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R u44 Z1836 44),Z5658,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2736,Z6612,Z2736,Z2736⟩⟩,⟨⟨Z321,Z3829,Z321,Z321⟩,⟨(R u88 Z1236 88),(R (R Z5276 u63 63) u127 127),(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨(R u109 Z2116 109),(R (R Z5785 u63 63) u127 127),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u113 Z2921 113),(R Z7030 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z505,Z4342,Z505,Z505⟩,⟨Z1401,Z5415,Z1401,Z1401⟩,⟨(R u45 Z2332 45),Z6046,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u44 Z3062 44),(R Z7361 u64 64),(R u44 Z3062 44),(R u44 Z3062 44)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4671 u63 63) u127 127),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1530 93),Z5532,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2554 113),Z6274,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3347,(R Z7747 u64 64),Z3347,Z3347⟩⟩⟩,⟨⟨⟨Z147,Z3639,Z147,Z147⟩,⟨(R u93 Z1083 93),(R (R Z4900 u63 63) u127 127),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u102 Z1963 102),Z5700,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2775,Z6684,Z2775,Z2775⟩⟩,⟨⟨Z357,Z3873,Z357,Z357⟩,⟨(R u88 Z1252 88),Z5308,(R u88 Z1252 88),(R u88 Z1252 88)⟩,⟨(R Z2183 u108 108),Z5857,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2968,Z7085,Z2968,Z2968⟩⟩,⟨⟨(R u76 Z546 76),Z4406,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨Z1422,Z5440,Z1422,Z1422⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6108,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7523,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z923,Z4768,Z923,Z923⟩,⟨(R u93 Z1591 93),Z5568,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2605 113),Z6384,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3415,(R Z7836 u64 64),Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3495,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z960,Z4813,Z960,Z960⟩,⟨(R Z1734 u38 38),(R (R Z5597 u63 63) u127 127),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2654,(R Z6448 u64 64),Z2654,Z2654⟩⟩,⟨⟨Z190,Z3741,Z190,Z190⟩,⟨Z1146,Z5229,Z1146,Z1146⟩,⟨Z2030,Z5739,Z2030,Z2030⟩,⟨(R Z2835 u127 127),(R Z6807 u92 92),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R u88 (R u80 Z396 80) 88),(R (R Z4047 u63 63) u127 127),(R u88 (R u80 Z396 80) 88),(R u88 (R u80 Z396 80) 88)⟩,⟨Z1322,Z5350,Z1322,Z1322⟩,⟨(R u44 Z2247 44),Z5962,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z2993,Z7146,Z2993,Z2993⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4486,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u93 Z1485 93),Z5471,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2505 49),Z6172,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3304,Z7607,Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3536,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z997,Z4846,Z997,Z997⟩,⟨(R u103 (R u99 Z1808 99) 103),(R (R Z5637 u63 63) u127 127),(R u103 (R u99 Z1808 99) 103),(R u103 (R u99 Z1808 99) 103)⟩,⟨Z2677,Z6546,Z2677,Z2677⟩⟩,⟨⟨(R u102 Z277 102),Z3799,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R u88 Z1181 88),(R (R Z5257 u63 63) u127 127),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u103 Z2066 103),Z5772,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨Z2877,Z6876,Z2877,Z2877⟩⟩,⟨⟨(R u14 Z465 14),Z4293,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1358,Z5399,Z1358,Z1358⟩,⟨(R u109 Z2313 109),Z6010,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3046 u127 127),Z7268,(R Z3046 u127 127),(R Z3046 u127 127)⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4581,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u29 Z1501 29),(R (R Z5505 u63 63) u127 127),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2526 49),(R Z6230 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3321,(R Z7709 u92 92),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3613,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u88 Z1028 88),Z4886,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R u99 Z1847 99),Z5665,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R Z2757 u38 38),Z6654,(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨(R u103 Z333 103),Z3847,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u88 Z1240 88),Z5295,(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨(R Z2133 u97 97),Z5839,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R u113 Z2934 113),Z7043,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z525,Z4357,Z525,Z525⟩,⟨Z1406,Z5421,Z1406,Z1406⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z6060 u92 92),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨(R u44 Z3072 44),Z7374,(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨Z883,(R (R Z4691 u63 63) u127 127),Z883,Z883⟩,⟨(R Z1552 u78 78),Z5538,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u113 Z2558 113),(R Z6292 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3357,(R Z7767 u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z160,Z3689,Z160,Z160⟩,⟨Z1112,Z5193,Z1112,Z1112⟩,⟨(R u102 Z1967 102),Z5705,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u102 Z2779 102),(R Z6700 u64 64),(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3877,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u29 Z1260 29),(R (R Z5312 u63 63) u127 127),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2187,(R (R Z5861 u63 63) u127 127),Z2187,Z2187⟩,⟨Z2973,Z7097,Z2973,Z2973⟩⟩,⟨⟨Z551,(R (R Z4418 u63 63) u127 127),Z551,Z551⟩,⟨Z1431,Z5444,Z1431,Z1431⟩,⟨Z2435,Z6120,Z2435,Z2435⟩,⟨Z3176,Z7542,Z3176,Z3176⟩⟩,⟨⟨Z930,(R (R Z4783 u63 63) u127 127),Z930,Z930⟩,⟨(R (R Z1627 u16 16) u24 24),Z5573,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 (R u99 Z2615 99) 113),(R Z6398 u64 64),(R u113 (R u99 Z2615 99) 113),(R u113 (R u99 Z2615 99) 113)⟩,⟨Z3427,(R Z7847 u64 64),Z3427,Z3427⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37667 ok37667)
