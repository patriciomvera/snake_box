import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s35262 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293443) (lf 1107975676205760539) (lf 57349)) (node (lf 810742502000967812) (lf 94562496806956) (lf 891794094777991188) (lf 810742502000967812)) (node (lf 44535120453641) (lf 94568469331996) (lf 44535120453641) (lf 44535120453641)) (node (lf 1925351) (lf 117659958689846) (lf 1925351) (lf 1925351))) (node (node (lf 110510650499207) (lf 3350935) (lf 138005084799044) (lf 110510650499207)) (node (lf 7449468971) (lf 131952334995520) (lf 9002902910864219226148) (lf 7449468971)) (node (lf 100949364644900102929432590) (lf 8855211861385427648542) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040943787) (lf 139651399532616) (lf 16040943787) (lf 16040943787))) (node (node (lf 783713206245908614) (lf 3342697) (lf 6051171642093026263048) (lf 783713206245908614)) (node (lf 65424633159703) (lf 15033983072) (lf 1044936275599687736) (lf 65424633159703)) (node (lf 122610110881991) (lf 954857684640202796) (lf 122610110881991) (lf 122610110881991)) (node (lf 7584194641) (lf 828747552714588168) (lf 7584194641) (lf 7584194641))) (node (node (lf 12416376981) (lf 1179715) (lf 9076861008551869251592) (lf 12416376981)) (node (lf 12684992669) (lf 918834389206007862) (lf 1099005860212703312) (lf 12684992669)) (node (lf 8389369941) (lf 9371864819434403758126) (lf 8389369941) (lf 8389369941)) (node (lf 2056315) (lf 972862741193359374) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1204359) (lf 3211535) (lf 1130531060959739942) (lf 1204359)) (node (lf 3825524773) (lf 1135014320024813612) (lf 8560027923010472411158) (lf 3825524773)) (node (lf 128106595147913) (lf 9371756723147742019612) (lf 128106595147913) (lf 128106595147913)) (node (lf 7315693637) (lf 13690830912) (lf 7315693637) (lf 7315693637))) (node (node (lf 7453250302387237781643) (lf 3440973) (lf 1098987171132375110) (lf 7453250302387237781643)) (node (lf 8781505959233624260750) (lf 109964249645128) (lf 9445777891021384646692) (lf 8781505959233624260750)) (node (lf 12396716473473078755400) (lf 954849988058808350) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 139104127639757) (lf 138552156323916) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 7748434236364146507923) (lf 3211639) (lf 8560027915313891016712) (lf 7748434236364146507923)) (node (lf 9076653869361651925142) (lf 711654512695427100) (lf 1107994367903711300) (lf 9076653869361651925142)) (node (lf 48934106603593) (lf 9371864818334892130348) (lf 48934106603593) (lf 48934106603593)) (node (lf 7986913395) (lf 1098963530357309448) (lf 7986913395) (lf 7986913395))) (node (node (lf 237595) (lf 107212853329948) (lf 972854491232108556) (lf 237595)) (node (lf 12819292319) (lf 109960827093064) (lf 9003074076237361938520) (lf 12819292319)) (node (lf 1826911) (lf 8855446057362144362542) (lf 1826911) (lf 1826911)) (node (lf 9445872513900345131228) (lf 85222083821588) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 9463472261) (lf 3522845) (lf 138001057972280) (lf 9463472261)) (node (lf 860217) (lf 1144009971319988270) (lf 8560262110191096102934) (lf 860217)) (node (lf 44535388921925) (lf 109961632350236) (lf 44535388921925) (lf 44535388921925)) (node (lf 7986864231) (lf 1008923970718318656) (lf 7986864231) (lf 7986864231))) (node (node (lf 86321394720901) (lf 3359063) (lf 134148673929296) (lf 86321394720901)) (node (lf 12148170899) (lf 1135019269370642508) (lf 8560181054193896308774) (lf 12148170899)) (node (lf 48933972254741) (lf 10603839518) (lf 48933972254741) (lf 48933972254741)) (node (lf 1957999) (lf 9298239993616737894484) (lf 1957999) (lf 1957999))) (node (node (lf 14295474325) (lf 3383707) (lf 9445561702846107680776) (lf 14295474325)) (node (lf 417835) (lf 86871082795038) (lf 1153049056546455620) (lf 417835)) (node (lf 14564368585) (lf 9298167914032467279916) (lf 14564368585) (lf 14564368585)) (node (lf 139104664576213) (lf 85221546950668) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 990895282651873428) (lf 1144021518205829148) (lf 738668408778031118) (lf 990895282651873428)) (node (lf 1728707) (lf 131951059927118) (lf 9445840982098098176110) (lf 1728707)) (node (lf 17114587295) (lf 12080119860) (lf 17114587295) (lf 17114587295)) (node (lf 9445881521099734106334) (lf 828747553654112278) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 4764917767) (lf 3326257) (lf 138001997414468) (lf 4764917767)) (node (lf 7315234853) (lf 12215148598) (lf 828752496758816804) (lf 7315234853)) (node (lf 120960038027404) (lf 117658213859356) (lf 120960038027404) (lf 120960038027404)) (node (lf 9076870068535266164902) (lf 7822338331533634011208) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 43432789794827) (lf 3539291) (lf 1130537662458789992) (lf 43432789794827)) (node (lf 103916265447589) (lf 1008922871206674499) (lf 101160439021624) (lf 103916265447589)) (node (lf 1098999269653364884) (lf 95669054717996) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 140203773452463) (lf 9372081028500401651824) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 12282159251) (lf 10939924544) (lf 9076689871766028861448) (lf 12282159251)) (node (lf 2056347) (lf 1135001673762045996) (lf 8707908146763358076998) (lf 2056347)) (node (lf 1827027) (lf 95662746632238) (lf 1827027) (lf 1827027)) (node (lf 13798732086116386258998) (lf 1130538755796418572) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 158336117096476) (lf 1008895937332641822) (lf 9002902898769591320590) (lf 158336117096476)) (node (lf 98531217821732469624815622) (lf 6346391615862070296604) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 140752589668568) (lf 918834384642506806) (lf 140752589668568) (lf 140752589668568)) (node (lf 14167680481138104336448) (lf 1130504672546062372) (lf 14167680481138104336448) (lf 14167680481138104336448))))) (node (node (node (node (lf 90119) (lf 3482023) (lf 1153059504323035172) (lf 90119)) (node (lf 8412526040113556504708) (lf 918828892922937388) (lf 8560181044298291658772) (lf 8412526040113556504708)) (node (lf 48933703852101) (lf 783712101364776988) (lf 48933703852101) (lf 48933703852101)) (node (lf 1990891) (lf 138550679928886) (lf 1990891) (lf 1990891))) (node (node (lf 13490004101) (lf 3227973) (lf 140754333728836) (lf 13490004101)) (node (lf 61026049777679) (lf 548928) (lf 1062939679261327396) (lf 61026049777679)) (node (lf 62127843434573) (lf 783713201815928862) (lf 62127843434573) (lf 62127843434573)) (node (lf 68726792478797) (lf 7896161338824648720460) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 79724123619464) (lf 3309933) (lf 7305577260705321746440) (lf 79724123619464)) (node (lf 93696104730989123407757334) (lf 16107462768) (lf 1153022668267192376) (lf 93696104730989123407757334)) (node (lf 135804116164807) (lf 11543248940) (lf 135804116164807) (lf 135804116164807)) (node (lf 111225898279995991999184976) (lf 891797947497889800) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 14564139159) (lf 139647641436227) (lf 738667309266403340) (lf 14564139159)) (node (lf 1564735) (lf 12214992950) (lf 1099008059235991632) (lf 1564735)) (node (lf 8389369885) (lf 1080959575597367342) (lf 8389369885) (lf 8389369885)) (node (lf 2089211) (lf 1130533258372415502) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1335435) (lf 3195157) (lf 1130534359494672422) (lf 1335435)) (node (lf 319497) (lf 918841538044854318) (lf 9076536757075279380502) (lf 319497)) (node (lf 127556839325832) (lf 9297978754052024352796) (lf 127556839325832) (lf 127556839325832)) (node (lf 15906709733) (lf 117653516173376) (lf 15906709733) (lf 15906709733))) (node (node (lf 42333143932933) (lf 3408207) (lf 1153059506604736582) (lf 42333143932933)) (node (lf 532527) (lf 1135017065582231619) (lf 828753595465138214) (lf 532527)) (node (lf 5704933395) (lf 10603724830) (lf 5704933395) (lf 5704933395)) (node (lf 132507057823917) (lf 1080981565829988430) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 46732801187861) (lf 3342711) (lf 6789149491433807593480) (lf 46732801187861)) (node (lf 1515577) (lf 85771571167260) (lf 129749620490308) (lf 1515577)) (node (lf 1549291054346977364) (lf 11543363628) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 16577880275) (lf 1130538755527983112) (lf 16577880275) (lf 16577880275))) (node (node (lf 1302683) (lf 963877533110681628) (lf 8707754992490189996044) (lf 1302683)) (node (lf 17114325151) (lf 13422952520) (lf 9445840970003470270552) (lf 17114325151)) (node (lf 6510338079) (lf 131953073193006) (lf 6510338079) (lf 6510338079)) (node (lf 9335178535360133824700) (lf 137998642053140) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 11074117765) (lf 3522847) (lf 1130531062167699512) (lf 11074117765)) (node (lf 11745468587) (lf 963869282075697204) (lf 9076870023447705403414) (lf 11745468587)) (node (lf 59928820162573) (lf 8265060165114212745244) (lf 59928820162573) (lf 59928820162573)) (node (lf 7986798631) (lf 1144031961552699456) (lf 7986798631) (lf 7986798631))) (node (node (lf 112710479126669) (lf 3490135) (lf 138005219033168) (lf 112710479126669)) (node (lf 16308920467) (lf 117653516173379) (lf 1071947978161913894) (lf 16308920467)) (node (lf 102762974726248130400632900) (lf 123155906297886) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 69826438324303) (lf 131955757547606) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 99516339626117) (lf 3506559) (lf 1044909887320522760) (lf 99516339626117)) (node (lf 1548459) (lf 963857191340261406) (lf 1153056753127964740) (lf 1548459)) (node (lf 761939) (lf 139649520484396) (lf 761939) (lf 761939)) (node (lf 139104664461493) (lf 85221547048972) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 2080563215) (lf 89620801388574) (lf 8560027918612425900046) (lf 2080563215)) (node (lf 97926681079912863791333380) (lf 1080980468466057300) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8657838173) (lf 109963242962996) (lf 8657838173) (lf 8657838173)) (node (lf 9408965512754617893054) (lf 137998776270870) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 11208302727) (lf 3424565) (lf 118757658394692) (lf 11208302727)) (node (lf 130303739125925) (lf 109955995164736) (lf 8781478931584518651940) (lf 130303739125925)) (node (lf 129757137707148) (lf 9298167905236374257692) (lf 129757137707148) (lf 129757137707148)) (node (lf 132506789404873) (lf 963880277192065096) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 9961593105863866925062) (lf 3490145) (lf 1071986464089030764) (lf 9961593105863866925062)) (node (lf 134702322458773) (lf 14228676692) (lf 1071957873766465592) (lf 134702322458773)) (node (lf 48934106587159) (lf 8264952087519248678956) (lf 48934106587159) (lf 48934106587159)) (node (lf 1144046262788374702) (lf 130852286586990) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 14429708439) (lf 112161125957708) (lf 1062924286098538504) (lf 14429708439)) (node (lf 4362575917) (lf 954858788178526254) (lf 9445777909713082318918) (lf 4362575917)) (node (lf 1728715) (lf 1080959575597252654) (lf 1728715) (lf 1728715)) (node (lf 140204310421719) (lf 738675560569667598) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 319523) (lf 1080950779504255006) (lf 8707908115977032499214) (lf 319523)) (node (lf 1035945575462789314) (lf 711654508266242076) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 942181) (lf 1008906378532094006) (lf 942181) (lf 942181)) (node (lf 141304224686305) (lf 1130512369127571492) (lf 141304224686305) (lf 141304224686305))))) (node (node (node (node (lf 286739) (lf 3211529) (lf 137999849914406) (lf 286739)) (node (lf 100617059360903) (lf 107213927071788) (lf 9076861015148939018260) (lf 100617059360903)) (node (lf 48933166948361) (lf 7822203199355556839452) (lf 48933166948361) (lf 48933166948361)) (node (lf 1990819) (lf 954873077803057216) (lf 1990819) (lf 1990819))) (node (node (lf 1006739467) (lf 3162439) (lf 1130522267014070342) (lf 1006739467)) (node (lf 131403384971407) (lf 139648916504640) (lf 1153011673150914596) (lf 131403384971407)) (node (lf 53331750395977) (lf 98966650126366) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129722466349) (lf 9298113888429124780108) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 9731932296) (lf 3285391) (lf 7305586267904576503816) (lf 9731932296)) (node (lf 135802102669479) (lf 1135039060579942512) (lf 9076861034940148318264) (lf 135802102669479)) (node (lf 9076798002144061571270) (lf 109962706092076) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 141303419347177) (lf 972862740790706184) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 14564139145) (lf 878296495806578716) (lf 747674508521160716) (lf 14564139145)) (node (lf 8523358271) (lf 116557896908864) (lf 1153052355081388112) (lf 8523358271)) (node (lf 15101304989) (lf 7896161322331974303790) (lf 15101304989) (lf 15101304989)) (node (lf 70926889558125) (lf 1107970730014720014) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 872488965) (lf 3211543) (lf 1130538757541249062) (lf 872488965)) (node (lf 7046750217) (lf 954870335063883822) (lf 7305739397988488773654) (lf 7046750217)) (node (lf 5302231115) (lf 954848888547180572) (lf 5302231115) (lf 5302231115)) (node (lf 15906676901) (lf 138546787237952) (lf 15906676901) (lf 15906676901))) (node (node (lf 9887797121270128132100) (lf 3178833) (lf 129752774836304) (lf 9887797121270128132100)) (node (lf 925741) (lf 954875276826345539) (lf 891803990382641190) (lf 925741)) (node (lf 16309215443) (lf 109961766567966) (lf 16309215443) (lf 16309215443)) (node (lf 139104127590573) (lf 15033172046) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10182981059645553156100) (lf 3375485) (lf 7969741112153366380552) (lf 10182981059645553156100)) (node (lf 4362543157) (lf 954848892573876252) (lf 140746078945348) (lf 4362543157)) (node (lf 123709622509781) (lf 116559775957036) (lf 123709622509781) (lf 123709622509781)) (node (lf 2007157) (lf 1130481581190922252) (lf 2007157) (lf 2007157))) (node (node (lf 1946329101) (lf 1080949679992627228) (lf 1098955282677628940) (lf 1946329101)) (node (lf 8657575993) (lf 963882480107700300) (lf 9445804950002544263272) (lf 8657575993)) (node (lf 8523604047) (lf 819754092523339828) (lf 8523604047) (lf 8523604047)) (node (lf 69826975227967) (lf 1062934734143586324) (lf 69826975227967) (lf 69826975227967)))) (node (node (node (lf 1006706695) (lf 3326241) (lf 1098979471933243419) (lf 1006706695)) (node (lf 15772016811) (lf 12080144436) (lf 747687703466000420) (lf 15772016811)) (node (lf 100344237589254090412032012) (lf 954848888547295260) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15638257863) (lf 1144037459110920256) (lf 15638257863) (lf 15638257863))) (node (node (lf 112711552966797) (lf 3277145) (lf 1062968269717995608) (lf 112711552966797)) (node (lf 31339638464533) (lf 131954482479182) (lf 8560262118987189125158) (lf 31339638464533)) (node (lf 102762974726246480931749908) (lf 9298239963929923944478) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 110620845065368920025317422) (lf 131956428636256) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 47832447049751) (lf 85771571191836) (lf 1107960283043233800) (lf 47832447049751)) (node (lf 1564843) (lf 783720902826508332) (lf 1071965570347958342) (lf 1564843)) (node (lf 778315) (lf 819750793988456494) (lf 778315) (lf 778315)) (node (lf 1135041812513849524) (lf 1044920335097200652) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 999903581552459926) (lf 918821190502998046) (lf 891790796243107854) (lf 999903581552459926)) (node (lf 47834058006599) (lf 1080981567977685078) (lf 47834058006599) (lf 47834058006599)) (node (lf 8657838161) (lf 1008905279020580916) (lf 8657838161) (lf 8657838161)) (node (lf 70927023841345) (lf 1062934734277804054) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 13355835527) (lf 3424567) (lf 138004279394372) (lf 13355835527)) (node (lf 130304812884109) (lf 13086867520) (lf 1044925280483311652) (lf 130304812884109)) (node (lf 44535523106831) (lf 138548935098396) (lf 44535523106831) (lf 44535523106831)) (node (lf 1080992019110461640) (lf 1144024264971239496) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 87420906365063) (lf 3228003) (lf 1099009161364930670) (lf 87420906365063)) (node (lf 9002839869819446395028) (lf 14362632278) (lf 891813886658396216) (lf 9002839869819446395028)) (node (lf 65426781003847) (lf 819749694476828716) (lf 65426781003847) (lf 65426781003847)) (node (lf 62129856946281) (lf 1130481580922486792) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 100615985488019) (lf 13087408206) (lf 1152996279988125704) (lf 100615985488019)) (node (lf 4094074909) (lf 1135002773273673774) (lf 9445840960107865620550) (lf 4094074909)) (node (lf 1663131) (lf 900815588220796974) (lf 1663131) (lf 1663131)) (node (lf 140204310323383) (lf 1130504671069667342) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1368227) (lf 10603749406) (lf 6125057704176870785044) (lf 1368227)) (node (lf 1035945575395639430) (lf 6420241642551826022428) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 843811) (lf 900819986267308086) (lf 843811) (lf 843811)) (node (lf 141304291786976) (lf 1130522264732368932) (lf 141304291786976) (lf 141304291786976))))) (node (node (node (node (lf 1204357) (lf 3195149) (lf 137999850012710) (lf 1204357)) (node (lf 1035923583015338118) (lf 1008913530458210348) (lf 738672806824542230) (lf 1035923583015338118)) (node (lf 57729796874249) (lf 9371729701549977747484) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315726437) (lf 954875276826345536) (lf 7315726437) (lf 7315726437))) (node (node (lf 11476770955) (lf 3293511) (lf 1130533262130511942) (lf 11476770955)) (node (lf 1071961176664260774) (lf 918844288233209928) (lf 9076770951952484466724) (lf 1071961176664260774)) (node (lf 101553901350691461298487368) (lf 100066161770526) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 110016382146554406048989228) (lf 123158993305676) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 12013707411) (lf 3195253) (lf 738665110243147784) (lf 12013707411)) (node (lf 135801968418967) (lf 17046986878) (lf 972886377069330500) (lf 135801968418967)) (node (lf 9076798002144061472918) (lf 8265060173910305767468) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 140753663541484) (lf 1062934733338279944) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 972878684649324680) (lf 107212853215260) (lf 8707691942095406694412) (lf 972878684649324680)) (node (lf 4228243487) (lf 1179712) (lf 8781695132953935151192) (lf 4228243487)) (node (lf 16980353229) (lf 8265105211006091182126) (lf 16980353229) (lf 16980353229)) (node (lf 114852565098911132447113276) (lf 747682760227078164) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1409392645) (lf 3391773) (lf 138001057873976) (lf 1409392645)) (node (lf 3825508361) (lf 1080959579020197934) (lf 891795194960723990) (lf 3825508361)) (node (lf 13758980235) (lf 1134992876326354972) (lf 13758980235) (lf 13758980235)) (node (lf 7449944167) (lf 1080980466318344256) (lf 7449944167) (lf 7449944167))) (node (node (lf 112709673787531) (lf 3391829) (lf 130850138996816) (lf 112709673787531)) (node (lf 1466419) (lf 1080976073842098252) (lf 1098969576328691750) (lf 1466419)) (node (lf 1744981) (lf 112160789856286) (lf 1744981) (lf 1744981)) (node (lf 8855504637150434525356) (lf 17046683726) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 99516339626131) (lf 3473789) (lf 7305739390291907379208) (lf 99516339626131)) (node (lf 499739) (lf 774706006990356510) (lf 1098997064119550020) (lf 499739)) (node (lf 15101272279) (lf 9298122878036193493036) (lf 15101272279) (lf 15101272279)) (node (lf 13724936101522781798484) (lf 747682759690207244) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 103914386137229) (lf 13087506460) (lf 6051198666989325418510) (lf 103914386137229)) (node (lf 614467) (lf 1144026465202847820) (lf 9076897092324469669996) (lf 614467)) (node (lf 17114603743) (lf 98961281515572) (lf 17114603743) (lf 17114603743)) (node (lf 115457101795695841518534718) (lf 1153059503249293332) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1543626759) (lf 3457325) (lf 1153059505665212472) (lf 1543626759)) (node (lf 3020251173) (lf 100060793167926) (lf 8781397866791225835556) (lf 3020251173)) (node (lf 100344827939109294114897932) (lf 7896161312436369653788) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040911015) (lf 16912449600) (lf 16040911015) (lf 16040911015))) (node (node (lf 7527046286980976582794) (lf 3391835) (lf 1062977065811017832) (lf 7527046286980976582794)) (node (lf 93091568025198314593337380) (lf 138551552344142) (lf 9445777892120896274470) (lf 93091568025198314593337380)) (node (lf 1098999269854716114) (lf 7527055302971760164908) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 140203907735783) (lf 139653010145376) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10256777044239291965458) (lf 107212988088350) (lf 8560181037701221892104) (lf 10256777044239291965458)) (node (lf 1466523) (lf 918828891647868972) (lf 8560262136579375169606) (lf 1466523)) (node (lf 1810643) (lf 8264961095818015064110) (lf 1810643) (lf 1810643)) (node (lf 69826975260759) (lf 1071941932861472780) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 6509813789) (lf 107212987547678) (lf 891790796914212878) (lf 6509813789)) (node (lf 47834057990151) (lf 16107307120) (lf 47834057990151) (lf 47834057990151)) (node (lf 1153045214564942040) (lf 123157382692916) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 70926889525345) (lf 1153059503383511062) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 7305658333200028598407) (lf 3359035) (lf 138004682096708) (lf 7305658333200028598407)) (node (lf 1062952877763674252) (lf 117660831105088) (lf 7969885242734605287460) (lf 1062952877763674252)) (node (lf 100949364644900102929465414) (lf 774706001621647390) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7449976939) (lf 117661166649416) (lf 7449976939) (lf 7449976939))) (node (node (lf 96217938911367) (lf 3211625) (lf 1153055653616320539) (lf 96217938911367)) (node (lf 31339772698647) (lf 1144031961552699459) (lf 9002902921859335503928) (lf 31339772698647)) (node (lf 103366625961301253300994070) (lf 9371765739143089799212) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7584211049) (lf 738675560167014408) (lf 7584211049) (lf 7584211049))) (node (node (lf 118208171532423) (lf 123156242235488) (lf 8707908112678497615880) (lf 118208171532423)) (node (lf 8389107741) (lf 12080775220) (lf 1098997064119550032) (lf 8389107741)) (node (lf 6510321741) (lf 7822338317239982850094) (lf 6510321741) (lf 6510321741)) (node (lf 1144050111280365750) (lf 891797947900542990) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 3557138469) (lf 783720904101576748) (lf 738671708118220820) (lf 3557138469)) (node (lf 57729259987013) (lf 7822194192156302082076) (lf 57729259987013) (lf 57729259987013)) (node (lf 1925349) (lf 963870381587415094) (lf 1925349) (lf 1925349)) (node (lf 3195139) (lf 1130533259848810532) (lf 3195139) (lf 3195139)))))) (node (node (node (node (node (lf 90117) (lf 3318163) (lf 1107975678689460260) (lf 90117)) (node (lf 1026919682631049378) (lf 107213926957100) (lf 81369229721620) (lf 1026919682631049378)) (node (lf 57730333745223) (lf 9297933718055750565916) (lf 57730333745223) (lf 57730333745223)) (node (lf 1990887) (lf 9371909859828724056118) (lf 1990887) (lf 1990887))) (node (node (lf 13490004103) (lf 3547567) (lf 135247849619483) (lf 13490004103)) (node (lf 3154436111) (lf 131954482479168) (lf 9076689887159191650340) (lf 3154436111)) (node (lf 100949364644899552838074382) (lf 94568603549726) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 9224444023324234301610) (lf 1008918473160114252) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 783713206178758790) (lf 3178861) (lf 6124958618387998687240) (lf 783713206178758790)) (node (lf 93696104730989123407855654) (lf 1135030259721961539) (lf 1062950674377605176) (lf 93696104730989123407855654)) (node (lf 135804250415303) (lf 963864884029161516) (lf 135804250415303) (lf 135804250415303)) (node (lf 8657969257) (lf 1130504670667014152) (lf 8657969257) (lf 8657969257))) (node (node (lf 14563860629) (lf 1597584) (lf 9445804897225986129928) (lf 14563860629)) (node (lf 16980091053) (lf 100065222443062) (lf 1108013059601662032) (lf 16980091053)) (node (lf 6241820701) (lf 954858784151945262) (lf 6241820701) (lf 6241820701)) (node (lf 1024123) (lf 1044920335231418382) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1335431) (lf 3244303) (lf 1062940781927301158) (lf 1335431)) (node (lf 2617548809) (lf 1144008871808360492) (lf 8707601875600417259542) (lf 2617548809)) (node (lf 128107668906121) (lf 819740898383806492) (lf 128107668906121) (lf 128107668906121)) (node (lf 7315693605) (lf 1135019264605519936) (lf 7315693605) (lf 7315693605))) (node (node (lf 1155085) (lf 3457357) (lf 1130537660177088582) (lf 1155085)) (node (lf 385069) (lf 954873077803057219) (lf 9076861023945032040484) (lf 385069)) (node (lf 1728595) (lf 963857187447767070) (lf 1728595) (lf 1728595)) (node (lf 139104127639725) (lf 139651667968076) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1220629) (lf 3252619) (lf 8707601867903835865096) (lf 1220629)) (node (lf 9076626847213796245654) (lf 774704907478728732) (lf 1153030364848504900) (lf 9076626847213796245654)) (node (lf 53332287348809) (lf 954857684640317484) (lf 53332287348809) (lf 53332287348809)) (node (lf 16577896691) (lf 1130537656016338952) (lf 16577896691) (lf 16577896691))) (node (node (lf 253979) (lf 954848888547205148) (lf 1044912086343778316) (lf 253979)) (node (lf 17114325175) (lf 954873081829687368) (lf 9076861052532334362712) (lf 17114325175)) (node (lf 6510338135) (lf 123156980039726) (lf 6510338135) (lf 6510338135)) (node (lf 9445872513900345131196) (lf 137998641954836) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 10000343173) (lf 3359007) (lf 972878684984377400) (lf 10000343173)) (node (lf 860169) (lf 98960543318068) (lf 8707908120375079010326) (lf 860169)) (node (lf 59928551710789) (lf 918820091125661724) (lf 59928551710789) (lf 59928551710789)) (node (lf 7449927751) (lf 1080981565829988416) (lf 7449927751) (lf 7449927751))) (node (node (lf 95117487743109) (lf 3408215) (lf 138005084799056) (lf 95117487743109)) (node (lf 16308936883) (lf 1144026463994478659) (lf 9076689888258703278118) (lf 16308936883)) (node (lf 64327403610133) (lf 1134993975838097438) (lf 64327403610133) (lf 64327403610133)) (node (lf 69826572574799) (lf 138552693194836) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 12147925125) (lf 3408255) (lf 891787497708224520) (lf 12147925125)) (node (lf 94905178124558540946620442) (lf 918821195066474526) (lf 1108015258624950340) (lf 94905178124558540946620442)) (node (lf 15101272265) (lf 9371954890327439704108) (lf 15101272265) (lf 15101272265)) (node (lf 139104664576181) (lf 137998105083916) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 990895282651873420) (lf 774706001822973982) (lf 7305649321597894688782) (lf 990895282651873420)) (node (lf 46734412161093) (lf 1179726) (lf 46734412161093) (lf 46734412161093)) (node (lf 1144037465621446814) (lf 1135006070465888308) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 9445881521099734106302) (lf 137998776172566) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 4765048839) (lf 3162419) (lf 10402529348) (lf 4765048839)) (node (lf 7315234829) (lf 12214362166) (lf 7969822192339821985828) (lf 7315234829)) (node (lf 129756131049612) (lf 9298122869240100470812) (lf 129756131049612) (lf 129756131049612)) (node (lf 1908841) (lf 8855355999663247949896) (lf 1908841) (lf 1908841))) (node (node (lf 43433863667727) (lf 3318163) (lf 1108013062084804712) (lf 43433863667727)) (node (lf 101716973625493) (lf 1080980466318344259) (lf 972878680487919672) (lf 101716973625493)) (node (lf 1098999269854716052) (lf 810742495222071340) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 1144046262788374758) (lf 139654889193596) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 14429642899) (lf 9664225344) (lf 9445624753240890982408) (lf 14429642899)) (node (lf 9224227824150015983770) (lf 95667175817262) (lf 8781695123058330501190) (lf 9224227824150015983770)) (node (lf 1827019) (lf 954858784151830574) (lf 1827019) (lf 1827019)) (node (lf 13798700558169410289718) (lf 1153059502712422412) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 158336117375006) (lf 1008893184392585246) (lf 1044913185855504398) (lf 158336117375006)) (node (lf 98531217821735768159698950) (lf 6641539521041959993372) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 140752589652184) (lf 100060793143350) (lf 140752589652184) (lf 140752589652184)) (node (lf 141304359002353) (lf 90170355908644) (lf 141304359002353) (lf 141304359002353))))) (node (node (node (node (lf 155655) (lf 3514795) (lf 828753601303609382) (lf 155655)) (node (lf 1368103) (lf 918828887084392492) (lf 9002902902068126203924) (lf 1368103)) (node (lf 57729796874309) (lf 7379481341585722294300) (lf 57729796874309) (lf 57729796874309)) (node (lf 1925315) (lf 139650191573046) (lf 1925315) (lf 1925315))) (node (node (lf 13490069641) (lf 3260741) (lf 108862053679174) (lf 13490069641)) (node (lf 91277957943849737030778894) (lf 1597504) (lf 1071946878650286116) (lf 91277957943849737030778894)) (node (lf 53331750412361) (lf 95668115193886) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129722662989) (lf 8265096220299510841420) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 79724123619464) (lf 3342701) (lf 666607517010395144) (lf 79724123619464)) (node (lf 101717107957927) (lf 16107044931) (lf 8560262128882793775160) (lf 101717107957927)) (node (lf 135804116164759) (lf 1135001672419377196) (lf 135804116164759) (lf 135804116164759)) (node (lf 132507192107241) (lf 1130512367248523272) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12416360585) (lf 139651064135806) (lf 7305649320498383061004) (lf 12416360585)) (node (lf 4362592311) (lf 109960827043904) (lf 1108015258624950352) (lf 4362592311)) (node (lf 15101305045) (lf 11677581358) (lf 15101305045) (lf 15101305045)) (node (lf 2056435) (lf 1071941932995690510) (lf 2056435) (lf 2056435)))) (node (node (node (lf 1597579) (lf 3277077) (lf 1098969578946330662) (lf 1597579)) (node (lf 860199) (lf 95662746656814) (lf 7305658333195195957270) (lf 860199)) (node (lf 1044953874296258696) (lf 9371765730346996776988) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16443580645) (lf 123151745400896) (lf 16443580645) (lf 16443580645))) (node (node (lf 42334217805837) (lf 3440975) (lf 138003205521488) (lf 42334217805837)) (node (lf 925743) (lf 112161125417036) (lf 7305739406784581795878) (lf 925743)) (node (lf 14430150867) (lf 900806792127774750) (lf 14430150867) (lf 14430150867)) (node (lf 139104396091597) (lf 14362001486) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 10182981046450943836164) (lf 3449251) (lf 747672309497905160) (lf 10182981046450943836164)) (node (lf 35737953558581) (lf 900805697045331996) (lf 130849266335812) (lf 35737953558581)) (node (lf 1549287205854937160) (lf 1144008871808450604) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 16577880243) (lf 1153006725885853704) (lf 16577880243) (lf 16577880243))) (node (node (lf 1269907) (lf 1008895937198424092) (lf 972854491232206860) (lf 1269907)) (node (lf 1144019320927797406) (lf 1135017066924834888) (lf 8781713156148537688168) (lf 1144019320927797406)) (node (lf 6376054863) (lf 138550143057966) (lf 6376054863) (lf 6376054863)) (node (lf 2089087) (lf 1130522263658627092) (lf 2089087) (lf 2089087)))) (node (node (node (lf 11074183301) (lf 3178785) (lf 1062950677531951160) (lf 11074183301)) (node (lf 11611234443) (lf 1008905279020490804) (lf 6789149506826970382372) (lf 11611234443)) (node (lf 59929625468997) (lf 8855355975473992138780) (lf 59929625468997) (lf 59929625468997)) (node (lf 6912794663) (lf 1080987063388209216) (lf 6912794663) (lf 6912794663))) (node (node (lf 112711552868493) (lf 3178841) (lf 140754333728848) (lf 112711552868493)) (node (lf 8929043885775664726162) (lf 123156241842254) (lf 1098969576328790054) (lf 8929043885775664726162)) (node (lf 102762089264516544363790356) (lf 9298167906335885885470) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 69826438291535) (lf 9372026971011221946454) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 117108525670533) (lf 3539327) (lf 1062924286098440200) (lf 117108525670533)) (node (lf 1548443) (lf 1008893187614048286) (lf 972886377069412422) (lf 1548443)) (node (lf 761931) (lf 9372080991117006307372) (lf 761931) (lf 761931)) (node (lf 139104664330421) (lf 137998105182220) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 86441664369572064459407374) (lf 86865915412510) (lf 8781388847497343172622) (lf 86441664369572064459407374)) (node (lf 97926681115941660810297348) (lf 14228258900) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 70925010280529) (lf 8855355988668131672116) (lf 70925010280529) (lf 70925010280529)) (node (lf 2105473) (lf 972862741730230294) (lf 2105473) (lf 2105473)))) (node (node (node (lf 13355786375) (lf 3473717) (lf 118755510911044) (lf 13355786375)) (node (lf 130303739125901) (lf 112155286855744) (lf 891802890871013412) (lf 130303739125901)) (node (lf 44535523139655) (lf 131951865233436) (lf 44535523139655) (lf 44535523139655)) (node (lf 132506789388489) (lf 1008916274136858696) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 9961593105864873598982) (lf 3514795) (lf 1130534364192292972) (lf 9961593105864873598982)) (node (lf 6936804533563976614036) (lf 1135023662652096579) (lf 1098979471933341752) (lf 6936804533563976614036)) (node (lf 65426915254343) (lf 98967589650476) (lf 65426915254343) (lf 65426915254343)) (node (lf 1144046262788341934) (lf 698134917183275016) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 12282159239) (lf 112159850332227) (lf 1071931485487497224) (lf 12282159239)) (node (lf 4362575901) (lf 1008901983707070510) (lf 9076861042636729712710) (lf 4362575901)) (node (lf 2056403) (lf 11677466670) (lf 2056403) (lf 2056403)) (node (lf 140204310421687) (lf 747682759824424974) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 352291) (lf 1080971123556745246) (lf 9076861011850404134926) (lf 352291)) (node (lf 963880284776317062) (lf 8855148809891132719132) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 827427) (lf 1080963973643763766) (lf 827427) (lf 827427)) (node (lf 141304291885296) (lf 90170356006948) (lf 141304291885296) (lf 141304291885296))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227913) (lf 891803996086911014) (lf 77978150488493595035746308)) (node (lf 127005875364007) (lf 954857684640227372) (lf 9445831925420820168724) (lf 127005875364007)) (node (lf 57729259970569) (lf 7895990175650529263644) (lf 57729259970569) (lf 57729259970569)) (node (lf 1597603) (lf 1008916274136809536) (lf 1597603) (lf 1597603))) (node (node (lf 2885787659) (lf 3211591) (lf 1044943975603830854) (lf 2885787659)) (node (lf 131404458746023) (lf 139646432993344) (lf 8560262117887677497380) (lf 131404458746023)) (node (lf 62127843418185) (lf 9297969747952281223198) (lf 62127843418185) (lf 62127843418185)) (node (lf 68726792233005) (lf 9371900864724097204300) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1204243) (lf 3309935) (lf 675614716265152520) (lf 1204243)) (node (lf 135802102669463) (lf 16912769148) (lf 9445831945212029468728) (lf 135802102669463)) (node (lf 8191327264458147414166) (lf 918828887218683948) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1153054011731837160) (lf 1130522262853320712) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 101165137297544) (lf 783715955829489692) (lf 8560036924712169029644) (lf 101165137297544)) (node (lf 4228309039) (lf 117657408553024) (lf 1153055653616320592) (lf 4228309039)) (node (lf 14832804045) (lf 8265096203806836424750) (lf 14832804045) (lf 14832804045)) (node (lf 68727329366077) (lf 1130538755930636302) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 1409359877) (lf 3277079) (lf 1153012774474874918) (lf 1409359877)) (node (lf 466981) (lf 963865983540813870) (lf 891795194289618966) (lf 466981)) (node (lf 7181295691) (lf 963856087936139292) (lf 7181295691) (lf 7181295691)) (node (lf 16443547813) (lf 139646433083456) (lf 16443547813) (lf 16443547813))) (node (node (lf 9887797121271134789636) (lf 3211601) (lf 138004547862608) (lf 9887797121271134789636)) (node (lf 7583834157) (lf 954875284275494988) (lf 91264834371622) (lf 7583834157)) (node (lf 14430134419) (lf 918821190637289502) (lf 14430134419) (lf 14430134419)) (node (lf 139104127393965) (lf 1144037459110920270) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10537312403) (lf 3391869) (lf 8560036922513145774088) (lf 10537312403)) (node (lf 1405158271937331252) (lf 1008892088102420508) (lf 1044953867785797700) (lf 1405158271937331252)) (node (lf 119311441764553) (lf 9371900847131911159852) (lf 119311441764553) (lf 119311441764553)) (node (lf 68727329415253) (lf 1130484879725854732) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 6241361941) (lf 1080971123422527516) (lf 8707836057283482812428) (lf 6241361941)) (node (lf 1056833) (lf 1080976070419546188) (lf 9445831971600308535400) (lf 1056833)) (node (lf 6375989279) (lf 8264961099116549947444) (lf 6375989279) (lf 6375989279)) (node (lf 115457138711704186634747998) (lf 1130533258775068692) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 1543577607) (lf 3326245) (lf 1130537659237564472) (lf 1543577607)) (node (lf 15771984011) (lf 13087703092) (lf 7969741127546529169444) (lf 15771984011)) (node (lf 100344827885064449117683724) (lf 963856087936253980) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15638257831) (lf 16107044928) (lf 15638257831) (lf 15638257831))) (node (node (lf 6346382602072256233604) (lf 3293529) (lf 1130533263338471512) (lf 6346382602072256233604)) (node (lf 64325255864357) (lf 639043) (lf 8707908129171172032550) (lf 64325255864357)) (node (lf 102762974726248130400518164) (lf 138549069316126) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 110621361578709332299202606) (lf 9298240000213807661152) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 47832446984199) (lf 107212853870620) (lf 1152996279988027400) (lf 47832446984199)) (node (lf 1564827) (lf 810742500590780460) (lf 1098987168514834502) (lf 1564827)) (node (lf 680011) (lf 7379517380278345973806) (lf 680011) (lf 680011)) (node (lf 1103514964915290292) (lf 1130531059214909452) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 999903581552459918) (lf 918841536971112478) (lf 78070694838286) (lf 999903581552459918)) (node (lf 56630151028807) (lf 14362476630) (lf 56630151028807) (lf 56630151028807)) (node (lf 106390194929471084095537232) (lf 12080234548) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 70927023743073) (lf 1071941933532561430) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 11208417415) (lf 3473719) (lf 129752774836292) (lf 11208417415)) (node (lf 846771849111306380) (lf 116553870237760) (lf 1071946878650187812) (lf 846771849111306380)) (node (lf 61028331806735) (lf 139648446742556) (lf 61028331806735) (lf 61028331806735)) (node (lf 128108541542600) (lf 7896161336625625464904) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 96216999387271) (lf 3309923) (lf 1130537662861443182) (lf 96216999387271)) (node (lf 9002857884217955877012) (lf 14362001475) (lf 7969885253729721565240) (lf 9002857884217955877012)) (node (lf 47834326425623) (lf 7527091331768779194412) (lf 47834326425623) (lf 47834326425623)) (node (lf 62129856946257) (lf 698139315229851656) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 118208171532435) (lf 116557896908867) (lf 8560262102494514708488) (lf 118208171532435)) (node (lf 8389107765) (lf 98965710700596) (lf 1044953867785797712) (lf 8389107765)) (node (lf 9224371956932425629850) (lf 7822320302841473335342) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 140204310192311) (lf 85221681168398) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1400995) (lf 13087522846) (lf 6789140490831622602772) (lf 1400995)) (node (lf 1646665) (lf 774704902110019612) (lf 1646665) (lf 1646665)) (node (lf 942187) (lf 109963377180726) (lf 942187) (lf 942187)) (node (lf 141304157569248) (lf 1044925283906158628) (lf 141304157569248) (lf 141304157569248))))) (node (node (node (node (lf 1335429) (lf 3244301) (lf 972868789379727398) (lf 1335429)) (node (lf 1035927981061849222) (lf 1080958479508570156) (lf 7305649325995941199894) (lf 1035927981061849222)) (node (lf 57730333745161) (lf 810733699129049116) (lf 57730333745161) (lf 57730333745161)) (node (lf 7852597349) (lf 963882476215304256) (lf 7852597349) (lf 7852597349))) (node (node (lf 13624254603) (lf 3342663) (lf 1071965573368102982) (lf 13624254603)) (node (lf 1071952929991475342) (lf 109956397858851) (lf 8707908128071660404772) (lf 1071952929991475342)) (node (lf 12396644407632502292552) (lf 900806791725056030) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 139104396091627) (lf 9298167931624653324364) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 14161191059) (lf 3277173) (lf 7305649318299359805448) (lf 14161191059)) (node (lf 135801968320663) (lf 17046683715) (lf 1044943972181000260) (lf 135801968320663)) (node (lf 9076798001593970114710) (lf 8855355984270085161004) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140753663541480) (lf 1130533257969762312) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 118759605059720) (lf 918820090991370268) (lf 9445561705045130936332) (lf 118759605059720)) (node (lf 8523341871) (lf 138548129792064) (lf 9003056061838852423768) (lf 8523341871)) (node (lf 14832738461) (lf 117659421818926) (lf 14832738461) (lf 14832738461)) (node (lf 141304224719085) (lf 1130494775867523092) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 4630618117) (lf 3440925) (lf 891813891691561016) (lf 4630618117)) (node (lf 7046897701) (lf 11677491246) (lf 8560181045397803286550) (lf 7046897701)) (node (lf 15772246155) (lf 1144000075715313692) (lf 15772246155) (lf 15772246155)) (node (lf 7986815079) (lf 14227767360) (lf 7986815079) (lf 7986815079))) (node (node (lf 95118293049483) (lf 3424597) (lf 138004682096720) (lf 95118293049483)) (node (lf 3691421747) (lf 13690830915) (lf 1107976775717650470) (lf 3691421747)) (node (lf 48933972369477) (lf 9298077834343338311710) (lf 48933972369477) (lf 48933972369477)) (node (lf 9298240007368015970476) (lf 117661971955796) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 117108525670547) (lf 3506557) (lf 828737103596027912) (lf 117108525670547)) (node (lf 1007677) (lf 783713206245113886) (lf 1062977062656868420) (lf 1007677)) (node (lf 14564384969) (lf 9371909854331165917228) (lf 14564384969) (lf 14564384969)) (node (lf 13724936101522781667380) (lf 1130494775330652172) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 121506572181645) (lf 1135014318951071772) (lf 6051207674188580175886) (lf 121506572181645)) (node (lf 680003) (lf 116557896908878) (lf 9445831973799331790956) (lf 680003)) (node (lf 15101321375) (lf 954862082686713908) (lf 15101321375) (lf 15101321375)) (node (lf 141304358953199) (lf 738675561106538518) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 2617368583) (lf 3457327) (lf 108856349327387) (lf 2617368583)) (node (lf 3020251149) (lf 954863182198366262) (lf 9445480653445977653284) (lf 3020251149)) (node (lf 130305886871693) (lf 8265096193911231774748) (lf 130305886871693) (lf 130305886871693)) (node (lf 16577781959) (lf 17046683712) (lf 16577781959) (lf 16577781959))) (node (node (lf 7527046286980775231620) (lf 3440987) (lf 1130533264412213352) (lf 7527046286980775231620)) (node (lf 93091568025198314593337364) (lf 139646433083459) (lf 9076861025044543668262) (lf 93091568025198314593337364)) (node (lf 990910679573217428) (lf 783720898397323308) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 132507192058031) (lf 9372081019704308629600) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10256777044238822162438) (lf 94567664214060) (lf 8707754990291166740488) (lf 10256777044238822162438)) (node (lf 2056371) (lf 94567664304172) (lf 8707836089169320017990) (lf 2056371)) (node (lf 1810635) (lf 100067235512366) (lf 1810635) (lf 1810635)) (node (lf 69826975031351) (lf 1130534357749841932) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 6510092319) (lf 954849988058832926) (lf 7969885230639977381902) (lf 6510092319)) (node (lf 98531217821735768226848834) (lf 1135039057157390448) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 123709958095064) (lf 131953475846196) (lf 123709958095064) (lf 123709958095064)) (node (lf 70926889525313) (lf 747687708499165220) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 1122313) (lf 3391803) (lf 134148203773979) (lf 1122313)) (node (lf 1062952877763625100) (lf 123156241842240) (lf 8560181053094384680996) (lf 1062952877763625100)) (node (lf 100948774286038799349235726) (lf 7527046288075924013086) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040960235) (lf 123158724870216) (lf 16040960235) (lf 16040960235))) (node (node (lf 711647915559436422) (lf 3228009) (lf 1153055653616377972) (lf 711647915559436422)) (node (lf 65424767508519) (lf 1080987066810892384) (lf 9076689898154307928120) (lf 65424767508519)) (node (lf 103367511432038939215151126) (lf 900814488306450476) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7584211025) (lf 1130493675550572552) (lf 7584211025) (lf 7584211025))) (node (node (lf 118209782210711) (lf 131951059927107) (lf 9076842994153359736840) (lf 118209782210711)) (node (lf 12685058221) (lf 1135006071808557108) (lf 1108004263508508752) (lf 12685058221)) (node (lf 8389402717) (lf 8265060175009817395246) (lf 8389402717) (lf 8389402717)) (node (lf 1144050111280234678) (lf 1130512367651176462) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 88255274414894044026257412) (lf 783720897659125804) (lf 8781388850795878055956) (lf 88255274414894044026257412)) (node (lf 40136939708425) (lf 7895981168451274506268) (lf 40136939708425) (lf 40136939708425)) (node (lf 1990885) (lf 1008906378532208694) (lf 1990885) (lf 1990885)) (node (lf 3219847) (lf 1071946881670430756) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 155653) (lf 3350935) (lf 1130538757407031332) (lf 155653)) (node (lf 1026915284114751620) (lf 900814488306475052) (lf 1044916484390289428) (lf 1026915284114751620)) (node (lf 48933166964745) (lf 9371720694350722990108) (lf 48933166964745) (lf 48933166964745)) (node (lf 1892547) (lf 123157516910646) (lf 1892547) (lf 1892547))) (node (node (lf 9731907717) (lf 3178821) (lf 138005219033156) (lf 9731907717)) (node (lf 7449468967) (lf 524323) (lf 972867685371740196) (lf 7449468967)) (node (lf 44535523156041) (lf 9297933719155262193694) (lf 44535523156041) (lf 44535523156041)) (node (lf 1941613) (lf 1080976068271784012) (lf 1941613) (lf 1941613))) (node (node (lf 79724190736521) (lf 3195245) (lf 6051198663690790535176) (lf 79724190736521)) (node (lf 93696104730989123407855638) (lf 1144037459110920259) (lf 1098979471933440056) (lf 93696104730989123407855638)) (node (lf 119311441649815) (lf 1008900880973955116) (lf 119311441649815) (lf 119311441649815)) (node (lf 7584161873) (lf 85221278515208) (lf 7584161873) (lf 7584161873))) (node (node (lf 12416376969) (lf 138548129792067) (lf 6051171644292049518604) (lf 12416376969)) (node (lf 16980091037) (lf 954863186225037366) (lf 1153049056546455632) (lf 16980091037)) (node (lf 8389369933) (lf 963865983540903982) (lf 8389369933) (lf 8389369933)) (node (lf 1040507) (lf 1130531059349127182) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1597575) (lf 3260687) (lf 1130533259983028262) (lf 1597575)) (node (lf 7046750245) (lf 95668450885678) (lf 8781388851895389683734) (lf 7046750245)) (node (lf 127557845983430) (lf 7822239228152575868956) (lf 127557845983430) (lf 127557845983430)) (node (lf 7852564549) (lf 1144026463994478656) (lf 7852564549) (lf 7852564549))) (node (node (lf 24740957888523) (lf 3490125) (lf 1107994370387132486) (lf 24740957888523)) (node (lf 4362461229) (lf 13422362691) (lf 9076870031144286797860) (lf 4362461229)) (node (lf 5839167571) (lf 1008893184392560670) (lf 5839167571) (lf 5839167571)) (node (lf 139104396091621) (lf 14227767374) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 46731190509587) (lf 3277175) (lf 9076536749378697986056) (lf 46731190509587)) (node (lf 9076653869361651826838) (lf 783712106733486108) (lf 118753162035268) (lf 9076653869361651826838)) (node (lf 53332287332425) (lf 963864884029276204) (lf 53332287332425) (lf 53332287332425)) (node (lf 16443662547) (lf 1107960283042897928) (lf 16443662547) (lf 16443662547))) (node (node (lf 221195) (lf 954870333855924252) (lf 891789697402585100) (lf 221195)) (node (lf 12819226783) (lf 963880281084444744) (lf 9445795934007196483672) (lf 12819226783)) (node (lf 6510338127) (lf 9298167915131978907694) (lf 6510338127) (lf 6510338127)) (node (lf 9445872513900345000124) (lf 891797948303196180) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 11074084997) (lf 3440927) (lf 1130522266074546232) (lf 11074084997)) (node (lf 7046897673) (lf 107214463828020) (lf 9076843001849941131286) (lf 7046897673)) (node (lf 59928820162629) (lf 7822338307344378200092) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449927719) (lf 14362001472) (lf 7449927719) (lf 7449927719))) (node (node (lf 112709673787525) (lf 3424599) (lf 135247849717787) (lf 112709673787525)) (node (lf 12282388627) (lf 116553870327875) (lf 972868784883367974) (lf 12282388627)) (node (lf 51132995510293) (lf 116558836432926) (lf 51132995510293) (lf 51132995510293)) (node (lf 69826572574767) (lf 139652204838996) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 14295408773) (lf 3441023) (lf 74772159954952) (lf 14295408773)) (node (lf 1564861) (lf 86871082909726) (lf 1153052355081388100) (lf 1564861)) (node (lf 1008925627905638600) (lf 131952938975276) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 134706483601589) (lf 891797947766325260) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 8117414155484147122316) (lf 878296495940796446) (lf 738668409583337486) (lf 8117414155484147122316)) (node (lf 97926681115943860034904130) (lf 138548129792078) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1843297) (lf 7527172400960118521908) (lf 1843297) (lf 1843297)) (node (lf 9445881521099733975230) (lf 891797948437413910) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 9597689991) (lf 3375413) (lf 16844980292) (lf 9597689991)) (node (lf 59926403915789) (lf 13087719478) (lf 8560118002699601379364) (lf 59926403915789)) (node (lf 1062970472097464460) (lf 9371909845535072895004) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 7584161865) (lf 112163608428616) (lf 7584161865) (lf 7584161865))) (node (node (lf 9961448981879698046982) (lf 3375457) (lf 1130538761970434152) (lf 9961448981879698046982)) (node (lf 134702591025317) (lf 14228414548) (lf 1044936275599589432) (lf 134702591025317)) (node (lf 1761367) (lf 7527082324569524437036) (lf 1761367) (lf 1761367)) (node (lf 9372026984762366017710) (lf 108862054031430) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10671546503) (lf 13087408192) (lf 972852292208951304) (lf 10671546503)) (node (lf 1548349) (lf 918829991159496750) (lf 9003056051943247773766) (lf 1548349)) (node (lf 2056415) (lf 963865983540789294) (lf 2056415) (lf 2056415)) (node (lf 13798732086115580952630) (lf 698140415144149006) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 158336117375004) (lf 1008913529518686238) (lf 1152999578523009038) (lf 158336117375004)) (node (lf 127008023060679) (lf 711654507326717980) (lf 127008023060679) (lf 127008023060679)) (node (lf 843877) (lf 954863182198341686) (lf 843877) (lf 843877)) (node (lf 141304359002337) (lf 137999715696676) (lf 141304359002337) (lf 141304359002337))))) (node (node (node (node (lf 548871) (lf 3547567) (lf 1130504672680280102) (lf 548871)) (node (lf 3691372583) (lf 918841537910636588) (lf 1044916484390387732) (lf 3691372583)) (node (lf 44535120437257) (lf 7527055294175667142684) (lf 44535120437257) (lf 44535120437257)) (node (lf 1925283) (lf 918844280247222336) (lf 1925283) (lf 1925283))) (node (node (lf 900799099506311300) (lf 3293509) (lf 138001997496390) (lf 900799099506311300)) (node (lf 96218744414351) (lf 138546787147840) (lf 1098968476817162276) (lf 96218744414351)) (node (lf 62127843434569) (lf 810734798640676894) (lf 62127843434569) (lf 62127843434569)) (node (lf 68727060930637) (lf 8855392030659290234956) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 9731948684) (lf 3162479) (lf 8559955857719852957704) (lf 9731948684)) (node (lf 135802505339063) (lf 16107724912) (lf 8707908139066776682552) (lf 135802505339063)) (node (lf 135804653068487) (lf 1144008871808335916) (lf 135804653068487) (lf 135804653068487)) (node (lf 141303419363565) (lf 85221278613512) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 14563844233) (lf 734173611149213724) (lf 738667310071709708) (lf 14563844233)) (node (lf 4362592303) (lf 112159850332224) (lf 1153051255569743952) (lf 4362592303)) (node (lf 15101305037) (lf 1135002771931119662) (lf 15101305037) (lf 15101305037)) (node (lf 2056427) (lf 1130534357884059662) (lf 2056427) (lf 2056427)))) (node (node (node (lf 7158066364012550996100) (lf 3326229) (lf 1130537658029604902) (lf 7158066364012550996100)) (node (lf 3825524745) (lf 107214061289518) (lf 8560036930209727168534) (lf 3825524745)) (node (lf 127557845983368) (lf 918820090991345692) (lf 127557845983368) (lf 127557845983368)) (node (lf 15638241445) (lf 131948912164928) (lf 15638241445) (lf 15638241445))) (node (node (lf 9887652997285959254020) (lf 3457359) (lf 127553751547984) (lf 9887652997285959254020)) (node (lf 7583834159) (lf 112155421147203) (lf 828753596270444582) (lf 7583834159)) (node (lf 16309199059) (lf 7822320294045380313118) (lf 16309199059) (lf 16309199059)) (node (lf 139104396091565) (lf 1144031961552699470) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10182981059645553156114) (lf 3187075) (lf 7305658325498614562824) (lf 10182981059645553156114)) (node (lf 3825655861) (lf 918820095554846748) (lf 134148203872324) (lf 3825655861)) (node (lf 1549291054346977352) (lf 8265096202707324796972) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 16309182643) (lf 1153059502443986952) (lf 16309182643) (lf 16309182643))) (node (node (lf 1269899) (lf 1008913529384468508) (lf 1044912086343876620) (lf 1269899)) (node (lf 532537) (lf 112159850348620) (lf 9076861061328427384936) (lf 532537)) (node (lf 8523604055) (lf 139649654702126) (lf 8523604055) (lf 8523604055)) (node (lf 70927023792239) (lf 1044920335634071572) (lf 70927023792239) (lf 70927023792239)))) (node (node (node (lf 738671712145571973) (lf 3244321) (lf 1130533261190987832) (lf 738671712145571973)) (node (lf 15772000427) (lf 1080962874132160564) (lf 747687702660694052) (lf 15772000427)) (node (lf 59928551661581) (lf 112160655638556) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040927463) (lf 15033172032) (lf 16040927463) (lf 16040927463))) (node (node (lf 95118293049477) (lf 3211609) (lf 1044953871208480856) (lf 95118293049477)) (node (lf 1482805) (lf 123151745400899) (lf 1107976775717748774) (lf 1482805)) (node (lf 102762974726248130400632852) (lf 9371954882630858309662) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 69826438094895) (lf 138552827412566) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 7822230220957683957892) (lf 3342721) (lf 1071931485487398920) (lf 7822230220957683957892)) (node (lf 2056381) (lf 10604380190) (lf 1044943972181082182) (lf 2056381)) (node (lf 761883) (lf 8264952088618760306734) (lf 761883) (lf 761883)) (node (lf 1135041812513980628) (lf 972862741059141644) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 855771350710796430) (lf 107212987432990) (lf 9002749776382260445198) (lf 855771350710796430)) (node (lf 97926681115943859833552900) (lf 1144030863249358932) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 6510288977) (lf 112162266251316) (lf 6510288977) (lf 6510288977)) (node (lf 70927023841393) (lf 1044920335768289302) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 10134610055) (lf 3506485) (lf 138003205521476) (lf 10134610055)) (node (lf 130304812884133) (lf 112163272884288) (lf 90165322743844) (lf 130304812884133)) (node (lf 61028331806795) (lf 9298239962830412316700) (lf 61028331806795) (lf 61028331806795)) (node (lf 1080992019110461640) (lf 1080973869248528456) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 87420906365067) (lf 3162467) (lf 1108015261108060268) (lf 87420906365067)) (node (lf 9002857885867424759972) (lf 1135023667417153620) (lf 1107986671322300472) (lf 9002857885867424759972)) (node (lf 48934106488855) (lf 9297969755648862617644) (lf 48934106488855) (lf 48934106488855)) (node (lf 1144045712696983726) (lf 1130480481410842632) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 14429642887) (lf 112163273441356) (lf 1098953083654373384) (lf 14429642887)) (node (lf 8389140541) (lf 1080959577745129518) (lf 9076870049835984470086) (lf 8389140541)) (node (lf 1728667) (lf 1144009971319963694) (lf 1728667) (lf 1728667)) (node (lf 135805995245751) (lf 1130494775464869902) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 417827) (lf 10603487262) (lf 9076870019049658892302) (lf 417827)) (node (lf 1035937878814244998) (lf 86871887822876) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 876647) (lf 12214337590) (lf 876647) (lf 876647)) (node (lf 141304291885280) (lf 137999715794980) (lf 141304291885280) (lf 141304291885280))))) (node (node (node (node (lf 1106053) (lf 3326217) (lf 1130512369261789222) (lf 1106053)) (node (lf 819750800901554310) (lf 963864889196724268) (lf 6125057705276382412822) (lf 819750800901554310)) (node (lf 57730333810761) (lf 8855220867485170778140) (lf 57730333810761) (lf 57730333810761)) (node (lf 8929278100447367282850) (lf 13422362688) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 5033271307) (lf 3227975) (lf 1130531063107223622) (lf 5033271307)) (node (lf 131403384938639) (lf 139651063988288) (lf 8707836070477622345764) (lf 131403384938639)) (node (lf 62128917192781) (lf 7896026205547059920926) (lf 62128917192781) (lf 62128917192781)) (node (lf 110016824881924623630630988) (lf 117661435084876) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 1543675923) (lf 3457393) (lf 6125057697579801018376) (lf 1543675923)) (node (lf 100617327796375) (lf 16912449603) (lf 9445840952411284226104) (lf 100617327796375)) (node (lf 9076798002144061571222) (lf 7822338316140471222316) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1153054011731837160) (lf 1044920334828765192) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 118757323341960) (lf 89620667170844) (lf 828739301813977100) (lf 118757323341960)) (node (lf 4228309023) (lf 123154966773824) (lf 1153056753127964752) (lf 4228309023)) (node (lf 16980353237) (lf 116559910174766) (lf 16980353237) (lf 16980353237)) (node (lf 114852675792889672658288700) (lf 738675560972320788) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 2483101701) (lf 3326231) (lf 1153059504457252902) (lf 2483101701)) (node (lf 303113) (lf 1008901984982138926) (lf 82468741349398) (lf 303113)) (node (lf 5302214667) (lf 1008892084880932892) (lf 5302214667) (lf 5302214667)) (node (lf 1099008067021611172) (lf 963886874261880896) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 86321394720907) (lf 3244369) (lf 130849266335771) (lf 86321394720907)) (node (lf 925761) (lf 963882476215304259) (lf 1044926379994939430) (lf 925761)) (node (lf 16309182611) (lf 8265060166213724373022) (lf 16309182611) (lf 16309182611)) (node (lf 9298240007368016167116) (lf 16107044942) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 12147925139) (lf 3416479) (lf 8707610875103090622472) (lf 12147925139)) (node (lf 12416639157) (lf 10470162460) (lf 1062968266563715140) (lf 12416639157)) (node (lf 14564384981) (lf 8265105209906579554348) (lf 14564384981) (lf 14564384981)) (node (lf 68727329300565) (lf 738675560435449868) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 33537050976269) (lf 10940022812) (lf 8707908114877520871436) (lf 33537050976269)) (node (lf 565315) (lf 13691387980) (lf 9076870070726705397868) (lf 565315)) (node (lf 8523603999) (lf 100067638165556) (lf 8523603999) (lf 8523603999)) (node (lf 115457138711704186634616894) (lf 1071941933398343700) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 2617319431) (lf 3309863) (lf 1107986673805738040) (lf 2617319431)) (node (lf 8633859947400709554314) (lf 1144013269854871604) (lf 8560036937906308562980) (lf 8633859947400709554314)) (node (lf 100344827939109294114947084) (lf 1080949679992717340) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16577847527) (lf 1135039055815114816) (lf 16577847527) (lf 16577847527))) (node (node (lf 7526974222789667537028) (lf 3342681) (lf 1130537661385048152) (lf 7526974222789667537028)) (node (lf 64325255864341) (lf 1597518) (lf 8781695105466144456742) (lf 64325255864341)) (node (lf 134704738771155) (lf 139648580960286) (lf 134704738771155) (lf 134704738771155)) (node (lf 140203907735787) (lf 9372026976508780085344) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10256632915856606773254) (lf 86871082557470) (lf 891787498379329544) (lf 10256632915856606773254)) (node (lf 2056383) (lf 94567664189484) (lf 1107994367903793222) (lf 2056383)) (node (lf 104576584825608356753915930) (lf 819750794927980590) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1135041811574325428) (lf 1062934733606715404) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 8191210140077751713934) (lf 89620801503262) (lf 972855590743736334) (lf 8191210140077751713934)) (node (lf 43435608825863) (lf 15033565280) (lf 43435608825863) (lf 43435608825863)) (node (lf 141302345490649) (lf 116560312827956) (lf 141302345490649) (lf 141302345490649)) (node (lf 70927023743041) (lf 1130537656955863062) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 13355901063) (lf 3506487) (lf 138004547862596) (lf 13355901063)) (node (lf 1062952877763674276) (lf 116561319460928) (lf 1098968476817063972) (lf 1062952877763674276)) (node (lf 61028197556295) (lf 9372080982320913285148) (lf 61028197556295) (lf 61028197556295)) (node (lf 131957033582792) (lf 116561655005256) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 96217938927759) (lf 3342691) (lf 1108016360619688046) (lf 96217938927759)) (node (lf 9002857885867424645268) (lf 14362894422) (lf 8560181064089500958776) (lf 9002857885867424645268)) (node (lf 65426780905495) (lf 819749695416352812) (lf 65426780905495) (lf 65426780905495)) (node (lf 7584211053) (lf 698140414741495816) (lf 7584211053) (lf 7584211053))) (node (node (lf 118209782145171) (lf 117657408552995) (lf 8707836055084459556872) (lf 118209782145171)) (node (lf 4094009373) (lf 918833289694380084) (lf 1062968266563715152) (lf 4094009373)) (node (lf 1810525) (lf 7896107279136445759534) (lf 1810525) (lf 1810525)) (node (lf 135805189939383) (lf 78073580519438) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1466531) (lf 1134993975838007326) (lf 738671707312914452) (lf 1466531)) (node (lf 44535120453701) (lf 7527046286976412385308) (lf 44535120453701) (lf 44535120453701)) (node (lf 106994141370981130044981282) (lf 7822338321638029361206) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3162371) (lf 1130531060825522212) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1597573) (lf 3260685) (lf 1130522264866586662) (lf 1597573)) (node (lf 8486322024707295297670) (lf 1080971124496269356) (lf 738672807629848598) (lf 8486322024707295297670)) (node (lf 128107668906183) (lf 7527082315773431414812) (lf 128107668906183) (lf 128107668906183)) (node (lf 7047258181) (lf 1008918473160097856) (lf 7047258181) (lf 7047258181))) (node (node (lf 11476787339) (lf 3375437) (lf 1071965571220619334) (lf 11476787339)) (node (lf 1071961176664260750) (lf 109962102161480) (lf 8781695104366632828964) (lf 1071961176664260750)) (node (lf 12396716465226540220488) (lf 918821190502973470) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 132507057873101) (lf 131955086458956) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 12013723795) (lf 3309941) (lf 738665111048454152) (lf 12013723795)) (node (lf 7010591510958326464662) (lf 17047249022) (lf 1062958370958917700) (lf 7010591510958326464662)) (node (lf 1777753) (lf 112161729380396) (lf 1777753) (lf 1777753)) (node (lf 140753663525096) (lf 1071941932593037320) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 118759605043336) (lf 918841536836894748) (lf 891789696731480076) (lf 118759605043336)) (node (lf 8523341855) (lf 139647641436224) (lf 9076843038133824847960) (lf 8523341855)) (node (lf 16980353181) (lf 9298122879135705120814) (lf 16980353181) (lf 16980353181)) (node (lf 141304224653533) (lf 1130504671472320532) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 4630683653) (lf 3473693) (lf 1130512370469748792) (lf 4630683653)) (node (lf 7046733833) (lf 13087653934) (lf 8707754997987748134934) (lf 7046733833)) (node (lf 1053954476615417994) (lf 7527172387765978988572) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7047274567) (lf 1135023662652096576) (lf 7047274567) (lf 7047274567))) (node (node (lf 112710479093899) (lf 3473749) (lf 134148203872283) (lf 112710479093899)) (node (lf 92487031301390908245950482) (lf 13691805772) (lf 891803991053746214) (lf 92487031301390908245950482)) (node (lf 46734814781461) (lf 963857187447881758) (lf 46734814781461) (lf 46734814781461)) (node (lf 9298226494919463764140) (lf 123159530176596) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10537312389) (lf 3539325) (lf 8560117987306438590472) (lf 10537312389)) (node (lf 516147) (lf 810734804009386014) (lf 1099005860212703300) (lf 516147)) (node (lf 123709622493385) (lf 8855446056262632734764) (lf 123709622493385) (lf 123709622493385)) (node (lf 13724904574675183108148) (lf 828747552983023628) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 846763051944411276) (lf 1144003926019784732) (lf 6125057700878335901710) (lf 846763051944411276)) (node (lf 1630403) (lf 117657408553038) (lf 9445840980998586548332) (lf 1630403)) (node (lf 17114587351) (lf 963869282075672628) (lf 17114587351) (lf 17114587351)) (node (lf 141304358887647) (lf 1130493676490096662) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 4764852231) (lf 3244337) (lf 108862053597252) (lf 4764852231)) (node (lf 7315234859) (lf 963870386754863158) (lf 828752495953510436) (lf 7315234859)) (node (lf 130306960629901) (lf 116558702215196) (lf 130306960629901) (lf 130306960629901)) (node (lf 16577781927) (lf 1144052852273938496) (lf 16577781927) (lf 16577781927))) (node (node (lf 7527046286980976582788) (lf 3473755) (lf 1071984265065775208) (lf 7527046286980976582788)) (node (lf 101716973740197) (lf 139651063988302) (lf 9445795906519405789222) (lf 101716973740197)) (node (lf 9003002018649834406036) (lf 7895990184446622285868) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 140203907735727) (lf 138554572243056) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10256777044239291965446) (lf 95667175841838) (lf 8781541966586139164680) (lf 10256777044239291965446)) (node (lf 1400987) (lf 1080958478233501740) (lf 8781623065464292442182) (lf 1400987)) (node (lf 2056413) (lf 9371765740242601426990) (lf 2056413) (lf 2056413)) (node (lf 65427854778423) (lf 1130537656284774412) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 6510092317) (lf 963857187447791646) (lf 8560181040999756775438) (lf 6510092317)) (node (lf 98530627489893313900199942) (lf 16912613500) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1153045214564942040) (lf 138550545711156) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 70926889394241) (lf 1130494776941264932) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 1188989884648439812) (lf 3506491) (lf 134150821412932) (lf 1188989884648439812)) (node (lf 1433647) (lf 123151745310784) (lf 8707755005684329529380) (lf 1433647)) (node (lf 100949364581849158054887438) (lf 774706002561171486) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 15906726091) (lf 131954818023496) (lf 15906726091) (lf 15906726091))) (node (node (lf 783705509597364358) (lf 3260777) (lf 1153059509691744372) (lf 783705509597364358)) (node (lf 65424767508503) (lf 15033720928) (lf 9445624779629170049080) (lf 65424767508503)) (node (lf 103367511432038939215052822) (lf 918828887084367916) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 62129722695761) (lf 747682759421771784) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 7896026205551422750854) (lf 131954482741360) (lf 9445777875628221857800) (lf 7896026205551422750854)) (node (lf 12685058205) (lf 100065222328374) (lf 1062977062656868432) (lf 12685058205)) (node (lf 6510321693) (lf 8855355985369596788782) (lf 6510321693) (lf 6510321693)) (node (lf 1112522164304265398) (lf 85221681266702) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 99517413499013) (lf 810742495423397932) (lf 8560036929110215540756) (lf 99517413499013)) (node (lf 48933703852103) (lf 8264916049926136627228) (lf 48933703852103) (lf 48933703852103)) (node (lf 1876163) (lf 12214452278) (lf 1876163) (lf 1876163)) (node (lf 3227907) (lf 1130534359360454692) (lf 3227907) (lf 3227907)))))) (node (node (node (node (node (lf 286725) (lf 3449251) (lf 1153011674963247140) (lf 286725)) (node (lf 1026919682161262724) (lf 918828887084204067) (lf 891794095449096212) (lf 1026919682161262724)) (node (lf 57729259986953) (lf 6715398554930970476572) (lf 57729259986953) (lf 57729259986953)) (node (lf 1892515) (lf 131953610063926) (lf 1892515) (lf 1892515))) (node (node (lf 110510650499205) (lf 3195205) (lf 140746078847003) (lf 110510650499205)) (node (lf 7449468943) (lf 1335360) (lf 1044925280483409956) (lf 7449468943)) (node (lf 53331750412365) (lf 783713200876404766) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129722712141) (lf 13690847308) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 79724123619464) (lf 3244397) (lf 666607516205088776) (lf 79724123619464)) (node (lf 93696104703966975552176150) (lf 16107044899) (lf 1107986671322398776) (lf 93696104703966975552176150)) (node (lf 135804250415255) (lf 1080958476085624876) (lf 135804250415255) (lf 135804250415255)) (node (lf 8657969233) (lf 137997836648456) (lf 8657969233) (lf 8657969233))) (node (node (lf 14563860617) (lf 138551552508028) (lf 6051207673089068548108) (lf 14563860617)) (node (lf 1135011022027194524) (lf 1008906381753581622) (lf 1071986461069115472) (lf 1135011022027194524)) (node (lf 6241755165) (lf 1008901980485697582) (lf 6241755165) (lf 6241755165)) (node (lf 2072827) (lf 1062934733740933134) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1204363) (lf 3326223) (lf 1071947981182058534) (lf 1204363)) (node (lf 466983) (lf 918829986596020270) (lf 9002749780780306956310) (lf 466983)) (node (lf 118760746303624) (lf 100066027552796) (lf 118760746303624) (lf 118760746303624)) (node (lf 6778560549) (lf 116553870327872) (lf 6778560549) (lf 6778560549))) (node (node (lf 42333143932939) (lf 3359055) (lf 1130538759688732742) (lf 42333143932939)) (node (lf 7583686701) (lf 13423370312) (lf 9445831934216913190948) (lf 7583686701)) (node (lf 7718215763) (lf 1080950779504230430) (lf 7718215763) (lf 7718215763)) (node (lf 132507057823949) (lf 1008923970718318670) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 46731190509573) (lf 3309943) (lf 9445471630853560107016) (lf 46731190509573)) (node (lf 9076653868811560468630) (lf 810733704497758236) (lf 127550328799300) (lf 9076653868811560468630)) (node (lf 12691792317210438565960) (lf 1008900880974069804) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 16443662515) (lf 1107970729612066824) (lf 16443662515) (lf 16443662515))) (node (node (lf 1286299) (lf 963856087936163868) (lf 8560181039900245147660) (lf 1286299)) (node (lf 17114325167) (lf 1008916277358231624) (lf 9445831962804215513176) (lf 17114325167)) (node (lf 8523620447) (lf 9371954891426951331886) (lf 8523620447) (lf 8523620447)) (node (lf 9445872513899808129212) (lf 85222083919892) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 10000375941) (lf 3490079) (lf 1044936279022436408) (lf 10000375941)) (node (lf 3154485291) (lf 918833285130903604) (lf 9076861016248450646038) (lf 3154485291)) (node (lf 44535388872717) (lf 7896125283639350624284) (lf 44535388872717) (lf 44535388872717)) (node (lf 7986798663) (lf 1135024762163740736) (lf 7986798663) (lf 7986798663))) (node (node (lf 95118293082253) (lf 3473751) (lf 135250333057104) (lf 95118293082253)) (node (lf 16308953267) (lf 116561319460942) (lf 1044926379995037734) (lf 16308953267)) (node (lf 64327135043605) (lf 117658348077086) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129856700463) (lf 123159664394326) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 14295670933) (lf 3473791) (lf 972852292208853000) (lf 14295670933)) (node (lf 1548467) (lf 954849992085504030) (lf 1153055653616320580) (lf 1548467)) (node (lf 778333) (lf 138550008840236) (lf 778333) (lf 778333)) (node (lf 139104664461525) (lf 1130512367516958732) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1302559) (lf 810734798842003486) (lf 7969732108252646506510) (lf 1302559)) (node (lf 97926090784102505085681668) (lf 139647641436238) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6510338137) (lf 900818886755680308) (lf 6510338137) (lf 6510338137)) (node (lf 9445881521099197104318) (lf 85222218137622) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 10134560903) (lf 3391797) (lf 118753161936923) (lf 10134560903)) (node (lf 90673421238057828838834188) (lf 1135007169977540662) (lf 8707691955289546227748) (lf 90673421238057828838834188)) (node (lf 1062970472097464460) (lf 123155772080156) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 13282160193960349040712) (lf 9371864833728054919240) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 9961593097067773902854) (lf 3408225) (lf 1153059508886437992) (lf 9961593097067773902854)) (node (lf 134702591025301) (lf 14227767363) (lf 1062950674377506872) (lf 134702591025301)) (node (lf 65426915254355) (lf 7822230229749414133804) (lf 65426915254355) (lf 65426915254355)) (node (lf 1080995317913796782) (lf 16844980251) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 12282224791) (lf 109960827043907) (lf 1044909887320621064) (lf 12282224791)) (node (lf 4362575925) (lf 95667175931950) (lf 9076843028238220197958) (lf 4362575925)) (node (lf 1826971) (lf 1008901980485582894) (lf 1826971) (lf 1826971)) (node (lf 113039213249465437307715638) (lf 1130485979371716622) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 303139) (lf 1080953531370700830) (lf 8560262105793049591822) (lf 303139)) (node (lf 118210990497927) (lf 7526983236581629083676) (lf 118210990497927) (lf 118210990497927)) (node (lf 876645) (lf 963870381587300406) (lf 876645) (lf 876645)) (node (lf 141304358904033) (lf 891802896575283236) (lf 141304358904033) (lf 141304358904033))))) (node (node (node (node (lf 155659) (lf 3178761) (lf 91269867536422) (lf 155659)) (node (lf 88859811120685952352403462) (lf 94563235029036) (lf 1098959680724140052) (lf 88859811120685952352403462)) (node (lf 57730333745221) (lf 783712102304301084) (lf 57730333745221) (lf 57730333745221)) (node (lf 1990851) (lf 109956397858880) (lf 1990851) (lf 1990851))) (node (node (lf 1138699) (lf 3342661) (lf 972886381565771846) (lf 1138699)) (node (lf 131403384971431) (lf 138551552344128) (lf 1107975676206120996) (lf 131403384971431)) (node (lf 62128917192783) (lf 7379508364282998194206) (lf 62128917192783) (lf 62128917192783)) (node (lf 68727060930605) (lf 116561923440716) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 9731948680) (lf 3244399) (lf 675614715459846152) (lf 9731948680)) (node (lf 101717107859607) (lf 1135039055815114819) (lf 9445777902016500924472) (lf 101717107859607)) (node (lf 135804116066455) (lf 7527172396562072010796) (lf 135804116066455) (lf 135804116066455)) (node (lf 141303419363561) (lf 137997836746760) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 14564139157) (lf 878288799225069596) (lf 7969732107153134878732) (lf 14564139157)) (node (lf 4362592287) (lf 9664315456) (lf 1108016358136594512) (lf 4362592287)) (node (lf 16980386013) (lf 1144009971320078382) (lf 16980386013) (lf 16980386013)) (node (lf 2072701) (lf 1130537656418992142) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1089541) (lf 3162391) (lf 1107976778201088038) (lf 1089541)) (node (lf 7046897703) (lf 954858784151855150) (lf 828744799372115990) (lf 7046897703)) (node (lf 1663051) (lf 85767141982236) (lf 1663051) (lf 1663051)) (node (lf 16443613413) (lf 639040) (lf 16443613413) (lf 16443613413))) (node (node (lf 9887797112474035109892) (lf 3539279) (lf 138004279394384) (lf 9887797112474035109892)) (node (lf 532525) (lf 112163272900684) (lf 8560118003799113007142) (lf 532525)) (node (lf 14295916691) (lf 7896107270340352737310) (lf 14295916691) (lf 14295916691)) (node (lf 132507057627309) (lf 1080987063388209230) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10182981059645083369476) (lf 3219847) (lf 747672310303211528) (lf 10182981059645083369476)) (node (lf 4362543159) (lf 85771571281948) (lf 135247849717828) (lf 4362543159)) (node (lf 1549291054346960968) (lf 8855392013067104190508) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 9224480056519836713138) (lf 698136016963354636) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1286173) (lf 1080953531236483100) (lf 1062926485121794060) (lf 1286173)) (node (lf 8657575993) (lf 954875280852942924) (lf 9445795942803289505896) (lf 8657575993)) (node (lf 6376054815) (lf 9372080992216517935150) (lf 6376054815) (lf 6376054815)) (node (lf 69826975227999) (lf 1130531059751780372) (lf 69826975227999) (lf 69826975227999)))) (node (node (node (lf 1105927) (lf 3277089) (lf 1071957876786708536) (lf 1105927)) (node (lf 11745452171) (lf 12080930868) (lf 7305658340891777351716) (lf 11745452171)) (node (lf 100344827939109294114947140) (lf 9298077833243826683932) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16577798375) (lf 1135030259721961536) (lf 16577798375) (lf 16577798375))) (node (node (lf 112710479093893) (lf 3227993) (lf 1130531064315183192) (lf 112710479093893)) (node (lf 29140480991253) (lf 131948912164931) (lf 1153012772662542374) (lf 29140480991253)) (node (lf 102762974708232082422267924) (lf 131951999451166) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 110621361578709332567834670) (lf 139652339056726) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 1237015) (lf 89620667826204) (lf 1098953083654275080) (lf 1237015)) (node (lf 1564851) (lf 1144001176435408926) (lf 1062958370958999622) (lf 1564851)) (node (lf 778323) (lf 98967723868206) (lf 778323) (lf 778323)) (node (lf 1135041812513980596) (lf 1130522263121756172) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 999886538786652302) (lf 900806791725080606) (lf 9076536752677232869390) (lf 999886538786652302)) (node (lf 1630279) (lf 1008923973939626070) (lf 1630279) (lf 1630279)) (node (lf 8657838169) (lf 963869282075787316) (lf 8657838169) (lf 8657838169)) (node (lf 70927023841377) (lf 1130531059885998102) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 11208351879) (lf 3522869) (lf 127553751547972) (lf 11208351879)) (node (lf 130303739076749) (lf 10939383872) (lf 972867685371641892) (lf 130303739076749)) (node (lf 61028331806791) (lf 9372026939125384740892) (lf 61028331806791) (lf 61028331806791)) (node (lf 131957033582820) (lf 13422411848) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 96216999387275) (lf 3195235) (lf 1130538762238869612) (lf 96216999387275)) (node (lf 9002857885867424759956) (lf 1144030862041055299) (lf 1153022668267094072) (lf 9002857885867424759956)) (node (lf 65426915254295) (lf 9371756731943835041836) (lf 65426915254295) (lf 65426915254295)) (node (lf 1974385) (lf 698136016694919176) (lf 1974385) (lf 1974385))) (node (node (lf 14429905047) (lf 9664315459) (lf 1107960283043332104) (lf 14429905047)) (node (lf 4094074925) (lf 11678122030) (lf 9076897071433748742214) (lf 4094074925)) (node (lf 2056395) (lf 7527172397661583638574) (lf 2056395) (lf 2056395)) (node (lf 140204310323415) (lf 828747553117241358) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1351843) (lf 10940039198) (lf 6051207677487115059220) (lf 1351843)) (node (lf 8486466154191170060422) (lf 9297870667660967264284) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 942183) (lf 1144014369366474806) (lf 942183) (lf 942183)) (node (lf 1157564759124345056) (lf 972867689868099620) (lf 1157564759124345056) (lf 1157564759124345056))))) (node (node (node (node (lf 1138821) (lf 3178765) (lf 91269867634726) (lf 1138821)) (node (lf 1035927981531652258) (lf 1008900880973979692) (lf 6789140491931134230550) (lf 1035927981531652258)) (node (lf 48933703852041) (lf 95667980976156) (lf 48933703852041) (lf 48933703852041)) (node (lf 1876069) (lf 112155421147200) (lf 1876069) (lf 1876069))) (node (node (lf 9597722763) (lf 3260743) (lf 1062958374113345606) (lf 9597722763)) (node (lf 855780147877691534) (lf 918844280247222307) (lf 8781623046772594769956) (lf 855780147877691534)) (node (lf 62128917192777) (lf 8264961087021922041886) (lf 62128917192777) (lf 62128917192777)) (node (lf 110016824881924623630630956) (lf 8855446073854818779212) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 10134659219) (lf 3482023) (lf 6789140484234552836104) (lf 10134659219)) (node (lf 135801968418983) (lf 16913031292) (lf 108857020432452) (lf 135801968418983)) (node (lf 9076770979996205891734) (lf 7896125292435443646508) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 132507124990184) (lf 1130531058946473992) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 118759605059732) (lf 85766403784732) (lf 828739302619283468) (lf 118759605059732)) (node (lf 8523341879) (lf 131951059927104) (lf 8707908156658962727000) (lf 8523341879)) (node (lf 14832803997) (lf 9371900848231422787630) (lf 14832803997) (lf 14832803997)) (node (lf 114852675792889672121417788) (lf 1130493676355878932) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 4630585349) (lf 3375389) (lf 101165472186424) (lf 4630585349)) (node (lf 860197) (lf 1008901980485607470) (lf 1044917583901917206) (lf 860197)) (node (lf 15772262603) (lf 10469507100) (lf 15772262603) (lf 15772262603)) (node (lf 1892455) (lf 1008922871206674496) (lf 1892455) (lf 1892455))) (node (node (lf 95117487743115) (lf 3375445) (lf 130852286480464) (lf 95117487743115)) (node (lf 1369155863667130412) (lf 1008918473160097859) (lf 1062940778772856870) (lf 1369155863667130412)) (node (lf 8929188018558074372242) (lf 8855355976573503766558) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9298240007368016167084) (lf 16912449614) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 14295408787) (lf 3441021) (lf 828737102790721544) (lf 14295408787)) (node (lf 12416630964) (lf 1144000076923781148) (lf 1071975465952673860) (lf 12416630964)) (node (lf 123709622509769) (lf 117659287601196) (lf 123709622509769) (lf 123709622509769)) (node (lf 68727329169461) (lf 1130493675819008012) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 85837127663780156267462668) (lf 10469531676) (lf 9076861010750892507148) (lf 85837127663780156267462668)) (node (lf 581699) (lf 1135019265948090444) (lf 9445804952201567518828) (lf 581699)) (node (lf 15101321431) (lf 900818886352961588) (lf 15101321431) (lf 15101321431)) (node (lf 115457138711704186097745982) (lf 1130537656821645332) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 4764803079) (lf 3326247) (lf 1153022670079524920) (lf 4764803079)) (node (lf 1417261) (lf 918834384642531382) (lf 8707610890496253411364) (lf 1417261)) (node (lf 100344827939107644646129676) (lf 10469621788) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040911047) (lf 1144046255204073536) (lf 16040911047) (lf 16040911047))) (node (node (lf 7527046280383705464964) (lf 3359067) (lf 1153059507812696152) (lf 7527046280383705464964)) (node (lf 64324987297813) (lf 138546787237955) (lf 9076843010646034153510) (lf 64324987297813)) (node (lf 134704738771093) (lf 783720897457799212) (lf 134704738771093) (lf 134704738771093)) (node (lf 132507192090799) (lf 138553498501216) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10256777031044682629126) (lf 86871082819614) (lf 7969885227341442498568) (lf 10256777031044682629126)) (node (lf 1466539) (lf 900814493138354220) (lf 1153030364848586822) (lf 1466539)) (node (lf 1827037) (lf 7896026214343152943150) (lf 1827037) (lf 1827037)) (node (lf 2023543) (lf 1130533258238197772) (lf 2023543) (lf 2023543))) (node (node (lf 4362330141) (lf 86866653634590) (lf 1044913185855406094) (lf 4362330141)) (node (lf 56630687948871) (lf 1144037460319125600) (lf 56630687948871) (lf 56630687948871)) (node (lf 141302345474265) (lf 117659824472116) (lf 141302345474265) (lf 141302345474265)) (node (lf 70927023611969) (lf 1107970730551590934) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 13356032135) (lf 3211577) (lf 130852286480452) (lf 13356032135)) (node (lf 1062944631225090188) (lf 117653516083264) (lf 891802891542118436) (lf 1062944631225090188)) (node (lf 61028197523471) (lf 6420241643651337650206) (lf 61028197523471) (lf 61028197523471)) (node (lf 131957033566408) (lf 8265105225299742343240) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 96217938911371) (lf 3178857) (lf 1130538762775740532) (lf 96217938911371)) (node (lf 1499191) (lf 1135024762163740739) (lf 8707755016679445807160) (lf 1499191)) (node (lf 103367511432038939215151174) (lf 100067101294636) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 62129856913489) (lf 1130485978969063432) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 100615985488007) (lf 117657408553027) (lf 9002983960264349253640) (lf 100615985488007)) (node (lf 8389107757) (lf 98965710815284) (lf 1071975465952673872) (lf 8389107757)) (node (lf 6510321749) (lf 109962840309806) (lf 6510321749) (lf 6510321749)) (node (lf 1144050111280365782) (lf 137998239301646) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 1351717) (lf 1135014319085289502) (lf 7305649324896429572116) (lf 1351717)) (node (lf 48933166964805) (lf 774704903049543708) (lf 48933166964805) (lf 48933166964805)) (node (lf 1892581) (lf 112162400469046) (lf 1892581) (lf 1892581)) (node (lf 3187075) (lf 1062939682415673380) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1138823) (lf 3162383) (lf 1044926383417786406) (lf 1138823)) (node (lf 319525) (lf 11544059948) (lf 7969732112650693017622) (lf 319525)) (node (lf 119310502125705) (lf 98966515908636) (lf 119310502125705) (lf 119310502125705)) (node (lf 7852630117) (lf 1080976068271767616) (lf 7852630117) (lf 7852630117))) (node (node (lf 13624270987) (lf 3391821) (lf 1130534361642156102) (lf 13624270987)) (node (lf 1071961176664227982) (lf 109956397858883) (lf 9076843009546522525732) (lf 1071961176664227982)) (node (lf 12396716473473078771784) (lf 86866653610014) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 132507057873069) (lf 9298239989218691383372) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 14161207443) (lf 3162487) (lf 7969732104954111623176) (lf 14161207443)) (node (lf 9076653869361651925158) (lf 1144052852273938499) (lf 1098987168514752580) (lf 9076653869361651925158)) (node (lf 53332287348821) (lf 9298077842039919706156) (lf 53332287348821) (lf 53332287348821)) (node (lf 1990771) (lf 1130534357481406472) (lf 1990771) (lf 1990771))) (node (node (lf 1269787) (lf 85767142006812) (lf 76971183210508) (lf 1269787)) (node (lf 12819292335) (lf 918844284810657864) (lf 9445777919608686968920) (lf 12819292335)) (node (lf 9298167940976408625308) (lf 9371909855430677545006) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 139104664395965) (lf 81368424079380) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 4630814725) (lf 3490077) (lf 101165472284728) (lf 4630814725)) (node (lf 466953) (lf 1135002771931029550) (lf 1044917583902015510) (lf 466953)) (node (lf 1679437) (lf 7896107269240841109532) (lf 1679437) (lf 1679437)) (node (lf 7047274535) (lf 1144030862041055296) (lf 7047274535) (lf 7047274535))) (node (node (lf 112711552835723) (lf 3539285) (lf 134150821412944) (lf 112711552835723)) (node (lf 12282405043) (lf 1135019264605519939) (lf 7969885243834116915238) (lf 12282405043)) (node (lf 64327403610181) (lf 1008893184392675358) (lf 64327403610181) (lf 64327403610181)) (node (lf 9298240007367613317292) (lf 131955623329876) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 12147990677) (lf 3359103) (lf 8707691939896383438856) (lf 12147990677)) (node (lf 516123) (lf 819742003264143390) (lf 1108013059601662020) (lf 516123)) (node (lf 15101272277) (lf 123156845821996) (lf 15101272277) (lf 15101272277)) (node (lf 13724936101521842143284) (lf 1130504670935449612) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 990878240020267148) (lf 1144000075715338268) (lf 6789140487533087719438) (lf 990878240020267148)) (node (lf 1663171) (lf 123154966773838) (lf 9445831974898843418734) (lf 1663171)) (node (lf 14967038111) (lf 1008905279020466228) (lf 14967038111) (lf 14967038111)) (node (lf 140204310388959) (lf 747682760361295894) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 2617434119) (lf 3309873) (lf 108859906113604) (lf 2617434119)) (node (lf 3020201997) (lf 1008906378532118582) (lf 7305739405685070168100) (lf 3020201997)) (node (lf 129757137707210) (lf 9371900838335818137628) (lf 129757137707210) (lf 129757137707210)) (node (lf 15503777959) (lf 918844280381472840) (lf 15503777959) (lf 15503777959))) (node (node (lf 1171471) (lf 3490139) (lf 1130534363923857512) (lf 1171471)) (node (lf 134702322573461) (lf 963886874261880899) (lf 891813885987291192) (lf 134702322573461)) (node (lf 1098997070630109332) (lf 8264925065921484406828) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 140203773485231) (lf 139654083887216) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10671546515) (lf 98965710725172) (lf 9002902895471056437256) (lf 10671546515)) (node (lf 2056363) (lf 11543904300) (lf 9002983994349209714758) (lf 2056363)) (node (lf 1810587) (lf 918829986595995694) (lf 1810587) (lf 1810587)) (node (lf 13798732086116386390070) (lf 1107970729880502284) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 158333969612828) (lf 963877533244899358) (lf 8707754993589701623822) (lf 158333969612828)) (node (lf 98531217785703672605851654) (lf 17046831230) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 140752589668572) (lf 139650057355316) (lf 140752589668572) (lf 140752589668572)) (node (lf 70926084087873) (lf 828752501791981604) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 9731907719) (lf 3522875) (lf 134148673929284) (lf 9731907719)) (node (lf 3154468903) (lf 123158389325888) (lf 8781541981979301953572) (lf 3154468903)) (node (lf 100949364644900102929465358) (lf 8264916051025648255006) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040943819) (lf 138551887888456) (lf 16040943819) (lf 16040943819))) (node (node (lf 783713206245908618) (lf 3309929) (lf 1153059509825962102) (lf 783713206245908618)) (node (lf 30239992635415) (lf 15033172035) (lf 972878680488017976) (lf 30239992635415)) (node (lf 119311441748167) (lf 94563235004460) (lf 119311441748167) (lf 119311441748167)) (node (lf 7584194665) (lf 1130494775062216712) (lf 7584194665) (lf 7584194665))) (node (node (lf 10134659209) (lf 1335440) (lf 8781713103371979554824) (lf 10134659209)) (node (lf 16980091061) (lf 900819990696493110) (lf 1071984262045827152) (lf 16980091061)) (node (lf 6241820749) (lf 112161863598126) (lf 6241820749) (lf 6241820749)) (node (lf 1144050110474928310) (lf 137998239399950) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 125906229502117) (lf 94568939257900) (lf 828743700665794580) (lf 125906229502117)) (node (lf 57729796874311) (lf 8855211860285916020764) (lf 57729796874311) (lf 57729796874311)) (node (lf 1876131) (lf 116560447045686) (lf 1876131) (lf 1876131)) (node (lf 3260675) (lf 1130537657895387172) (lf 3260675) (lf 3260675)))))))
set_option maxRecDepth 524288 in
private def p35262 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14c7f68feb076a00dc03e8811101e24bc4968887105e53141e483cb02b64a3422684b90982044c8c691f9008e0b9c016814d013206e41b154f7862253d611f9260a9e751cc03e54dfa9be53be93b823f24c253bca78c22924a120ce02b83b709da20cc1f054ef80ae0edc0f886532882086c90e82f706224a3ca5c84f51067224444b892d1222203c419807d000a056aa76c02701b553ae14286d0a9d30c4410d54e7876a00dc1e554e58cf61b9aa18c70b2861538e38883af2521531ea6386b4a9c31c8c3cd874c8eff0ed401b83cb298a13043bf928d05ce47e2a39d473110d1d960dc814c8ec31d942f787608eff00dc1e594c509724a34315877ea9bf19441de841d07d953763299440a9b700dc93654d9876e191c27583e0a9af0ea4a6ac5c103a1534ea07889290ab238c42a54d18322062c94291f909da0454a5e54cb9132532c33354cf8ac6117aa66c6090dd9532e47188fea9931adca63c6090e9953161da8625097e0f2a28ccbc317b21b0c5ef45178a2e158428c54c380ee4f52a60c53509561452a5fc4c1079552eea5c94bb02b552f61db83e102ae52eea568896a973191c27a83e0864b196c03583ee86470c8c1a78324a96f01040829496a96b01640e48156a96718ac33954b19246208aa57c50507dd0fa61de83e8a95b244441954ab80e20fb217ac2f5068e0bc2a54c58b294f16dc2ed540d80ee5032a52c1690b7e1452a51c1410b2e13726e1c50307d1338ea518dc306ee338aa51c36d06ce0da4676475f8c76186c390866711ee24b448f875e8eab07bc02482008ea31cdc62e453d8b1614f42ed46bf8eaa17ec3a846bb8d7e17e435d54a18b1e1fa42ef48599272245c42c549f8bb616e43f585e0a93b1c8c3a741d386960d142dd81d2843b0e841d2821ca9370e7c18e54998c2200b2a4bc09701ad51863c487870fd91dfe39187528ef71dec301877ea7cb0d0ca3089308bc706a49f285728bc3178c2ab85e09297252c43fc343110621faa4ac305128a21c64958870a9270c4c28941c3834e070aa48c5bb0bb5523e04b80d4a91b06b40d380d4a91712b43974919925e2462a44c09701f5521e3dd86e2a90b07cc125802ca9070a0c5b1548180461852a3fc64b07bf0edc1ef547d876e018c1f0491b9222246aa3dc2bf06c551e60f886590c2951de32c8069043151d61418b66a8e724bc408485d92462172a38d45d116151be448892d101d51b620c83ff1e1551ae2388ba09f6f414c1688fb6a8d31324a33c937117724ac45d54658c2a1e2c3948572a8c719343375461928221e2a2fc3b507910f6e1db83daa8bb24b4448545b8abe15c423054578f16515aa2cc3b50c3a102c1e454578e4a15caa2ac74b0f49514e218857908a103762e083a90f8d036606c801701b91ba61d086e8a8a31e242de87730f89513e3a387410c2911661bb86930f2d07460d481d088a7114c2a58458a89b15dc29285d2908b201c4224edb9db6394472587cd1c9d3b6e76d8ed50fa23b4a76dc7d50fb63b6a3d3c5990f4d512e24787d30d864e42a24c7870f4a1e9c391862f0c29511e0f780450c660b941035445804e00842df80fa8ff7004c3fd87f887e301d41f85443927e23921f8c3bd0a1e196c1f8544183e20c3c10d543f8c5619baa1ec2c706c51f263c487c8a87712ac2b9491d925e20a2486c92d1219200e401891c9f173e347c58572a873238c44654378e461df2429c651286520164028852905b23540958805105950d601680a1835a0282468c91111a10fae1de83eaa8670ef41f6542d8cae197c14c53d5877a50b2456d3d5115950c633d86e2a85f1e2410e86590cba1f22a16c65f07d950ae32e821aa85307c410e53cb8b224f2a453c3810381052e453894111c904ee0a5813b0059051609b81450059509e124829c8383165c0e054258b26136aa11c3bd07e150861de865f07e1507e3568278a83b222440dc9231035506e2cb814109c550664a088a6a82f222c415c9111055241e4918906a82b1c8c3a6486f8b1a1182406c80d10dd504e2c7837f28231e1c3d3540f925e221aa06c65f043523064a088c0a7fb4ff44604809901222b2464c8c1128224c2462c8eb1191201e40388c4a81723244758874a803069ca005409910e24bc46653cd8b364f32a03c169033550062ce94008f871e243e15405910e24bc47c5403835206b407d5401870a070a9ffc869125624da9fec94110c94fee1248298a7f3193c33646778bee1de233ac6750bee19da9fbc6030c121b8a9fac5f70bf21b8a9f9c80b127524564048914a7e324fc49853ef8f0a16c436187b2a7db07cc0fa8362a7d7092413c53e982de0652375c7830dd523b61c588ec907324d441c53e781f2074a9f2c11f03a1219e49a8866a7c70efc1e08572a7c3129427d53df857e4f76124837b06c54f6e1be93d9827e4f129ebc37b04f123b615d83048dd716243ca46e98352059c0e841018dd2180437540ff81fe007c08047f78fee23b42fa53d5922e251a42dc91710b5045e08b802ca7a706a40e94933926a24ca421c94110854f464a4884791d6211a49fc941127d4f3e1bd8274a79b069c06893cb8702070a405c80b107d4f2630485f9070a16749e281c10f5204fc3a941c1834e05040e053c78c1218040d481d102d2059c3be53c5834e070221bc43708bd4f0e341835d0ae5) (ReplayFast.packedGroup 6 0x2e8e27683e092530c3ca064927813615ca490c07128450fb632e94e881c3038488e42f18cf6521a070c24300234a1c0088651077a03841f982f107da4472178c22905e114362869290921f01d4a574905877a01d428783ee85e34a1c0088651077a03841f982f124a120d63288823877a0fb603583ec85e301dc1f640119046447400880e124ee49b41fb819125090046411911d24c2004403482f09047038441192768e7b24bc48246cf8c4a131c39e4011a4ee038400888350d9e4a1240fc92d103d23be491890e906b064441a489b84c618842269502906b20d488e4879804e040a41ac0e110470fec9364011802249da3b0c7e7079316e42ef401180220f22007c00f02a900463b092850022015c030911d030e48723b0c0e10d9f0fdc936401181c21b3c008421b8f223962008c011250e194c0f880e107e653d488e8219043652cc1cf928d243a47149308feb031a07348fc82f503920eb416a8c8c8023038400886cfa4da0fec0c3911c862f194c339411b928221e41a14011a50e194c0f89261076e03841f9921d02364a3c32384f505fa19cc10c94b30c2e18a414a928d25124a2c39086790ec62484494892f110223bc41a85f50022056a08dd2870ca607c493080e107e61b3c3398219043652cc9368629051a0c5c94692890236010c02091f905ea463413b876105aa11341318ce519ce164c234411ba50e18a4944928d0bfa498407083f31fd6023408280ef031a463413b802d23f20bd413181210ec20b542578ce681c3046c070806b223a01dca7840e1823649dc49380e100d249440328067009e471490e864b29dd038694380e102351d9e391877681c30384928822922391d86315876124d90386493804f004601cc0379277243a44748e280e1250a194c087876705ee085c13e88230c864a2c149950c8ecf48748e281c91fd61d9c9478311042e2cfc1d281cc81c3194ca6d818f23f2045403e881501c2220427284f511364a3c0ab831125161df43bd82170bf61b7433749278d9e01a41e448d58c5219ec38586b8905f0b54263812e8ff30bdc0aa41578c8611dc1ef40e1901e24b441788151102226c408892f0ff20edc1f0815707ba17c407080128d9f498411f911c82371b3c88e92870236234e1de865108420fb2443c1f12819138e73a84df89be1564271452b898200f429588cd11a624bc4718887124e0f2c2f4876291230454260815b0a5620d444088d482374a1c367911d023649dc5d1842324da061494286cf223a49dc90e94bb0c9620a627683b700c20f84448892d1196224c4978829031653448fc8115007a130409581d90a4d52ee93b9285243a13b403092870d9e44741db925103e2194c10d818b05ee0c448fc928f022a52eaa5ec03b022a13040d8812a904701741db84ed03920f84a5e8895001e248c41180e497473faca71808d008601040c8926d23f2463494284c103622e8ca878b2aa9c7538c0c2921ca9c7538c928864b00c654448c683b70322062c94291f909da045401c81b107c2224c4978829025613049365511820a4714a77c1c929a1538e1db81f10ca6510410d94b3243a0bdc188928d00c24a3c390864709ea53bca5c411ba4c2046c30b951124da188494494e305e1545e1ef951581d2544ea588894a9c74984329866f29c6022c5cc5511a4c219cc32982f0aa1f165c0df54458cde17e4373488d8c9e19ba08dc11b079349441139260823749dc08d918d24c20f2404583ad1731217e337861504a21b5c14e43c9a4da00ec32981f1043209f41db86750ce61bbc3149289089a0f2444688e310be098c1d682b68237498408d82f1844e494208dd27703e2194c10d82f108464a1408d921d06364a3c275808b02de2f4a08dd27705e2108c942865303e2086410d839f05ee49b402083b7029e0184276950923f2022c4c18bd32a1a025c01694450236144aa86c14f1fd647140e6950b83922d32178c65303e2086410d839f008249847f5808d0ce6041431591c5251a542c90e831502fe47e417882d51b91542e0a781c9039a32c2a84c03d098204541e5815b110a541e496882ea9df2264a778762aa0b221c260892f119a14baa81c6790d31540608a815aa95f19441de841d295d53de30286070059215642a8898a52314242b94761898e4a32367d2870ec253c430b85e50bce07c432982190cde09f437794f7251e08fc9309441243a014c9368621006e4a24385871125164a443d686cf121e01f44918812a9ef194ca7b54ff82de066aa6fc05729b120ce39383628eff1e6c3f547618ec24a1a3b3c64710651d863bf862929be4a3c3b386510cde19cc936870b0e22107401b928b25224a143d6823f04524984928944103e2086c90e82f700a613bc03e8761102a220449447678efe49dc3b3865329e153f649788ef0be953e63638edea9df238c4934767a9be4a3c3238057076e18a433786ef0e161c4494592910f5a08fc114926124a251040f8821b0432487417b827d297213d444c88e31226249c36785f30ecd537e327823f0452498492883111fdb07c410d48039006223248fc92d123d1dfea7894ef29be1dfc947926d250a19441de928903e2086c10c823f05ee0e7c9309441061648742778fec8eff49b401b928529f2494402a822d24c253cc3bf54fb902201f2a7cc65129ef07c4a7b821a9fdb)) (q (ReplayFast.packedGroup 6 0x53242f04e6b9cd654bc6555453801a461c90d92190b9a11c42238e6b1cbe50ae2c68461125f158c2ed4829aa4e003449a892b2856016449784712a6e20a2497d26b24f6462ca959453007652e444488b5125e1282a9bc47109da39a2a5ec05924d6462c8fb924f076a00ec0488115297a07a4496553589da13bc941542ba30e487c910921b243217342388447007652e424d8e13916a2222414d26f2526463ca15803b105252e249ac93500d6248c709926f08164a4a5d2d1c7125646eca9291c309da04345d25533a3860184276863d2a630f8444b88d10b9a14b2192d1bb064a473c2778e78a86b073c2b09434a44f47bc90b82d5244d51aea359186a95352a4931552f8b76073aa96d18b036247da5d3c10d174d51ae0d891eea857463c90f809128552e9e5d3946b2a57173493c552988e611c493f552780d60faaa92c06b1245548e0c8950f08e22f0aa1ac1cd039e0d3c1a88563024250d2a90c5c103a9547e21c80a0aa3b3f9c7f48572aa37072490b5519a8be54462f283deaa1f493c113925eaa1b470c1fa91c0a95752ac92f5455a4f608ac9275269a8aa49ec205926a9c27105420492709257019c0068e1307d624ac0c3818524c646fc92f85cd07fa11c473585e1299249a40ab94f18cea225437794f09257019c1f58e13001a061c0c2817f1256498c8df926524be47cc02e863d08e20f7c449940f11064972a38d47124d953d631e83dea9e322d424f54ef8cae0fbaa74d3c501b5537e8e4840b2381537631e870507be51c6a38849ea9a318a433654b9888e5162a2ac3ff07ea49c2a29c44724d5384e033800d07d6061ca2994b91c26178473794c928a9384e1f594bf1c2611c48e385cd1cee089c27591bd0636473a709d279075a173470954c98e1e19d2a5fc3ad1c1d52e600694b9295611c412091c8a97339a488e831b2956090494984eb253d52ae120927aa95309049495455a38a470c239927ea8a724d4006542f844e494a9f3c0b500594f269fb8776a78716ec9e951cb8b2206fa8e2c47108de472a495c92b24f20ffc949511d8482089c92a49418cb2086249ac93524f20fd4937493588120ff4935492f8e0a49ea496c82b002524ae20a83fd24f5249632f83ee924719441f7491780ca50ca488c1a9238923d60f8942e91e71e349e148f18f1a4f2244dc6f5113523b61db94b888b31e0c22c48eb8f0e5152474c48728a51e663c1879883f7079c0fd41b7834206da1e2c3b507890f1e1da83c6879b0ed41e648e3865623b20e5c1a30395083e0f4820e87c30edc1f048e1874a4f9a3dcc7850f711ed63c287b48f671e143d947958f061e521eec3b707b90f8e1db83e28f2f1e0c3cb47b78f0a1eda441c40f2239212644188489083220c420486391d6218a452c8eb11d1220647588a490c32204430485191022142413c881104d205644088149003238c400489991c62262451c917114521a649588688fff24d43ff4343926a0d0a44fc935113d21ee4a0887a91bf2444492484f9222213a45ac92311692136491884c903324bc40c42bd925a0af23fac92d0fe917d647a85f491bb23cc2fa48db91e217d22aac8e10aa9236646d855491af23742aa487b91ae1552431c8df0aa91ffe46c8554868721ec1a142bd90c60af2009c7ff00251ff63fe80128feb1fd400948019002004aa45c79b0c5e5322a3fc64b00c611c41ef5477834e543aa28c65707d1055e02e8156a81b1644a4853cb8a6252a2192c3bd06494a3e20294dea50f0ef4a55421d83e20872942c1f128ed49de3c5948aa4db018ca3f47a78f0e1e9a930c1a7279504860d581208e5f1e2c397425583e609523e0c7890f811f163c487c48f8f1e243e3421983e2086210bc1f1042d10f61df843c837b069c0de41bf834e06fa0e2c1a7038908260f78208840f07bc103420383de080a102c1ef040908560f882148d071e3434147a58f0e1e923d1c7870f451e863c387a087df0ef41f742cb83ea0b2a25bc3c1096d08060f78200839f06a40e741d5835207520e6c1a903991ea63c387a88dd70de4375431b80e60c6a482c65b1209494603994dca43b0e8ca2840dd8f12037218fc05d00c646f2070c35706a20c7a008c1b116690036070800d0022061493051f982be00b2414c81f1109179e2f386d084f70bdc443400d801a4a1a13bc277069209ea295c123032d0036070928524a203840f8921d1052018493b940d05ee01a432f800d251a4a3c277818b23f250cc008863b07e614ac9364829a4a203840f88829281a0bdc946928f243a13bc008818b23f253449365251a97e4942a71c06b28455386378866690fb15541a1887d11bd536e32d9432a9a30ed430e840f2a1152fe115801084e309c41b1511d807a4472a5dc06b295f195ca1953d580d64f52a43c41f077a140c19253df873e4f7a41fc83f068621f6475887ca8570724073528d80d20fb242bc88110ad20a60089277251a100c943863d01c2061490e882924d94a460d880aea51b0384942d28d2509339e32a8ce6a51b0644943528b912a52c40755289813e03f2930c24124c10c6e0f8831b28554a1e9308241002147160f8821d039946360f883110cba085a1f6c1f107d9370e32d8dc2917324d445c511d876a1874a5f4ba3876e2e8a7f5c07728410f2e1da83ca99cf1eec3bb4ce58c5e5382494c1f11251) (ReplayFast.packedGroup 6 0x5074a2f408f801a486ca95927923ee49ac0e484c1007a4474a94849b24fa11141e38e13011d126e32686290e1619ba047c4a1078e0ad4444884d03c5016e00680af0116016c238808f09360c940c2818b230a485224dc4710846494c92685cd24e5023e02d805d001a11c4057808b07e651fc44a8897296222d4a5688d1011e06440c2818b105a126c90f828301d70724075449b801a11c41f991f5230a126a416c191079e1094057408f815e0c94211808f044e498a047c00d015e0fcc02d808f28fe2254a58805d08e20a0c11380eb2a3617340bf929123e5023e113925c80b702bc006808f00b6108c20f81912955023e1f9924f254a10842e69255249a39ac8f8818b0649016e057808901160fcc00681e900b647040c2818b11221084a959279243647dc93594bd022a130401e83b5105a4a5c29781af087e233406a808f0ff5224690c9455112239da90cc22b2525470619284212a1d149e32583f3030a062c8dd91b909da0f8444b88d10a4e13048e051f5a43247d42768115296950262229458a54b493c20f9252a4df49bc20f926aa52f14bca0483c6a4e701741f9808b252247c40bf927324294a4601e84c10a5e2334465940f28ba54441e5522389820f1a8c3c03d0122111c948449b8b9a126c296849f088a461c37792230c9e4a2e314866ea4e713b45de5229892a2f62913c3a306c548962c787a0a42f186437e94caa3f70d240e151ef8c36199a8e6c6190dfa199a8c4c4732846195c94b4891815e01ac1f9800d011606140c5889123124614910489180b611cca11865b0cae47ec91292a5060213bc448518987e600342e691851cd647ba8c2c1c9223920b6416852e9cef02bc035800d011606140c592190392508c88e865708e649ca735d5051105398632b94229bf71ca46734df189de2f4a6e8c5cd093d371e1d48db78b824f4a656c58d08bd32ae01d94b8920318941e54827904e240254ec345064d24ae2b185de861b193c33940af815e0c340c68191125646e48df83ad153a323c8e4865329660bd48e682d51b6d323e12091be953b46fc11391bc92570c340c8818d2a4e02bc495800d195a323c2388cab0ca62a74a598e6105ea489c6e34cab80ba00342388e6b1956492ca8d92289957072465581cd074237c41978e0e991f486c8fb925f0392543c3298a9d29660bd494082d5191d32b60c8800d295611c465680691bf63984657c1cd07420e9410a4cad83220c92186d527061a470c49591bb238e13b46e880af001a173473b85e11cd253248e24c9b807a5312186cdd12a4e02bc495800d195a2a7464d818b251a0c342389189230a4a640e484f5195d46268c38e689937003464d84711cc252fc90b4c9ba436497c0e483ad193532b649580af2a4e3744006918903160c34238805d195a461492981c9245351fc141928aa30b54dc0064cad88e2487c90a85cd29e251fa186d21b23ee46140e4864f296619cc26f928124d617ec263877d195a0c340e65189a31250bc9315189801a543ca9b8e6ba42e089c90a4dd1aa4e02bc495800d1ba246ec8e49533238d37466e89527015e24ac0068e6b251a46142388e69230e54dc27a9298a30f487c2759228a30b486c93c952b2a6a072473b952f195d39ae0068dfb295654dca544dfba42e09049104dd1aa4e02bc495800d1ba246ec8e491bd238e470c31f806309da54c26e8d527015e24ac00694551ba254dc4144dd1a42a08ac910493585820482414d2930456494a057c0af1256003449a818d0322549c934950d105201640e48dfb1ba201a43298a9d1fda52cc17b8cc108e249ac8fb9281022a00f416a84c702aa04bc48e88309ba324d40c8818d2a4e37ec414950d039249a4020918500fe374473588292a1a072466081cf2a5e15842ab84e10a893746a5986050c0e19343279529064633040e7952f0ac237426fdd25f07ea49726e8ccc1039a0d3c1a2812105d600b405c8e87092237441968dfaa30b5434a918934a23b2d140e681cf2a5e0d142ab8bbf278a205a735c4712a1d35560c8822f237d2e866c281511aa91d9e3278766973f2e1c0a88bce953b01a43298910903b0b140904817971e077459747f582420b141608336864b4474932822b249502be495800d064a063440e80af230a47048dc8447036204345cf8b2b01cf166c0df40af92560c940c6800d103a549c73580af231611c454e40af801a24ac192818d103a549c07383b51cd60164048803b088e2a7423891f72a5a0454057881710361fd444485eb28bd2a7654e8ba11542021403f94351cc307246554a9b898e3982073ce6b00b246248fa926b0122045401c81c9076e11c4073882115361fea735d18724364864a3580910076111c238805d015e205c40d945d111254625d2c5e528bd207640e94df2a4a543240ed5271052016440e83f508e246248fa8091007206c40e480e71042209440c884f015e12440f0481d80b249ac8c5952d0076111c04881c9015e205c40e881f109e039c24581e09053486c1fa9218864b24ac0068935105246148e091bb238e0c948e1806109da39ac8e4800d126a2e92735c03b0c7a52e4a6983e0974f136c2b48460905320a4a92800d126a24ac5d39279243e11c40e48e69195613d40e681cf0b824a641d0877a974f00344149525126a24aca2995372a5607247359529174e))) (q (q (ReplayFast.packedGroup 6 0x8cc95144e3857e0e7c19040138ffa004a02cc5570a29004e009806b00b24a8c02284e3040e224e2fb943289c7004c2718893275925d61bd93ea91270904115931125b60cd444344e391a6004a146c0cb08c502b60b18120802702b49d1936b11264eb42018013020a47ac9c5805d0b9a07da056c4e300b24a8c02291b7015a081c1bd828c815b4e8c9b58893275a100c31e8059254618cc9a193b9015a00eca62888528ba023c0c29246851b138c9f5827911264eb402c92a3008a0a341a8835700d2085410c8335064218140b0948491274dac9d1889321da43bc02c92a312aa4b6c022862d040e004c4ba91eb020a2d5c113931096af46dc271837b0ffa4dac02c92a327460b8c0c29211037a491c28b81b109da30fa4bad38b21da43bc02c92a312aa4b6c31687fd26d64e8c23885cd28e21bbc37d86710c9a4ed24aac04500d21fe2496c62d0409138e3fe936b00b24a8c02293a304020814316863326864ee41fb84bf015a0b8c27147fd8116004a0fbc47129b901663fe924727464d0c10f92db00d208dc9d686531fda0bdc10c827d04664c4401f862703ee004c9c5840900b247ac08291b704ee118c12f84470116343a02cd3a30812072400788851062062c908400f80b2207ca83800e825715842ed40138256004a449c3fd271520c626083ca8257019c87790ed0ffa4a8c022818526220904113812a8ffb08dc10f8233275a4b6c9289310815b4c4401cc2412759004e00991b7008202b49b5806b00724eb4210808c807302b49b5806b007213941158bbc807300e4146c22b25b500e6056936b00d6491c01c91eb00b2004c8db804127460a341f99343076a187444382f72a121ff4908428d815a4f549b540ad80724e8c92391eb17464e2a01cc013236e010492393a300ca02341f9803925b6017c056936b09da192c1f08893281e089c988818b2422087c95194472772326c9a140ad884208ac9d6403980ca004c8db8041011a025c9d181f1112e4ed401c936b077a108432f8887005a4d0c9d6871704320e7c16286f90642062c9088121098212bc5e4403980ca225c9da8013236e010404683f3012e491c9d190ef21da0184276864307c2224c44c940f11fe00e49d687f90ca64d0c95182190c4e00fca2f828d087e035ca47838104e9004e9d1801323d602b403280a3011a01149a192a304ee097c5ab8409271502b600991eb00ca028c056936b08424d0c9d6938b08c61c142238bb30e2e08ac44b92da815b4e8c92383cf09da145c05193432716118c2238bb080730194120822b046e4c4496d92a3112e511c9da93b90df247ba009c0ad002600e406f8083031632bc0e69311075a4b6c1d294828073484406f80a3010632bc0e681b125b60d141d28283037a2c92009c0ad248e4e8c04480830ffa484408a803900251ff687790ed03164c441198241044e4a8c095d3ad0ff24b6a009c08301220164051812b242207240d8895512ae2c8400991cb28ee52b45a58b470a3e52d23fcc6530c5a3fb410c820727be0812095c05903164c440e4895512ae090411387fb275a4b6c41886530ff23fb2056c0df248e4e8c056921103164c441d681c902562d02295c35104f104ae0e7952f0b7e2e2c5ca8523172502b6048924700b2028c08a80390a5606c409592a304ee079c12f895b015a206c3fe412ba48e04549d18045288e02349dc806b09864dac28b812b076e13b44ba892c97a3011410048d380d6234a5ded42125b52e8e0a7851d079e11c42768517177911a609f837d0b364f12231c4630ab611a24a0c03d244524465e98bd50a3e2f2a47ec6af0e2d234614a86592851225e14a89408a4f12d43958120815f18744688caa811f01845d1405b815e023c02d91c70846064464791c880b7023c47e91bb015e022c29391c300b601a41f9800d0a3a17342768bbd179e47142f086591fda0bdc44b91c90e1e2f4415a8b92912f13b4030863d04820f848df8897031652b4a8091b891fb023c057808b0a4e470c02d81870636471c8e784eb17a5237e01d8447119f127445988b1281e5174a8c484f80ba055c1439514904f0afc17548258cba0862369c6670ec6237c47e452f84a2185218ac8f90ccd0c3e0e484f5197909c6a6583de84d7213c412408f815e023c006847101162f0a075c6010d69023e057808f24de3554135800d0e0a187402d806907e609c494692830c76199c47b881f2a0e24340758659250a3fb413e82f7061e486c02c81c9001f003c07240eb801a54a493f82870da603ac90d830f1d561d6c6fe42718cc652aa135c00d00b601a4057841f2312197c20f87050c3a01a41f9824124c624a4946921f04324a6413e863b01d6209c333408f80b637c400680af0b9a149c93d865300d23fb410c839f24d614741f9808b04d60eb492f92510316023a135c08b00d20fcc006826b24362444a85426b9fd23f9c0bf831523ee130401e852f252e233c21f8447088a21348c5927d03ca06bc06c826b04e137c6057805b0cc6149c04594ab251a06149418df1243503ae02c80ea9aab355493d842324f1355620f842125252346a0286668a4f016c034942080b7016c8de80af0a4e471c2118d552391149e006805b0b9a02bc8de88d123860c7c2938227237d39ae32a93c891a3108411591c89123384c655482d8c42024401d82630162) (ReplayFast.packedGroup 6 0x180c2fb8752ab1f10b42138651284556361d081670399562e2df8169039d562623d8809118d561e2df816903a156161d081770399560e33483e5084956062b485630a2955fe29a955e96532ca40ec8b40aafb4c9c8b383fb269955ee1fa840d227155e6206840b22f955de998915308324d02abac5f70c021af438b55618f061f6cab055738cfa10f2ab8c3850f4954662ce9518aa9f1674aa755558b3a5552220c5530882132a707c73109990a7e2438e0e85370a7c1a8829aaadf0504a3b553d86fa54f222cc57925b61162ab6c6ab08bd55ae21894b4aad3129443d5567a8ae12daab2c7e72ac71b74aad5561a96a1e5aaa0c7732a81557e0a084daaabb18b4104555b874e1f1aaacc59127b5555e4a287b4aaab04fcaa7555381925002aa8c58f0b721f942ef554f870a4f129e4ce1527920abc688554d819206faaa5c5b70a72176aaa4c73705b5551e2598120aa8b010c04655438b6e14e428a85590bb54f462da839d0eb64f42921c06f042947a692181c923d15436a868936aa8305bc190553f873a16d43db553d827e06f2a9dc631040947b63ad91ecaa730dd48fb8737108224f4a8d4bbd8c5e2ef435c55378b0a1e5aa9ac729096d4f460a887b927a2072aa99c0a32a5154c63188202859f0b3c0db552d8b1a1d82298c58b0a6154ae22a85510ba554a609181bcaa4b18cc31887a8aa4704049d8551b8d2616143cc5519870a50421a0c58508b10b661c281c084b30d0412c82d8a4e71cdc93955158246132aa88c43108a9543e2dc87c8aa1b22ec266550b8422526a354c6a90d3f1a7c30a5509810a0442a82c3910f694ffe2d893feaa030dcc39b8794a7934f2465854f18702031c0de8133027a01fca4293b8a83b0e0ca0e54df8b1a176aa5fc0c3297d53762d9839d27fd534e36287b6a97f02dc01654bd857e0bbaa5cc441099152d6431893aa95b163c3d254aba3d6113aa54c431089d46162c89184a9071f9c2f0547f8b721f942ee5185a4c24f1402380bb230951be15d927386e649cc3ca546b8a721782a0ec58f2839516632c8216a8ab16449e254358dba0e9c14c942f80de0a729e4d3c917514f561c093d4a7934f2470a8381285d4f269e494351c29514e2578120a88308440798296a86b4f54a17c1d7188150763f49310a80b1fa42f053ff8d861eda9eac591238d4f2673d81db1c294ee606381bd04f209cc09e93b8a77b16cc07181caa77318c410353b58956144a9d6c0c728014e8e06381bca5071624941538b8b6e14e42ee536b886211fa9a1c06f005947162fd91c484ff09fc18153118d5a504296dc93b114a174a952c5bb0dd1252e3c2875b0576252a8f9c3a523e54a8e32d83e8a53322b423c52978b6210c49375291a8ae1d4a941c2bb24ff0dcc39b812905b621b4434880b126e06dc3cc80a30d0a09e293ec6cd0f6d49263ad8ec8a3db1b34071924910f247b2939d3ff05b549be3db88ad08fd498e179835704e931b63498c6ca4bf230444e525d91022522923c8631291488e45d84c89297252c3dc521f8d9a0f449b652198b620f443ad8521094a13da90ac75b0f6948462b084d88a6316dc29851f786de15fc05591f5825206da8f9c0f5278514c629885dca3e323144a451ef8cb6208a8f5c8811275473e3198202a39324e44518454a38f031c0e151c58c121ad28e1c04b040147063168202a37f16440e151bb80ea0faa8dbc62d2303011410250ef884254920ddc047029a069c0dd8572822f01b408b50ed894a21f264dc0970221240608c82ca91a301bc468487980da21e40be415780e252ba019c4c71201004e01981570026225e0378896977b18243a947fd80920812019c03300274b6c009822923011fe6025911c8067326c9d68033002646040ab8bbd0c5a518a393c72705951d960238764801f0724007430b84324f7c7f642e180e65102149c04b0c660ba41034051918613da019c013230247ac0ab865919364eb4387938b277a1ff4988803304321b745de90ef21da055c32c8fed06160864149828f06c64e2c009862d0ff20b84024934308c6080c8db810b0706111c5dc8bb70fa22e32019c7fd26224944923803300264604028801500ee4dac2008235254618b488e820700fa484416682e5102204549dc891d025e131c9a151b984aa0d8a340c68104a9140630485f90ea513fe28084ff0ae5462e22a88a311ad46260ad84e528454616099802c8067004c8c0802f006a00cc9519211223b18b473bc2e3040d37c603a8852995f0afc19049418ca24a1a0abd3b5002646040ab8c9b275a32bc4a091b700922ef26aac62d0ce5250664d93ad005e00540099181045208fc11a92db26224a8c928804b248e4d0c908805300fa2044a07938b0026460461f894126d532f6328841d0ce52506429938b083a111c4a093a2995f32bc951862d07e6004c8c08229062e4b6a657c013046a460264dc01304864602647c65f043130fe3218057006211bc5e4c03907bd055e009918102ae2ef611a92a297630b340fd4ba387e619ca0abc01323021ff4988815704524b6a3fec013047e46020abd3b52716004c8c090ef21da090c9d6862d0ff2081c027807700de0b8c9b591eb242210040198157007351bc03e4013802600e40c89310807300e411392da80731ff401c4b93917623625abc633040d1ff687790ed12aa)) (q (ReplayFast.packedGroup 6 0x3c861d78a8a811f023c79084132b7d3c86786840b1e09023e121808e909f182435e408f811e3c7437c8f051dd63c346558447111222d424e84731dde0444a014703812211dc427408f90be023c386822b1dfa225c7758f050ae2157c786846102161c142238bb2811f3bac782808f1e223cac78687030c3a32aca0788f90cce18dc31d863d1e4e3c242819422811f023c1218f04910708dc77c408f8486090430e8eeb1e0200ec11b822b1df23bf40478883298a3bcc1498f20811f0fb4793863b0a3a159c2b68885281e517447c86670df23c7432c82e11dea145404794231e11572e33d9478ab8700e4476549983fa09ca53dc51b09ea2bd24f0c1ab035a183ca4c49ab935627840eb8a7aa9ef06ac0d694f68b97172c74c4e678f5a399aad4c35d06a606b40d4864d0ca60a64081504b87ea4f22503c6010d7923ce6ee87d11bbd217ead4834b06ba09e42b8855f11e63d54233907310be3c6402295a7140e412cae155c9888e2d62ae1d0972162111c1fa8d0eab5b06a49e44a0791e60d2c1ae82792b5241cc42f8f19008a569c2af857108ce3d5450394af2097021cad68b58940f23ccad4885f1e3201147fb835d06a6087c11b902321b2194c10c8421122e0a7242fc8f306960d7413c95a90036007442f824321b1217e11a8ff70c5a15c41ae8353045208fc811904b0ca6086450386150d06225c42f5421846a3c625d1c091016123ce1a5835d04f256a44798ba304c615c42af94212b57119478684492b5550865d18263034e010ca108fa10362021459154218abe15c4233902b84c650825d1c5710abe3bac02284672b4e40aa479cba311e657141218f510c9a3d44ad4801b003a0d2c1ae827906a608a411a823f1e723cd4ae482190c5a570aae2c1ad0352040c14a82291e7120b61fd882c97472e8cae28449048642b2ae2c5710abe1194131807b06960d7413c95ab82222d625d1c235174550862268d1ca05756ac68e4ba3974601ecad882632b520d2c1ae82790ae2157c2b6804b0c5a119c11f94212b4a1384114900f1f3240ac22684c71a295086114900a974708fc479864d04c656a400d801d06960d7413c8353112e0864a10862d1746570e304885e905b11344165421912e01ec66cc34b06ba09e42b8855f08ca042c006844916b12e8e44b864d003a18b4a3c8a071ede40dc2268ba31059281e1ac856d07da5712479d5a9003600741a5835d04f215c42b383530abe0d642b688f319b20a64ae18235048608fcae48a071ff64374a10904eab930d642b68f351ea23cf4a10c62d0ca60fb4ae74a078abe15c4ad485670ada23cc1ae835319b20a64ae18235048608fc233802f003600741a5827904c6281cae595ab0ace15b4ae48fe3206e4174316892907da508465e8514ab93098c0d48c7b034e2fd437a889b2b92242aae5c1a71fe641bc025844d2b963eb2503ca0720de188444d844d07f6345e484943928bd281e32183b704c619e43298d171fbe40dc31686211136113430a8903140e1c7c3fb4d178ca60d642b6925107da345c31695cf8c2a5716ad2872e9a2f159c1e7856d0a363f8c7dd9003089a13d468b55c3ab8a3bac131834b06ba09e4ad48cd92b861bd42b881a70abe06a42338f05113611344858bf518f65726430827d03ae0adaae2d5a9010a06b40d4835d06a6336407d829cab8715c40d3855f1eb23c74131804308ce41dc7da844d2b953366ae18cd92b8a3be4ad882430432194c7f955c599b2570cad88235046e08643298f1499b3570c66c8f35046e087c7a895c71e7133662af85712b52119c1a5835d04f2570cae495a72b9e3f8c2268cd9050a57147ed55cf846e087cae7844d20de571c80755cf810a2d62ae4cffb046e087cae455cd82063e2aae1d5a906960d7413c8571034e157c02584672b8641dc7ac8fb5089a098cae5c1b117e9572681390dd2b8f194c10c55c38abe15c423395a9008a0d2c1ae82792b863bac1148f390432194c1218f50ab8706b40d482632b86113466c95c5020656e2ae2ccd90ace0d4c10c865d0f9234843668d12ab873c14114900f0432194cae0c24320dd56fe20c9062ab7b140c19055a7ab76569c7aa55bb84be098c7fb55b9ab720a1c1419026ab7315c42b3855f0ada3dac1428f8aab6f06b40d48102ab6706ac0d695b2ab6b3ce410f822b1e6a24b47a855a9ab520d2c1ae8279035606b4ada826104c656cc79a55b5ab520d2c1ae82790ae2157c23395ab141156ce10281ef0bfa00b2504c1ab035a2824506802cab6356c410f82351df956c67ed82291df156bead7823704563f6aad7cff3043e407aad4c34b06ba09e4ad481ab035a408cad7802d03de56c2ad7c34b06ba09e4ad490232b5e56c610f8ff6ab5f17f410255a98ae206ac2af81ad03e200b42fe84672b523d54ad782051fed56be839825f141a56b622390b0ab53157c2b884672b52157c2b8846704c22834ad5d5ab1e8211147a455a98bfa56a41318a0d2b5711342249062ab53081479a55a784c23cd2475c59506fe23aaad2c2e504051a7634e86a70c29568e31784d8ab431e34acfc67f0ae55676a0080472a9d560e0b98179005910de3558599095614ccac184d9086e513aacdc4ab0a66136aaccc24f0539565e1df845eab2b15e4a8847498d4a1a6c30a47438e861d2430a5593874216fc0bd81d0ab23) (q (ReplayFast.packedGroup 6 0x15c42b3855f0ada214caec819f843e5472058c0a5033d00e6052819f06a60d7417882970ae202c41a580a504e600e4017855f078e11841d78447098a0c7c12f8d0f010e572218fcfdb063e3da4325847101220a0ca8b44c5835606b40168a091556097c2388f68878f0fd41d7cfe31ee6403c12f84710506336a178c039005e0bc41d783c707fe12f61fa906e878f56b40459402875f217c1a5835d014a09cca2d88d485e30d741a995d4833f3ce410f8f348163067c1a5835d014a09cc42f85710abe11841a995b701620a6215ec25f1fc5067e1a5835d014a09cc42f85710abe118401c8353052e067c15e95b901632354ad740a5807200bc42f857106ba06ac1a9855f035a07bc022846129ee00b405280b1052e067c15e95b929ca1bbc38582f1203e3dac80783ff08e2017446f42f1850608ac7c142bd945228b422384711ee5067e79c8f2f02ab11c41418a2c816300e40d681ab0ae2157c23081ef005e011401680a510be06a40588f4107ea500c059c08b279102c60d681ab03de011401694f70c6202c48078045034e157c2b680b3288e41f410382e31f4213840d889a50456130c8379069084619ca059c227206d02c622383f512da022c54c40a5877a069c0d48f4520ba111c047c99d13a6075c536405583de01140164039a02e3d2401781ab034e157c2b681ad0456087c11390ad001a40fc0f780450ff2511c01690631f4e42fc27084c703622692017c35d06a606b40d4802f0072422c02a90b7011e0a6480b8103050a042c7be847716cd023e01c8f0d005e422cae9808f014a015c11f903f24a20fb48318fc7218e0fecae1405580723c3442f808f005e0294314870b0452574480b40398162574c01c808f005e029442f80b302aa111c7a280550125055682e846f08e241dc7b9867b0e16193437382950452403a049c0931e8902ce058802f01663d142008039087e217c04780a50c520d2c2af81550c6e190c32586471eb23ce47af867b0e1657140f882f10d6a042c4b8944882ab015c5e440b3811e00bc0528039088e02cc058905d0802217c0aa870b075d055642f808f005e02943148bc1021656a433740b390be1bec24d9076816300e477584471e0900e642f808f005e029401c8eeb1e0a126c059400987ea00ec24e88df1166002440c80b081673c241fa803b035a06a478e86fb08de190c381827b1dde22cc4588103281e243413e85e728bd00e601780390802103482e403990be023c01780a50c5200e47a2805704523ce4ae895d31e821bbc38588cf012711bc7ac405588e257147974039846a00c4047802f014a15c42b3855f0ada0154a8e8057047e00e40aa405580aa217c047802f014a18a4059905d1dca00c40cf8229047e404c81d865304323fb492887f92ba209f417b8fc51f4a1bbc04940b38062015c01c80b2836b41dc0da8f7281670154047802f014a217c11f80b2836b225c80740b380ae00c40da82bd01660f1c93683df174a403a1e3c46f08e2126c2b8835d0ace0d4c2af856d035a06a414c95cc8167015c0188629033e194c10c8fed24a2574413e82f70dde1c2c1d788df08de02cc7e98ee901250ebe61f9076857b015ca7941b580ae00c481b8229201606d4a7d427b8df611bc24e41b5a81e2064a2f8ba30bca3dbc1ef889708de413a02ac03110be023c01780a50c5215c42af825704be0154408880f1026503ca2e88b5047e055423088d52b66012c0da86fb093a11bc81d905d1f4a569401990a0836b41dc059904f0066569487841558ae2159c2af856d2a3a3f7c02b95b124a20fb47dd88ed20050156047802f014a055402b805500a6404c7e2925102b708fc81d4155806201f2059cffb209e1fe47da40a58ae206ac0d3855f035a3d4478a90ad212600c420083b700ae02cc0aa825f1fe607bc230842920de30f454b8a99014a00b40258fad29f6503c3fd8125078d05567a88f15215a424c0598057080200c42b881ab034e157c0d682351fe607bc230842920de30f46878a99005a012c0fe8fad1b8a04a403e9473078d02ce223906e812b08d47f9402f811e0ebc8568f15035a06ac1de8d7903e200b4017865f20de103411a8ff300963eb404a8fcd04f6014c08a807d101e541c8c440959252411a049c053022a01f4408880f1026503c40c950710ba517c1e380b10166056c0aa82b70bd217ac26284bd0252025404981b50b5e0e3c15e887c875f217c24d885f0c5235e42b3856d075e24a465e83ed0a2a563c49143af90be214c20e83af2bb61c4479e85710abe118411f855f0ace176481f903720ae410c22385ca9e7b08fc79e55db9af2197c945885eabaf08fc82743af8ae2157c230885f1dd63c3478e8f050df6111c74e8f010e223cac1d78e209f330c3428a4d799f323bf47868eeb2bae217c314857106ba0d4c2af856d044e56c478087f9197a11847828ef309b63c4422384c109360a6478e82851af13e6642f95d70c5215c42af856d045208fcad88f39202e402c3fc8cbd08c2403c26d8f992036111c2608111175d576680b900f1fb6111c12f8d0eabaf023c78a8229203d411e11f9046abab0a64adb55d3806200dc7a055d18ca619ba5cbcd0517e6076463c4b6d96da57445aa82a7172d574615282ad16b92db65a88b6d05662d8aae7c235047e3f7aadfc64d0dc553164dc81d913e5) (ReplayFast.packedGroup 6 0x397a54bc8111e3215c42af80a308ca06ac0d381ad20e6111c5558a9690bf204478c80a300d2217a54bcaaf188600b402181b11f61204606f85710abe028c232835d0696069c03d88d5005e09e408580771022425a46ac229204521f62a1853907d11796042808b29ee50ca059ca97021a00bc00a85cb06960d7413c8a970ae2157c232835301661794034806b052e56d443e88d51f0e11241318b5891ab11c484b901308920a0c5b2481188e223522f2c3af005e00541a5835d04f220442f2892d2b4d02ce2e5834b06ba09e48588f4904c602ca54bc5cb06ba0d2c017827900ca01bc54b4b23844a3fda565c06510bd2a6600a8102952f00bc00a95b5075e00bc00a8a972b7624b44084a97875e17944084a7f9c26517a538c1d9193928465ea882d97be1f5c5cc45cb8b9620b45084a6f8b120de43cb480f8452203a514c22920652866114902694230d741a9802f00de0a6403281a901ff044407f4a0988e611c484d49d593aa29bc0ed8aca92db01dc647490d87da145246acb2f16b602ac5d648918ae2159c2af856d1efa3e2c2378f788b9720b42b3835d034e0d4c0d4802f053a172c034918d02161f2443e889116c62c940eb8b3a912315c42b3855f0ada06a41548b41173a038c3668f8a90fb2d9c1548b8e8b970d744168353053a21f41d7810b045256e47b590270b96405a43ec02f0ace157c03f8191014921765a58b6b177e2e1c5e78bd7173e47b2052c5db014920b6416810d10b907de1ff81f690bb1c342b3855f0bbe02960d481a7014a217459081db166521760ee81d7169502960d481a7014920b6385802f00de01941d788198452090c80f4811805e08a4121901f1ea2436403780772b823e0c41690928bcb0ebc0178015046a17944968f351fee01bc66c480fa02611bc80b45eb847e402a1d7c34b06ba0ebc13c8eeb1e32098c2b8855f2b550ebe1d785eb1e3a1bec78645eb8936203a1d7c80f005e0ebc777807100de01b43148efd1e1200541ae856706a656c4102849b1e3a0a6414285eb0c9e0c3433783f30e221ab47868f2b0f8e11bc6c794710f9e3632407c02f075e3bbc0378efd04563c522f5cef51dfa3c242b3835306b215b479383270a3613d41808d568bcf075c59a45e5925a56c22e5c47316cd0ebe01783af1e1201d477a80771dfa0a0c1a980df06ba0a5c2e543af805e0ebc0398ef501be06a4786810b08e207245a245cb81be06a408381c916750ebe1d78f11079e037c017835d06a63bf414b807905063bac0d38107164a06c40c18ef2875f037c775802f002a0d740d38353020e0ebc0398efd052e0a0c59295b10456089c0d88f151e02447477943af8a3a0f3c2b3856d03523bd428981c909da2d2215ec4771b0906d60d381a912a625640eb89648167069c0d48b551672075c59140a596522e52049d3c90073024c01c83f9081e423a049d05d20de100c83440398072424a043c5fd0bfe00b201cc3f7219900be42f8093010e00bc24d90ac805f00bc01c81f1010e418c049865910be06ac2b3855f0ada06b40528631008a081c01683bd2116090481f83ed05c2511c17190c71f8e146c85f8fa709c213d42638eba814b02cc043c087057a0294058c3ff08164172052c2bd010e00e40498659043209f405286c1041602c482e81b50c7a017404884712a2d02c60d681ab007207c4058802d0126225c05285710abe1184223810d12d902c615e80870e0a217c01c802f0126126c44b80a5008a02c42238cab111222d424e82371ed211c47f342bd810e217c01c802f03e2024c24d8897014a06ac0d683bd005a011402180b11956222440d82371ed2461c7ca40b1808a172a043c85f007215c42af802f03e21184049849b112e02941ae81ab069606b48378447010e0ef4016804504e63fcc12f8d1c810f3e0c83781ab035a424c1fa8471155e397c5d6808700590296049885f014a126c7a840a58072024c44b8f2f005e07c40d581ad014a011401683bd1e8a11c40868970814b08dc79a4093816200bc01c81f1035606b404990ad014a0ef40168045016708dc00640a58162024c85690b7005e418c7a481ad0352422c1fc87031efa02cc07d4093805e00e40f881ab034e06b40d480a5008a00b41de82bd075e111c04984c4875f0ef40d381a9075e13164d089d9078f075c53842bd8ae2157c23081a70352023a052c02f007202c405285710abe07c4230885f06ba0d2c13982bd098a197c1e385cb2b92021ca1944c58ae2157c23084c51a26172c22383c68b9741bc11b8fe2898b024c1d784472b92021c68783f50816424a1d7d05d08de41da15ec1ab035a00b450485fd0c161af435c8a110e36121c3f48a18814b095c13d80a5075d09ee02295b2814b0af4052840b1ea2097c7f940a58ace15b413d80a50cbe0f1c12f8ff304823f7c49483ed284650cc20f851484f70af413d83c79e6a08dc7a8427b84be111c7f98ffb112209ea1d7cf4904be003215ec2bd1e810c7e045867281630d741a980390ca600bc10c829d035a06a407d808b01610026223800885e3076453f419f8e2219ba058c0390ca6217c3148672814b15c42b3855f0ada3d1412f951c807300e405280b107e656bc2b885670abe15b4429819e816302c41ae803906960294139802f0ae2159c2af856d08c256bc1788421033f067c80942f1ab5e))))) (q (q (q (ReplayFast.packedGroup 6 0xbc07f881900de01cc1ae856706a615b412190931f9a3e0c04a803104f60a7486e851b21c60a1c4084095a12611c485640918486025201cc07900720ebc78a8093110500c633d807906b215b440c865901fe0b84121823521263e0c7e68ff3076e015c3188093005e3d44012801500620244a3c820705c60b947d6872f022a463413e80e9104252c43fd88950be2055483740ff8486411a03cc49b036a024c01c83af00f2575c01c81b501260ebc03c802f083a01dc0ad806f042e11dc07f4217847e3dba07fc1b5012600bc01c83af00f21074037810b178501e603c8629036a024c2e5888c80f3085c0da8093005e00544968629040e009401c83af03de0d642b68079047e08a482a902f05ca194c39780fe842f00e40da8093075e00bc039807500da126c50c82a1042e08a480942a184523daa10bc02f00da0d4c039835d052e11dcadc810716cd03fe31482a080f306d4049802f00720d741a981a9042e1944329864d00f20a6407f4217836a024c0178015125a18a4103802503de0d642b68217057a0c3a20ec2290bd50c3e1a983590642159c2b68515036a024c017862900720ebc1ae855f035219bc24d86730e221f1c2ec842700ee01c40878299145220b442e4217836a024c0178015125a18a4103802500720ebc2b3835306b20c3c19082170cde126c33987110f8e286420e8a290f5a203c75c421786ba0d4c037821709360a72187c1ef0c520d642b682bd85ca1cbc150c69f0cdd024e0248092836b18a401c856706a615b4ad88653057a3be41198f0124a2067c77a8f2b09363c7413d87c71e1a3c9c3d681b5197a3c2428d82a0836b3c9c77a85670ada14540da8f10857b00e4ad882352b9e194c0cf900724a23eec314856706a615b424d827b1ff61f1c80187ad057a32f428a81b51fdd0af6801800d1ff63eec2b885670abe15b428d951d054313d42378eac833f18a40cf427b86ba0d4c8c6942f07d906d627787ad1d9d029640186ce810f12f4856405582de065a01cc03906ba0d4c0d482a1010e0194034829700fe01547e08f6f201607241418b3a80ab021c03f803906b20d4c1508069063a019402a80a5035207245a0832f167d02961138f6a812718c41378204810f00bc020808729ee09ec0d585670abe06b40d481b5005a07c4ad780a5011a19c418787110e16177c42989d5012622445048477216d029621180a4836b069c0d483bd036a022c9e48093057a0f4426243c793b2075c4d042bd834e157c15e83c72a960bc617881d703b626b2178c2f113310f1e4d481d714f10af62af81a9057a552c4ef40938072024c81d42a1835606b4033802f008209ec1e395af03e200b41de8187084a0a821e3c067005e010404394f7030e029433942bd834e06a4059c9cd131e07744f240a58ace157c04580a4812715c42b3855f0ada00bc119827b2a3901561138fbe8073159c2b681a90322061401c805507da145405982bd124a024a15ec1f1035606b40458089036a00b2059c35d06a606a43148653043219bc24d86730166022ca44829c80ab06140c885670ada0af402a862908423e64877405580720af41de80552b5d0af601c82bd28060c3e082802e857b00e418782bd01160224a7b8629034e06b442f802e857b18a40c285670ada0644289835d06a60d640d4830d064e235404294f729a21c2c14b82bd1596404c80d83c7201d235646a808c861f06442128191054306a404940398352020c9e48191030a020c032806900d600e42b3856d0a260d741a98359035218a424d830d05420c9c15e8acb205e3dac809902708ee0c3a565cacb1ef2429484d908f05120c042778d5695970d4c2b387c90ae2157c2b681a9159643d47c5830109ea072464a4acb83522b2c7c08f9109da0c046ab8df90d9a380a565c28908ee2e8464442bd8ace0d741a982a10ada144c7e58f651f7e3f147e98fd709d60a2415e4a97898e360a13dc26f04f512f625e909291ab01040174087835606b4043485f8cde523435780d2902313d46c245e58caa1b9a1e3c3f72791020604090b082ab0fec1ef408181023fdc2f28f550ae2157c22f942106ba0d2c0d381ad008209d406d40818bca3d542b8855f00920f1c811845f291a02040828a96810317947aa81ad009206ac04081ef005a0ef484b83c720460d741a98f87052e0552040c08115963f42040c8d5212e20441e3902306ba0d4c0a7885f1f0e11c414b808128e9217e032885e95970f1c8118067152d02061ae835301be11c41418079052e02046b848d580d6217e78c83c711a920464088f190802106420b909721b243443168cbc9023217c035881095570644177485f8bca3d5402481ef035606b401683bd102341cc1fa9096878f0f1c03780690bca3d542b880490abe117c087948c878f20440d681ab03de17947aa8049005a0ef40d490971f0e11c44ec81a7078e2682408c5e51eaa06b402481a7035607bc01683bd212e06a444b90e908de13122f2c0a30bca3e1c42f8811152f08a478c49698a8210aa42fd02300de00ba408c5e51f0e028c5654055835606b402a45e58ae2157c0518465035606b44088f1910be408c54b847308e243a484b83bd0cae01aca1990730842111c86c8aab005a17944b44aab808a2c8a54bc8111e3215c42af80a308ca2a5c035909720e6111c1fa8bad0102) (ReplayFast.packedGroup 6 0x2f5e5eb8e9b1a821a447694bd79a7a1a345eb4d3d9d2e34f219ec3830679424e1c18362a11f061c0e8508b8c621ad27c0c3a90f1206a49f694110d463e0283ec773298141de1cf93faa0e712d43974eaf896a04823dcd5870ef50576013801901a905662d687b88017057400581588d033abc3408da69d5f3abc6d0906f8d86361a757c6c51d5d41a602080d4a0c70b14190505d8e461de278ac3a31e293b5632886148d033acc76a417b874205ea148c2910d01415e06e84c5278e179279ec3970eb65254367449bab1a059c79e849aa0ab18c481d504f84220a5a823c24927d609d4821c049207f18b4103503b808a081a81bc62d04ed40ce0949548a05f194c5d050278b1204a493950238bee1d3a80fc39727fd36ce315874e865b0cb46d983311bd10cb6196832f1b7d406e13c8275202f01245ab4ed98092011c175473f8fc63bba39dce051db21d6c76345e98e7e17a439d501387224ffa4f2c6df13c9403e49f950481af007c00a80d6a0171dec98a500780560074069500386fe1d2c2ca87a89ff7216402282ea9fef114c8f583409d2f1a4c74b4ff3849e02f4a8f4fef8c5a18ac17a4fe78c1218043be45338a6612aca124fe383e607c414c485985d63efc102426790b2099a3dcc75b0f713f7e25585330b2613620bbc6290cde180435b417182ee05c40164fdb9fae01cc14b4b6b8f162daa7ebc29d052e3f4e32c8fec943328647264fd18b2650ea7e6c3a91a253f2e00a80fc8d0302743404fc79f8e3b5a3d3c59d034e54647c0867b01b91a862cc87a70d423e027e3ced90fa239327e0c7230cee1d323fecfbf0ffa0baa7dfc2eb0c660bba7ddc5990d561ea27dac5ab283223047d8c47f0aa613ea7d0cfa11c993eb63be8a0882f716fc0bd81d49e7b3cf41904fa7a252445411d91329f4b15ac2ae84da9f433c4476c4f998b824f8a7a2c64d1e890b9e2ce954f05ce1ea27cac6690e2d3e462d8926e9f17241c47d4f8780ca01a414b4f8382d6542a7c0c787098a03742e086551e113d661bd82dd1eb13df6302860b0dc53de62b180bb01413dce11f824304524aba7b7c22722553dae8be8237224d3da61fc91549ecb0afc18e4f5f8d9a4f027acc26906c53d560e8806d27a53d461bd8149019a06f27a6c931127e1b3a7a4cf0304823c5a7a2c64f0f913d061ab82729e7b197403782189e73193c3bc4f35896e15ca797c64f0efa17ec3374eaf8d9a3aba759c6c71d6533662e08cd89e570a7414b86591e4f01a47f64bc9874e2f2278ec58508921e5a50cca191dad3c661b687949e2b1dcc3e44f118faa3b420cbc169032d3c3619a805497931b8436f8bc89e134f8ca244f058d561e9a780c6c10eae282277ec5b124f904c6032806d032904b60c481d0800b04c4002812c9df310c41e8830e9deb051c1608e129de707d45e74eef8dba037216fc37b074a54f49ec80bb019a155c2ae82df1b8a00b2775c44d25c13ba60b291f89dcb01940464db78752037c6db4e1382be514a701c407260137e629a84ab294537160d582c127b9370e29d819a991303e46444d85a7e61baa6bcc32f1c0935c60fe948e9aaf1c840524d13a7a6025c59c4d0f8b821ba266dc59f0ae533661b193d3013a2ce265ec74d05dd325e09c8149005932562c9845e991f10e459c452f86ae0d241ae852e991303dc0164c43826a00b261fc2c30e5d02960528032987b0bb4177804b04092f5e3478d18979f0b040164bc986f64f749f682c30c291dc62c989cd09b11dae3b8876a973f4f145cf81c28a5f4fb4297836297830e3c1c58c96977f01244964ba580de0fb25d0c06f1fd92e7e02380d6970f070c9e28047292d2dae161836296930ef42124b3f8bf617dc3be48f580e623d259cc1d127a601b407e4b258e521852591c42d29c61092565c0690429095604e825494f307f413b4a298a82137a50cc7db1da128262e083a90f91279637086148ed71dac30a49df8a82557a4eac6c101b909361268682939b15a422f49ad8d1a54da4d4c205008a10b24d0c73329f924961be93c48daf1b5c36d861491bf17c4a78454b87ea237a220c54b088109661b782588aab0e6ca69427b8b461552058c63904f5021e058808691db0e8caa048e1895655fa46ac4872b2920c601e88308ecb16d43b246cf872e1b3a448c5812a0100ce01e8032911b0ddca8d48838702471a42fc58f28fd21761de8dc290430184476481988ee1bd432182870cf21b4216fc1a911c109be318826e857b0b7c15e48118b3a55c2407c0771249200e2dd853f0bb91fee0e1959d01ad1d961ce87b48d9f16b490a469f8b720e8c3e24671870246122f8c0c72a7917ae064956e8b973d3c7a685728ae30df40e045558a3e4f82262c5c107521f1225ec4310afe155224dc16707420c7220ed3d327910ebe14c829d012e4d0a1a9c59b03850cf635987a686770e9c36e87c286130ea4a90426f809209bc104430786120cf4183421d843a074219cc33b0672235a187c5ab094a562427c41b9808e06e4a768764857b046439342a18c6209b4102427b8c32538210bd103043e440203cc1ab035a01e20dac62f298d056e036810282ab075c70e40b18162422c1fc906281ff0094a4040958ace0d4c3f287c681231c44a45407983de01240164039810200c603c803910320244049802f00ee01e401c80910126)) (q (ReplayFast.packedGroup 6 0xa2476a824320e13bde1149020955719e4378869886c33c1c144c3610512102c5554e9b84563bfa555c1ef11272684115901890af0634555428986c2103c20983f30c6618c42fb861d076a4a1c449804f00ea01dc0358ef71dfe3c4c78d8f231de218fcae68f1f0cf20a242fa95d11e5117d60f48721060217d442b820e86c33b541f995cf1e2e01ac4498ed52b9e3c5c1de878d0ade1e2c1b0856506aa15741ad81ef13423a6c30a90e50cae42bc20490cf030e06447e7832120920bf4ad94ed583de18b476a5501910e56f440749a18f1a1e2c1de95008d2b1cf44d086948d131a2400394fcaba710c42d58b92aba31e2c3c4865b0a061ddaa73c61d0826539a874c78b0f0e0b9487455cf881a42baae6c78d06be0d543c4865702ae0a5c37655c985aa370276ac78d0f160ef476a55c58f161e1c3a655c3889a517a79cc78b0f123ce2addd5bb20da102c85555c189ae1d32addc40f082a41925cac53f16652d2e2f38b9896672c845a58b9503ae2ccaadcc505237556deadb83ff08164182adbd08d07f24192adac6330e9956ce810835f06aa0a6486f828520920eb46a855b185f637b2a30c5db28c156be2fb8776ab5b187c25f8445078956ae84a907107f63c5a30dc61d0c36420253fc4450c4229fc250518f84c2463a122c06904892f6e3eb9504976756ac5ed8693176556ae348868f176d00061fa84450c420f7c000945e97931e245e455a983a24f2280bc2e5202d484e16882d32425569e0648462a8fb192ca3e4d17889a00ec68b889aab4b003498291ff85ae47faacad1f30dcd34be69786931d1956260658276aaff0e942e08dc703a2057c64455718d561f8c3d0556183f20032a86c65107d1447644887372a19072e1ce81ca8f4f0e143d349df8b2e277a788c7d71e2107de02e81f6872b0e5488e4e13826e384a77ec39b1df9200e2c58802a0e70b24839435d86ba00e4342834b04f149fe01a800c9fc7160493f43af9fc60ebaaafc36d2ac1252e1cb894aa7730e049dc48cf87ea233aaa4c3971aa1550611b821f258d542e282950aa2e7451c2059172aa6f0ddc3ca552185de26561a28320931b26344ca4fa783fa3e9aa8fc01f002a036a056c135015954760ee8ca89edf3dbc9548229226d3dbe11f8f6eaa370d045aa551787560d8aa85c07507dd034e00f801501a5540632f8614a9f70c6c288425384a61a0aa66d4c7228e53348b954f786fe1ea2a78c21f046a44baa68c1ef29a135c61bd82751ae209e2a76c59d0f51538e90681b1235953862099324a0071ab48014f499e9208fc1219048992f325c9e254d38782183c30287790a35531ea63933307f64d62a68c1f304e953361fc9156a98f101c2099318a96315e42bb8e18a92b18c435e40ad896602b2657d243104a32baa14c5790aee2eba8d7c26104be46ba037c06f28511fee2ce9401012e1feaa46c62b0c5a0bb2a1dd43b175152063ad8e44a8ff1b3c6f254758afa15e42bb8c44a8e7331428f8cc6956715e42bb8ab2a8e33b3c28f8ec4a8cb0dfc3a187a89ee73dcca32822b048244a2a32cf732266089c89e51318b32117a79ac2c11e69213e2fd884e9e6b0d6c1618f34a23f5194898821f223d519611a822924a5516e2cd845ea87712445da54379fce2cfc35e542f818a00b2a10c631230102b616080ac940f17dc503540383b24fc60ed8c36a7c332a40ee8beca4ef15ec2be8579189d49961a792769717136c17484d896572e2c0ee8b2aa4c728241d4890503a127261bd82ee8e8b1d1426e4995939207644ca498d83b607744c64eaf82c23aba775ceeb2605310e0238c4297cf036c0884a7197ce29c46164be783b607745f3522786f6498a197c32f1951321e63b8c869f4f050c026436986d60da41b68c029dcb01ac122c045011908f60228ee484731e2415f9226846308e41228231044a08f47d34245847209141178fa68463445c118924a847349949f0822104723e9a9f0d2af044644f2932d26524aa08b489051eda3da39129ecc2c1026a04829a1c1690a76144a98ac62d06192ca6036806f1ec92c8659481dd03b62c8293ecb65054a2d62939c49108b1461e8e39186979f4fb45e78362a4df01ac08749118b8a24428c3d18716c5485630185f70e992d0659d82a916810d4e0648352990f321c1518c78a3f338ec2928e14865f0cbc64c49c593a627141a089f6a3eb15ec2bc85771d2147b628f8e3aa3d715640904c7785520abc63b4fbf85de1c8c65ecfbf1979471e15482af16a146362d184f6a313183c302877ca30f0a8c5aa51858b2e220a893c021002a053288ec5af02a2072a881c60f0bfa1d4a165c3a9059544062aa93f1135943d615d8e96a1e307043a950e98c661d3a871c74f0bee50da470c59711c14376104863108bd436608e8362a1a30ea40d38789070a4fb43d350cd819a0c6609e81bc823b0c6408e4fcb802e3f2a863c5bd0f8d2c969f18b250ae51a868e795310f410b2e0d4878927da1a8208ec11d0e560b2a85fc371217d425eaa78133212e563285fc58323e92b2e10a8acb00e6064a84dc59b027a426a85bc1511e7942c60b68065033542b61988e4c82b30e5c0ac50a58146500216dc36705b542860258272a137033c0df5097ab3a3222769c36d0f2d3a6e32d9464991f158c6474e97848e0dbc1a1479986e61e6269ec6032999) (q (ReplayFast.packedGroup 6 0x2b72057c00900c2000422388190c7a111400186ef0512208423882708007215c1ee90db1032000a000c00910ae0f3c144800107ba02bc86d8003112e1c048108e63044e10942148191209102be42b800107ba00241e7828906be0d343c480031032028c13c80af008a4fd410240af9eca10a437e8e6280071e341af83550f121b8c0808659052d0006004806105121bbc057800101263d4c25088191e61000605786ef001201841e7828907b6436c7a980011f0a225c8108229044e3c5c82481052b7608f2000c62100ba11c424e88cf116622c4001873d281e517440f800101d217b4151869887b7002405786ef00c20a2431e861d10320f6c410c63d05123e2402b8659048609047788f71251a0b847c98f67242e208240cc3cf112e152c024822b0486090477f900d00ca0414ade454b84563cea250c61d0c7a0f6ea6594f4815f0f6c03086ef10ae0a24051835f069a09e405790db04c634721edc0610dde0f6c01d8009051218c438680af21ce12847c28897204112860308857051215743c387890ad608a41138f172092511c583946d21c213847d7945f098e22247498e91116a1f3c25043db80ba11c42a540579f0a08ac7b6400980c2215c144878d0f0e07bc00483db0dde015c87580930c621af47ad84471032437c057c63d015d20663c58abd0d5219a47324057801201841448621088a206478f8057006e53cca2f481980c2111434283db0012215c38b80450dde0a243c6835f0f160d340f7862d236e40fc24f84711f1a09e424cc0450aba0f7e08293db291d0f6e004806110ae0f7487584450e023a72004c85700c20f3c1ed846f00120a241ef83dd21b61bdc7368429084a09040c8904c87bb1e343c3908a8013215c03083cf07b611bc144878d0f1615743c3856b03de1bbc1ee80930c621af412b871b001212643548aa1155e10a422382411e7e2c1ca2384e11f463d742638ac689330184237809310ae1e343c386310d7a095c00482890c0a12642238241048608ac79f8eed1e762c1ca2380450cba3e8c7ae82071ec2186e1668d5689330184237809310ae1e343c386310d7a095c004861d0512397c30d945f281e1262004c0091ea5186e3188093007a00ec7999501160e090479f449988de0a243c38789116612642e287ec87bb215c030871707b711bc3c6878b03de18b430d862d08de1e343c3865307b61ad41ef835f06aa0a641ee43df888a1bcc74243dda04a1bec1428d8887b70a243348e6e80c3215c144878d0f161e1c3c481ef20ca0f6c838862d00c241d435a870b0e2241e4844846f15aa18543278669210a1eb4738406187b641c4832878d0f12018437786f32b7e41e2030d065112a41e4237889520f2190c1ee83db20e218b4832885705121e343c581ef093e206422489131e86226404b926d07be4044027805700c2194c5d08f071f8604140b380fa912b0f7434283db20e218b43c6835f0f160d340f7864d0c2a0074102827907b641c431681ef0f161e343268615003a081c10288972022215c1af855d04523c1c08293db1ae120661ed90710c5a07bc40c86370c9a194c83c90110cf253aa40cc78d0f16186e56a8614893f3a1472f8aaf0cd218521eec3db20e218b4832828903de3ddc23883dd093e22521eec05d0f161e241ef83dd0c6e191c27287772109127e238878d0f161e1c3c488b511de127c40c90790c9a1b8c30a870f15b22b743e7908887b74194144863d07b63ddca7a889911fe0a2412082430e0a40e478394470c36199a1edd5b30c7a41941448241048608ac38290391e0e4044032944707da186c842866711ee51741ed882109d63f0c0c3906cab7b0234addc191084956ce832846f08e241e47bb8897123153d602e847129e9434e38682788b97434c04985caaa031e343c5878703de024c3188f530c2a19a435a54e78f1a1e2c3c381ef0c5a185432786690d6a004aa36c61d0c4a43827d9c03b2b853e8e22284471f66024c7994f6584863c6a48cc22b202111d623a887a8e731e2c3c4865d06221de2344c61d0e42199c47c940f1232539c1e583c50e721a2478d4e778aca0d54ad44cafa99620825cac8f9016109c67c4907500ba18741384b07809639da1b0c8f9160e53f2144c36105122d065a0840107f641925a0cf0f07ea3c1a144c36105123c2c830840d2119215e2b7855d08c2024c22f47fda8da3c3c203908c86c30a240228361207e1ff4adb90948ffb0d84022903f051256dc3fe436186c201fc14495b72a020d541b0806500d2159403381d50f160d342ae878706b6215c0c8818d0c5a0bbc9ed8b950e99215e1aa835f052e15940ea8f851f9e07245a04361808a0a241b085fd0c0a081c1f9834d06b65404adb8857296642543fed07107ea42ba1b0c3f3008a02341b0802705120d341ad81ef2a0206340c88caf297e1ff41004caf808a0fcc144856f06be02341b09501032206340c38355014203bc8728caf1eca56cc7d183f5202a089c81e4fa3869a15749e28f4320223e8c81c8fc303620eb417c8c22ab674104113901886c301141ad856b03de00b41b082892a035404ad9909107ea42aaad9c40907ee4232a80d06120ca0ff483650e586be0d3410082070c6209e21b0c187031a0482144c3f3051243941b095b306aa0d6cadd81870322540481c822f202156ce76a9070a1cb) (ReplayFast.packedGroup 6 0x503c65581e90ade15942ae856b0b9507a6144863900121bdc30e866711f2503c65588fb116a01ac02283bd10ae07bc0f480930c6226842a541e9869a15747ab82931f1211cc6e840b1851215941aa841f030e56a2019c007077a002442b82890f1a0d7c3c5835503de436c8388f17012618c47a989a10c2a111c810865721be0a641428d6f01162d92003c3bd0012215c144878d0f1615742b581ef0066001c058907121be111432b86150c6643840f490cf09b212fc86785650aba176c2e68e8a83d315941aa81f681630a242b28355016241e40f481f7883e055c20e41e9923207bc3c5878d077a195c30a863320da420400486fd0c3201ac144888705ee07a449483ed1f86421431d872109de1b4a0f4c241207102c61aa835b0162221c0f49487030e064419041e983de02c44d08633001211140f490f3112e07bc4d086331f1e435400488570aca0d542ae85db27a6173465a82410392414c4948fd483d307bc05889a10c6615ac2ae84d90012111442b8e8f098e12fc7d5818b04824112074c5650ad624a448640b1801211141de885705121e343c5855d0ad607bc02b86570c2a18cc115902d016207a480e40b1a05a15742b5841f031a3e6c2708a9a814b07dcad64057845640a2003c033077a0024144878d0f1607bc78b8f1f1e0e186437e8657076a111430a86331e46015c8e688f911ee503c48f94092b5a0f140038f130d2a17cc74d8657110e01dc17b942309ca140c3b18f2880af3c5c31f863b1dfe3ca403b83ed1e9100ce00480a51e0e11141da8f170c72186437986c10d0a0ef442b828906be0d543c3835b0ad600cc68b87171afa3bb474f8057053201247a4807112520fb41d790e902423ca479182e30d121cdc6e540a580121bcc3608685077a215c144834d0aba07bc022806b01d2186438b8271088a345c731841f00ae0a4c0588f4f0c6602947ae40578d820d7c1aa829d12da35f4143805684e301ac37986c1077a0d7c1a683550aba09c4149829d12da2462149c105012e523c0168133278909c6342835f069a09e47a1844904c6346a052c0a52b5907dea0781f68163011410282570c32002414482711e8611240588f8b155509c6022820504ae18e430c800905121114555873d03ef23e48e640e980121bcc3429071088a03a20f4c4d9097e3a3a074d0710d82215c144855d0ad61c5c731841f219e03a431990e109b212fc74640e98512215c73186c106aa07bc4d089a920424fec1428d7c815f18dc326864f0ca6427c85390150cf21c840f487f6814b503c5ca403384fa0a144b68efe801300040f7908d1daa42bc00490b30c62224a004c001211a3b5485782710002423476a90af0066430c004825720ca187477382890f02029480c888700ee24a417b83111f924324390863b015e42ec37f866711ee247c3b184e509de53bc855841f04863c3a057c63b0e4218741da86790de202c43af88f911ee1ec43d7873d281e53f448f8aab0d2e07ac00381ed0ec6110c225879321da0f2a052c001211a3b5411590ae806700048468ed5215e07bc31989a121d2406411790408013215c0048f4b00c200cc85940618f1a1e1ca4a4033a0564192004c001211a3b54857906510ae0a2404980490eaa42cc10282cd0c66430c03082e31f52131c01980091116246c2f4868d0d1e3472030c001211a3b5413890ae8013187401980a5281e17bc18a400180c2000400490af015e430c0fb80e884e3090482041f78512024c3188243048208ac7879041203201149468b0721ca432430d8fa881d300048598009215e03a485d86f10cf2018405790c30c3a18f41db82890e2e090c120822b1e1e410480c928d21921c841b080b081d300048598061001242bc30e863d0512090c120822b0dfe3c3c8209019251a196486482e1195e3f22057c24304823c3ca239040801300043168009052657147d290e9208208fc1138f0f2032108c18b400980020a2442b862d0012000c85d80931e961c0c7bf878d0f0e1ad438883cf0f1615942b581ef015e194c30a80e9174a49448648a7b1f9103a607490ca815f000486188570c5a002400190bb0f1a1e1c35a871121961a14030828906be0d542ae87890ad6406414c8285044e41043fc8fa909c2131c6cb8d7314621eb4a7340098c5a0004030885705121e341af878b06aa15742b581ef2166002485d86430cf202bc30a864f0ca6432480c81f71e96410c14c82850452089c78790410932511c3fc8f7f21863ea42708477152d07de0f48621076e1e242268fb3110a51743fb947d0eb23a8a057c01d125a0004004806110ae0d7c1a6855d0ad609e405790410ff2405c7d484e12186131c57440af8c5a0074103802506be0d5411f82271e1e406424c829d2b8d002600090b30c5a1e341af878b069a07bc3268615003a24b4004870f04f2432c05780e99e424102057c00100c215743c3856b0ff2405c7d484e12186131c3c88aec80131e3432687890dc5000603088570f1a1e2c0f78009000218b43268615003a24b4103800306be0d3413c80af088a2af2057c01d0aba02bc44b902504520f7c78d40af9f1211c456a40038f1a1e1c38586b4800301840008445088e000c86d80931ea5000e00480610002111422380030f1a1e2c3c38789103202bc04986310e1a152c79894791ec607dc2388ad90f9e)))) (q (q (ReplayFast.packedGroup 6 0x4df2373c58f11fe0d2ca0840818c3614147be82930f7a02042eb8b0111ee002437389990f262432373c1dd0f26254a040c78910324f8c0d380812b2e12743f280088c373df4282860b0bfa1adc30d88190d720efc3738b010ebe118406494c48ebf3df4282860b0bfa1adc30d88190dce1ee458046e78d0a3df401c88fe8c37182c2fe88cf0d71127624e8b1114421a4456045059efa141425088f70c16181448c86e70c36155c3af491b9022135caa7475f87020344580860b0bfa246c35a875f1021246e1c0891a8c37182c3028f7d0a0a128458089190dce03441c085fd0c361ad448dd3eb018e1ee248ccf7d0a0a128447b89138b82207a282c9831162141400448b19efa182c30288b08a0b260c5868f7d0526182c30286e723e61e24aa886050bfa0ef42a185050cda4f2404381e911f514162828b16921b07744b248ff8b1e02c247dc3bd26624d5c1fc938491f355e4abb47fd8ffa56aa47bc7bd0c361fca068c3bf0b36034423047b98f722592467c5990d6d22d64a981d912b122ce54587df161922c6373889981ea371a44ac14b12fa123c4b848938af216a40ed85d308b229d44738a03126617c44488a44911f29b40ed89d2911327dc0ed8a8e90af27ac0ec89b28f4f0ef43d3957d07f2101e20391448f4f0ef498b82892699184e1df870b28b50c461e8847882972a2c309885502961f8c3d383108ebf4f6c0e0910282972a2c42a814b0e06069c2cd875f0f73076c4ac414b957a052c34bc3111515052e3dc8a8b10aa069c3af8ad5090e10c40a545ed874e1a5a188c1db13e5052e1d485970aae16942f68dc703a2037c57486e92b0e0c4457a86c10a3e11fc0a585d290ab2a2c410c1dd1371207e26286678dd2199a40dc08b021d20660d4875e806708dc019481587a20f0c98b47f98d5654623dcc57b0af22b023d8c5fd0c1e1d3c2b8874c8f5f122421891c88f27182c30285c10752371c37481d101ea1b9c1884781877a16fc0b4959329a51d7e3c48f988eb30e0c35687a28e7b0e0c988444b8b32112a381c3bf0b361b8e06484608d334eb434c46d38912544234cd5530d711a5e36e829c838b0e140e246958b2e1382344c20d2599199e302860f0efa1de432cc3a92b0d18fe04584288c7b166caa6463b86024bea31cc5bf268518de045819c8c3b165426d461b8f0e069c2ce93e28c33121c22c460185e6063c17645f3926622422f7c5a717b517b63ee8b168bd3510c2e945cb908212f22a5cb1d0fa22c5a225c3bf2ad907de4c1844b077a07da282c7db15150fb62c78787077e0f041f644a1834e16440584293852617f4302866e87db06a41f6449f8f9a2c7224ec49d15721a4c50e449d8d1a1a3c5064293878a0a4a24cc237043e4b42239c5b70a25112e1e28aa687970d4413943c587960ef41e2844b07ee103c204934c88e30eb496f444b877a112c98d8415262d112e20183fd264d10762c785b70bb10fb62dd857287c70e94ac343df8aae4f121eec22725890f2e1f986050bfa0ef41e583dd0ce64d621eec3bd07964c64205934a87970fcc30285fd0ce60f2a1edc25f23650f2e1e5932507f24dca1e5c3ff07ea4cca1e2c3f30c0a17f43394361a98e101420d841126350c5e1fb840322910c5642a83e283db0ef40f643118c0a183c0b48fac85e30e949e942e18b1a565a149cb49154d0a262098f68850f10241fb915483db4bf497783f9261d07ae0f581ed068509c62c494ab14dd08b61d281d083ef022c21341e98bae17549f140e981d22abc24a8ad081d3121c2478ab881672af42438ad481631e242dc93e2815f131c1e6400583620012052c5f70c021ae203dd2a50f7101de317879b2939018666385211989014e3328cce8077162c2ed403384664c02004c2f10165001e76886651cf5000e2b2855d28c100060f780010076268430b80770cbe000c76a800700f60024144803320e200dc222945f111e2054a619423085a14147e7805300f900ee00380011daa090c77b400380023b541de800710ae1e2c0f782430452436c81083dd00c2197c35440018002000c84a80338486001a001c0070002418401b800910ae0a240f7862d00064264310844528be2224483803304ae015c01d909e80af1bcca81403380024184004800321321114003803705121884a2f88850c5a0ed43c6878b03de4704496801d0c2a194c0579015214608b4172903c800f002442b800105121e341af878b069a07bc003862d1daa41847858045236e40fc0198003213209e4222803b213e127c24c805680771e343c5864d157a1852001c0011daa4184316800910ae0a243c6878b0f1207bc04983dd00063d1c388909f088e42a455e86150c9e19a473390a6806700040038ed50012215c377870107ba4262003c001000e3c2c0009095007600ca02bc4731ef500ee00090950076090481e403b80120004830803b21320a24874928d2146429c31d80a50322424201dc00120c2187400488570512024c1ee80611e8e1bbc12b803b088e32ac444940f103623e45d18f7b0066225c84f86390ccd00ce1159014800f07bc003803300ae3c6c31889a11d35015e03581e90162015c875865704564094120904d01d22c8ca774057877a1e343c581ef0c62268430a865700ad07a60f781e920ea18c44d0891883d318e400486f705121874058866711f2) (ReplayFast.packedGroup 6 0x402411a818b1e5907a6004839f04920afc9ef8dc5035a0d7476c802d1652413a0aac7bf0eed00ae0158b9717fa075c63f40d18f0e1e243f540b3801202e4a1740b1801203049f34095a27244f41ff913a80f3002403c802e811f3a8c3eb8e20810f021c04791ab088a4682047c449089a4c92043d3752366111c99a408194e232d40aa8c48805700ac0ec81db17e500ae5f081dd18f1009619a84e2801318143078009034e034401281f70a7212842c8955922061ddc01592a50b760fb404393e3093e43da015c00901a22ba401283c5279207dc29c8009077a260c57a8703157a1adc40a8ad4804b2c0434b808f15aa009425f87811306112c5458b1d17b63bf404388891479009625f87811306112c00480d10e062acc4a488a50a0a02cc2e9400993062a2c44a802508ee00ac00481e9078e26e2015c6050bfa19b425f8095005602049e4400988ee00945458b1d0dce07dc29c86050c1e1ddc00492a523e60fb404387eb278202c40f68ad088ef20845454025951600943e5808f160200ac4dc854b078f075c1f689f2805707dc29c80090f79009644a8a8b0012009401588551602224c25f87e70b7254b431f83c72ab611dc08191e49127215458081f70a722c7457a8855160207dc29c86050c1e1ddc004889515160ef44dc81d715aa27cc55392a523e60f4404388931479225654583c51043208458048938d9a4db2447d5152a9d222607a958c90af22ec45044758b5a1e1425285770ba6239449f88c10f6a1ecc27b833f08e91ef62dc87bc903f13d487f447780120ef49ab847727210256004809511fd125e24b85e90aa920662df82928ffb16e43e0408183ee0ef42eb80810fd5023e04788b28f7b1f1c3e083a323111ee62ae85650bbd1ec611a8f1e8f4f0e8c3e3479d86f206da3c9c5a70aa9199e06382728c271f3c1a04325864a08cc11b821f255d182e28f85e88a0b2ba428f8af4897f002450485c10ccd127e58b8a530e6e2ba2019c0330019112e2d38504877f00047f88fe5097e3ffa170c3ff0832450a0f6c009077a4e549e0846f26e107a6586849f162d02c636286c31459021e5328b1d0eb62bd200ed4f10019002600e8b01010e07dc29f9559220607a40048811162e007458081f70a7e021caac910303d2002440884a10f3a02c20f4c01d160207dc2a18aa68013021c00e8b010b22069c0fb8009077a1c3c0f4834d0ffa06349e240b18162007458081f70a7e021caac854322062af45748a530d6e0f0c39b932c8163007458081f70a7e021caac91030b2200241de83bf05c2184c230870d04de23ec93488f9032206340f6921314a5021e00e8b0100121b041df80870b1a0b8422584610d0a1abc80380390162182c3c987a70f3a29bc498893f163a54fc4f947a7951e075c4fb479d8f3a152c54a479d8fa22a2a3c9c009010e007458082e10d5e0efc2c68461200e1a1401c80b10c16112c0fb86c1133226ec4e0898f06d21f441c885b50f6e250c49987970b0214fc4d2475f846a087c11b913281d30f0c1e88485262d021e545898301d21d7c305801d160207dc2a193c90c0a17f41de86730f4e021c0c8814b03d256dc857475f930603a4305801d160207dc2a1863e8c170074580860b0c0a47cc37646e79372075c4f940e981d2260a31fd3c9078e12144ce81d713a503a631f80e9157a1ade56a8485154d18fe00e8b01078b150c0fb43c1a49608a488b4377888e46d2074c009003a2c043f386dd01d2052e1d683b3261103a62dc81f7004a00ac40f81910206043a068c3c10282553c3d8401d803a260a047c14b06ed007635b863f01a200240a586c10c161814376801d01be03d454583910fae223c0ed929713b1007606886050c1600240a586ed021a043c074808b0d6e18fc2d3801d00561b9c06d93c9011e0f140c6954e8dcf043408780e9018e5312047d3c9078a1474047875e81d3009400e802b074a03a4ac681cd0aae3f5c0bf8349049253a235bc0d101651a66ae082ea8d2b4cc49ab83fb22e118fe004814b1639186e98092e107f24bc2282c5a515b91276950822b24b50f061e081410d290dde54587d716390346004814b0c1618141df80d108be516c2ab89830dda5314149c0f505e103a607a93d281a3034400486af0d0a112c0a586c101d21c0c4e089bb1322169c3e7857b06ee1e5c498893f0f6e0e444cc40e98012112c0a5808f0012112c34286af0526261c2bd80e90f2d0a4e004814b126224fc4c586c10b4e1edc1c8896481d30db41bb8a0281a30774545408f963a1f3c58b4081810e02c2004c0811efa1e2414980090b72023c0d481e9103d023eaa880d105c212842a193c901d2124c04740e993662a0c0eb89ea81a3182c2fe86850d6a163401c80b0801302047be860b0bfa2c0406880e9093a225434c8008893b20643ce891281d32c041df913101d103463f98b010c1617f4282849d0d6e034435a45059efa2c0404086050bfa0ef428288b110ae125c337863f2791141658089131169127604083bf28b603a2040cf7d0f120a4c28e83bf0a0a186c0408919093a2c0400488b30f72069ca8c86e727c616843af80c908cd1d7e444857b0ba6239c499888f138a11640ed8a028dcf546444487b91166166c2cb888f112627ca24ec6050bfa0ef42dc86e70a8619b49e485df0b1a12749a7932907f2)) (q (ReplayFast.packedGroup 6 0x180637588ff03de07d44c58601130d262e00d81f503de00a453786eb11fe1a1417982ed29a2062c5f349878b1a52424c1c5b92ac925f601d858b242125c62cc9570921b07c40f983a5121925962d387b692b31f94408495394121c3c26241c58b3a0712494c92913f228941598a38925324a44ff82ad143524a615282a715010a06498893f02360a043db491b8d9a038c9e84919848e4f9241fc83f23ed245e2dd85de922707bc0f883250c0e17fc33748ff91fe293a486c0f5052d12760f881ef0939240e0f881ef2536087c96948ff8e6e2b9247dc98d135523de34691e891bf053c79e48cf8c1a17fc9e683810d6a534245ac3d11167148418748b185760cac813489b913622c4903840d240122c61fd84012405226e884910707ea442a44ac1a30b6610c48c54893834e1e1c1c293ec910b0d1418e48558d3621543e385570ac650441a4868290ab0d141a894110ab61a0a3b7c76f0e9120d6244936a90631b743e448258ca224821b0cbb316b22d743468b60862f0a742718296850f0d84a668287062e450a410c70d075d207e00f801501a91ef600f80150f79205615f833505dd1fde3c185810ffd154e228855309951f062dd86708f7f0e9407a81cc8f7b16ec30280f1039d1ec631594148f0352e443d400981da00223b5c76f0ed2097a235c78508d611bc3ff89430f651d262de87c08d530dfc3d2426d8b72163c3e286a90f8d09a6134826d06c51d0e2dc81008e730224041802c8e07025c02380088dcf4f4c36bc34503851ade2c785bb070a4f148df959d2786074404b80088d531954a08867b06411a7603883ea8d330e743e693fe8d2f12942d184f88ce316342ef423982c205ac05941178efa08e43bb409b8cfa026c21e40098012045a336c0092afd19160048c968c7f0024a32461780123bca30ac009179d183e0048c4282e300240b8460580123ba22fec009212d15be00489e48ad70024644454b80122f22297c0090a5d0b7e00482de8a0b00243b543af80120eba271c0092b9512fe004867089430024354449f80121b5a23bc0092b0505160048144889700243a44437801210da1f6c0090d390f1600487428277002409d43bd801252fa1adc00911bd0d560049484869b0024a2743218012512212fc0090c2900b6004802c844b1fa448d94048447129410ac581223907de4128321042907b6498893f1df9000e0018223046e00041208fe081a347bc28940038446000c00080d11e0608cc77d40d1800208d411f8fe080070ef411181ed00020d341ad80d105da07dc00140d183da0ef40688187000503460f680d1106a097c329822484bf07b4111844b06aa0d3406887110aba15bc22f870f106a00041af827506b60f1418e80692b8e0a74a5b825f19d50f1679382258e1e0d7c000834d0e2209d411283ed0789112e3c58787059a36cc225818d0005112e000844b1fc23ffc16a8f9688973edc16982d71f390efe3298f26877b088c0008ff504664122189c1b1182d088e0f682230aca15740c894608447088c1de8313046e0ef60008ff504863bea12fc00104be0ef47fc425f84c2097c7ab4313846a3c5a111c1ed00020d7c1a6856506aa088c32992510cea067ca59870f04ea0c4cad4855d0ade117c225906520ea11dca5b83bf08923d0a23bcb4129864182225c0090aba15bc22f878b0f1a07c430a86170e72112c85990c321921c8485d8001001a079c1da86790c821fdc481889b1e9608d4a5b8f0e88970fd4206844b1e36245c84c444b888a0efca618f0a877f0004a5b8d1d04c20ef61318f368627088c32981ed0cea0d7c3878355053a571c0348001069a067c13a810f230d088e0f6878d06be0d543c48223062619440ab870f052e1b92189c651089652cc41a835f06aa0a641de847706260efc855840d1e250efe20884091e1d0c4e189856b0aba13640008fdd077e0a146b9447780021ec47fe444baba2243c328800106be0d340cf94b30ce609d430b83ed1ffa3f747fc90051f7a3f947ff82850c8a19e402f83b50be90fb62ae856f08be087c80c9025202209841e3c4451a390ef680882291e0d088e111819107790f16000835f06aa0a647fe800d1fba11bc1428d8a877b00041898fdd04523bea189c21f046a3bfa111c1ed044608942b585650a2200041af834d06aa19d43878711053209d41899019203a40c481483fd08de13ac73443138626000410f82a31fe2003480284eb07fa35d2189c001043e3fc47fe900509d60a1466e4225a02a000410f8fe8844700041118fe9043e4052111cf39062639dc111821f20320fd48084223800200341fa8fe483db0004804822521520f1487381ed1f72422431383c721ae0fdc418888528ba088c81a806328fa5364272844b21fd088e1de822521520f1487383c721ae07b47dc80012012422431383f710622214a2e82231e5a13042b5855d09b649441f6928d1fb2207c739422380024024111928f206a1ce487f43c7800240241e382351e59112e3c587890c9e1dda1f6c5650ad6494439c851a878f06441de43c5800208dc8044225800240241e390e7044a0f121e3c1ed1f720004804834d0aba0d6c2b58651296643f417982d7211213842638dd4878b530c81a43bda0b20004119900883ef00043c5834d0f0e0d6c31586991b6507b6000900903da08cc82c41ed8002) (q (ReplayFast.packedGroup 6 0x25bc4b1897b141a28543974a1b8912537450ac6c32531265e53982d9132d15262a48a88941b25bc4b5848912f515262a185e1162a0db42a183b507721f2c2a485a10a8e16cc4f594df155a1f9c56789ad0d1a24e44518457014625bc501c08b022115263e58b150f06150c0d183bb0772152443d89311e321cc45018ae711222944aac89fe940700ec2b094a313ff075c4db49f9811606524fbc123033927ce3b9851693df491c9ff49eb8b6616d456d49b38d1a29ba138c68d04e1152658a85750b1216142c089b715762b9c4d9949e89a7488c46c44cf899e152426948299f8e20a43ee87d71dc520a67e389eb1cb1126624c882883ab15ac0ea49eb8f9e396a4f3c249068e0b1413a93eb009200b24f2c3b907761ffa4d9c5410b2605044ef89b3174e12bc25683ed017a1ce4334842c93b31b347c849d38702031c9f549c580e2248a4e0c0b123f602824dec133016126ee6ec8ebd0e6e3b5a3fdc3850ff523ee025903e8037006c47d41ef803607ba004c01b00111c0e00d87028f7b006c3de473980361ce211cc01b04711dae00d876a8047006c01141e9803607a2058c01b016102ce00d80b28cdb006c336449d8036127231fc01b0c7d26e600d8b248c1f006c3074171803605c2302c01b0c0917f600d85fc8adf006c2b7456b803615aa16fc01b05bd141600d85048c0f006c30344a18036128224fc01b093d11de00d8476828b006c0a2444b8036112a21bc01b086d0fb600d83ec878b006c1e2413b803604ea1dec01b077912fe00d84be869b006c1a6432180360c8212fc01b04bd00b600d802c84d309a4102483390661e924dac58d0bb6158c37149b3992a15a4a1249af837a06fc1a2855703a126ae2c885da842f085c1148235237926a61138233222926962c887608037006c1578a8680271a4c00949a18b22552a4cec53f007526662dd94a093270a1c9e4499186fa0d4a47cd57711f24e142099170931b15ec96d889092ff16ec4c18b3892f3038c5e149618096137a4acc88729f519ee38d867b0e39255629b94a6929f07f430b43df87be07420dac79b0369252e16295468d73182435c49298b0604a426649138d263fda26bd54f12b2135c42f490d870a53b2481c62b0c521e8236bc1cf039a155c36b42e585ca2d5a47dc1ab077a0d72293c539031a149c3bb48938b7a224a467c5f127711a5e28f869684d3000413440af807a02ba144c40b0511224e0b7907c8f271f4c3c948558fc6215235bc8930d6d20c61d388308e5f1f5480946458c5652720e5c5b5039507ce1a881f288b700044aa409b88b6026a306c62d2075181e3c38f088a5f16b44a5449d86fa19121acc3591e690d7e1bc9032863f00047ac426d8b82498a0fac3831f0107ce1af852e83df16f43b587c481ab0b1c39740318fc63c12004d4d50012371a014cd132add008e3f2826c8037287c00d89030045006e0188a1f0c0e006c1c081f5093a25844a7831f03ba25e200dc01b03e607bc13980c712fd006ea6886af03e607bc139801b0052035424e81f48c0f00c450f88cf03ea1834467860712f225840ee894e8c0f233c303460d919e1276486860711f507d64c98a2503ba0c7c51a4031943e07cc0f7897f0c1a07d424e82ab1501008e1c1803100451276156849d135e0c7c0eb80230352279a0fac1ef03e6287c4bf860d03ea26345434903870626720faca1f12fe07bc0f9860d283a181a011c1f303ea008c333c787212518461d383628c1b0e043334607863e2a1a2ffc5432921127657d81dd135d0b9e15d90b683e3150c2f040239342181c2ff80230cde07c424e821f046e4b62011c34512fe18342ff86111226008c2ce93ad06a61ae43d482e721e11b962c7949080471b944948913068a25fc30385ff0c2219bc011890d074226a43bc89031349008e372892912260d1419a86070bfe19bc4bf80230c2207bc3bc89910452087c115929f2242022c0c2819124424a4c180943309de145c52e499183de07c43038023120649541219115011606449e49253080650cc92749038c0e07c401181f503de08dc3af92d70116062c0c2819105e648b424c879b286613bca6889030a2e098450a492987521f9447d46e592261b941d183368dcb244c1a2897f0c1a181c2ff81f10cde0cdc3f883a1073e163c372892929a21e6c4d489a5046e1d7c96a808b031606444cc89912792137caa5849903ae01824d4c60d0c0e1b940f7821f04564a744cc8285056a28e24d2c60d0c0e1b940f881ef24b249544cc86f9055228e21e0c3c1043e08d489449a1950e2c243ef8afd0faa554458c42db86560aec16d499d8d5a53424ccca81144a1b1454841978a72065a4c8c993135e1b144de498f8f9e1b3a4c6c9b503ba2bf247fc7e709890c7e4c6831f0a7216dc303861111fe4a940b487790a2a1564a4848ff91fe26d24c6c9b5063e196447f431f936a075c4f7831f0c0e1844952877d12fe183430384c514121f9caca4031806253424c5c5bb03a10c7e4da831f254a23fe0eb89ee863f2c6447f831f15e21b3c530431f91fe26d40eb831f13dd23fe3e88b12863f250c4998b13063e18062c5853f29210c7e4da85ff0c221d344bf91f30dd623fc0f781f314de1a149e789290b76183430385ff003600a437687170c020d140e8898b2922163406d831f0221262e0c1812d05e9) (ReplayFast.packedGroup 6 0x29cc2698a4293370e942b581cc92a316044bd4913807616ac56644d38f060ed41dd83b90b021cdc269438d876a0eec1dc8577071923fe30294d6867f03c4ac240518b460eec1db918d00a2201c19f955691b31f743eb8b1e91af2bac3e78aee91671a4c22b4863827651da42ec5631381211650f8942860f00ec57f420d841a0c1a372d4d72802553c3818dc680a30eec1db80508b6b114442b84ca8a930ed41dc858529560d0223ec5b729bd00ee01d8a8884db371c0ab826c8763051426d403b80762aec2c683b1163616e42ed83b1163600ec55d8549154a54b4585847d136e14fc29c8ae715e623fc28e83b70772371ca6b80df15a6053c246830e88fb0ec458d85b9130200ec55d858d0bbe1f2caa88b150a3a0eec31e835302460df452882150bd62b9a1d8c98100762aec1dd83b10a3a16d431e955306a6048c58a837d0fa2294410a847c8b6b0ec428e8785076a0eec1db83b9136e068429c847d15e6160c2d688d91176201c26584c909f213dc09181290e62053c3ab875b14a2298c15f83352a410ec64c0803b15761634a4889f1136a27fa0fac84509f100ee0fa8b0b00760ec4a4144d78fce0fa495186e4807707d4585803b0762501201dc03b09ae2c6c42e956f114e028c58a8549076a1f442da89cf1386244c24289d68b6b16143c28549076a0eec1dc81a30b6a218c46b893b11460d042288a05090a283a01dc5bb09ae0ec401d45e5ab1605a4a6084ab0bc7144c32d928689af178c2dd83b103ea135c5718aef0bca2bac3e88585116616444d181a112e647cc5178ac50f0a0eec1dc8a2491670ec4a4845e58b1e179226bc5e3076252442bf85590bc622cc2dd86e90762152458d898112a2135a4bdc3b50776224439b94689167178c57389810a922c6c552839123e607d41dc8b0b116628ec4cc958b162a037c56987d1090a27624a8c7bd294a05a4a6d85128bc7178c573854910ba1644aa593c911671484579485d93fe27c22f1cb1b0f0a07d42f18ae313d216d442e81d7136121761da857f07760ee40d1887b116e132c09184c90b222494aa78a4d0e6e2c3a2f1cae70afe2c6c3c283b1076a0eec1dc89f1034616d443d88b71262132c09189ff0b22178c58a87d11122249452845e58fd217722f1c1a3076a0eec1dc87e910221cc4264906b116e27ac43d45078f2213221d8c507163617944db85e3116615241da83b711fe535c42e818926460ec496f48ff83ae27c242ec85d11fd01464f28050916707d43f38b0a8dcb1b643fe45e583ea269458545e383ea2c2a283c5390f0a14741da83bb07722bcc2d6853f15ce15fc26b92a513e2068c0eb887b136e22dcaac84c90996294409187372a9e2c5226bcaf30b5a1eac3c283b507760edc1dc877b14c61d6c27b88c321061ffa1c6cb93099507d60fa838d0faa0e3c2838ad288fb14fc573438d946211f458a8a31071a2c6c1da87e526610e3658d838d0f9628c42dc95190d0a204439884d70b220ed41dd83b90afe113c45088bb099214742ee44d789ae2b9a23ec3b5077211f21c6c9ff03eb0e340fa85e32aa226fc1c887d50a0e267a2f1c38d13e21adc1d283a907121bbc21f85e327aa25ec58d45e38bc629041538a228bc71f5428382ad1455141e1db83b9091216c450a93fe871b2c542a483b507721a343ed858506da26b449c88a312a2113a0fac9f10dde10fc283838d141a25ec4b7899b131207d44c2438d8a0e161c0d086ef23e6178c1c684d58fca037426286550bca539426a438da3e61bbc2a483bb076e0ee40808a3d071a22cc4f786c70f7a1b9457c83eb0b5642743ff88a9091211e2459c5bb15b61ba452c88b315921b9629c86e491671e141dd83b91489178e2838a3113360ab451f45078dde15241db83b90f961f6c51980dd098a28c46e394d70caa037c0a78a4f23e65654a7284d515522b5c32c880315ee22cc57544d581ba19fc30483a929ae1e2426285bb0352163c42f95a10f42178c28384d5096d293eaa88984948b16b492386ce93df1e141dd83b913dd28f61dd83b9148228ac3c2839113df16c44f74a338faa2c6a518c54912a3124c4a8499b876a0ee4138495189122a7a011c3a7004515262a489f112a216342ff49518bfe26042dd829314622544377810114662a241dd83b90aea16442c78a3d0b5a266c556899f15ae1a340d0955e947b0ab45204a33930216ec1498a3112a21bbc54489551465266e3c283bb077216c4361872f12861ffc0d090b50912266a519c2ad1465255629b89550bc228d62c787ea946315244f885b913020a4c4a88a89055a28ea4a8cb0b12a228762a1948292a32b4c4c08951143a16ec149853d151215241da83bb07722c5458d8a3b15ce1f442d88efd0b02250c45c89330fee22440d08a51146226dc1be851d0b2254549e24951943a2664585447d86da161434687db146907d61d483b5076e0ee42c787e503ea037435b895b0d822544055869108a62274a0c8db708f925ee4b785b112f528e639884c8946b52ac4d648ed857e0cd44764a3193e250344db4a2d89123e42512cefd0b62491a510c3410d2624e44518456943f22e42654a1d8a9227c250dc685121915262a4854310be2c6c54485491436075c4c08abb2aa626da4d3cab52aa6269a50dc5430bc215243f487cb15a62c2c2da83b70772286a4bdc3b70772)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21ec0d189dd01ce03244bb40e78b36039c4bb885da13604cc42e48b392ee147c4b9484593ba147c4ed44cb8f9e169c2bd878307760ee426581c1114e55bc6fc834506ca028c39895870f2a24c443d81a3134603244ab44cb8f9e169c028851d15ce149426581692b0e562c0bc834507120e9442288c300e203f404b81c30ab222cca5248c38f9e169c28b88b38eae1ed44a189331122257a450c097032a04c4020802c908b562c0b4813f2a7a02b40ca80970e722a92265c5a70af61e0c1da83bb0772211426584692a7a028c4ab81a310f6173444e845112d5211628e8613099715243e785a70af61e0c1dd83b910f6132a309c13f015a54f4058816d00fe06522a4c1a313e1132e4988457912229421c6c1db12e6276c0bcc4572b1604f409989be82931a4c2a4405180a226dc0a48307071a2bcc4c08179099515361c093a2899718f42bd87cf0b4e1e141dd83b908ae132c0d181db10f624c42a6836507021e5c500869314d515363e78457099615ec1dc83bb0b4e1e140d1887b11ca174c498863d037a031c55d8613090e283a265c63d0af61f3c26581bd0146031c4d144cb8c7a0df42a689c712a2276a22bc1692b0e562c4d7834f068a03c49e291eb016105e63e785a70f561e14091817911c2115a0bcc78f00760ed40bc87ed210d115e53981db027a04cc4ed89bf2b150e365448149060e1f5c4db805103b60e3457b897705b2269c56f8457090e2b221c6c5a70f0a0ed426589f512ae553c16c95530246276c4e8838d20ce115c248853b2791132e0b495872b160d3c1a283a50382211409e8133099626fc4ae4845aa9e26bc9e289850182156409089be89970ed41dd8123027a04cc4df897312de15dc4228efc82f30eec1dc858117260ed41dd8581099505261838051136e052458a81791635223e0ed89f082f305e437289f090c71f8ca8c88110d360d3434bc6d90edd05260a48af28c33169430c414996360c1c0a4817983b62a220a4c30713e226043c78783076a535c0bc81731b8e02c407689bf10c62b9c56985a50d2e048c0a4838d101b294435f873720f51a5e2bd81bd15120df43ee897b14a115362cb857b230a06fc05189a28a8f20c43f944c9896605cc09c893488af15e41da83b908ae42942284457876a0eec45088bb111d085624785d280a326dc4c082150076014416c88a7038255bc1a38345018202d41db845709922afc2bc8b02899300ec2bd8585156d115e051803b076a0eec1dc84c916062adc4f18a170f06068c2d7869310f6227422b44c981460eec1dc85a30992068c58a878303b621ec44e899e89a705840b580b0899326c44fa43b79c2626fc30281cc80a3085448984c92a9e567409984d30a8e0edc4ed86e5139e2bbc52d878514e61d6c3eb8050876f553ca00812301460ed41dd83b7099622dc45e88c1114646342a689d111d2275a2a6d54f02665004051959d076a1b944e7854d0eb6295c4748a588a9b0ed456d88e91585151eaa781330246567401d83b507760edc57089e309961b944e788b7160a297c46085ad0eb613da269c03b132e2b842bf8ab6899300ec26485750a8e15348fa93db09a62c0a264c03b076a0eec1db84c9024604f4099869713ea2c0c57589bf139e132c6e38a67116e2c7c460875b23191a5e2648133027a048c1da83bb07721e0c46184cb116e22f445f88c11146203434b80a3018e23244e888b31385232606380a3136223644cf4697827e04cc09e812300761a5c4f18a4b139e1cdc52f82db14f91a5e099813d076e1a5c0a789f10daf26fc36b48c380762b844ed89bf139e371c52d88d715de1d6c02844c980760eec1db84c915c22bac4ed8ab10b4626c40de89af14e60e040a787dd142613e44648340899300ec4618b03156e278c26488d914f9132601d83b5077654f40de8a4b07021cdc50b84c928ce223246cc03b018202d40638605142e1efc1528a3691870ed446189f5157e2a344e580a3018202d430287bf29ae28fc56b8b1f11b227624e5c3b7077206fc0de89af0aae0d140a793d301be2b5c243830e9187168c1dd83b7136254f40de838113ca230c27c814f135e272c4e387dd12a127961da83bb117224cc2648737148e290c4fe87dd068126c605180c1016a031c4d186050f7e535c4d88a6b14160a9451349b1876a26c450089fb141e288c3ee89d991d2497477e49b1876a0ee43498457114624e41a086130fba2a4a4d1c3b50772272c4e189d10fba2882489c21513b2244c4cbc5770af22ac2489c21513b2244c4d888b713460ed41dd954f0246132c0ed89969363276448985af03460eec1db83b9118221ec27c89b12802268a4d8c9b12a9e268a4d8c9bd076a0edc4d849d9922616bc0d1803b076a0eec1db83b916062b8455b94012a9e15fc4de8123099622dc460887b09f226c682f81c900e23dd2489c5af034600ec1da83bb07721e0c48993db2a7a17c42ba80a310f622744cf81db142e22cc55b499f876a0ee450088b314d5244e2d781a3133e134e01d8ae109a6292a10ac03b0b3626042f580c927b6500431e909b0266217410a89e31606244c5708a4b0346134a10ac12313622c544e587dd042921760e18345137e0734373816510ba18124dfc0f1137d273eac6833f137f03b401642158776276c10a89c69363168c4cf89a383b62a324cfc1a303b6) (ReplayFast.packedGroup 6 0x1f646714079849201e24bccb4d12f22dba500d541001927fe1218235254127f675a8da90d9a3b7a4f2c9e50a2d27ee2d2936a87e30d5413942d385a647fa03cc21107e201e41b143f1858e084c1f849f382de27ca30ec4ab0c3927d6314903693e30f94327851693df155ca6749eb86ae04841aa43dd87ba4bfa4f4c5590aae144a4f3c5bd1e2908ae980822b255919de2fd867693cb12c43bc49e38cb6417206ac4b101a9276613c89d70d69252ea6191ef064505d60ba894a81ab1db406a49a7934e08fc4ec49df84424b1a075c5f701d51be64ee937d0df24e1a4eec6f50dfe4dfa4edc71b0cf61bb24ecc227225d275e13c863104e523be01688ef014127465cc87dd17b91d26028876b04be1b643a447d986e60dc461c441b8836103c8a247d38fa61f7c3ee8edc8f9f1f3c3ef87d70fba3b823e9ce530fb239623e7c9d10f9e1f4c72a49d19cae1f6472e49cd9cb61f4c72949cb8b7a558a4e3c5591399270e5bf84911701181e32d864f085511ee2d28431090e11ea067c0cf0c0d26de2bb8c5c92bb257466949b18afa15dc61845e382d216fc2f194a4935f15f42bc8c4c8de34e14378938c8c231e241248610934f44ec11492ac93472f142438bb6933f0e049e249978a02243233fc67f013e10f24c4cdc11cb21cdc71d49859dfa2f0a4c0cbaf090e2eea02cc55900b125ee5bc8891179525de5e58bdd0e6e2de24b9c68304bd25be15f832681ff1dd43b680fe92d71b346b54407aafa0a24203931692cf0e441cd954883ab0e940ea496396ae13620b6c16f0049058e0b6816291df02ec4774667858a199a4afc811121a1ab43f841738b7e0e949e981d102e615aa4aeccc50e6e32424adc4912899058e0b1802c92af48a45da49359772121c5e341ed83da2242066c0cd12272e64264c1db169911de2d2848713190bae2438b8e85033bf45c740cd8b7e241c1c08281074a09249e981d101ee11dc06690a103790a06ac3834f120e223cac58169029219641c095930b7e17144a88281066e1324aaa93db027e54f445087ed0ab202ec29d802d00e2146c7e082f301264c5438e4281ab0e0d3cac58169120e0e0417589512b26241c32c85c52b0e0e241a881490b7e0a0449a87ec85031714508891317120a045ef42eb899204fca9e88a103260bac29d823c92a32e6415a8bd885031afc2d3878517322dbc5e58b7917ba0d9c15d8737112243e41404935a79a0e040d486ad0b3a500448688f104ea02ec319843d2521244e0d4859d28025464408809b0d624a42483cb990d73077459a42bd857a240448685fb0d710466013811923711ade1d286b691df0334016411f8e52047c25b48dd874a09241c0888f07be266c2b586051ef24f4a1efc15f02660f7a46dc54329bd236677e8eaa919316042c28e8888a30f0c22848019002375a447c38121992036447950290031cdc75d47998f322002368c6d111de2032461c78b287922ce090802c911f241c40648558fa23b3a422cc651dfa314a2facecb1dfa3aa201dc03b0be9203601d88da900300ec46e47b3807653f23ccc03b100119f62c087370f31191e36587b30c8e11e22e3c56b1fe515262d28c5289972dac08b44b98b4a3ab224dcd2503f2373a22bc2bf09350fc625089e687771b342439296877308048e78960876f1f8c39e431981620c621dac65b07690d2e06f958a860f16f425585950f0e1e84a088747068a0d2c0f7959f0f8d00ee01d830703ba2a221a6c595069a1e821dad42307e20c260388308871b202424140e7896230fa067c67d2821014636a8854807700ec57f89b701ce01440678a8886730f9c21340cf908a26040bc888e817b02f4067802c85bf02c4a00414983820d14ac340e781ce0b6458a40e7876e15ec3c1805107760ee42e38149067224c443d81a3076a0b7c1c6851f01ce152442e865913110ed62bd83b907761e0c02885c7076e0ce4498887b0346052425c88d911c217ac073852311850ce62e7857b067207040a083650f2a1cc46fc83b514ee28a42918a68876b0ce40a0857b0b9e07041b287950e6237e425c814903b623642f58a2909950ce60a485cf1512076c16f8469071a224419c8a54871b276c42e89728673147c4488a490cb2271a16fcac313a22ac432c851f156905262e385cf0b9a20342bd81490f0614741da83bb07720e340518451113a228c43d83390f2a1cc4a0d8b1b076a068c22b813f27b63e7c2ab84c31426276c05d85f107520b7c59c445788ae2b9a1c6c5c70b9e1734406857b029255bca9e88c908ae55bc5098381037a29cc09e81db071a276c459800987520022406c57b02921e0c1da83bb077224c449c887b1146068c22880a32ade54f4464880d1226276a406c3b50f1e2032464caef14aa288c1c095291191244e1d49587108923261da83bb0e6e2244a3384d0899725dc2918966876f014426583b6908b2bcc28f8ae6876f2bcc42285230a3e1f3c2e688c903b623640a483b7154622cc50980c714050ede45381c12ade256c1db89c291b32ac44e8896b11af0704ab783b7868e0d1406080b5076d23265398a6b114e0524500484595e6148c28f8845118722cc4b381c1213655bc4ef8963068a02f42b084af03b600b47aa8956908b032442e884503b655bc539485d8c7a03242cd885c908b55bc42240e78af61e0c1dd83b91262)) (q (ReplayFast.packedGroup 6 0x73c06f8bc3176a0eec5ef4add9f96525a56dc2a516bd2b663f6900a95af1f746384ad58eb61b3c8f8827a95a718645b3480d8cf2203254cc0cb0d5e118a167c1a90f120ea406e84c51b8e2a64a6b42678b121e0c1b780ab04ce0d04498893b0236202c1674ad18f963bbc41447b381920432365c39927790ec62c983b0847308e416280b284cf1a4c055826706811b2636486cb0f6522ce042818b11651c56322949d0c5e1c52567c75508cd2a9e0b0906294f3106c53c4a9d868e2a720bec3470241006600c801502f92a6614890d888372a6420d8a809533102420a8417229129e68b991649327005c54c43e9885a0fa44c9431d818629e20fbc1f706392a5654a8d670556392a1cece4d154e2b3c36b839c867301fc29d8338959f3934566c2a91b452b2613b827903fa0d44125860503a207342b080f1152227aa563d367267e412c9c1407380e6066a54acda3055a3b42549d58b015a26fa307c6050ab2155c0e881cf069e03c44df860f02410e7654a8a93154d0bfe1ce8785048e1b34071834305fe0a2a50ac0c502210566366815889971f8c1bf80511dde196426547c39ff6064a297c36f048e14ba21bc535095610dc557430783521f8c18385c1098a03746e386d90cfe2852389c6ab0fc60144018834d068a1b643e1864f0e252b16a8f83b0958703bcacc4885868e2212162c2c5026e514a553caa71c992b063f18051098a037432a834c957f02cc2314abd811615040ce49f793ee06da55dca2f12852ae655c8eb31b4d1dc62a0877095731b148374467aa62119a55bc08b02112ad62d785b31d4d2ace8568dd895630d8c147832680970e142ce95250095115e19a8456915b022c6e1415982b222b41884aaf8bc6562a556c34f15570d5c1618316955303d40874aa7855e34fa552c0510676558c2ab8320944705145114aa388621b3436f474988622a0a297c6cd0a5d0c1e02887e3060e1d240f7876b0e82499250ac0510f0e165459f89b8899706a46e383a9098a037412a84ca8d2f1f8c34b8a1494bf1a943a948cf8492233a36bc24914bd0d5606389bf0dae05941aa4a8d827a06fa370c0c706b6044236fc785094a491c0ac44578742115a31fc2bb065642da2a5c7f1151907fe1c1824904ea4fac1d387891b8a07fc1d786e10dbe152c2af863e94bf22241d28a5e95431fcc54b4a9f837a048ca3747c9a9ca1f2254dc07f00592a5e2e083a920ad2a560eb8cc895274eb46334a91826a050c0164a8f8b3a4f6c16c8a8daa322ef440843078a6a12ac1834a8b8a423be2279ca8b0221120e27984829517547c04b81029513201c27e485790ae133a44ac48511292a1e7a6834091df0de42d688ee945b10c43618a2c950716acab444518afe10c4242845085ff0bfc0e543118b5610c424283108b9706848fb84a50b9529ee1de82768d3f403c41b45058a0a1a7a492c349049e2e7a225ca7b07d1070e225941082730df449281390162070a1c6c3cf07192a0699393730822459a53ed433250e49ba53dc69d0cad199e124839f0ccd195e32b94c3053529de2168651084d2886977919b088e4c22506c58514190f665108e2087af0f5c1ec879894eb093c0164a73906e230413d483b8c561c72220c8371076110443d4a71855a2ffa50dc7311436235252dcd2f1d81002652d800894db1f8c3ac8051098a037432a83c494d71e241d38dc504920dec2f6943501de006c1de94990c29132e32a84ca9103093c440498586ae0d2417744419176110224ec98516dd05c62e988e5127e127460b41198f0e5004ace8119016a05c43df4a69a90237b2533c57914cb121c2f44a63890e1d6c23a4a61890e11d252fc0f51fb61efa52ec6cf093a301a4cbc487181d127677e8c56827738c41a08cfe8233500405a954f070a16740d383a1067e02c409d849d02321a6c4cb4a5b8086044252cc8e514af24fc6b58e5b1dfa38ba52ac6cf1931294e77e8dfc8973168c25c4a5199161b3466043078b2a568c1834a4f8d223952526c8d51c5d292e2d285a71c6521b616d886d11a929266a487d71a11291e640869319a12896a8d8b9a91030e7ca3d486d910221b236dc6db1449291607780f30059290e1e194a880f3000403c4a419bba0d046754a3f8b8a273478887df1dbd28f630c8cc0947715e445288812a5528de93993c89467228c46a4a318d2231b2517c39b0f0a43d2132c2651a3928a61bc8a2894574b1c113930094530dcc5f14a278d1a1a446424a258cd21c6a511c5952b3523be3e6910086ab0d54477497f942e38ba1ddc39b07750c6600c831884d318c4134482f875225fa02fc03d105d00ee02f803a941b1f6c50649fb890e27ea4eec70113b91d263f1874882ab19540aa4a198fa628623e7c7cf1db51f661b387d8815f1894057446b8b6211aa23ac51f08e900ee324803a83d30dec0f44a158fc601441bf8a15078a15643d186a508961dac61f4a218fba3a8250bc7dd1d6d0a7e14f8e170916383214fc491053d28561bf83c50f49284e2438e209423284470f84871c59284624784951c2d283e2e28828941b1a347694a0b8556329a4b0c0c312c209da1bac24706e920fe1de810c86eb0dd40d082bb107d17a62f48efc940b1b1471642eb975a1a4c5ad425385d62e32104c43b04a507169a8937f07f24caa025c209009601240e2436986d2) (q (ReplayFast.packedGroup 6 0x3cc059950900592c56aaa940296270e5c5164b118c2647b23e1c3350f852206680851f1a050bb669b851f1a610006176800111012c3e4438fed0ca610aa440c2bf1f0622045484b0da91a19ca440c1ad11012c2e29d8921085129d63df816502be222407a83a5010a29d2555c52315552c060c394d69557147c73a45478b82151c26249c3926a1b3c4e1405f815e505c02f49d7960238e21aec2af16bd09e63c483a71b8a0dec065827906ba184213cc37b0492032c5838af904f2275c555802c96132cfc186496f842625ba583c24f01de10e405c80a0955703cc55544b98b4e12e2582c3a51fb607324ffc9ff1ed52c0ea468c3c9603389c3618e3e88eb1d5c23a4a7594ea3f5a4f2c9e50a252be6124837b29312bce03a83b49537333c3ef8ca8946f043c086807f016523e6056813f2a7a02d406080b102c601fc0c94703810a2a6a344c703033506f62d3848b0bd104ee09d81fd037a076c66341bd9c8a04ee58081db160223e4571813b03b230dc0de85f10d1106f6416869713a104ee580813b0ae22bca09dcb010b522be40fe81d9186e0df409f81bd027638845818b991a12184c28e853b146d04ee1be813f037a028caaa8b9b1c4638f430985f10a764f24248944d11ce227c499845102752c0657f8ae303fa07745f6837d027e06f45808b03818e0332580c2a519052bfe0fe8ca885ff068c77e8943128e252442d884705fd2be657c81fd1322500a57ecca90fba334a57cc1fd15f12bee1bf803095f332a40ee899117d92bbe4a18efc932326442348b2091f307f447c8aef199e076c7294aef8b8a28643ef8af891f307f45778afb03b6331c57d81dd03b6171457e87f311f22fb257ecafb03ba076caaa8bec95f7391457c8ca903b217143f98c3711f302b4a9e8613016214ec03f93c90cea23e257cd55515ef32a4579c1d9186d2bbe5e980cd16d91f0e15f837d027e54f426987c295c707f464581db1ad5197e19a816f0eea0c8c32f851695932fc41598c14951335ac3ee8daa94db0dfc782431d928a1d6c403847483fb0c740fe8d6a94830f445444a158c06408a502ca411b99273603f80f1021d07f60fe831d1b8126c61928bd11ee507f618e81fd13622bda1dac3b51cc228224d8d4d71b8e03b4302808502be29b434442919a120a9c72942559b8e17041d4825505224f1c50446898546342231bc5c107523cbc5048f45288907f618e8af703fa396a106ce450a4638520fec5c503fa1fc44e68457020208343bd85c994d24f04165c6cd140908360fe89cd15ce2b945498ae30a3a02144d88af9142a28420fec5a708ae2b9c2e281fd041a17243e588291c8a38bc1bf82cb11d630dc71d8ded0d9a38840d08af2841b115c0fe8a690ef638bc77e894510e22bec0a38689090e122c564829f1bc2022c2a08637032a0ca40a7820c959317342e28ac915de1fb49d48541054633ea344c45703fa1dec7178a6908ae1b346f6938f28b21a2257dcefd128a201c2d38ae723da26c457c848715f6386c70c8c2d14d211d257dc5a715ce3bf44a2880715de2bec7228a6908ea0a8c6804afb85462fca0fecae7015a2b945498ae303fa147429d8015010a26c419e829f15f20a8c5244af98b4e17a471747938f261b3c6f54af388621b7a23ac57d0342129428f8af308e92bde18e8b9895e711ac27b4aed8916148c2e94aeb8a3e317256fc51f0a463842447c75b184d1c4e3638e328a9b1d6c5c4431d8a9a0c746a740098192002431e460b8fc61c4a2a6cadf063a15340ee860b0fba307c3728355054a33b2305c1dd29ae057c1d485c11eaa19643058dd3183e375c372835501623774675956f0c32147c6ea460b9b9a217460f45a5870e0b3a2a6c31d15d62bb418e8adf03ba374c2d2854d111e307c6ef8dcd1bae0b6477e8579090e182c6ea488f9ba6223c77e8943183e373449983551481223e6108355054a33ba2a6c1792b16308460e80df07750d562a68883111e04cc2ad835495db2b7c42e831d15d91c4e262859912e21c4c35587230ea6240c38e4aed83ba307a575c7d71bbd2b8e29a8ae495930dfc571431d863a2b7c5738a7183ba305a536c5c107523d54307c3bd02210c7656f860f0639132e53684ca935f0a94538460f8b820ea45758dc729ae3d5424ac0ed02be0ef4a8486048797535c6e380ed0c0a02140af83a90b823d5419ec0b302210c7656f83cb063a28fc57693ad15e60c7457693ad0b8a169c0ee87f118d60cf44758793135e313462e8949092a22942e9851d0a3e2b94630431d95da0dfc356831d15ee1f2c39e8ac9016e183a57bcaed275a2bcc80193ad08ae2bbc0fe81dd189a309c62e8c6114c6315a57ac7d715e707746394aedaaaa2ba21e5c5c510522bb456f81dd15ce31cc57383cb055a31aa1e5c5a715ce171457781fd24ee1fb462b8c4d18c23bf4366848708620eec4a3894901be2024452958d08f2174c3bd84eb272907f61bd8a932b0e030c0fe83ca908b29744224af1a9f23ae2577c0cb06f61abc5644aed95be2bae5738ae983ba0a946004ae7a7b654f406080b50c1d2b965498143152605a4042819495bf2b7c5b74ae38e9623ac7dd87f095c31f746ee4adf95be2de235cd0d10d712b7e56f95550d710b2e3e582cb1e0a28fa4dbc57d136d2b7e4e886b915b611a4a9e93db111e02ec2ab86051f9a) (ReplayFast.packedGroup 6 0xa942f445f588ee3b8a2f4c109065207f40bc885d0bd2366c28f8d7f1b1617ce23b8daa8bd3042419481fd02f212e442e835d0b8a553ca00854b0246028c08c8d9b0aee147c6bf8d8b0696356a2a4cd0d19fe299467e44bb9bde378c5328de088ff35b46b08a631abd11062bb84411dfa17a44a184871266224468f44419a9611dc690437199f233d45328cf28697121c2e988e710ce227c50d82da86530a4c3df80f50aae158c0b2815f01622704546802c84cf0d745bc425b908a297460941718656309a084c1710212099c0ee8b908213096ca6b814f1b8e037c32c8171021251d413381dd17a60c162d18b8d042a2e3a16ac3bb1775096e0b88bcb02e2099c084947504b607741ae8b1916aa2dcc5c685a723ee20e447382530ba5099e59a8171821251d40b888991b8e196407683290696077474794d702be343c0fe83710342535c0a78dc701be17043c481a906ba34046b18de51c4e02ac12382a705760e4c1338e391c7a1f8c02882cf01ba131421e86c10eae54d44fd8573115222ac3cf88391d2e21c40db90fb05aa0c121a5c32902e222645fc8c11054a30c2194c1711b8e037c44c8659021251d419481dd06963a540fe8d031aca38a48fb9539106e391c15394191c8627ec3f189d48697535c6e3814f01be168c71082151c5d0ca60b888990cb20424a3a832918262fec1528c3286531524a6b814f1b8e037c6268c57042b147c24384310ba62394a0c88c108fe3c0413d4171821205c410a81dd065238fc70c8e352b160f8c06f8d630776389a194c21503ba05c408494751d8a3a3c0d0835d1b7634040558e27069614742918e1101160ca46b183bb0a5e037cac68de486530dc43df8889029e379415d86cf1e7a250c194883913ed0d2e2d184870bd2174c6b188e5111224fca3f421582e20424a3a8c4518be0d2c10a8c588697562c1f180df18220eec628421598a2121c57585a70bd2174c60888e5111224fc58a4171821251d40b881dd042a396c3c285a709760d2c1bad58d2b26037c70d8d65077638a21a5c35d088206842f9837519fe340c1a58cd686eb259c3c291f7106e24fc4b2896b1bc60dd46b045f39c2e378467e8d5f0aab2aec77e44bb86ba11040d083e31c36340c71480ab23ee121c2188837107a20e443d88a311ce23a425d85d2888307f41f18dbc842b396c2aa835d042a04a43c284a50a3e168c0d085f30bea284c70b8cff088247da2fac5d30bd2239c70b8cff107247da2f9cd5f19ae172c6b0455586ba08543c285a30f7e22240a78ad51bc2378c2e58cf0842b168c0fe88891b7208546d8448f911e31ca0b8c10928ea2c44247958d2b26037c0b88c65188e304c1dd8c5282e3563406f86e90b42147c639855502e217cc62b828187760a022f9c997181905c628f8170891f0424a3a8b11091e31cc60b82a317ee2fd45fd834b86960eea2aacbf717ea29945f8448f8a3e168c5908a5d129222942e9848f17ee121c5fa448f891e121c61782a5181d123e6068281854a30b2084c9b70211096e0ee81a106ba147c5e9959307c62df458c8b5516e62d8c51789430501042612d810908eb07745cc431d947a30a212dc1091669082e7668891126224fc46c41098796042410581fd063a07746b5835d04b611d46808e271c7e38f477e894312662624a9b4475ab2607740948475091e3bf415189430be62642247ce31044638a223ace5d1c92088e28f822284b707740d081fd04b6389c71f85f515dd096e0fe87d903ba068423a825b132207b467f425b84b607f223ace5d1bde34343c1889107260aec48c431d841604240fe831d186230e46178c09112224c41e5893f1dfa30ea18ec20b021207f41e58b25182e0c7477e82a517ed0c7618e82a517f10c764a1893311220a944c8428b8a3e2632105c10906ba2ce40ee820b0c160a446b5420b84161aac14589ef0dd10a2e0fe8d6b1cb6342412dce2f03423bf44a18a2f1bd9085618e86ce8417292c0d081fd04b65634ac981670742037c6b586c70f0a0e6c16587b7128625144a38949100e216c4528215048e3a5c153828b0572390c7168e39041611d419342159102341c10a8cfe84b7292c0fe81a104b61554ac383890d8e0b2c3db8943129220e42fa88a5217e028c3c98d0719fe280c247944d19f51b1e72b82a71a19155612d81010d8e096c52581a10aaa250c3c98d0719fe123c44085e88f2728bc1538dea8beb34045178de48aab292c3c985550be91b1e5258371034238cc71f8def1cae343472483930576123c36382470a3e174c47290b90235096e1b881a11ada354466b8d631ac235a43c289670576407c4a188390686096c85f45498b4615225a0c2a9182d2ce60848b3917e60a8c6044b3982122ca615482af17e12c9660c82a518092b261548ac8964330141518c188c27076c9f0410994ea1efc07a816502be02cc084435d859a184c0fe835d162303d453a810e947b318c3678c749323300c0ee8d0a8c272644590857106ba28f428e861328e528f65888b2108d255544c88cd31972264451e4b2193224f8258fcbeb03ba329a58ec43d19b50d861b0938c86bb0d745cc4b19966e07745ce4b158d9e3092588cc831323076ca018571038e2c545cc8b1113222c6471086191c5d2c6ea1b8718962314745884b1983b6342258acb1503b6396258bcb07146e)))) (q (q (ReplayFast.packedGroup 6 0x1434078817b0bc601c404f8a2281e316fc0b494c1035214d425585130b2a1e1c286865b0ef2182421e809f2b15035e0258b5f017a033c01a804d03820d1c7098345028255bc16c804b04ce035c0be814f02ce03c45c482bb06563cf20bec8a10399035e025804d006a0b6406780bd0b8a1fb4ab780d709ca14742a083eb02fa5634a5b943b0b462ed434a8459175505f62e287ed09ca1dec5c4875b28764e5208cc1d102130aec19588de81e32e345128f4d16f9033e026804b02f902f60258bde80fb196c490404d809a012c23a404d966a012e025807d1a1e00d4026830711320d7446b8dc701da535c12a83a90b823d540a288f502be1e240d48387059e0d8c08e872714121c3c26f8189136101360258899006a235c05e804d052102f601a88d7009622640268d6a80fb0f2c025404d83ba2b22025c04b006a013c03e804d017a2c446f383751c91013603e804b006a168c02680bd019e15f45888ded2b1a0cfc0b380ed058a05140168085032a14742a0829f0ba6239449f8e2f1dfa35aa067c0bd009a01f4025803511ae2c44611958d185e037c5f98281181102f603e81dd006a235c5948889184d01360268e5a80fb00d402788d700fa033a027d58b01e203b40a281690a6a27e4027407d80fa02f408481a1162207f47178d6b0a5e3422084c03511ae01f461b40bd9cb601f6025803511ae0d741c5804d0eb61b3c4a2894703ba21c4404807d03fa0aec1958303017a2fc4142828317ee27ec5fa40bd854a305a03ec1dd0eb61efc0a788e3183d01360ee803511ae31ca025c03506ba217402581fd009a042403e8d9b1d9e38046308eab1a6e06842aa407d806a0d7402681090ef601f402581fd10ba02f40de839b0232309c5298cf703420d7401a804b03fa0dcc2bd8783128624cc74b879705721a1470989cd157d04661b9857b0eb61b3c4a189330f2e1e5434287310ee2077c5178d29023234420efc1a1218a315c2458c40837b00d442e835d009607f4026807d021202f425c8e0b06e615ec3c182bb072631cc6a48eb90342091c74b887f11ce24f43cb87950d0a1cc43b88aed1d0102f61b98dad017a356c0d083730af61e0c15d83970d9e33844a18933068609743cb41198a4606f205ec5a309ca15ec607825b1286252449988a50f2e1e5434287310ee22bb4605404d8b261ba4ac6833f02ce158c0768239058a2b3c0168145010a013203ec03500fa02f476681098b7e05a429a84ab0a26529402789e31fbd02f601a835d009601f46d581fd10ba3b8c6388e0903420e6c3c282bb0d9e250c74b8d4680fb01f405e40cf8212391203ec03500fa10dc25c835d009607f442e80cf1cb60e6c53487b5128637b461b81a1145e3422067c85d15d101f61ae80350096171408080cf023208543f8807d03bd08563f8807d1c910466067835d006a012c08085c509ca04640efc77b0fe2172208cce5b019f2174067410983ba318203ec7870b2606a403e40cf83ba26ba05ec35d006a012c6b5835d006a012c42e8a7080fb16fcac381690a6a12ac28994a51fa20d1432d80ce8097164c14987bf14ea2c1c025856302ca057c30281830166119c026404f89562aba025c2930f7e2c1c2b08165076100d608480350cb202f45e985a30dca012c8fa804f02323a3c03e893b114a24444c085d282331b94761407d868234c2027c109006a012c32c804f017a2f4ca6b814f1b8e037c372807c817b042401a83a90b823d54a6b815f0162371ca8489be80fb147c2d18577060a01f493e8215054a2d6a03ecb7116a22b4c5b2404f821200d402586590dca226403e8bd28097535c0af83a90b823d5442e859b0232323c05e8460806b012c01a8bca809700d4025804f03fa077c0f642ed978a2dc41dd8bb683bf042401a81df0ff6562c5e9804f0096147c2d3857716de2ed45328bc2809f077c01a83e317a6013c03ec51f00fa0af65ee8bb508ee2f0a03ec35d16a62ddc5ba861916f5013e084803507c62f4c252851f03be012c2d3857706ba553cace85fd009e01f445b88b9029e060c0bf893f1182239c27c85d3079e109c4e141ed97862dbc0f68bdc83bf042401a817d9732471c08cd09b00fa057c2e3860480fb0e944cd81d102660f7c2b0817c809f0e940d487872a9e1674ace94010bfa0e140918133173e1334127873106c6204448688210579012e5ef8035821205e442e84b90652046401a804b23da52c46b18e1914ca389a025cec5006b042419481fd02f200d4025804f0416013c0848119006a012c2bb832903fa05e425c885d0a3e01f45328e2e80fb3a1c77e894312662244750404f806a04240bc947110ba3a8c75c83290bea07f2025c32902f2366c19481fd0096362c28f85f280970ca442e8d7e806b15dc08c8109065207f40bc84b910ba06bc0e3835d2a9e5674a00804b026602d44de89cf137e1814027807f0ef607341c491ed05da12ec2a48e5b14d21ed40ef89431292213451788a510263c9480090830ba6103401a807c85db359423f8d50823304240bc885d065204646ca84b906960a941768d2314ce34521a5c2a51a650466084832903fa05e425c885d0bd21b1c1768119088234a208cc10902f21b1c17685e90aee0ca40fe84b910ba0d742e2954f2802152c09180a302320dc41a58d370eb634a45308d1c869734ac1a58d208d8f) (ReplayFast.packedGroup 6 0xa440d8a9901be0eec71043b184b607746b5439b866e2af20adc60502b50a061cd802906ea0a04014825b03ba0dcc12e8dc729ae343c16680ed248618147178337010a122c4d3428185020e6e12d81dd1c290a06014837505010e262ca84d88503096c14081dd1cb50a0612d83730502096c0ee85a704b615f46b58e530712125a1c5c1dd04b50e26106804f23f10dd636b837304b50a060148a9904b607640ee82810dae32a2140c25b05020dce0ec951c8503096c0ee857d14960a7c14091f906e50a0612d81dd053e292c2be8281041a0dce52c85d284b700a4370825a86e30e0c35680510fc60edc3d187190e3a155c31586d9078a097c80d872306a21f1212dc37104b507a619a81e886e330dc01486d7168107fe3c483a7058a37140ff8a450d0a1ac4556803927b90da65688a1886c32b5c61b434b89ca29a2140c5bf05010cfe5c583b886732bec30543058a3a106a181c7e315490bb651f8fa085d717c43e142c581862be215cc88908ad0a562d48ab4835706ac333429395c6353209dc2cd02750a462d88646850314d42f242638f1620ca12ec6d703f9096e9f88bec817b022c2a080bd084e2094216425584aa098c8c7425587b64a5211cc689033908c604584f31035077e522810e82fb022c29d881b0222025c060816303be065208eccd514aa331a03bc1d918d500a603b80291a1103de71d83c31c290136317874e805301dc5cc807701ee0134014835d0b8a04743c7825b0d260954118808b0a76238435f898902fa173411c938927261c44216417d91c2262435f853b011605f49d093a704ba1c44099881b022210ac03880b084634f2411888e123f108c61a08939114624ec45286930462124422c8a3b0b52028cab78ca084ab096c08e8077009a00a41ae8281050647b412a428381160a4212ac35d0052013403b811d0f061e3c2bd825b068224c449b88bb04aa0a0422c808b195239140d1828305230504a3b8541157a065426983368507262471d84a50f010a0612a93c9041a49ca12ec53b011606740ca816f066d047603b811d1cb105f635d87f304a64e9429a825c823b096c08e8077009a00a416c954f2802085409180a302fa4f2212dc07701ee388208ec07701ee388412d8e5900ee03dc02680290b8a0b64aa7940123da048c051811d0fc638ec40887312a321a1472282678af2129426688bd1146293212dc0f700ee388412d8e5884bb1afc4c493ba84b700a403b804d05b2500405180f723da095450885790ba6239c44f85791ca61a443698e2e82fb05f471d42558b4616a465142538d26293a03bc1db055e01da11cc6bb0fe64eea118c4910af20f0c4ad8551089d0856aa7940103bf0ce44de417d8af212441e1852502fa239c2e985510a9e16d20bec89f1172154a0b3c7371d4105264de954e823b500405a954f02660e142ce8787034e170c08e87a911e210f4ab38572823b553ca0089bd00fe04cc2ce8787034e026c2b984b70c061c944088711021e0fa4585854481ef03dc5cc80f70052132207bc04d0192426c31e81330b36118421c802d00fe0442078c53527d1035e9be9327089a46b2067c161058902f60458533084e0f9c0a240778052320a026c04d00522bda026c0290c25012e0298cb0806b00d464681d9183500d60ed81dd17c500a605e83a90b82012c01a80770052013203bc0f1017a170401a835d0b8a01dc16c81490b2e050437484df09b612b4871854680ef02f432c80bd019e1704418811d01f200d407b814500ee0d740788d0f167e527426f40cf82ce01de05e80350b2a03c403b8dc701ee03e40a2861d09b605f4ac74077806a012c05e80f1019e1cfc4ab859501b20d7408e80f701f2051430e84df09b60ed43a38741095e15bc2b580dd141201dc9fc80d7008a003437c91af1a89035e05e8a0901ba4fe41ae803509be01dc06b86f91cf904766e380bc81e3033c05e804b006a371c10a8add2ade00d40678541009650ec02580cf006a150405e80f1042a14d45e98b011b8e077c118835d070e0472118c51d24ee168c2e988e52832037c2628a090d821c3c0ab84071cde27ec732421581e202f401a85350b820ea40968dc71602033c3c481a90b8a151c07b82152ade165c374866d278e012459f843d13723d1432e8230842b00d42a080cf009650ec06780f124ee00d4025853517a6168c28e85d311ca2304078804b0b8a02f401a85470eae14d45e985a30a821474a6b814f09fa205c1e88b2a83bf17144ab86bb0fe60d82078c0bd1b8e033c2e08789006a06a42ca80f100a21f8c56080dd098a1a9432a81bd8cfe26e2078c0f100962db2078c04b017a033c5808dc70b820ea409686e5037a1cfc01a8535017a371c07c83b5019e012c4ab85351a1e2cfc07841bd8e7e255c5048295134d05f62578738823b535c1d487890352047466c416786ba0e1c05e85c50fe60b3a078cb010a822cac06bd3f9080d02f6067803501ae012c5e9814901e249dc1ae83690b7e05a4a608757017a059c4d182530bde250c499879705d6121c0ee8b2c82cf033c01a80d700962f4c0a480f124ee0d741b485bf02d253043ab85350956144c1e780bd0b4e562c06f958707c60e2417687b51286251c49988090f2e0bac24086cd08f62d92078c03501ae012c5e980cf0b7e05a4a6085350956144c0d487870b2a)) (q (ReplayFast.packedGroup 6 0x1440ee81db00de16f4083865927c101be66390d118c100d601887dd00123b3432c83ba806300243e5803100de014405589cb0d2e16f401a88112a321fe443182de80df1f2c1818e45139604ea018c7cb00de02ac0ec8051006225c43558345107607ba0ecc2cd0f9601bc54c81d9070e0d84167826683b31f2c03780ab0b7a03241a98345218e1f1436c876907da118a037c7cb015619642de806f00a22bdc083c81106ea5462037c0ab0cb22bf44bf81d906c2238432c8afd03b20d843e5921d1bda0aec4e58a8901c60e640d183d9059a17442e789890d7e38ec1a5829f0786080c684835b018e0e0408383072832453c4fd82290d824ae43b7806e84070b3435f83d90f96272c544836f048e080c45489fb0d82431c1a2830e869714ec9bc430f87b2173c14f83c3060e41fc08d43078786227445b84512a66133a101c5d121823a5a055c0091c8901de0ed8b1e8013171405582ed0406002444c80770fbe2bda03bc0ab0406226454d800900ed0a0e1a38994840702ac00485a30f96173c2e882030fbe1f5c0ee81db163e31bc0fe84c501ba371ca6b8d0f0eae1b0406f814f18aa381c14188e2840700241018af684bb129418883c3143e22a2101c0ab0b8a1f2c54b82ec837b21e40c940ab837a002457a85cf037a1f2c183820314da023c47582cd001238ec61b8373057207f412e832901ea38bc524881b01560c3c70a4203837a002457a820286530d2c72d41cd87d646ec03881cc840706f43e583070652165439e85d11b8229243e581f9001a080ca9885f70bf20d32194c00909ca0ca48f68e3b186e12943e583070b321aac3d0800906e62c443988035125222fc42090bf0146118a194c307037a1f2c1948a4907061d6435685012b221c6438e90470dd90ca600481bd186e38ec04785a31cb61e146e085cb1c5d00d60fe8034860f17140de882886072b846e0420d87da1c620dec1bd03b606f40ec8009186d06f61d981bd041a0ce4654420d8f960c0c1068eef19510c0e1b881bc841b08346878ca8841b06f41068307195108360de80090f9630dc1818c9f09960832181c00906062bfa187c4a507a2114492f918c860717442e787cb1a1238ec71093e123ee131406e8dc729ae20dc3ab86c101be053c7da428390e621d440488c51f61083670b8c9f19fe389c6dc84c529ae47dc3ab814f14e506f60048361037a0f2c13341bd80120d840ee800906c21f2c0de8eef04cd06f6004836104ce06f41ec85a309ca1f2c0fe85c10752131406e8d0f059a3d540e893d30eae1b044bf814f01be03b44fd8145073622ac14f820d148106f6004836109ca1f2c2e2859f037a099e0ec8afc837b1e240d485c10752131406e8d0f27a63f9c59f86d9037900261338009275a554c3e58a8e84cf0a0c0e3826700121f2ca8c869b0ff20e2c408428384ce002418182830fae33543eb954f0266048ca0080a32b3a1f2c3fc95190d0a204439881fd139e0c3c6ae8d8110da363a187c7d70f9620443fc859d0e7a54643428731011e382caa781232802028c16d82a510d628cc695428399520024aa781332b3a26fca0089bd00fe043a13dc85708a5099e00482d900121f2c3fc95190d0a204439894012a9e028c091827b03b6388427291ed04ce38ea13dc0092a9e048c18187cb2a32500405190d10b3a1cf43fc868510221cc465c8c7709ca51cc1338ca080131714414800904f60324501400984f600241418afc853f38543ee8e7e850713942e285eb08d2151455586bf0506076c4c442838ba24de213dc3d906061f2c14f87dd061e39fc1418ec3077607f4a6b84c51a1e053c3ab8e0904f6502c471430f942e124429187dd08620f441dd94d711ae371c0a78ec301be0c3a14fc29f05060f64181897f06522bf472c83031512038c0d184310af2168c3e587831c76129454184bd0ffe24c442488a9072a27ec6f686c105d60e8c3e389890aae22344418d08850715c4141432987b2121c54487cb03fa037446b835515ce343c6e386c11a12262435f8ded01be27ec123836f218242f41c982bb10fe22ba14fc3b115fa0f641818a89053e25fc0718e5909ca08342bc8e1507a211ec454889f11720ca471d88a72ade3424051869311a90ec63e594d7098a037446b8dc7029e1d5c360897f01be0a7c1d843b790f2206a1d8c5a30762231c40489fb09020f4470643b195be168c27e827b07a23842194c4a50786141ca54430387620ca43e58303119e554c5474303870a0cec36e83030c9e1c6a194c3b706520eee0ed8afc876f0edc3e943b988622a0c44e8a42876f0ec43e595630ac6155c371897f07621f2cab1855727b60cec36e87150ac20ca41ec8487076e050427043b78e2a233c27285c523da26241db808b0db6206c088916d0e3203cc114884f016226f4965831b103a1df21dbc4e5089615149af83d127910ec65078a3f0f96546434d83851e0a2044194838b89ca17142e1837585b2555416fc62f0b3a069c3a99457087a007c01382de85031acc146425b85961c4a085c39f0492022c067828102150846014837504b5042e085829704220ef2140c0f301de022c2a081452b1e137c216816f2b36191402c425b8502076412d4281876200a4140808b071632a46e394d7022203b40618604876317141d8838b1cb638bc1db87f10202512c72943b78502) (q (ReplayFast.packedGroup 6 0x241ce82e7004614fc42f8edf18e60d2c36b82ad1b59008e004839d0b1e008c63983210697075c66a43219dbe3b3c3de86d70bfe0fac0808dad1d023ae4578831187a212349a8402380120e0c1ce80230706163c3f294110f4a1a8cac8832129ca1ff2173c311069505c6613817105cd0d3666381d718c10d2e15a8339999e075c635431180120e742c787bd254a1b5c2ff833907d61eac3bd834b0faa0a04188434b8f5604043bd8e7d1c0e36a475a9249243d0ce676482ad1b350c463d5810107220ce41a58311055a362a188c6c327fe0f444a3936d10121d6c1888df686970ab46bb43399d3a39f47038da902b23ad2183c1d719050bb60048305073a0c1c176430f80120e748f984d4860f47cc6a282ad19c10c16004839d283a266417643038d5627ba176cc8303ae3002133c06f17a6562c133958685bf00246748d41112234b216dc7bb04121daa131c7ed0fe6279c3b986d904c50b6653c830505b22a04206933285b31064a7042d580121afc4dd931284c7208c28b424f80122aca0f6c0091cf506fe126825e834f01bc5e989a103b902ee0048e0480f31f44367406f80de55640ee406f96f201bc05d81a703ba01bc3e580bb00f2076c0f881ed0d6e0b64aa79401102254643fc812301461cc43428b9917be093c64c8cc5198232c40df82da849f1e145e58bb517522f0c252857f1129076e5cc8bdf0faa2f6203cc1ed03ba01bc05d87cb00f2069e5ee8b990fa22f7a08cc119034e1f6c3e88ede834f394c3e68e5a82333b7477187d51cb102ee03787cb03ba16441e44079873e069c1c282d92a9e56744089519026618bc3a982c71186093c01685e1031e3e0a037c1dd03da25444c1806f173201e45c48bdf169a16ec1d2811880f307b44c182d480df07744a892a517322d342d781a303ba07b41cf81db17ba260c037859100f2050429f88a701762d7c5da8bc306821614218893110f6128c26d407983da07741cf81db17ba098c1c785af0346260c0378591179625ec2528581126224fc43d87b7085e1b0403c8b5f05be2ed484d90dd178611b4ab042df88622f0a131c98317bd02ee29f814104c501e60d3838124c202ec03c4263a9be1584a1241db8b22069c1c282d9283a076c3f4892504c6204452f951885ab2e2431f8bde859f1cdc2c0829e8597002469f42bd801233220f6c1dd2ab207b45bc429f9e9a1e5213dc0091bb1099e1a28b868407295c49841ed97322dbc0f688a715b507b61018b9904ce2f7c3e8878f03da2f2a133c1dd0b221d840fe42478012368a111c0090e7508562c08737117224cc3fb84d1088619f2108c68f0d1a33f2101cb6f17ba07740fe8b99283a2b6a0fecb6f17320ab45ec41ef80123af20eec00917a9076e3f487f883b3002472640cd9202545a03bc0091c5500a676b8009848e07740ec8009005201dc46e821480ef091c004821103ba2cd40ed807703fa00241088029019a2f4c45393cd03de2d9c5b48b650a3e11da0f7c077001200a49e688a703de076c2bd81fd048e08440668bd30b46080c5dd8baf13020a7c3668efd0862299406f89472b1a20245c2847905760cac2768f3c840701dc0048029070207bc0ed81fd042203345e98891044624c4091893f278a263c77e85570dd22e0a0f7c1db00ee07f41238009042200a40668bd303ba07bc59b88a7279a2f3449a826683b7091c004821103ba2cd413d8009042212740048211005203344538911279a50a45e985a303de17144a18949117222942e989a31302553c4af84a5040501de1238009042200a40668bd30b46076c0f785c5166601dc5a788a7279a50a45a38b430a3e29945a2429f83de00245e68b6905aa2eba13ac2cb053d084e1a281d083b3076459a407984920e7c46193fb042601e42508274853f35a43618d608517214c38b427b801208445ef81ef84f600241ae8789042a0ea40f781fd1b8a22646e3856b1ea2241a13dc009042207bc004828b04f600a40f788dd03f909ee0f7827a85172c9c0ee8b7284f72dcc0ed8b3c84cf168c004828a82a71d740a987988407048c70741ef83de080a123c00904222e620f7c1ef0dca08560ec891283df07bc0048211019a080c1c081c1279a244415e8bca84070024108890683df002401441d980120842055c653064500260558008837f4ff490c4009801220b209dc48f18c1041e2a68bde815702ac0048b98815702ac00487cb0d72002426440ab80122742047c755238606fa03bcb3b03b62d8a037c7850f063b8a01ad55300690146ac894b2806319fc2b9400980a21f5c01880091d9e07740ed8c7302f23352028c5c5006220a43e582ed00a23c141a287f9186e0024722958706e5014601880090b8a20a40288dc12aaa30dc09d8e4507c60dca028c0090062023c72285c510520bb472d8051186e2bdc0d095872b16013c1f195931c5e0d141a880df1c7635ac6f686cd13f622a441c8a2f217e2924051941e80a317442e780090062023c72285c510521f2c408951905b20854a00954f0e621a1471d80f70146048c13d403180de01443ef85c5006228640ee955318d501be01880510fbe002476485c514321f2c32c803500ed014602880310b8a2864aa980091c8a196457b40518062002472286590b8a28643e58af7006b4eb45474031806200243e5803500a20ce43fc861280a3) (ReplayFast.packedGroup 6 0x562c06f8a2d0f961f342ee858f1cb109c621885b10afe42d436f41eba3e618046ca4183a54a47cc37786591b8e535c57980ed02be1c0c0c185430c6e10aa0c1d1f31aee19648f981831b360f446c5418383d6371c8f980ed29ae056c32c8af3030612346c5418382be1ef48f98d7f2136261c0598183234a0c4c90341eb8dde0c3c8f98dab03d6124c21f94d723e61bbc187865915e64a942dd868d04e24d3c4ce8d9107a2360a138c3a901d6539450493c7167e1ad20f5d1f30cb2371c06f94d7029e124c377830f03d60f0c6b5868d0afe283449c88a32952362a0f5cd9d151636320b8d1f31b5902a61b591f309260f0c21882710b0e06bc0d084d301be371ca97814f2b16008c0b8889d116e1144a5480a9014e1a14343868b09aa1e149ff86c30b62250c4a387ff03d6202425384a908f20f4c1ea879889ab36bc6cf858f29ee12942908a3882e324fc460872f02e2367a269ca2d23e6124c1e1843104e2134c6d7865929ae36740a788b489a728b48f986ef061e36b2268d1f31afd000615f8001297908e6082823880e73c9c0398fec899f0b2c0fc827a899b2fd43478c4e8997289c63d868f197513265238cb6897b2ffc5188c4a848b01bc5e94055857e01bc09f837d0ae255545e988271f7e05bc02a8323032614ec12244bb873a1fca245c3ed157d115e0ec83c58552091a1b1c37b06c618544a780c309150d761ae83c503ae115a25cc0c31f4d12de9728227256912b690a94b2893b076424bc159092b075c15e449193ba1be437d870527550dce1b9868d0709123e6aa871689170d1c7a04487830a22ca241d37326b2412c999421980fe086223bc40d08ed12061cf877512dd0026004868088ff002455c447d80122a521cec009073911ee00489ba800f00240034477801229fa23ac00917ad0cb6004832c88db00245e04469801235e2233c00919bd11660048da488af0024634445380123a0a227c0091d31110e004852888830024296443d80121f8221bc0091ab1106e0048de887d3002471b43e38012364a1efc0091a690f6e0048e4087b3002476341e1801207820f1c00903c50f2e0048cb48793002465243c58012393a1ddc0091c390ec60048dbe83cb00240f243a3801231fa1cdc0091a4d0e660048d1887270024682438f801230d21c5c00918b50e160048d7a86eb00246cc4373801236821b8c0091b0d0dbe0048d6686cf00247684361801232fa1afc0091d610d760048cca86a70024728434d801233321a5c0091b4d0d0e0048d42866355bc0a080cf0a7e02d4269870303290cae0a3874b09b90c8604b810520d10c1e29b847c860b1bbc24986910d764ca2173ca7716450b3e3c5878d04bd0a7e316866e84ff0d1429541df80d60fba0b8c5ab094a14841e884f882b3002463341298046076208cc1a10b0e0ee2071c5850f0616bc0d184311dfa250c4a389490ffe202442380e282170a946a74023855e008a074c0711cc1008e004810b00463b3c69b8c611d8e075c0b88cc68047002408c82b503be042c01180e902b247cc09482a91b5504a613f94d702be371c4df808523e616ec95287bd133a04a454b8e071d7e1f2c458427f8b121e0c2dd92a50342352476f8e0b15320cac15d8eb9133a3a8c7628431150621941af415982b20d2c2dc85890f0606844ce81d7199e33144ae94832a5a129428e8cb91982574c49440e998d630046398a990b721f9c4ce8c4d03e2315c26b8c5d01d2310212ec08b0ce9085644c8aa08417102c9e441df8012042c60f8ceb1bbe37640eb8c9102e31ef4a6b84951b8d04a63f3860f0b49042e15a8009021604666338d3f03ae332436b8acc8217008c0858c1f1bae33ac6ee8ddb034216b454c85891b9a075c64892a50b7647cc6da899d1a9e374c5518dd481c716b436586cd01c6120a085c023021634dc6008d47060e1f4495285bb23e633dc4ce827e8217046454c8129069a2a6409483670f0a16b4105853f0b1626742f085610f9608545f68c4d18e2315c0d1858508620aa460b8171019e042c620844b06620f44242934b25e2077c498893f10f6139c3b241df83be1e5210ac1d71532056410a8589034216b41c88785198232e4218825d019e042c658844b06620f44242934b25e20a7c498893f10f6139c3da429f8b121bac0efced30e621a1426e89610316077a12ec589034216b41b387ab0f0a1dec08e8c9912860cac15d875b053e20e449987ff1e7a1cc427484dd26f6048c78e81b6842b075c1548c8a84172a64094820b0fa2334c0eb8c70841716b43c2820b18ba2fb46268c7118ae16042528891034655aa105c1590b1206842d6878503ae33146608cb9094a55ac448415983ae334a094c7ab0dae16ec4ce81291d763b346cd8855041504a62dd899d254a056495283670252317461382cf18e105663e587d103e20b9a094c1a10b5a4a940ac94910aea097413f8d5b1bee37fc6fe8efd0252129410a894284ff06841b383910f0a0cac15d875b0d9e409c4a189451b2a0d0c438827e84bb16b47508e091b563adc5518ec282b314742a182e70b1205646ad8df71be637fc6fe86cd025209720acc32b0576409c6ca8e751d4a056474742e79d4238246d58eb702b239fa08cc7ab0fd6046463582e705db075c66742e78f564a9436b877b1c0e36a40808eb524923d7a011c30505da))))) (q (q (q (ReplayFast.packedGroup 6 0x423ca484095812a03e658881dc812b260c2dd858d0bbe0fcc17880f9012a214c10a409587e60e9404a8157039a1c5c2df86ab03a256e4a6f87ec812b025425f81eb25e10bc61d293c305e10d7e1118ad885e32c441788bd307e6112c014878f06d2371c3c782230ef61fb49b883d106bd085610a957b226e100496f442b86fe10aa251c4f323a647641fc91e288571fa4782428788560a1c0d24429977e0a22187c4dd232a11148cb428988520a240d241ed878606920f5c41908024bd20d2c1a51d0207ac70a41a597524f241d481ed034a47cc4c585071cfa35dca418b0102be183c1518d1083d707b49e48ba9034a47cc73e8d7703d6399454c82a51a2107ae0f68ba9279216ec18781eb188206844ce8e751cde07b49528df3034a39f44cc8e7f0b0a47cc6bb87851dfa16c4366843112861ffc36f84a31cf214e455741eb83da2ea49e481a51cfa266473f91f31aee0c3c9ea8d11068207ac498430f83da1eac3e5830f0b1e245c9e444df89be1384901841924091386209840d2419135e270923f246a0fe491c4459a7aa069a20ec705275d0ee65a58b4c871b043c5994373874e543a1b1c783086252d444641658f120592156c37308b105e62c484d6821304245e941718fd21072085cb7902e2042c3e5847b023226220b8c10b02e211ec4d288f313110466a358022821704644c4847b12ba13a460f8b7902f2032431e810b160e0444099870282174f540858cea82f311ec9ea8a05126237342c881a31bba37542c087832a9620043a48dd282e311ec4c4811912ba25dc0bc83630b22220c67585911b9a376c6ea949f0a8605c46e4417988f6262408c895d12ee068c6ed8ddd1baa16042c6954b00460324441880119d612942d7868f2abe10bc230411988f604648f98b788233353c23d8ddd1baa16043c18119183e16440d3888302f221742ff87bd19d620046e68dc907d6374c34983d10786121482d83b8823304646ed82ad131104664c4847b1bba1e0c6ea838d0f9623cc3c881f12a5a19646e48dd31b9a20042428118871b06bc4c4847b0b76148c6e689770046196429c958b02d2374c6ef812b01be1b3477e85b10862144c1c689468a4711ec4c484e912ba06bc2c689772922147e29c802289d3075c4c4436383ae307a162cddb1dba1cdc75f427999aa075c63941ff8a720652050c2c50f120e9c6e28a45049207fc13c837b14d6028427483628a1b01dc0eb836086c7006c1b14507a9ae01b46e34501849235c45824243a53e090c892402981fe00a2178c5bf05e1015619a805489fb195c41144f389e6475c1fa91dc89e7102c1ff91d089db01fc24344eb9dbe492470344e99f0e043a270c4e108160ffc91944e78ea231c223fc5fb2b5d11ae2a18a03011608e4087441f8b1e0e721c7ca15296508de119823725c90d4e1a9823304824a6a1a9d30d046e499a147c39f2881038614780e0864f1944aba430f9cfe1f4474042d588fe1bc437986f7275d0a9e15382d527060fd499f42d587fe0fe499742a7a6aa4c842059366842b4b8497883fb22750596414800281ff0e740ee40f590521fb416a4009801203d4153400981ea0c3c07f816506aa08540048023064d002610a86ef02ca03d41ce87cf0fde013c004810108f61afc9df4215842a02a429d8ae4864f0dbc1dd835307b623bc1c742158dde03d42354165873a1bbc10a40ff8196280c05440f581ea1b5c16540f5873a1bbc44c87cf01ea0c3c40c87bf01520acc1a983db2b1a05940af841b150e0eec0598ab680eb01d419380ff254509d620f952684b7096c13a8e568257156409544bf8802380a203d1fd0362464a170c4eb09da4912144c4bf080e0a2417044e1a47e48ec1fa923689bf441c885840b221913769739303088e466226cce891bea1d6c74944d78d1a1ebc4d944d5891a124c65944d39b161b0c6d644d198c239140eb8cc6897f101c25f840d07ea456225fd14908024c6a254ce53055635aa253c0092a4511fe9db93b10dfa4e42235c39d14321fcc15c82150ef600240808223278111466e380ed11fd096e13a825b1ad910ee2ad892a87ab008c4c4420ba7264ecc105934687a71634338856308c10e5e2ad892e80c332747128d5f1c36385c48d8de080a7014c19780612615092e3328e528143092c05b80a1087627621b5c58f0d510c4e15a831185620e4a187c39d00510a9e1538467055a0e4a153c2a705660dba054c6ef01520c3c53a847c861f0c3c377831115520402188c30f01520c44554847e86230c3c05486ef073a1fbc3e781a523064d142069390861f226437780a9073a2a82182c6c515e102a615580a884e329a41948e4884d712342498e1683d724fc77e8e6e834b06940f641e18bc228d42ed413d8f7a16ec2c889bd027a26fc37341a59c2a0ab405441838b7614f20b8c3c3060902a60c18171030647cc377810103d61ef495285bb0152163442e87c111b6552c3e583eb1b161dec3618d9b094a0c446a98c0b0eb606842c1938f08d64db2054c4d123e602a49528d5a8153060c8f986ef0202362c13884310b621b0c244839703d615fc0e387d50e5e0acc5168943128e037c49988092b16283423c805d01521b7c0d081a503c209ac07240a983d61ef48f98cdd1b3a12fc2c78c130bfe02a46ba42718d8612241cb81eb23e616ec1388d650a72) (ReplayFast.packedGroup 6 0x13bc0118053038a04aca9384e907aa1afc15ac2b505da4cb41fb937885db0ff41fa9338856b4d7c98f838326a509ce1ff83f92659071624380270cea01845e8952709a2071473581ad04e607e60fc8dc084e7341c6868cff0d8607ac9b141ada52649ec1fb927080a7064413194830b72217c277801301160b7426a899d07aa1afc33a806127024cf41c1939a8027098c0c281910026022c068401381160644131801329060cd403f808509be0b7426a81852a4e04ac9ec805300c312340308c6a80a716e44ce94830cea217c24184e100a6291425481d7056a31aa029c4e10cea043402983bd03ae1aec72c91e90422296c20c8e4280c30bb429240538cea31ac0298fe7167e1ad424682b517ca396447b8c2c80a719d424681c5056a30ca009c08b09de06440c282632a4e13b419a807f010a137c16e84d50316178409587cb27b21c0c0d6852304e60efc33a8711090e1484029831f055e1dec1388e590026018218fcc0103ae39646818cd71c5e01840718d0c84e71f2c29384f3077a27ac1e1837b0e2e09cc1d5831e89e7149c24384f28a4f1dec29381d7027631ac2468ac68a4f1dec1388ac70a4b123472945238bc23f4ca6485230a4a149c24393f5040a088a293c5e10f9613ca292c12b0bc2009c1de89eb06f6434ca4f45238bc21f2c09585570b1e078438684f30a430ef44f593d689e713cc285c1d7055e3002279ce591cb613446848e21150e37b2277c191030a022c068826289db022c1318185032213b4068c5b702560344aa144ed85ba32a4131819102560cd403f808b09be0b7426a8263030a06440c593d90bc213b415a8cce89db13a4270952709da0efca64871109de021c65c44ef877a041414d8c8689db138424184ed2632102c9a544ed87f20ffc99244e98b16136a270c4d10832331226fc4d704c6064403f81850316537c2b0942b0fea02ca26bc2dd0772135613181a7078b062c2c893c5068e472c0c880b5025613b216ec18b0322061413182dd0b7607441d283c509970aa45b7449986d2176a1e2c18b032206141318b9905bb16ec0e8834f2a5e02144df812b0241098e131808b03b9098e00d81dc82eb11fc186401b873a006c0c2819105ba098c00d839d243a20a4ac9818b02ea01fc19a81d9057a075c0ac835b07122f4426786bf08f64a9a1c4c0b128ed0b7600d833503b2008c1ad84be84471264500824b07064ad410f927080370cdc0ee84c906b60e7403f8085011606140c8837b00360e2405695270446535c24e401b83220774045807f09920dec0ec801b073a0b7426580ad2a4e088c30883c4844720a43f6877b04464dc49d483f72691132e0ee807f09921c0c1de81d906b6043407684968993076425fc2af0595110615381d8882307ac9b843f387e611021f0c3f307c1069620881a4891b19940d2441388260692207c40f0349121624681a488ef12140d2440d881a0692205c40b0349105e20b81a4883314840d24405880a0692201c4030349100620081a487ff0ffc0d243fd87fa06921fdc3fb03490fe61fc81a487ef0fdc0d243f587ea069220ac4190349092e20a81a4838b092c0e2428ba85a0a2a031c64b00c501561758054806f00dc23b4001866a000209ec13302790cae2ca832a85930b2475741658f0e059218cc653053d005600a8318894752841ce4225844a0e72243d4050739047e285811e885710ac07f436b86d603fa233c9990739107e1cf8ab0862b16b436f42cf830e149a107c2cf1371018e0318315041d10263f387fc87e33ae43e88eb68717549ca8682d8870710240d242e18b0216241c542a7855e0aa423342819662075c5c8426b81fe1fb2125c2e1248213d49ce41c5a4764d6427793668357132c26441378512055c38d4053948a0a6a013c027097e0e74a0e808b0cea107caa59527050206941259551056a040412d826b0389009e25f839d283a022c33a841f2a96549c09b83830502069403f8085049602a4aa893d50786009c0d5877b054e09c409d8023026a185c0298191030e0bbc9ec84d707e2121c2b0879b0bbd121e4ba83210392128a1f8c4d5065e186a029c08b0cea069403f812b090e075c02943c3877a2914086424b897e0a0409b839d283a3a74aa893d5083e552c04581a52a4e19d41f88c6b254a0bb471c8e2d04960f0c242932687e31dec27582a687130ef41f84137897e107c1ce899d0a7e021403f85610bc20e2419584db0e8e1e6c103813714f5134e04f810c860b27f418284d2897f12fc16c84df09c2209408744e1883e552c1ce44df897e0e74a0e8493884e124a25fc10f073a507420f954b097d085610a81a4897f150c34e842d8cea0a22010c0270042040a16cc2d9085a0692249c1a50cea0b6222ec4930349108e21186748897112477543d1834a137c491889a86d3107c2c781dc85e3075c613429783ba0e7450c428b9fd6248414b41eb87a206920e6d4af051504b609683ea81f3022c40d854301e6563a04ac10717a501ee04a845d00f6524407c407b80f606942a180f8825b39847ca9422812b01ec0d28b1113de236c0ee407b874a01ec07c858d0b7604b4a48407b962207742c685bb29220e940e8818716220254ac38bd3130601ec0e68107047e0eb48b083d1171d07361f983a503990256588809503b90736ac3844a812b16342dd8095074a)) (q (ReplayFast.packedGroup 6 0xfe497e4077875a084a00cc3a12b0e01dc09e801880ef0ae40ee40198252077200ac077002a0df4102401580ee0064099811b018e047c102953d027e005405a885906ae0b0430b8703286a06f40874019840a04cc03b837d03de006c09f93db002a006408785590fea29120f7c11b088104ce03b82eb0a5d01de08d82cb055e00a43c7847b03de046c063811f07920fa41ed839300ee068c14a8581094a0d8c1dd909b0c7a04cc3d9421387664bf2102c11f093907be0638128830b04440878195137a057e03884268037022c00d4019a7b6155ca9e80b506fa06040c48185018e047c00c810f00da185c058815f167e20c4010415f823600a43c780c7040a0bcc16c92152b1e19ca08dc11f0dc2127206ac3ad25dd031e01481dd03b203540638247014212fa06ac0c701aa05642f882a5059503560ec811f0929031e3c786bf08f6031c297921d13ce035436c86d50e1e1c3412f81a702fa29f431a825306b62f42063c337023e12743c7847b065a1afc0d3811b06da031c13d411b8236426c31e87b3279a04ce0998a450545046e0be853725d5031e23680bb03de0aec3c786bf08f60ecc06390510f0622444988937023621a412c82ca823f07741ce85c1075206a43c48d0f2b0e535c6e3850702be03b43818213023e3f9c19e813d1639084e6e380ed29ae057c38183a92b0e0c244a98288827b04f442e81a6827b0a9c22c85bb0b22099c09e91cb278a030405a860504250b9e17382fe854f07641aa81dd16220a9a1aac45906aa07722a5c10508c619fa1d5c54b07560e0c1fe931c8a974dd499a83f526b50dde99d837726f90c4e1898366889b11342a5936107ea4df22a5c40b07f24d3a226d33b263a0ffc9944265a65a46c42268264864f0c9c996436586ca45aa1f7c3ef225d14b629693308a8f4b8497883fb227512d60e48cc48937126c9929145080a4c5a24dc49b034a0fec9a5449ba2aa0fdc8b242ff85fe4ca21f7d2b307f64af21b2c54726550c9e8b681a526f10bfe9a783fb22d10b9e17383f50802452a173d31d081a456a0e9ce450a9e074a112c71b01d20a220e9cec92ab2074c17382251d990b9e1b280b505ce0bfc0878327078b150c4128426864f3b343f4805110210b9e17380c9016a0bfc2c88883021e0a2409b807101d20fbc3f4832685ff164444187030266553c17f42e78116150c17343658b22220ca0082ff9cb20abc69c41d3aab21644441878f03a604cc0a088010d7e154406480b5137a1c0c087855300e2150c21341d383a614fc09584e883a716449e28365068a0d1c8e580b50c7a1e3caac888310021afc4648555020a0f14381808b00fe023c02d855b030e04842b084b50bbe1f2c3ca8931127e0a740fb8591278a074c1b295590a96220c24d82ff0a9a3bf46cd429d86920d14795829d19ce2a9a2adc38b056915568e580b50c7a1644441810f0aa617fc2a1813101f2040a2a9c10f04a601c4074832707dd15460888a03031a549c15a454b8a9639142a7c59111060acc69b454d8b22220c4d282af1a750cc62b8853f066255bc19b82388a9726947644549a2824bbc20693088a8f0fec20693508273164409c454587f648e21e9c0c907a514ce0eb8a6f1cb10bfe6f38e491c52328c68182ff1ac9003e0e4800f1096078a28dc51b07ea10048a9451ba2c61034991425384a64d4c8b683fb265906de0db81d70b063312281d37d081a45e2276c40b082645a21f6c3ed1cb1112e2258c0089bb16dc443895908e513362068417266912f689f840d25cd122e7f782f5242a19ca242c6230c4e4ca2240c00d24fe00fc8a2425384a64c7c200914e84a7103427641ab84a606aa225cc8303ae3422129c1d704a50fb671086931a110c3e26e844b061d0c46242845d1c2d094e25e8c010d221332108ce590422341c34782531d3905ee2f1817a841b12040814025804a14e40b783350502066a012c1dd02de0cd401294c312960c8c281819a804b0da447687ed004a05bc18880550aae156428d85130eea1db429a859f07da083438e88ed0dda17e4339402582de02b419a831100aa0da415f85570ab200947c184810eda50cc28985350916167a24bc5570ab214ca188c05506ce00242ae81e986ce11f40f48497062114de1f481ed077514cea49851085470dbc15183928a5f343c24e43b5a6024b841fc92f086132bcc18483b48a5b45c41fd93568a5707ac9a6441d8e0210720dfc4a1037d14a6168920e80f7025c03d80fc8a4f30c40f68c2c8a4707ac978407b80f603ea290c6770ce5141628291d523b60fe48f345058a0a474420791dc8a0b0fdc20191d689e745441fa916089df4cbc9aa83fb22dd13b68af83f522d9137e28286d50f4d03de07b8e2089af07ac7174385a90e0e12262c4c51c4d135629c9406898b07b470b44a9812e52240b980fc879703fca0a4385901e0c8a1c0d5270d3a043a063c381034e220c0638575153d07d61e58b11070900c6401803082a316cc20c84a502a207ac0fa8394891b11dc5da406f8b2201bc9c58bd289072ed45af869317b911a61c1917487871bbc33a848503d612349a643aba69e0fdc99440dd88d20762018d4d701ba13146e3811f00610c7e2468ec885db4e2c140c55900b247bc239426385022d1a0e2d2050362468a029c4d700270b7426a8263030a06440c5808b0026) (q (ReplayFast.packedGroup 6 0x87c00c40bb802a0d9c15580bb023644d410f91230c5a518c8bf86fb22d1046e05d801506ce002407f81dd08ea046c4e9844f0d1a0d7208dc01501fe0ab207ac01506ce08d411480f502361bd4380800d002a18b4a3192c8823702ec00a829703ba12ec96e40f5845208d400a836703ba006c088801d01961c0492b80c9802a03fc0bb40bb802a03fc040c0eb2515006e08880cb177d0066891822924ad00560ec81dd002a1b8402740158052077407f84570176006c00a86dd0192006408d87cb01e9006622b801b0dba02ec01480090d0a1c6400c82cb0d26020200cc457003603240ee801511c2006208dc36d00120774157839907460e6c2c284310f2e24e445181d702b215c4ab78141066e028c55e847708a903d64e58b1b067503260ee80150a5e033c0e0814107120d24a1a401988ae1b741d381dd002a02ec01485712ade07040a08597065a03041a38349286a0a2c2f68299075e0414a2984af0192136c14481890e22151c25e801908ee113a064c541161d02ee00d81dd002a17ac027401b80360322027c1590012125200dc0ff0f561fb40ee804f0e3a20a400d80bb0222031c000816f115a0cd413789fe8177002405d849c818f0894087404f8f56031c0eb815901fe077400d82eb0fda20a405d804f08f61b8408880c12aba1afc26792a68177077400d82eb01fe01fc08d80cf016255ba027c1dd0222030408786e1019e2914220402b82da1baa00dc04f03b20eb406384570052076401580bb03ba075c0ac88cf0036037c1ec8395108e252403c80c9855e0d0a00dc1dd03ae0564467810f1036043427e801b055e0e6c06483df08ee148a015c0f503ba006c063811f03b2075c087815902fa09ac01540f5818e07640eb815903ba23e407f88e101e9047e23e836703b200240ee82b3023e04a41a6411f80120af40ec836705660a5c01481dd026e047c1cd413786da03fc0ee8699128624cc4d681d702b2233c064953d2ade0b7a064c1dd119e03241cc41298686047e0eb88cf02b103b647d82d881bb326c40d40c780120af2027c0ff105100661cd869308a5002609e81dd162200246e394d70cb203b40ad8129023e1102004c1dd1622110400482a903b1002602781dd00120d9c08f8a93153200640e38029027a05642c481a10f062c441b784370696031c0fa87d10b6210c41ba807912861ffc25283e31dea26fc06e82dd021d047e04284b8809f07745888019005204f40ac832d0252013cac3834506a204dc154811f05263f8c1f14137803200a420d8e3b25060ec206ec01904d603740ee80ff026e2b9429d8a93010a15220a9c3f5222104de414835e81e716ac1eb84f902a613da078c5b7000214ec0b7866b13e21c4438780f10a2e5604191851512da12c40f9897281e31c3c388800102de14ec4f8866b13421fa43b687b104be082407884730ad212cc341824d0e720d5c1a8834904a20664581912703ed03c629d88d30335039622e8bd88157105c1c19119043e44aa026c04d064d021e043824b08164b8a043c4b707064c2a02ac255010e3472003c6cd18e50006055946b01564874003816f000203fc41481dd0222043c04b805501ca03c40a280f308f90396088810f012e00640998a7d00e21944106847b0415015600080ab01fe487441481dd021e00ae0998941026d000607f8019000e00046fc849c80030774055921d023601540ac80ad057e20a40b7805302ca0064003807f010a03940f48123031a197c000834506f607dc5228b17021a028c1ae802b01020b841a0816da7e61e72000c2bf0002070a08dc053049e03d2072c0530032205417a81e906f646dca10871c8157009429c853503ba0e7425d80150fd901d6339830d015500960b7802500ea066c4f984972a9609aa05ac41707fa0e0c8a1407580ea00944f9826a80eb05bc068402582de0094029894a804b05bc01295932a860b643288074804b14240bd87752866009403ad28714fa069c1c6402582de2684aa593cb032a0094893404d882e0e0c8a74007800e16dc4ce80070a7216dc02684990d7d01360728007800e07741ce804d0d7e23b43f6404d873a224c3f64007823607740268053066a046c90e839d0d7e0e3c50a8535000e1c6c0de89db0cf60a1ca5785fb058e0e7ca618074800f0e744148007273e45f42538313080a09249b4828f2865013608d8019009a07741ce86bf02ca01540f4804d023607741ce86bf243a20a490a816f016a05b41918219298604ce28d852c816b0f2c3d8862f0e39013608d804d298607740b78535276a155c28b876d095648741ce8829016a051c26d40b5873a36cc12780b4809b14d408d921d02de0c8c3b68133276a159407f81ef052e0d9c1028db30e9e01349fa82d4840b00642b881e883df046c0b7888506461db43ba80ff243a06f415f949b03872c344ed41bd9b66013438e413382de14d44a5819a823714c408d833502661afa08dc11b0a7253fa08dc53902de0bb2072c0252a95029e3f4811a80bb2ed45e183790f9a26b449c8915114624c4a0c893f0d1a1e0c2c381a108621a6424486c30b6205e49f782911dfa20d4a54887b0e1211e405383f909e20174072951307c100c63f2858f0f1216ec0d48030827f2e340f68b908267163c9c5411f886e0aec149411b8b1e070a063c37116220d8205ad30f25de) (ReplayFast.packedGroup 6 0x1cc02a86e103820eb433a871107da0eaa039c0d1068d01560a49400800f01fc0458025040a0fac0e38053000e015436080b700e60c1438b8093010f05b407880d080e7022c0298007047201fc012820507d602dc039805b01c205b2039c0550d82014c00382390536021c042820717a217dca13839f00e5021e04e808b00a6001c03f8025040a0fac05b80550d82071c2ab856102da034407880930e2e12445c580871c8503362858c86816f022c0298007047201fc012820507d6033405b805b01c308cc068c0d107fa0502068d2e107ee4bc205bc08b00fe009410283eb00a6033405b860c819b0d1c0e085670685027603f808b004a08141f58053013a00941028023016f022c01282050386158405b405580fe022c012820507d6070c2b0805300aa008c04e80b7857a051c17f409d875a0d1a02ac055004a070c102808b04ba121c03f83eb0ace1584029812903820af409e834680ab01fc0458025040a0fac0a28053000e08e40e0807f0116009410283eb0386071c02a81dd004e0a4c9fa93f71cd6460402d809d073e038418b83ab04c2112a04ecfd3064901560e08025038e1fac03f808b004a08141f581c3068a07043868053000e009410285570ac20d2405c80b705fe0cfc0a3802307da0d4a003c1c100fe022c012820507d6021408680d1013a03bc02a82b5090e033410180070289080e2b0812985fe0a540a3838e819b08140e181c70ace15942b080531a7a225c386815505fe05fc0a383230252033413b8386800f009415a84870382043406880ef0f961b0438b86850386071c003820314a23352101c53303ae080a003c1c718ae001c60b42b5821a0344077807f0116009410283eb038e0a4c12e8305028b051415a937708064d4215ac24b07fe4d720a2d39926c60ff49bf4055804a0154045807f040a0fac0e1867506890156045807f004a08141f581c3068a121c0e0808b010a0b7c08680d1013a01fc012820507d6070c38884ad056a0f549eb892d057a0152068c10d038201fc0458025040a0fac0e1856100a6040c068848706921c440a284ad056a0f54548897509163fbc8c04349804a01fc0e1808b040a0fac2b08145068b05b415ec4e109a2106471d828183ae3172068c2df01a105160a282fe81a301fc012855700a60214068861715220944115c02706fe2162068c025040a014c045802302b203440138bd10cea00ca068c0250aae0942043c41913ad009604580252a4e022c01280d129860d140cc82bd00a6021c0bf8280810f0d24043822a86930eb41208227080e30da1a2c8d30049088e9cb933b07064df2068c08b004a021403f88d32986208c06885f7016e46041114163814a29f2068c3eb02c60342012c02500a6022c0cc855f068a0d1e97992ff07ea4b8a1a2c1c1068705b41d6813c82db05b4992931907fe4cca0b6c16d26960fe49b9416d87ea102c9ac413da99204f4119822702da116c95f83f507b905b600683f524f104f69929319266e11bc7174025811604f40b683fd07ee070409583ad1c5e07ac7228025044e0cf495941b18362149a078c233048206b2004c0f1001100c60188008814f029c00443318662002219ec4dd00110ceea0980088673489400441d383a60022196c3d3001104e609c800883ff07fc0044319878a0022140c28100110c4e28f800880df01bc0044311943a0022184c4df00110c1e239800885ff13a400442f389aa002207cc0f900110bb6183800881a3034400442eb995a0022170d4ad00110b7ea15800885bb102400442d5934200220b8c17100110b3e23580088233046400442cbaa86002215ec9ab00110aee21d8008825704ac00442b9872e00220c1c183001107860f0800885674e2c00442af931600220f8c1f100110ab64aa80088557269400442a7a9be0022152c82f00110a8e4da800885330b3c00442978bfe00220cbc19700110a564be800885271d0c00442918f820022147c67100110a2e43e8008850f5564004427baa960022135c7610011099ea0e800884b354b40044255a9060022128d49f0011093e9528008849b54bc0044249a3960022123d3cb0011084ea488008841b14f4004420b90de0022102c5b7001107de2ea800883eb14fc00441f38a7200220f7c58b001107a62a1800883bb1fa400441d98fce00220e3c5b90011070e2dd80088383178400441bd8bbe00220ccc5db001105f62ec800882f7175c00441798b2200220bbc58d001105b6004813d29be022c4ce816d075a03da0b6d317075a059671784771c4105661888e9d08ee38b209ec053011604f4978814187064b7a09ec08b07fa0fdc02992e0814b029401380ea826f0dcc00441298012162c4b1411f823e04a48b7840b22f504a6209840d2705047e99f9151082a4cba08dd551001103fe5888451020103d619c8e5280bb2f6459a8bdd00ba2f7a072c4e70215032600480030f961ee2027d455001100a691b933f09ea4c6a00dd23524720fe491f401581ca2ed2004c01b00124f3426440098036077437080ff002a1aec23a8009052e0d9c0ee84bb083a4e3200dc04f03b1002600d8653002a0a5c1b3800903ba0c6422b866f2516132446789f52b120564051844f0a1a05e4014401b8036005412e81dc81770f0411f89a8803700541b381dd01ea02ec00d8111003a032c38080c9226a)))) (q (q (ReplayFast.packedGroup 6 0x1c441448191031a02140098011013e262417a82a1102a0bbc3bd82c30169027e03f818d0322010c342803903ba07640fb817b015a1dec23f80b10eee0a64304884f0e0620fc04f820e8163281c32e86e1110a205401140ad80fe06340c881f500861c340ee871103ee05ec05680b5062641543708249278a0c94503810501620a7410c40b5810a01fc17a94210542128465e88150cc20d3c4a78ac3159502b603f8043109e41cc3708703107e008c04f83591391004e0fa8685007207740fb817b0c5e1d34009945680230044056840b07ea4d92056d31f07fe4cf204dc3810511023e1ff923680234e0413993528007023c216809b000602b435d87fb002102b6044818d02f6267c008c09b0642023c00186750112063400a8011269a538c59781f303d62f4a008c0ad07f2481c00891a4815b467c008920281434d549c183f9265d026e001808903e609140fb8082800702240f9808900e6023c144818d013a000a009c09b09a655ca001c073011e022414480030d761e6c04281912a760bd418981590065000e013800329ae1faa001c0ad00e6023c14480130d0a00e403980a501121f2c00181f5032206d4013806127020f541858a2a8027009c8e28073011e02241448685007202940fb87eb02b207d40118013036a26141bd82ef022e02841a787c8815b01cc047807f05110276370954f0d75023e0b1808903ee05ec3e58003003e06a412681d100e21a741d2928909fd022604486750032010c1c540898e22022400c83cf000a0e2a044c71105b1020e0e783b880e71c4433a406997a60914034848d03d64d2c20c8bca80d307bc10983b880b31c440e04019803205b2012c49b016a126c012914707ea455a02ad0ef138a043a022c2470715009624d8401081a4c6200fc1a70771001610281f3004a014c00f80050cc60164034808d0816011402a823b001901a60f98089040a0b5401280e107710166002801f001607cc10282d5004a0ee433181f3084a0f9404482b900860bac0298205004a05a410e958b095201640348bb5061e112411792b680d34b8411792b280b346541179190801707cc09582d5040a009402c400583e6007c09582d5040a009400280692636002c02ccaaf0771002e039927103e608140cc812b07ca0164287800a80b307cc02992e5040a01640b7895904424ad2039c1f32666014c972820503320da40958247004a139477283e5001605bc4ac850f256a4cfc32482fb07e6232c48f87630e3e1c84ada933c801707cc999805325ca081416a802509ca0fcc4659507246e081427283b91696087400582f9256901a6034804500e501a646981f3040a04ac02985110a264b7c935831b04424ac2002c1f3040a007c0cc836902560b541238053004a001404480690842144431c85130f6205fc03982f504c625dc90584c126bd01ce004903e80d302240f982b900860bac102802501a2562c2548bb501ae11141bb401d849e0ee2002c1f3003e0ae402182eb0256081416a8053004a000400b808d2a8a0cf48348045000a234c111801d001a277c980406785a614a2002c1c102560814272851100e6001433a80378c9e027200fc05303e6081403390b100d6020c03483072b1600042ac817d006e007c28292c12476072497a82f9193100de01b808f081e08bc958408f845e4afa01bd2df081e4bca002d31b26b206b490491a705a21304002891d119a110a00fc6750a2e193c10281d913c9006600f824b0031007e00f83fd07064c6a00fc037264d005e00b801f01190156980840f25fd00de1fb934c803305b4201840f262d0026047865100120a7c10281f30012078447680ab011e0f9c3288fed001202ac04784210ca250fc10281f303c2196413d8369054e070402182d50176021c9138055003100762228bb4801307cc0e0820501560a9c047842107ce02b4123804305aa1c3c0048a91005a3c340ca888702d2039c02480ef14f6007488f86ef003203c407d8229006e493207dd105223213042228cc505023862078c235043e09841e3912a8033006411a821f226903be07d829b12f2085a073c111077100260f981c10156023c21082d501ba0024043819502d20ee2004c08f0ca202ac335804303e60704387820904be1084123819d03360024287888701ce0ba405d40ab811e1944339808f03e60814055805300d63fbc01295448157023c00081f3110e18b400e80ab223d023e10281f3025614440e080ef011e03c47f7867700a6076424940f1840a07cc0958511038202b402180f103b20b6c33a8739084d03c6123820503e604ac288827b06d21ec432780ef011e1de43958673084e014c17a82ef06f64602077c08f03e6081409581c10a2614440bf864f084e19d404ec1d90a41023e0f9816f02560c1a040c6bf13120136193804d22ee103499c404383e6070413d836902ee020404781f3040a0b640218025013a03860b984cb1731027610281f3013a0b62047c08f00a6065c068c1f3016f081404ec02501330b541dc408f83e6070413d817706d20b64040c7110101021e0c7812b0302081428983e715220b8c09a814303160b2c30382d5054e0b640cf80dd010e09dc1dc81d5230d021e06c8099279d01560d58210800f01fc0458053004a155c10283eb000e1b84143808f010e022c029807f004a08141f580070546) (ReplayFast.packedGroup 6 0x86a01ec337000618a428d830d0ce60ecc3298989153a0b8201ac19102220314065803d2a7600d201ec19103d207cc01e805f8cea026a01ec03503d2064400881f30d56096401e80550e22146c044804d03d649ac11a9142807b064401cc1e903e6026a01ac19103d2044406280cb031e18f4087818903ea07cc17589c705760e04144803f066a4f6433a8b17137e09640668175004f09c4068401183ea07cc0f483f5081a00441c080272b4e118c14689c7018a00d40c88189021e02049ec8b17137e10a40668038806b00440138463018a02e44e3828d2b4e07a40f98381081a0fd401a9139075a00e44968288807302ac684403583e6061c082870327b20804011805b03f23422013c03503d207cc1c0840b07ea009c144819100724bd2013c03503d207cc0fa8011070210341fa803d00be04443808e9d00da063c8848027015a012498a82e5208619cc0688253066a193426382dd09b1009e036818f03d20fd400881f303ea0e0401a805f081a02ac68e80270dc20204256922680db00d40f483f503e60e0402f840d007244e202fc191030e017c7e292310466089c90d845b2455017e0c8818d03e601b42fd85f70c563fbc316805f1bee07a40c88675010a061c0c6807f03ea07cc039817502360aac1ea92f904664a02039c3230506571c02780a704fa0e7c01183d5001e2a9c52291e080bf0bdc1df8b3f00bd01b60f48191030e19cc18680750ca637dc02fc05f05fa0be4961405f8c764aaa01ec1e901ce064497b8039875a388201ac1e903e607d4008838107ea111422381ed01ce46a40c38105247a093425a91de802307a40f983810022044403b843f03d210341fa803904a600d4884803d015e131c445882b00be06248888115025e0b3416b826f2235017e884810f022210fc0c9913900da017c08980b2806b07a4008803904a601dc20683f503ea07cc0c79139051201cc20683f5075a1894144810f01be0a44147851b038e1c1c01a8e2f195238ec72d8a851c8a1aac38581511cb21cdc399915d06661b2443b4039802207a420683f5051201dc08880cb03ea07cc048828f0a36071c38383b30ece034401a8e5b0e161eb48ae401180ee10fc0f4840b07ea07d40f9819100fe06340c3838101de19d4072923b25ea045402f801108160fd433a92f50d0a00e406480f501e2046ca4586bf242a0c2c11392c081e303d420583f525ea0eb407280f126ce09c4141877f26ca52f4ae440f588160fd49b48707006903c620583f51cd64d8c37d89d7006a131c672801081df01dc0c6863d03d207cc1c08085030e064420583f50d561a9c35782592a7603d40fa81f303d201d4256830d0916008c1ea827126dd01de0f4807703da11dc0fa8ea480ef07a4001840b081a07cc03b8111021e03bc02a81e907ea103431480930ce6446c32980f080ef07a400181f303220e041fa807681eb49ec11992f480ef01dc71040f1843e44b2077c22522fa1c1c74e408183e607a404d81e901ce1114189803f05760bac710405780ae0fd4206913880af44dc20092de807f07a4087894103d2043ca6480e701de00fc1fa8401229a19e4237864300ae44640f386230cea01440ee8253131208cc10f82a9226e44ac3688ba50e42034202bd043022100fe088803f228608d4821926a807f0444a6480e70c421034222915d0cea077435f82530102123c055911b00ae00fc484890b287220141e681fb0e6e059c1468d468103194c8969043010103be0f480ef01e212440878157051103c60f480f481df03bc0f480f1089a52ec24840f18dde108a077c70103d203c435f80f509221bfc0778191030e02a491f895d039228ac44b91e281eb1bbc33a40f1804e1bbc0f481910cea2f44380803281df1c049c040eb83d20652073c2e701d6039c276850281d7039c328828b01d645a40d2937481d7133423440e781ce4cec328914b26520a2c26640e7a296105499440e581ca0ffc205920081cb48241fa920481c30ffc99040358cea00d206bc4ef01a313cc2068401264100d602281f30702005c14480d7031a061c082824d006a0a3c51b832d0ac2071c40e80610ef613ac56340359d7e3a740f680d1006a0184993934107660562068c0d1050e03d206bc10d00ca005c06b81392802034206bc01705763afc0228c6b010a06340c8820b1d3a07b40e2806116222c0472980ff075a27f497440d18d7e0b1400840ad8c5a0a22055d15b04c2446a031c46f00c5022672288551d99020610f911a809b0fc47174045809a011433a404d800e0b62022c0ad090e04ac0038025021e0154022808905aa02ac2f1804d010202d64ae81d701c902b600c80ad033208141c040ad83820b6400c806b02ee000c0e6408982e201143d8862b040a1d343928df10a29010e5f486e118f9005e0fa81c08007004c0018089030e005c216818703e6542c487890501d6047c08d8082802f004c0018089014a01cca85828880271c4400180890086061c0c48289101e3dca001c08903ee05ec001871103ba004c00b80ac8107091400e8094802f010c0fa8017031a064412281f50106203c772832481070044041823d05ea25da00bc685007218bc3a69457002e55ca056c003002602b2058c81f07d502b60218711048a076400e809f8ef6025408f401380860e0404481f50006010c38681dd03b2)) (q (ReplayFast.packedGroup 6 0x2534428886103c607940d181af01b6547c023804913260f44006827d03660adc2688e3b1c4238bc72d8261094a10c43c2918a806f094c0fa84ac8057002c0fa801900a210ac2564029803600040148259005609141dc8083049e1dec06b402b80520004122800b030e0ee4127807b049900a60008245001600a40c38321049a0ee2014c00b0002091400d802b0772025c1278dc7005100ae00082450772093c15280298ef60254048401b80320004a864019800200641c0801b00320004012c2450772093c136809e80370064005800104e900660058025005200041228289030e006c5e983b909ea093ca6b877b003100a6005800f051206440c38105004e006c12683ad1952072412091e2804b002c012800f269a0a240c88241004d00960058001048a0a240c383b9049e535c3bd8095003300a4050400b80160064012817700b227bc0cc4025804a01040008045048a207c0464025804a002e0008045048a002c02280d307d5002e0008045048a002ca28950d11f9002e02280b0800300ac0f98043001600946f8802b000207cc0e080370595002e015800a808707cc16c8043003100ae0f4808705b207a4043802b033a066c0b7812b040a002407689590175021e0f4812b005602dc179863900870f3c002402b83d2014c015824f014900ae04c82d503d205c412381c1014e014c0ff8087008600ac0884043816a2622015c1e90382014c05381ff010e048c095820505961d5c13d85750aba1f2c17682b90622091c0b882d5014606ec055815d04ae00ac66280ad00863352056ce5917ca32346c290be808733141c880ad14523c64498893b127e202c3da81b70b62010a056cbef1986324c85f85b10d3d00ae3ab8575005631cc3b28943126630dc78c8c708057075c0158e588157036402380dd01b5029e02981e902de029616c809b80120cda048c1e901ad01ee032807a80532f4c0418028811f07cc0f481f501064c1c99783ad027d00a604783ff07ea00a2047d32108164d9a042c11b04ce08ac19d82bf2a7601de006823300e71dec983814b04e1019e306817500b608cc983401185ea00448db82c10779018e12481e903ea003c0f986bf00460f54996920f036246c202ac3030945012e0e98bd28037006c02a804b2465017e03395a480af1934a18403d807a48d42a29112807b00f4200840d2465015620583f52475013e901910b07f6481a025c08f00350076122801c806b061c01a403d82a6443a01ad5b90511009e01383b4805f039c144800d09020d940f3848504c2190440695030e3e1c844858253100a18ac5d8874e804f017c1fa840b25e9004617782f506f646da007c1e903e607d40088027001e00bc02a804f007a06340c383bf1612015c01a83b30096532406a404b875a48bc96f92e925520aa418084f500c500d6025864d0069015e97683ad0096193c11392ba809719cca59862d007e3fbc025403d804e013c0f481f3005e01540078011021e015c1d6803d1612034201ec03511a256c401e404f83d219d4017403da25610049584039826e09c2017c1f303d20e04013802f001e00440f981e9009e00e412c816480731dec13880e1267d00be01c8187031a009c00881f303d200bc01e810508c601cc22687011d3a11248d183ff233901ce0f481f3070100f60f481f30022009c0078039030e0e04126805f009e00f2017c02f021a024c11b805a807b149419791d7039248da017c105005e02940ef804f02b100be12483810416017c2b484390e0604849ec834f20aa0abc0308072801f00f4013800f002207cc0f48077007206340c38085070a017c01785590aae157c1b4817702f62074184871d0e3619ec35e80910942138c32a8322805f07a40f98039030e02140c6826b005e15842b381f7103a1c7438d809109c605541914091858e34f41cf8a4504d20202017c26b010a01fc06481bd0122004c38b802f01360b2405389e1124e1c0a053c56d0e5a1ca469e8283083d026e24f8ce7250a0c8a017c1bd021a00bc2a588970ae637ec191409195324604048820b0ad210e440e870281230414040c23300b501de01e81f303d2026c2fb803d001e009c00881e903ea07cc0c6818703be013c02f824100ee18cc11b927080ef17ec99e80730c621c5c38e8ce703ba0a0c40a898880e708cc938405fa5ca0ffc96f404f88e20eb41ff92e4807b009c007801103ea07cc0f4803d031a061c03a862b1fde18b401f804b0626013c15581750505012e4c4927504664baa01fc36903ba240a01ec1e903e60154013801100ae00fc03a80ad007900fe0f4801103e6015401380570222043c04b816b02c200b4024803d847e08cc88c400f83d219d412782f7004e00440f981e9007a06340c38385001e0414124806125ca4c6c0e283ad186607ac617400f801e0ffc025923303924742007d2e5246e475c1d681c91416003a01ec1f303d20a244078f6e804f009c0f4819103e6017a01ac75705ba09c2013c1e9032207d401a81f3007e015401e8287066a01cc28d83b300ee18a4385830d05ba009a03bc0e7067612b410d825280e707643bd80d104e204ec15481d700e6331c5888d9a80e701b43ad8dad16223352036cd5b1622326201fc10f0512031c0ab80030e2d00f60fa81e9006a06240c881f300aa0144129803d01ce00fc28d83390766) (q (ReplayFast.packedGroup 6 0x14645e181db03422c4c21880df062a562c5e94003800e2f74003800f000607bc00980111795004e00080070016002432c805c8023001c5e98001000e2f640058bb5141a24c42c2878300122f0c003800b176a1d240d08b34800700140018198801f001c0d38007166a001c0eb8b4c8017001400182a68013001c0d34005800a001e001800705b2003c00180450022002c00082cb055a00243b983368023000c005800f02de026a007c003000e043c18c8044800b070c00f4003800607a400086750069000e0088003051207a40f9869d049a0e0400f4003830e00140d380030771001600080070322022c33a818d03ea07cc0078381004e0eb40028013063e012c71a9327056230cc0f68d0329c6032c70d4013801e07cc00086750702009c1d68005078638ba002c0011c5a390c120852a800700040018007011602a40f981910cea0e0472983ad004d000e0e1822d00022db400080030386093403281d129ae08b400280fd017e09fc35987ea8007069c0e1822d049a074400280130002000c190827f16d9004e0e194d7000207a40f04005802a00140e1822c800b004c00a80050002001c045800f16220aec0c681910cea005c0bb846108be0e0408280930102009a00bc0010cea005c00c814b2a9e01841c09327269a13140f58e44802b000400a80070116003c0c681910036052c00e80a91ca5007600086750296006408d852504b604049bf401b8002001c0c8808b0cea0aec007817708c2117c04980328033000400b814b003205e41438883013a1afc4c482112711006600086750296018407b9326802b004c0e181bd049e535c029800502ee00040e081e90ef60054047401380de0ee2002c1f3000a0acc1e789e8802307a40008674801b00340fa812b065500360fa81ef00020942005c2cf00890006006800b00022f4c00c800100961342006c00b03d2000400681c11036121c12a82cf14061f2c06f80a30022004c143833500360a5c0cc85a1004620dc498801d128625144038021198a12946608bed13da326466981a10b121bac3ce87f70e6a1ccc2618127024a10cc21a80f28043000400581e9090e09540e087cb059e00440098287066a206c06f801d1292211c00380dd072a00840e5814f01d6057c548401d823a007413887651cb5007600e81d718e601e46134023908624fc08e839505e237b2010cdef03ae30aa00dc00b03d20034003881b059e004400982870256280c06e800102ee03e400c82310186109c038802d1522006c3fa401d99a6075c18e401b801a0044009800b059e0cd400080f9076e00660f48007139a563a009c00b059e0cdc127881b000203e40f4800701ba264c081815b004204c40c2814c8023002c0f481c10f960ae40958a03000e03741678255090e206c00081ef030602f41988ac50186004433586690e1e06fc00983370046033c72c8a451cb638847178ca901c635aa009c1ef028e1d12008c1ef001607a400380dd103602f4501812b0002060c1988ac504aa25a47f5807101d201f4081812d20ee09f404980110ebe090c09d875b0072075c036401184f2396a006c00d17ba00041228b990bce004c5cc8011001a002c0008019049e2d3200cc7d10b5a1eac1b68bb50b0a091404a9505128624cc3ca879706821a145af82a9169a070c10689770a022dba009c00b06222f7a008c00b02ee0a5c00082450771003600581dd03e1002e006800107160004006804500160ae41058069178500360058013022206341248053001e00440068027075a30dc12094e2801b002c0098111031a000402981872a12003c0fa800d00ea19cc186864d05ba00641b481dd04ce021435080768033002c00981f5001e00040888053031a0034339864d061a0b740c38075077e004425680190e2201cc00d8089009a07ac0a5832926a9006e11392ce803304440c6846300c60bd44c293d7236d003612480010c5a27d4315803f0c523fbc00683d508c609949c4401380260ecc5cc40138002002c12281f51796004c00c8bd30022006c1358bc30ef6041c208401b8002002c12281f51796004c00c801102ee2ed40998b9903220eb4510401997122cd40d0858317a6129428e87cb03ba07640bd81f717ba2e645ef810700f216b41dc8943128a24cc3fb88071da610bc27d868508ca053c241827f03a1004e000801c80230004a8680110002002c03581110049004600083ea8017002c0fa8001003200a400780130322061c0c6804100fe0414008836903ba240c08d954f010a046403a827100cd004608284ad0022183402d805f021608cc9824013801600a40078019003600043778013087e096454c805500561c44a648175085200bc06b402b84b205dc00782bb0266117c1d986a700ae396c1b287ad061a035a009c0370056002c0fa8019003600a4087800f0002010c1d983ad026608540ec80132992039c0c783650c3e013c33c803b0dc20a1c060955d02160b5c006403b831200f400781f507aa0cd40ba902f01ae0fbc142803a808700a4005800f03ea006c0008e3b1c4239140f684d7262d00de0158731001600a400781f500020da40ee826706d60b8440887a104de008c6e081b92a3e003416b83d0805700a40878097001607d400c801b001e028c00086ef04a600ac01b878f03ba099c251811b08ce04cc2d083b3087a) (ReplayFast.packedGroup 2 0xe2e640038009179600040068b7880030004003800f00060e940fe400380020014003800f00162e2400181db17be561c08481d08017093c00740098012001c00583b88007046c001400b8002001c0058bb50afe000c5ec80090062093c59a8b8917be)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35262 : (runProg 6 (evenMask 217) (s35262,get4 s35262 0) p35262).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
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
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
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
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5919 := (m.poolC false [34] [12, 60] 1 0 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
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
  have Z6021 := (m.poolC false [3, 58] [12] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [12] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 58] [12] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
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
  have Z6521 := (m.poolC false [27, 57] [12] 0 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [12] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 57] [60] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [12] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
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
  have Z6587 := (m.poolC false [34, 54] [60] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 54] [12] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 54] [60] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 57] [12] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 57] [60] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 58] [12] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 63] [12] 0 0 (by decide))
  have Z6707 := (m.poolC false [57, 63] [60] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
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
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h20 h24 h60 h76 h80 h88 h96 h98 h103 h104 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s35262 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3325,Z6393,(R u1 Z3 1)⟩,⟨(R Z930 u84 84),(R Z4327 u96 96),(R Z7248 u98 98),(R Z930 u84 84)⟩,⟨Z1825,(R (R Z5099 u60 60) u124 124),Z1825,Z1825⟩,⟨(R u113 Z2511 113),(R (R Z5695 u60 60) u124 124),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z174,Z3613,(R Z6560 u98 98),Z174⟩,⟨(R u24 Z1152 24),(R Z4538 u96 96),Z7536,(R u24 Z1152 24)⟩,⟨Z2002,Z5218,Z2002,Z2002⟩,⟨(R u113 Z2720 113),(R (R Z5787 u60 60) u124 124),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z351 u103 103),Z3800,Z6734,(R Z351 u103 103)⟩,⟨Z1380,(R (R Z4700 u60 60) u124 124),(R Z7706 u104 104),Z1380⟩,⟨Z2220,(R Z5457 u96 96),Z2220,Z2220⟩,⟨(R u24 Z2856 24),Z5986,(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R u76 Z594 76),(R (R (R Z4039 u8 8) u60 60) u124 124),Z6876,(R u76 Z594 76)⟩,⟨(R u93 Z1534 93),(R Z4840 u8 8),(R Z7805 u104 104),(R u93 Z1534 93)⟩,⟨(R u45 Z2335 45),Z5558,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3105,Z6142,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3384,Z6428,(R u65 Z25 65)⟩,⟨(R u20 Z991 20),Z4364,Z7314,(R u20 Z991 20)⟩,⟨Z1854,Z5126,Z1854,Z1854⟩,⟨(R u49 Z2528 49),(R (R (R Z5722 u60 60) u96 96) u124 124),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z244,Z3674,Z6590,Z244⟩,⟨Z1200,(R Z4560 u103 103),Z7556,Z1200⟩,⟨(R Z2056 u8 8),(R Z5261 u96 96),(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2768,(R (R Z5814 u60 60) u124 124),Z2768,Z2768⟩⟩,⟨⟨Z455,Z3852,Z6800,Z455⟩,⟨Z1409,(R Z4751 u8 8),(R Z7739 u98 98),Z1409⟩,⟨Z2244,Z5480,Z2244,Z2244⟩,⟨(R u49 Z2895 49),Z6018,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4160 u103 103),(R Z6994 u98 98),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1591 93),(R (R Z4860 u8 8) u103 103),Z7824,(R u93 Z1591 93)⟩,⟨Z2382,Z5577,Z2382,Z2382⟩,⟨Z3205,(R Z6194 u98 98),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3458,(R Z6504 u104 104),(R u65 Z62 65)⟩,⟨(R u24 (R u20 Z1007 20) 24),Z4419,Z7377,(R u24 (R u20 Z1007 20) 24)⟩,⟨Z1925,(R (R Z5154 u60 60) u124 124),Z1925,Z1925⟩,⟨(R u49 Z2586 49),(R Z5738 u96 96),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z284,Z3716,(R Z6619 u104 104),Z284⟩,⟨(R u93 Z1286 93),Z4616,Z7599,(R u93 Z1286 93)⟩,⟨Z2151,(R (R (R Z5289 u60 60) u103 103) u124 124),Z2151,Z2151⟩,⟨Z2787,Z5848,Z2787,Z2787⟩⟩,⟨⟨(R u76 Z498 76),Z3881,Z6838,(R u76 Z498 76)⟩,⟨(R u29 Z1477 29),(R (R Z4773 u8 8) u96 96),(R Z7758 u98 98),(R u29 Z1477 29)⟩,⟨(R u76 Z2283 76),Z5501,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z2978,(R Z6062 u98 98),Z2978,Z2978⟩⟩,⟨⟨(R Z720 u80 80),Z4188,(R Z7085 u98 98),(R Z720 u80 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z4879 u8 8) u103 103),Z7851,(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 Z2424 109),(R (R (R Z5605 u60 60) u96 96) u124 124),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3258,Z6250,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3551,(R Z6536 u98 98),(R u1 Z103 1)⟩,⟨(R u24 Z1108 24),(R (R Z4502 u60 60) u124 124),(R Z7514 u104 104),(R u24 Z1108 24)⟩,⟨(R (R Z1972 u98 98) u104 104),(R (R Z5180 u60 60) u124 124),(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨Z2626,Z5754,Z2626,Z2626⟩⟩,⟨⟨Z315,Z3741,Z6664,Z315⟩,⟨Z1344,Z4655,(R (R Z7689 u98 98) u104 104),Z1344⟩,⟨(R Z2187 u98 98),(R (R Z5428 u60 60) u124 124),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z2831,Z5871,Z2831,Z2831⟩⟩,⟨⟨(R u76 Z541 76),(R (R Z4006 u8 8) u96 96),Z6854,(R u76 Z541 76)⟩,⟨(R u93 Z1498 93),(R Z4811 u8 8),Z7782,(R u93 Z1498 93)⟩,⟨(R u109 Z2318 109),(R (R Z5534 u96 96) u103 103),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3022 u60 60),Z6096,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨(R u16 (R (R Z799 u8 8) u12 12) 16),Z4234,Z7142,(R u16 (R (R Z799 u8 8) u12 12) 16)⟩,⟨Z1789,Z5058,Z1789,Z1789⟩,⟨(R (R Z2486 u80 80) u104 104),(R Z5654 u96 96),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨(R Z3290 u60 60),Z6360,(R Z3290 u60 60),(R Z3290 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3335,Z6400,(R u1 Z8 1)⟩,⟨Z934,Z4334,Z7259,Z934⟩,⟨Z1829,(R Z5104 u96 96),Z1829,Z1829⟩,⟨(R u113 Z2515 113),(R (R Z5705 u60 60) u124 124),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u76 Z182 76),Z3635,(R Z6568 u98 98),(R u76 Z182 76)⟩,⟨Z1167,(R (R (R Z4543 u60 60) u96 96) u124 124),(R Z7541 u104 104),Z1167⟩,⟨Z2033,(R Z5227 u103 103),Z2033,Z2033⟩,⟨Z2742,Z5796,Z2742,Z2742⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z3816,Z6755,(R (R Z401 u80 80) u104 104)⟩,⟨Z1385,(R (R Z4710 u60 60) u124 124),(R Z7711 u104 104),Z1385⟩,⟨Z2229,(R (R (R Z5461 u60 60) u96 96) u124 124),Z2229,Z2229⟩,⟨Z2861,Z5994,Z2861,Z2861⟩⟩,⟨⟨(R u76 Z601 76),(R Z4047 u8 8),(R Z6949 u98 98),(R u76 Z601 76)⟩,⟨Z1553,(R (R (R Z4846 u8 8) u60 60) u124 124),(R Z7809 u104 104),Z1553⟩,⟨(R u45 Z2339 45),(R Z5562 u103 103),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6152,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3413,Z6436,(R u65 Z29 65)⟩,⟨(R u24 (R u20 Z995 20) 24),Z4388,Z7318,(R u24 (R u20 Z995 20) 24)⟩,⟨(R (R Z1867 u98 98) u104 104),Z5136,(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨(R u113 Z2549 113),(R (R Z5726 u96 96) u103 103),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z265,Z3682,Z6600,Z265⟩,⟨(R u24 (R u20 Z1206 20) 24),Z4583,(R Z7578 u98 98),(R u24 (R u20 Z1206 20) 24)⟩,⟨(R u45 Z2090 45),(R (R (R Z5265 u60 60) u96 96) u124 124),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2773,(R Z5824 u103 103),Z2773,Z2773⟩⟩,⟨⟨Z478,Z3857,Z6807,Z478⟩,⟨Z1413,(R (R Z4757 u8 8) u96 96),(R (R Z7743 u98 98) u104 104),Z1413⟩,⟨(R (R Z2265 u12 12) u60 60),(R (R (R Z5485 u60 60) u103 103) u124 124),(R (R Z2265 u12 12) u60 60),(R (R Z2265 u12 12) u60 60)⟩,⟨(R u113 Z2933 113),Z6024,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4168,Z7004,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1595 93),(R (R (R Z4865 u8 8) u60 60) u124 124),Z7832,(R u93 Z1595 93)⟩,⟨(R u45 Z2386 45),(R (R Z5581 u60 60) u124 124),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3209,(R Z6204 u104 104),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3467,Z6512,(R u65 Z67 65)⟩,⟨(R u93 Z1070 93),Z4447,Z7393,(R u93 Z1070 93)⟩,⟨Z1940,Z5160,Z1940,Z1940⟩,⟨(R u49 Z2590 49),(R Z5742 u96 96),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z288,Z3722,(R Z6624 u104 104),Z288⟩,⟨(R u93 Z1299 93),(R Z4627 u103 103),(R Z7608 u104 104),(R u93 Z1299 93)⟩,⟨Z2157,(R (R Z5304 u60 60) u124 124),Z2157,Z2157⟩,⟨Z2801,(R (R Z5857 u60 60) u124 124),Z2801,Z2801⟩⟩,⟨⟨Z502,Z3885,(R Z6842 u98 98),Z502⟩,⟨(R u93 Z1486 93),(R Z4778 u8 8),(R Z7768 u98 98),(R u93 Z1486 93)⟩,⟨(R u45 Z2298 45),(R (R Z5507 u60 60) u124 124),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2990,(R Z6070 u104 104),Z2990,Z2990⟩⟩,⟨⟨(R u16 Z729 16),(R Z4210 u96 96),Z7089,(R u16 Z729 16)⟩,⟨Z1735,(R Z4885 u8 8),Z1735,Z1735⟩,⟨(R u16 Z2451 16),(R (R Z5614 u60 60) u124 124),(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨Z3263,(R Z6264 u104 104),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3566,(R Z6542 u98 98),(R u65 Z117 65)⟩,⟨Z1128,(R Z4515 u96 96),Z7518,Z1128⟩,⟨(R (R Z1976 u98 98) u104 104),Z5185,(R (R Z1976 u98 98) u104 104),(R (R Z1976 u98 98) u104 104)⟩,⟨Z2660,(R Z5762 u103 103),Z2660,Z2660⟩⟩,⟨⟨(R Z323 u8 8),Z3762,Z6674,(R Z323 u8 8)⟩,⟨Z1353,(R (R Z4664 u60 60) u124 124),(R Z7693 u98 98),Z1353⟩,⟨Z2193,Z5438,Z2193,Z2193⟩,⟨(R Z2837 u103 103),Z5939,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u76 Z545 76),(R Z4014 u8 8),(R Z6858 u104 104),(R u76 Z545 76)⟩,⟨(R u29 Z1502 29),(R Z4819 u8 8),Z7786,(R u29 Z1502 29)⟩,⟨(R u109 Z2322 109),(R Z5538 u96 96),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3037,Z6114,Z3037,Z3037⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4239,Z7158,(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1812 u103 103),(R Z5065 u103 103),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2492 49),(R Z5658 u96 96),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3304,Z6368,Z3304,Z3304⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3352,(R Z6412 u98 98),(R u1 Z15 1)⟩,⟨Z979,(R Z4340 u103 103),Z7285,Z979⟩,⟨Z1833,Z5108,Z1833,Z1833⟩,⟨(R u113 Z2519 113),(R Z5710 u96 96),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3642,Z6576,(R u1 Z195 1)⟩,⟨Z1190,(R Z4550 u96 96),(R Z7545 u104 104),Z1190⟩,⟨Z2041,(R (R Z5244 u60 60) u124 124),Z2041,Z2041⟩,⟨Z2750,Z5800,Z2750,Z2750⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z3823,Z6770,(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1395,Z4716,Z7725,Z1395⟩,⟨Z2236,(R (R Z5470 u60 60) u124 124),Z2236,Z2236⟩,⟨Z2877,Z6002,Z2877,Z2877⟩⟩,⟨⟨(R u76 Z611 76),Z4132,(R Z6961 u98 98),(R u76 Z611 76)⟩,⟨(R u29 Z1557 29),(R (R Z4852 u8 8) u96 96),(R Z7814 u104 104),(R u29 Z1557 29)⟩,⟨(R u109 Z2359 109),Z5566,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3169,Z6162,Z3169,Z3169⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3424,Z6444,(R u1 Z36 1)⟩,⟨(R u20 Z999 20),Z4396,Z7344,(R u20 Z999 20)⟩,⟨(R u45 Z1873 45),(R Z5141 u96 96),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2555 113),(R (R Z5730 u96 96) u103 103),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z270 u8 8),Z3689,(R Z6610 u104 104),(R Z270 u8 8)⟩,⟨(R u24 (R u20 Z1214 20) 24),Z4595,(R Z7588 u98 98),(R u24 (R u20 Z1214 20) 24)⟩,⟨(R u109 Z2121 109),(R (R Z5274 u60 60) u124 124),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2778,(R (R (R Z5829 u60 60) u103 103) u124 124),Z2778,Z2778⟩⟩,⟨⟨(R Z485 u12 12),Z3873,Z6811,(R Z485 u12 12)⟩,⟨(R u20 Z1424 20),(R Z4761 u8 8),(R (R Z7747 u98 98) u104 104),(R u20 Z1424 20)⟩,⟨Z2269,(R (R Z5491 u60 60) u124 124),Z2269,Z2269⟩,⟨Z2946,Z6032,Z2946,Z2946⟩⟩,⟨⟨(R u16 Z682 16),Z4175,(R Z7013 u104 104),(R u16 Z682 16)⟩,⟨(R u16 Z1625 16),(R Z4870 u8 8),Z7839,(R u16 Z1625 16)⟩,⟨(R u45 Z2396 45),(R Z5587 u96 96),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3229,Z6214,Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3475,Z6521,(R u1 Z89 1)⟩,⟨(R u93 Z1083 93),(R (R Z4459 u60 60) u124 124),(R Z7493 u104 104),(R u93 Z1083 93)⟩,⟨Z1946,(R Z5165 u103 103),Z1946,Z1946⟩,⟨(R u113 Z2604 113),(R Z5746 u96 96),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z293,Z3729,Z6634,Z293⟩,⟨Z1321,(R Z4636 u103 103),Z7612,Z1321⟩,⟨Z2161,Z5308,Z2161,Z2161⟩,⟨Z2810,(R (R Z5863 u60 60) u124 124),Z2810,Z2810⟩⟩,⟨⟨Z531,(R Z3979 u8 8),(R Z6846 u98 98),Z531⟩,⟨(R u93 Z1490 93),(R Z4799 u8 8),(R Z7772 u104 104),(R u93 Z1490 93)⟩,⟨(R u45 Z2303 45),(R Z5521 u96 96),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R Z2995 u124 124),Z6078,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R Z773 u80 80),Z4219,(R Z7128 u98 98),(R Z773 u80 80)⟩,⟨Z1770,(R Z4890 u8 8),Z1770,Z1770⟩,⟨(R u16 Z2455 16),(R Z5627 u103 103),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3268,Z6274,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3575,(R Z6548 u98 98),(R u65 Z127 65)⟩,⟨Z1141,(R (R Z4524 u96 96) u103 103),(R Z7525 u98 98),Z1141⟩,⟨Z1984,(R (R Z5190 u60 60) u124 124),Z1984,Z1984⟩,⟨(R Z2677 u84 84),(R Z5767 u103 103),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z331,Z3769,Z6690,Z331⟩,⟨Z1357,(R (R Z4682 u60 60) u124 124),(R Z7697 u104 104),Z1357⟩,⟨Z2203,(R Z5443 u96 96),Z2203,Z2203⟩,⟨Z2841,Z5960,Z2841,Z2841⟩⟩,⟨⟨Z550,(R (R Z4020 u8 8) u103 103),(R Z6862 u104 104),Z550⟩,⟨(R u29 Z1506 29),(R Z4824 u8 8),Z7796,(R u29 Z1506 29)⟩,⟨(R u109 Z2326 109),(R Z5543 u103 103),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3043,Z6128,Z3043,Z3043⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4243 u60 60) u124 124),Z7202,(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1817 u103 103),Z5088,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2498 49),(R Z5664 u103 103),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨(R (R Z3315 u96 96) u124 124),Z6376,(R (R Z3315 u96 96) u124 124),(R (R Z3315 u96 96) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3373,(R Z6420 u104 104),(R u65 Z21 65)⟩,⟨(R Z985 u84 84),Z4352,(R Z7310 u98 98),(R Z985 u84 84)⟩,⟨Z1837,Z5114,Z1837,Z1837⟩,⟨(R u49 Z2523 49),(R Z5718 u96 96),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3649,Z6584,(R u65 Z226 65)⟩,⟨(R Z1196 u88 88),Z4556,Z7550,(R Z1196 u88 88)⟩,⟨Z2051,(R (R Z5255 u60 60) u124 124),Z2051,Z2051⟩,⟨Z2757,(R (R Z5808 u60 60) u124 124),Z2757,Z2757⟩⟩,⟨⟨(R u65 Z440 65),Z3843,(R Z6796 u98 98),(R u65 Z440 65)⟩,⟨Z1402,(R (R Z4726 u60 60) u124 124),(R Z7734 u98 98),Z1402⟩,⟨Z2240,Z5476,Z2240,Z2240⟩,⟨(R (R Z2890 u88 88) u104 104),Z6010,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R u76 Z615 76),(R Z4148 u96 96),Z6987,(R u76 Z615 76)⟩,⟨(R u29 Z1567 29),(R (R (R (R Z4856 u8 8) u60 60) u96 96) u124 124),Z7819,(R u29 Z1567 29)⟩,⟨(R u109 Z2363 109),Z5572,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3183,Z6182,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3452,(R Z6496 u98 98),(R u1 Z40 1)⟩,⟨(R u20 Z1003 20),Z4406,(R Z7362 u104 104),(R u20 Z1003 20)⟩,⟨(R u109 Z1906 109),(R Z5146 u96 96),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2576 49),(R Z5734 u96 96),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z277,Z3708,(R Z6615 u104 104),Z277⟩,⟨Z1254,Z4608,(R Z7594 u98 98),Z1254⟩,⟨Z2136,(R (R Z5282 u60 60) u124 124),Z2136,Z2136⟩,⟨Z2783,(R (R (R Z5836 u60 60) u103 103) u124 124),Z2783,Z2783⟩⟩,⟨⟨Z491,Z3877,Z6830,Z491⟩,⟨(R u29 Z1471 29),(R Z4769 u8 8),(R Z7751 u98 98),(R u29 Z1471 29)⟩,⟨(R u76 Z2275 76),Z5497,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R Z2967 u60 60),Z6050,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨Z714,(R (R Z4180 u60 60) u124 124),Z7039,Z714⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z4875 u8 8),Z7846,(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2411 109),(R (R Z5600 u96 96) u103 103),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3237,Z6232,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3531,Z6532,(R u1 Z99 1)⟩,⟨(R u24 Z1096 24),(R Z4483 u103 103),Z7497,(R u24 Z1096 24)⟩,⟨Z1950,Z5172,Z1950,Z1950⟩,⟨(R u113 Z2614 113),(R (R (R Z5750 u60 60) u96 96) u124 124),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z297,Z3735,Z6654,Z297⟩,⟨Z1329,(R Z4644 u103 103),Z7622,Z1329⟩,⟨(R Z2183 u98 98),Z5422,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z2818,(R (R Z5867 u60 60) u124 124),Z2818,Z2818⟩⟩,⟨⟨(R Z535 u12 12),(R Z3984 u8 8),Z6850,(R Z535 u12 12)⟩,⟨(R u93 Z1494 93),(R Z4804 u8 8),Z7776,(R u93 Z1494 93)⟩,⟨(R u109 Z2314 109),Z5527,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3011,Z6086,Z3011,Z3011⟩⟩,⟨⟨(R u16 Z781 16),(R Z4224 u103 103),(R Z7137 u104 104),(R u16 Z781 16)⟩,⟨Z1783,(R (R (R Z4898 u8 8) u60 60) u124 124),Z1783,Z1783⟩,⟨(R Z2482 u104 104),(R (R Z5644 u60 60) u124 124),(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3278,Z6292,Z3278,Z3278⟩⟩⟩,⟨⟨⟨Z139,Z3589,(R Z6556 u98 98),Z139⟩,⟨(R Z1145 u88 88),(R Z4532 u96 96),Z7532,(R Z1145 u88 88)⟩,⟨Z1998,(R Z5211 u96 96),Z1998,Z1998⟩,⟨(R u49 Z2682 49),(R (R Z5776 u60 60) u124 124),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z343,Z3794,Z6705,Z343⟩,⟨Z1368,Z4691,Z7702,Z1368⟩,⟨Z2211,Z5453,Z2211,Z2211⟩,⟨(R u24 Z2847 24),Z5974,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨Z556,(R Z4030 u8 8),Z6869,Z556⟩,⟨(R u29 Z1510 29),(R (R (R Z4835 u8 8) u60 60) u124 124),(R Z7800 u104 104),(R u29 Z1510 29)⟩,⟨(R u45 Z2331 45),Z5552,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3047 u124 124),Z6134,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u20 Z894 20),Z4314,(R Z7207 u104 104),(R u20 Z894 20)⟩,⟨Z1821,Z5095,Z1821,Z1821⟩,⟨(R u113 Z2507 113),(R Z5681 u103 103),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3319,Z6384,Z3319,Z3319⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3326,Z6394,(R u1 Z4 1)⟩,⟨(R Z931 u84 84),(R Z4328 u96 96),(R (R Z7249 u98 98) u104 104),(R Z931 u84 84)⟩,⟨Z1826,Z5100,Z1826,Z1826⟩,⟨(R u113 Z2512 113),Z5697,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u76 Z176 76),Z3620,(R Z6561 u98 98),(R u76 Z176 76)⟩,⟨(R u24 Z1154 24),(R Z4540 u96 96),Z7537,(R u24 Z1154 24)⟩,⟨Z2003,(R (R Z5219 u60 60) u124 124),Z2003,Z2003⟩,⟨Z2731,(R Z5791 u103 103),Z2731,Z2731⟩⟩,⟨⟨(R Z352 u103 103),Z3810,Z6735,(R Z352 u103 103)⟩,⟨Z1382,Z4703,(R Z7707 u104 104),Z1382⟩,⟨Z2223,(R Z5458 u96 96),Z2223,Z2223⟩,⟨(R u24 Z2858 24),Z5988,(R u24 Z2858 24),(R u24 Z2858 24)⟩⟩,⟨⟨(R u76 Z595 76),(R (R (R Z4040 u8 8) u60 60) u124 124),Z6880,(R u76 Z595 76)⟩,⟨(R u93 Z1535 93),(R (R Z4841 u8 8) u103 103),(R Z7806 u104 104),(R u93 Z1535 93)⟩,⟨(R u45 Z2336 45),(R Z5559 u103 103),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6146,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3385,Z6430,(R u65 Z26 65)⟩,⟨(R u20 Z992 20),Z4367,Z7315,(R u20 Z992 20)⟩,⟨Z1864,(R Z5127 u96 96),Z1864,Z1864⟩,⟨(R u49 Z2529 49),(R Z5723 u96 96),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z247,Z3675,Z6592,Z247⟩,⟨(R u24 (R u20 Z1202 20) 24),Z4563,Z7559,(R u24 (R u20 Z1202 20) 24)⟩,⟨Z2083,(R Z5262 u96 96),Z2083,Z2083⟩,⟨Z2769,(R (R Z5815 u60 60) u124 124),Z2769,Z2769⟩⟩,⟨⟨Z459,Z3854,Z6801,Z459⟩,⟨Z1410,(R Z4753 u8 8),(R Z7740 u98 98),Z1410⟩,⟨Z2247,(R Z5481 u103 103),Z2247,Z2247⟩,⟨(R u113 Z2921 113),Z6020,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4163,(R Z6995 u98 98),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1592 93),(R Z4861 u8 8),Z7825,(R u93 Z1592 93)⟩,⟨(R u45 Z2383 45),(R (R Z5578 u60 60) u124 124),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3206,(R Z6196 u98 98),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3460,Z6506,(R u65 Z63 65)⟩,⟨(R u24 (R u20 Z1008 20) 24),(R Z4427 u96 96),Z7383,(R u24 (R u20 Z1008 20) 24)⟩,⟨Z1930,(R Z5157 u103 103),Z1930,Z1930⟩,⟨(R u49 Z2587 49),(R Z5739 u96 96),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z285,Z3718,(R Z6620 u104 104),Z285⟩,⟨(R u93 Z1287 93),Z4619,Z7603,(R u93 Z1287 93)⟩,⟨Z2152,(R Z5290 u103 103),Z2152,Z2152⟩,⟨Z2795,(R (R Z5850 u60 60) u124 124),Z2795,Z2795⟩⟩,⟨⟨(R u76 Z499 76),Z3882,(R Z6839 u98 98),(R u76 Z499 76)⟩,⟨(R u29 Z1483 29),(R Z4775 u8 8),(R Z7761 u98 98),(R u29 Z1483 29)⟩,⟨(R u76 Z2286 76),Z5502,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z2979,(R Z6064 u98 98),Z2979,Z2979⟩⟩,⟨⟨(R Z721 u80 80),Z4195,Z7086,(R Z721 u80 80)⟩,⟨Z1723,(R (R (R (R Z4880 u8 8) u60 60) u103 103) u124 124),Z1723,Z1723⟩,⟨(R Z2433 u103 103),(R Z5606 u96 96),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3259,(R Z6256 u98 98),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3553,(R (R Z6538 u98 98) u104 104),(R u1 Z104 1)⟩,⟨(R u24 Z1111 24),(R (R Z4503 u60 60) u124 124),Z7515,(R u24 Z1111 24)⟩,⟨(R (R Z1973 u98 98) u104 104),Z5181,(R (R Z1973 u98 98) u104 104),(R (R Z1973 u98 98) u104 104)⟩,⟨Z2628,Z5757,Z2628,Z2628⟩⟩,⟨⟨Z320,Z3756,Z6666,Z320⟩,⟨Z1347,Z4659,(R Z7690 u98 98),Z1347⟩,⟨(R Z2188 u98 98),(R Z5432 u96 96),(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨(R Z2834 u103 103),(R (R Z5872 u60 60) u124 124),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R u76 Z542 76),(R (R Z4007 u8 8) u96 96),Z6855,(R u76 Z542 76)⟩,⟨(R u93 Z1499 93),(R (R Z4815 u8 8) u96 96),Z7783,(R u93 Z1499 93)⟩,⟨(R u109 Z2319 109),(R Z5535 u96 96),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3023 u60 60),Z6100,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u16 (R (R Z802 u8 8) u12 12) 16),Z4235,(R Z7146 u104 104),(R u16 (R (R Z802 u8 8) u12 12) 16)⟩,⟨Z1791,Z5060,Z1791,Z1791⟩,⟨(R (R Z2487 u80 80) u104 104),(R (R Z5655 u96 96) u103 103),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3292,(R Z6362 u98 98),Z3292,Z3292⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3337,Z6406,(R u1 Z9 1)⟩,⟨Z936,Z4335,Z7262,Z936⟩,⟨Z1830,Z5105,Z1830,Z1830⟩,⟨(R u113 Z2516 113),(R (R Z5706 u60 60) u124 124),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u76 Z185 76),Z3637,(R Z6570 u104 104),(R u76 Z185 76)⟩,⟨Z1174,(R (R (R Z4544 u60 60) u96 96) u124 124),(R Z7542 u104 104),Z1174⟩,⟨Z2035,(R (R Z5232 u60 60) u124 124),Z2035,Z2035⟩,⟨Z2746,Z5797,Z2746,Z2746⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3817,(R Z6756 u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1388,(R (R Z4711 u60 60) u124 124),Z7712,Z1388⟩,⟨Z2231,(R Z5462 u96 96),Z2231,Z2231⟩,⟨Z2867,Z5996,Z2867,Z2867⟩⟩,⟨⟨(R u76 Z605 76),(R Z4048 u8 8),Z6950,(R u76 Z605 76)⟩,⟨(R u29 Z1554 29),(R (R Z4849 u8 8) u96 96),(R Z7810 u104 104),(R u29 Z1554 29)⟩,⟨(R u109 Z2356 109),(R (R (R Z5563 u60 60) u103 103) u124 124),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6154,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3417,Z6438,(R u65 Z30 65)⟩,⟨(R u24 (R u20 Z996 20) 24),(R Z4391 u103 103),Z7323,(R u24 (R u20 Z996 20) 24)⟩,⟨(R Z1869 u104 104),Z5137,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u113 Z2550 113),(R (R Z5727 u96 96) u103 103),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z267,Z3683,(R Z6604 u104 104),Z267⟩,⟨(R u24 (R u20 Z1208 20) 24),(R Z4590 u103 103),Z7579,(R u24 (R u20 Z1208 20) 24)⟩,⟨(R u109 Z2110 109),(R Z5269 u103 103),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2774,(R (R (R Z5825 u60 60) u103 103) u124 124),Z2774,Z2774⟩⟩,⟨⟨(R Z481 u12 12),Z3861,(R Z6808 u98 98),(R Z481 u12 12)⟩,⟨Z1414,(R Z4758 u8 8),(R (R Z7744 u98 98) u104 104),Z1414⟩,⟨(R (R Z2266 u12 12) u60 60),(R Z5487 u103 103),(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨(R u113 Z2934 113),Z6026,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4170,(R Z7009 u104 104),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1604 u96 96),(R Z4866 u8 8),Z7833,(R Z1604 u96 96)⟩,⟨(R u45 Z2393 45),(R (R Z5584 u60 60) u124 124),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3211,Z6208,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3469,Z6514,(R u65 Z69 65)⟩,⟨(R u93 Z1076 93),Z4451,Z7490,(R u93 Z1076 93)⟩,⟨Z1941,Z5161,Z1941,Z1941⟩,⟨(R u49 Z2591 49),(R Z5743 u96 96),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z289,Z3725,(R Z6628 u104 104),Z289⟩,⟨Z1304,(R Z4630 u103 103),(R Z7609 u104 104),Z1304⟩,⟨Z2158,Z5305,Z2158,Z2158⟩,⟨Z2804,Z5859,Z2804,Z2804⟩⟩,⟨⟨Z503,Z3886,(R Z6843 u98 98),Z503⟩,⟨(R u93 Z1487 93),(R Z4779 u8 8),(R Z7769 u104 104),(R u93 Z1487 93)⟩,⟨(R u45 Z2299 45),Z5508,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2991,(R Z6072 u104 104),Z2991,Z2991⟩⟩,⟨⟨Z750,(R Z4211 u96 96),Z7091,Z750⟩,⟨Z1736,(R (R (R Z4886 u8 8) u60 60) u124 124),Z1736,Z1736⟩,⟨Z2452,Z5621,Z2452,Z2452⟩,⟨Z3264,Z6266,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3568,(R Z6543 u98 98),(R u65 Z118 65)⟩,⟨Z1131,(R Z4519 u96 96),(R Z7522 u98 98),Z1131⟩,⟨Z1978,(R (R Z5187 u60 60) u124 124),Z1978,Z1978⟩,⟨Z2666,(R Z5763 u103 103),Z2666,Z2666⟩⟩,⟨⟨(R Z325 u8 8),Z3763,Z6676,(R Z325 u8 8)⟩,⟨Z1354,Z4667,(R Z7694 u98 98),Z1354⟩,⟨Z2197,(R (R Z5440 u60 60) u124 124),Z2197,Z2197⟩,⟨(R Z2838 u103 103),Z5954,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u76 Z546 76),(R Z4015 u8 8),(R Z6859 u104 104),(R u76 Z546 76)⟩,⟨(R u29 Z1503 29),(R Z4821 u8 8),Z7789,(R u29 Z1503 29)⟩,⟨(R u109 Z2323 109),(R (R (R Z5539 u60 60) u96 96) u124 124),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3038,Z6118,Z3038,Z3038⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4240,Z7165,(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1813 u103 103),Z5069,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2494 49),(R Z5659 u96 96),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨(R (R Z3312 u96 96) u124 124),(R Z6370 u104 104),(R (R Z3312 u96 96) u124 124),(R (R Z3312 u96 96) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3353,Z6414,(R u1 Z18 1)⟩,⟨Z980,Z4343,Z7291,Z980⟩,⟨Z1834,Z5109,Z1834,Z1834⟩,⟨(R u113 Z2520 113),(R Z5712 u96 96),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3644,Z6578,(R u1 Z200 1)⟩,⟨Z1192,(R Z4551 u96 96),Z7546,Z1192⟩,⟨Z2042,Z5245,Z2042,Z2042⟩,⟨Z2754,Z5801,Z2754,Z2754⟩⟩,⟨⟨Z406,Z3824,(R Z6771 u104 104),Z406⟩,⟨Z1396,(R (R Z4722 u60 60) u124 124),Z7731,Z1396⟩,⟨Z2237,(R Z5473 u103 103),Z2237,Z2237⟩,⟨(R Z2887 u104 104),Z6004,(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),Z4134,Z6965,(R (R u76 Z612 76) u80 80)⟩,⟨(R u29 Z1564 29),(R (R Z4853 u8 8) u96 96),(R Z7816 u104 104),(R u29 Z1564 29)⟩,⟨(R u109 Z2360 109),Z5567,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3176,Z6164,Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3427,Z6446,(R u1 Z37 1)⟩,⟨(R u24 (R u20 Z1000 20) 24),Z4399,(R Z7353 u98 98),(R u24 (R u20 Z1000 20) 24)⟩,⟨(R u45 Z1885 45),(R Z5142 u96 96),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R u113 Z2557 113),(R (R Z5731 u96 96) u103 103),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z273 u8 8),Z3690,(R Z6612 u104 104),(R Z273 u8 8)⟩,⟨(R u24 Z1216 24),Z4596,(R (R Z7589 u98 98) u104 104),(R u24 Z1216 24)⟩,⟨(R u109 Z2122 109),(R Z5277 u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2780,(R Z5831 u103 103),Z2780,Z2780⟩⟩,⟨⟨(R u76 Z486 76),Z3874,Z6812,(R u76 Z486 76)⟩,⟨(R (R Z1436 u12 12) u60 60),(R Z4763 u8 8),(R Z7748 u98 98),(R (R Z1436 u12 12) u60 60)⟩,⟨Z2270,Z5493,Z2270,Z2270⟩,⟨Z2952,Z6036,Z2952,Z2952⟩⟩,⟨⟨(R u16 Z684 16),Z4176,Z7017,(R u16 Z684 16)⟩,⟨(R u24 (R u16 Z1626 16) 24),(R Z4872 u8 8),Z7841,(R u24 (R u16 Z1626 16) 24)⟩,⟨(R u45 Z2397 45),Z5593,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3232,Z6216,Z3232,Z3232⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3496,Z6524,(R u1 Z90 1)⟩,⟨(R u93 Z1088 93),(R (R Z4460 u60 60) u124 124),Z7494,(R u93 Z1088 93)⟩,⟨Z1947,(R Z5166 u103 103),Z1947,Z1947⟩,⟨(R u113 Z2605 113),(R (R (R Z5747 u60 60) u96 96) u124 124),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z294,Z3730,Z6636,Z294⟩,⟨Z1322,(R (R (R Z4639 u60 60) u103 103) u124 124),Z7618,Z1322⟩,⟨Z2162,(R (R Z5310 u60 60) u124 124),Z2162,Z2162⟩,⟨Z2812,Z5864,Z2812,Z2812⟩⟩,⟨⟨Z532,(R Z3980 u8 8),(R Z6847 u98 98),Z532⟩,⟨(R u93 Z1491 93),(R Z4800 u8 8),(R Z7773 u104 104),(R u93 Z1491 93)⟩,⟨(R u45 Z2306 45),Z5522,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z2996 u124 124),Z6080,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R Z774 u80 80),Z4220,(R (R Z7129 u98 98) u104 104),(R Z774 u80 80)⟩,⟨Z1771,(R (R (R Z4891 u8 8) u60 60) u124 124),Z1771,Z1771⟩,⟨Z2456,(R (R (R Z5629 u60 60) u103 103) u124 124),Z2456,Z2456⟩,⟨Z3272,Z6278,Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3577,(R Z6550 u98 98),(R u65 Z128 65)⟩,⟨(R Z1142 u88 88),(R Z4527 u96 96),(R Z7527 u98 98),(R Z1142 u88 88)⟩,⟨Z1987,(R (R Z5191 u60 60) u124 124),Z1987,Z1987⟩,⟨(R (R Z2678 u84 84) u124 124),Z5768,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z332,Z3773,Z6692,Z332⟩,⟨Z1358,(R (R Z4683 u60 60) u124 124),Z7698,Z1358⟩,⟨Z2204,Z5445,Z2204,Z2204⟩,⟨Z2843,Z5962,Z2843,Z2843⟩⟩,⟨⟨Z551,(R Z4023 u8 8),Z6863,Z551⟩,⟨(R u29 Z1507 29),(R (R Z4827 u8 8) u96 96),(R Z7797 u104 104),(R u29 Z1507 29)⟩,⟨(R u109 Z2328 109),Z5544,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3044,(R Z6130 u98 98),Z3044,Z3044⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4244 u60 60) u124 124),Z7204,(R u113 (R u65 Z875 65) 113)⟩,⟨Z1818,(R Z5091 u96 96),Z1818,Z1818⟩,⟨(R u49 Z2499 49),(R (R Z5669 u60 60) u124 124),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R (R Z3316 u96 96) u124 124),Z6378,(R (R Z3316 u96 96) u124 124),(R (R Z3316 u96 96) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3375,Z6422,(R u65 Z22 65)⟩,⟨(R Z986 u84 84),Z4354,Z7311,(R Z986 u84 84)⟩,⟨Z1838,(R Z5116 u96 96),Z1838,Z1838⟩,⟨(R u49 Z2524 49),(R Z5719 u96 96),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3651,Z6586,(R u65 Z227 65)⟩,⟨(R Z1197 u88 88),(R Z4557 u103 103),Z7552,(R Z1197 u88 88)⟩,⟨(R Z2052 u8 8),(R Z5258 u96 96),(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨Z2762,Z5809,Z2762,Z2762⟩⟩,⟨⟨(R u65 Z441 65),Z3847,Z6797,(R u65 Z441 65)⟩,⟨Z1406,(R (R Z4727 u60 60) u124 124),(R Z7735 u98 98),Z1406⟩,⟨Z2241,Z5477,Z2241,Z2241⟩,⟨(R (R Z2891 u88 88) u104 104),Z6012,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R (R u76 Z616 76) u80 80),Z4155,Z6991,(R (R u76 Z616 76) u80 80)⟩,⟨(R u29 Z1568 29),(R (R Z4857 u8 8) u96 96),Z7820,(R u29 Z1568 29)⟩,⟨(R u109 Z2364 109),(R (R Z5574 u60 60) u124 124),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3195,Z6184,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3454,Z6498,(R u1 Z42 1)⟩,⟨(R u20 Z1004 20),(R (R Z4411 u60 60) u124 124),Z7364,(R u20 Z1004 20)⟩,⟨(R u109 Z1917 109),(R Z5147 u96 96),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u49 Z2577 49),(R (R (R Z5735 u60 60) u96 96) u124 124),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z281,Z3710,(R Z6616 u104 104),Z281⟩,⟨(R u29 Z1255 29),(R (R Z4611 u60 60) u124 124),(R Z7595 u98 98),(R u29 Z1255 29)⟩,⟨Z2138,Z5283,Z2138,Z2138⟩,⟨Z2784,(R (R Z5840 u60 60) u124 124),Z2784,Z2784⟩⟩,⟨⟨Z492,Z3878,(R Z6831 u104 104),Z492⟩,⟨(R u29 Z1472 29),(R Z4770 u8 8),(R Z7754 u98 98),(R u29 Z1472 29)⟩,⟨(R u76 Z2277 76),Z5498,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R Z2969 u60 60),Z6052,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨Z715,Z4184,Z7054,Z715⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z4876 u8 8) u103 103),Z7847,(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2412 109),(R Z5601 u96 96),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3242,Z6238,Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3540,(R Z6533 u98 98),(R u1 Z100 1)⟩,⟨(R u24 Z1098 24),Z4487,Z7500,(R u24 Z1098 24)⟩,⟨Z1960,Z5173,Z1960,Z1960⟩,⟨(R u113 Z2615 113),(R (R (R Z5751 u60 60) u96 96) u124 124),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z298,Z3737,Z6656,Z298⟩,⟨Z1330,(R Z4647 u103 103),Z7625,Z1330⟩,⟨(R Z2184 u98 98),(R Z5423 u103 103),(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨Z2820,Z5868,Z2820,Z2820⟩⟩,⟨⟨(R Z536 u12 12),(R Z3991 u8 8),Z6851,(R Z536 u12 12)⟩,⟨(R u93 Z1495 93),(R (R Z4805 u8 8) u103 103),Z7777,(R u93 Z1495 93)⟩,⟨(R u109 Z2315 109),(R (R Z5529 u60 60) u124 124),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3018,Z6088,Z3018,Z3018⟩⟩,⟨⟨(R u16 Z787 16),Z4227,Z7138,(R u16 Z787 16)⟩,⟨Z1786,(R Z4899 u8 8),Z1786,Z1786⟩,⟨(R (R Z2483 u80 80) u104 104),(R (R Z5647 u60 60) u124 124),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3279,Z6350,Z3279,Z3279⟩⟩⟩,⟨⟨⟨Z141,Z3591,(R Z6557 u98 98),Z141⟩,⟨(R Z1147 u88 88),(R Z4534 u96 96),Z7533,(R Z1147 u88 88)⟩,⟨Z1999,Z5213,Z1999,Z1999⟩,⟨(R u113 Z2708 113),(R (R Z5780 u60 60) u124 124),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z348 u103 103),Z3795,Z6707,(R Z348 u103 103)⟩,⟨Z1369,Z4694,Z7703,Z1369⟩,⟨Z2212,(R Z5454 u96 96),Z2212,Z2212⟩,⟨(R u24 Z2850 24),Z5976,(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨Z557,(R Z4035 u8 8),Z6872,Z557⟩,⟨(R u93 Z1531 93),(R Z4836 u8 8),(R Z7801 u104 104),(R u93 Z1531 93)⟩,⟨(R u45 Z2332 45),Z5554,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3048 u124 124),Z6136,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z908,Z4315,Z7211,Z908⟩,⟨Z1822,Z5096,Z1822,Z1822⟩,⟨(R u113 Z2508 113),(R Z5682 u103 103),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3320,Z6386,Z3320,Z3320⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3328,Z6396,(R u1 Z5 1)⟩,⟨(R Z932 u84 84),Z4331,(R Z7251 u98 98),(R Z932 u84 84)⟩,⟨Z1827,Z5101,Z1827,Z1827⟩,⟨(R u113 Z2513 113),(R (R Z5699 u60 60) u124 124),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u76 Z178 76),Z3632,(R Z6564 u98 98),(R u76 Z178 76)⟩,⟨(R u24 Z1155 24),(R (R (R Z4541 u60 60) u96 96) u124 124),(R Z7539 u104 104),(R u24 Z1155 24)⟩,⟨Z2031,Z5220,Z2031,Z2031⟩,⟨Z2734,(R Z5792 u103 103),Z2734,Z2734⟩⟩,⟨⟨Z380,Z3811,Z6750,Z380⟩,⟨Z1383,Z4707,(R Z7709 u104 104),Z1383⟩,⟨Z2224,(R Z5459 u96 96),Z2224,Z2224⟩,⟨(R u24 Z2859 24),(R Z5990 u98 98),(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R u76 Z599 76),(R Z4043 u8 8),Z6887,(R u76 Z599 76)⟩,⟨(R u93 Z1536 93),(R Z4842 u8 8),(R Z7807 u104 104),(R u93 Z1536 93)⟩,⟨(R u45 Z2337 45),(R Z5560 u103 103),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6148,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3386,Z6432,(R u65 Z27 65)⟩,⟨(R u20 Z993 20),(R Z4378 u96 96),Z7316,(R u20 Z993 20)⟩,⟨(R (R Z1865 u98 98) u104 104),Z5131,(R (R Z1865 u98 98) u104 104),(R (R Z1865 u98 98) u104 104)⟩,⟨(R u49 Z2530 49),(R Z5724 u96 96),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z255,Z3677,Z6594,Z255⟩,⟨(R u24 Z1203 24),(R (R Z4579 u60 60) u124 124),Z7562,(R u24 Z1203 24)⟩,⟨(R u45 Z2084 45),(R Z5263 u96 96),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2771,(R (R (R Z5820 u60 60) u103 103) u124 124),Z2771,Z2771⟩⟩,⟨⟨Z466,Z3855,Z6804,Z466⟩,⟨Z1411,(R Z4754 u8 8),(R (R Z7741 u98 98) u104 104),Z1411⟩,⟨Z2253,(R Z5482 u103 103),Z2253,Z2253⟩,⟨(R u113 Z2927 113),Z6021,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4164,(R Z7001 u104 104),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1593 93),(R Z4862 u8 8),Z7826,(R u93 Z1593 93)⟩,⟨(R u45 Z2384 45),Z5579,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3207,Z6198,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3463,Z6508,(R u65 Z64 65)⟩,⟨(R u20 Z1009 20),(R Z4428 u96 96),Z7386,(R u20 Z1009 20)⟩,⟨Z1936,Z5158,Z1936,Z1936⟩,⟨(R u49 Z2588 49),(R (R (R Z5740 u60 60) u96 96) u124 124),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z286,Z3719,(R Z6621 u104 104),Z286⟩,⟨(R u93 Z1292 93),(R Z4623 u103 103),(R Z7605 u104 104),(R u93 Z1292 93)⟩,⟨Z2154,(R (R Z5295 u60 60) u124 124),Z2154,Z2154⟩,⟨Z2796,(R (R Z5851 u60 60) u124 124),Z2796,Z2796⟩⟩,⟨⟨(R u76 Z500 76),Z3883,(R (R Z6840 u98 98) u104 104),(R u76 Z500 76)⟩,⟨(R u93 Z1484 93),(R (R Z4776 u8 8) u103 103),(R Z7765 u98 98),(R u93 Z1484 93)⟩,⟨(R Z2289 u124 124),(R (R Z5503 u60 60) u124 124),(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨Z2982,Z6066,Z2982,Z2982⟩⟩,⟨⟨Z722,Z4196,(R Z7087 u104 104),Z722⟩,⟨Z1733,(R (R Z4881 u8 8) u103 103),Z1733,Z1733⟩,⟨Z2435,Z5608,Z2435,Z2435⟩,⟨Z3260,Z6258,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3563,(R (R Z6540 u98 98) u104 104),(R u65 Z115 65)⟩,⟨Z1114,(R (R Z4504 u60 60) u124 124),Z7516,Z1114⟩,⟨(R Z1974 u104 104),Z5182,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u20 Z2647 20),(R (R Z5758 u60 60) u124 124),(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨(R Z321 u8 8),Z3758,Z6668,(R Z321 u8 8)⟩,⟨Z1348,(R (R Z4662 u60 60) u124 124),(R Z7691 u98 98),Z1348⟩,⟨Z2189,Z5434,Z2189,Z2189⟩,⟨Z2835,Z5919,Z2835,Z2835⟩⟩,⟨⟨(R u76 Z543 76),(R (R Z4008 u8 8) u96 96),(R Z6856 u104 104),(R u76 Z543 76)⟩,⟨Z1500,(R Z4817 u8 8),Z7784,Z1500⟩,⟨(R u109 Z2320 109),(R Z5536 u96 96),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3024 u60 60),Z6106,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨(R u16 (R (R Z803 u8 8) u12 12) 16),Z4236,(R Z7151 u104 104),(R u16 (R (R Z803 u8 8) u12 12) 16)⟩,⟨Z1799,(R Z5062 u96 96),Z1799,Z1799⟩,⟨(R u49 Z2490 49),(R Z5656 u96 96),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3293,(R Z6364 u98 98),Z3293,Z3293⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3339,Z6408,(R u1 Z11 1)⟩,⟨(R u20 Z941 20),Z4336,(R Z7266 u104 104),(R u20 Z941 20)⟩,⟨Z1831,Z5106,Z1831,Z1831⟩,⟨(R u113 Z2517 113),(R Z5708 u96 96),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z190 u84 84),Z3639,(R Z6572 u104 104),(R Z190 u84 84)⟩,⟨Z1186,(R Z4547 u96 96),(R Z7543 u104 104),Z1186⟩,⟨Z2036,(R Z5236 u96 96),Z2036,Z2036⟩,⟨Z2748,Z5798,Z2748,Z2748⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z3818,Z6758,(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1393,(R (R Z4712 u60 60) u124 124),Z7718,Z1393⟩,⟨Z2232,(R Z5463 u96 96),Z2232,Z2232⟩,⟨Z2868,(R Z5998 u104 104),Z2868,Z2868⟩⟩,⟨⟨(R u76 Z606 76),Z4122,(R Z6951 u104 104),(R u76 Z606 76)⟩,⟨(R u29 Z1555 29),(R (R Z4850 u8 8) u96 96),(R Z7811 u104 104),(R u29 Z1555 29)⟩,⟨(R u109 Z2357 109),(R Z5564 u103 103),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6156,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3420,Z6440,(R u65 Z34 65)⟩,⟨(R u20 Z997 20),(R Z4392 u103 103),Z7326,(R u20 Z997 20)⟩,⟨(R (R Z1870 u98 98) u104 104),(R Z5139 u96 96),(R (R Z1870 u98 98) u104 104),(R (R Z1870 u98 98) u104 104)⟩,⟨(R u113 Z2552 113),(R (R Z5728 u96 96) u103 103),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z268 u8 8),Z3684,(R Z6606 u104 104),(R Z268 u8 8)⟩,⟨(R u24 Z1210 24),(R Z4591 u103 103),(R Z7580 u104 104),(R u24 Z1210 24)⟩,⟨(R u109 Z2115 109),Z5270,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2775,(R Z5827 u103 103),Z2775,Z2775⟩⟩,⟨⟨(R Z482 u12 12),Z3866,Z6809,(R Z482 u12 12)⟩,⟨(R u20 Z1415 20),(R Z4759 u8 8),(R (R Z7745 u98 98) u104 104),(R u20 Z1415 20)⟩,⟨(R (R Z2267 u12 12) u60 60),Z5489,(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,⟨(R u113 Z2939 113),Z6028,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4172,(R Z7010 u104 104),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u24 (R u16 Z1623 16) 24),(R (R Z4868 u8 8) u103 103),Z7835,(R u24 (R u16 Z1623 16) 24)⟩,⟨(R u45 Z2394 45),(R (R Z5585 u60 60) u124 124),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3216,Z6210,Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3471,Z6516,(R Z87 u98 98)⟩,⟨(R u93 Z1077 93),Z4455,(R Z7491 u98 98),(R u93 Z1077 93)⟩,⟨Z1943,(R (R Z5162 u60 60) u124 124),Z1943,Z1943⟩,⟨(R u113 Z2602 113),(R (R (R Z5744 u60 60) u96 96) u124 124),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z290,Z3726,Z6630,Z290⟩,⟨Z1307,(R Z4631 u103 103),(R Z7610 u104 104),Z1307⟩,⟨Z2159,Z5306,Z2159,Z2159⟩,⟨Z2807,(R (R Z5860 u60 60) u124 124),Z2807,Z2807⟩⟩,⟨⟨Z510,Z3892,(R Z6844 u98 98),Z510⟩,⟨(R u93 Z1488 93),(R (R (R Z4781 u8 8) u60 60) u124 124),(R Z7770 u104 104),(R u93 Z1488 93)⟩,⟨(R u45 Z2301 45),Z5516,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z2993 u124 124),Z6074,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R Z771 u80 80),(R Z4212 u96 96),Z7092,(R Z771 u80 80)⟩,⟨Z1737,(R Z4888 u8 8),Z1737,Z1737⟩,⟨(R u16 Z2453 16),(R (R Z5622 u60 60) u124 124),(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3266,Z6270,Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3569,(R Z6544 u98 98),(R u65 Z125 65)⟩,⟨Z1139,(R Z4520 u96 96),(R (R Z7523 u98 98) u104 104),Z1139⟩,⟨Z1980,Z5188,Z1980,Z1980⟩,⟨(R Z2675 u124 124),(R Z5764 u103 103),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z328,Z3765,Z6682,Z328⟩,⟨Z1355,Z4668,(R Z7695 u98 98),Z1355⟩,⟨Z2198,Z5441,Z2198,Z2198⟩,⟨(R Z2839 u103 103),Z5956,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u76 Z547 76),(R Z4016 u8 8),(R Z6860 u104 104),(R u76 Z547 76)⟩,⟨(R u29 Z1504 29),(R Z4822 u8 8),Z7792,(R u29 Z1504 29)⟩,⟨(R u109 Z2324 109),(R Z5541 u96 96),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3041,Z6120,Z3041,Z3041⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4241 u60 60) u124 124),Z7168,(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1814 u103 103),(R (R Z5070 u60 60) u124 124),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2495 49),(R (R (R Z5660 u60 60) u96 96) u124 124),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R (R Z3313 u96 96) u124 124),(R Z6372 u104 104),(R (R Z3313 u96 96) u124 124),(R (R Z3313 u96 96) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3359,Z6416,(R u65 Z19 65)⟩,⟨(R Z983 u84 84),Z4346,Z7307,(R Z983 u84 84)⟩,⟨Z1835,Z5111,Z1835,Z1835⟩,⟨(R u113 Z2521 113),(R (R (R Z5714 u60 60) u96 96) u124 124),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3645,Z6580,(R u1 Z201 1)⟩,⟨Z1193,(R Z4552 u96 96),Z7547,Z1193⟩,⟨Z2044,Z5252,Z2044,Z2044⟩,⟨Z2755,(R (R Z5804 u60 60) u124 124),Z2755,Z2755⟩⟩,⟨⟨(R u1 Z408 1),Z3829,Z6793,(R u1 Z408 1)⟩,⟨Z1400,(R (R Z4723 u60 60) u124 124),Z7732,Z1400⟩,⟨Z2238,Z5474,Z2238,Z2238⟩,⟨(R Z2888 u88 88),Z6006,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R (R u76 Z613 76) u80 80),(R Z4146 u96 96),(R Z6982 u98 98),(R (R u76 Z613 76) u80 80)⟩,⟨(R u29 Z1565 29),(R (R Z4854 u8 8) u96 96),(R Z7817 u104 104),(R u29 Z1565 29)⟩,⟨(R u109 Z2361 109),(R (R Z5569 u60 60) u124 124),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3181,Z6178,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3430,Z6448,(R u1 Z38 1)⟩,⟨(R u24 (R u20 Z1001 20) 24),Z4402,(R (R Z7354 u98 98) u104 104),(R u24 (R u20 Z1001 20) 24)⟩,⟨(R u45 Z1886 45),(R Z5143 u96 96),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R Z2574 u98 98),(R Z5732 u96 96),(R Z2574 u98 98),(R Z2574 u98 98)⟩⟩,⟨⟨Z275,Z3691,(R Z6613 u104 104),Z275⟩,⟨(R u24 (R u20 Z1219 20) 24),Z4599,(R Z7591 u98 98),(R u24 (R u20 Z1219 20) 24)⟩,⟨(R u109 Z2128 109),Z5280,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2781,(R (R (R Z5832 u60 60) u103 103) u124 124),Z2781,Z2781⟩⟩,⟨⟨(R u76 Z488 76),Z3875,Z6813,(R u76 Z488 76)⟩,⟨(R u76 Z1442 76),(R (R (R Z4765 u8 8) u60 60) u124 124),(R Z7749 u98 98),(R u76 Z1442 76)⟩,⟨(R u76 Z2272 76),Z5494,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z2963,Z6046,Z2963,Z2963⟩⟩,⟨⟨Z688,(R (R Z4178 u60 60) u124 124),Z7022,Z688⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z4873 u8 8) u60 60) u124 124),Z7844,(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 Z2398 45),(R (R Z5595 u60 60) u124 124),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3234,Z6218,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3505,Z6526,(R u1 Z91 1)⟩,⟨Z1091,Z4467,Z7495,Z1091⟩,⟨Z1948,(R Z5168 u103 103),Z1948,Z1948⟩,⟨(R u113 Z2612 113),(R Z5748 u96 96),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z295,Z3732,Z6644,Z295⟩,⟨Z1323,(R (R (R Z4640 u60 60) u103 103) u124 124),Z7619,Z1323⟩,⟨Z2165,(R (R Z5311 u60 60) u124 124),Z2165,Z2165⟩,⟨Z2815,Z5865,Z2815,Z2815⟩⟩,⟨⟨(R Z533 u12 12),(R Z3981 u8 8),(R Z6848 u104 104),(R Z533 u12 12)⟩,⟨(R u93 Z1492 93),(R (R Z4802 u8 8) u96 96),(R Z7774 u104 104),(R u93 Z1492 93)⟩,⟨(R u45 Z2312 45),(R Z5524 u103 103),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z2998 u124 124),Z6082,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z776,(R Z4222 u103 103),(R Z7130 u98 98),Z776⟩,⟨Z1772,(R (R (R Z4895 u8 8) u60 60) u124 124),Z1772,Z1772⟩,⟨Z2467,(R (R Z5635 u60 60) u124 124),Z2467,Z2467⟩,⟨Z3273,Z6284,Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3578,(R Z6552 u98 98),(R u65 Z129 65)⟩,⟨(R Z1143 u88 88),(R Z4528 u96 96),(R Z7528 u98 98),(R Z1143 u88 88)⟩,⟨Z1989,Z5192,Z1989,Z1989⟩,⟨(R (R Z2679 u84 84) u124 124),(R (R Z5771 u60 60) u124 124),(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨Z334,Z3774,Z6694,Z334⟩,⟨Z1359,(R (R Z4684 u60 60) u124 124),Z7699,Z1359⟩,⟨Z2209,(R Z5446 u103 103),Z2209,Z2209⟩,⟨(R u24 Z2844 24),Z5966,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨Z554,(R Z4025 u8 8),Z6864,Z554⟩,⟨(R u29 Z1508 29),(R Z4829 u8 8),(R Z7798 u104 104),(R u29 Z1508 29)⟩,⟨Z2329,Z5545,Z2329,Z2329⟩,⟨Z3045,(R Z6131 u98 98),Z3045,Z3045⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4247,(R Z7205 u98 98),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1819,Z5093,Z1819,Z1819⟩,⟨(R u49 Z2505 49),Z5673,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3317,Z6380,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3376,Z6424,(R u65 Z23 65)⟩,⟨Z988,Z4356,(R Z7312 u104 104),Z988⟩,⟨Z1852,Z5118,Z1852,Z1852⟩,⟨(R u49 Z2525 49),(R Z5720 u96 96),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3671,Z6587,(R u65 Z232 65)⟩,⟨(R Z1198 u88 88),(R Z4558 u103 103),Z7553,(R Z1198 u88 88)⟩,⟨(R Z2053 u8 8),(R Z5259 u96 96),(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨Z2763,(R (R Z5811 u60 60) u124 124),Z2763,Z2763⟩⟩,⟨⟨(R u65 Z446 65),Z3848,(R Z6798 u104 104),(R u65 Z446 65)⟩,⟨Z1407,(R (R Z4728 u60 60) u124 124),(R Z7736 u98 98),Z1407⟩,⟨Z2242,(R (R Z5478 u60 60) u124 124),Z2242,Z2242⟩,⟨(R (R Z2892 u88 88) u104 104),Z6014,(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R (R u76 Z617 76) u80 80),Z4156,(R Z6992 u98 98),(R (R u76 Z617 76) u80 80)⟩,⟨(R u29 Z1569 29),(R (R Z4858 u8 8) u96 96),Z7821,(R u29 Z1569 29)⟩,⟨(R u109 Z2365 109),Z5575,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3198,Z6192,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3455,Z6500,(R u1 Z44 1)⟩,⟨(R u20 Z1005 20),(R (R Z4412 u60 60) u124 124),Z7365,(R u20 Z1005 20)⟩,⟨(R Z1920 u103 103),Z5148,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2578 49),(R Z5736 u96 96),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z282,Z3712,(R Z6617 u104 104),Z282⟩,⟨Z1278,(R (R Z4612 u60 60) u124 124),(R Z7597 u104 104),Z1278⟩,⟨Z2145,(R Z5286 u103 103),Z2145,Z2145⟩,⟨Z2785,(R (R Z5844 u60 60) u124 124),Z2785,Z2785⟩⟩,⟨⟨(R u76 Z496 76),Z3879,Z6833,(R u76 Z496 76)⟩,⟨(R u29 Z1473 29),(R Z4771 u8 8),(R Z7756 u98 98),(R u29 Z1473 29)⟩,⟨Z2279,Z5499,Z2279,Z2279⟩,⟨(R Z2970 u60 60),Z6058,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z718 u80 80),Z4186,Z7082,(R Z718 u80 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z4877 u8 8) u103 103),Z7848,(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 Z2420 109),(R Z5602 u96 96),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3245,Z6240,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3547,(R Z6534 u98 98),(R u1 Z101 1)⟩,⟨(R u24 Z1099 24),Z4490,(R Z7512 u98 98),(R u24 Z1099 24)⟩,⟨Z1970,(R (R Z5175 u60 60) u124 124),Z1970,Z1970⟩,⟨(R u113 Z2616 113),(R Z5752 u96 96),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z299,Z3738,Z6658,Z299⟩,⟨Z1335,(R Z4648 u103 103),Z7626,Z1335⟩,⟨Z2185,Z5425,Z2185,Z2185⟩,⟨Z2822,(R (R Z5869 u60 60) u124 124),Z2822,Z2822⟩⟩,⟨⟨(R Z537 u12 12),(R Z3995 u8 8),Z6852,(R Z537 u12 12)⟩,⟨(R u93 Z1496 93),(R Z4809 u8 8),Z7778,(R u93 Z1496 93)⟩,⟨(R u109 Z2316 109),Z5531,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3019,Z6092,Z3019,Z3019⟩⟩,⟨⟨(R u16 Z793 16),Z4231,Z7139,(R u16 Z793 16)⟩,⟨Z1787,(R (R (R Z4901 u8 8) u60 60) u124 124),Z1787,Z1787⟩,⟨(R Z2484 u80 80),(R (R Z5650 u60 60) u124 124),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3280,Z6352,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z3595,(R Z6558 u98 98),(R (R Z163 u8 8) u12 12)⟩,⟨Z1148,(R Z4535 u96 96),Z7534,Z1148⟩,⟨Z2000,(R Z5214 u103 103),Z2000,Z2000⟩,⟨(R u113 Z2713 113),(R (R Z5783 u60 60) u124 124),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z349 u103 103),Z3797,Z6708,(R Z349 u103 103)⟩,⟨Z1370,(R (R Z4698 u60 60) u124 124),Z7704,Z1370⟩,⟨Z2214,(R Z5455 u96 96),Z2214,Z2214⟩,⟨Z2852,Z5978,Z2852,Z2852⟩⟩,⟨⟨Z564,(R Z4036 u8 8),Z6873,Z564⟩,⟨(R u93 Z1532 93),(R (R Z4838 u8 8) u96 96),(R Z7803 u104 104),(R u93 Z1532 93)⟩,⟨(R u45 Z2333 45),Z5555,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3049 u124 124),(R Z6138 u104 104),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z926,Z4319,Z7221,Z926⟩,⟨Z1823,Z5097,Z1823,Z1823⟩,⟨(R u113 Z2509 113),(R (R (R Z5684 u60 60) u103 103) u124 124),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3321,Z6388,Z3321,Z3321⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3333,Z6398,(R u1 Z6 1)⟩,⟨(R Z933 u84 84),Z4333,(R Z7257 u104 104),(R Z933 u84 84)⟩,⟨Z1828,Z5103,Z1828,Z1828⟩,⟨(R u113 Z2514 113),(R (R Z5702 u60 60) u124 124),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z180,Z3633,(R Z6565 u98 98),Z180⟩,⟨(R u24 Z1158 24),(R (R (R Z4542 u60 60) u96 96) u124 124),(R Z7540 u104 104),(R u24 Z1158 24)⟩,⟨Z2032,(R Z5224 u96 96),Z2032,Z2032⟩,⟨Z2737,(R (R (R Z5793 u60 60) u103 103) u124 124),Z2737,Z2737⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z3813,(R Z6754 u98 98),(R (R Z400 u80 80) u88 88)⟩,⟨Z1384,(R (R Z4709 u60 60) u124 124),(R Z7710 u104 104),Z1384⟩,⟨Z2225,(R Z5460 u96 96),Z2225,Z2225⟩,⟨(R u24 Z2860 24),(R Z5992 u98 98),(R u24 Z2860 24),(R u24 Z2860 24)⟩⟩,⟨⟨(R u76 Z600 76),(R Z4044 u8 8),Z6918,(R u76 Z600 76)⟩,⟨(R Z1552 u96 96),(R Z4844 u8 8),(R Z7808 u104 104),(R Z1552 u96 96)⟩,⟨(R u45 Z2338 45),(R Z5561 u103 103),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6150,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3390,Z6434,(R u65 Z28 65)⟩,⟨(R u24 (R u20 Z994 20) 24),Z4387,Z7317,(R u24 (R u20 Z994 20) 24)⟩,⟨(R (R Z1866 u98 98) u104 104),(R (R Z5135 u60 60) u124 124),(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,⟨(R u49 Z2532 49),(R (R Z5725 u96 96) u103 103),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z256,Z3680,Z6596,Z256⟩,⟨(R u24 Z1205 24),(R (R Z4580 u60 60) u124 124),Z7565,(R u24 Z1205 24)⟩,⟨(R u45 Z2089 45),(R Z5264 u96 96),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2772,(R Z5823 u103 103),Z2772,Z2772⟩⟩,⟨⟨Z477,Z3856,Z6805,Z477⟩,⟨Z1412,(R Z4755 u8 8),(R (R Z7742 u98 98) u104 104),Z1412⟩,⟨(R Z2264 u12 12),(R Z5483 u103 103),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u113 Z2928 113),Z6022,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4167,Z7003,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1594 93),(R Z4863 u8 8),Z7831,(R u93 Z1594 93)⟩,⟨(R u45 Z2385 45),Z5580,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3208,(R Z6202 u104 104),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3465,Z6510,(R u65 Z66 65)⟩,⟨(R u29 Z1044 29),Z4435,Z7390,(R u29 Z1044 29)⟩,⟨Z1937,Z5159,Z1937,Z1937⟩,⟨(R u49 Z2589 49),(R Z5741 u96 96),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z287,Z3721,(R Z6622 u104 104),Z287⟩,⟨(R u93 Z1293 93),(R Z4624 u103 103),(R Z7606 u104 104),(R u93 Z1293 93)⟩,⟨Z2156,(R (R Z5300 u60 60) u124 124),Z2156,Z2156⟩,⟨Z2797,(R (R Z5854 u60 60) u124 124),Z2797,Z2797⟩⟩,⟨⟨(R u76 Z501 76),Z3884,(R Z6841 u98 98),(R u76 Z501 76)⟩,⟨(R u93 Z1485 93),(R Z4777 u8 8),(R Z7767 u98 98),(R u93 Z1485 93)⟩,⟨(R u45 Z2297 45),(R (R Z5506 u60 60) u124 124),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2989,Z6068,Z2989,Z2989⟩⟩,⟨⟨Z724,Z4203,Z7088,Z724⟩,⟨Z1734,(R (R Z4882 u8 8) u103 103),Z1734,Z1734⟩,⟨(R u16 Z2442 16),(R Z5609 u103 103),(R u16 Z2442 16),(R u16 Z2442 16)⟩,⟨Z3261,(R Z6262 u104 104),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3564,(R Z6541 u98 98),(R u65 Z116 65)⟩,⟨Z1120,Z4507,Z7517,Z1120⟩,⟨(R Z1975 u98 98),(R (R Z5184 u60 60) u124 124),(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R Z2649 u60 60),Z5760,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R Z322 u8 8),Z3759,Z6672,(R Z322 u8 8)⟩,⟨Z1349,(R (R Z4663 u60 60) u124 124),(R Z7692 u98 98),Z1349⟩,⟨Z2192,Z5436,Z2192,Z2192⟩,⟨(R Z2836 u103 103),(R Z5922 u104 104),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u76 Z544 76),(R Z4011 u8 8),(R Z6857 u104 104),(R u76 Z544 76)⟩,⟨(R u29 Z1501 29),(R (R Z4818 u8 8) u103 103),Z7785,(R u29 Z1501 29)⟩,⟨(R u109 Z2321 109),(R Z5537 u96 96),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3025,Z6108,Z3025,Z3025⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4238,Z7152,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1800,Z5064,Z1800,Z1800⟩,⟨(R u49 Z2491 49),(R Z5657 u96 96),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3298,Z6366,Z3298,Z3298⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3351,(R Z6410 u98 98),(R u1 Z12 1)⟩,⟨Z962,(R Z4339 u103 103),(R Z7269 u104 104),Z962⟩,⟨Z1832,(R Z5107 u103 103),Z1832,Z1832⟩,⟨(R u113 Z2518 113),(R (R Z5709 u96 96) u103 103),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z194,Z3641,Z6574,Z194⟩,⟨Z1187,(R Z4548 u96 96),(R Z7544 u104 104),Z1187⟩,⟨Z2038,Z5237,Z2038,Z2038⟩,⟨Z2749,(R (R Z5799 u60 60) u124 124),Z2749,Z2749⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z3821,(R Z6769 u98 98),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1394,Z4715,Z7722,Z1394⟩,⟨Z2235,Z5464,Z2235,Z2235⟩,⟨Z2871,(R Z6000 u104 104),Z2871,Z2871⟩⟩,⟨⟨(R u76 Z607 76),Z4124,Z6952,(R u76 Z607 76)⟩,⟨(R u29 Z1556 29),(R (R (R Z4851 u8 8) u96 96) u103 103),(R Z7813 u104 104),(R u29 Z1556 29)⟩,⟨(R u109 Z2358 109),(R Z5565 u103 103),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3158,Z6160,Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z35,Z3422,Z6442,Z35⟩,⟨(R u20 Z998 20),Z4395,(R Z7343 u98 98),(R u20 Z998 20)⟩,⟨Z1871,(R (R Z5140 u96 96) u103 103),Z1871,Z1871⟩,⟨(R u113 Z2553 113),(R (R (R (R Z5729 u60 60) u96 96) u103 103) u124 124),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z269 u8 8),Z3688,(R Z6608 u104 104),(R Z269 u8 8)⟩,⟨(R u24 (R u20 Z1212 20) 24),(R Z4592 u103 103),Z7582,(R u24 (R u20 Z1212 20) 24)⟩,⟨(R u109 Z2116 109),Z5271,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2776,(R Z5828 u103 103),Z2776,Z2776⟩⟩,⟨⟨(R Z483 u12 12),Z3868,(R Z6810 u104 104),(R Z483 u12 12)⟩,⟨(R u20 Z1418 20),(R (R Z4760 u8 8) u103 103),(R (R Z7746 u98 98) u104 104),(R u20 Z1418 20)⟩,⟨(R (R Z2268 u12 12) u60 60),Z5490,(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,⟨Z2942,Z6030,Z2942,Z2942⟩⟩,⟨⟨Z671,Z4174,(R Z7011 u104 104),Z671⟩,⟨(R u24 Z1624 24),(R Z4869 u8 8),Z7836,(R u24 Z1624 24)⟩,⟨(R u45 Z2395 45),Z5586,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3228,Z6212,Z3228,Z3228⟩⟩⟩,⟨⟨⟨Z88,Z3472,Z6518,Z88⟩,⟨(R u93 Z1082 93),(R (R Z4458 u60 60) u124 124),Z7492,(R u93 Z1082 93)⟩,⟨Z1945,Z5163,Z1945,Z1945⟩,⟨(R u113 Z2603 113),(R Z5745 u96 96),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z291,Z3727,Z6632,Z291⟩,⟨Z1315,(R Z4635 u103 103),(R Z7611 u104 104),Z1315⟩,⟨Z2160,(R (R Z5307 u60 60) u124 124),Z2160,Z2160⟩,⟨Z2809,(R (R Z5861 u60 60) u124 124),Z2809,Z2809⟩⟩,⟨⟨Z512,(R Z3978 u8 8),(R Z6845 u98 98),Z512⟩,⟨(R u93 Z1489 93),(R Z4783 u8 8),(R Z7771 u104 104),(R u93 Z1489 93)⟩,⟨(R u45 Z2302 45),(R (R Z5518 u60 60) u124 124),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R Z2994 u124 124),Z6076,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R Z772 u80 80),Z4215,Z7093,(R Z772 u80 80)⟩,⟨Z1765,(R Z4889 u8 8),Z1765,Z1765⟩,⟨(R u16 Z2454 16),(R Z5626 u103 103),(R u16 Z2454 16),(R u16 Z2454 16)⟩,⟨Z3267,Z6272,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3570,(R Z6546 u98 98),(R u65 Z126 65)⟩,⟨Z1140,(R (R Z4522 u96 96) u103 103),(R Z7524 u98 98),Z1140⟩,⟨Z1983,Z5189,Z1983,Z1983⟩,⟨(R (R Z2676 u84 84) u124 124),(R (R (R Z5765 u60 60) u103 103) u124 124),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨Z329,Z3767,Z6684,Z329⟩,⟨Z1356,Z4671,(R Z7696 u98 98),Z1356⟩,⟨Z2199,Z5442,Z2199,Z2199⟩,⟨Z2840,Z5958,Z2840,Z2840⟩⟩,⟨⟨(R u76 Z548 76),(R (R Z4019 u8 8) u103 103),(R Z6861 u104 104),(R u76 Z548 76)⟩,⟨(R u29 Z1505 29),(R (R (R Z4823 u8 8) u60 60) u124 124),Z7794,(R u29 Z1505 29)⟩,⟨(R u109 Z2325 109),Z5542,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3042,Z6126,Z3042,Z3042⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4242 u60 60) u124 124),Z7174,(R u113 (R u65 Z866 65) 113)⟩,⟨Z1815,Z5071,Z1815,Z1815⟩,⟨(R u49 Z2496 49),(R Z5662 u96 96),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R Z3314 u96 96),Z6374,(R Z3314 u96 96),(R Z3314 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3372,(R Z6418 u104 104),(R u65 Z20 65)⟩,⟨(R Z984 u84 84),Z4351,Z7309,(R Z984 u84 84)⟩,⟨Z1836,(R (R Z5112 u60 60) u124 124),Z1836,Z1836⟩,⟨Z2522,(R (R Z5717 u96 96) u103 103),Z2522,Z2522⟩⟩,⟨⟨(R u65 Z221 65),Z3647,Z6582,(R u65 Z221 65)⟩,⟨(R Z1195 u88 88),Z4553,Z7548,(R Z1195 u88 88)⟩,⟨Z2047,Z5253,Z2047,Z2047⟩,⟨Z2756,Z5807,Z2756,Z2756⟩⟩,⟨⟨(R u65 Z434 65),Z3830,Z6795,(R u65 Z434 65)⟩,⟨Z1401,(R (R Z4724 u60 60) u124 124),(R (R Z7733 u98 98) u104 104),Z1401⟩,⟨Z2239,Z5475,Z2239,Z2239⟩,⟨(R (R Z2889 u88 88) u104 104),Z6008,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R (R u76 Z614 76) u80 80),(R Z4147 u96 96),(R Z6984 u104 104),(R (R u76 Z614 76) u80 80)⟩,⟨(R u29 Z1566 29),(R (R Z4855 u8 8) u96 96),Z7818,(R u29 Z1566 29)⟩,⟨(R u109 Z2362 109),Z5571,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3182,Z6180,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3451,(R Z6494 u98 98),(R u1 Z39 1)⟩,⟨(R u24 (R u20 Z1002 20) 24),Z4403,(R Z7356 u98 98),(R u24 (R u20 Z1002 20) 24)⟩,⟨(R u109 Z1905 109),(R (R (R Z5145 u60 60) u96 96) u124 124),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2575,(R Z5733 u96 96),Z2575,Z2575⟩⟩,⟨⟨Z276,Z3707,(R Z6614 u104 104),Z276⟩,⟨(R u24 (R Z1225 u8 8) 24),Z4603,(R Z7592 u98 98),(R u24 (R Z1225 u8 8) 24)⟩,⟨Z2133,Z5281,Z2133,Z2133⟩,⟨Z2782,(R (R (R Z5835 u60 60) u103 103) u124 124),Z2782,Z2782⟩⟩,⟨⟨(R u76 Z489 76),Z3876,(R Z6829 u98 98),(R u76 Z489 76)⟩,⟨(R (R (R Z1461 u84 84) u96 96) u124 124),(R Z4767 u8 8),(R Z7750 u98 98),(R (R (R Z1461 u84 84) u96 96) u124 124)⟩,⟨Z2273,(R (R Z5496 u60 60) u124 124),Z2273,Z2273⟩,⟨Z2965,Z6048,Z2965,Z2965⟩⟩,⟨⟨Z696,(R (R Z4179 u60 60) u124 124),Z7029,Z696⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z4874 u8 8),Z7845,(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2409 109),(R Z5598 u96 96),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3235,Z6224,Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3506,Z6530,(R u1 Z92 1)⟩,⟨Z1095,Z4479,Z7496,Z1095⟩,⟨Z1949,(R (R (R Z5169 u60 60) u103 103) u124 124),Z1949,Z1949⟩,⟨(R u113 Z2613 113),(R Z5749 u96 96),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z296,Z3733,Z6652,Z296⟩,⟨Z1327,(R Z4643 u103 103),Z7621,Z1327⟩,⟨Z2178,(R Z5420 u96 96),Z2178,Z2178⟩,⟨Z2817,(R (R Z5866 u60 60) u124 124),Z2817,Z2817⟩⟩,⟨⟨(R Z534 u12 12),(R Z3983 u8 8),Z6849,(R Z534 u12 12)⟩,⟨(R u93 Z1493 93),(R Z4803 u8 8),(R Z7775 u104 104),(R u93 Z1493 93)⟩,⟨(R u109 Z2313 109),Z5526,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2999,Z6084,Z2999,Z2999⟩⟩,⟨⟨(R u16 Z780 16),(R Z4223 u103 103),(R Z7131 u98 98),(R u16 Z780 16)⟩,⟨Z1782,(R Z4897 u8 8),Z1782,Z1782⟩,⟨Z2473,(R (R Z5640 u60 60) u124 124),Z2473,Z2473⟩,⟨Z3274,Z6286,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3582,(R Z6554 u98 98),(R u65 Z130 65)⟩,⟨(R Z1144 u88 88),(R Z4531 u96 96),(R Z7531 u104 104),(R Z1144 u88 88)⟩,⟨Z1996,Z5208,Z1996,Z1996⟩,⟨(R (R Z2680 u84 84) u124 124),Z5774,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨Z340,Z3793,Z6704,Z340⟩,⟨Z1360,Z4687,Z7700,Z1360⟩,⟨Z2210,(R (R Z5451 u60 60) u124 124),Z2210,Z2210⟩,⟨Z2846,Z5968,Z2846,Z2846⟩⟩,⟨⟨Z555,(R Z4027 u8 8),Z6866,Z555⟩,⟨(R u29 Z1509 29),(R (R Z4830 u8 8) u103 103),(R Z7799 u104 104),(R u29 Z1509 29)⟩,⟨(R u45 Z2330 45),(R (R Z5548 u60 60) u124 124),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3046 u124 124),(R Z6132 u98 98),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z883,Z4248,Z7206,Z883⟩,⟨Z1820,(R Z5094 u103 103),Z1820,Z1820⟩,⟨(R u113 Z2506 113),(R (R Z5677 u60 60) u124 124),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3318,Z6382,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3382,Z6426,(R u65 Z24 65)⟩,⟨(R u24 (R u20 Z990 20) 24),(R (R Z4358 u60 60) u124 124),Z7313,(R u24 (R u20 Z990 20) 24)⟩,⟨Z1853,(R (R Z5124 u60 60) u124 124),Z1853,Z1853⟩,⟨(R u49 Z2527 49),(R Z5721 u96 96),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3672,Z6588,(R u65 Z233 65)⟩,⟨(R Z1199 u88 88),(R Z4559 u103 103),Z7555,(R Z1199 u88 88)⟩,⟨(R Z2055 u8 8),(R (R Z5260 u96 96) u103 103),(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨Z2764,Z5812,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z447 65),Z3850,Z6799,(R u65 Z447 65)⟩,⟨Z1408,Z4731,(R Z7738 u98 98),Z1408⟩,⟨Z2243,Z5479,Z2243,Z2243⟩,⟨Z2893,Z6016,Z2893,Z2893⟩⟩,⟨⟨Z618,(R Z4159 u103 103),(R (R Z6993 u98 98) u104 104),Z618⟩,⟨(R u93 Z1590 93),(R Z4859 u8 8),Z7822,(R u93 Z1590 93)⟩,⟨Z2381,Z5576,Z2381,Z2381⟩,⟨Z3203,(R Z6193 u98 98),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3456,(R Z6502 u104 104),(R u1 Z45 1)⟩,⟨(R u24 (R u20 Z1006 20) 24),Z4415,(R Z7371 u104 104),(R u24 (R u20 Z1006 20) 24)⟩,⟨Z1924,Z5151,Z1924,Z1924⟩,⟨(R u49 Z2579 49),(R Z5737 u96 96),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z283,Z3715,(R Z6618 u104 104),Z283⟩,⟨(R u93 Z1281 93),Z4615,Z7598,(R u93 Z1281 93)⟩,⟨Z2150,(R Z5287 u103 103),Z2150,Z2150⟩,⟨Z2786,(R (R Z5847 u60 60) u124 124),Z2786,Z2786⟩⟩,⟨⟨(R u76 Z497 76),Z3880,Z6834,(R u76 Z497 76)⟩,⟨(R u29 Z1475 29),(R Z4772 u8 8),(R Z7757 u98 98),(R u29 Z1475 29)⟩,⟨(R u76 Z2281 76),(R (R Z5500 u60 60) u124 124),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R Z2972 u60 60),Z6060,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R Z719 u80 80),Z4187,Z7084,(R Z719 u80 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z4878 u8 8) u103 103),Z7850,(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 Z2421 109),(R Z5603 u96 96),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3254,Z6242,Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3550,(R Z6535 u98 98),(R u1 Z102 1)⟩,⟨(R u24 Z1107 24),Z4495,Z7513,(R u24 Z1107 24)⟩,⟨(R (R Z1971 u98 98) u104 104),Z5177,(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,⟨(R u113 Z2617 113),(R Z5753 u103 103),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z300,Z3739,Z6660,Z300⟩,⟨Z1343,Z4651,(R Z7688 u98 98),Z1343⟩,⟨(R Z2186 u98 98),Z5426,(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨Z2828,(R (R Z5870 u60 60) u124 124),Z2828,Z2828⟩⟩,⟨⟨(R u76 Z539 76),(R Z3999 u8 8),Z6853,(R u76 Z539 76)⟩,⟨(R u93 Z1497 93),(R (R (R Z4810 u8 8) u60 60) u124 124),Z7779,(R u93 Z1497 93)⟩,⟨(R u109 Z2317 109),(R Z5533 u96 96),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3021 u60 60),Z6094,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u16 (R (R Z798 u8 8) u12 12) 16),Z4232,Z7140,(R u16 (R (R Z798 u8 8) u12 12) 16)⟩,⟨Z1788,(R (R (R Z4902 u8 8) u60 60) u124 124),Z1788,Z1788⟩,⟨(R (R Z2485 u80 80) u104 104),(R (R Z5651 u60 60) u124 124),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3284,Z6358,Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3596,(R Z6559 u98 98),(R u76 Z172 76)⟩,⟨(R u24 Z1149 24),(R Z4536 u96 96),Z7535,(R u24 Z1149 24)⟩,⟨Z2001,Z5217,Z2001,Z2001⟩,⟨(R u113 Z2719 113),(R (R Z5786 u60 60) u124 124),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z350 u103 103),Z3799,Z6712,(R Z350 u103 103)⟩,⟨Z1374,(R (R Z4699 u60 60) u124 124),(R Z7705 u104 104),Z1374⟩,⟨Z2217,(R (R Z5456 u96 96) u103 103),Z2217,Z2217⟩,⟨(R u24 Z2853 24),Z5980,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R u76 Z593 76),(R (R (R Z4038 u8 8) u60 60) u124 124),Z6874,(R u76 Z593 76)⟩,⟨(R u93 Z1533 93),(R Z4839 u8 8),(R Z7804 u104 104),(R u93 Z1533 93)⟩,⟨(R u45 Z2334 45),(R (R Z5556 u60 60) u124 124),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3050 u124 124),(R Z6140 u104 104),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z927,(R Z4326 u96 96),(R Z7240 u104 104),Z927⟩,⟨Z1824,Z5098,Z1824,Z1824⟩,⟨(R u113 Z2510 113),(R (R Z5690 u60 60) u124 124),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3323,Z6392,Z3323,Z3323⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35262 ok35262)
