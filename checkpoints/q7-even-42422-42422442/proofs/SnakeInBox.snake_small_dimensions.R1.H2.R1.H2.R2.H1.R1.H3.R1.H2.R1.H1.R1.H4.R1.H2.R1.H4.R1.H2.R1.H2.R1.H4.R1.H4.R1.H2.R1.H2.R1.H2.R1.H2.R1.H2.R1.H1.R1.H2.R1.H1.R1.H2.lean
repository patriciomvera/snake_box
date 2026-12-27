import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s22177 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 819740898585133084) (lf 57349) (lf 57349)) (node (lf 8486285992611741450374) (lf 864776895462899740) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 125907571875973) (lf 81372987424776) (lf 125907571875973) (lf 125907571875973)) (lf 16980484269)) (node (node (lf 40133852274697) (lf 12215148598) (lf 40133852274697) (lf 40133852274697)) (node (lf 11745419407) (lf 8265042157312772997160) (lf 11745419407) (lf 11745419407)) (node (lf 13624729743) (lf 17181032462) (lf 13624729743) (lf 13624729743)) (lf 2056435)) (node (node (lf 7748434236364146507923) (lf 774711497837576208) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802505339063) (lf 105565196386356) (lf 135802505339063) (lf 135802505339063)) (node (lf 778267) (lf 15972810840) (lf 778267) (lf 778267)) (lf 3375405)) (node (node (lf 101715094462613) (lf 6641602569237720039448) (lf 101715094462613) (lf 101715094462613)) (node (lf 9224227824150015983770) (lf 1130512368053829652) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 1925315) (lf 3211631))) (node (node (node (lf 7158066364012550996100) (lf 10940039198) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11342766245) (lf 123155772080156) (lf 11342766245) (lf 11342766245)) (node (lf 1646665) (lf 6789140484234552836104) (lf 1646665) (lf 1646665)) (lf 2105581)) (node (node (lf 900812294652502148) (lf 13422362691) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 3691421747) (lf 98967589650476) (lf 3691421747) (lf 3691421747)) (node (lf 1513262256791027728) (lf 101166076067876) (lf 1513262256791027728) (lf 1513262256791027728)) (lf 3187075)) (node (node (lf 12147957909) (lf 900815587817930768) (lf 12147957909) (lf 12147957909)) (node (lf 35737953558553) (lf 12214435894) (lf 35737953558553) (lf 35737953558553)) (node (lf 8389402717) (lf 9076626836764408348708) (lf 8389402717) (lf 8389402717)) (lf 3506491)) (node (node (lf 10478164998020038606868) (lf 900803493458673688) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12685058205) (lf 16845946950) (lf 12685058205) (lf 12685058205)) (lf 15638241445) (lf 3539325))) (node (node (node (lf 10000375941) (lf 864785697394393132) (lf 10000375941) (lf 10000375941)) (node (lf 3154485291) (lf 9297969747952281223198) (lf 3154485291) (lf 3154485291)) (node (lf 57729259970569) (lf 78074720927756) (lf 57729259970569) (lf 57729259970569)) (lf 139104664576181)) (node (node (lf 42334217805837) (lf 15033983072) (lf 42334217805837) (lf 42334217805837)) (node (lf 93091568025198314593222676) (lf 117659287601196) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1098999269451923604) (lf 135251071254566) (lf 1098999269451923604) (lf 1098999269451923604)) (lf 3408145)) (node (node (lf 118207768879251) (lf 105558217064464) (lf 118207768879251) (lf 118207768879251)) (node (lf 101717107974297) (lf 13422395464) (lf 101717107974297) (lf 101717107974297)) (node (lf 1843423) (lf 1153055657374416952) (lf 1843423) (lf 1843423)) (lf 3260743)) (node (node (lf 8191210140077751713934) (lf 711654508132024348) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819226783) (lf 2097403) (lf 12819226783) (lf 12819226783)) (lf 16577798375) (lf 138546787147792))) (node (node (node (lf 9597689991) (lf 95668450983982) (lf 9597689991) (lf 9597689991)) (node (lf 11068532865973856010252) (lf 123155906297886) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1044949476249731208) (lf 9002893890470824935436) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 135805122822326)) (node (node (lf 96217938911367) (lf 810733698323546128) (lf 96217938911367) (lf 96217938911367)) (node (lf 9002857884217955877012) (lf 7896107279136445759534) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076798001593970114710) (lf 129755526299716) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3359007)) (node (node (lf 1253401) (lf 16912449552) (lf 1253401) (lf 1253401)) (node (lf 499739) (lf 1130511267736879112) (lf 499739) (lf 499739)) (node (lf 1153045214564942032) (lf 9076843033735778336848) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3375457)) (node (node (lf 99517145063557) (lf 9297933718055750565916) (lf 99517145063557) (lf 99517145063557)) (node (lf 565315) (lf 1130533262130511942) (lf 565315) (lf 565315)) (lf 15638012073) (lf 963853888912908312)))) (node (node (node (node (lf 1204357) (lf 10940022812) (lf 1204357) (lf 1204357)) (node (lf 31338833174565) (lf 105563585773596) (lf 31338833174565) (lf 31338833174565)) (node (lf 12027736542807803314182) (lf 90169080578056) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 1958119)) (node (node (lf 79791760605869320014209030) (lf 107215269232704) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 11745468585) (lf 117659019165736) (lf 11745468585) (lf 11745468585)) (node (lf 1071978771065159878) (lf 114359142055956) (lf 1071978771065159878) (lf 1071978771065159878)) (lf 14020088513050138345532)) (node (node (lf 10182836929063844724740) (lf 92364077334544) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 135802505322647) (lf 1135006070465986612) (lf 135802505322647) (lf 135802505322647)) (node (lf 1810643) (lf 129757942218856) (lf 1810643) (lf 1810643)) (lf 3359023)) (node (node (lf 101165338640532) (lf 8264925054926368129048) (lf 101165338640532) (lf 101165338640532)) (node (lf 4362575901) (lf 1130512368188047382) (lf 4362575901) (lf 4362575901)) (lf 8929278100447367282850) (lf 3252619))) (node (node (node (lf 2483101701) (lf 878296496611885096) (lf 2483101701) (lf 2483101701)) (node (lf 11342766217) (lf 8264898036627138740254) (lf 11342766217) (lf 11342766217)) (node (lf 40136939708425) (lf 7674728314962298044424) (lf 40136939708425) (lf 40136939708425)) (lf 1908945)) (node (node (lf 9597722763) (lf 123151745384515) (lf 9597722763) (lf 9597722763)) (node (lf 12282388627) (lf 7379562415175108132908) (lf 12282388627) (lf 12282388627)) (node (lf 15101206729) (lf 11006574628) (lf 15101206729) (lf 15101206729)) (lf 3326211)) (node (node (lf 12147925125) (lf 11677319184) (lf 12147925125) (lf 12147925125)) (node (lf 35737953542185) (lf 900825483691229248) (lf 35737953542185) (lf 35737953542185)) (node (lf 8389369885) (lf 9076626837863919976486) (lf 8389369885) (lf 8389369885)) (lf 3440961)) (node (node (lf 990878240020267148) (lf 10201169944) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 16980091037) (lf 1007704) (lf 16980091037) (lf 16980091037)) (lf 16443547813) (lf 107213658325008))) (node (node (node (lf 13221666949) (lf 963864889196724268) (lf 13221666949) (lf 13221666949)) (node (lf 11745452171) (lf 7379562407478526738462) (lf 11745452171) (lf 11745452171)) (node (lf 57730333745161) (lf 101164465455116) (lf 57730333745161) (lf 57730333745161)) (lf 16980549813)) (node (node (lf 85771370446980) (lf 756688302966505488) (lf 85771370446980) (lf 85771370446980)) (node (lf 103916265447589) (lf 7084360467899201519662) (lf 103916265447589) (lf 103916265447589)) (node (lf 48934106488855) (lf 114361557975096) (lf 48934106488855) (lf 48934106488855)) (lf 3195157)) (node (node (lf 118207768879239) (lf 109956263641104) (lf 118207768879239) (lf 118207768879239)) (node (lf 106115288703145) (lf 138551887888456) (lf 106115288703145) (lf 106115288703145)) (node (lf 1826975) (lf 8560181070686570725444) (lf 1826975) (lf 1826975)) (lf 3457357)) (node (node (lf 417827) (lf 6346436651858344083484) (lf 417827) (lf 417827)) (node (lf 1441187619047702584) (lf 1130512370469748792) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 16040911047) (lf 734172511369134104))) (node (node (node (lf 10134610055) (lf 13087653934) (lf 10134610055) (lf 10134610055)) (node (lf 15906218149) (lf 6715398561528040243240) (lf 15906218149) (lf 15906218149)) (node (lf 15772246155) (lf 81373390077966) (lf 15772246155) (lf 15772246155)) (lf 7986815065)) (node (node (lf 9346855575561) (lf 85767007469584) (lf 9346855575561) (lf 9346855575561)) (node (lf 31339772698647) (lf 8265105211006091182126) (lf 31339772698647) (lf 31339772698647)) (node (lf 48934106505241) (lf 13288276038) (lf 48934106505241) (lf 48934106505241)) (lf 3522847)) (node (node (lf 31337759301641) (lf 7895909108658213191704) (lf 31337759301641) (lf 31337759301641)) (node (lf 516123) (lf 1130538755527983112) (lf 516123) (lf 516123)) (lf 140752589668560) (lf 3490145)) (node (node (lf 8412526040113757855906) (lf 783712102170083356) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1614019) (lf 138002668650576) (lf 1614019) (lf 1614019)) (lf 15906726059) (lf 10200834072)))) (node (node (node (node (lf 1204359) (lf 774708756708950046) (lf 1204359) (lf 1204359)) (node (lf 57728185999399) (lf 109961632350236) (lf 57728185999399) (lf 57728185999399)) (node (lf 15503794375) (lf 108860778528776) (lf 15503794375) (lf 15503794375)) (lf 17248936169)) (node (node (lf 110511187370117) (lf 1008911876090257472) (lf 110511187370117) (lf 110511187370117)) (node (lf 1433769) (lf 6641611587432091074604) (lf 1433769) (lf 1433769)) (node (lf 1071978771065127054) (lf 101165136543766) (lf 1071978771065127054) (lf 1071978771065127054)) (lf 9445872513899808129212)) (node (node (lf 99516339626131) (lf 783720896249823248) (lf 99516339626131) (lf 99516339626131)) (node (lf 9076653869361651925142) (lf 123157382692916) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827019) (lf 135255768875116) (lf 1827019) (lf 1827019)) (lf 3424565)) (node (node (lf 253979) (lf 810731500911099928) (lf 253979) (lf 253979)) (node (lf 8389107765) (lf 16845684774) (lf 8389107765) (lf 8389107765)) (lf 7047258149) (lf 3187075))) (node (node (node (lf 4630618117) (lf 864783498371137576) (lf 4630618117) (lf 4630618117)) (node (lf 11342749833) (lf 774706002426953758) (lf 11342749833) (lf 11342749833)) (node (lf 57730333745223) (lf 7674737322161552801800) (lf 57730333745223) (lf 57730333745223)) (lf 16443662515)) (node (node (lf 13624270987) (lf 622659) (lf 13624270987) (lf 13624270987)) (node (lf 64324987412517) (lf 105564659515436) (lf 64324987412517) (lf 64324987412517)) (node (lf 16309215443) (lf 135250937036836) (lf 16309215443) (lf 16309215443)) (lf 3482023)) (node (node (lf 47830836387863) (lf 1008905279020367888) (lf 47830836387863) (lf 47830836387863)) (node (lf 3825639465) (lf 1135012667535753280) (lf 3825639465) (lf 3825639465)) (node (lf 2072797) (lf 936849883469054008) (lf 2072797) (lf 2072797)) (lf 3547567)) (node (node (lf 10551816850382935736334) (lf 9298167903037351002136) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4362592287) (lf 16846323828) (lf 4362592287) (lf 4362592287)) (lf 7449944167) (lf 100059182293008))) (node (node (node (lf 1543577607) (lf 1135001672419401772) (lf 1543577607) (lf 1543577607)) (node (lf 1417261) (lf 105563719991326) (lf 1417261) (lf 1417261)) (node (lf 114912455614601) (lf 9395961868) (lf 114912455614601) (lf 114912455614601)) (lf 7986896983)) (node (node (lf 1171471) (lf 900803493189845008) (lf 1171471) (lf 1171471)) (node (lf 134702591025301) (lf 98967723868206) (lf 134702591025301) (lf 134702591025301)) (node (lf 103366625961301253300994070) (lf 130854232637496) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 3408153)) (node (node (lf 118209782145171) (lf 13422362640) (lf 118209782145171) (lf 118209782145171)) (node (lf 864792845495992488) (lf 15033172044) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 12986944728738600517712) (lf 1044942872669519940) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3424599)) (node (node (lf 1466531) (lf 8264898035527627112476) (lf 1466531) (lf 1466531)) (node (lf 175926223011896) (lf 1130537659237564472) (lf 175926223011896) (lf 175926223011896)) (lf 15503777959) (lf 774702703288090648))) (node (node (node (lf 13355901063) (lf 1008905283517022260) (lf 13355901063) (lf 13355901063)) (node (lf 1433647) (lf 8264952085320225423400) (lf 1433647) (lf 1433647)) (node (lf 59928551661581) (lf 101164599672846) (lf 59928551661581) (lf 59928551661581)) (lf 7852597305)) (node (node (lf 1224988445433233416) (lf 756691601501437968) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 93696104730989123407855654) (lf 7084369478396991160372) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6510288921) (lf 13959364688) (lf 6510288921) (lf 6510288921)) (lf 3309861)) (node (node (lf 48929945329673) (lf 6346391613663047041048) (lf 48929945329673) (lf 48929945329673)) (node (lf 1564861) (lf 9396248588) (lf 1564861) (lf 1564861)) (lf 1925349) (lf 3309923)) (node (node (lf 1368103) (lf 810733699934355484) (lf 1368103) (lf 1368103)) (node (lf 1613893) (lf 138004279394392) (lf 1613893) (lf 1613893)) (lf 59930162339885) (lf 734173611149213724)))) (node (node (node (node (lf 1335435) (lf 89620801486878) (lf 1335435) (lf 1335435)) (node (lf 57727112224777) (lf 10469605404) (lf 57727112224777) (lf 57727112224777)) (node (lf 15503909063) (lf 129751499767816) (lf 15503909063) (lf 15503909063)) (lf 1958097)) (node (node (lf 900803497552822404) (lf 12885426211) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1581229) (lf 95669054717996) (lf 1581229) (lf 1581229)) (node (lf 44535388905489) (lf 135249997512726) (lf 44535388905489) (lf 44535388905489)) (lf 141304224555201)) (node (node (lf 99516339658901) (lf 1135001672419213328) (lf 99516339658901) (lf 99516339658901)) (node (lf 31339772813353) (lf 105565330604086) (lf 31339772813353) (lf 31339772813353)) (node (lf 2056395) (lf 17181868148) (lf 2056395) (lf 2056395)) (lf 3506487)) (node (node (lf 1269899) (lf 8264961083723387158552) (lf 1269899) (lf 1269899)) (node (lf 12953559221) (lf 13154607172) (lf 12953559221) (lf 12953559221)) (lf 7852564517) (lf 3416479))) (node (node (node (lf 9463472261) (lf 11275624488) (lf 9463472261) (lf 9463472261)) (node (lf 15637881001) (lf 8264925058224903012382) (lf 15637881001) (lf 15637881001)) (node (lf 57729796874309) (lf 936823495189987336) (lf 57729796874309) (lf 57729796874309)) (lf 2007157)) (node (node (lf 24740957921293) (lf 14362894422) (lf 24740957921293) (lf 24740957921293)) (node (lf 64324987297813) (lf 1008900880974053420) (lf 64324987297813) (lf 64324987297813)) (node (lf 134155184259268) (lf 114360350015526) (lf 134155184259268) (lf 134155184259268)) (lf 3211529)) (node (node (lf 47832447049751) (lf 1008906378532012048) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362543129) (lf 9298167925027583557696) (lf 4362543129) (lf 4362543129)) (node (lf 6510338135) (lf 1107986671322464312) (lf 6510338135) (lf 6510338135)) (lf 3293509)) (node (node (lf 855771350710796430) (lf 6346391615862070296604) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12953575607) (lf 16846340214) (lf 12953575607) (lf 12953575607)) (lf 7986798663) (lf 117660831105040))) (node (node (node (lf 2617368583) (lf 810743601377476654) (lf 2617368583) (lf 2617368583)) (node (lf 11068316684945203691532) (lf 1008893184392658974) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 128106595131529) (lf 134149814779916) (lf 128106595131529) (lf 128106595131529)) (lf 135805189939383)) (node (node (lf 25840603750407) (lf 711654505045000208) (lf 25840603750407) (lf 25840603750407)) (node (lf 6936804533563976614036) (lf 864786791067549742) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 999917328870719638) (lf 108864805060676) (lf 999917328870719638) (lf 999917328870719638)) (lf 3440925)) (node (node (lf 118209782145159) (lf 622608) (lf 118209782145159) (lf 118209782145159)) (node (lf 864792845361676440) (lf 138552827412566) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1585320401457315920) (lf 140750776631366) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3391835)) (node (node (lf 88255274378863047984037892) (lf 6641602571436743295004) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 141300197728441) (lf 138001863344196) (lf 141300197728441) (lf 141300197728441)) (lf 7047028777) (lf 878307490654584856))) (node (node (node (lf 13745036271623) (lf 864791188308672547) (lf 13745036271623) (lf 13745036271623)) (node (lf 11142112669538808283150) (lf 864783492532666408) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 16040730827) (lf 127552879132686) (lf 16040730827) (lf 16040730827)) (lf 1693418338057388088)) (node (node (lf 10134659219) (lf 864777994168942608) (lf 10134659219) (lf 10134659219)) (node (lf 101717107957927) (lf 7379562419573154644020) (lf 101717107957927) (lf 101717107957927)) (node (lf 1007709) (lf 135253889826896) (lf 1007709) (lf 1007709)) (lf 3309863)) (node (node (lf 10330573028832560988180) (lf 86871619387416) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1564843) (lf 10403037198) (lf 1564843) (lf 1564843)) (lf 1925351) (lf 3342697)) (node (node (lf 88859811120685952352403462) (lf 7084369465202851627036) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 11953940559313576148996) (lf 140754334695542) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 16980484331) (lf 774708756574732316))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 89620667269148) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8486322021408760414342) (lf 7896071240443822080028) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15369543813) (lf 1153002877594271752) (lf 15369543813) (lf 15369543813)) (lf 139104127590573)) (node (node (lf 40134926016521) (lf 12214362166) (lf 40134926016521) (lf 40134926016521)) (node (lf 16040452263) (lf 109962437656616) (lf 16040452263) (lf 16040452263)) (node (lf 16040681615) (lf 1153022669206519822) (lf 16040681615) (lf 16040681615)) (lf 2056427)) (node (node (lf 1220629) (lf 819747494782369808) (lf 1220629) (lf 1220629)) (node (lf 101717107859607) (lf 8265042163909842763828) (lf 101717107859607) (lf 101717107859607)) (node (lf 1007699) (lf 16375513176) (lf 1007699) (lf 1007699)) (lf 3391789)) (node (node (lf 101715094462601) (lf 7895981166252251250712) (lf 101715094462601) (lf 101715094462601)) (node (lf 1548349) (lf 137998642118676) (lf 1548349) (lf 1548349)) (lf 1925283) (lf 3285391))) (node (node (node (lf 1089541) (lf 10603749406) (lf 1089541) (lf 1089541)) (node (lf 101716168335525) (lf 138548935098396) (lf 101716168335525) (lf 101716168335525)) (node (lf 44535120453701) (lf 738665111585325064) (lf 44535120453701) (lf 44535120453701)) (lf 1941713)) (node (node (lf 1138699) (lf 13423370312) (lf 1138699) (lf 1138699)) (node (lf 12282405043) (lf 7084369473998944649260) (lf 12282405043) (lf 12282405043)) (node (lf 15101206729) (lf 107763145932836) (lf 15101206729) (lf 15101206729)) (lf 3195139)) (node (node (lf 99516339626117) (lf 95662612267024) (lf 99516339626117) (lf 99516339626117)) (node (lf 4362543159) (lf 117659958689846) (lf 4362543159) (lf 4362543159)) (node (lf 6510321693) (lf 8560181053094384680996) (lf 6510321693) (lf 6510321693)) (lf 3350935)) (node (node (lf 10478164998020038606860) (lf 109961363914776) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 16980091061) (lf 13959913552) (lf 16980091061) (lf 16980091061)) (lf 16443613413) (lf 3383707))) (node (node (node (lf 11074117765) (lf 864785690951942188) (lf 11074117765) (lf 11074117765)) (node (lf 90068884478223274941366282) (lf 98966650126366) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57730333810761) (lf 81373255860236) (lf 57730333810761) (lf 57730333810761)) (lf 16443662517)) (node (node (lf 95118293049483) (lf 16912769148) (lf 95118293049483) (lf 95118293049483)) (node (lf 101716973740197) (lf 9298167914032467279916) (lf 101716973740197) (lf 101716973740197)) (node (lf 134155184144532) (lf 17181229094) (lf 134155184144532) (lf 134155184144532)) (lf 3457297)) (node (node (lf 87421443301511) (lf 1008911876090232848) (lf 87421443301511) (lf 87421443301511)) (node (lf 106115288719529) (lf 117661166649416) (lf 106115288719529) (lf 106115288719529)) (node (lf 15101321375) (lf 1153056756886061112) (lf 15101321375) (lf 15101321375)) (lf 3293511)) (node (node (lf 303139) (lf 8264852999531353325596) (lf 303139) (lf 303139)) (node (lf 864796144030826654) (lf 1130504672680280102) (lf 864796144030826654) (lf 864796144030826654)) (lf 15638257863) (lf 1335312))) (node (node (node (lf 10134560903) (lf 1008901984982138926) (lf 10134560903) (lf 10134560903)) (node (lf 11611234469) (lf 138549069316126) (lf 11611234469) (lf 11611234469)) (node (lf 1663051) (lf 936825694213242892) (lf 1663051) (lf 1663051)) (lf 7986913385)) (node (node (lf 10671480967) (lf 819740897712504848) (lf 10671480967) (lf 10671480967)) (node (lf 9002857885867424645268) (lf 109962840309806) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 53332287348809) (lf 135253084520516) (lf 53332287348809) (lf 53332287348809)) (lf 3408159)) (node (node (lf 13745439023113) (lf 5829873772398985314328) (lf 13745439023113) (lf 13745439023113)) (node (lf 1007677) (lf 1130512367248523272) (lf 1007677) (lf 1007677)) (lf 123709958095056) (lf 3408225)) (node (node (lf 99517413499013) (lf 94568469331996) (lf 99517413499013) (lf 99517413499013)) (node (lf 581699) (lf 1130534361642156102) (lf 581699) (lf 581699)) (lf 1049465172316979368) (lf 963877532842246168)))) (node (node (node (node (lf 1335429) (lf 10469531676) (lf 1335429) (lf 1335429)) (node (lf 22542605918217) (lf 900805692481929244) (lf 22542605918217) (lf 22542605918217)) (node (lf 98531217821732469624815622) (lf 91268592222216) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1958063)) (node (node (lf 79791760605869320014209028) (lf 963875879145439267) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 12953444525) (lf 9298167911833444024360) (lf 12953444525) (lf 12953444525)) (node (lf 999913480043151502) (lf 135249863294996) (lf 999913480043151502) (lf 999913480043151502)) (lf 114852565098911132447113276)) (node (node (lf 86321931657363) (lf 963862685005709328) (lf 86321931657363) (lf 86321931657363)) (node (lf 135801968320663) (lf 12080218164) (lf 135801968320663) (lf 135801968320663)) (node (lf 1810635) (lf 134155988795496) (lf 1810635) (lf 1810635)) (lf 3457327)) (node (node (lf 828746454143238280) (lf 95667712540696) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 8389140541) (lf 137998776336406) (lf 8389140541) (lf 8389140541)) (lf 1876069) (lf 3424633))) (node (node (node (lf 4630585349) (lf 783718705078321192) (lf 4630585349) (lf 4630585349)) (node (lf 15637749927) (lf 92369580261406) (lf 15637749927) (lf 15637749927)) (node (lf 48933703852103) (lf 882780299661443080) (lf 48933703852103) (lf 48933703852103)) (lf 2105553)) (node (node (lf 11476770955) (lf 123158389325900) (lf 11476770955) (lf 11476770955)) (node (lf 8929043885775664726162) (lf 864785691555921964) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1761491) (lf 127554355527716) (lf 1761491) (lf 1761491)) (lf 3350935)) (node (node (lf 6641530511650192507012) (lf 819754091852234768) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 35737953542169) (lf 8265042170506912530496) (lf 35737953542169) (lf 35737953542169)) (node (lf 1843421) (lf 1153022670817132582) (lf 1843421) (lf 1843421)) (lf 3473729)) (node (node (lf 990895282651873428) (lf 8265105198911463276568) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1564735) (lf 2056280) (lf 1564735) (lf 1564735)) (lf 15369543845) (lf 94560953065488))) (node (node (node (lf 13221798021) (lf 1008900885470511148) (lf 13221798021) (lf 13221798021)) (node (lf 15772016811) (lf 864777994974527518) (lf 15772016811) (lf 15772016811)) (node (lf 114912455614661) (lf 107761535320076) (lf 114912455614661) (lf 114912455614661)) (lf 16443547829)) (node (node (lf 94567463469188) (lf 810731499300257808) (lf 94567463469188) (lf 94567463469188)) (node (lf 134702859493557) (lf 810743595539005486) (lf 134702859493557) (lf 134702859493557)) (node (lf 65426915254295) (lf 12348751928) (lf 65426915254295) (lf 65426915254295)) (lf 3277077)) (node (node (lf 118209782161559) (lf 963880277192015888) (lf 118209782161559) (lf 118209782161559)) (node (lf 106115288703129) (lf 1008923970718318668) (lf 106115288703129) (lf 106115288703129)) (node (lf 1843297) (lf 1153030369411907652) (lf 1843297) (lf 1843297)) (lf 3244369)) (node (node (lf 1351843) (lf 6420223628153316507676) (lf 1351843) (lf 1351843)) (node (lf 1441187619047702584) (lf 1130517868027969592) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 16040911015) (lf 878287699444989976))) (node (node (node (lf 11208351879) (lf 819754099167117364) (lf 11208351879) (lf 11208351879)) (node (lf 15906218125) (lf 7895990182247599030312) (lf 15906218125) (lf 15906218125)) (node (lf 59928820162629) (lf 82472901722126) (lf 59928820162629) (lf 59928820162629)) (lf 7986815033)) (node (node (lf 44531361898509) (lf 1008892084880637968) (lf 44531361898509) (lf 44531361898509)) (node (lf 65424767508519) (lf 117659421818926) (lf 65424767508519) (lf 65424767508519)) (node (lf 5973401625) (lf 127556637229126) (lf 5973401625) (lf 5973401625)) (lf 3178789)) (node (node (lf 48929945346057) (lf 8264843990133075312664) (lf 48929945346057) (lf 48929945346057)) (node (lf 1007679) (lf 1130484879725854732) (lf 1007679) (lf 1007679)) (lf 140752589652176) (lf 3514795)) (node (node (lf 8412490009117514285188) (lf 8264925057125391384604) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1630403) (lf 1130531063778312272) (lf 1630403) (lf 1630403)) (lf 9224444023324234301610) (lf 10939990040)))) (node (node (node (node (lf 1335431) (lf 783715955963707422) (lf 1335431) (lf 1335431)) (node (lf 57727112241161) (lf 963856087936237596) (lf 57727112241161) (lf 57727112241161)) (node (lf 13490512007) (lf 114358336749576) (lf 13490512007) (lf 13490512007)) (lf 1958121)) (node (node (lf 110512261111941) (lf 1135012667535654947) (lf 110512261111941) (lf 110512261111941)) (node (lf 1581231) (lf 7084333445201925619756) (lf 1581231) (lf 1581231)) (node (lf 1071978770662473870) (lf 108861718052886) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 9335178535360133824700)) (node (node (lf 10537312403) (lf 819749693805658128) (lf 10537312403) (lf 10537312403)) (node (lf 9076653868811560468630) (lf 138550545711156) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056415) (lf 17181802604) (lf 2056415) (lf 2056415)) (lf 3359031)) (node (node (lf 1286299) (lf 9297969744653746339864) (lf 1286299) (lf 1286299)) (node (lf 4094009373) (lf 12348489755) (lf 4094009373) (lf 4094009373)) (lf 7852630117) (lf 3219847))) (node (node (node (lf 2483200005) (lf 1008898686447255592) (lf 2483200005) (lf 2483200005)) (node (lf 15637749925) (lf 8264916051025648255006) (lf 15637749925) (lf 15637749925)) (node (lf 48933166964745) (lf 891787498916200456) (lf 48933166964745) (lf 48933166964745)) (lf 16577880275)) (node (node (lf 7453250302387237781643) (lf 1597516) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 31339638464533) (lf 8265042159511796252716) (lf 31339638464533) (lf 31339638464533)) (node (lf 14430134419) (lf 17181212708) (lf 14430134419) (lf 14430134419)) (lf 3514795)) (node (node (lf 47832447000599) (lf 1135006070465789968) (lf 47832447000599) (lf 47832447000599)) (node (lf 3825639449) (lf 12885524544) (lf 3825639449) (lf 3825639449)) (node (lf 1810589) (lf 8560226100085774745656) (lf 1810589) (lf 1810589)) (lf 3178821)) (node (node (lf 10551960965571011592206) (lf 123155503644696) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4228309039) (lf 16509747227) (lf 4228309039) (lf 4228309039)) (lf 7047274567) (lf 107214597963792))) (node (node (node (lf 2617319431) (lf 11544059948) (lf 2617319431) (lf 2617319431)) (node (lf 24741897609229) (lf 7896107270340352737310) (lf 24741897609229) (lf 24741897609229)) (node (lf 128106595147913) (lf 127552744914956) (lf 128106595147913) (lf 128106595147913)) (lf 7986798679)) (node (node (lf 17043571204107) (lf 83567984181264) (lf 17043571204107) (lf 17043571204107)) (node (lf 134702859460773) (lf 7084369475098456277038) (lf 134702859460773) (lf 134702859460773)) (node (lf 103367511432038939215151126) (lf 134152767569976) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3424537)) (node (node (lf 100615985488007) (lf 117653516156944) (lf 100615985488007) (lf 100615985488007)) (node (lf 864792845495992472) (lf 16912449612) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 12986944728738600517712) (lf 140750642413636) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3490135)) (node (node (lf 1351717) (lf 9297915703657241051164) (lf 1351717) (lf 1351717)) (node (lf 12953575609) (lf 1130538758749208632) (lf 12953575609) (lf 12953575609)) (lf 9076870068535266164902) (lf 810737553325326360))) (node (node (node (lf 13356032135) (lf 1008913530995081268) (lf 13356032135) (lf 13356032135)) (node (lf 25841409253391) (lf 98967321215016) (lf 25841409253391) (lf 25841409253391)) (node (lf 100344237589254090412032012) (lf 108861181181966) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 7852466233)) (node (node (lf 1225023080250851340) (lf 774706000279355408) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 93696104730989123407855638) (lf 7379517383576880857140) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5973286937) (lf 127557308317776) (lf 5973286937) (lf 5973286937)) (lf 3326245)) (node (node (lf 48932092846101) (lf 711652309108768792) (lf 48932092846101) (lf 48932092846101)) (node (lf 1548467) (lf 16845471756) (lf 1548467) (lf 1548467)) (lf 1990885) (lf 3178857)) (node (node (lf 30239724216359) (lf 8264952078723155656732) (lf 30239724216359) (lf 30239724216359)) (node (lf 11953940561512800755778) (lf 138005084799064) (lf 11953940561512800755778) (lf 11953940561512800755778)) (lf 68726792233005) (lf 711654507528044572)))) (node (node (node (node (lf 1597579) (lf 86866519416862) (lf 1597579) (lf 1597579)) (node (lf 57728185999369) (lf 8265105201110486532124) (lf 57728185999369) (lf 57728185999369)) (node (lf 14430036103) (lf 130851011411976) (lf 14430036103) (lf 14430036103)) (lf 17248919785)) (node (node (lf 900812293645844612) (lf 12886237248) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1581225) (lf 7084360466799689891884) (lf 1581225) (lf 1581225)) (node (lf 53331750395921) (lf 17181098006) (lf 53331750395921) (lf 53331750395921)) (lf 17248821441)) (node (node (lf 10537345173) (lf 11543085072) (lf 10537345173) (lf 10537345173)) (node (lf 31339772813337) (lf 8265042165009354391606) (lf 31339772813337) (lf 31339772813337)) (node (lf 9224371956932425629850) (lf 17181884534) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3522871)) (node (node (lf 1286173) (lf 100065759117336) (lf 1286173) (lf 1286173)) (node (lf 12953559197) (lf 16845930564) (lf 12953559197) (lf 12953559197)) (lf 6778560549) (lf 3441021))) (node (node (node (lf 10000343173) (lf 783720904101576748) (lf 10000343173) (lf 10000343173)) (node (lf 15637749897) (lf 95668115193886) (lf 15637749897) (lf 15637749897)) (node (lf 44535120437257) (lf 8560226073697495678984) (lf 44535120437257) (lf 44535120437257)) (lf 8389566579)) (node (node (lf 42333143965709) (lf 1135030259721961539) (lf 42333143965709) (lf 42333143965709)) (node (lf 93089501971846011145191444) (lf 1135001672419475500) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 120960373522580) (lf 11140792358) (lf 120960373522580) (lf 120960373522580)) (lf 3293449)) (node (node (lf 84022336846697872777953286) (lf 1135007169977434128) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3825541145) (lf 123158187999296) (lf 3825541145) (lf 3825541145)) (node (lf 6510338079) (lf 140749837107256) (lf 6510338079) (lf 6510338079)) (lf 3342661)) (node (node (lf 999886538786652302) (lf 6641539521041959993372) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12953575583) (lf 2097179) (lf 12953575583) (lf 12953575583)) (lf 7986798631) (lf 123151745310736))) (node (node (node (lf 4764852231) (lf 819750800632234030) (lf 4764852231) (lf 4764852231)) (node (lf 11068532865973856059428) (lf 10603823134) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1044949476249747652) (lf 135249326424076) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 135805928259798)) (node (node (lf 96217938911371) (lf 756690501989793808) (lf 96217938911371) (lf 96217938911371)) (node (lf 9002857885867424759972) (lf 8265006131814288850990) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1108007568553951382) (lf 114362363281476) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3473693)) (node (node (lf 6715326495144419672198) (lf 14362001424) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 516157) (lf 138553498501216) (lf 516157) (lf 516157)) (node (lf 1585320401323098192) (lf 1044949469739286608) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3490139)) (node (node (lf 88255274414891845003001860) (lf 6715389547731715719196) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 17248559293) (lf 1130531062973005892) (lf 17248559293) (lf 17248559293)) (lf 13282128667113555558440) (lf 900803493190197272))) (node (node (node (lf 22541129293831) (lf 100066497495094) (lf 22541129293831) (lf 22541129293831)) (node (lf 11745452199) (lf 8265006128515753967656) (lf 11745452199) (lf 11745452199)) (node (lf 14027415695) (lf 129751902421006) (lf 14027415695) (lf 14027415695)) (lf 1693417238545760312)) (node (node (lf 12013707411) (lf 86866519113744) (lf 12013707411) (lf 12013707411)) (node (lf 101717107957911) (lf 864790089602433076) (lf 101717107957911) (lf 101717107957911)) (node (lf 761883) (lf 17181573200) (lf 761883) (lf 761883)) (lf 3326247)) (node (node (lf 10330573028832560988168) (lf 7379454317788934766616) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 2056383) (lf 16845488142) (lf 2056383) (lf 2056383)) (lf 1990887) (lf 3244397)) (node (node (lf 100617059377319) (lf 8264961085922410414108) (lf 100617059377319) (lf 100617059377319)) (node (lf 11953940561512599404548) (lf 76974940848136) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 15906726061) (lf 878296495806578716))))) (node (node (node (node (node (lf 1106053) (lf 107212853313564) (lf 1106053) (lf 1106053)) (node (lf 8486322024707295297670) (lf 8265006121918684200988) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1026930679425286276) (lf 82472499068936) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 1648378493627318318)) (node (node (lf 79791760605864921497911300) (lf 105564055633984) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 131403384938639) (lf 1008898681950797864) (lf 131403384938639) (lf 131403384938639)) (node (lf 14966907023) (lf 1153003977911222292) (lf 14966907023) (lf 14966907023)) (lf 2072701)) (node (node (lf 29139004497941) (lf 864783491727163408) (lf 29139004497941) (lf 29139004497941)) (node (lf 135802102669479) (lf 109963242962996) (lf 135802102669479) (lf 135802102669479)) (node (lf 104576584825608356753915930) (lf 16509747288) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3440941)) (node (node (lf 101715094446217) (lf 8264916047727113371672) (lf 101715094446217) (lf 101715094446217)) (node (lf 4362575925) (lf 1130534358286712852) (lf 4362575925) (lf 4362575925)) (lf 1990851) (lf 3342703))) (node (node (node (lf 872488965) (lf 13087522846) (lf 872488965) (lf 872488965)) (node (lf 92919941079177) (lf 6715371534432717832222) (lf 92919941079177) (lf 92919941079177)) (node (lf 48933166964805) (lf 1153022668803866632) (lf 48933166964805) (lf 48933166964805)) (lf 17248886993)) (node (node (lf 1006739467) (lf 117660831105100) (lf 1006739467) (lf 1006739467)) (node (lf 12148170899) (lf 8264961094718503436332) (lf 12148170899) (lf 12148170899)) (node (lf 1712329) (lf 108862657576996) (lf 1712329) (lf 1712329)) (lf 3219847)) (node (node (lf 10537312389) (lf 1008901980485435408) (lf 10537312389) (lf 10537312389)) (node (lf 3825655849) (lf 9298167919530025418806) (lf 3825655849) (lf 3825655849)) (node (lf 8389369933) (lf 9002902910864219226148) (lf 8389369933) (lf 8389369933)) (lf 3375425)) (node (node (lf 85837127663780156267462668) (lf 963853888912982040) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12684992669) (lf 720923) (lf 12684992669) (lf 12684992669)) (lf 15906676901) (lf 107212584452112))) (node (node (node (lf 13221601413) (lf 94568939356204) (lf 13221601413) (lf 13221601413)) (node (lf 11745468587) (lf 8264961087021922041886) (lf 11745468587) (lf 11745468587)) (node (lf 48933703852041) (lf 90169349013516) (lf 48933703852041) (lf 48933703852041)) (lf 16980549861)) (node (node (lf 95118293049477) (lf 16912449603) (lf 95118293049477) (lf 95118293049477)) (node (lf 134702322573477) (lf 123156845821996) (lf 134702322573477) (lf 134702322573477)) (node (lf 1761367) (lf 107764488110136) (lf 1761367) (lf 1761367)) (lf 3522833)) (node (node (lf 100615985504407) (lf 1135012667535654928) (lf 100615985504407) (lf 100615985504407)) (node (lf 106115288719513) (lf 9298167929425630068808) (lf 106115288719513) (lf 106115288719513)) (node (lf 1827031) (lf 7674737355146901635140) (lf 1827031) (lf 1827031)) (lf 3342663)) (node (node (lf 319523) (lf 9297870667660967264284) (lf 319523) (lf 319523)) (node (lf 1581121) (lf 1130512369261789222) (lf 1581121) (lf 1581121)) (lf 15638257831) (lf 548880))) (node (node (node (lf 11208302727) (lf 11678277678) (lf 11208302727) (lf 11208302727)) (node (lf 12684992677) (lf 774711499985092648) (lf 12684992677) (lf 12684992677)) (node (lf 1925323) (lf 1153035863212032012) (lf 1925323) (lf 1925323)) (lf 7986913369)) (node (node (lf 11745353871) (lf 864776894657298448) (lf 11745353871) (lf 11745353871)) (node (lf 1499191) (lf 1008901980485681198) (lf 1499191) (lf 1499191)) (node (lf 6510288983) (lf 17181474884) (lf 6510288983) (lf 6510288983)) (lf 3440927)) (node (node (lf 31337759301653) (lf 6420169582758764707864) (lf 31337759301653) (lf 31337759301653)) (node (lf 516147) (lf 137997836812296) (lf 516147) (lf 516147)) (lf 140752589668572) (lf 3440993)) (node (node (lf 125906229502117) (lf 7084333436405832597532) (lf 125906229502117) (lf 125906229502117)) (node (lf 614467) (lf 1130538759688732742) (lf 614467) (lf 614467)) (lf 7449976939) (lf 1134996726496591896)))) (node (node (node (node (lf 1597573) (lf 13087506460) (lf 1597573) (lf 1597573)) (node (lf 57727112241189) (lf 8265042150715703230492) (lf 57727112241189) (lf 57727112241189)) (node (lf 12027736550504384708614) (lf 101164197019656) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 17248936173)) (node (node (lf 110511187370119) (lf 963875879145463872) (lf 110511187370119) (lf 110511187370119)) (node (lf 1433773) (lf 123156577386536) (lf 1433773) (lf 1433773)) (node (lf 1071971074081079438) (lf 1153022669609173012) (lf 1071971074081079438) (lf 1071971074081079438)) (lf 9445872513900345131196)) (node (node (lf 99516071190675) (lf 1008898681950502928) (lf 99516071190675) (lf 99516071190675)) (node (lf 7010591510958326464662) (lf 8265105214304626065460) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2056413) (lf 135255500439656) (lf 2056413) (lf 2056413)) (lf 3506479)) (node (node (lf 101165338624136) (lf 6715425574329711493144) (lf 101165338624136) (lf 101165338624136)) (node (lf 4094074925) (lf 16845668388) (lf 4094074925) (lf 4094074925)) (lf 7315726437) (lf 3449251))) (node (node (node (lf 1409392645) (lf 810740302842593320) (lf 1409392645) (lf 1409392645)) (node (lf 101716168335497) (lf 6641602572536254922782) (lf 101716168335497) (lf 101716168335497)) (node (lf 57729796874311) (lf 8560172030501967134728) (lf 57729796874311) (lf 57729796874311)) (lf 1153052362330144976)) (node (node (lf 13624254603) (lf 138546787221571) (lf 13624254603) (lf 13624254603)) (node (lf 1482805) (lf 8265006130714777223212) (lf 1482805) (lf 1482805)) (node (lf 1990867) (lf 129753378816036) (lf 1990867) (lf 1990867)) (lf 3416479)) (node (node (lf 1237015) (lf 900818886352863248) (lf 1237015) (lf 1237015)) (node (lf 4362543157) (lf 109964048269376) (lf 4362543157) (lf 4362543157)) (node (lf 16980386013) (lf 1153029269094957112) (lf 16980386013) (lf 16980386013)) (lf 3506497)) (node (node (lf 990895282651873420) (lf 9298122867041077215256) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4362592311) (lf 16846225512) (lf 4362592311) (lf 4362592311)) (lf 9003074085041038983332) (lf 107213926793232))) (node (node (node (lf 1105927) (lf 1008900880973979692) (lf 1105927) (lf 1105927)) (node (lf 15771984011) (lf 8265006123018195828766) (lf 15771984011) (lf 15771984011)) (node (lf 110514274869385) (lf 108861046964236) (lf 110514274869385) (lf 110514274869385)) (lf 1135041812513980596)) (node (node (lf 94568470126730) (lf 819738698689216528) (lf 94568470126730) (lf 94568470126730)) (node (lf 101716973625493) (lf 8264952088618760306734) (lf 101716973625493) (lf 101716973625493)) (node (lf 65426780905495) (lf 127555697705016) (lf 65426780905495) (lf 65426780905495)) (lf 3162391)) (node (node (lf 100615985488019) (lf 1008916274136809488) (lf 100615985488019) (lf 100615985488019)) (node (lf 101716973658265) (lf 14362001484) (lf 101716973658265) (lf 101716973658265)) (node (lf 53332690018385) (lf 936856480538820676) (lf 53332690018385) (lf 53332690018385)) (lf 3359063)) (node (node (lf 1368227) (lf 6641584557038233780252) (lf 1368227) (lf 1368227)) (node (lf 175926223028284) (lf 138001058037816) (lf 175926223028284) (lf 175926223028284)) (lf 16577781959) (lf 711652308504789016))) (node (node (node (lf 13355835527) (lf 878307492533633076) (lf 13355835527) (lf 13355835527)) (node (lf 130303739076749) (lf 8264925063722461151272) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535388872717) (lf 90169483231246) (lf 44535388872717) (lf 44535388872717)) (lf 7986683961)) (node (node (lf 44531361898505) (lf 1134992876326060048) (lf 44531361898505) (lf 44531361898505)) (node (lf 30239992635415) (lf 123156980039726) (lf 30239992635415) (lf 30239992635415)) (node (lf 6510288969) (lf 135253218738246) (lf 6510288969) (lf 6510288969)) (lf 3195173)) (node (node (lf 48932092846103) (lf 9297861658262689251352) (lf 48932092846103) (lf 48932092846103)) (node (lf 417835) (lf 9395462156) (lf 417835) (lf 417835)) (lf 106994141370981130044981282) (lf 3539297)) (node (node (lf 8412526037914533249156) (lf 95667980976156) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1663171) (lf 1130537660848177232) (lf 1663171) (lf 1663171)) (lf 1941613) (lf 10201096216)))) (node (node (node (node (lf 1597575) (lf 810737553727979550) (lf 1597575) (lf 1597575)) (node (lf 31338833158153) (lf 1008892084881031196) (lf 31338833158153) (lf 31338833158153)) (node (lf 127008023060679) (lf 9127526408) (lf 127008023060679) (lf 127008023060679)) (lf 17248936145)) (node (node (lf 110512261243017) (lf 1135012667535679552) (lf 110512261243017) (lf 110512261243017)) (node (lf 12953428137) (lf 783720898263105580) (lf 12953428137) (lf 12953428137)) (node (lf 1712209) (lf 114359276273686) (lf 1712209) (lf 1712209)) (lf 17249050849)) (node (node (lf 12147925139) (lf 864785690750451728) (lf 12147925139) (lf 12147925139)) (node (lf 1515577) (lf 7379562420672666271798) (lf 1515577) (lf 1515577)) (node (lf 1728715) (lf 135255903092846) (lf 1728715) (lf 1728715)) (lf 3408183)) (node (node (lf 1302683) (lf 98966247473176) (lf 1302683) (lf 1302683)) (node (lf 8389107757) (lf 12349038648) (lf 8389107757) (lf 8389107757)) (lf 7315693637) (lf 3375485))) (node (node (node (lf 4630683653) (lf 1134999476013858856) (lf 4630683653) (lf 4630683653)) (node (lf 101716168319113) (lf 94568603549726) (lf 101716168319113) (lf 101716168319113)) (node (lf 57729259986953) (lf 8560181037701221892104) (lf 57729259986953) (lf 57729259986953)) (lf 16577880243)) (node (node (lf 1155085) (lf 14362632278) (lf 1155085) (lf 1155085)) (node (lf 64325255864357) (lf 109962706092076) (lf 64325255864357) (lf 64325255864357)) (node (lf 16443400341) (lf 101166210285606) (lf 16443400341) (lf 16443400341)) (lf 3547567)) (node (node (lf 30238650327059) (lf 12080021520) (lf 30238650327059) (lf 30238650327059)) (node (lf 35737953443865) (lf 8265105220901695832128) (lf 35737953443865) (lf 35737953443865)) (node (lf 16980353181) (lf 9076734934150581715000) (lf 16980353181) (lf 16980353181)) (lf 3195205)) (node (node (lf 10551960982613777399830) (lf 138548666662936) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4228309023) (lf 16510050422) (lf 4228309023) (lf 4228309023)) (lf 7047274535) (lf 10939367440))) (node (node (node (lf 4764803079) (lf 11543273516) (lf 4764803079) (lf 4764803079)) (node (lf 59926403964965) (lf 9298059819944828796958) (lf 59926403964965) (lf 59926403964965)) (node (lf 128107132035269) (lf 129751768203276) (lf 128107132035269) (lf 128107132035269)) (lf 7986667575)) (node (node (lf 25840603766799) (lf 1134990677302771728) (lf 25840603766799) (lf 25840603766799)) (node (lf 134702859460757) (lf 8264961095818015064110) (lf 134702859460757) (lf 134702859460757)) (node (lf 135804116066455) (lf 135252279214136) (lf 135804116066455) (lf 135804116066455)) (lf 3375389)) (node (node (lf 118208171532423) (lf 123151745384464) (lf 118208171532423) (lf 118208171532423)) (node (lf 833265998702641304) (lf 9298167937122211463254) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1585320401457348696) (lf 936857580050448454) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3539287)) (node (node (lf 29140078370853) (lf 92369446043676) (lf 29140078370853) (lf 29140078370853)) (node (lf 17248559295) (lf 140754334187576) (lf 17248559295) (lf 17248559295)) (lf 1908841) (lf 810731500307120152))) (node (node (node (lf 7305658333200028598407) (lf 12080930868) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 61026049810471) (lf 8264961092519480180776) (lf 61026049810471) (lf 61026049810471)) (node (lf 100344827939109294114947084) (lf 114358739402766) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 7047159865)) (node (node (lf 1225023080250834952) (lf 810734797835190288) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 93696104703966975552176150) (lf 8264961099116549947444) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 778333) (lf 129756331606096) (lf 778333) (lf 778333)) (lf 3162407)) (node (node (lf 48932092846089) (lf 8264852997332330070040) (lf 48932092846089) (lf 48932092846089)) (node (lf 2056381) (lf 1130512367516958732) (lf 2056381) (lf 2056381)) (lf 1876163) (lf 3211625)) (node (node (lf 88859811084653856798556166) (lf 9297969746852769595420) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 11953832472922519257092) (lf 138005219033176) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 13429788191944845590604) (lf 756694358065217564)))) (node (node (node (node (lf 1335443) (lf 107212987531294) (lf 1335443) (lf 1335443)) (node (lf 10920940896786378440712) (lf 117658213859356) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 15503777927) (lf 135249057988616) (lf 15503777927) (lf 15503777927)) (lf 1941737)) (node (node (lf 7379454317793297612932) (lf 12885450816) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 105564794618024) (lf 810742496027377708) (lf 105564794618024) (lf 105564794618024)) (node (lf 53331750363153) (lf 1153022669743390742) (lf 53331750363153) (lf 53331750363153)) (lf 141304157438144)) (node (node (lf 99516071190661) (lf 810743593928343568) (lf 99516071190661) (lf 99516071190661)) (node (lf 3825655861) (lf 109963377180726) (lf 3825655861) (lf 3825655861)) (node (lf 1810525) (lf 828752497295687716) (lf 1810525) (lf 1810525)) (lf 3359035)) (node (node (lf 10478020865789331144716) (lf 8265006119719660945432) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 16980123837) (lf 13288824902) (lf 16980123837) (lf 16980123837)) (lf 16443580645) (lf 3473789))) (node (node (node (lf 11074084997) (lf 810742501865848876) (lf 11074084997) (lf 11074084997)) (node (lf 8560118005452542083208) (lf 810734799445983262) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 57730333745221) (lf 1044909887320686600) (lf 57730333745221) (lf 57730333745221)) (lf 8389566517)) (node (node (lf 42334217707533) (lf 15033720928) (lf 42334217707533) (lf 42334217707533)) (node (lf 93091568025198314593337380) (lf 11543347244) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134155184259220) (lf 127554489745446) (lf 134155184259220) (lf 134155184259220)) (lf 3326217)) (node (node (lf 84023517546404981246148614) (lf 12214255632) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 106115288719541) (lf 138551351017536) (lf 106115288719541) (lf 106115288719541)) (node (lf 6376054815) (lf 1153049060304551992) (lf 6376054815) (lf 6376054815)) (lf 3162439)) (node (node (lf 999903581552459926) (lf 7084261378811794538524) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12819292335) (lf 2097307) (lf 12819292335) (lf 12819292335)) (lf 6912794663) (lf 123158389325840))) (node (node (node (lf 4764917767) (lf 864786790262095907) (lf 4764917767) (lf 4764917767)) (node (lf 11068532857727317475340) (lf 117658348077086) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 936859236700815496) (lf 17181016076) (lf 936859236700815496) (lf 936859236700815496)) (lf 135805928259766)) (node (node (lf 10671480971) (lf 774704900767711248) (lf 10671480971) (lf 10671480971)) (node (lf 9002857885867424759956) (lf 105564793733166) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1108003719927611542) (lf 13154058308) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3490077)) (node (node (lf 7895918115861830975622) (lf 1135030259721961488) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 499763) (lf 16845438984) (lf 499763) (lf 499763)) (node (lf 141302345490641) (lf 1062963868517204048) (lf 141302345490641) (lf 141302345490641)) (lf 3539291)) (node (node (lf 88255274414894044026257412) (lf 7084324429206577840156) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 17248559289) (lf 138001997561926) (lf 17248559289) (lf 17248559289)) (lf 15638257865) (lf 83567984533528))) (node (node (node (lf 40133315338247) (lf 963870381587324982) (lf 40133315338247) (lf 40133315338247)) (node (lf 11745452175) (lf 105564391079976) (lf 11745452175) (lf 11745452175)) (node (lf 14027382927) (lf 130851414065166) (lf 14027382927) (lf 14027382927)) (lf 1024123)) (node (node (lf 14161191059) (lf 1134993975837704208) (lf 14161191059) (lf 14161191059)) (node (lf 135802102669491) (lf 8265006135112823734324) (lf 135802102669491) (lf 135802102669491)) (node (lf 778315) (lf 15570108504) (lf 778315) (lf 778315)) (lf 3457321)) (node (node (lf 10330573028832560971784) (lf 8264898033328603856920) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 2056371) (lf 1130512367651176462) (lf 2056371) (lf 2056371)) (lf 1892547) (lf 3342701)) (node (node (lf 6715398561535624495238) (lf 100066027552796) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 15369576645) (lf 6051162634893771505672) (lf 15369576645) (lf 15369576645)) (lf 16980484325) (lf 783715955829489692))))) (node (node (node (node (node (lf 1138821) (lf 1008895937198424092) (lf 1138821) (lf 1138821)) (node (lf 1384489) (lf 9298023790048298139676) (lf 1384489) (lf 1384489)) (node (lf 1630279) (lf 1153003977105915912) (lf 1630279) (lf 1630279)) (lf 1958123)) (node (node (lf 79791760605869319544422404) (lf 105558217089088) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 8781505959233624260750) (lf 11274911784) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16040648847) (lf 101165002326036) (lf 16040648847) (lf 16040648847)) (lf 14020088513050675216444)) (node (node (lf 83417800140907063963435012) (lf 900812289282998288) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 135802102669463) (lf 1008905279020564532) (lf 135802102669463) (lf 135802102669463)) (node (lf 1827037) (lf 2097240) (lf 1827037) (lf 1827037)) (lf 3457325)) (node (node (lf 84122707067016) (lf 94568200896536) (lf 84122707067016) (lf 84122707067016)) (node (lf 4362575917) (lf 1130538756333289492) (lf 4362575917) (lf 4362575917)) (lf 1990819) (lf 3482023))) (node (node (node (lf 1409359877) (lf 774711505823563816) (lf 1409359877) (lf 1409359877)) (node (lf 12416524455) (lf 7895963155152276619294) (lf 12416524455) (lf 12416524455)) (node (lf 57729259987013) (lf 7305793433487435923464) (lf 57729259987013) (lf 57729259987013)) (lf 2105577)) (node (node (lf 2885787659) (lf 123156241842252) (lf 2885787659) (lf 2885787659)) (node (lf 16308936883) (lf 100067101294636) (lf 16308936883) (lf 16308936883)) (node (lf 1843409) (lf 114360215797796) (lf 1843409) (lf 1843409)) (lf 3260675)) (node (node (lf 12147990677) (lf 1135002771930857488) (lf 12147990677) (lf 12147990677)) (node (lf 3825655833) (lf 123157516910646) (lf 3825655833) (lf 3825655833)) (node (lf 6241755165) (lf 9076689887159191650340) (lf 6241755165) (lf 6241755165)) (lf 3408193)) (node (node (lf 846763051944411276) (lf 1134990677303197720) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 16980091053) (lf 1269848) (lf 16980091053) (lf 16980091053)) (lf 16443547845) (lf 107212987154448))) (node (node (node (lf 11074183301) (lf 107213927055404) (lf 11074183301) (lf 11074183301)) (node (lf 15772000427) (lf 100066161770526) (lf 15772000427) (lf 15772000427)) (node (lf 57729796874249) (lf 91268860657676) (lf 57729796874249) (lf 57729796874249)) (lf 139104664461493)) (node (node (lf 774704907278172292) (lf 16913031292) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 134702322573461) (lf 138550008840236) (lf 134702322573461) (lf 134702322573461)) (node (lf 65426915254343) (lf 108863999754296) (lf 65426915254343) (lf 65426915254343)) (lf 3178773)) (node (node (lf 118208171548823) (lf 12885426192) (lf 118208171548823) (lf 118208171548823)) (node (lf 101717107875993) (lf 123158724870216) (lf 101717107875993) (lf 101717107875993)) (node (lf 14967038111) (lf 891820484265033796) (lf 14967038111) (lf 14967038111)) (lf 3391821)) (node (node (lf 352291) (lf 86871887822876) (lf 352291) (lf 352291)) (node (lf 1441187619047702584) (lf 137999850078246) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 16577847527) (lf 1597456))) (node (node (node (lf 13355786375) (lf 11677491246) (lf 13355786375) (lf 13355786375)) (node (lf 11611185293) (lf 8264916056523206393896) (lf 11611185293) (lf 11611185293)) (node (lf 1663115) (lf 140746884317196) (lf 1663115) (lf 1663115)) (lf 7986913337)) (node (node (lf 783713206178758790) (lf 900805692213133328) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 31339772796967) (lf 11677564974) (lf 31339772796967) (lf 31339772796967)) (node (lf 53332287348761) (lf 114362497499206) (lf 53332287348761) (lf 53332287348761)) (lf 3473695)) (node (node (lf 48929945346069) (lf 702645109854011416) (lf 48929945346069) (lf 48929945346069)) (node (lf 516139) (lf 1130531058946473992) (lf 516139) (lf 516139)) (lf 1153045214564942032) (lf 3473761)) (node (node (lf 6641602578041397330052) (lf 7379481341585722294300) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 680003) (lf 140754334302278) (lf 680003) (lf 680003)) (lf 7315742763) (lf 1135014318682636312)))) (node (node (node (node (lf 1138823) (lf 756694358199435294) (lf 1138823) (lf 1138823)) (node (lf 31338833174537) (lf 9298059818845317169180) (lf 31338833174537) (lf 31338833174537)) (node (lf 14430052551) (lf 107761266884616) (lf 14430052551) (lf 14430052551)) (lf 1958125)) (node (node (lf 92919001325701) (lf 1008911880586788928) (lf 92919001325701) (lf 92919001325701)) (node (lf 12953444521) (lf 138549740404776) (lf 12953444521) (lf 12953444521)) (node (lf 1071978771065159822) (lf 90170020102166) (lf 1071978771065159822) (lf 1071978771065159822)) (lf 9445872513900345000124)) (node (node (lf 10268876947) (lf 11274616848) (lf 10268876947) (lf 10268876947)) (node (lf 9076653869361651925158) (lf 9298167918430513791028) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827027) (lf 17181769832) (lf 1827027) (lf 1827027)) (lf 3391797)) (node (node (lf 237595) (lf 7084360455804573614104) (lf 237595) (lf 237595)) (node (lf 4094074909) (lf 11141341222) (lf 4094074909) (lf 4094074909)) (lf 7047258181) (lf 3539321))) (node (node (node (lf 2483134469) (lf 819747502097350696) (lf 2483134469) (lf 2483134469)) (node (lf 12416524453) (lf 7084324430306089467934) (lf 12416524453) (lf 12416524453)) (node (lf 44535120453641) (lf 1153029265873731592) (lf 44535120453641) (lf 44535120453641)) (lf 16577896691)) (node (node (lf 11476787339) (lf 1335372) (lf 11476787339) (lf 11476787339)) (node (lf 29140480991253) (lf 9298023798844391161900) (lf 29140480991253) (lf 29140480991253)) (node (lf 1728659) (lf 134151425392676) (lf 1728659) (lf 1728659)) (lf 3449251)) (node (node (lf 30238650343447) (lf 98961147199504) (lf 30238650343447) (lf 30238650343447)) (node (lf 31339638497305) (lf 1008911876090331200) (lf 31339638497305) (lf 31339638497305)) (node (lf 15101304989) (lf 1153030368606601272) (lf 15101304989) (lf 15101304989)) (lf 3522881)) (node (node (lf 8117414155484147122316) (lf 117657945423896) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4362592303) (lf 16846258284) (lf 4362592303) (lf 4362592303)) (lf 1892455) (lf 107214061027344))) (node (node (node (lf 1006706695) (lf 1135001672419213347) (lf 1006706695) (lf 1006706695)) (node (lf 8633859947400709554314) (lf 9298023791147809767454) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128107132035271) (lf 114358605185036) (lf 128107132035271) (lf 128107132035271)) (lf 2023543)) (node (node (lf 94568470126724) (lf 864774695634010128) (lf 94568470126724) (lf 94568470126724)) (node (lf 134702591025317) (lf 9297969756748374245422) (lf 134702591025317) (lf 134702591025317)) (node (lf 103367511432038939215151174) (lf 129754720993336) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3277079)) (node (node (lf 118208171532435) (lf 1135017065582231568) (lf 118208171532435) (lf 118208171532435)) (node (lf 7084382990303170461848) (lf 1135030259721961548) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 53332555800657) (lf 8560226106682844512324) (lf 53332555800657) (lf 53332555800657)) (lf 3408215)) (node (node (lf 1400995) (lf 756690504405811228) (lf 1400995) (lf 1400995)) (node (lf 175926223028280) (lf 1130531062167699512) (lf 175926223028280) (lf 175926223028280)) (lf 16577781927) (lf 774708756306296856))) (node (node (node (lf 11208417415) (lf 963869282075697204) (lf 11208417415) (lf 11208417415)) (node (lf 8707709974640019669132) (lf 95668786282536) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 59928820162573) (lf 91268994875406) (lf 59928820162573) (lf 59928820162573)) (lf 7852597337)) (node (node (lf 44531361882121) (lf 10469212176) (lf 44531361882121) (lf 44531361882121)) (node (lf 93694038668630720082395158) (lf 138550143057966) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 53332287234073) (lf 17181491270) (lf 53332287234073) (lf 53332287234073)) (lf 3227941)) (node (node (lf 31337759285257) (lf 85772107743256) (lf 31337759285257) (lf 31337759285257)) (node (lf 94905178124558540946620442) (lf 10403020812) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 1892581) (lf 3162467)) (node (node (lf 8412526040113556504708) (lf 7379508363183486566428) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1728707) (lf 1130538760359821392) (lf 1728707) (lf 1728707)) (lf 59930564993069) (lf 13087473688)))) (node (node (node (node (lf 1204363) (lf 819744752982736926) (lf 1204363) (lf 1204363)) (node (lf 57728185999397) (lf 1134992876326453276) (lf 57728185999397) (lf 57728185999397)) (node (lf 118210990497927) (lf 127552476479496) (lf 118210990497927) (lf 118210990497927)) (lf 2105583)) (node (node (lf 756688309476966532) (lf 1135014321366990912) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1417385) (lf 8264925065921484406828) (lf 1417385) (lf 1417385)) (node (lf 53331750395977) (lf 10067050518) (lf 53331750395977) (lf 53331750395977)) (lf 17249050817)) (node (node (lf 86321931657349) (lf 900814488306286608) (lf 86321931657349) (lf 86321931657349)) (node (lf 35737953558581) (lf 8265006136212335362102) (lf 35737953558581) (lf 35737953558581)) (node (lf 2056403) (lf 135256305746036) (lf 2056403) (lf 2056403)) (lf 3424567)) (node (node (lf 1269907) (lf 7084369463003828371480) (lf 1269907) (lf 1269907)) (node (lf 8389107741) (lf 16845832248) (lf 8389107741) (lf 8389107741)) (lf 7315693605) (lf 3391869))) (node (node (node (lf 4630814725) (lf 1135014319756378152) (lf 4630814725) (lf 4630814725)) (node (lf 12416524425) (lf 783713201681711134) (lf 12416524425) (lf 12416524425)) (node (lf 48933703852101) (lf 1153030365385375752) (lf 48933703852101) (lf 48933703852101)) (lf 9224480056519836713138)) (node (node (lf 24740957888523) (lf 14362001475) (lf 24740957888523) (lf 24740957888523)) (node (lf 64325255864341) (lf 963864884029259820) (lf 64325255864341) (lf 64325255864341)) (node (lf 16443285653) (lf 108862791794726) (lf 16443285653) (lf 16443285653)) (lf 3178761)) (node (node (lf 47830836371475) (lf 864791188308672528) (lf 47830836371475) (lf 47830836371475)) (node (lf 4362543145) (lf 117660629778496) (lf 4362543145) (lf 4362543145)) (node (lf 1826911) (lf 1153035866164822072) (lf 1826911) (lf 1826911)) (lf 3227973)) (node (node (lf 10551960982613777399822) (lf 6198817663272125448220) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4228243487) (lf 16509788278) (lf 4228243487) (lf 4228243487)) (lf 7449927751) (lf 117653516083216))) (node (node (node (lf 1543626759) (lf 13087637548) (lf 1543626759) (lf 1543626759)) (node (lf 59926403915789) (lf 109961766567966) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912455598217) (lf 130851279847436) (lf 114912455598217) (lf 114912455598217)) (lf 135805995245751)) (node (node (lf 25840603750411) (lf 10200743952) (lf 25840603750411) (lf 25840603750411)) (node (lf 134702322458773) (lf 100067235512366) (lf 134702322458773) (lf 134702322458773)) (node (lf 1108007568553951430) (lf 17181376568) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3391773)) (node (node (lf 118209782210711) (lf 138546787221520) (lf 118209782210711) (lf 118209782210711)) (node (lf 864792845495894168) (lf 123159664394326) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1585320401457348688) (lf 1044943972181147718) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3359067)) (node (node (lf 88255274414894044227608610) (lf 6420241642551826022428) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12953559225) (lf 1130512371275055172) (lf 12953559225) (lf 12953559225)) (lf 7047274537) (lf 819744752580083736))) (node (node (node (lf 1122313) (lf 12080144436) (lf 1122313) (lf 1122313)) (node (lf 61026049777679) (lf 100066832859176) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344827939107644646129676) (lf 9530179598) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 1693418338862694456)) (node (node (lf 1543675923) (lf 819741997224149008) (lf 1543675923) (lf 1543675923)) (node (lf 93696104730989123407757334) (lf 100067638165556) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 761939) (lf 130855843250256) (lf 761939) (lf 761939)) (lf 3211559)) (node (node (lf 10330428896601853558792) (lf 9297870665461944008728) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1564851) (lf 1130484879860072462) (lf 1564851) (lf 1564851)) (lf 1876131) (lf 3309929)) (node (node (lf 88859811120682653817520134) (lf 98966515908636) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 97926681079912863791333380) (lf 1130537662458789992) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 13429720636300764741676) (lf 878294296783290396)))) (node (node (node (node (lf 1597587) (lf 1134993975838007326) (lf 1597587) (lf 1597587)) (node (lf 10920940896786378424328) (lf 9298167905236374257692) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 8486466154191170060422) (lf 17180983304) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 17248919761)) (node (node (lf 900812294652502150) (lf 13087801408) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1466419) (lf 8264952087519248678956) (lf 1466419) (lf 1466419)) (node (lf 1513262256791060552) (lf 91270471270436) (lf 1513262256791060552) (lf 1513262256791060552)) (lf 3162371)) (node (node (lf 10268876933) (lf 864786790262095888) (lf 10268876933) (lf 10268876933)) (node (lf 35737953558569) (lf 1008906378532192310) (lf 35737953558569) (lf 35737953558569)) (node (lf 6510321741) (lf 8560118002699601379364) (lf 6510321741) (lf 6510321741)) (lf 3391803)) (node (node (lf 10478164980977407000588) (lf 105563317338136) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12685058221) (lf 13288562758) (lf 12685058221) (lf 12685058221)) (lf 15638241477) (lf 3506557))) (node (node (node (lf 13221568645) (lf 819749701120606252) (lf 13221568645) (lf 13221568645)) (node (lf 1400875) (lf 8264952079822667284510) (lf 1400875) (lf 1400875)) (node (lf 48933166948361) (lf 140746615881736) (lf 48933166948361) (lf 48933166948361)) (lf 16980549875)) (node (node (lf 24740957888517) (lf 15033172035) (lf 24740957888517) (lf 24740957888517)) (node (lf 93091568025198314593337364) (lf 8265105209906579554348) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134154513055892) (lf 129753513033766) (lf 134154513055892) (lf 134154513055892)) (lf 3375377)) (node (node (lf 87421443301523) (lf 900825483422728208) (lf 87421443301523) (lf 87421443301523)) (node (lf 101717107974313) (lf 1135017065582264392) (lf 101717107974313) (lf 101717107974313)) (node (lf 15101321431) (lf 1153052358839484472) (lf 15101321431) (lf 15101321431)) (lf 3211591)) (node (node (lf 999903581552459918) (lf 7379409283991684235292) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12819292319) (lf 2097275) (lf 12819292319) (lf 12819292319)) (lf 16040927463) (lf 138546786885648))) (node (node (node (lf 4765048839) (lf 864786796906020910) (lf 4765048839) (lf 4765048839)) (node (lf 11068532865973856059404) (lf 9298167906335885885470) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1044949476249747592) (lf 1153011673955860492) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 135805928128694)) (node (node (lf 11745222795) (lf 783712100156669968) (lf 11745222795) (lf 11745222795)) (node (lf 9002839869819446395028) (lf 900815588086579246) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1108007568553853078) (lf 127556503011396) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3522845)) (node (node (lf 7896026202252887867526) (lf 15033171984) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 499755) (lf 1130504670667014152) (lf 499755) (lf 499755)) (node (lf 141302345474257) (lf 1107999865461997648) (lf 141302345474257) (lf 141302345474257)) (lf 3318163)) (node (node (lf 99517413531813) (lf 7895981168451274506268) (lf 99517413531813) (lf 99517413531813)) (node (lf 1153027620231151800) (lf 1130531063107223622) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 15638241481) (lf 107212584878104))) (node (node (node (lf 22541666230281) (lf 1008906383028650038) (lf 22541666230281) (lf 22541666230281)) (node (lf 12819226791) (lf 900812289551695912) (lf 12819226791) (lf 12819226791)) (node (lf 16040730767) (lf 135249460641806) (lf 16040730767) (lf 16040730767)) (lf 2072827)) (node (node (lf 12013723795) (lf 10603446288) (lf 12013723795) (lf 12013723795)) (node (lf 105015777091751) (lf 9298023803242437673012) (lf 105015777091751) (lf 105015777091751)) (node (lf 1007711) (lf 15838576728) (lf 1007711) (lf 1007711)) (lf 3326251)) (node (node (lf 84122774184073) (lf 92369177608216) (lf 84122774184073) (lf 84122774184073)) (node (lf 2056347) (lf 1130504671472320532) (lf 2056347) (lf 2056347)) (lf 1892515) (lf 3162479)) (node (node (lf 8486322024707362447522) (lf 7379562406379015110684) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 13490495621) (lf 78074452492296) (lf 13490495621) (lf 13490495621)) (lf 15906676909) (lf 819744752848519196))))))
set_option maxRecDepth 524288 in
private def p22177 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x38be1f18e2e9c6f071413b81f487f30f841fc41f7838a07da71ac22706060d5a70bc1c50b7609dc70b430b8b661a82102c06f039a0c2c1024e338b6610226d7c1cd1b5d38c60138171010d38be264840a9c5b0f842c783f89b5f0c0c6d74e2b815a146a3bcc6bd0ef2176a09ec0f702ce04f2713c1851c4d1216242851a9c530fac03884d5083d1246309848d891a14442484e27807602723c2c6fb0e461e1238ec7a30e3a0dba712c39f05c1388e138829c9c2718bc32d473580be1cd470c4793839a36ba261c17f013912fe25f85090985022602f80888e6b384c37d42eb8e6a1e4c02f82ea9c1f00d407b83f9027a1ccc366c7910d9916e61388604811316e470780889c2b015470a8086811307140444e218bca17da70fc4c50cbd0bee17d83809c1f383c3a145bb8b6e1022175c73f1ba1022e0e28053011316ec1754001811200040454e1b87c2386a70ec6d70dc5372e6e587349c3700ac1fc4e19838a16f40fb4e178e86383c0fa4e158d7a384e39187451ba116e61f185b9098e102a708cdb10e7d383e3af86f889bf37143b944dd89ba143c26f4e0d8eee021c35dc75f0d7536e62e68067083d1e0e01c8dda8d9f070c6dc42e38f061b3a16fc2e306e60b7a705c545081e135a6d7c0731b5d38260a3854709b5381e08d85330979381625385410acd380e01c8097001e032a6fec3291bf938067008e03195608546664e038432086c6504e01982e303410b8c089bff0ec429d86d29bfb0cec19b898e9bf703e40954df98cfa149405e8c730be6097c3ce87078f0e1c1a6fbc491091202c40734df58b5607ba6f9c533035137c605480c69bdf18bc3264ded8c5e169c326430181ba008217ec30105fa0e026f5c52b0ac537a62d5812703dd379e1de830c9bcb03e40ae41ad832606b26f1c0bd14291de6391877883b3070c017825703b106b629981ac9bc3049c16e4ddf8152039a6eec5450a35376e05480ca8cc319fc34e465f8cbe15ec3304dd78226375a102c5cf040915ae283850b091115a62b585070ad11c5e3c687169bb314cc25b83ce9baf14cc1e741bf878206fa6eac19303591cf62a1856285d70bac0fb46a18d6e1a8439e84089ba7004c2c44dd18b7a10261f184089b9f19c43378d389b9b0f8c02f840a9b971e4c35c4dc98dea1dca319c5890d0218cc28d4dc786de1c943d1871c8f2f0ebc1e446ad8f2e1ab43b185548f171e6c33b86af8d5e1e2a1fbc3e107ed37163c8873c9b87070c0ec4dc187c2163c21c83f69b7f15042b14db98566164401981da9afb091405780e6819f192434740cd819a001c0674d61893603ca6afc3bf1af91b4e36985549a6706441da812f036932de1d78d32992b191431f858898e70e542f9868898d70e2c29085390eff155c369c3cd0d4b1da43b5872c837b06540de46a389a608d63a886e48143072c01e85a9059e08d40f6409f8142001404f444f80c6027a115c47d09b101f600186a50d4501ee3c686d2809b01440298055009e013403d8c73192632dc14081cd1ac233ac03e85cf19da19ac6638227060607f203ecd6119d607342278205198e0c2c3358cec80f703bc028804f00f6325423e8c6a80f703bc029804f009a01ec63a8cb9050217446b08db5089e33cc1858d5f199101ee03d807900fa014c027804d0efe1744227822b08fa358469acd3518f108ae2e8844f050208ac69acc770cea31c2227c1cd1b7d08ae0e685d1050231e4227822b1b7234d26dfc2270606080a6dccdb9040536f625584da9ac307342e2822b040134d61f5844f0b86107a699c38b079934c66b08d311a6619a469a4d619abe356c3368d609abf19d43358d5e9b73052c4bd477f88fa31ba39cc66918f11b263c986c88de71e443bf46ed8b56012c20246e18ebe1ce2355c7930dd909fe35586f281670664059427b84fe09ec1c046b58dd2155c35a876c82b736e437040ff81fe056a6b7c52f1add36ee1d281aa9b731e8c3b04db7824a044c010411f821e047c01041ab8a6606aa0dfc549032a03940df4db5839a17441024db3895613026d5c1931b551b2e3c186ca8ef71e243bd46918cfe1a426d8c7930e6936be2e882028e9b1e8c3a64dad8dae1d8a381c7990e051d4e6ba87628ea31abc3a847198ea61dac38c4da78326369a6d5c39b0359369e29a8da69b531cd43c987749b4f0ea40d64da58c7a0e443434d0b8ade1972681cd030cde19c46654d03999a19cc67e4cd399a6340c33a8d0a9b471acc3cf4da18b8e19726cfcd751b370e3c6cd4d9d839e07441c04d818cfa36026cdc67d0a5218f434346b18d621b0c0794d998e4e1b5e3cc86d69b2f361c1e44d9581c206fa6c9c2bf1b231c9c387c7990e1d363e1f683ef0a35362e1518d8a9b1b0e2c1c48a0e9b1709141cf83809b13063c29481a09b0f35d43934d858742360e08c83ce9b0314a43434d7f824206326bec195028a06f237ac7910de91cbe35a872e8e171e1c38547098f461c226bdc0f9004135e60ca81be9aef12ac25e4d758f321e5a6b9c7251ae31e8c370476f8ada1dcc3c8876e9adf0e940d64d6d875e35ae1c4818f079a02e439681a30d671acc36e4d69831e02e40d18d6781e6359636b87990d810f461d485350357064c08d81aa879f064c0d5435b87a20d6c1e74d63831e148c1c481a08ab7064429d83b1036915662ad84f50ab1) (ReplayFast.packedGroup 6 0x9ac3484eb982320b7275bc4ab09b13ad620c85889d6718e416e4eb183e60bc2757c12105b93aa62978ea89d5b18043484eab8f3e1c8c2a84ea98d363812753c5431abd3a9627285589d4704140d04ea19aea1cc274fc127079d095612a86a69d3b04cc1794e9b85421c7274cc53f0ac93a5e74b84728b8b17140ff4e978e921b6a74ac5a903d13a4e3cd86af0cf511d63ce874908e93a4602381e69d1f16840f44e8d83d2079c2b7800504013a2e2978dd49af70ee41a283de9ac302f406a81b71ac21b0c3734287877a0be4143404d80d235ea000c087009a0002716c0271c62372c716428580d60a12742c0271d093a261ea83808e331c642694de98b3637a2743c5471af13a1621f83f89d0718c41554e81808e16a416b81ec9cff1c9c1e54e7d849e0e0273dc02b010d39e611782cf03d939de01285b101de1de63bc80849a4f09dc69347718ee2031a26fc5b109bd121624084849ceb0b340f64e738b360fda68ec59b1a3939c615183108d431a840434e6f81f206f2736c073040539ae0438e0f0d7139a673382030ade07b40f582c304c609ec1c082ff03f9399e13282c903cd39962e88200813b019404e4da987ee36a42ed4e63824235da730c141020137762558ddc9b8337042ed4e5f895e040272ec5ab03d9396e2d581ea9cb3099c0f54e2f80c6060c04b407d87c601f46914e17807a079a229c06708a6026a709c5490379384601f8459013537a601b83f89a4f16d410981f49a4b1ae435b86ab0dea076c6e181f503ee0e34157824107661a9c38ac71505e51e8e02982131c610a1614287a2994b385c6524d2380ba38ba2f4c5e90f2132be2aa86ff0ec5092e12585888b77143c28a848e87b338442dd42cb85960f641ac4c8f8b9e384a3c8c0ab049d12463c88c8f08a612423c2c78503f1323e6548c8f1a461e441f8845b195619bc3348cb11bd232ba647c407195619a43378c8f0919348e6518791089a348c334866f1a4a349a71ec6d71ac5323e6588c8f195d04ee01c809681a7034c09d4d259a4a323c2464de98b9a384a26fc4df081137063b98dc51add347e08a8100994b00c46e04c8f8c5e38f21f9cda907e52b8603282290135294e1cd83ce92970eec0dc479198da347c6528791091a36944a58a5301aa323c3058ae09a430efc0dc4a53991e294a68fc0670f123482652cca71a3e37a46528ca69caf17047094ca5994a108c6514de980ce1e246f44e559c22102a729c22900ca31ca728c74b0e6d393e2a181ba9297252c647cca5195213246474db9995619d46504d219b72348268fcd1f1c3300fc2cf84049a3f347c6534da58a9206ea1facdb107e9347623683f68f23018c3c887891a391e463c88d1d9b4a00fc01d8d1c9b2b31b40758c449a3b38fc68184ba8f23369400480630f2238a40c18d951a39385e6d48df89c1f36c41fc4dfd88ce123a6fcc58f0bb537a66558439194536966d280631bd202740c18ca09bd308dc6504d21995632a43348cb09a3f32ac2218ca89a3b347469086691a3d37062368dc09b4b018c6ca8789091a18446594d95995219d46554d6981f21e42681c50f0a2a122a669c5431af106a629781a898e70a0c3d1c5cb04011e6636580028f2305740af83bf0f1b15246bc441f8ba2107a3c4c5c3083d1e1e0b38e0e8407089c1014771839637a23b5c3931ad11da62db8e168ebf0e546fc475d9a06334a3adc3c51bf91d6633e8c72819f19fc06741a1831e06820d8c191036106de0c881b68d1719f434541d78386075a0eec1c303b9076e0e181da8347063c0d141a5831e06920cec18f0339067e0c7819e87e70f841f943f587c20fd21fdc3e107f506d60c881b4836706440d941f9838a07e2205c3e3081507d60e281f48eaf0f046ca47318cfa3692343c67d0d0d10361f1840c8d1319f43444035887a00d238dc7310e351ba639886e88dbf1cc436f46c58e621b1238fc76b0e3d1c8e3b5876884871c8c12146a98e461aa235ec7230d791d0e3af87428e931e1c3a446fd8f0e1bf2361c7870d851c463c687108dff1e6437f46a78f321a9a3a3c7990e8d1c863d187208e271e8c389474b8f121d2a34fc7910d3d15b63b8856c8a0b1d7428247218eae141238fc75b0a091bfe3ac850486df1c841b746a78e3e0dba121c6ff0485000e35380028d3f1a7c00146a98d52000a6f9c1931be516ee02d85ba9beb017c70c4db987d636e26e8c1cb1be907662cb81d89adf017c6e846cf842e1b3a0cbc1931add04060cb81008c6f1a0431b424f839e093a100c1cd040107fe0e681fe834f064c0d341a9832606a20d7c193035d07be0e581ee83db072c0f641e9839607a20f5c1cb03d507f60e681fc8bd71a0c2f5468f8cfe1a3a346c67f0d19107e1f5841e8557074415541e78396079a0ddc195037507060ca81c0837306540dc46938cfe1a4a6c0c3971b0110161f484049c5317347144db580e636d2376c3e90dd93936010857d0401392e25584d6889f08a42274e49827e00826d7c22d1b5d391e03281cd04520a041004e458a16123a716c43d1c5900d601a8e2c9c8704ac00b80c69c8300fc22d4e3f8a0e142c2454d8b877a362a36ec6dd06de1dac39046fb8e461bea17cc2f9070138f62e3865a9b9337242ed44df89be176a03ec07d0e7d080e0e6820304020be413d4e3b844e36ba71ccd99078d)) (q (ReplayFast.packedGroup 6 0x3bec39241e58bbe07942d641118222048c0104fbd86720c8c4cc4fbb864629d27dccd9907993ede0a28f0a9f6b35cc1e64fb385be396c25f4fb1930a0ce46244de1874237827d7cd73036d3eb609082de9f570c8c66b4fa9867226227d3c0db00413e9616d82dd008e07aa7d1c4650bd53e8615280209f3f09e417681b084db09b41704f9d8c720b8228ac51509113e6e6798ca7041a32e27ccc04508c13e561e78f951ba9092e6ce824b07013e5e1d883ad14893e2e1d78f8a9f2b01040654f939baa0f3c0208dda9f233dcc7c7cd9906b53e360f98c6e9f170eb456a4f89854e0e022d6c3fd0c9616b27c3c77b0ddd3e161c08d9d048e162279cc3ed1e713e0e5428dc913a13e0600b815e9eff049c0d74f638a663d8a7b7c5f31edd3dde39783ca9eeb040c31c84be9cb314f40db4d3b876206da0fdcb3b16b62c441c58d3b1cb23dd439381fa8ebf0e2c76a875f0f420d9c39783cc9cb32cec1c58e590e4e3dd636b8b511b9214cc5104d3b96b61a7469d4e59862a0d6a69dcb3b07163dfc0fd87270dae35d47be8a210742049c0d78d3b0bbe17847bb82df0086396269dc38b03f61c9c6ba86d71efa288409383a11eea0b741518b27064634f46a0866f1a7507ee1c5835b196e0f3419b832306722bb41d88a8d164e26cc0fd8a6105463d327bac63907163dd27bfcb3b07160c541ad87270dae3df45108e9f87423a7a7becdc916a13dee09c853d03693de63978f569eef18e47bac6870a4a2d427b9c5291e1d3dc67598a209edf02f412f4f5b8c0e18242c44e77817a17c26b0c3b71ac139a62238e768447088c734477180961dc2015c4270055137e21684de9e8316d47a04f2783263c9a79bc0531e6d38b621e8e2c9cdb17447364ca588723292204c05508113aee2558f029d730e8475c4ea3874e3aea693c38f1d45000601280008f4711243d14d1d80a6349a017c02f1a39090e0e382429e5b0e4c7964f4b872e3d2a739c0371ce53cbe2d48f2e9d3f14cc74f4e67845e399a3abc1950ead3c2e2a48f5a81f70b1c07d4e5b8096396a70cc5351e15116622c8e18883f01cc20f4dd1809637427b6c3bb1e310af615e82589e5b149c7964f6b8a8615927b4c527079636647964f678a460e3c27885551b5a3c927b2cdd51e46032a7b1c3cf1baa02a46db4f61824a06ba759c3970a521b5c6ba81a11d6636027afc3a30242192416e4f5d870e0f1a6e4c5271b913d6e1e080e503813d6629c85230aa93d5e19c835a9eab055c69046a38d4606d27a9c31f06b51e661d081aa814b029401687989ea314f409881b49e9f139c2ac4f4d828a0efc1864f4b8a52068a735c49501e539560368dde9c1f1ad40db4dc98176068a1fcc51f0aad0dbe1d68241078e0dbc173827885ef00f41188e78805700ac2c78e6b0b6600ac2c784eb1caa0fe217ac2f706ca0bd207dc0fb1d05137e02f84de974f00dc70741f59b9207d25cecb99174e10945ce476980be1da26e1c0370b36370a6e9c0151ba518de321863684db010c1364f49809639e27a3c14b03113d160bf809684db169413681ea9cf309a476f4e319b9638c24e7c5a91cf1184e309849290771ff405c883a881310a4204408584160212480c9cf12013d0e73c81ed14cb0b3425e49cf94ca02e44e74f418b1a084c2ed4f3f8a520e5c3444f3d9ae60f2a732c0731cc93cee383872a8f331e640844f3987d612224a4c94911ce030448b490191b62424060890087f70fec3784647808e191a205c05508153cde1078175010d1d0e37c874308193cd601f803b09753cce29d826087f71b841fd4f3187620f2a067c5310746033a797c2cf03d13cb606081a29e5704841a6818a9e530fbc1f584d88e2f1c5c3944f278a6602c4054851b06ea3752792c5231d453c8e6d380411df93c1e0a7815500411dbe25584ba8c8f0b5c78345fd8bfa17e42c446418c82191c2c445f180fe03d22f7c5f10bde1dba790c3bf0a8e055c0de4f1f8a722cda78ec3bf028a06e278dc547028e06ea78cc547028e06f278bc3bf02a606e278ac5231e1d3c4e2918f0f1b5a1552788c5231e1e1b166d68556882b1b143b6435f8bba105422d4261836e056e0ad855484bb09841af825c9e1f0e4c05c81a29e1b14ec528476f8ede176a785c3a90d1d3b5e29a8ed69dfb14d477e4f0982320b7a783c5a903dd3bfe29a8efe9e0b046c6f94ee187423b823acc51f1d561d62579c32d06462bca781c11b09753c062978d849dff046477ec3a9079d3b4e2968ed29df71c2413c4ef98b9e07fa77bc0b5034d3bd629087309de709043af4ef189660402777c39d0d3235ea776c39d0d213bae1cd81aa9dd30e641a583de9dcf01ac0fe4ee59c52107c1874ee388ce02ca770c119034d3b7e2d281ea9d67040c7594e9980de07f2702c5a503d11a2e2978e04834b1a2c6d181a486db14ac74c42bd86da0af276ec1e91db716a42d286929db314c4347468b8be614943454ed787521a4276ac5250eb11c1612f82bf0e221c122b3c53f0acd3b4e34a8e048bff3a8439345fb8bfe17ec2c44ed186521e5a767c4a70ad13af61d38ebc9d9b0ca41e44ecb9b0e1a1a764cd970d0d3b1e6c386888f370e443cd4ec58e2e1b9275ec52d1d793b0e2d384049d83150425385629d7f0aa472f478f8e5e1e3a75ec6951d591e6e15f87110f361a1a75dcda70a6a) (q (ReplayFast.packedGroup 6 0x3efe14f8d8306963ec61a6829c9d3b195474e4fa98a92363c7e64fa5870e0f327b8c6491bc13b2e3728eb980f605e275ac48f091a119475a48ab914e22ac0104e7d85b216a416e4a1f8a923f3a14fce9f053d26c60818efc933b0b6c2d28fa48bbf035473e85df151a1afc03f80f08bd317a41c0429f94420a7c80f899d13620e8c7d880b9048240dc15190251ee22cea4d8c99d1b0603347d4499da01a0a7a3c6cfbf04bd078608e81e08e03055c800429f94422d6c294829f15da35b480e429f831e407c6c182ad1d960a7c59c8adb155a19f41cb80b904823dcc3809035206e0dc44ce80d101aa1e34526499d8db61b0c07881fb13390a7e7658aed0732063c80f8d8320762b0c50f89b10726090481b829f0e02409c561824107660c9c5ca871c8e030e4c36a8701033a3ae412c503787260b6c16e81d3020640da81dcaed0732063c80f867d072e407405c82411ee61b5436d870704b2074c16d829f0546409438e5039822a0b7281bc31103393ae60818eb8a067018404b4ecba03e360c8198b3915b62ab41ca8f730172090436d87071d9540d614f82a30e3a0ecc58b50338732063c80f8aed203a0e4c1208eaf053e0a8c81290330e3a19f45ad503381720e4c3808ecb82423b2a7d8cd83019a2ab455c80a701763ec27d4cd8315b62a5c05380b91f523122818cd991ead3fb66c383cc933b3fb44ce4ddf9bbe00146f8502f9b0e3602816c39920571a5c1ef4e7388d639ca814c3bb1af1409e1518b24a03f192480f502587662c9a811c5491abd177e2ef8b26a0431b1c084501f8c7240745108b5b1f833f047b9501d9b062b12188cfbf04b108060a282a3200208041884e7d876e2982058c5190162119473e45a38b4616743164a1f958602e450f501b944202e45624fef9fde33347e282131819406628b850d0975405e7f78c0d196a084c6664da585a23bf26c1cd830c023692351c53d0d453f2e29a8efd05a21a4a6d2cd83073e19247e5414382863692079c0d101e5405629a8da704d61a4a7efcfdf201e29ea809c4df198d40461dd83dea01f0c9419d8998a01b1a5c067419f8176067a288c511018602ca805c3971b9140261808da4a00f0e5c6c45005882212327d1c5fb1f461622801c1f319853e3606a8f8ca0030a8c1864fff810213cc0bd4f9d872e3e727fec1bd00d235e2091c39f024603140d34ffb812e04ec01d81a69ff30c040dc4ff78d3a341a7fac039013114562a285148403173c03582009fe301847f880969fe7018404d8ff1800e039a10acff1042a083c64f4ff1981608246044fef9fde08441078c169fdf32f410d8c0a9b070a646c14f4d854605147f78f4c9f3f15240de8f9f1af13fbe18885cf040201ac0dc4fed81022caa6c1cd8316753fae193899c9fd300240af4fe7864a32d26c1c3c51b053f9614f82e09fc704bc1794fe1825a06f27bfc5331efd3be6292846f0d11340e68184d889bb3be46da81fd00de13726c1ce9f1b053e766c48d8102063e727efcfdf066a0c8453a4fdf93320c7c4be4d83851a360a7eec0a7055a26cc0fd8a8d1fae027c19a8c0c9fb703b467d4fd9846e307c7ebc9b303f602045a34d83852e360a7e9c38b0d0d360e0538fd30e4e1b5c1568d83136607ec34e807f1fab027c60f4d839b062a2a7e9c35b1f5232dc19c89b09fa319845e04fcf86ee0a947e6c3011af13f2e29886929f8f38e40ce4fab8a8a107a7a3c3411e8d3e7e09f83009ee3090405c8389079a35b4393851d0e061a4c2f6825e8a2b145426c40a79ee204640538efd16b51176207845c8bbf35c406a85df09fe06da7becfb91b913d7e1a082a31ebd07860f082de9cd714c41d18e6a9ee33dc41a08f7c9f0719fc5ad4f7d9ee2029c1518f5f16b53dc659383ad14420e2419183cb0e4e1b5c7be4f5387123722735c6490d25360e1c58f82814f1e64053470981a239aa2c9c0450975029e0538341069a164c1468685055a07ec0538341069a0c541c58f8b078e1cac37e8aed168e2c9c546808303e6360a053c0a70e113c26207848c9df7052420b84dc9d97096475cc1d305bd397e19b835a8b272a3459385931b323d4a724c1d11f41381e0a38f0a8b5b368c7a540a79d3e16b45108271014e0ec41d68a611f6e2c9a053c38b014e0f326c1c5d9043916b62d68709958a1d7c5a845ad8b5a0a8c3848eb90c720e2c5768b51196e1494765470995da16b41d7839f05460e2c1e68f710e4d177e0c88d710e123e7c38e45ad8bbe16b454b875f15c916b67c585df07160f343938d751c0e360c2d680d514c116b67c5838b079a1c946b8867d164e2b142d68a609b070e847708d830a0e147434386391d723c241bb8fc69c0f177c7c5838b079a1c9c36b8e070d0a1a747d54593958a3dcc510424382863922053c529073e09443938fcb0dae35d47a58dc91b021a2405385930485177e14b86850d3a177c66b45ad832206c41208e5f0b591ac635886e69cbf0bb438e4e079df62a923bec13f1cbd0c0607183008bcf12ac703421f8106176410f42438bce090c3be85f69f971c9c392867d031e3acc14f871c9f930edc0db4fc79af2010c6ed4fa78a520e5c7e081a081c303847d34e5981aa0edc72c4fc598e23b9c65a4fc383e632d27e0cda31b013efe38386da9f77048416c4efb9ee627ea2efc3371f7516b61d78cb70482) (ReplayFast.packedGroup 6 0x2ca624d8b289b97372c79b4cff873e3e1260accfd182a33fc1098cbaa12f0c541e549e187120e1c1c589e0a12b31c466480eb1891423e8479093189e03a4609509381d603b45fd509180ce00f404d508f98ea31040778bfe82b714ec0ad81b4a1134224846c0bd01722702845c3b11f5d422647d80c111b1047608e810d060139a624e8497121133fe6288cfd19e2340465d8cff182a16340298e68a10f0ebc7f65085828e1362841c06900d64002490c921092e248a840c5211fa541fe290851f16612cfe24e8b3ea0fb0e840c98fa19b3a3e841c0507b8a761c8283cc6391fdb0e2c7f68fd2a0ef176433d4e0f8a760ec47075075876e3cca839cef3145d41c624e849b15bd29fe24d8a7e9d630ecc758490b89ca242a837c4e51305098629d83b104c141b619a8321120541ae3918558899f14e42674f81801e3e02834cf2d1b323e92833c3b114c1419627581311d963d422d4c5a90c993aee2998eba8c6b411c31a8588933b267453a8a71062e29ea831c0c5022e069a830c35319ad005e00b801101cd18d66e9801b01cd11fe243847f08b50aae31a82aa9b070ed46c150559dfa042c82a8f1ca0bf14c425c4fe181a23c727e1c5491fc13d8629983a5018a3d8218cc3191f8541760ea8cb2a0b732cc346ce951c0a1a3282cc385057d415e1c28387153d415679180e08d130e2c34450538a663772828cfcb1fe9050e1808143004118ce2e68632a09f126407a504d876a2c9a825c241071a1a9a7f1c2a106363f8a2f4c31b057d03ee76b8e19075219fc0c983bb2022369c77e834301f60a3c14a85e89f9f0ee41a183de85631c0c35382b104b50bc615083ad1cfa1c5c1784d899f9e36227efc38f1fbe3722824ce1d1cb1411e00c801301cd3a6e1d98e9a8c6318c43264dbd825a36f2822c3171cf939162838e44a08714a481a50418a621a4281fc389079940f630086971cfd40ee207845e9efb0e247be50378cfe14c4255848509b140d61958e391a4d409e01c80c8a04b14a413e501d875a2c9a317c62f0cb9406e80d82be8b87170c2c4501b8c723b6273fc5311dd91b7636e819c9b3f367c73f4eb99d721b62807c32d0795390e0208e42856f0e5c15b4feb875a3d720f6c5a103d93f7e36f87a11b353f660a58dbd8a8a36f213ec27d1b350ade36b8d751b120adc6c0459f8b3e12fa7e7c2b91b013e2601d812a9ef70ed47bd4ec58ade193272ec04b1cb9360e09c853d05e63b140da459d8b3a19324cec99d15ea0ca458b499d86320c7c57e427d8f3e1acc69340ff8012004404b40a78032002c064402f9b0600bc053867f074603fc15183bd04fa064c29a838104923d923c2c3ef07d212e213ec02f01fe0ef415182e5014e0e8c33f8d83133a407480d827116de0e0431086270c2e09ec13e8c5518a6315c6238c410b6a179402c87850c0936961068c52933b360c80d80cd18b90d261d1834907bd03fe01781bf01fd266659389758caa2d5a07fcf8901fe3b8c05390271b4e00bc6c18fdf1fb103fe0538d8301fe369c4ba901b206925d605380ff1b4e00bc7c48d83051e36947e740ff814e03fc80e83dd069103fe6c180a71fd600bc1478f891b4a407429a899d1c0630344ba89991f12360c7e580ff192204bc4d94feb8c92029a7f4c38704b53f762a48d8e9faf3f2c7f480ca9fab0e1c12f497592ea01fc514499d874626743494fcd85ba011c16d4fcb801e00140654fbd803600340634ae180722b82771cfbd1f9907ee0a9803d05b1029e77180a71f960cfc1a082ad0d3a07ec7eb8fd49f9700bc1488ee31fba2cea053cfcb1dc6029c0178fdf85220d5a7decfbd1fd53f660668fcfa03631227e6cfbd162d3f2e7e58291005d3f2e7c48ee31fbe3efe34e8cd69f13029c771c293005d029e0538b3a9cfb0eb41e340a5872e36240528f4a9ca3103c681c5451a05384e1248ee29bc711946ee4da5a01e29d4193897c930b3b14177415385b239f40f5414d82a60534010429f8d023e22017cd83053e00bc19e833f053925ae60b8c0b041a302224fcc4718a62fec1098da4805f0a7c6c182ad005e127c1038227047208dc117896b1b4e26143158621203636966238c5317f631146278c55005216440ed84470d561dd47a049859b4e360c80d8c5c92d7360c01783a3053e25ac3108fcb203925ae1a480cc893f409414f83dd093d177e5938a8d03e62bb224fc0cf005d0d266d28e18805f0a7c156802f07323f347ec402f9b060a7c1569027005e3f341a482070d3a31741138239046e08bc6618d0f183e32cc2da859101de00940ed8cfb0d56188c3ba8d130bb6095c040898486930a7c7df802fa04e360c14f834b0692177c1dd903512d6141c7fe81fd005e3f3c07780bd07ba330c67d86291a1e084c542402fa04e177c1dd8d83053e0d2c1a4896b0a0e06f481a83dd183e027c7178421007a00fc6598ce5094a33ec236849f1ca200ba4b5d0351baa378c7e780b912d601fc4e84de39baa0eec81a83dd183e027c7098e2f007e33942528cfb1bc611b455c503587ba31722efcd830bbe2b1405e8b50a04f360c74f80cc9fb3409434e8fd8a04b0a7c7dfcfbf06ad407e09d8039001e031a80ecd8301993f3e4c2807f14cd26664cc807f14e93f3614f8d831f61177e6c1829f06960d245768ac5136609045ad83950bbe29826f1c0b91bc5)))) (q (q (ReplayFast.packedGroup 6 0x9c0b780868467173c182865c841f011c73a41ed8a2e14340f684b88117083c04541ed80023a0480c41c1884208cc0e086ed17ad07061198001007a07040f68e5d05d219845ef42e9846600040e08e5d007a07b4174842717590ba63308bda838311040308513002a08cc34185190d02072c30981c117be16843318588838311040318233171201945e2806116fa000428c851306f60df433581c1062a0844174830d1206289406a8a690c16124a309c44106f6018c032800106fa184c218866b062a0c345e38b8b05d2084453b466b8466143428b8bf901422992309cbad0882018411985190a26184a331c5bf0925110601e84210002026a119c421000208cc848866a84671104012842104661bb45ed4233888211245ec87690cc642ac1198bf28ed3144c1f581cb0a1a1a0c28c837f0b5618cc5fa466b88822d8421086ec888319ac21e844108421da23b8c6fb03f11da65b28001212119ae5d680258396168401245c3a17e2f42000c221000116a635c84359b6210d2000c22f000110d62c784411c3508ce340867f04650b5e35b8dc51c3e3732119c2cf0b5100060008233175902265798b15063a2be2012c6830d020fac2e1400180022e5c340867f0cea19c45f985a905ae4062000cb97000219ac01286750ce22fca012c4b7004a19d45e34025840e05d421a8d5900961dc401380251706099c0448ddb170e2ddc2e38769170905d60ba816f17051dc621a8e14804b00940138b6a8cd72e5c118867516c900062d583e904622e5c341851906fe144c28681cb00022d8c319866b16d10006000877117c218845f3477180022e5c2d583e90d0614641bf85130a1a072c31987710c422f523b8c66b1a2100065cb80010a2616ac0e583e90a1a1a0c28c837f0c6619ac5e98bf48003081c5cb8d59178a19ac5f285c717c63d043b987770dea1aec68e8b7d17ba11240ba87a300022e045ba826701521dc27a0cf4108922f7285fc66f17990fde23883f69cf7110473d4bd797ae2d945ee842917b12f5e85f8b6108662f5a85fc425087e2d8a5fccbcd08622f225eacbd50cd62fe2330c661084e10c45ec466197ba10f45eb45638ac61982855c66b0cd22f326acc6830d02072c1f485ab0b112f4e33a866917a5354e1ce90aa844b019401e8225013517de2f282570bed07d62da81f4993f25ac10c8213193d352e1d8853b0efd30fe1918e7c986f150c1dd81bc8987018c01d84c2985f30bc61b8d4b087e3562617cc2f187e10a46a94c2f884a10cc61750bd905e20c418b882ca1770b9437a8df4810b00a40424dcd8b7a373285ccca1196a082c60650b7806e077285acfb91ac542ce29584b8a1630e6c0d650af89e21562856c12f076a056a855c6990d1d429e2958d769d5f0a8c1a08eae9fa71e2c7e950a5865a4042850c52311dd40562768558a023241c7524f6b870a403a792c53909ca1552781c3a72029067e293819e869b14cc781402b80aa00aa08ac389022907861a681e08efb0e6c808410f821e1df2709c52b1ed534961c78f2481bf037c709470d806634921b7c70d06dd0af61c682bc80fb017403e478787c21e1a4a9c38912a5426e1d783ad15ad30f66158439187941be278906e8d0f0e5434350838726068a726c53b145504561c981149c73073472649539c72068a086c10d12a5405e29d853914b902be85280af0c2e18ac246862705320f74149829b1d3e03347329017211e243a83ac0d520e940e629d88fe9b47368c76a4f5187623d4231bc2a70c6d3f2606a8fc89f47152c85049058a8a1362464c4f109da268a2f5c90506722322126c24d0bd5091e2c482471f453fbe615909b18793b961c981a09c9306fc14e4ddf88ce122a60ac37706e20b6a50fc559120f1a941ad40af8c2e02ba24fc471189d066629a8692815f02bc2a590aa8163144c28c8488815f18ac2a580af0c420a4c4ab40af8c42189c05890a70a9639ac34e83d505360e6474f8ddf01a20ab46bf8a1f015e3b9c483849f08bd02be151908301ce06640578380943f2eac5cb82a58cea2eb20a9ce691f0904a61cf815305b60b7c0e88129143d054e1cf80e301ba072c0f183011c9240e208ac397155d02c685390a507320eec31086270c560a6c14c80b081cb126c24e8a0a80130024152811502a502c674f80cd01ca03446bf90ad01623b9c483cfef120e3052058c549037a038c072819505463c840588ee5091142b674f80e5055a117c732849e9eff0e847bf49579cd61a72468c4ed11a112be257895691a313c446850aba13e0a6434e50a988823532853c3dd214b152c34e90a38c4239aa850c69d213f18047354907920e304c6798cc9089205d44bd509d87de16142be865d09ad42661c481a29aaf42646a884291aad426e2138c32a13310d42208d469f0b256424b89509cd3127424d8b4094ff052c80049079cd229fc4834f698a6a369c0548f649cc3126c24e84f11341347e5048b330176251a684c3931ed119061d186410d2504461d08e4905ba0b6c0e58110997f02e44014953895e254a4dcc0bb137132b629d86b50365255e1528d1e92a70a94730490b8a42148c28f8a169203148428f8956893f11842078e5b019a127c60a890112163e6c4a9846f197e34241068cac92a713944a9490192023e6c077896a9393001c00280e69203240405d80bd1391) (q (ReplayFast.packedGroup 6 0x1ddc2af87c694d3148439884e51d55157e40688570abe1daa532c4f111811eb627885548b0320344598f2d10ad10be21787ac8afb0fac2d5848d07da12242a485810afa15d42c282930c6916ae2d58a2582ea2302481c69b1d9d22ae459880d01761f1a2d5c617116616ac3e38615893633ea2d5c4950c2a12942d544c187d20fbc08d84c088db11b42358c54914b0ec47d248a3875e0f3224fccdb093e33d23b8c7710e8916ae2d588a290e71b147964869918e06cc40648478a76209240ec38b0da51f9e7a88d731e611f2e3f381b30f95201629183891a951fee290838b1a9516ae1f485ab19c91f8e290838b1bfd1f7e3a487668d4b1a941e547bd874e180482047b99d421d8a3d3d06b0f3d1e96291876a8f370cf41ef4785820a05e23bbc5230a3e20123b4cd711f911bb627884e50fc51a9e74f864c8d43386431086928cd714d41d4866b1dad19b61d38eac8cd718047b24663865a18f41c587310f361e841b28f768cc31a5c319c6011dd9189632a8d288c27361c79845e3875219322e9c3a9035d130629984c085bb0e6416e45cf87d20fbc324853109811726150831d0caa360a2e3c32503e634a22e1c38b1d9117062a390848b7f0fa41f785b98a6212ea2d7c67f032614d46c742dd85460cf416e45ad85460cf41dc830c8b570fac67785ab084e343a2d0cc1f0416330a10ac21521710c1624d877e85f3129422d417582ea12a417c83050ad10be617c88a307d60fa4251845a8abf209406a8868885707b464b437d87763a1a17cc2f90b5a10ac2d0855f0b560df22afc2f90b5a10c42d0855f07d2189466f45ad87d216841f58cd88b430be4212843d086e0fac2d58cea8abf0be41f583e919de109467244298a8614bc2b2437d87d60fa41be8d49088635121bec4310856353a17cc37d05f208ec2148cfc8867141c1e744298852109c1f48cdc88530fac674437d87d633a4210857d0aea178c1f48cfd084e337217cc3e907d60df417c84290c4a30ba214cd570866112421f8d4886fb0be4214862506fa157a214c3e907d630ba1bec3eb07d210a4212843118590be617c837c8abf0fac1f48fee8abb0fa41f7905e885f1fec05d88468853309c21e8c3486fb0fac1f4837d185630cc2118c3886fb0fac1f4837d085e10ec6a3437d87d60fa46a684291aa90c16308830482eb05d445143058a823ce20bac3eb07d20c141be8b9d02e90df61f58ba1084e108c2d58bac82eb0df4182855d07d616842d581748abb0fb41f7855d0abe146a1bec30507d633bc2128d06860b0c141f583e919b210ac66e41b386fa0fac1f481b30b5616b466c8cdf086233722d6c37d036616ac2d68425084e33f22d6c37d036616ac1f58ceb087a33a22d5c6270c5233ea2d0c437084633a217cc2f907d60fa42d08c27085630a22d0c437084a30c217cc43f05f1132e6d18f2c88ab1654805437f838e0724353437d86fe23041be845509961d8c36b8d751e9611c479f44cb836614a4265855686fb06cc1be459581763a5a22ac1b307d2336c25288a286fb0df4283852907d211541f583ef0ab2155c75284f10a7622943ef908510390df61be8103200e1b7c3d08d810c721e121bec3e907de12ea182c37d060a0fa42ae855f17362e646c7437d87d2336a0d9c37f07d206cc0cd86850aea007c00a800d0b0a006c455837d0f7a165406480bb005e18f43268c608b2b1ef401788728a3311bc67041b387d2132c22a81b2899714dc29d82ff098f3ca41f5909d02ae209217fc539117106ce0d985290aaa1394452849b0f7106ce294855507d20bfc371849507d622cc1f683ef0a8a2414245812d01a206cc278854509360fac1f787a5210a1e9c24d881c88ab1d8c17fc6d71aea0bfa1bec46d08d60df21bfc3e907de14ac1bf84bb07ef18e40818fa686ff0fa41f790b286fb16b479f430587d2339217fcd811eea401a17cc3eb07d211142198d4485d700e47cc42d785fe0be2167c0651c4d0a962c885da841f16541be417582ea33f4678842d19d107b60f68c93099633b20f6c4c9098e32620e0cdb9195105d60ba8cf30862339a0bac443085633aa058c42305d639ca012c52d1aa5000601280b117d207b46ac80011cba07045e582cf17da19bc3328174838319b433a817597de17045f540b1800207040f68e5d041e3a0416781750dda112c22a84571ab20a945bf8bcf16be2f245e985cf17861e8c10980b082eb00041078e81170607b472e82cf179a35642d781c10dda115c22a844b16ca2fc45ee8175004e086c02a86a0841f00040f682d70b56083c286851709790b5e0f685a108aa0b5c2e18bce85af07b42d0845505ae19c41828bf285af2fdc3398bf0850b0e5c6cb8f3e804b00040f68f49004a2eba058c6b721760b5a012c49503da3564058802507ed02c600081ed1cb60a641bf84950bda1464289850d01620a142df40b1892a07b41bf8d590b72171c05845638a2614342b145b983da0dfc6ac85ab07d21a040e58f5b0ba50dfe0f686ed0b9216ac1f486830a320dfc289850d039618cc2268b650b722f4c5b345c98bda12540f68d590002396c289850d00ee1bb414c85dd08be17242dfc5630c5916e60f685ab0096000428685171e85168637681ec8927018c7a244418b723992142c28509150fde2df80b086fb00c41fb43058cde19d45e842e980aa) (ReplayFast.packedGroup 6 0x2e04172881502fe0efc1de904706e2081c0058019031a12dc11e85fd047634d402c80cb18a5016621082d500b2162c22d86190566070216ac1cd05a9162e0e585b503ee1bd43b985db054a162a2fec1cd039617f211ec577039a002c2c381cb00321a9c11e86f90c5219348478e9f018d1a9e0058013003202640d580c718921a9c62846f9839a002c0e58019047a18a430e8627211e3b5c06345fd8bc208f216accb5197619d465e42b38b2207d466886751a0107060e581c0831b411c2bb800b0b0e07440e5801905b2193477e80c7188a31246208c4305661be20bfcb810016006440a85fd018e2dbc0e78b7304960d1c0e881cd061a0e046248c4703963114628817f18860acc0b982d5031a1a9e33a823b18a50b563e987c90f9e19247e087e482ff0b5425b8dfb189605fc01b859b17f610fc6e58e1a8bfb07341a381d1061e15dc2c385fd0cfe1a9a2fec1930aee002c0e7801303a200642fe8381075237ba40ac00b00322e040658c588df3205406a8858868f092c5c0800b00320b9419f834701961be25bec5211e492da631e88c28df31be46d385770b0e193462c823918a619bc62846f9839a311c103800b003a04ac6218239046e314c5fd85b500a607dc37c86bb0f463142125c8531072092c5c0800b0032032c41ac1cd0396311462382091891092e5c081cd0016004c0e58b85188a311c125820d0416314c5fd84531c2218a430e8c4d1896313c0588c5484972e045c28b6f16e62df418a857f0aee161c0e8882b077a092c41a839d1062369c3fa8c5d0fb21a542918832906b2df441583bd17022e145b98315106a0cf45b48830906b2e045c2882d106a15dc2c3864d0c7a31625c2c00b0032032a5becb810aee073400581cf0026161c0e881cb003209c45be80c70326388c1dc839b068a0cf41c080970cfe2e345c88b5d0c9a082c5d8882d0c7a20d25becb7316de2df414e4b8381d2307a5c0c853017a22ba5bfd08b06b52df61dc8b7787ae36725bacb750ff202ec4224b75817a32fa5b5c82701721fd25b4c0190026002c0e785fd018e07340e58c49188a311c5b7833f0682367404b83a317f6082c41a88271f221fd25b3c6491cc52d9605e80bb13c52536017894c921b00bc4864b639d72401a5b0cf3d03692d7e29380bb12a519a666a8ccb0cd2333258ac3af20d12be61d88fb51f912bce1e08cd289c7138c24e855894ef04c4273815a87f3126c1fc4a658936147c6a5400d87820032512c12d0361231e04c8c0c9183139c2aa48b98a9222ce6bc8ffd0b1122ae2738f58913f14ec7e4489787163b1c1e64889881e2412436d0a70e4e21a608186d7200d215e6b8855a908f12ac7054837870a410a006c54319a600340de482987623b2c0da47e786720e2c3f348258c7a0cb47e9481d81220234010458b8b16163c2668ca2901b02a4020800c8fef35e41b88dd48fdf19246bb47d99f1e3c3a3e5c52d0a860ea41e78e8b1e46334c0de80a900191f1e082832b1f1e06723d9ccf918fe03b460e47af81e235940d147a98a7e392a2e5c5cb05060b5c0ff404d8b1e16c42388da8801b00340264111801a0442376c00d19fd091e00682468c8300343204129801a04a208ec00d02391a060068fa08bfb003483e414d801a05320a1c00d0285090e00682428bf7003480445e3801a41522e7c00d1d6916fe0068f5a8b5f00347fc45ab801a3e7a180c00d0601038600680e0849700341254589801a3d8a2c2c00d0bf516060068f06823f003408f4575801a17f22b1c00d1b6d15760068c948a6f00342c44021801a0082266c03f089a1012260ce311d09122626084890999145e340850d0cfe145c32685a7097513365d58675172d13065e0862717590276114809c810b014c0424489978218ac24441f584ee01640fa448997820f742b1442fa0961c9a1f9c00117190fbe1f985da87d737e45d3877487d30ec41c485231f72068a12ec32b0fcd06ce25584b8834b0e5c06081a4833f075412e4175899a33a200ac3851d99003600a819f104a0ec40ba88c1108e00341f483ef069a0fac406419f833e06cc21788c6833f067c406442f832a19fc2988fdc87d700541c485230b560fac1f483ef216a1dfc08184950ad612ea1f6c389187d067e74f800d0aea16140d585e30981005600a889e801b2894006854b14ca1fba006c015113e0034406819f0fde231c19c8521120e0fb20cfc5af0a6e067c3b6872f1eae1fba0cfc42f0aa9007e290881c801b066c006819f0911003600684f10f95003600f800d0b7e1574324812a833f1f1c00a81b30ec61b5c2c087d9112e349443685cf0206067c44445818a461d8c36b819b071222ac0d144898a460fb62d583eb07da15542ac8537092a12222bece3d0ec5131e1c2832b079510be28f88b285ff0ee417f40158532005200dc4150aa500560ba88c1085e148c00d80150ec61b5c2c04015802a15f424a81751182155c2ac85370a76131c37645a18dae1d8c857442f8036203217fc33d1ce1006e299839b00363e52147c5a119650056775880d10d20bfc7de828f003e0054006801b073a0a4c34b8e391af61ea42af842f18b91ea63d790030f65157e05c8c5c85ff3ef414788290f521fdc05c81b318ba1a5c41b428f9dd60a3c2be849502ea23042af8f6d0f8e0bfc42b880d11721dde2728f128abf))) (q (ReplayFast.packedGroup 6 0x11461668d0d0b6600fc6918e2f1931113668282cd1a1a00fc226866f1d86345a04dc03f059a3434210843119da019c3c5809a88830b346868d050bee0284169c66f1a2d0b363138d1a858b37a467141c5840e0b340e28d171e5e3a5416982c519aa07ec10d8c1c838b16c42c783e10c7615b40e2844119810b367408e911a2e0b346e742cb99aa061633a8d0481a7019401e8000806f338c2c783e11a0a081c2ea8421176a2ee433a866f1a36335468b80a11962070c01b820d19821f2c63f87c908a236bc3c98e6d19f2326417282cb00ae05840c28c8b1bd21e1c07b87330e6e1cec27286a90d9a1d2c06984a08f9317543e447cb9c8e17443e4c62b08b51f1e3158d1a8f1708dc2fbc67519a9165e290863d0f161cc20ccc3a9033111be237859703b23e1c2fb47b594e627545468a8912fe34946d688aa8f530e24369476b865a0c3a383c3890e4a1c9c6b886d70ab6059c0d042f1870a0bc2380c5310fdd09761c2825c834b149c0d246f98b1a3882378c53b1ac1124e2958566859f00ec249418d831a1f2a116c22d059d1aee2cd90b685630e3415846b1832a3ea2352c545206d0bc618b82f08d430e3c6c446339f023f5a2e7c5450b9d091e2df8246872b0c9c74e4223872a3dba000c001044518a61da8fe28a7f147c543436f89562222187c6a50aa90326345801c814f1f0c05380c885b30c5c1509058814f029c24d88ae814f029c1d48535039a072c00c8f951d46189c31582971f3620e215cc389076214ec40283cd01d63eba064ced31179029e0648ed30cfe002c0e781d10032029c14680c705722dd45b7829105b20e8c1c083c1061e126c40c880307d22212187c1cb188a07346238c4f107218a46d242d98396002c00c80c7188a2dc402c82d906a220d216cc8310fea209c417882d217a0e2429183ad05420c3c7f542b98016006406381cb100e00bc438884b0172311414881d51065029e05380c91da60ae416c805916ea14fc1b7888f100e00bc425887f203a21c418b8d0886df0734623849b189e186462b827710c90b6615c805901923b4c5ba82d90a7e0dbc42f87fd10b60eb4834453f8a7e229a1b7cb7116da202429383931e5a1dac36b86b309361c9c447836f10fd0b665ba884b0ff22114420849b1ace3d4a15cc1cf03960e9c300826e81933b4c33f800b039e074400c839d05b20a4c8238633053203245ba829b16de31041c086eb07a620d4419882b0572203a32dc1cd039631146238c4118a6315c13b820d105518ce34b839d0a6a18cc7ca42b989360ae2326c0af005d16663ff80b9107d15a61d485350d4114fe4228885100621842918d6c89770e3c6e4431387121f1a186c3d318e10b660ca867f06190ae644f80d50d610a161cb8521216a0ae47f6423d839a073c0e88b8f19862e4474441c1872e0f3439386d71e9635d429088490a721dfc77c884483030c7c1e5401d83020a1440483131186007411e81c10de2214a0e0c1c106720c8c3eb41c1839a072c16c83712002070416f41b3877e1c0200ec181050a15dc005801d0b0e06cc46183130cb620220e0c3ad0382055c4404313862a20241c483130c72230c2cc83af0de22194146885286270c541428809214e040c4618f8f200d08f60c082850aee002c00e85870367193409590a683030a142bf8587062606041a0852b0956048425d865d0a561aec3d441818aee161c326853f0a5606cc85381811d6e08f46f5431390120a1418988c30ad20eac1d88f19104115a62bb85870c9a0e2443683cc8627230c0e6828506260dc453f8f190ad220240e582df8a520e241e682df1fd91bae430881901aa1ed2353d0491ee5196e1cf82d887ef07440e58e2485bf18e4393886905bd0b660e881cb05b60fdc16c430f831e1c94393871d0dae094c841428590120c3c142431383a2072c7dd430f8b0e15fc32d88c3116a0c4c0e681d103960c5419c832d061e1fac3538874862714a40e781cb0de2214c18986d71aea3d2c79f8731016a17b4375887486270e240e681d10da21c9c79883cb10420eac753830f06261fac096902509d605ec3e1887500fe0cfc41c46f18a521f643e142858b0e15fc32d8809071207440e588c3116a22043788529075a19541f68953050a166439386390c7a1b5c43a900702060b841cf885304ae32c2378c32311011bae1cf826e8d7708f46df46a786e23eea338c5210c270e2c19686130e6117f629090810ba71d4c7924599a05e0f2a2c5c4eb0caa19da2b4c3b1075a205a2b0c53b09e21506290855482ff13ac0bf44a981720672202c5211fd90f2629a85d2877b15546d69082868f12a42b4430d87760e746ce42d58f3a1e84383872f1faa0d9c1e442b3993e25ac65e820b1955092e0e681cb1966330c10686291a1d08f62bb800b0896101211dc639057d07061d8882082ff14f4098882882231504251856081170e3c81a40598016004c00c8b8104960d1c02c8639011605fc08880c7189208ec3388c5282ff21d402c83471702002c0e58019019605fa0c6c1930cfe0ea46ce417f988a0ad4624408b80b218e41a3824b039a07440e5808b061a379c1df8c15208e1be45b488748117072c12581cd068e01641038b8105ca2e146228c4718922fec2cc82b50052076c37586f10dea1aec6fa808b189a316c7148c5108423cda02cc3470496) (q (ReplayFast.packedGroup 6 0x4c41583af1fda0a1485a863910ea040c1fb401380960a5c03581cb19660734661800b00260a3c125820d19f6343c30e84531c22344c67780b119c900f60e58cb3039a330c5e08bbd071614840058013074a36741d583cd112e1cac2f686c3007a02d441c828f0496082c02a809719f603c424d80d110f63c743754055839a330c0f9824b0c2a2182025c01d009e0e2c290806b0f860164039829d010e012c1d683cd112e0154393404b839632cc0e6800b002620bc41f81d5051e21ac025809680ab17b40e68cc30716002c0e5885300aa0bb41738c9b19ae38bc1478838810f01640e6800b0026072c00c8809018e317415c8b6b0b3202e4408828f075a07041e08f19012d01ce3e1805900d6072c00e804f19660734661800b003201cc40480c718ba16641d6828510ea026c18a82de80e70a443e1805900d6072c00e804f196607346618bc117762ef41c585210cfa01cc043809b062a027442c886b075e090465b82e71b8d027600581cf002607440e5801907421a0416d83ab20f1026e103835b19ae1cb411b82390e46307c68780290b6a16440ed86ab0eea0a9424e9014810f3a7c41e407385221f0c02c806b039600740278cb30a4201cc03ec5ff06b501ce18b82b5210e216a00ec06b009e19f400e87c3111e01cc425802f00b221c443f83ad062e0a847ae872700fa20cc14888631776412a03ec1cb20b901ce00e888f00d6013c3e18297051a218c1d7802f10e20e2c4198329078e1c9c6ba86d7039a002c00981cb19660a3c35080971b762022035c01d014e1a7200ec0a71136007429780c90c5636fa02ec52f0e7a18ac2144055977632cc5df82551a2501465b98b771069013e05388c2809b2de45bd8d9c80972e14770403d839e072c1d2826e806f148444b403599022e0c62e403196a63724511402b937e3f0452a402781ee015c34f4001804e338c1668d0d000210f46824001859a00ac013803108c200c460e802719c60b3468685a900623074000802b059a34340138ce3006a11f420784131a0a31fc0278e2d1cf6322c0b0816b1ad2326201ac02719c600c460e82cd1a1a33b402a8e33086a1cfa019c433037900c6000802719c60b34686858f006234443e38cf908d60fbc1668d0d0b6a16c40258cc0806300c404d8d148063009c67182f7196200041668d0d0b1e16c41f54001800234440188035183900c60198cc1040e0b346868bb51772086c10c8cd5006232c201ac02b059a3434013803680670b346868213041a307417b8cb0800300ac01382cd1a1a00046608213006500060158027059a34340008cb1043200ce01b8c1c800300f4103802719c60b34686858f176a00d46398d150b6217940698001183a010c62d820f08e21ccc39b86e11b8a1bcc3bd8e210bea09440e28032807b0b341658d0c806b081c1668d0d004e338c5da8bb9001e0014035806500e631fc60e8ced04363354733803504ce098c62d85cb00fa083a01ace6703ce07ac161856f0ae209ec0ff824f05ad00c62d282691cf207a4003800505920b0c101827b0af2093c16b81fc805700c460e802719c60b346868435006230741668d0d004e338c39f87810056081c10d82130432175c66a8cc1196200cc5da8bb91cca39b4138828304ca0b2468a8e050c0a1794688402b8dee1ae40188c1d004e338c1668d0d0b1e3414015866f0cea33b468b8cd51a36021c1ee80351cf613040b0816b191632641688e3b06a6330417281f6806b014c0288cc11c763262019c40919d900c601a82cd1a1a00cc660802719c6394c5708d1518b600c40268d110c42346a01acd05006633041668d0d00ba32c410b8cd5045a322c01e8ced0b66009c67180350e6637146918c990306113a02ec033044a330201ec0331982107c26285d11f5601940e6802719c60b34686858f04522b8472387931cca31fc17280df1a0a017464580350e7609fc04e803d19621b3c66a8daf1932015c3c3409d80ca073404e8021029602861548ef080bb00ec261802101fa136a019c05d19620b3468680a30422335405080328147017465880a319da08c484840a3804e338c1668d0d0b6a163c6e0405d859a34342da802719c6083402e87751bf1026e3068d1a80fb0f6468a405d9b62009c162404b9ca63452013c027059a3432013c027096e00ce68b866f1a09009e1668d0d1a0a01f466a804b059a343402e8ced00fa33540438d0500663074645802717662edc2c882190136330402987a30e1a1ae435b812d0d561bd40c381db03ee0ab4172835307ba346a04dc2cd1a1a00cc60e82190b220174676807d19aa021c6458d0502e211240138e3b044e32640c3897b1cca014422582810f661de2043c5b50b62330468a8073044e31ca03ec2cd030a343202ecc8b1a0a00cc60e82cd1a1a112402a805d19aa086c18582e880bb0b346868c8b1a0a00cc60e805d009732c402589cf05a5017618a80550b66101c0b88449004e2ecc5db85910432021c35c86b71a361aac6e283dd03b6102c69182ad03da1c34660822706060d42019cd05059a3434645803f088232c42c8809b089a33b42d9867519aa346c11b845107ba1cfc3a087450d921aac17186fb006632640c18e3506ae3304172820d1be900ce01981c301ee01740b384c9027a01f417280a306a20ab40ee810704a202dc0cd80c718b5) (ReplayFast.packedGroup 6 0x1f603e880a8227106c482407d822601f410d83d111890b0e2998155014e026c136421b89e21fb2089c07d07c20f94290821b0a663a7c27887d502261cc46f983cf0f3a02d41d287490fa20b0c3ee41139d3e148433e83e707ca1f5427684e50e621f6c3f0879502261f340c8907a843701f4775889d03560e0c08d85210cfa0f9c1f282f7032214ec1d8821b0e4204b4392909703110bde0d5837105da3c6441142ed89ca22da0e7c533039d044e2a384ab022604941748f27014e008420b821085d3151c2558533032606ec6bc87f7014e0dec71542d18a6635da147c7b90aa9090e05a90b080fb08ac03e88be847b14d46bb41cb824e1c0203ec2d1047a202c03e88c50486202c1f383e5051e072c41181910a762ea465741cb8a8e0df41dd8da71dfa072c0de428f913a202c174853505da0ce414742ed9dfe1fb417b87c485d3090c40582e905be13fc280853b10ee0bb441142f79162126c10542ed870a3bf479081bf0206220c433909b1cfa0a84393870f20960b6442a86391e050ba61968876848708f445b407d916e0b3412188230a8e01f40e1889c80fb01f474f887680fb1484196807c85b70f9c1f281910a7632ba121c53b05d108f6405824307a20b6c08d8eeb047a1f1429c82ed07c20f9417b8887093615443ac876310861d1c1d28ef708e50bde29c83e707c6150416f87610ec61d346ba84cf0cce420211eceeb02360b6c176822b0f7622a411588910a660bdc11e85f31b76213211ec3e107ca08f434442f7845602d405e81af074a213216dc7c1115a046c11588bb0a3e14e424d83e107ca0b6c2a987630e8e11cc05e8851074a069a16dc22b1176147c29c849b07c20f9405a82da85db08ac290852511510ba60c883e507ce148433e8cae85cf0eec07e423587ce0f8c11a42d3878203240dc42438fda090c09882d30fe604cc40083bf1f850b7e1f383e50aaa0b7c3b0836306c21c82169c24302620b3429c82e7104604cc09688c511060b4c69042e787ce0f9433e8521174a32ba169c3a905a6031a171c5210ba61cc216fc3e707ca0c3c1b4836b195d0b6e2aa87df08e50b4e03683e319d10b0e2f9847684870b34405824307c60f9c29c84d10ea21d942aa852105a60b0c40f82c511290b0e1f183e70a7213443a887650aaa147c40d889d07520b0a169c2cd0a720f8c1f384d11ef21d52121c3e307ce14e426887550dd206440da836b04860b4628f88b0859b08ac45f42cb813637ca0bcc103024a044c0bc812d020d0b261d4800b877e002a162c39b05870eec00541c387360eec0e142c1877601ac52942b58d36384a154c3e107ca02ec2938472851f36143f6428587c20f9422a42838a5a1a642b2424387ce0f8c121426384c622da140c6950d1508d609c8f7b046a134213fc4890a3508ae2958ec0832f3c6c0a384ab045500361d2819701860f3c062800c84f718f419685250b850266033809884e3042c0a1426f828e1a92136c3ff0edd09a61f083e3081e119c1088d4707fe029a132c35d0729098e44182558cbe0152125c40f120a145468184b10966184423f811f0802034a123c40f0b81090e0ee874f09a108f63ce822d8e9211da112c3e107ca3d4c2938594843706441f383e50a0a1ba40da4219824e429a10bc467004108462a38eb6841f31dc39c8000841713c450f4209895e041a101c559082a17c20ffce6b0c9209b20f5cb3f169d07a66d684ba83bb0f941f386fe80970c8c193831d131d00f601e804a829b150c0a681bc83b70ea47b441d1929a2c0a0d6c0210256030c0d641cf874a37520e6c05f0ee235ba005c00b1171072e005880c838b002c40e400d801600320e1c00b116507060058246830b002c320411d801604720a6c00b0299050e00581428307002c1214171801617ea0b3c00b0bc504f600585ce823f002c2df4107801616ba07ec00b0b55038600586b081a7002c18040c980160382063c00b0b1102c60058584814f002c2c040a38016047a04ec00b0ae9026e0058562810f002c2ae4073801614da010c00b004101ae28381bc80b3035462040558caa0002028c6270c3a3b5a027c1d5058101360968b60809711b4625403d893e11b428c401d86723d7200cc53b15f1004e31e8fec801700640098299003a0f6c1ea800b032636742868f948017004c14c800b0032031c00e83d507b60f7414d87c3047a00f40ca8d9d07e62e5c5b9820916d500f63e18013053201640058019018e007431586170c4e0f7414d82930b0615fc2bb85870c6a012c32d9095064a166200ec01305320a4c3e185830afe15dc0e6800b0b0e006401e86350096016402680c7003a013c2cc8f8d1075013e5b7805107a620d200ec059039a204440987f1003a205a026c7c300260a6402c803d0b0e15dc2c182930afe18d402581cd07360134345804f01aa400c40b404f90b60154431404d839a072c6378c6d009a0824186404b853620e201ec013053620e43e18013053201641dd819505360a4c0e6800b003200f406380510b3220ec0f98b911b3a0f5c7f3403d877606540e6800b07361df46ce851307e62e440de820b1c5e2d7200ec0b903e6311a009c013003a01ac3e1803d1062092c67d849b110900f6009804f0f860a4414b885f10823bcc4424013809e0074290806b0f86072c1c58cb300960a5c146803d1012))))) (q (q (q (ReplayFast.packedGroup 6 0x18bc17043d796023bd459e43d58ab2105407a42fd893a2ca2059c50b01650a2601d83c884c30e1482241498eda1cbc7b5414182920502122c1af035b030c1ea404d87ae0f7c6dd8e9f0a76013428f89a916160ce41c284f119962be41ac828915cd01361d8854b1fa214ec1d28193009a09842aa815b01aa1db4096872f095614cc6eb8f61079e06b47b5899515a20ce485682450a8a106c6658af705fa1382026c3b10a7613b427889a3132a103c1c2832d0a8a013475b43e182921364033818687bf152c7e883d70a76064c599849b0a3e155c3b08d71113e2b746dd899f1a6613c458c8d8b16020ccc665828906b10f66290851f16a50f5e6dd83d914a225e41eb8a5a8193151c1e08d79037a053c06443dd864a3ac20a0c14100410f6e6fb81490a290f661ec83a501c6031a1eccf6105d10e8678c8377028e043c0b8424b894a092a135c2cd12b60f4c03e820f074209ac73f43d3859a1a5c03e43a1943a02ec5a6420f859a3bac1d0807d0a6a064c166839d0cfe256c6d58efd05261a5c330866b03b63bb470c80ab0c8e0f4c1dc8fcf07be380c30e82fd05ae0acc1078a2701aa29aa1e9c07d0a6a0b34330869707423bb40ed829312b6187432f820f07a629720b1c16319190e8603e8535059a19fc1dd8a531e460d8e2a48e6f01c10b3603e8ed305990d8619581051f8d06361e0818c84d709ac62e42cd859a2d5a169c4b71df90b361ec8b3712b60b4c1ed83a106c60b3450e8ac107d235ac1b08a5c859b2d3450e82cd20d22b021edc3d100f90b4e03e895b07b60b4c4ad43db969a147c24d826314ba383c06a828d15d50f6659b83d912b50b4e14682d287b326bc5a683d78936082a1eac0c500410d867db836087a7035457542639dfa045c1318da68743148c28f8a1285a72d341668f7d14390ade03f832f02f504fe1c582b71e6100ce1e08245074a050c01982d30192060c2888d78806704fc085803286d30e3c0d14285913e35c43b0853b07f101f65ac8369050a01f434d829903360e564ad80cd05db0d8c62e407d850a0bb44ad8b3706d20e8403e839487433a9c1b083959efa2d321b4c285143a0aa62978ec0850b2d5c1b4838b12b61484154901700fa0a1216fc32d06b50aa60df836905520bb2142c2850efd0aa64ad82a905be1c9c36b8dbb143a3d4c5a64143874a418a080c0c30a12050c0c1810086fb14842ab87531da90dee24e8f1086d73f2470e8f1486d32cdc4ad836906d600bc5a58a1b1fbe2c321b5c95b053203341b1836b050a313a1b5c62b18b90da677582ec86c70d8c05e80bb13bd0d8e55b80b91425057e29d86b5113d03e60af863301f206a21b0c3ad164501f61d88a5c801b14bc006402780fa009a052c07d01490c3603e85ee800701f4001430b80fa1a7a176c22b03f900f601e849e8447090411142db8102413a15cc2eb0196376c6fe41fd92b607f415c82db166a2d5414682ec860714a469342db85722d540fe895b05b62ba2176cabf0ebe2d2a16dcb35005e2c341d7827b16950ae64d782b905b6082a16fccb715d50b6e142895a859b0ebc57542b983fa2cda13ec2a11d6109a64ba800083fb07f41348b55058a26ac4ad8a1b0a5200bc13e8b0c84d32d640fe895b135e0b1450e84f104d21564142c49b169909a63b186d71ee60a6456041fd96ae2d644ad81fd04d20a1414682a995821d7c5a6428583fa2cda134c95b202e2d641348a5c80330e2c00c4269966e0e2c134428385720fa2134caeb15f22cda0fecb570526256c4d78a5d16b22bac44f8d710ec215820a6cee703fa01bc4a541238a5e3a2c1e7804101530efc0a680a919a501ae0918d851dc2046428480c3030601ac1bb81010285098e0618270848f14d433042358a860a0a105c339041508b61dd854903b635e2112c339061d086e39287610f2a0f2c2a086732101077625f84ad0b3901f645882350a6219fc0ee8195059a08b41858ddd00fa153424b8269114101f603e821b113a08943e2422d846a086c44e81dd00fa0b34291822d1cd621dc7b3832d0fda0b7c27284ed116e22842558246846b231411a88b083bb0774411421b91620a1410d81dd10463db445b830b032a01f41668523031e0f9c1f183e50cfe13941318caf1abe3c745cf850f0a0e1212142c8c5046b1f1403e82cd0a46126c142421b84360b3403e87c51162126c2ac87df0551086e10d82cc83bb08d4166853b00fa148c0c783e707ca231433e83970a0a1c7c0ee86df0f3e1d8c0d185571df222c211ac07d059a148c16d8235019e14c403e8877116208b47768691113a0e9c196830310a908d618683b1046a0bb429882cd0a7613c427687ed11422d9c43b832d16c21514096840f1d6d0c3634b889c85db14c4166807d071e13c43f68b6710ed08d603e82cd0a4608d417682db97520b6a176c2cd09e213943f04235859a14ec03e852305da08d4446838907620c341e589530e4a1cb46b88723036e155c07587b6861b0c8c196887d1ebe21ba11ac2ed059a14ec272823500fa148c16d836b06c63c943b6872f113a220c8078f5f10ed0bb616687c505da0b3429d807d0a460b6c789836b10aa3ccc06a828b10cd0c2e1668539116d08b603e82cd0a460f841f285ed0c0221540608f2d045a1b6a181c52701820ec44a94301875e3df203ec22b00fa22fa17bcd9105b1) (q (ReplayFast.packedGroup 6 0x2482026c2990099062e25580af0316092c252840f0c22085a14fc4f111ad09be1dc879a842f15ac79a42118d06378a0b1c163193908160a5836e83cb19fc2988ddc83c712ac2dc41d78ae6342a0d9cdd7035905c62a2890509b6106432b81c082a3103c71f40a182a20282094c0ad091503ce290851f134d031e0798f548163012c1a98c7080eb0a8408285e880d3112421e8c28809b013403a8946809b01d4122804d00d206cc067807519f6129459684ed0ab21d8c36b8a09167a347c7a540858a622d9a03ac28d00d201d40908f47010a12ac0d98d07177a04a41cf854507c202c41e1813f081e129406386091b4218bc14f84bd1afa38fa09fc4ed12a102c67908170810b06cc03480011a0e04fc32586651a3101d609480690a963f440d98d0711a2075c2108bbd0956103c4448cef040a330c6b7873f0e8a1aac35e808500ea196432b830907be02c40f2407586ae335c83680750bd5075e09481b31a0e211c46841b39f4601a2042c2ad04a2081c0ef8cb30d76075c0428ce50b22307c22c8d0e8317103c05784a51c82092a0aac341036504a61468128827f151425584d7083218dc0e04129809a04a4034909f07dd04a6034804d037e3c842a5909f0d3a151c2558d0702e204fc252840f1112382c0a781550252192c321862f023e04f41af83ff01a504a6252839f1a3219bc68785dd0bc219741ab82a702523f3410b848a82e312ac1cf8121021a051c78c8e0902e208441bb81e30b9a0b8209fc54b0d3a0c7c68340c389e226a2045c4ed141d02262908523140d01a604589470a960224026808b01861294255888900d21a742a2840f09ae0a34677864f08420814661813f05ca052c18387350eb6335a09fc3f705e202542f0845e818712942558889081e17040ab83f900da0d4c025818b0496030c00383ff08ba116c66290270c3611b2045c089094a12ac444854b011601a434e813f19f6091624d8b3280d3180429883a70d26191431f8068827f022c026828d07dd022e04484ab0a8a103c26b8889094a108414685c102ae08141fc806d06a6012c65a824b0936331c6b7802307fe1cfc1fa8cc4811302244a3804d011209bc1f24089809a0fac8508329011204fc3008531074e1a4c81c86450c7e15540e0876d0e5e100412286591fb2022a200d0a1207215543b6872f075a3dac1f688e087d702241f585310cda39a43158601074e14c434986450c7e047c09e806917461a921f5c32907cf152c7fb4329865218041d385310d26191431f81c10832151475b866d011218ac034c1c10832047c2a2813d051a01a46fb4329809a022409f826f809a0a3418f4089809a022419483e70c0214c41d3840104dd0f9e255854b0d3a242c1fc8e090c9e0f9c1f2c2fd0ab21d8c36b83f286530224146804d063e101a044c28d095601342a580890652100434e890b07ca0fe41f3864f1c110f9624a85590eda1cbc2a2854b0d3a0fe40a38eb708fa3d541f5909b1ed50ca604483290c0214c41d3826f8d26191431f81c1023e1064246826f1e42062a137c19504dd0ca604484ab009a152c34e890b07f23824194864f07cd02261f28089080314c4315866c81130f941468545009a152c34e83f9028e3adc23e8f5521360c7c276894f1b1a02244738d9f12590c7e276831e87cb065424484ab0a8a100446881471d6e106420d83e50a8a100446881471d6e106c20c84ab1c12152c34e8409080223442558e09051a193c14b82f088030ca43008531074e1a4c322863f038210641088157028e0d4c200432989561514026854b0d3a0fe40a38e091d6e106420d832908133d5432b80dd090e070405880a30c5a168c2cf432989563824327828d052e0ca2203c4ed127d07ae24d81ea880339840258cc887f33c841fbc3530096335a1f9cb33160212ec504413fa072242c47f895911de24d44b08951092e155c3b1876d0e5e04fa1f7c3ef0506296c1808a3a811723fc1d8808a87df27b45118019138d0fae1f789f685e324d4494893d05e2243a194d09b07d60fbc1f98b5f06020ca453743f395ce2c841788a8687df2c2c1808ad087d727b44fb89d513fa0bc60f982f08117235c477808b1269092e252840f0a8a092c05383e981ba377a1f2c5310a3614c42328467010e028c25e43db875e3daa18fcb2d15c62d041808a10848b24dc49588f704670ec47b5418b86a6012c665406d80960d4c664404b809601b2063c4a5081e0f6a025c04b018d05660ac8151004105062f080952075031e19c832d131901b6025899706662bc2026c04d128e01b47b08959074a3c0c06384f10356235a063c1cb126a0cb41c2851f018e40e447f83b1061d031e0e58935065a18e425585350cfe064c2a3851b08ca119c04380a708323c2c27089290c9e0ebc33b878f1ed5030e27888d280eb0c7c466406d80da3d8412283e91d7501b603683a50a663d841228ebb0236179c2d381af0186050403a8ded0c623bec77881ac80eb3d841d28533023606bc06181410bce04340638643038a105c77d80750466062a122c5330a961a740268901074a341c74f83cf020613c446588cf0cc62352063c3a502320434122406d87ca01b41d280c685a31dbc6f682d087d33b0c2f343e7928e2584412893487cb0e941f28069018d0f96255890487c7196432b8dd287bf0a8c32c86ec85c3) (ReplayFast.packedGroup 6 0xc22036c1cb003a05b4474806d0672082c24a80e5037e182c4e08f090a7603445bf416d803a072c036816d037e296a0e5c2f1009a00740368941155628042918f0f0dae1d8c0df83d7149505b61c485230a760ec40b68555061e072c0ad43d78a761eb2184cb3314b60ec41f042c7837e01b200ec06d037e0072027c333071a013a00ec2c7003a25e2163c01d05e201344cf88d7130e0a7e1c38a64849f1d7c4da417389360df200ec24f003a0bc447f849b0416294200ec01d032601341bc82f1003a013428f8e9f0eda1cbc3b18d7502e60f5a00ec01d049f093c29d903909360b1a127c51f0aaa155c24d829e803b01343b186d7049e1db439787630dae1d846b8804d07de0ec42ad8309003a278a1f7c2f10ec61b5c02682ae87870fd462e42f1852601b2163c3ff0ab105ce1d884c70a760fbc550416d871205cc1e18f310daa05b442b41739ac60e241e181731e610abe1788a0884b7349c7968aa084a3118c0c241c393c61bc4477418b9e963cb456340c39e5a03043c6401b89de006c16d40b1892e126c48b406d81622b9c05889a900da02c40c5822d07361484128895909f613e427a851d009a2af40e18b530186403412083b71f921a4458586e30dca35c42f68333071a412c381807b0ec2097c12d82af0ab203bc0be422d8a4628620c5c0b1031626a20e1ca5b045a2d4a0c5c18b00da02c42a28959018641d40e18a5a831701b4058804d019a062c4ac8abd143209442af418b809a03344ac8abd1432030c78780b91e26409436b853b16161d8c52d855902a6062c63342518d2e2d4a058c2c7093624a41fc8251058e126c24a80b100da15144b0841302a6132c3ca88ef1ae210040e188fe880314ec1db81b7036a03440968e5087f30b1c24d83f88443147c11043f9809a246a163c2c7009a02c41fc87a708010b1e026806d0a8a102420388c9094a070c16344098a3e102414f815f07fd102602680b10a3e15643b18d75082a057c20444158ab21d8c6ba804d0162104e4b08ed51235102e05e89b88813298c76a8a34880f33c43158d0688032bbc76a8a9887ff13c44bc43f989e2262a083ca630e62290a050c1570142041a058c0b1119201b41fbc6971a0d0b1e1fa80cd189d08f633f818508ce14c40c982110832106c043823c829f27f47968aa68163103c036839d0d2e12940a785310d221a3c14d861d01623fc422f42ab86661e120a7c06d009a053a127ca351e5a271a0a7c4ab1c160dbc298839d0cfe06541dd814f02ae07941088467049e029c1c083ff04da0aac16384b887eb2d9447780c1123509b6298826c87c32d4c52d853b07c9072e0b2857c80db01b42a5869d0396030c68343298c0e0ca2138c11704e107fe1d181fe8787148c38341b3874a06ca03ac38f00e907362de81cc84d7013413543a780c204ea16ac38705a90b861d88b60827b0c9c2c54129874e180434940b18c7e191409e406d8162072c0368b41093a3e12036c3c3039601b417083f5081e1514058849507c214d41d4804d03b6369c0948f9487c3296c29d83e114310b861d783b1146d01b61708f2100da033a1fac1cb13510f7e2aa82259ef21db20e5c3c303960c1c1fa851f0162126c0269039044a0e1c48d4307875e0ec451d41cb8162126c1e181cb009a0f7c1838960839702c424d849712a20fd4058849b0786072c1efc3af1251072e1e18339009a147c058849b1252246c1ad838704822c54392822511de13fc280871d039624d415083df12790fd6058849b11ad0f9629083e487df0e1c11243eb87160e2450b43e587160896278822487c30e2429180c304490ca6304832887870f0c59943df82ae0dba1e1c0b10936251a063c96f1e5a261a058c3c30162031a1edc5230a3e27a21e1c0b115b908f604d823c86130e246b181651e6102c6184820b0162147c59943798a6a0ea46d38f9506bf02b40f24329810e18340cc413d823e04f2058c0b102be251a058c0b114a10c264cf83af016225e419485230a3e03cc4b381cb13220c247b543298162267c4bc87fb136a267c058897906be0ca44ca435f8a760d5e2ab876d0e5e0f6a194c53b0aae0c7e3b6872f0512427c4c343098a761c943968d710e4606d42ac812d09da0dbc4d042a7875e0a9a001c6cb00050c1e153891a84430df476a85f309fa11d210bc277197102c60588307018f082c4c540b1809a0c1c1108289042e1cac39686c30e46156414f80c701610c1e79080b1128d0bc67968ab0818f02f406342e187f23c8403642a78be600da144c3af1f4909361c3879684973c8c17440b1809a01b4125824d0161092e036804d0496093606783f68497088410b875f041626d2110c20b130d085e10589a8816735e41bc80b30fed07be234824c81632cf456e8ab11de62cca04cc0b10131010e0f7804700860f22058c039051101b62a5862112ae013414e82070c4e18ac30b862100960d4c10b80b1019a01b46668ccf19a231242c6846f0496088465040b1809a02c42a581db0d39092e6668cc919a2404c65a421786a6012c026829d040e189c31586170c42085c066806d199a333c6688c490b6211bc6528ca11ba2331210bc0b1090212240c2c19320a502c630b862b091a10642a2848f08ca3914310854b0162061434e40b18c2e18ac2468db51e12012c1a980b1196a3324668827720e2))) (q (ReplayFast.packedGroup 6 0x78632f800115ae195457541df9e5a260a0c5cac10caa2a9a09ecb4d0caa2c82025c01b136900de00d89a8806300c45688037006224a201bc031009600dc13581451dfe0f6c79287630dae27b47a98ae6806f00dc77f898b006e3bfc00d4037806e27b415f849b15cd00de01b801b12c9012e018804b04d604f44f6806b028b006c4c5413d89ca0e7c7ac87630eda1cbc72f83ed15de29bc56b81df0315012e02589ed0f3201b4577898b00fa148409e404b8a4600dc54c8aef1ad61f647e083ab21360cdc31c814514de078410440378a462a643ec8339131500c601b8031126900de0188037078a0ac40fe826b04c6006c4c8849b20220b2402541fd806e00c415883a9035600c41d783c500da0b3429c801b130207f44c842b1875e0aec135853909ca0ac44fb4037806200dc13582f5074a06ac178876d0e5e32dc1ad833913250bd629c83af09ca0ac400f89f4806f00c41d78b13006e2c2c2f98aa085e314e42728f250a82147c58442dd8036265215dc2bb13ed0b2e1e284e5059900c601880cfa146033a163c49b143107f61c3851f060900c674f803112c20ebc0fe826b0a720e2c85082ca83fb25841c583af079a1c9c6ba841312b100c60fe8799006209ac16383af0a4214e41c582ca858f14e41d784e50562288a15cc6d7057107f674f83af058e152c03681fd0a72288c1f2896e858f0b1c13585390712148c1d782cb89ca1b4a163c3890a46152c1d783cd1ada1cb4391806d03fa41bc7ac42bf8a462a646b587a51fc2426a15dc523060235b454e42b994462b1c78a896080630ebc4f088a30e4e1b5c38180310572278c7be8abc85733c541118a188563148c3d4429585420ecc825871484cb0994034c29500d2041a14ac43708861114616426984720d62132cc3d1871093e519824f147d0976002812a84070a8410142538c0619140cc40c38726030a112c3ad070e0f1c393818f020a0a84112424f83aa28a2126c65f04d22c9a112c70f0dae06840ce82bb057e13e412b8253056105fe19c817e843309041448f3b1fd1080e1958d93098d010e1d485351db6010a0e4c0a3030d071e0ea8a748007000c08440db838e072438e40c9895614ac2a1875715e6036c064809b0b260b2a093c9b31206080c146812682673a7c4b741279352267c4d9820313163af44da8525075e04cc29783a500260f3c0938994840726cc4d4899f130e3b4c12788d682f703041888f2c82f30ebc18b82a1085e0932099c99f12de0c0446b41079a9e356c21f8c3a814b03dc05240fb8c720862010cf6101363afc01040ab8caa165a00dc01b01f605ec2908b5300da2d3427384f709ea08940558b33020e2c84099865509a61d54397871b0405041e00d80fb02f614845a9822501562ccc19c806d169a139c74f83bf1616041c394872d00f61abc3918ea5092a054c2a4800b02f20f242b486390c8a18fc33d811f0baa0ae2112c01b01f605ec2908b5300da2d3427384f714b604c41168225164108b61da86550d4508965a681ff161609741fb8b3282f701b400d8b4d044a1db4397817b1eae2cca0bdc17b01f6006c0368b4d09ce02ac4ac8a5b20ea0a4c57340ab8d2e091c055417b81f6006c0368b4d16a60b8c74f8b0a81f7006c116806d003603ec09e8b4c81f7006c116801b01f6099414a82651666286411287650d5e01ec3b18d750dae1d8438984e716a6401c6c081030c720b7459081330caa0c9c0bd82f50cf2084c14d8a86852b40345994265844a1d8c36b8a191a4e2c2a07dc06d00362d32055c3a90a6a064c33f83bb0efa03ec1a481db1f2a369c1aa894b01560bea12fc1d51889089629c88c084070eb41328c3e83170a8c0c541ff8546049c7bf8f71067e07fa0c5cd750dae3e7200dc01b031601b41e282cd093608947a741cb870e0e14550418b80da006c28f895b027b14e427383de820f0cac1ad401b820e251c28f806d059a139c78f849b0aa604f40c5801b156202f43b386c30a9603d403b864d019d006e083813d15622c041c689470936147c03682cd09ce3c7c2a987670d8639dc53e818b06660a4424d851f09ce154c3b386c3156239dc05e87630dae0abc3b286af0e06226456e82410036097c2f681990c7219dc33d86530ca20c3209ec18b00da041c1668947213e180428f84e71e3e126c2a987650d5e1d8c36b83f3033218e409e8b19051a002c0e5418b80da041c0c582cc833f0884549418b89ce0f9a0bec9151e5a2392005c3a50015041e0838e9f0315041e0c5806d041e067c163851f09ce14e424d85530ec635d43b2807b020e0a6c0be419f8406062c28f8e9f126a246c036820f09ce14e42aa82e30ec6258438185350d2e369c776829b016a17b40cf890e84b719fc29a8f2306c63bf2101c06d0316083c101851f1d3e091c27385390aaa1d8c6ba876500f6041c14a817d94e60b8c547410780fe0cec0be817b0262041a101c06d0316080c107425584aa24f2101c24712c20b8c74f8934831701b4178829907ea126c12d818b143a139c101829b13a9062e2d0900d0315096e24d854b04b62874273820305361ed212dc51f0b42096a178c06d11de256c45587630dae3cb414c891a858f139c1fb417d82fa05ec081812d0581082e12a8a468397294456e8b3702db0edc53b406d803a26a416382f1009a01b40c9801d06f2) (q (ReplayFast.packedGroup 6 0x9c81041c3855a006c0908399069607ec15190a10a7615543b18d7502c2070c85088dd12261eac1da819e818f428429d85550ec61b5c063426f91fa236447981ff899623ea044ce9f0111070e34386391f6502260df817d052602240ff853b038609bc0b98f13140109be29d85550ec61b5c4ee900b155507fe51789bd1e1a3c4a0e1ca071e262aba0bece9f038605f40ff82cb076227841e684ed0e4a1c9c6b88d750ab604b413788ed11ba3b54474426f8dae428484c836f129107fe0ff817d838627840be83b1079a1c946b8855b025a139403e890b13c229941418d4b093a0dbc50541c393c2070c8508dff03ff06fc47f41c393c205f44858dfe82fb0f140df854b019a021434e8c5c829f070c3b14085881642345184035803605f40428e9f02fa006c0a7834b062a07fc29d8121030e04b4137803503c307844a040358112006c0908187025a152c34e80cd183e00d462e80d101de32b2137c9e105c107fe00d814f069606fc0ff8a4f145e26f410dc4cb149507fe0df814f062a05141ad872703871b5c137417d819e006c0a7834b059a152c34e84e51a0d05960228ec2829f35fc00d40f3855e2cca063c17d128101ae347861f0d25006e156816f051a01ac00d84e500da26ba035c06d0386405c00d82ad018e01ac07985550ec635d40b282791d3e006c10d406b818e07fc03540c783863a7c0a7406b80da070c80b801b00d615543b186d7018e26a210dc21b136a267c3f4896f0762067a13cc0f3067a0a8c1cc853b0aaa1d8c6ba89b5130e1a1c75986391bc225ba137c9c711fe3c3c51a41df93f208b4551416592e625dc76a8970829f006c035806d202e155400d87610ec635c436b826f02ca26a47bd814e82cb01b40b281df12d109be4b989631e5a25c2035c5230a3e259a025c01b130e006c4d4837d009500fe035803e80cb019404b422d8726148c0d042099e96420c48c41c3855a06fc0b7c01b02de00740528031041209bc4bc822d0ec2070a137c33d077240b2116cd711cb2235a10dc5210a4625b2104c01b003a02940188e9f12f225bc29184e5076e056c09c899a84033dec09c8d710ec23a9479284f70a9e08b20e1c0f31e49062e1cc826e82df029400e801b041200c44bc816f136a13940c5851f1351062e29c831f0aa905be27287e282c71cd413c40cb8a463c9200ec0cb05320074065816300fa3bfc34b839482c7032c00e900d02de059400d8163130505be00e8e9f1439058e26589ac803b032c0b78031014a058c806801d009a147c0b4891b009a147c0b481c3099625820b1d00d009a058c00eceeb003905be03680a502de032c0268eeb1432256429d8fc90dc61b5c78a8abc8197032c1664165803626920b1ca63146a132c4e340cb80da032c0b2808504d6152c066869d0785032e0b1818b02ca032c135890b07d602941db853b040235c42ad812d06de2d042768dfe84031c94144821b1575062e036808520fe058c0528165031605a40f041fd89da27fa0f0c04d11ca251426589148317062c500419f872e14ec799815b0aaa36b401c418b8a7601344a0836b155505a624d815e82c700c4052816302d205bc13582a7146905be0188a5a82d3032c53141658f3201b20b1c031149602940658a4f009a41cc47c41458a42148c4e2414182c2006a065c08500d902d606580ad03090296568802d814a0a640188145005a029451d853b0a423bac05a891113ae0e5c54a849b0d8a372205ac0b50996248c090834b1f8218e47d684bf0536396a05aceeb147614ec46f817313d102be272807c814b00c40168a3b014a02bc27281450a760e2c1d8821b1ae2156c090812d04d63ec40c440af805a0e2c29d83b1043635c42ad81b70a42064433e814502c215543b186d706fe00e43cc89ec814b00b405284e515b202bc4f284cb04d62a4a057cf7f123e09ac05a849b033d029642e8031028a00b451d853b0a4205842aa87630dae35d43cc89e5072e360431c80a5073e3abc56983b502b600e479940a59526132c56c403980ae02940d0402d828a2bbc0428f5f03c1000e0168002806300e401880af15ba3db4099d02303c102be01c814480ab15ec762403982660134057803904d6408c32f805515ed04ce0998039126904ce099803902ca058c34b80cd028227da0b1c165015e04cc7b6803900fa058c0b4849b161505a629c8f11154105960998eeb015d058e4ec89f51de627c20a0cc5d017602e454e4133807200c458040af80720b72035c16302de05a4642403f980e30940b28c02807304cc018803900d602bc14d83bb1dd23db41e9834b121e3d340a6893d0cbe00fa057c3bb1dd23db41e983bb06963db414d82991e9a197c000853909ca3c4c0c5406b928e02bc01c826b0a463c943b087630dae0a5c53e814100d62c620a0c6550e26066c1ee835d1a3e068a057c03915623c5436b87630db61b0c05c85231e4a0b340a3829d015e03d403b8f2a815f125424e8141165901ae1df8f1d0682080201cc03903f900fe19281f30c4900e603583bb1dd23db41a586210c4e0a6c3158f4d0cbe0b9c0578091007e00e401e88e901ca34c2035c3bb1dd23614770806b0a0e40a43c180ae83fb1e64504413383fa04ca104c01b133d04ce00d813283fb00c400d806d0a46235c4d4899f135e126c29c85570ec61b5c805900d0095) (ReplayFast.packedGroup 6 0x2f41d480430a662c0456e829114fa075402280b0819f00b401c806b017e021405e849b04420f4452740bf8072251a035c085000600b401c83d100d502c619881d5057901ae83f8a4b15f62cc429d828e808b329c31c806a8073042405f853b0072147c07b80cf059a036c0228557093602c4102891281b70e1406d40cf870a147c06740f7807203da084c0391579036e28f83b10a760c5c13082e10e4a1cb40968d710e4606dc2ab80d1092a394405840bf81b600e608a853b017e147c01c829f000604d41c3823307621c946b8855b025a0dbc0844135853e24d208ac003005a021401c80bf1486147c08a80bd09360b7c393872d0e8e1c8c2ab84fd08e60fc475d40bf807202140168003017e296c29d83b10bce3aec31c8ded080a0e1c584832d1b7a0b82090c2f72089036629c8134819f13941d880ce807300b480b80d9059a000c016808500720ec445287251ae206dc068872d0e46138c1c38a6515f22c2c0908ae7168213947928ea516a6125407680430c160a442dd848d0a7e0d340ea83fd099a308a01cca5b1486147c24d803881b3000c166811501b2256428f8f24826b13943b541218ce22c2a079c331043d03663b6872f07623dac49a40bf87a202160428121005a294429180f30a761b5c3b18557048a251a048c3b715b9021605f80910a76021406883b1036e35c4392903e817f00b451a802d0122000c09a88fe81230214068800301b214ec1d881b71ae21c944528f6b13b102160168003010a04842918091145e24545558a9b0a76025624d80be812300b40428121019a000c528853b128e02e47888c4105fa126c8498afb012a024453c81e704bd04de636849101da3022090ca09010b02140908283005a000c09a8a34807300e42ab41358506148c3ec832d1485048648d8115010a0ec48348958822b00b447f4085805a23bc066808513c60e1c5328a18810b2704042849b021f31743158c4e821304fc3b540f780062a82070c9bb145a28f42658a4081bf13b44f740db805a28d206cc02d138d035e291851f1431033e29d876a808b0ec40a4402d805a01147758f6d019a256c1e982ec808b00b416684ab028e044c0018f1b01ba028c790818703120e840478350805b00b41e883d91e0a06ac1b9810f06ea0e0c1b8811b0a663bac00181bf204603840188045019e12540a9834d03ba0baa067c5390112426c3bf40898a7229a459e402d805a022405bc91b09362af2044c0b70a721ddc2a480b7031e000c4ac8935019e0eec81181bf037a24f40968088819f251c7968b150dae24a43938fb704c224f205bc02d058e23ba016c02d016e14e4063c5230006246c55e8aa1017f07a42ab40b78a7200b4788852310e62562016c0b7019a000c50c802d07ea14c434b8c650c463bb205bc003016e27da016c9f7144600b481189fc816f429450440ab85c62582044c92912360ecc1508539063a139432a829505e6140c38c40578782065433f8efd0a6a059c1d4810b1f2a09241c08e830ad100e61968906805b139401640358caa27f2016c31d0155002624e849711f5000e01682ad001200740188035000605140444035855a0024018800300363d7c00e84c50415000e1568009003a1394001402d8f32006a001c01b0f32000c29185210072288a001c01b0f320ab4004801d0a7215543b6872f0ec61b5c01683b702b604dc3b08f3301b2035c02b80390036058405b82891412045401a8ee52106224c00140b7876e0ab400d816113c6045401a81a10346213c0014057855a002400e84e5055a006c77580390012007401680570a42428472c82b90dc5015e1568009003a00b41db815b025a006c1cc8eeb007213140b080571d5e0bfc64785ac80af0edc0ad813920ea24ec06387b1033d00e61568009003a015c272803880af0ab400d8799201a39ac2f68f5f0c920e8c004802d076e0644090801d098a13e42918057016e0904144838704321c9438e81d31fc902de10089da80730ab400d8799201a3d7c004802d076e007429c84c502c23ccc2aa815b01ae1d843b1876d027235c436b872f016e0a244fc81df210602fc01c40b780361e647af80b713b5031e1db815b20ea04e447140b7855a002400e802d076e148c0ad8139154d00ae272802a815f3bac4e34089829e3c9202bc9f90402280a01cc1b7036a015c07b81090d8e0c2c43c8139111500d66b8867d032206dc06d803880130a44004402b8a7615543b181910cfa0e5c1bf819e8013033c00440278c4618ac76b40099d3e00240138035003600ac03e810d015e13b4044894e815f00d400d812102fa0024015807d03c20d2c7d98639037e02dc057853b021a4284343879f0e46155c0448152815f23f40ff88d88057139401340099d3e006c090802702fa00d42a580b7005614ec0578399069600247d98639018e022404581eb1e21031e00d852102e61a1c7e0879f0e46155c24e8089141502be00d854b015e0434044869d019a157c0fe402b816e006c090802702fa00d40df80c707320d2c0048fb30c7213b4044802a818f26f410d8a4e816f009c0be80350526006c27284ed00fa2aa40868089838a033406f40279d3e02240be8035037e0ab400d816121420484137853b0aaa1d8c36b80c707320d2c0fd82a303861efc48c88ed1276082411683b5016e02fc0ad8f33026a)))) (q (q (ReplayFast.packedGroup 6 0x265200fc01f0037002416e801b001203947ac87630dae24d45808f531615006e00d800913ed007e27280e4801300240a0801b0055007600f801880370504004801b12f206fc00c401b8a76002400e80191352126c00d828d0095006e004801d1352147c29d849b0aae1db439787630e1e1c0c00d899500320a344c388a5017a267c34b8e19053618e4058897e801300641468008803f0a2c004401d80da235a00cc141003e131400e80190266262a00fc01d003209ac016898a803b050400c8031003a007c015c0d7009a25bc4d488d701be025200fc00904d6035c0268019003e408c00c800904d60134018865f1e4a00043b180350dae0e3c6e4813c803f408c12a401d803a0064018804d05c6083a00ec01900da00c4026820f0a7226a446b851f09360d5c2a4801d077640a412d81bd01ba26d40c181430011007659e899f04c6002200cc01d003228ea00ec01d003200aa00ec01f00320024135868509ca0b8c14c801c803f002400f801911fe271c5318a5b060240f4528401f8032007c015c14112f1007e00f8019001209ac29c8eeb14b6294428f849b060e155c635876d0e5e002400c8a63048e294472f82971455007e47f801981fa007c004826b006e0064004826b003e227c6b88761050a2df45a94019801209ac00f8019014a0b8c49340198032007c1db800904d605844b0802b11dd006600f8019014200de05282e315dd006605080190012000c00f8037113e35c43b08009000601144ca85611625011644f8d710ec2138c372875100f61b9c38580d500120edc29d80b509ce05b409884f70a42134415b8ac7040209040b14037803e02ac070401980323bac0228285006d0116035801f028202ca00cc01f0032011407e4019850a2d4c00c8b32808b0e944b0894701e617f410086391d5e24f200fc085003e011413580af01950116065903d00120112065c92913da0a0c56e40af8d2e01341ca401f803e002407e401f810a09ac81e909f076e14ec00f889f1ae21d840578af905060e144fb40af8196282200fc8ef128e007c49a40a1809a083a042c0a101fa0024775826b010a02945738add0a3e02ba050c0a1113e35c4392828501fa0024775909f161608cc59940a181fa0024775826b213e25644a389350a3e028207ec1411352262c14288d681ef061410740f385c624d2070c0e1119501b66dd8008809b01b4026800881cb09ac00440b38166232a015c2e30a4200aa070c8f5126614840b640b385c62352007c0e1021609c4059800f035903860a180fd06ee0e940d38101079d02ce2a48117021609c406980b281bf14e44d740db84823a6a06ccd6706d1033e031815c818f3a6c39240bf870a3b4205bc3851cf90236120808c816b0b8c4da4045828226a4272896f008a261a057c38501b102861c283af01b1007e1c7852301b10076521801f0a72007200fca5114c60c1c00f409183aa03ca046c39302f5022e2a3819681130efc05040858762024203ec0a5159901ae156816e803b0ab400e40398a660b42004c009007200b47758a350a7602da004c0090a7601ac042808901163c547888f1309361b546b884e500fa0dbc096814b036a0ed4590408b811202144b084cb12b1022601c8009010a0e4c291806b005a0e742988697094a1a3c776863f05261874307809d200a1044068845f00ee02346fb8545011202e43d7408992b613940228958810b00e40048eeb052623bc50c828513d901ae0358085001214ec01c89511e223c5436a8d71113e126c1498ade80d70024042800300d614ec1bd8523126a13b43568d9a80d702fc004853b010a0dec4b080090a7602141bd8523007200b4001839d0d2e14c4347863909da011403585551212031c3b24085801214ec01c8eeb010a02244738173141502260428521001214ec01c8eeb000602243b18d750e6227da044c557093a125c474408580723bac016808911ce282c28f8084811302fc00180391dd602244fa88ed0116274c24e855903aa1d9c37e80f2811300e477580030112127405789cd01be27c404180bd07a902be044849d0a6200e41ce86970d1e18e4775800909da156414987610eca35c4357889f016a272a044c03900063bac47088db03aa0e7434b905a8013002404480391dd600b40a280af019e1cc43cf86b31e2a23fa067c009005a298a044c0391dd600b400180e0801300e414d80391dd600b484480cd00121a5c0448531073a000c76e8c5f03aa28aa004c02d14ae002405fc29b007100262768003005a00e47758a430012051405f400980723bac0168003073a1a5c34680cd2112002462f81d5136e23c47268f10818f1abc05a40bf9486298c515863d0e6217641988e92815f00b40578038816f278c05b80c6816b0cc483b4089819a000c47a908d147a129424d8c64810b26fc14989e701ca057a035c8f5125e011629d851f01820ef201cc04500722ac2022c0850006046c022806b0a7602d428f80bf017a126c2ab87630e8e139404482cc816b00e4599406b808a021408d8039005a292c47c80bd093613942768221059a2924527826d0cfe02d41e44045810a046c001806b0a3e02fc05e849b0ab21d8c3a380450113179c75d851707e20944239404580d6147c05f80cf02d2126c2ac87630e1e1c0c05e82210072021400182cd008a022457f40458936) (q (ReplayFast.packedGroup 6 0x15603a82c50d3a01d416281dd011612ac2998031011e0284039847b1eaa0d4c23c812703a6151c2628d2f1a7e320c2db805b081a1d1437d808900aa18bc26b40899a7e35040578081184a027c1038e37045234aa039c075058a12ac2998031011e028423381950422022c09381dd0a8e0364270869d016a3d5432b865901c6120c039809b0b4602242018db2816b1a740e9835303ae34dc6978def1a8202bc040842d0846309469e84591a5902be057863d0169036603a82c503ba022c0ab835303a63efa050c547032a09fa047c547081e0dbc25283e9058501d6790806d0116049c05080d9011e0c0c36c87110c7a01d206cc08b024e023c050902502f5023e04780b281a71c9c36b81fc811f0774047806a81430774035408f811e01b40698f21016200c4066808b024e0e3c6e486db0d861b5429380bb031e028416d80d901a206fc06d869700ae12940a88f090c1e3bb2050c1bf006203340458127071e372436c807b0daa02ec082818f01b60eec05080d101da06e4096817706360cbc086c29b022d036e0b680cb02722dc406d40a18062022c093829b0142037603f80ea81a7023c00f903d0161023e0458127006206fc79081ab011e01b2051c4dd0631023e1958b5e8117023c2a3808b1bd5023e78d80dd01c6028c78c83771e423c6c08e810d028e3db40c48ef106a2023c069411d81c603740a381c8821b04340a38f1b023a061a086cf1b00ee043470380dd01a607140478f6d055a077c01781d1039606440d18e5f0bb21cac37e821d03e207cc0aa81a683fb01b40fdcf53016507ae0f5817a83db0c5c1c28261172632d4668872504ea3a6a05bcd99016d07ae7a9817283d309f438b80be832f0e241b04181875a0602090c293003903d607a8d65033901f606b81a30242065c03f802f00fa04141978069990e303407f8f8880a3306462a80e918f501361408efd073614d434b868f096e01a434885f9008619fc0c98da70f22380c1aa82d700a2188c230804c80d31a5c0c980091b4e01a410741e78166003c77980b083c300bc0b141d383a605120efc01f03ba0cb403541dd805e00c20eace9f0071074e19c801e8007000c2ef41278006049a0e8c00303a1072e001890c838f000c4ce41c38006419a0dbc003209906d60018ee2835b000c7cb41ab80063e2a0d3c0031271068e00189248343000c54b419f800628e20cbc0031311064600189428307000c4aa417d80062b520bdc00313f505d60018af482e7000c58f416f80062c6a0b6c003162d05a600189c282cf000c52c4165800629120b1c003147d057e0018a4c82b7000c597415380062caa0a7c003153d052e0018b068293000c57e4145800626ca0a1c003154905060018ac2827f000c519413d80062ae209cc003155904d6001897c8267000c5384121800629b208dc00314cd04660018a28822f000c53a4115800629ea085c003151504260018a04820f000c50641018006285207ec00313e503ce00188ea81d7000c54640e580062742070c0031509037e0018ae481af000c4f540cb80062b6a05ac003168902ce0018b508163000c5ad40af80062c0a055c003156502962978d850071028629380bb0f5d0256001824c8123000c530408583da05d4000406d8006288201bc009041e3c6c01b8f18809b013403640398072002410785e71e0a059475d403987a20024107811b095600e4705406d80060acc540406986be19aa02bc003168d01361328069009a041c21d8d50809b111c854404b8006093a01ac00320ad00ce1c2812080133a7c154800316223bac004402d80062c9a004c0030062007c0048dbb001e0cb45a8801b8be602f416a8ed4801f000c562400980060024007803300ae2d6a007c0031f0600242628193005a003c59d8b5b14c22b14196838520ce0ea4021853d0b923d7459387250e4e1cac6b887030dfa34ec068860b05222a340ea8091168e1294653849101d603b412c8c21047e0a1a007c28d00133bac004800f00363c04564891d07a22b3c6dd8a910ebe2b2a00dceeb001e01740078f010012006c025804d1b7600d2025c00f1e02002449a401b801e0024025804d1b76003c780800900360f44520401b8396006a026cf011601012e0078f0100120f4449940358716006c51e8ef31459003e004800f1d3e01f2007ce9f0006012c01a80091262003c54f8ef3160d00d600180090096408c262802b0cbe00d41dd804d02323bfc1a582c1164a0a6c74c85c715150136001825b161d00d600184c50012012c811865f005600d40268eff164a1a741918d43001e3ec2026c00307a22c3a025ceeb0012012c001804d00d7000c588404d809a00be001802e809b3bfc4ae404b9d3e000c57e8003071624c400d8a3e806b000c59c8eff15f90026004805d0069011672781bd006f0dc47c94035800600242629023049900b600183d112b90026154800314c2000c29e8009005a0e440188af915d900c6001895e805b0aa4775801e8033000c00c402b8006266200fc003167500260048aef1da6002400ec00315d90026004801d003e0e141968a63075e3cf472c401f92c20076769800300120ebc1c283d112ba297c72c8d710e4a403a00dc53d15f100660e38aa480133bac00183d105522ce2001c00900320a3400140098036002416e401b803a002400d801f09e2) (ReplayFast.packedGroup 6 0x366c0148140807f00fc012819b00e603341998c48807f066c0668073004a04141a1811b01c2069408580298d2e3172012c02f00d5002e342800b0005008634282c90005006e1298f610a66064c10780f7095608f4108854508ce056427083e3004100660268028801300bc03a400180122cb402b805b0001004e342839d1af6000a000c36d0001002602b801914220294093833900022d040048ed3169100260048ae3075e149400d80131609006e02b852501f6170a00cc951168200241808ae28013015c25380091692015c34a852d0ace0002004c009003201a4508401980322d0429286131d3e2c1200cc0570002295c00c80c91421006600c8b490002295c1e08f19134600244a890311ee5006602b800114ae0f0478c89a300122544296818d14221a5419c8019160a0e8c34885ed168234241b380c2803302e4000838700ae04140cb819d007e1b6c7aa84930d861c22004c28d1569000600d89a3001228440008b2d067225441ad87270dae3d4c5a04001801228445a1801b134613ac02b8001160a04141c783330032295c098906505562d8c1b286d116921c3c11d80248033006c4d18001160a0ccc0048a11020a2d0c2758057046a30dc00c8b488003015c000869b0315016e34d80568037006c0048a111686016c000406989962d0202dc0571dde2d247538a5705320a4c55a89510d4e2b8a00dc95100ae002450880011d4e295c59683b11efa2d02004c0011686006c596800900ae14bc52982c505ca0a6c4a88b431346295c09881031506027c19d807f20ca30141db8de500e201bc60881cd1815006e5a1805b169201a402b83390fce295c09183a5156a254400d8b4080b72d0c02b83a90246295c03d805b134501ee0048b4280d300244d1405b936205fa029c053066a0cbc0a44053822a0cac099403f875a2c72000c65f00022d0c32a8b1c806b08340ec82570dde1dec37c402b80da00c4001802f00561e7c359900b016500ae6cd806a80530e748154019825a2d8a001c003028a02c4018802900320a6401880b1005200bc00c8dbb005600ce0198149071203f2019c385071e0422015c029006202c401781c7003236ec019828d006a05cc0ad814b01be0a841d6818103d207cc392864f0e260bbc6de802a806b00c401480b1005e00646dd8033006a05d40a480fd1ea636640c04035806202c40148019005e36ec019828d007e00d4036403f82da07ac0be86d70e4e02fa01acdc90dae1c9c0c0801e8067071c099811701c2039408a80b71b910066075802f007200640e3835100590066017803900e6033434b839d052604843468c45006600646234033829a3b9c02c804a803307cc00c81748053000c01880b100660f441038297019a01cc11c822f046e089c6298c4517f6311c02985b50052111c0874029805238341524033816200c414d81df07a20a5c016c0cd00e63122001c031016200b40018033007e14d401a801f00b60cac017816106a6076c638405b805e02ba01fc033016200b4001802f007e007c02d80fd029e05d419083ad1a12052a02dc01f00b605ec0a180b90625016e00f806913c60cac0b0802f019a016c6248b7116da0d3c14880a680d3007c13087270dae0cac1128f53027900fe00f802f015e0584017832b052e0a341a78fc5172a01f40f887bd0c2e02540f6803f02c900d609486390112057c0b281ad1dfa00bc081816305b236442634033816200b4001803500d200cc04d81e080671804034819901a20ab431c8efd011e040c0af803302c901a60b0802f06a600bc14b828d00fa02bc04a803f02ca028c08c4035816200b40018161011600bc0da835300d205840da802f06a62e4c5ca80a10102303404f8291045232d403d8139029e050c0d081ab006a0f1c13980c680f705840da802f06a62e54055816d0212052406583b305420e4c082807a815705840da802f06a62e4c5ca80ab015f02240b140ab8356029c0bd80b9032d029e0bc822501ad0286083815303a205bc11280aa80d301a460680e9019a3122034c02f01a201dc0508069203e040c84a845703c60252050c42101a2081c2f08231045233346508cb50b2207d46688619019a4252045c5690c72022c04dc0d11d3e023e0ef816106a6092c166802b0cbe13ac69c408b827e057c0b281ad070e3bf401781030406058a044c03f012901ce5b28073027900b6044802d016101ee0c780b904821b72016d00d207a01ec001802d058a01b2016c031052600b203dc03100f605d40b984bb0db21c440828143011618e4027810c81170e7476c407b801e01ac1c9819b00e60e74150831b020a067436c8711203500b609f816902c605940b3819f048202f41c68ed71c323bf4150831b0bda18e40818704800701ec149829b011e00c401781b7005a022c035800303620a8418d8984811f04bc016407b80f607740ef816120c1022e01880d5003901ee044802d03be025400f8031005e01ac1c2812f076a0f2c01887250e5200bc389807b00d618a47ff864f108e015a044c697016101d6035833101d501ce02d8183018203ca02dc0bd0172040202ac01f075e007201fc075032a12ac01f81e508ce0154092809b014e044a02ac0751dfa00fe03a85330956022c09382c503ba023c050846700aa106c240809b1eaa03641a981b90d3a00fc1b88ff5035d))) (q (ReplayFast.packedGroup 6 0x17a000c00d001600bc0a281df00020d640098c0d094a01fc6648133022a0464076838507623cc43928d71144a00b2000c207001a00bc0a2800500f201342f08001001e0d4c113822f05ca32cc6618d0f0b2216d401e40018016000c14b80010d390016003800b001a00141488207005e077c6068c1304d2089c1178c17181630242c88c1f0c2e188460d8c1909be11bc6088e5517f5001e0068145094a18ac01f4005800a0034017814503be01e402684a50bc2016c148801d000e00440768cc919ee089c10b4011840e31c463a8c7d06a6089c11780150b620b9463785910079001e30b8c81001a051402684a51fb500160ef8c0d17fe089c1488c0b003a09dc60d8617183d000e006802f028a01b4019804f00060d6400280070022005c00d82971c85006e1ac908f092a12941348227045e188c30c804d01ea305c60480511836302c05d8034802f00340178005028a002c027800306b2001c0958291002d00460068003005e08dc1ac400780421294644801f01da03bc6348c43052e37c2002c00d005e000c1ac8145009e01b40058007000a006c01184a50126322460080ed002231a2011c00d028a002c036802f00060d6400d804f0043013400fc2371801006e0118207008200ec0248047003612940268bfb181e302405d80b90b360fec6e1401b807601040028007211e004614880e6800700340a2804f03be321c001804100763124606804d01de12946644003801a00bc00581df028a013c64380111bf6324400d836f00060b3200dc04d118d0036017801f007201b401981df001a022c1e34019819e04c4648400d801a070a001c131012100061d48dd71b4e14d47ca8fcb015a1a14001867f006200bc01c8001030a0572000c01b1b4e14d41d4867f0062049c0ed8f951f96119c0c280f7016600643478ed71bb2191431f8027013a047c246900501321e24000804d182d006601780430652188433f8467030a0ea40cc81ef1bb2021c01390050032020402c401b9b4e3bf429a83a90cfe04a46ec86450c7e12d40d9801b038205c420e80571cae0be4015400f83be335a006c0290062002e005800f003e00dc0ee806b070a077c1ad87270dae0034036804f0951003601080310016003c00f80b10ebe02ca005c0370062007c1468055001602c401282970019002e1468045001601b2022c0370062007c0ee806b00aa022c263403783be00c4093801f03aa034c1ad402580da20dc01240138062027c0098c0c801b00340228dbb0a5e00da022c00d009600c2006ce9f00ba0b140068071024e014c022834f00c201fc60683a70276018c0dd854701290186022813301c20b1408a8117075a09ec0014045824e0b14029800d00e2011403080dd181901861d38f17027501161628358801b01c400680c500dd0036018806100e20b14054834f001a3f2c0228ddb05d203e2006c031121e0034133806880e3073c037c2c51c9101162978543008901860308063059e04ec0d440618a86393c0de806106e23fea027c04f00d90166093804d00ea35746a68c3900b24144631405988e2095c55e404f820a009201ec03d03ed012e0178038807f013460f403d8dea1dcc042402d981a332c0b58c90805300244818030803304dc6534015981203b463640138106013409a400980260024090829903cd004e004829900321a141ce8697002614c400181270d1e18e4014806c80130ad414c829b0012013c34d8015007a01bc02c802d009600fc2484059894e013a01ec04f094e002414c807100322d94066829b00b200f472d8c4480b3002414c807100320a4c14d8b65019a423c4e48edf18890056027829900e200645b280cd002a2fec14d829900b200fe01f8e1680b3013c00a8009053201c400c8b65019a2ff402c806f8d360a4c14d83471fe501660048299003203340278d95094e329a027c009053201c400c8b65019a0a4c14d8121009e07746228e8d1d1e385c6238c5304262fea027c0e5011a046a004c009053608ac075404b881e013a016c29b053200640388b6500ee00b434d80cd01023192016c12101ca046c03781188013240c00440158d360d1c0414009853201c400c8b65019a0a4c14d81210096049c14c829b00320054004802c8097058403f81dd17f6012c7f88058803301cc754812100e20a6c03d80d50032037412180f08033048406a83b703ba0a64149829b0d7e1b046b88703036204bc04483b90032003c11180b08113000c111814280f73aa4162809080e73bac0934071920602ca037c39301aa03c43d786bf09ea1da2034c2150b8a3802015c02b19d633f40378cde800301a403d800119e101a666e806919b500ae015807300023362015cce900e2337200ac02b20460c540158341068a00e40198031002a05240b180fd07620f1c39386d71ea6052a00ac02b068a007c01880eb0112070c00a808b8e4e1b5c0fd408980560d0401c806c805700c40448eeb005502260178350810b10842ed4001887a0002041c0830001020624c800080fb13cc000407b8872000203ac4e9000101ce218800080e3109c000406f884a0002034c4430001017e2de805f0e8607e2008c01104b9016e60b8cf301da31e202bc0850855013e2518e3f022101360408000807f240c0174029807e00941c78105033601cc0ce86df0f421b6438880cd009e) (q (ReplayFast.packedGroup 2 0x60188009000a000411b81df001a0514001807d1995000e006814503be000c16684eb1995000e00285e1094a000c01781df0eba19a41b784d508b60b4c6f640058016077c0068145000614cc000802f06b2024407f800500320b32002c4c509563cd404b903300ca019c0318c71196a331c64880d5025e) (ReplayFast.packedGroup 0 0x600146df8000800b14ac0004003894e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22177 : (runProg 6 (evenMask 217) (s22177,get4 s22177 0) p22177).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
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
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [12] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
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
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  intro h16 h60 h63 h64 h72 h80 h88 h102 h103 h106 h108 h120 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s22177 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4143,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z985,(R Z5139 u102 102),Z985,Z985⟩,⟨Z1754,(R (R Z6749 u16 16) u80 80),Z1754,Z1754⟩,(R u120 Z2775 120)⟩,⟨⟨Z159,(R (R Z4510 u63 63) u127 127),Z159,Z159⟩,⟨(R u88 Z1180 88),Z5377,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R u103 Z2016 103),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z455,(R Z4784 u72 72),Z455,Z455⟩,⟨Z1393,(R (R Z5607 u63 63) u127 127),Z1393,Z1393⟩,⟨(R u45 Z2305 45),(R (R (R Z7470 u16 16) u80 80) u108 108),(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3527⟩,⟨⟨Z594,Z4953,Z594,Z594⟩,⟨(R u93 Z1499 93),Z6200,(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u113 Z2516 113),Z3820⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4250 u63 63) u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 Z1016 88),(R (R Z5186 u63 63) u127 127),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1818,Z6795,Z1818,Z1818⟩,(R u120 (R u88 Z2881 88) 120)⟩,⟨⟨(R Z193 u72 72),(R (R Z4587 u63 63) u127 127),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u29 Z1255 29),(R (R Z5442 u63 63) u127 127),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R Z2055 u39 39) u56 56),(R (R Z7400 u16 16) u80 80),(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,Z3318⟩,⟨⟨(R u106 Z501 106),(R Z4816 u72 72),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1419,(R (R (R Z5679 u63 63) u102 102) u127 127),Z1419,Z1419⟩,⟨(R u45 Z2332 45),Z7520,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3595⟩,⟨⟨(R Z694 u16 16),(R Z5012 u102 102),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1532 93),(R (R Z6316 u16 16) u80 80),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u113 Z2552 113),Z3879⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4326,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u29 Z1044 29),Z5245,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1834,(R (R Z6886 u16 16) u80 80),Z1834,Z1834⟩,Z2979⟩,⟨⟨Z267,(R (R Z4708 u63 63) u127 127),Z267,Z267⟩,⟨Z1333,(R (R Z5498 u63 63) u127 127),Z1333,Z1333⟩,⟨(R u106 Z2187 106),(R (R Z7421 u16 16) u80 80),(R u106 Z2187 106),(R u106 Z2187 106)⟩,Z3393⟩,⟨⟨Z542,(R (R Z4850 u72 72) u102 102),Z542,Z542⟩,⟨Z1442,(R (R (R Z5760 u63 63) u102 102) u127 127),Z1442,Z1442⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z7731 u64 64),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3647⟩,⟨⟨Z776,(R Z5064 u102 102),Z776,Z776⟩,⟨(R u93 Z1593 93),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u113 Z2603 113),(R Z4043 u72 72)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4386 u102 102),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1121 u24 24),(R (R Z5306 u63 63) u127 127),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R Z1870 u108 108),Z6998,(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R (R Z3050 u124 124) u127 127)⟩,⟨⟨Z343,(R Z4755 u72 72),Z343,Z343⟩,⟨Z1358,Z5545,Z1358,Z1358⟩,⟨Z2241,(R (R Z7448 u16 16) u80 80),Z2241,Z2241⟩,Z3460⟩,⟨⟨Z565,(R (R (R Z4903 u63 63) u72 72) u127 127),Z565,Z565⟩,⟨(R u29 Z1471 29),Z5992,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R Z2482 u108 108),Z7806,(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3758⟩,⟨⟨Z923,Z5100,Z923,Z923⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6584,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u120 Z2673 120),Z4099⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4186 u63 63) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z991,(R (R Z5147 u63 63) u127 127),Z991,Z991⟩,⟨(R Z1788 u39 39),(R (R Z6779 u16 16) u80 80),(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u120 (R u103 Z2819 103) 120)⟩,⟨⟨Z166,(R Z4520 u102 102),Z166,Z166⟩,⟨(R u88 Z1228 88),(R (R Z5407 u63 63) u127 127),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u103 Z2024 103),(R (R Z7194 u16 16) u80 80),(R u103 Z2024 103),(R u103 Z2024 103)⟩,(R Z3182 u64 64)⟩,⟨⟨(R Z483 u42 42),(R (R Z4790 u72 72) u102 102),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1405,(R Z5623 u102 102),Z1405,Z1405⟩,⟨(R u109 Z2314 109),(R (R Z7474 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3536⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4974,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u29 Z1503 29),Z6260,(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u113 Z2521 113),Z3854⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4256,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u88 Z1021 88),Z5203,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1822,Z6840,Z1822,Z1822⟩,(R u120 (R u88 Z2885 88) 120)⟩,⟨⟨(R u65 Z221 65),(R Z4603 u102 102),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1292 93),Z5454,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u120 Z2073 120),(R (R (R Z7404 u16 16) u80 80) u108 108),(R u120 Z2073 120),(R u120 Z2073 120)⟩,Z3327⟩,⟨⟨(R u106 Z505 106),(R (R (R Z4825 u63 63) u72 72) u127 127),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1424,(R Z5708 u102 102),Z1424,Z1424⟩,⟨(R u45 Z2339 45),Z7586,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3616⟩,⟨⟨(R Z719 u80 80),(R (R (R Z5028 u63 63) u102 102) u127 127),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1536 93),(R (R (R Z6323 u16 16) u80 80) u108 108),(R u93 Z1536 93),(R u93 Z1536 93)⟩,(R u113 Z2557 113),(R Z3988 u72 72)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4346,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1082 93),Z5258,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1838,(R (R Z6935 u16 16) u80 80),Z1838,Z1838⟩,(R u106 Z2991 106)⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R Z4735 u72 72),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1344,Z5510,Z1344,Z1344⟩,⟨Z2198,(R (R Z7436 u16 16) u80 80),Z2198,Z2198⟩,Z3413⟩,⟨⟨Z547,(R (R Z4859 u72 72) u102 102),Z547,Z547⟩,⟨Z1450,(R (R Z5788 u63 63) u127 127),Z1450,Z1450⟩,⟨(R u109 (R u103 Z2423 103) 109),Z7735,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3675⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5073,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1628 u24 24) u64 64),Z6500,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,(R u113 Z2613 113),Z4050⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4420 u63 63) u127 127),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u88 Z1134 88),Z5328,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u109 Z1917 109),(R (R Z7038 u16 16) u80 80),(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R u60 Z3060 60)⟩,⟨⟨Z354,(R (R Z4759 u72 72) u102 102),Z354,Z354⟩,⟨Z1368,Z5572,Z1368,Z1368⟩,⟨Z2251,(R (R (R Z7454 u16 16) u80 80) u108 108),Z2251,Z2251⟩,Z3467⟩,⟨⟨Z573,Z4915,Z573,Z573⟩,⟨(R u29 Z1475 29),Z6024,(R u29 Z1475 29),(R u29 Z1475 29)⟩,(R (R Z2486 u80 80) u108 108),Z3762⟩,⟨⟨Z931,(R Z5106 u102 102),Z931,Z931⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6604 u108 108),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2714 113),(R (R Z4117 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4194,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z998,(R (R Z5156 u63 63) u127 127),Z998,Z998⟩,⟨(R u103 Z1797 103),(R (R Z6784 u16 16) u80 80),(R u103 Z1797 103),(R u103 Z1797 103)⟩,(R u120 Z2871 120)⟩,⟨⟨Z182,Z4535,Z182,Z182⟩,⟨(R u120 (R u88 Z1234 88) 120),Z5418,(R u120 (R u88 Z1234 88) 120),(R u120 (R u88 Z1234 88) 120)⟩,⟨(R u103 Z2028 103),(R (R Z7296 u16 16) u80 80),(R u103 Z2028 103),(R u103 Z2028 103)⟩,Z3208⟩,⟨⟨Z491,(R Z4799 u72 72),Z491,Z491⟩,⟨Z1409,(R (R Z5646 u63 63) u127 127),Z1409,Z1409⟩,⟨(R u109 Z2319 109),(R (R Z7481 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3566⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4982 u102 102),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1507 29),(R (R Z6300 u16 16) u80 80),(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u49 Z2526 49),Z3866⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4270,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 Z1027 88),(R Z5213 u102 102),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1826,Z6848,Z1826,Z1826⟩,(R u113 Z2928 113)⟩,⟨⟨(R u65 Z233 65),(R (R (R Z4619 u63 63) u102 102) u127 127),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1316,(R (R Z5463 u63 63) u127 127),Z1316,Z1316⟩,⟨(R u109 Z2121 109),(R (R Z7409 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3335⟩,⟨⟨Z519,(R Z4833 u72 72),Z519,Z519⟩,⟨(R u60 Z1428 60),(R Z5723 u102 102),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u109 (R u106 Z2361 106) 109),(R Z7705 u108 108),(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,Z3620⟩,⟨⟨(R Z745 u16 16),Z5049,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1556 29),(R (R Z6340 u16 16) u80 80),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u49 Z2576 49),(R Z4001 u72 72)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4363,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1095,(R (R Z5267 u63 63) u127 127),Z1095,Z1095⟩,⟨Z1851,(R (R (R Z6939 u16 16) u80 80) u108 108),Z1851,Z1851⟩,(R u60 Z3002 60)⟩,⟨⟨Z300,(R Z4741 u72 72),Z300,Z300⟩,⟨Z1349,(R (R Z5520 u63 63) u127 127),Z1349,Z1349⟩,⟨Z2211,(R (R Z7440 u16 16) u80 80),Z2211,Z2211⟩,Z3433⟩,⟨⟨Z554,(R (R (R Z4867 u63 63) u72 72) u127 127),Z554,Z554⟩,⟨(R Z1461 u124 124),(R (R (R Z5810 u63 63) u102 102) u127 127),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R Z2456 u64 64),(R Z7748 u108 108),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3719⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5083,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z6524,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,(R u113 Z2617 113),Z4063⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4450,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1148,Z5347,Z1148,Z1148⟩,⟨Z1943,(R (R Z7071 u16 16) u80 80),Z1943,Z1943⟩,(R u60 Z3067 60)⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z4768 u72 72),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1382,Z5587,Z1382,Z1382⟩,⟨(R u60 Z2261 60),(R (R (R Z7461 u16 16) u80 80) u108 108),(R u60 Z2261 60),(R u60 Z2261 60)⟩,Z3495⟩,⟨⟨Z580,Z4922,Z580,Z580⟩,⟨(R u93 Z1484 93),(R (R Z6043 u16 16) u80 80),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u113 Z2507 113),Z3773⟩,⟨⟨Z936,(R Z5118 u102 102),Z936,Z936⟩,⟨Z1712,(R Z6632 u108 108),Z1712,Z1712⟩,Z2753,Z4122⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4218 u102 102),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1005,(R (R (R Z5164 u63 63) u102 102) u127 127),Z1005,Z1005⟩,⟨(R u103 Z1808 103),(R (R Z6788 u16 16) u80 80),(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u120 (R u88 Z2876 88) 120)⟩,⟨⟨(R Z189 u72 72),(R (R Z4549 u63 63) u127 127),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u120 (R u88 Z1242 88) 120),(R (R Z5430 u63 63) u127 127),(R u120 (R u88 Z1242 88) 120),(R u120 (R u88 Z1242 88) 120)⟩,⟨Z2043,(R (R Z7305 u16 16) u80 80),Z2043,Z2043⟩,Z3306⟩,⟨⟨Z497,(R Z4811 u72 72),Z497,Z497⟩,⟨Z1415,(R (R Z5662 u63 63) u127 127),Z1415,Z1415⟩,⟨(R u109 Z2325 109),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3578⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4997,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1527 93),(R (R Z6310 u16 16) u80 80),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u49 Z2531 49),Z3875⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4310 u63 63) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 Z1033 88),Z5230,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z1830,(R Z6856 u108 108),Z1830,Z1830⟩,Z2946⟩,⟨⟨Z261,(R (R Z4692 u63 63) u127 127),Z261,Z261⟩,⟨Z1327,(R Z5476 u102 102),Z1327,Z1327⟩,⟨(R (R u106 Z2183 106) u108 108),(R (R Z7415 u16 16) u80 80),(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,Z3352⟩,⟨⟨Z531,(R Z4844 u72 72),Z531,Z531⟩,⟨(R u60 Z1432 60),Z5745,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2383 45),(R Z7716 u108 108),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3639⟩,⟨⟨(R Z771 u80 80),Z5058,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1580 93),(R (R Z6344 u16 16) u80 80),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u49 Z2589 49),(R Z4028 u72 72)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4370,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1116 u24 24),(R Z5280 u102 102),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1860,(R (R Z6943 u16 16) u80 80),Z1860,Z1860⟩,Z3045⟩,⟨⟨Z317,(R Z4751 u72 72),Z317,Z317⟩,⟨Z1354,(R Z5533 u102 102),Z1354,Z1354⟩,⟨(R Z2237 u108 108),(R (R Z7444 u16 16) u80 80),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3454⟩,⟨⟨Z558,(R (R (R (R Z4875 u63 63) u72 72) u102 102) u127 127),Z558,Z558⟩,⟨(R Z1465 u124 124),(R (R Z5862 u63 63) u127 127),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7781 u64 64) u108 108),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3735⟩,⟨⟨Z906,Z5089,Z906,Z906⟩,⟨Z1645,(R Z6544 u108 108),Z1645,Z1645⟩,(R u60 Z2648 60),Z4080⟩⟩,⟨⟨⟨Z146,Z4469,Z146,Z146⟩,⟨(R Z1169 u24 24),(R Z5364 u102 102),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u103 Z2006 103),(R (R Z7076 u16 16) u80 80),(R u103 Z2006 103),(R u103 Z2006 103)⟩,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨(R u65 Z434 65),(R Z4773 u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1388,Z5598,Z1388,Z1388⟩,⟨(R u45 Z2300 45),(R (R Z7466 u16 16) u80 80),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3505⟩,⟨⟨(R Z588 u16 16),(R (R Z4936 u63 63) u127 127),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1490 93),(R (R Z6110 u16 16) u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u113 Z2511 113),Z3800⟩,⟨⟨Z962,Z5127,Z962,Z962⟩,⟨(R Z1736 u42 42),(R Z6712 u64 64),(R Z1736 u42 42),(R Z1736 u42 42)⟩,(R u120 Z2762 120),Z4130⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4154 u102 102),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z986,Z5142,Z986,Z986⟩,⟨(R u106 Z1758 106),(R Z6763 u64 64),(R u106 Z1758 106),(R u106 Z1758 106)⟩,Z2778⟩,⟨⟨Z160,(R (R Z4511 u63 63) u127 127),Z160,Z160⟩,⟨(R u88 Z1181 88),(R (R Z5381 u63 63) u127 127),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u103 Z2019 103),(R Z7127 u64 64),(R u103 Z2019 103),(R u103 Z2019 103)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z459,(R Z4787 u72 72),Z459,Z459⟩,⟨Z1394,Z5612,Z1394,Z1394⟩,⟨(R u45 Z2307 45),(R (R (R Z7471 u16 16) u80 80) u108 108),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3528⟩,⟨⟨Z599,Z4960,Z599,Z599⟩,⟨Z1500,(R Z6208 u108 108),Z1500,Z1500⟩,(R u113 Z2517 113),Z3823⟩⟩,⟨⟨⟨Z35,(R (R Z4251 u63 63) u127 127),Z35,Z35⟩,⟨Z1017,(R (R Z5192 u63 63) u127 127),Z1017,Z1017⟩,⟨Z1819,(R Z6799 u108 108),Z1819,Z1819⟩,(R u120 (R u88 Z2882 88) 120)⟩,⟨⟨Z194,(R (R Z4588 u63 63) u127 127),Z194,Z194⟩,⟨(R u93 Z1281 93),Z5443,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2061 103),(R (R Z7401 u16 16) u80 80),(R u103 Z2061 103),(R u103 Z2061 103)⟩,Z3319⟩,⟨⟨Z502,(R (R Z4817 u72 72) u102 102),Z502,Z502⟩,⟨(R u60 Z1420 60),(R (R Z5697 u63 63) u127 127),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2333 45),Z7533,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3613⟩,⟨⟨(R Z695 u16 16),(R (R Z5020 u63 63) u127 127),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1533 93),(R (R Z6318 u16 16) u80 80),(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u113 Z2553 113),Z3881⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4327,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1065,(R (R Z5246 u63 63) u127 127),Z1065,Z1065⟩,⟨Z1835,(R (R Z6902 u16 16) u80 80),Z1835,Z1835⟩,(R u106 Z2982 106)⟩,⟨⟨Z281,(R (R Z4730 u63 63) u127 127),Z281,Z281⟩,⟨Z1335,Z5501,Z1335,Z1335⟩,⟨(R (R u106 Z2188 106) u108 108),(R (R (R Z7422 u16 16) u64 64) u80 80),(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,Z3395⟩,⟨⟨Z543,(R Z4854 u72 72),Z543,Z543⟩,⟨Z1444,(R (R Z5778 u63 63) u127 127),Z1444,Z1444⟩,⟨(R u109 Z2412 109),(R Z7732 u64 64),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3649⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5068,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1604 u127 127),Z6408,(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R u113 Z2604 113),(R (R (R Z4046 u63 63) u72 72) u127 127)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4402,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 Z1122 88),(R (R Z5312 u63 63) u127 127),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1871,(R Z7009 u108 108),Z1871,Z1871⟩,(R u60 Z3054 60)⟩,⟨⟨(R u103 Z344 103),(R Z4756 u72 72),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1359,(R (R Z5550 u63 63) u127 127),Z1359,Z1359⟩,⟨Z2247,(R (R Z7451 u16 16) u80 80),Z2247,Z2247⟩,Z3462⟩,⟨⟨Z567,Z4904,Z567,Z567⟩,⟨(R u29 Z1472 29),Z5996,(R u29 Z1472 29),(R u29 Z1472 29)⟩,(R (R Z2483 u80 80) u108 108),Z3759⟩,⟨⟨Z926,(R (R Z5101 u63 63) u127 127),Z926,Z926⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6588,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R Z2678 u124 124),Z4100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4187 u63 63) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z992,(R Z5148 u102 102),Z992,Z992⟩,⟨Z1789,(R (R Z6780 u16 16) u80 80),Z1789,Z1789⟩,(R u120 (R u103 Z2823 103) 120)⟩,⟨⟨Z167,Z4529,Z167,Z167⟩,⟨(R u88 Z1229 88),Z5410,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R u103 Z2025 103),(R (R Z7200 u16 16) u80 80),(R u103 Z2025 103),(R u103 Z2025 103)⟩,Z3183⟩,⟨⟨Z486,(R Z4793 u72 72),Z486,Z486⟩,⟨Z1406,(R (R (R Z5624 u63 63) u102 102) u127 127),Z1406,Z1406⟩,⟨(R u109 Z2315 109),(R (R Z7476 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3540⟩,⟨⟨(R Z615 u108 108),(R (R Z4978 u63 63) u127 127),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u29 Z1504 29),(R Z6268 u108 108),(R u29 Z1504 29),(R u29 Z1504 29)⟩,Z2522,Z3860⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4258,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 Z1022 88),(R (R Z5207 u63 63) u127 127),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1823,(R Z6841 u108 108),Z1823,Z1823⟩,(R u120 (R u88 Z2886 88) 120)⟩,⟨⟨(R u65 Z226 65),(R Z4604 u102 102),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1304,(R Z5455 u102 102),Z1304,Z1304⟩,⟨(R u109 (R u106 Z2110 106) 109),(R (R Z7405 u16 16) u80 80),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,Z3328⟩,⟨⟨Z506,(R Z4826 u72 72),Z506,Z506⟩,⟨Z1425,Z5712,Z1425,Z1425⟩,⟨(R u109 (R u106 Z2356 106) 109),(R Z7587 u64 64),(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,Z3617⟩,⟨⟨(R Z720 u80 80),Z5042,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1553,(R (R (R Z6324 u16 16) u80 80) u108 108),Z1553,Z1553⟩,(R u113 Z2558 113),(R Z3989 u72 72)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4350,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1083 93),(R Z5259 u102 102),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1845,(R (R Z6936 u16 16) u80 80),Z1845,Z1845⟩,(R u106 Z2992 106)⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R Z4738 u72 72),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1346,(R Z5512 u102 102),Z1346,Z1346⟩,⟨Z2199,(R (R (R Z7437 u16 16) u80 80) u108 108),Z2199,Z2199⟩,Z3417⟩,⟨⟨Z548,(R Z4862 u72 72),Z548,Z548⟩,⟨Z1451,(R Z5802 u102 102),Z1451,Z1451⟩,⟨Z2435,(R Z7740 u64 64),Z2435,Z2435⟩,Z3691⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5074,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1629 u16 16) u64 64),Z6504,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R u113 Z2614 113),Z4052⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4422,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 Z1137 88),Z5334,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1936,(R (R Z7053 u16 16) u80 80),Z1936,Z1936⟩,(R u60 Z3061 60)⟩,⟨⟨Z357,(R Z4763 u72 72),Z357,Z357⟩,⟨Z1369,(R (R Z5576 u63 63) u127 127),Z1369,Z1369⟩,⟨(R u60 Z2252 60),(R (R Z7455 u16 16) u80 80),(R u60 Z2252 60),(R u60 Z2252 60)⟩,Z3488⟩,⟨⟨Z574,Z4916,Z574,Z574⟩,⟨(R u29 Z1476 29),Z6036,(R u29 Z1476 29),(R u29 Z1476 29)⟩,(R (R Z2487 u80 80) u108 108),Z3763⟩,⟨⟨Z932,Z5110,Z932,Z932⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6608,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2731,(R (R Z4118 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4198,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z999,(R Z5159 u102 102),Z999,Z999⟩,⟨(R u103 Z1798 103),(R (R Z6785 u16 16) u80 80),(R u103 Z1798 103),(R u103 Z1798 103)⟩,(R u120 (R u88 Z2873 88) 120)⟩,⟨⟨Z183,Z4545,Z183,Z183⟩,⟨(R u120 (R u88 Z1236 88) 120),Z5420,(R u120 (R u88 Z1236 88) 120),(R u120 (R u88 Z1236 88) 120)⟩,⟨(R u103 Z2029 103),(R (R Z7298 u16 16) u80 80),(R u103 Z2029 103),(R u103 Z2029 103)⟩,Z3209⟩,⟨⟨(R u106 Z492 106),(R Z4801 u72 72),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1412,(R (R Z5652 u63 63) u127 127),Z1412,Z1412⟩,⟨(R u109 Z2320 109),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3572⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4989,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1508 29),(R (R Z6305 u16 16) u80 80),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u49 Z2527 49),Z3868⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4294,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 Z1028 88),Z5217,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1827,(R Z6849 u108 108),Z1827,Z1827⟩,(R u113 Z2933 113)⟩,⟨⟨Z244,(R (R (R Z4620 u63 63) u102 102) u127 127),Z244,Z244⟩,⟨Z1321,Z5468,Z1321,Z1321⟩,⟨(R u109 Z2122 109),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3337⟩,⟨⟨Z522,(R Z4836 u72 72),Z522,Z522⟩,⟨(R u60 Z1429 60),(R (R (R Z5724 u63 63) u102 102) u127 127),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 (R u106 Z2362 106) 109),Z7706,(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,Z3632⟩,⟨⟨(R Z746 u16 16),(R (R Z5050 u63 63) u127 127),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1564 29),(R (R Z6341 u16 16) u80 80),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u49 Z2578 49),(R Z4004 u72 72)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4366 u63 63) u127 127),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1101,Z5271,Z1101,Z1101⟩,⟨Z1854,(R (R Z6940 u16 16) u80 80),Z1854,Z1854⟩,(R u60 Z3007 60)⟩,⟨⟨Z302,(R (R Z4742 u72 72) u102 102),Z302,Z302⟩,⟨Z1351,Z5521,Z1351,Z1351⟩,⟨Z2212,(R (R Z7441 u16 16) u80 80),Z2212,Z2212⟩,Z3434⟩,⟨⟨Z555,(R (R Z4870 u72 72) u102 102),Z555,Z555⟩,⟨(R Z1462 u124 124),(R (R (R Z5816 u63 63) u102 102) u127 127),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R Z2457 u16 16),(R (R Z7753 u64 64) u108 108),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3722⟩,⟨⟨Z883,Z5086,Z883,Z883⟩,⟨(R u88 Z1637 88),Z6528,(R u88 Z1637 88),(R u88 Z1637 88)⟩,Z2626,Z4070⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4452,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1160,(R (R Z5351 u63 63) u127 127),Z1160,Z1160⟩,⟨Z1946,(R (R Z7073 u16 16) u80 80),Z1946,Z1946⟩,(R u60 Z3068 60)⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z4769 u72 72),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1383,Z5588,Z1383,Z1383⟩,⟨(R u60 Z2262 60),(R (R Z7462 u16 16) u80 80),(R u60 Z2262 60),(R u60 Z2262 60)⟩,Z3496⟩,⟨⟨Z581,(R Z4928 u102 102),Z581,Z581⟩,⟨(R u93 Z1485 93),(R (R Z6044 u16 16) u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u113 Z2508 113),Z3793⟩,⟨⟨Z941,Z5122,Z941,Z941⟩,⟨(R Z1733 u42 42),(R Z6644 u108 108),(R Z1733 u42 42),(R Z1733 u42 42)⟩,Z2754,Z4123⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4219 u102 102),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1009,Z5178,Z1009,Z1009⟩,⟨(R u103 Z1809 103),(R (R Z6789 u16 16) u80 80),(R u103 Z1809 103),(R u103 Z1809 103)⟩,(R u120 Z2877 120)⟩,⟨⟨(R Z190 u72 72),(R (R Z4550 u63 63) u127 127),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u120 (R u88 Z1245 88) 120),Z5432,(R u120 (R u88 Z1245 88) 120),(R u120 (R u88 Z1245 88) 120)⟩,⟨Z2045,(R (R (R Z7306 u16 16) u64 64) u80 80),Z2045,Z2045⟩,(R u120 Z3310 120)⟩,⟨⟨(R u106 Z498 106),(R (R (R Z4812 u63 63) u72 72) u127 127),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1416,Z5667,Z1416,Z1416⟩,⟨(R u109 Z2328 109),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3579⟩,⟨⟨Z671,(R (R Z5001 u63 63) u127 127),Z671,Z671⟩,⟨(R u93 Z1529 93),(R (R Z6312 u16 16) u80 80),(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u49 Z2532 49),Z3876⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4314,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 Z1034 88),(R (R Z5234 u63 63) u127 127),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1831,Z6857,Z1831,Z1831⟩,(R u60 Z2947 60)⟩,⟨⟨Z262,Z4703,Z262,Z262⟩,⟨Z1328,(R Z5479 u102 102),Z1328,Z1328⟩,⟨(R (R u106 Z2184 106) u108 108),(R (R (R Z7416 u16 16) u80 80) u108 108),(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,Z3357⟩,⟨⟨Z533,(R Z4847 u72 72),Z533,Z533⟩,⟨(R u60 Z1433 60),(R (R Z5746 u63 63) u127 127),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u45 Z2386 45),(R (R Z7717 u64 64) u108 108),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3641⟩,⟨⟨(R Z772 u80 80),Z5060,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1582 93),(R (R (R Z6345 u16 16) u64 64) u80 80),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u49 Z2590 49),(R Z4031 u72 72)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4374,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1117 u24 24),(R (R (R Z5284 u63 63) u102 102) u127 127),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R Z1865 u108 108),(R (R Z6944 u16 16) u80 80),(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R (R Z3046 u124 124) u127 127)⟩,⟨⟨Z340,(R Z4752 u72 72),Z340,Z340⟩,⟨Z1355,Z5537,Z1355,Z1355⟩,⟨(R Z2238 u108 108),(R (R Z7445 u16 16) u80 80),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3455⟩,⟨⟨Z559,(R (R (R Z4893 u63 63) u72 72) u127 127),Z559,Z559⟩,⟨(R u29 Z1468 29),(R (R Z5868 u63 63) u127 127),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z7797 u108 108),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3739⟩,⟨⟨Z907,Z5090,Z907,Z907⟩,⟨(R u88 Z1647 88),Z6548,(R u88 Z1647 88),(R u88 Z1647 88)⟩,(R Z2651 u56 56),Z4083⟩⟩,⟨⟨⟨Z147,(R Z4478 u102 102),Z147,Z147⟩,⟨(R u88 Z1175 88),Z5368,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R u103 Z2007 103),(R (R Z7077 u16 16) u80 80),(R u103 Z2007 103),(R u103 Z2007 103)⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨(R u65 Z440 65),(R (R Z4775 u72 72) u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1389,(R Z5599 u102 102),Z1389,Z1389⟩,⟨(R u45 Z2301 45),(R (R (R Z7467 u16 16) u64 64) u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3506⟩,⟨⟨(R Z590 u16 16),Z4942,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u93 Z1492 93),(R (R Z6112 u16 16) u80 80),(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u113 Z2512 113),Z3813⟩,⟨⟨Z967,Z5133,Z967,Z967⟩,⟨(R Z1737 u42 42),(R (R Z6716 u16 16) u80 80),(R Z1737 u42 42),(R Z1737 u42 42)⟩,(R u120 Z2764 120),Z4132⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4156 u102 102),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z988,Z5143,Z988,Z988⟩,⟨(R Z1761 u102 102),(R (R Z6764 u16 16) u80 80),(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R (R Z2810 u39 39) u56 56)⟩,⟨⟨Z164,(R Z4518 u102 102),Z164,Z164⟩,⟨Z1193,(R Z5385 u102 102),Z1193,Z1193⟩,⟨(R u103 Z2021 103),(R Z7187 u64 64),(R u103 Z2021 103),(R u103 Z2021 103)⟩,Z3158⟩,⟨⟨Z471,(R Z4788 u72 72),Z471,Z471⟩,⟨Z1395,(R (R Z5616 u63 63) u127 127),Z1395,Z1395⟩,⟨(R u45 Z2312 45),(R (R (R Z7472 u16 16) u80 80) u108 108),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3530⟩,⟨⟨Z605,Z4961,Z605,Z605⟩,⟨(R u29 Z1501 29),Z6220,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2518 113),Z3825⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4252 u63 63) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1018,Z5196,Z1018,Z1018⟩,⟨Z1820,(R Z6838 u64 64),Z1820,Z1820⟩,(R u120 Z2883 120)⟩,⟨⟨(R u1 Z195 1),(R Z4600 u102 102),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1286 93),Z5449,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u120 (R u103 Z2062 103) 120),(R (R Z7402 u16 16) u80 80),(R u120 (R u103 Z2062 103) 120),(R u120 (R u103 Z2062 103) 120)⟩,Z3320⟩,⟨⟨(R u106 Z503 106),(R Z4821 u72 72),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u60 Z1422 60),Z5700,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u45 Z2337 45),Z7536,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3614⟩,⟨⟨Z696,(R Z5023 u102 102),Z696,Z696⟩,⟨(R u93 Z1534 93),(R (R (R Z6321 u16 16) u80 80) u108 108),(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u113 Z2555 113),(R Z3976 u72 72)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4334 u102 102),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1070 93),Z5253,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1836,(R (R Z6932 u16 16) u80 80),Z1836,Z1836⟩,(R u106 Z2989 106)⟩,⟨⟨Z290,(R (R Z4731 u63 63) u127 127),Z290,Z290⟩,⟨Z1342,(R (R Z5502 u63 63) u127 127),Z1342,Z1342⟩,⟨Z2189,(R (R Z7434 u16 16) u80 80),Z2189,Z2189⟩,Z3399⟩,⟨⟨Z544,(R Z4857 u72 72),Z544,Z544⟩,⟨Z1445,Z5781,Z1445,Z1445⟩,⟨(R u109 (R u103 Z2419 103) 109),Z7733,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3651⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5071,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1606,Z6416,Z1606,Z1606⟩,(R u113 Z2605 113),(R (R (R Z4047 u63 63) u72 72) u127 127)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4418 u63 63) u127 127),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 Z1132 88),(R Z5318 u102 102),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z7015 u64 64),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,(R u60 Z3055 60)⟩,⟨⟨(R u103 Z346 103),(R Z4757 u72 72),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1360,(R Z5554 u102 102),Z1360,Z1360⟩,⟨(R u60 Z2248 60),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3463⟩,⟨⟨Z568,Z4907,Z568,Z568⟩,⟨(R u29 Z1473 29),(R Z6004 u108 108),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R (R Z2484 u80 80) u108 108),Z3760⟩,⟨⟨Z927,Z5104,Z927,Z927⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6596,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u49 Z2682 49),Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4188 u63 63) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z993,Z5152,Z993,Z993⟩,⟨(R Z1791 u39 39),(R (R Z6782 u16 16) u80 80),(R Z1791 u39 39),(R Z1791 u39 39)⟩,(R u120 Z2868 120)⟩,⟨⟨Z176,Z4531,Z176,Z176⟩,⟨(R u120 (R u88 Z1231 88) 120),(R (R Z5411 u63 63) u127 127),(R u120 (R u88 Z1231 88) 120),(R u120 (R u88 Z1231 88) 120)⟩,⟨(R u103 Z2026 103),(R Z7247 u64 64),(R u103 Z2026 103),(R u103 Z2026 103)⟩,Z3206⟩,⟨⟨Z488,(R Z4794 u72 72),Z488,Z488⟩,⟨Z1407,Z5638,Z1407,Z1407⟩,⟨(R u109 Z2316 109),(R (R Z7477 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3542⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4979,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u29 Z1505 29),(R (R Z6296 u16 16) u80 80),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u49 Z2523 49),Z3861⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4262,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1023,Z5209,Z1023,Z1023⟩,⟨Z1824,Z6842,Z1824,Z1824⟩,(R u120 Z2887 120)⟩,⟨⟨(R u65 Z227 65),(R Z4615 u102 102),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1307,Z5459,Z1307,Z1307⟩,⟨(R u109 (R u106 Z2115 106) 109),(R (R Z7406 u16 16) u80 80),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,Z3331⟩,⟨⟨Z512,(R Z4828 u72 72),Z512,Z512⟩,⟨(R u60 Z1426 60),(R (R Z5716 u63 63) u127 127),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2358 109),(R Z7696 u64 64),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3618⟩,⟨⟨(R Z721 u80 80),Z5045,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1554 29),(R (R Z6328 u16 16) u80 80),(R u29 Z1554 29),(R u29 Z1554 29)⟩,Z2574,(R Z3992 u72 72)⟩⟩,⟨⟨⟨Z88,Z4351,Z88,Z88⟩,⟨(R u93 Z1088 93),Z5263,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1848,(R (R Z6937 u16 16) u80 80),Z1848,Z1848⟩,(R Z2994 u124 124)⟩,⟨⟨(R (R Z297 u72 72) u102 102),(R Z4739 u72 72),(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨Z1347,Z5516,Z1347,Z1347⟩,⟨Z2209,(R (R Z7438 u16 16) u80 80),Z2209,Z2209⟩,Z3422⟩,⟨⟨Z550,(R Z4863 u72 72),Z550,Z550⟩,⟨Z1453,(R (R (R Z5806 u63 63) u102 102) u127 127),Z1453,Z1453⟩,⟨Z2440,(R Z7741 u108 108),Z2440,Z2440⟩,Z3716⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5075,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z6508 u108 108),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,(R u113 Z2615 113),Z4055⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4428,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1140,Z5335,Z1140,Z1140⟩,⟨Z1937,(R (R Z7068 u16 16) u80 80),Z1937,Z1937⟩,(R u60 Z3062 60)⟩,⟨⟨Z360,(R Z4766 u72 72),Z360,Z360⟩,⟨Z1374,(R (R Z5580 u63 63) u127 127),Z1374,Z1374⟩,⟨(R u60 Z2259 60),(R (R Z7459 u16 16) u80 80),(R u60 Z2259 60),(R u60 Z2259 60)⟩,Z3489⟩,⟨⟨Z575,Z4919,Z575,Z575⟩,⟨(R u29 Z1477 29),(R (R Z6041 u16 16) u80 80),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u49 Z2505 49),Z3764⟩,⟨⟨Z933,(R (R Z5114 u63 63) u127 127),Z933,Z933⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6620,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2734,(R (R Z4119 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4202,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1003,(R Z5160 u102 102),Z1003,Z1003⟩,⟨Z1799,(R (R (R Z6786 u16 16) u80 80) u108 108),Z1799,Z1799⟩,(R u120 Z2874 120)⟩,⟨⟨Z187,Z4547,Z187,Z187⟩,⟨(R u88 Z1238 88),(R Z5422 u102 102),(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z2030,(R (R Z7299 u16 16) u80 80),Z2030,Z2030⟩,(R u120 Z3304 120)⟩,⟨⟨(R u106 Z495 106),(R Z4802 u72 72),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1413,Z5653,Z1413,Z1413⟩,⟨(R u109 Z2322 109),(R (R Z7484 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3574⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4990 u63 63) u127 127),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1509 29),(R (R Z6307 u16 16) u80 80),(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u49 Z2528 49),Z3873⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4306,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1029,(R (R Z5221 u63 63) u127 127),Z1029,Z1029⟩,⟨Z1828,Z6850,Z1828,Z1828⟩,(R u113 Z2934 113)⟩,⟨⟨Z247,(R (R Z4690 u63 63) u127 127),Z247,Z247⟩,⟨Z1322,(R (R Z5472 u63 63) u127 127),Z1322,Z1322⟩,⟨(R u106 Z2172 106),(R (R Z7412 u16 16) u80 80),(R u106 Z2172 106),(R u106 Z2172 106)⟩,Z3339⟩,⟨⟨Z524,(R (R (R Z4837 u63 63) u72 72) u127 127),Z524,Z524⟩,⟨Z1430,Z5738,Z1430,Z1430⟩,⟨(R u109 Z2365 109),Z7710,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3633⟩,⟨⟨(R Z747 u16 16),(R (R Z5056 u63 63) u127 127),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1565 29),(R (R Z6342 u16 16) u80 80),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u49 Z2579 49),(R (R Z4014 u72 72) u102 102)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4367 u63 63) u127 127),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1102,Z5275,Z1102,Z1102⟩,⟨Z1856,(R (R Z6941 u16 16) u80 80),Z1856,Z1856⟩,(R u60 Z3009 60)⟩,⟨⟨Z308,(R Z4749 u72 72),Z308,Z308⟩,⟨Z1352,Z5527,Z1352,Z1352⟩,⟨Z2235,(R (R Z7442 u16 16) u80 80),Z2235,Z2235⟩,Z3451⟩,⟨⟨Z556,(R (R Z4871 u72 72) u102 102),Z556,Z556⟩,⟨(R Z1463 u124 124),Z5855,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7769 u108 108),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3724⟩,⟨⟨Z894,(R (R Z5087 u63 63) u127 127),Z894,Z894⟩,⟨(R u88 Z1641 88),(R Z6532 u64 64),(R u88 Z1641 88),(R u88 Z1641 88)⟩,Z2628,Z4071⟩⟩,⟨⟨⟨Z139,(R (R Z4466 u63 63) u127 127),Z139,Z139⟩,⟨Z1161,Z5358,Z1161,Z1161⟩,⟨Z1948,(R (R Z7074 u16 16) u80 80),Z1948,Z1948⟩,(R u60 Z3072 60)⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R Z4771 u72 72),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1384,Z5593,Z1384,Z1384⟩,⟨(R u45 Z2297 45),(R (R Z7463 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3498⟩,⟨⟨Z585,Z4932,Z585,Z585⟩,⟨(R u93 Z1488 93),Z6068,(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u113 Z2509 113),Z3794⟩,⟨⟨Z959,Z5125,Z959,Z959⟩,⟨(R Z1734 u42 42),(R Z6648 u108 108),(R Z1734 u42 42),(R Z1734 u42 42)⟩,(R Z2755 u56 56),Z4126⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4220 u102 102),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1014 u24 24),(R (R Z5182 u63 63) u127 127),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u103 Z1810 103),(R (R Z6791 u16 16) u80 80),(R u103 Z1810 103),(R u103 Z1810 103)⟩,(R u120 (R u88 Z2879 88) 120)⟩,⟨⟨Z191,(R (R Z4551 u63 63) u127 127),Z191,Z191⟩,⟨(R u88 (R Z1248 u72 72) 88),(R Z5434 u102 102),(R u88 (R Z1248 u72 72) 88),(R u88 (R Z1248 u72 72) 88)⟩,⟨Z2048,(R Z7352 u64 64),Z2048,Z2048⟩,(R (R Z3313 u124 124) u127 127)⟩,⟨⟨Z499,(R Z4813 u72 72),Z499,Z499⟩,⟨(R u60 Z1417 60),(R (R Z5671 u63 63) u127 127),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2329,(R Z7515 u108 108),Z2329,Z2329⟩,Z3589⟩,⟨⟨(R Z692 u16 16),Z5007,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1530 93),(R (R Z6314 u16 16) u80 80),(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u113 Z2550 113),Z3877⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4318,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1039,(R Z5238 u102 102),Z1039,Z1039⟩,⟨Z1832,(R Z6863 u108 108),Z1832,Z1832⟩,(R u60 Z2959 60)⟩,⟨⟨Z263,(R (R Z4706 u63 63) u127 127),Z263,Z263⟩,⟨Z1329,(R (R (R Z5480 u63 63) u102 102) u127 127),Z1329,Z1329⟩,⟨(R (R u106 Z2185 106) u108 108),(R (R Z7417 u16 16) u80 80),(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,Z3359⟩,⟨⟨Z536,(R (R (R Z4848 u63 63) u72 72) u127 127),Z536,Z536⟩,⟨Z1440,(R (R Z5752 u63 63) u127 127),Z1440,Z1440⟩,⟨(R u45 Z2395 45),(R Z7722 u64 64),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3642⟩,⟨⟨(R Z773 u80 80),Z5062,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1590 93),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u49 Z2591 49),(R Z4032 u72 72)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4377,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1118 u24 24),(R (R Z5302 u63 63) u127 127),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R Z1866 u108 108),(R (R (R Z6945 u16 16) u64 64) u80 80),(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨(R u103 Z341 103),(R Z4753 u72 72),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1356,(R (R Z5541 u63 63) u127 127),Z1356,Z1356⟩,⟨(R Z2239 u108 108),(R (R (R Z7446 u16 16) u80 80) u108 108),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3456⟩,⟨⟨Z560,(R Z4896 u72 72),Z560,Z560⟩,⟨(R u29 Z1469 29),(R (R Z5972 u16 16) u80 80),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2469,(R Z7798 u108 108),Z2469,Z2469⟩,Z3741⟩,⟨⟨Z908,Z5091,Z908,Z908⟩,⟨(R u88 Z1650 88),(R Z6576 u108 108),(R u88 Z1650 88),(R u88 Z1650 88)⟩,(R u120 Z2660 120),(R Z4087 u102 102)⟩⟩,⟨⟨⟨Z148,Z4491,Z148,Z148⟩,⟨(R u88 Z1177 88),(R (R Z5372 u63 63) u127 127),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨(R u103 Z2010 103),(R (R Z7078 u16 16) u80 80),(R u103 Z2010 103),(R u103 Z2010 103)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u65 Z441 65),(R Z4782 u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1390,Z5603,Z1390,Z1390⟩,⟨(R u45 Z2303 45),(R (R (R Z7468 u16 16) u80 80) u108 108),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3512⟩,⟨⟨(R Z591 u16 16),Z4947,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u93 Z1495 93),Z6136,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u113 Z2513 113),Z3817⟩,⟨⟨Z983,(R (R Z5137 u63 63) u127 127),Z983,Z983⟩,⟨(R u106 Z1752 106),Z6717,(R u106 Z1752 106),(R u106 Z1752 106)⟩,(R u120 Z2771 120),Z4134⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4170,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z989,Z5146,Z989,Z989⟩,⟨Z1765,(R Z6778 u64 64),Z1765,Z1765⟩,(R u120 (R u103 Z2816 103) 120)⟩,⟨⟨Z165,(R Z4519 u102 102),Z165,Z165⟩,⟨Z1200,(R (R (R Z5389 u63 63) u102 102) u127 127),Z1200,Z1200⟩,⟨(R u103 Z2022 103),(R (R Z7191 u16 16) u80 80),(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R Z3181 u64 64)⟩,⟨⟨Z480,(R Z4789 u72 72),Z480,Z480⟩,⟨Z1396,(R Z5620 u102 102),Z1396,Z1396⟩,⟨(R u109 Z2313 109),(R (R (R (R Z7473 u16 16) u64 64) u80 80) u108 108),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3531⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R Z4965 u63 63) u127 127),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u29 Z1502 29),Z6228,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u113 Z2519 113),Z3830⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4254,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 Z1020 88),Z5202,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z1821,Z6839,Z1821,Z1821⟩,(R u120 (R u88 Z2884 88) 120)⟩,⟨⟨(R u1 Z200 1),(R Z4602 u102 102),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u93 Z1287 93),(R (R Z5453 u63 63) u127 127),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u120 (R u103 Z2064 103) 120),(R (R Z7403 u16 16) u80 80),(R u120 (R u103 Z2064 103) 120),(R u120 (R u103 Z2064 103) 120)⟩,Z3323⟩,⟨⟨(R u106 Z504 106),(R Z4824 u72 72),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u60 Z1423 60),(R (R Z5701 u63 63) u127 127),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u45 Z2338 45),Z7537,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3615⟩,⟨⟨(R Z718 u80 80),(R Z5027 u102 102),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1535 93),(R (R (R Z6322 u16 16) u80 80) u108 108),(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u113 Z2556 113),(R Z3984 u72 72)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4336 u102 102),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1077 93),(R (R Z5257 u63 63) u127 127),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1837,(R (R Z6933 u16 16) u80 80),Z1837,Z1837⟩,Z2990⟩,⟨⟨(R Z294 u72 72),(R (R Z4732 u63 63) u127 127),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1343,(R (R Z5508 u63 63) u127 127),Z1343,Z1343⟩,⟨Z2197,(R (R Z7435 u16 16) u80 80),Z2197,Z2197⟩,Z3412⟩,⟨⟨Z545,(R (R (R Z4858 u63 63) u72 72) u127 127),Z545,Z545⟩,⟨Z1447,(R (R Z5782 u63 63) u127 127),Z1447,Z1447⟩,⟨(R u109 Z2421 109),(R Z7734 u108 108),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3672⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5072 u63 63) u127 127),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z6424 u108 108),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,(R u113 Z2612 113),(R (R (R Z4048 u63 63) u72 72) u127 127)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4419 u63 63) u127 127),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 Z1133 88),Z5322,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z7021 u64 64) u108 108),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R u60 Z3056 60)⟩,⟨⟨(R Z347 u72 72),(R Z4758 u72 72),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1362,(R (R (R Z5558 u63 63) u102 102) u127 127),Z1362,Z1362⟩,⟨Z2249,(R (R Z7453 u16 16) u80 80),Z2249,Z2249⟩,Z3464⟩,⟨⟨Z569,(R Z4912 u102 102),Z569,Z569⟩,⟨(R u29 Z1474 29),Z6008,(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R Z2485 u80 80),Z3761⟩,⟨⟨Z930,Z5105,Z930,Z930⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6600 u64 64),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u49 Z2688 49),Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4190,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z997,Z5155,Z997,Z997⟩,⟨(R u103 Z1796 103),(R (R Z6783 u16 16) u80 80),(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R u120 (R u88 Z2870 88) 120)⟩,⟨⟨Z181,Z4534,Z181,Z181⟩,⟨(R u88 Z1232 88),(R (R Z5417 u63 63) u127 127),(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨(R u103 Z2027 103),(R (R Z7293 u16 16) u80 80),(R u103 Z2027 103),(R u103 Z2027 103)⟩,Z3207⟩,⟨⟨(R u106 Z489 106),(R (R (R Z4798 u63 63) u72 72) u127 127),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1408,Z5645,Z1408,Z1408⟩,⟨(R u109 Z2318 109),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3564⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4980,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1506 29),(R (R Z6298 u16 16) u80 80),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u49 Z2525 49),Z3864⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4266,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 Z1026 88),Z5211,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1825,(R Z6847 u64 64),Z1825,Z1825⟩,(R u113 Z2921 113)⟩,⟨⟨(R u65 Z232 65),(R (R (R Z4618 u63 63) u102 102) u127 127),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1315,Z5462,Z1315,Z1315⟩,⟨(R u109 (R u106 Z2116 106) 109),(R (R Z7408 u16 16) u80 80),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,Z3333⟩,⟨⟨Z518,(R (R Z4829 u72 72) u102 102),Z518,Z518⟩,⟨Z1427,(R Z5720 u102 102),Z1427,Z1427⟩,⟨(R u109 Z2359 109),(R Z7704 u64 64),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3619⟩,⟨⟨Z722,(R (R Z5046 u63 63) u127 127),Z722,Z722⟩,⟨(R u29 Z1555 29),(R (R Z6332 u16 16) u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,Z2575,(R Z3996 u72 72)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4361,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1091,Z5266,Z1091,Z1091⟩,⟨Z1850,(R (R Z6938 u16 16) u80 80),Z1850,Z1850⟩,Z2999⟩,⟨⟨(R (R Z299 u72 72) u102 102),(R Z4740 u72 72),(R (R Z299 u72 72) u102 102),(R (R Z299 u72 72) u102 102)⟩,⟨Z1348,Z5519,Z1348,Z1348⟩,⟨Z2210,(R (R Z7439 u16 16) u80 80),Z2210,Z2210⟩,Z3427⟩,⟨⟨Z551,(R Z4866 u72 72),Z551,Z551⟩,⟨Z1460,(R Z5809 u102 102),Z1460,Z1460⟩,⟨Z2446,Z7742,Z2446,Z2446⟩,Z3718⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5079 u102 102),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z6512,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,(R u113 Z2616 113),Z4062⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4447,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1146,(R (R Z5339 u63 63) u127 127),Z1146,Z1146⟩,⟨Z1940,(R (R Z7069 u16 16) u80 80),Z1940,Z1940⟩,(R u60 Z3066 60)⟩,⟨⟨Z366,(R (R (R Z4767 u63 63) u72 72) u127 127),Z366,Z366⟩,⟨Z1381,(R (R Z5586 u63 63) u127 127),Z1381,Z1381⟩,⟨Z2260,(R (R (R Z7460 u16 16) u64 64) u80 80),Z2260,Z2260⟩,Z3491⟩,⟨⟨Z579,(R (R Z4920 u63 63) u127 127),Z579,Z579⟩,⟨(R u29 Z1483 29),(R (R Z6042 u16 16) u80 80),(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u113 Z2506 113),Z3765⟩,⟨⟨Z934,Z5117,Z934,Z934⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6624,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2744,(R (R Z4120 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4206,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1004,(R Z5163 u102 102),Z1004,Z1004⟩,⟨Z1800,(R (R Z6787 u16 16) u80 80),Z1800,Z1800⟩,(R u120 (R u88 Z2875 88) 120)⟩,⟨⟨(R Z188 u72 72),Z4548,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u120 (R u88 Z1240 88) 120),Z5426,(R u120 (R u88 Z1240 88) 120),(R u120 (R u88 Z1240 88) 120)⟩,⟨Z2041,(R (R (R Z7300 u16 16) u80 80) u108 108),Z2041,Z2041⟩,(R u120 Z3305 120)⟩,⟨⟨Z496,(R Z4803 u72 72),Z496,Z496⟩,⟨Z1414,Z5658,Z1414,Z1414⟩,⟨(R u109 Z2323 109),(R (R Z7486 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3575⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4991,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1510 29),(R (R Z6308 u16 16) u80 80),(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u49 Z2529 49),Z3874⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4308,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 Z1032 88),(R Z5226 u102 102),(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z1829,(R Z6855 u64 64),Z1829,Z1829⟩,Z2942⟩,⟨⟨Z255,(R (R Z4691 u63 63) u127 127),Z255,Z255⟩,⟨Z1323,(R Z5475 u102 102),Z1323,Z1323⟩,⟨(R u106 Z2182 106),(R (R Z7414 u16 16) u80 80),(R u106 Z2182 106),(R u106 Z2182 106)⟩,Z3351⟩,⟨⟨Z525,(R Z4838 u72 72),Z525,Z525⟩,⟨(R u60 Z1431 60),(R (R Z5742 u63 63) u127 127),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2382,(R Z7711 u64 64),Z2382,Z2382⟩,Z3635⟩,⟨⟨(R Z748 u16 16),Z5057,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1567 29),(R (R Z6343 u16 16) u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u49 Z2587 49),(R Z4027 u72 72)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4368 u63 63) u127 127),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1114,(R (R Z5276 u63 63) u127 127),Z1114,Z1114⟩,⟨Z1857,(R (R Z6942 u16 16) u80 80),Z1857,Z1857⟩,Z3041⟩,⟨⟨Z314,(R (R (R Z4750 u63 63) u72 72) u127 127),Z314,Z314⟩,⟨Z1353,(R (R Z5531 u63 63) u127 127),Z1353,Z1353⟩,⟨(R Z2236 u108 108),(R (R (R Z7443 u16 16) u64 64) u80 80),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3452⟩,⟨⟨Z557,(R (R Z4874 u72 72) u102 102),Z557,Z557⟩,⟨(R Z1464 u124 124),(R (R Z5856 u63 63) u127 127),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7776 u108 108),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3733⟩,⟨⟨Z905,Z5088,Z905,Z905⟩,⟨(R u88 Z1643 88),Z6536,(R u88 Z1643 88),(R u88 Z1643 88)⟩,(R u60 Z2637 60),Z4074⟩⟩,⟨⟨⟨Z141,(R (R Z4467 u63 63) u127 127),Z141,Z141⟩,⟨Z1167,(R (R Z5362 u63 63) u127 127),Z1167,Z1167⟩,⟨Z1949,(R (R (R Z7075 u16 16) u80 80) u108 108),Z1949,Z1949⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨(R u1 Z408 1),(R Z4772 u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1385,(R (R Z5597 u63 63) u127 127),Z1385,Z1385⟩,⟨(R u45 Z2298 45),(R (R Z7464 u16 16) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3500⟩,⟨⟨(R Z586 u16 16),Z4935,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u93 Z1489 93),Z6104,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u113 Z2510 113),Z3799⟩,⟨⟨Z960,(R (R Z5126 u63 63) u127 127),Z960,Z960⟩,⟨Z1735,Z6664,Z1735,Z1735⟩,(R Z2757 u56 56),Z4128⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4247,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1015 u24 24),Z5185,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1815,(R (R (R Z6792 u16 16) u64 64) u80 80),Z1815,Z1815⟩,(R u120 Z2880 120)⟩,⟨⟨(R Z192 u72 72),(R (R Z4552 u63 63) u127 127),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1254,Z5438,Z1254,Z1254⟩,⟨(R (R Z2051 u39 39) u56 56),(R (R Z7398 u16 16) u80 80),(R (R Z2051 u39 39) u56 56),(R (R Z2051 u39 39) u56 56)⟩,Z3317⟩,⟨⟨(R u106 Z500 106),(R Z4815 u72 72),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1418,(R Z5675 u102 102),Z1418,Z1418⟩,⟨(R u45 Z2331 45),Z7516,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3591⟩,⟨⟨(R Z693 u16 16),(R (R Z5011 u63 63) u127 127),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1531 93),(R (R Z6315 u16 16) u80 80),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2551 113),Z3878⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4322,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1042,Z5242,Z1042,Z1042⟩,⟨Z1833,(R (R Z6868 u64 64) u108 108),Z1833,Z1833⟩,(R u106 Z2978 106)⟩,⟨⟨Z264,(R (R Z4707 u63 63) u127 127),Z264,Z264⟩,⟨Z1330,Z5494,Z1330,Z1330⟩,⟨(R (R u106 Z2186 106) u108 108),(R (R Z7418 u16 16) u80 80),(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,Z3392⟩,⟨⟨Z539,(R Z4849 u72 72),Z539,Z539⟩,⟨Z1441,(R Z5759 u102 102),Z1441,Z1441⟩,⟨(R u109 Z2409 109),(R Z7729 u64 64),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3644⟩,⟨⟨(R Z774 u80 80),Z5063,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1591 93),(R (R (R Z6347 u16 16) u64 64) u80 80),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u113 Z2602 113),(R Z4041 u72 72)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4378,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1119 u24 24),Z5305,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R Z1869 u108 108),(R Z6958 u64 64),(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R (R Z3048 u124 124) u127 127)⟩,⟨⟨(R u103 Z342 103),(R Z4754 u72 72),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1357,(R Z5542 u102 102),Z1357,Z1357⟩,⟨(R Z2240 u108 108),(R (R Z7447 u16 16) u80 80),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3458⟩,⟨⟨Z562,(R (R (R Z4897 u63 63) u72 72) u127 127),Z562,Z562⟩,⟨(R u29 Z1470 29),Z5988,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2475,(R Z7801 u108 108),Z2475,Z2475⟩,Z3756⟩,⟨⟨Z920,Z5096,Z920,Z920⟩,⟨(R Z1655 u80 80),Z6580,(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u120 Z2666 120),(R Z4088 u102 102)⟩⟩,⟨⟨⟨Z158,Z4494,Z158,Z158⟩,⟨(R u88 Z1179 88),(R Z5373 u102 102),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨(R u103 Z2013 103),(R (R Z7080 u16 16) u80 80),(R u103 Z2013 103),(R u103 Z2013 103)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4783 u63 63) u72 72) u127 127),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1391,Z5606,Z1391,Z1391⟩,⟨(R u45 Z2304 45),(R (R (R Z7469 u16 16) u80 80) u108 108),(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3525⟩,⟨⟨Z593,(R (R Z4951 u63 63) u127 127),Z593,Z593⟩,⟨(R u93 Z1498 93),Z6192,(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u113 Z2514 113),Z3818⟩,⟨⟨Z984,Z5138,Z984,Z984⟩,⟨(R u106 Z1753 106),(R (R Z6733 u16 16) u80 80),(R u106 Z1753 106),(R u106 Z1753 106)⟩,(R u120 Z2773 120),Z4142⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22177 ok22177)
